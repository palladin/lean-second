"""Measure the Lean show against a local SRAV archive. Run from the repo root."""
import argparse
import json
import struct
import subprocess
import sys
import zipfile
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

import numpy as np


# The menu ends at record 356. The recording runs slightly faster than
# 70.086 Hz, accumulating just over half a refresh of drift by the end.
START, ORIGIN_US = 356, 5_102_676
HEADER = struct.Struct("<6I")


def colors(dac, shift=0):
    rgb = np.frombuffer(dac, np.uint8).reshape(256, 3) >> shift
    return rgb.astype(np.int32) @ np.array([4096, 64, 1], np.int32)


@dataclass
class Picture:
    us: int
    height: int
    pixels: np.ndarray
    palette: np.ndarray
    changes: list

    def displayed(self):
        image = self.palette[self.pixels]
        for row, palette in self.changes:
            image[row:] = palette[self.pixels[row:]]
        return image


def read_chunk(archive, entry):
    """Video and stereo PCM share an absolute clock in each SRAV chunk."""
    data = subprocess.run(["zstd", "-dq"], input=archive.read("chunks/" + entry["file"]),
                          stdout=subprocess.PIPE, check=True).stdout
    expected = (0x56415253, 1, entry["second"], entry["firstSample"], entry["samples"], entry["frames"])
    if HEADER.unpack_from(data) != expected:
        raise ValueError(f"Unexpected SRAV header in {entry['file']}")
    return data


def recording(archive, first, stop):
    """Keep the original record order, including incomplete scans."""
    chunks = json.loads(archive.read("reference/manifest.json"))["chunks"]
    for entry in chunks:
        start = entry["firstFrame"] - START
        if start + entry["frames"] <= first or start >= stop:
            continue
        data = read_chunk(archive, entry)
        count = entry["frames"]
        pos = HEADER.size + entry["samples"] * 4
        for tick in range(start, start + count):
            us, w, h, rows, bits, updates = HEADER.unpack_from(data, pos)
            if bits != 8 or not 0 < rows <= h or w == 0:
                raise ValueError(f"Unsupported raster at tick {tick}")
            pos += HEADER.size
            palette = colors(data[pos:pos+768], 2)
            pos += 768
            changes = []
            for _ in range(updates):
                row, = struct.unpack_from("<I", data, pos)
                changes.append((row, colors(data[pos+4:pos+772], 2)))
                pos += 772
            pixels = np.frombuffer(data, np.uint8, w*rows, pos).reshape(rows, w)
            pos += w*rows
            if first <= tick < stop:
                yield tick, Picture(us, h, pixels, palette, changes)
        if pos != len(data):
            raise ValueError(f"Unexpected trailing data in {entry['file']}")


def rendered(stream):
    w, h = map(int, stream.readline().split())
    palette = colors(stream.read(768))
    pixels = np.frombuffer(stream.read(w*h), np.uint8).reshape(h, w)
    return Picture(0, h, pixels, palette, [])


def expand(image, shape):
    for axis, target in enumerate(shape):
        scale, remainder = divmod(target, image.shape[axis])
        if remainder:
            raise ValueError(f"Incompatible raster sizes {image.shape} and {shape}")
        if scale > 1:
            image = image.repeat(scale, axis=axis)
    return image


def compare(lean, ref, stats, tick):
    same_size = lean.pixels.shape == ref.pixels.shape
    stats["updates"] += len(ref.changes)
    if len(ref.pixels) != ref.height:
        stats["missing"] += ref.height - len(ref.pixels)
        # Scale for the full raster, then compare only the captured prefix.
        height = max(lean.height, ref.height)
        width = max(lean.pixels.shape[1], ref.pixels.shape[1])
        if height % ref.height:
            raise ValueError(f"Incompatible partial scan at tick {tick}")
        rows = len(ref.pixels) * (height // ref.height)
        a = expand(lean.displayed(), (height, width))[:rows]
        b = expand(ref.displayed(), (rows, width))
        print(f"Partial scan at {tick} has {len(ref.pixels)} of {ref.height} rows, "
              f"{np.count_nonzero(a != b):,} of {b.size:,} displayed pixels differ",
              file=sys.stderr)
        return
    stats["sizes"] += int(not same_size)
    stats["indices"] += int(same_size and np.array_equal(lean.pixels, ref.pixels))
    stats["palettes"] += int(np.array_equal(lean.palette, ref.palette) and
                             all(np.array_equal(lean.palette, p) for _, p in ref.changes))
    shape = tuple(map(max, lean.pixels.shape, ref.pixels.shape))
    a, b = [expand(pic.displayed(), shape) for pic in (lean, ref)]
    bad = a != b
    count = np.count_nonzero(bad)
    stats["frames"] += 1
    stats["exact"] += int(count == 0)
    stats["lit"] += np.count_nonzero(a | b) / a.size
    stats["error"] += count / a.size
    if count / a.size > stats["worst"]:
        stats["worst"], stats["tick"] = count / a.size, tick
    if count:
        x, y = a[bad], b[bad]
        large = np.zeros(count, bool)
        for k in (0, 6, 12):
            large |= np.abs(((x >> k) & 63) - ((y >> k) & 63)) > 3
        stats["large"] += np.count_nonzero(large) / a.size
    return count / a.size


def report(name, s):
    if not s["frames"]:
        raise ValueError(f"No complete pictures for {name}")

    def agreement(error, weight):
        if not weight:
            return "—"
        percent = 100 * (1 - error / weight)
        if error and round(percent, 5) == 100:
            return ">99.99999%"
        return f"{percent:.5f}%"

    mean = agreement(s["error"], s["frames"])
    lit = agreement(s["error"], s["lit"])
    clock = agreement(s["clock_error"], s["clock_frames"])
    print(f"| {name} | {s['exact']:,} / {s['frames']:,} | {mean} | {clock} | {lit} | "
          f"{100 * s['large']/s['frames']:.5f}% | "
          f"{s['tick'] if s['worst'] else '—'} | {s['indices']:,} | {s['palettes']:,} | "
          f"{s['updates']} | {s['sizes']} | {s['missing']} |", flush=True)


def measure(archive, stream, split_at=None):
    chapters = []
    while line := stream.readline().strip():
        name, start, length = line.decode().split()
        chapters.append((name, int(start), int(length)))
    if not chapters:
        raise ValueError("The Lean renderer produced no chapter header")
    first = chapters[0][1]
    stop = chapters[-1][1] + chapters[-1][2]
    if split_at is not None:
        if len(chapters) != 1 or not first < split_at < stop:
            raise ValueError("--split-at requires a tick inside a single --part")
        name = chapters[0][0]
        chapters = [(f"{name} before {split_at}", first, split_at-first),
                    (f"{name} from {split_at}", split_at, stop-split_at)]
    records = recording(archive, first, stop+1)
    current = next(records)
    following = next(records, None)
    print("| Chapter | Exact / compared | Order | Clock | Lit | Error >3 | Worst tick | "
          "Indices | DAC | Updates | Sizes | Missing rows |")
    print("| --- |" + " ---: |" * 11)
    total = Counter()
    for name, start, length in chapters:
        stats = Counter()
        for tick in range(start, start+length):
            if current is None or tick != current[0]:
                raise ValueError(f"Missing video record at tick {tick}")
            ref = current[1]
            phase = (ref.us - ORIGIN_US) * 70.086 / 1e6
            if not -0.5 < tick-phase < 1:
                raise ValueError(f"Unexpected clock drift at tick {tick}")
            lean = rendered(stream)
            error = compare(lean, ref, stats, tick)
            # At this drift only the current or next capture can be closest.
            if following:
                next_phase = (following[1].us - ORIGIN_US) * 70.086 / 1e6
                if abs(tick - next_phase) < abs(tick - phase):
                    error = compare(lean, following[1], Counter(), tick)
            if error is not None:
                stats["clock_frames"] += 1
                stats["clock_error"] += error
            current, following = following, next(records, None)
        report(name, stats)
        if stats["worst"] > total["worst"]:
            total["worst"], total["tick"] = stats["worst"], stats["tick"]
        for key, value in stats.items():
            if key not in ("worst", "tick"):
                total[key] += value
    report("Full selection", total)
    if stream.read(1):
        raise ValueError("Extra picture after the final tick")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--part", help="compare a single chapter, e.g. glenz")
    parser.add_argument("--split-at", type=int, help="report both sides of a global tick in --part")
    args = parser.parse_args()
    with zipfile.ZipFile(args.archive) as archive:
        subprocess.run(["lake", "build", "frames"], stdout=sys.stderr, check=True)
        cmd = [".lake/build/bin/frames"] + ([args.part] if args.part else [])
        with subprocess.Popen(cmd, stdout=subprocess.PIPE) as player:
            try:
                measure(archive, player.stdout, args.split_at)
            except (ValueError, StopIteration, KeyError, struct.error) as error:
                raise SystemExit(f"Comparison failed ({str(error) or 'incomplete recording'})") from error
            finally:
                player.stdout.close()
        if player.returncode:
            raise SystemExit(player.returncode)


if __name__ == "__main__":
    main()
