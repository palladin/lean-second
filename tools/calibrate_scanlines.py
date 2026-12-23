"""Check the Lean renderer against DOSBox Staging AVIs, or infer scanline clocks.

Run 'lake build frames' first. Install NumPy and put ffmpeg on PATH.
The offsets below are for the uncut show on DOSBox Staging 0.83.1. From
a directory containing the retail SECOND.EXE and REALITY.FC, use an empty
capture directory and select Sound Blaster Pro stereo. Run SECOND.EXE with
an empty command tail. Adding 1 changes the initial particle slot, so a
time shift alone cannot align the resulting fountain with the full show.

    dosbox --noprimaryconf --nolocalconf --machine svga_s3 \\
      --set capture_dir=CAPTURE_DIR --set core=normal --set memsize=16 \\
      --set cpu_cycles=15000 --set cpu_cycles_protected=15000 \\
      --set sbtype=sb16 --set gus=off --set mididevice=none \\
      -c "mount c . -ro" -c "c:" -c "config -avistart" -c "config -securemode" \\
      -c "autotype -w 4.3 -p 0.4 left enter" -c "second.exe"

    python3 tools/calibrate_scanlines.py CAPTURE_DIR [--part glenz]
    python3 tools/calibrate_scanlines.py CAPTURE_DIR --emit OUTPUT_DIR

Mode switches start new AVIs. Offsets and observable writes can vary by run.
In emit mode only the palettes and untimed writes come from Lean. Only bounded
store positions go into the files. The player never opens the capture.
"""
import argparse
import subprocess
from contextlib import ExitStack
from pathlib import Path

import numpy as np

import calibrate_plasma as plasma
from compare import rendered


PLAYER = ".lake/build/bin/frames"
STORE = np.dtype([("slot", "<u2"), ("address", "<u2"), ("color", "u1")])
# AVI number, first frame in that AVI, local tick, draws, stores per draw.
PARTS = {
    "glenz":    (5, 401, 912, 2155, 64000),
    "tunneli":  (5, 2558, 0, 1061, 9088),
    "mntscrl":  (7, 575, 136, 1864, 5210),
    "lnszoom":  (7, 2922, 462, 715, 13986),
    "plzpart":  (8, 0, 77, 2588, 2940),
    "minvball": (9, 2179, 130, 2442, 4096),
    "rayscrl":  (9, 5291, 675, 1396, 8537),
}


def sample(low, high):
    """Fit sparse linear segments to the admissible integer clock on each line."""
    low = np.maximum.accumulate(low)
    high = np.minimum.accumulate(high[::-1])[::-1]
    if np.any(low > high):
        raise ValueError("No nondecreasing scanline clock fits this frame")
    if low[-1] <= high[0]:
        return str(high[0])
    start = int((low[0] + high[0]) // 2)
    result = [str(start)]
    y = 0
    while start < low[-1]:
        dy = np.arange(1, len(low) - y)
        # Intersect slope intervals. The upper endpoint is exclusive because
        # the beam rounds work down. Check the chosen segment in integer units.
        bottom = np.maximum.accumulate((low[y+1:] - start) / dy)
        top = np.minimum.accumulate((high[y+1:] + 1 - start) / dy)
        a = np.ceil(bottom * dy - 1e-8).astype(int).clip(0)
        b = np.ceil(top * dy - 1e-8).astype(int) - 1
        length = np.flatnonzero(a <= b)[-1] + 1
        delta = (a[length-1] + b[length-1]) // 2
        lines = slice(y+1, y+1+length)
        count = start + delta * dy[:length] // length
        if np.any(count < low[lines]) or np.any(count > high[lines]):
            raise ValueError("Interpolation exceeded an observed deadline")
        start += delta
        y += length
        result.append(f"{y}:{start}")
    return " ".join(result)


def page(stream):
    return np.frombuffer(stream.read(64000), np.uint8).reshape(200, 320).copy()


def glass(before, after, palette, image, tick):
    """The span merge visits each address once in ascending order."""
    def display(indices):
        pixels = palette[indices]
        if tick >= 2069:
            top = indices[:27]
            pixels[:27] = palette[np.where(top == 0, 0, top | 16)]
        return pixels

    address = np.arange(64000).reshape(200, 320)
    low = np.where(display(before) != image, address+1, 0).max(1)
    high = np.where(display(after) != image, address, 64000).min(1)
    return sample(low, high)


def palette_scan(before, events, prior, colors, image):
    """Each pixel may be the background or one of its subsequent writes.
    Bound the DAC by the earliest new and latest old color it could show."""
    addr, ink = events["address"], events["color"].astype(int)
    target = image.flat[addr]
    index = before.astype(int)
    new = np.where(colors[index] == image, index, 256)
    old = np.where(prior[index] == image, index, -1)
    np.minimum.at(new.ravel(), addr, np.where(colors[ink] == target, ink, 256))
    np.maximum.at(old.ravel(), addr, np.where(prior[ink] == target, ink, -1))
    low = np.where(old < 0, new+1, 0).max(1)
    high = np.where(new == 256, old, 256).min(1)
    clock = sample(low, high)
    first, *points = clock.split()
    limits = np.full(200, int(first))
    start = 0
    for point in points:
        stop, count = map(int, point.split(":"))
        distance = np.arange(1, stop-start+1)
        limits[start+1:stop+1] = limits[start] + (count-limits[start])*distance//(stop-start)
        start = stop
    limits[start:] = limits[start]
    dac = np.where(np.arange(256) < limits[:, None], colors, prior)
    return clock, dac


def writes(before, events, dac, image, stores):
    """Find all zero-error intervals, including a write later overwritten
    at the same address. All stores reach next frame's memory."""
    addr, color = events["address"], events["color"]
    if np.any(addr >= 64000) or np.any(events["slot"] >= stores):
        raise ValueError("Invalid address or slot in writer stream")
    order = addr.argsort(kind="stable")
    adjacent = addr[order[1:]] == addr[order[:-1]]
    old = before.flat[addr]
    old[order[1:][adjacent]] = color[order[:-1][adjacent]]
    last = order[np.r_[~adjacent, True]] if len(order) else order

    rows = np.arange(200)
    initial = np.count_nonzero(dac[rows[:, None], before] != image, axis=1)
    before.flat[addr[last]] = color[last]
    y = addr // 320
    target = image.flat[addr]
    delta = (dac[y, color] != target).astype(int) - (dac[y, old] != target)
    # A store can update several pixels. Combine their mismatch deltas
    # before testing whether this store boundary is observable.
    changed = delta != 0
    key = np.r_[rows*(stores+1), y[changed].astype(int)*(stores+1) + events["slot"][changed]+1]
    sort = key.argsort(kind="stable")
    pos, first = np.unique(key[sort], return_index=True)
    row, slot = np.divmod(pos, stores+1)
    cumulative = np.add.reduceat(np.r_[initial, delta[changed]][sort], first).cumsum()
    start = np.searchsorted(row, rows)
    error = cumulative - np.r_[0, cumulative[start[1:]-1]][row]
    exact = np.flatnonzero(error == 0)
    # Work backwards. The latest viable interval leaves the largest
    # choice for the previous line when multiple writes look identical.
    matching = row[exact]
    end = np.searchsorted(matching, rows, side="right") - 1
    if np.any(end < 0) or np.any(matching[end] != rows):
        raise ValueError(f"No matching store at rows {np.where(matching[end] != rows)[0][:8]}")
    following = np.r_[slot[1:], 0]
    while True:
        index = exact[end]
        low = slot[index]
        high = np.where(following[index] == 0, stores, following[index]-1)
        high = np.minimum.accumulate(high[::-1])[::-1]
        conflict = low > high
        if not conflict.any():
            return sample(low, high)
        end[conflict] -= 1
        if np.any(end < 0) or np.any(matching[end] != rows):
            raise ValueError("Store order conflicts with the scan")


def picture(stream, height):
    data = stream.read(320*height*3)
    if len(data) != 320*height*3:
        raise ValueError("Incomplete AVI frame")
    rgb = np.frombuffer(data, np.uint8).reshape(height, 320, 3) >> 2
    return rgb.astype(np.int32) @ np.array([4096, 64, 1], np.int32)


def run(directory, part, output):
    number, offset, start, count, stores = PARTS[part]
    movie = directory / f"video{number:04}.avi"
    height = 400 if part == "plzpart" else 200
    clocks, fades = [], []
    errors = different = 0
    processes = []
    with ExitStack() as stack:
        def pipe(*args):
            proc = stack.enter_context(subprocess.Popen(args, stdout=subprocess.PIPE))
            processes.append(proc)
            return proc.stdout

        video = pipe("ffmpeg", "-loglevel", "error", "-i", movie, "-an", "-vframes",
                     str(offset+count), "-fps_mode", "passthrough", "-pix_fmt", "rgb24",
                     "-f", "rawvideo", "-")
        frames = pipe(PLAYER, part)
        while frames.readline().strip():
            pass
        for _ in range(start):
            rendered(frames)
        for _ in range(offset):
            video.read(320*height*3)
        if output:
            if part == "plzpart":
                tables = [plasma.table(name) for name in ("LSINI16", "LSINI4", "PSINI")]
            else:
                stream = pipe(PLAYER, "--stores", part)
                before = page(stream)
        for i in range(count):
            frame = rendered(frames)
            image = picture(video, height)
            colors = frame.palette
            if not output:
                error = np.count_nonzero(frame.displayed() != image)
                errors += error
                different += int(error > 0)
            elif part == "plzpart":
                for mode, low, high in plasma.field(i, image, colors, tables):
                    clocks.append(f"{mode} {sample(low, high)}")
            elif part == "glenz":
                after = page(stream)
                clocks.append(glass(before, after, colors, image, i))
                before = after
            else:
                events = np.frombuffer(stream.read(int(stream.readline())), STORE)
                dac = np.broadcast_to(colors, (200, 256))
                if part == "rayscrl" and i+start >= 2006:
                    tick, dac = palette_scan(before, events, prior, colors, image)
                    fades.append(tick)
                try:
                    clocks.append(writes(before, events, dac, image, stores))
                except ValueError as exc:
                    raise ValueError(f"{part} frame {i} {exc}") from exc
            prior = colors
        while frames.read(1 << 20):
            pass
    for proc in processes:
        if proc.returncode:
            raise subprocess.CalledProcessError(proc.returncode, proc.args)
    if output:
        output.mkdir(exist_ok=True, parents=True)
        (output / (part.upper()+".txt")).write_text("\n".join(clocks)+"\n")
        if fades:
            (output / "WATERDAC.txt").write_text("\n".join(fades)+"\n")
        print(f"{part}  {len(clocks)} sweeps, {len(fades)} DAC sweeps", flush=True)
    else:
        print(f"{part}  {different}/{count} different frames, {errors} different pixels", flush=True)
    return errors


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--part", choices=PARTS)
    parser.add_argument("--emit", type=Path, help="fit clocks instead of checking rendered frames")
    args = parser.parse_args()
    errors = sum(run(args.directory, name, args.emit) for name in ([args.part] if args.part else PARTS))
    if errors:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
