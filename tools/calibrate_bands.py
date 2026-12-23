"""Measure scanout from the untimed Lean writers and a local SRAV archive.

Run from the repository root. Standard output contains one row of store
deadlines per refresh, with one column per band. Glenz counts changed bytes
within each band. The other effects use store positions across the whole pass.
"""
import argparse
import subprocess
import sys
import zipfile
from pathlib import Path

import numpy as np

from calibrate_dots import STORE, measure
from compare import recording


BAND = 320 * 50
# First draw on the show clock, duration, bands, maximum stores.
PARTS = {
    "glenz": (7648 + 912, 2155, 4, BAND),
    "mntscrl": (16229 + 136, 1866, 2, 5210),
    "lnszoom": (18253 + 462, 715, 1, 13986),
    "rayscrl": (28728 + 675, 1399, 2, 8537),
}


def page(stream):
    data = stream.read(4 * BAND)
    if len(data) != 4 * BAND:
        raise ValueError("Incomplete video page")
    return np.frombuffer(data, np.uint8).reshape(4, BAND)


def merge(before, after, target):
    """The span writer visits changed bytes once in ascending address order."""
    changed = before != after
    old = before[changed]
    new = after[changed]
    seen = target[changed]
    # The first missed store fixes the end of the visible prefix. When
    # every write arrived in time the entire band is available.
    stop = np.flatnonzero(seen != new).min(initial=BAND)
    if (not np.array_equal(before[~changed], target[~changed])
            or not np.array_equal(seen[stop:], old[stop:])):
        raise ValueError("Scan does not correspond to a prefix of the merge")
    return stop


def writes(stream, before, target, bands, slots):
    """Use one common clock for all stores, including shared word writes."""
    size = int(stream.readline())
    data = stream.read(size)
    if len(data) != size:
        raise ValueError("Incomplete store sequence")
    events = np.frombuffer(data, STORE)
    if np.any(events["address"] >= BAND * bands) or np.any(events["slot"] >= slots):
        raise ValueError("Store outside the writer bounds")
    result = []
    for band in range(bands):
        stores = events[events["address"] // BAND == band]
        stores["address"] -= BAND * band
        result.append(measure(before[band], target[band], stores, slots))
    return result


def calibrate(archive, part, stream):
    start, count, bands, slots = PARTS[part]
    before = page(stream).copy()
    rows = []
    for tick, picture in recording(archive, start, start + count):
        if tick != start + len(rows) or picture.pixels.shape != (200, 320):
            raise ValueError(f"Missing or incomplete scan at tick {start + len(rows)}")
        target = picture.pixels.reshape(4, BAND)
        try:
            if part == "glenz":
                after = page(stream)
                rows.append([merge(*band) for band in zip(before, after, target)])
                before = after
            else:
                rows.append(writes(stream, before, target, bands, slots))
        except ValueError as error:
            raise ValueError(f"Tick {tick} failed ({error})") from error
    if len(rows) != count or stream.read(1):
        raise ValueError("Video and write sequence lengths differ")
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--part", required=True, choices=PARTS)
    args = parser.parse_args()
    subprocess.run(["lake", "build", "frames"], stdout=sys.stderr, check=True)
    cmd = [".lake/build/bin/frames", "--stores", args.part]
    with zipfile.ZipFile(args.archive) as source, subprocess.Popen(cmd, stdout=subprocess.PIPE) as player:
        with player.stdout as stream:
            rows = calibrate(source, args.part, stream)
    if player.returncode:
        raise SystemExit(player.returncode)
    for row in rows:
        print(*row)


if __name__ == "__main__":
    main()
