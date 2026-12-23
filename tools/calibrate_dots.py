"""Measure first-band scanout timing from indexed SRAV video and untimed Lean stores.

Run from the repository root. Standard output contains one store deadline per
refresh, grouped into rows of 16 for comparison with the checked timing files.
"""
import argparse
import subprocess
import sys
import zipfile
from pathlib import Path

import numpy as np

from compare import recording


# First draw on the show clock, number of draws, store slots per draw.
PARTS = {"tunneli": (10722, 1061, 71*64*2), "minvball": (26156+130, 2442, 512*8)}
STORE = np.dtype([("slot", "<u2"), ("address", "<u2"), ("color", "u1")])


def measure(before, target, events, slots):
    """Find the latest store boundary consistent with all 50 recorded rows."""
    address, color = events["address"], events["color"]
    # Recover the previous value at each write, including earlier overwrites
    # in the same draw. Sorting by address preserves their original order.
    order = address.argsort(kind="stable")
    adjacent = address[order[1:]] == address[order[:-1]]
    old = before[address]
    old[order[1:][adjacent]] = color[order[:-1][adjacent]]

    # A store can remove differences as well as introduce them. Accumulate
    # all bytes of a word or dword together before sampling the error.
    needed = target[address]
    delta = (color != needed).astype(int) - (old != needed)
    changes = np.zeros(slots + 1, dtype=int)
    changes[0] = np.count_nonzero(before != target)
    np.add.at(changes, events["slot"] + 1, delta)
    matches = np.flatnonzero(changes.cumsum() == 0)
    if not matches.size:
        raise ValueError("No compatible store boundary")

    # The next draw starts with the completed page, including late writes.
    last = order[np.r_[~adjacent, True]] if order.size else order
    before[address[last]] = color[last]
    return matches[-1]


def calibrate(archive, part, stream):
    start, count, slots = PARTS[part]
    before = np.zeros(320*50, np.uint8)
    result = []
    for tick, picture in recording(archive, start, start+count):
        if tick != start+len(result) or picture.pixels.shape != (200, 320):
            raise ValueError(f"Missing or incomplete scan at tick {start+len(result)}")
        try:
            size = int(stream.readline())
            data = stream.read(size)
            if len(data) != size:
                raise ValueError("Truncated write sequence")
            events = np.frombuffer(data, STORE)
            result.append(measure(before, picture.pixels[:50].ravel(), events, slots))
        except ValueError as error:
            raise ValueError(f"Tick {tick} failed ({error})") from error
    if len(result) != count or stream.read(1):
        raise ValueError("Video and write sequence lengths differ")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--part", required=True, choices=PARTS)
    args = parser.parse_args()
    subprocess.run(["lake", "build", "frames"], stdout=sys.stderr, check=True)
    cmd = [".lake/build/bin/frames", "--stores", args.part]
    with zipfile.ZipFile(args.archive) as source, subprocess.Popen(cmd, stdout=subprocess.PIPE) as player:
        with player.stdout as stream:
            deadlines = calibrate(source, args.part, stream)
    if player.returncode:
        raise SystemExit(player.returncode)
    for i in range(0, len(deadlines), 16):
        print(*deadlines[i:i+16])


if __name__ == "__main__":
    main()
