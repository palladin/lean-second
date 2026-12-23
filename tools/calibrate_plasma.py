"""Reconstruct the plasma writer's timing from a local SRAV capture.

Run from the repository root. This offline measurement needs the original
wave tables and video. It never consults the player's output or timing file.
"""
import argparse
import re
import zipfile
from pathlib import Path

import numpy as np

from compare import recording


START = 21438
PASS = 140 * 21
PERIOD = 4 * PASS + 5
NOMINAL = 4834
REFRESH = 9430
RATES = sorted(range(4800, 4840), key=lambda r: abs(r - NOMINAL))
DELAYS = np.maximum(0, np.outer(RATES, [3, 2, 1, 0]) // 2 - 251)


def table(name):
    text = Path("assets", name + ".INC").read_text()
    return np.array(re.findall(r"\d+", text), dtype=np.int32)


def waves(t, k, y, x, tables):
    """Predict an index from the oscillator latch, independently of timing."""
    broad, narrow, phase = tables
    if t < 1114:
        start, left, right = 11, (1000, 2000, 3000, 4000), (3500, 2300, 3900, 3670)
    elif t < 2149:
        start, left, right = 1114, (1000, 2000, 4000, 4000), (1500, 2300, 3900, 1670)
    else:
        start, left, right = 2149, (3500, 1000, 3000, 1000), (3500, 3300, 2900, 2670)
    base, step = (right, (-3, -2, 1, 2)) if k else (left, (-1, -2, 2, 3))
    a, b, c, d = (base + (t - start) * np.array(step)) % 4096
    u = broad[b + y + 320 - 4*x]
    v = narrow[d + y + 16*x]
    return (phase[a + 8*x + u] + phase[c + 2*y + 320 - 4*x + v]).astype(np.uint8)


def observe(t, image, tables):
    """For each band, bound progress in each pass by observable changes."""
    top = np.flatnonzero(image.any(axis=1)).min(initial=400)
    # Pass order, row parity, and left/right member of each pixel pair.
    for k, row, col in [(True, 0, 1), (False, 1, 1), (True, 1, 0), (False, 0, 0)]:
        y = np.arange(row, min(280, 400-top), 2)[:, None]
        screen = np.arange(col, 320, 2)
        x = (screen + 2*(t % 2)) // 4
        pixel = image[top+y, screen]
        store = y//2 * 21 + x//4
        new = waves(t+1, k, y, x, tables)
        bounds = []
        for age in (0, 1):
            old = waves(t-age, k, y, x, tables)
            # If it differs from both, the intervals will be disjoint.
            low, high = [], []
            for band in range(4):
                here = (top+y)//100 == band
                low.append(store[here & (pixel != old)].max(initial=-PERIOD) + 1)
                high.append(store[here & (pixel != new)].min(initial=PERIOD))
            bounds.append((np.array(low), np.array(high)))
        yield bounds


def begin(n):
    return n//4 * PERIOD + n%4 * PASS


def window(observed, first, missed):
    """A common finish time must explain all four reads in all four passes."""
    low, high = [], []
    for j in range(4):
        n = first + j
        age = 1 if missed and j == 0 else 0
        a, b = observed[n % 4][age]
        low.append(begin(n) + a)
        high.append(begin(n) + b)
    earliest = (DELAYS + np.max(low, axis=0)).max(axis=1)
    latest = (DELAYS + np.min(high, axis=0)).min(axis=1)
    if (earliest <= latest).any():
        return earliest, latest


def fit(archive):
    tables = [table(n) for n in ("LSINI16", "LSINI4", "PSINI")]
    limits = []
    first = 0
    for tick, frame in recording(archive, START + 77, START + 2665):
        if frame.pixels.shape != (400, 320):
            raise ValueError(f"Incomplete plasma scan at tick {tick}")
        observed = list(observe(tick-START, frame.pixels, tables))
        # Prefer three passes where the falling split hides all evidence.
        for passes in ((3, 4) if limits else (3,)):
            candidate = window(observed, first+passes, missed=first > 0 and passes == 3)
            if candidate is not None:
                first += passes
                limits.append((first, *candidate))
                break
        else:
            raise ValueError(f"No compatible write position at tick {tick}")

    if len(limits) != 2588:
        raise ValueError("Incomplete plasma section")
    # Constrain the last read by the next pass that latched after the interrupt.
    following = np.array([n for n, _, _ in limits[1:]] + [first + 3])
    low = np.maximum(np.stack([a for _, a, _ in limits]), begin(following-1)[:, None]+1)
    high = np.minimum(np.stack([b for _, _, b in limits]), begin(following)[:, None])
    valid = low <= high
    if not valid.any(axis=1).all():
        raise ValueError("Inconsistent consecutive latches")
    # RATES is ordered by distance from the nominal active display speed.
    column = valid.argmax(axis=1)
    select = np.arange(len(limits)), column
    low, high, rate = low[select], high[select], np.array(RATES)[column]
    # Where writes are invisible, interpolate between the nearest constraints.
    finish = (low + high) / 2
    for _ in range(250):
        finish[1:-1] = np.clip((finish[:-2]+finish[2:])/2, low[1:-1], high[1:-1])
        finish[-1] = np.clip(finish[-2]+REFRESH, low[-1], high[-1])
        finish[0] = np.clip(finish[1]-REFRESH, low[0], high[0])
    elapsed = np.diff(np.rint(finish).astype(int), prepend=2*PASS+20)
    if (elapsed < 8900).any() or (elapsed >= 10000).any():
        raise ValueError("Refresh outside the supported work range")
    return zip(elapsed, rate)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    with zipfile.ZipFile(parser.parse_args().archive) as source:
        for refresh, half in fit(source):
            print(refresh, half)
