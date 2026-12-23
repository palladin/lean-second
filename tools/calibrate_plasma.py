"""Measure four independently latched plane writes per plasma field."""

import re
from pathlib import Path

import numpy as np


def table(name):
    text = Path("assets", name + ".INC").read_text()
    return np.array(re.findall(r"\d+", text), dtype=np.int32)


def waves(t, k, y, x, tables, interrupted=False):
    """The first parameter is read last, sometimes after an interrupt."""
    broad, narrow, phase = tables
    if t < 1114:
        start, left, right = 11, (1000, 2000, 3000, 4000), (3500, 2300, 3900, 3670)
    elif t < 2149:
        start, left, right = 1114, (1000, 2000, 4000, 4000), (1500, 2300, 3900, 1670)
    else:
        start, left, right = 2149, (3500, 1000, 3000, 1000), (3500, 3300, 2900, 2670)
    base, step = (right, (-3, -2, 1, 2)) if k else (left, (-1, -2, 2, 3))
    ages = t - start + np.array([int(interrupted), 0, 0, 0])
    a, b, c, d = (base + ages * step) % 4096
    u = broad[b + y + 320 - 4*x]
    v = narrow[d + y + 16*x]
    return (phase[a + 8*x + u] + phase[c + 2*y + 320 - 4*x + v]).astype(np.uint8)


def field(i, image, palette, tables):
    """Bound each pass by the first old store and the last new store on every row."""
    start = max(n for n in (0, 973, 2006, 2522) if n <= i)
    age = i - start
    top = 61 + i % 2
    if start == 0:
        if i < 127:
            top = 61
    elif 0 < age < 96:
        top = min(400, 61 + (age+1)**2//4*43//128) if age <= 64 or start == 2522 else 61
    if np.any(image[:top] != palette[0]) or np.any(image[top+280:] != palette[0]):
        raise ValueError(f"Unexpected display split at field {i}")
    t = i + (68 if i < 1038 else 76 if i < 2071 else 78)
    for k, row, col in [(True, 0, 1), (False, 1, 1), (True, 1, 0), (False, 0, 0)]:
        y = np.arange(row, min(280, 400-top), 2)[:, None]
        screen = np.arange(col, 320, 2)
        x = (screen + 2*(i % 2)) // 4
        pixel = image[top+y, screen]
        store = y//2 * 21 + x//4

        def latch(tick, split=False):
            return palette[waves(tick, k, y, x, tables, split)]

        def candidates():
            current, updated = latch(t), latch(t+1)
            yield current, updated
            yield latch(t-1), updated
            yield current, latch(t, True)
            yield latch(t-1, True), updated

        for mode, (old, new) in enumerate(candidates()):
            low = np.zeros(140, dtype=int)
            high = np.full(140, 140*21)
            low[:len(y)] = np.where(pixel != old, store+1, 0).max(1)
            high[:len(y)] = np.where(pixel != new, store, 140*21).min(1)
            if np.all(np.maximum.accumulate(low) <= high):
                yield mode, low, high
                break
        else:
            raise ValueError(f"No compatible latch at field {i}, row {row}, column {col}")
