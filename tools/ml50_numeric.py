"""Independent binary64, Decimal and NumPy reference for ML50.Numeric."""
from decimal import Decimal, ROUND_HALF_EVEN
from itertools import product
from math import copysign, isfinite, isinf, isnan
from struct import pack, unpack
import sys

import numpy as np


def bits(x):
    return int.from_bytes(pack(">d", x), "big")


def number(x):
    return unpack(">d", x.to_bytes(8, "big"))[0]


def fp(name, x):
    sign = "-" if copysign(1, x) < 0 else "+"
    if isnan(x):
        result = "nan"
    elif isinf(x):
        result = sign + "inf"
    elif x == 0:
        result = sign + "zero"
    else:
        result = bits(x)
    print("fp", name, result)


def floats():
    inf = float("inf")
    fp("invalid", inf - inf)
    fp("positive_zero", 1 / inf)
    fp("negative_zero", -1 / inf)
    with np.errstate(divide="ignore"):
        fp("positive_inf", np.divide(1., 0.))
        fp("negative_inf", np.divide(1., -0.))
    fp("overflow", sys.float_info.max * 2)
    tiny = number(1)
    fp("negative_underflow", -tiny / 2)
    fp("subnormal", tiny + tiny)
    half = 2. ** -53
    fp("tie_down", 1 + half)
    fp("tie_up", float(np.nextafter(1., 2.)) + half)
    fp("inexact_sum", float("0.1") + float("0.2"))
    domain = [0., tiny, -0., 1., 1. + 2. ** -52, 1. + 2. ** -51, -1., inf, float("nan")]
    for x, y in product(domain, repeat=2):
        close = (isfinite(x) and isfinite(y) and x != 0 and y != 0 and
                 (x < 0) == (y < 0) and (x == y or np.nextafter(x, y) == y))
        print("cmp", bits(x), bits(y), str(bits(x) == bits(y)).lower(), str(close).lower(), "false")


def money():
    for n in range(-2000, 2001):
        value = Decimal(n).scaleb(-3).quantize(Decimal("0.01"), rounding=ROUND_HALF_EVEN)
        print("decimal", n, int(value * 100), str(value.is_signed()).lower())


def arrays():
    domain = [list(s) for rank in range(4) for s in product(range(4), repeat=rank)]
    for a, b in product(domain, repeat=2):
        try:
            result = list(np.broadcast_shapes(a, b))
        except ValueError:
            result = "error"
        print("broadcast", (a, b), result)
    for shape in domain:
        if len(shape) > 2:
            continue
        data = np.arange(int(np.prod(shape))).reshape(shape)
        for idx in product(range(-4, 4), repeat=len(shape)):
            try:
                result = int(data[idx])
            except IndexError:
                result = "error"
            print("index", (shape, list(idx)), result)
    # Full scalar indexing excludes partial slices and excess axes.
    print("rank", str(np.empty((2, 3))[0].ndim != 0).lower(), end=" ")
    try:
        np.empty(2)[0, 0]
    except IndexError:
        print("true")
    else:
        print("false")


if __name__ == "__main__":
    floats()
    money()
    arrays()
