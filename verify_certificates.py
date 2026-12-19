"""Exact finite certificates for quadratic Waring and extremal Pythagoras numbers.

Python 3 (minor version 10 or later) and g++ with C++17 support.
The ternary search uses the accompanying source file. All data are embedded.
Matrix entries are integers or fractions. The embedding routines take
compatible bases as input and check every Schur complement and inverse
trace by exact arithmetic. No shortest-vector oracle is used.
"""
import argparse
import os
import subprocess
import sys
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache, reduce
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial, gcd, isqrt, prod
from operator import xor
from pathlib import Path
from tempfile import TemporaryDirectory

if not __debug__:
    print("GUARD: assertions disabled", file=sys.stderr)
    raise SystemExit(1)

CASES = ("BUDGET", "RANK", "DIGIT", "BOUNDARY", "KERNEL", "FLAG", "BARRIER",
         "TRAJECTORY", "NONNEAREST", "PULLBACK", "SCALING", "TRACE", "DESCENT",
         "GRAPH", "ALGEBRA", "SIGNED", "HAMILTON", "IDEAL", "DIAGONAL", "TARGET",
         "LIFT", "PELL", "UNIQUE", "UNIT", "CUT", "HEIGHT", "ENDPOINTS",
         "EXHAUST", "SUPPORT")


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def tr(a):
    return sum(a[i][i] for i in range(len(a)))


def trans(a):
    return [list(v) for v in zip(*a, strict=True)]


def mul(a, b):
    bt = trans(b)
    return [[dot(x, y) for y in bt] for x in a]


def mv(a, v):
    return [dot(x, v) for x in a]


def scale(a, c):
    return [[c * x for x in row] for row in a]


def add(a, b, c=1):
    return [[x + c*y for x, y in zip(u, v, strict=True)]
            for u, v in zip(a, b, strict=True)]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def outer(x, y=None):
    if y is None:
        y = x
    return [[a*b for b in y] for a in x]


def gram(rows, metric=None):
    return mul(trans(rows), rows if metric is None else mul(metric, rows))


def quad(v, a):
    return dot(v, mv(a, v))


def inv(a, positive=True):
    if positive:
        assert trans(a) == a
    n = len(a)
    b = [list(map(Q, row)) + col for row, col in zip(a, eye(n), strict=True)]
    for i in range(n):
        if not positive:
            k = next(k for k in range(i, n) if b[k][i])
            b[k], b[i] = b[i], b[k]
        z = b[i][i]
        assert not positive or z > 0, "nonpositive pivot"
        b[i] = [Q(x, z) for x in b[i]]
        for j in range(n):
            if i != j and b[j][i]:
                z = b[j][i]
                b[j] = [x-z*y for x, y in zip(b[j], b[i], strict=True)]
    result = [row[n:] for row in b]
    assert mul(a, result) == eye(n)
    return result


def gs(rows, metric):
    hats, sq = [], []
    for row in rows:
        v = list(row)
        for w, nw in zip(hats, sq, strict=True):
            c = Q(dot(v, mv(metric, w)), nw)
            v = [x-c*y for x, y in zip(v, w, strict=True)]
        hats.append(v)
        sq.append(quad(v, metric))
        assert sq[-1] > 0
    return hats, sq


def four(n):
    assert n >= 0
    for a in range(isqrt(n), -1, -1):
        b2 = n - a*a
        for b in range(isqrt(b2), -1, -1):
            c2 = b2 - b*b
            for c in range(isqrt(c2), -1, -1):
                d = isqrt(c2-c*c)
                if c*c + d*d == c2:
                    return [a, b, c, d]
    raise AssertionError("four squares")


def digits(p, b):
    p0, x, links, anchors = p, [], [], []
    while p:
        p, rem = divmod(p-1, b*b)
        if anchors:
            links.append((anchors[-1], b))
        anchors.append(len(x))
        x.append(b**(len(anchors)-1))
        for u in four(rem):
            if u:
                links.append((anchors[-1], u))
                x.append(x[anchors[-1]]*u)
    h = len(x)
    assert x[0] == 1 and dot(x, x) == p0 and h <= 5*len(anchors)
    assert (b*b)**(len(anchors)-1) <= p0
    relations = []
    for i, (parent, m) in enumerate(links, 1):
        assert parent < i and abs(m) <= b
        k = [0]*h
        k[i], k[parent] = 1, -m
        assert dot(k, x) == 0 and dot(k, k) <= b*b+1
        relations.append(k)
    assert len(relations) == h-1
    return x, relations


def ceilroot(n, k):
    lo, hi = 0, 1
    while hi**k < n:
        hi *= 2
    while lo+1 < hi:
        mid = (lo+hi)//2
        if mid**k < n:
            lo = mid
        else:
            hi = mid
    return hi


def mode(n, t):
    if not t:
        ell = (2*n-1).bit_length()
        m = 4096*n*ell
        return m, m, 64*n*ell, 2
    m = 4096*t*n
    b = ceilroot(4*m*n, 2*t)
    return m, m*b*b, 5*(t+2)*n, b


def check_budget():
    count = 0
    for n in list(range(1, 513)) + [2**256-1, 2**256, 2**256+1]:
        for t in range(9):
            m, threshold, h, b = mode(n, t)
            assert 64*h <= m and 5*(8*n+m) < 16*m
            if t:
                assert (b-1)**(2*t) < 4*m*n <= b**(2*t)
                assert threshold == m*b*b
            else:
                ell = (2*n-1).bit_length()
                assert 4*m*n <= 2**(14+3*ell)
                assert 5*n*(4+14+3*ell) <= 2*h
            count += 1
    assert mode(4, 2) == (32768, 23887872, 80, 27)
    assert count == 4635
    return f"cases={count} linear_t2_n4={mode(4, 2)}"


def check_digits():
    count = 0
    for b in range(2, 18):
        for p in range(1, 257):
            digits(p, b)
            count += 1
    b = 2**1024
    x, k = digits(1+b**2+b**4, b)
    assert x == [1, b, b*b] and len(k) == 2 and count == 4096
    return f"cases={count} wide_bits={(1+b**2+b**4).bit_length()}"


def schur(a, r):
    rest = [row[r:] for row in a[r:]]
    if r == 0 or r == len(a):
        return rest
    head = [row[:r] for row in a[:r]]
    cross = [row[r:] for row in a[:r]]
    return add(rest, gram(cross, inv(head)), -1)


def embed(g, t, mutate=False):
    """Exact reverse rounding on supplied flags. Every step checks the cost identity."""
    n = len(g)
    gi, dual = inv(g), eye(n)[::-1]
    yd, zs = gs(dual, gi)
    m, threshold, hmax, bmin = mode(n, t)
    qs = [max(zs[:i+1]) for i in range(n)]
    assert qs[-1] <= Q(1, threshold)
    loss = Q(1)
    for q, z in zip(qs, zs, strict=True):
        loss *= Q(q, z)
    assert loss <= n**n
    s = scale(g, 0)
    residual, output, anchors = g, [], []
    lam, shift = Q(1, 2), Q(4, m)
    test_count = row_count = nonnearest = 0
    radices = []
    for i in range(n):
        j = n-1-i
        p = residual[i][i]
        assert type(p) is int and 0 < p <= Q(1, zs[j])
        assert schur(g, i)[0][0] == Q(1, zs[j])
        radix = max(2, isqrt(int(Q(1, m*qs[j]))))
        assert radix >= bmin and (radix**2+1)*qs[j] <= Q(5, m)
        radices.append(radix)
        x, kernels = digits(p, radix)
        h = len(x)
        anchors.append(len(output))
        assert h+len(output) <= hmax
        c = residual[i][:]
        y = [c[:]] + [[0]*n for _ in range(h-1)]
        y[0][i] = 0
        c[i] = 0
        parallel = scale(outer(x, c), Q(1, p))
        kh, kn = gs(kernels, eye(h))
        old_s = s
        for k, hat, nk in reversed(list(zip(kernels, kh, kn, strict=True))):
            old = inv(add(scale(g, lam), s, -1))
            a = inv(add(scale(g, lam+shift), s, -1))
            phi = tr(mul(old, g))
            delta = phi-tr(mul(a, g))
            ag = mul(a, g)
            assert delta >= shift*tr(mul(ag, ag)) > 0 and phi <= 2*n
            test = add(a, mul(ag, a), Q(1, delta))
            v = [Q(0)]*n
            for l in reversed(range(j)):
                # Parallel part cancels since the kernel is perpendicular to x.
                coef = Q(dot(hat, mv(y, mv(gi, yd[l]))), nk*zs[l])
                floor = coef.numerator // coef.denominator
                choices = []
                for multiple in {floor, floor+int(coef != floor)}:
                    trial = [e+(coef-multiple)*f for e, f in zip(v, yd[l], strict=True)]
                    choices.append((nk*quad(trial, test), multiple, trial))
                score, take, v = min(choices)
                nonnearest += int(abs(coef-take) > Q(1, 2))
                test_count += 1
                y = add(y, outer(k, dual[l]), -take)
            actual = mv(trans(y), hat)
            assert actual == [nk*w for w in v]
            score = nk*quad(v, test)
            assert score <= Q(5, 4*m)*tr(mul(test, g)) < 1
            s = add(s, outer(v, v), nk)
            lam += shift
            after = inv(add(scale(g, lam), s, -1))
            assert tr(mul(after, g)) <= phi and lam <= Q(9, 16)
            row_count += 1
        w = add(y, parallel, -1)
        assert mv(trans(y), x) == c and add(s, old_s, -1) == gram(w)
        for a, value in enumerate(x):
            y[a][i] = value
        output.extend(y)
        residual = add(residual, gram(y), -1)
        assert all(not any(row) for row in residual[:i+1])
        assert schur(add(g, s, -1), i+1) == [row[i+1:] for row in residual[i+1:]]
    assert row_count == len(output)-n
    for i, pos in enumerate(anchors):
        assert output[pos][:i+1] == [0]*i + [1]
    if mutate:
        assert output[0][0] == 1
        output[0][0] += 1
        assert gram(output)[0][0] == g[0][0]+3
    assert all(type(v) is int for row in output for v in row)
    assert gram(output) == g, "BARRIER: corrupted primitive pivot changed the exact Gram"
    return output, (len(output), row_count, test_count, nonnearest, tuple(radices))


def block_flag(k, ratio, shear):
    z = k*ratio
    base = [[4*k, -2*k, 0, 0], [-2*k, 4*k, 0, 0],
            [0, 0, 4*z, -2*z], [0, 0, -2*z, 4*z]]
    u = eye(4)
    if shear:
        u[0][1], u[0][2], u[1][3] = 2**91+1, -7, 2**73
        u[2][3] = -2**119
    g = gram(u, base)
    _, lengths = gs(eye(4)[::-1], inv(g))
    # Each unsheared pair has dual norm (a^2+ab+b^2)/(3*z) or / (3*k).
    # A triangular shear preserves the projected basis at every stage.
    assert lengths == [Q(1, 3*z), Q(1, 4*z), Q(1, 3*k), Q(1, 4*k)]
    assert ratio >= 2
    assert prod(Q(max(lengths[:i+1]), z) for i, z in enumerate(lengths)) == Q(16, 9)
    return g


def check_embeddings(mutate):
    data, maximum = [], 0
    for t, ratio, shear in [(0, 64, False), (2, 4, True), (4, 9, True)]:
        m, threshold, h, b = mode(4, t)
        g = block_flag(threshold, ratio, shear)
        maximum = max(maximum, max(x.bit_length() for row in g for x in row))
        rows, stats = embed(g, t, mutate)
        data.append(stats)
        assert len(rows) <= h and len(set(stats[-1])) == 2
    assert maximum == 267 and [a[0] for a in data] == [76, 46, 57]
    assert data == [(76, 72, 138, 0, (2, 2, 13, 13)), (46, 42, 70, 0, (46, 46, 93, 93)),
                    (57, 53, 89, 0, (10, 10, 31, 31))]
    return f"flags=3 largest_bits={maximum} loss=16/9", f"rows_axes_decisions_nonnearest_radices={data}"


def check_pullback():
    c = [[1, 2, 0, -3, 0], [0, 1, 1, 2**127, 0]]
    a = [[2, -1], [-1, 2]]
    scale0 = 2*mode(2, 0)[1]+3
    b, stats = embed(scale(a, scale0), 0)
    assert gram(mul(b, c)) == scale(gram(c, a), scale0)
    assert scale0 == 32771 and len(b) == 47
    return f"rank=2 columns=5 s={scale0} rows={len(b)}"


def check_trace():
    rows = []
    for i in range(2):
        for sign in [-1, 1]:
            rows.append([int(i == 0), int(i == 1), sign*(i+2), sign*(i+3)])
    rows.extend([[0, 0, 10, 2], [0, 0, 20, 4], [0, 0, 0, 0]])
    restricted = [row[:2] for row in rows]
    gu = gram(restricted)
    assert gu == scale(eye(2), 2)
    mass = [quad(row, inv(gu)) for row in restricted]
    keep = [row for row, w in zip(rows, mass, strict=True) if w]
    rest = [row for row, w in zip(rows, mass, strict=True) if not w]
    assert sum(mass) == 2 and len(keep) == 4 == Q(2, min(w for w in mass if w))
    assert gram(rows) == add(gram(keep), gram(rest))
    assert rest[1] == [2*x for x in rest[0]] and not any(rest[2])
    inv(gram(rows))
    return "rank=4 restricted_rank=2 mass=2 kept=4 residual_rank=1"


def check_target():
    # First test a scale-one odd binary target of minimum 5, then roots of D8.
    def congruence(metric, a, v, w, odd, reduced):
        # reduced is the desired small Gram residue before the cubic block.
        n = len(reduced)
        odd_part = scale(eye(n), 0)
        blocks = []
        if odd:
            for i in range(n):
                if reduced[i][i] % 2:
                    rows = outer(v, eye(n)[i])
                    blocks.append(rows)
                    odd_part = add(odd_part, gram(rows, metric))
        even = add(reduced, odd_part, -1)
        assert all(even[i][i] % 2 == 0 for i in range(n))
        assert dot(v, mv(metric, w)) % a == 1
        for i in range(n):
            f = [0]*i + [even[i][i]//2] + even[i][i+1:]
            x, y = outer(v, eye(n)[i]), outer(w, f)
            blocks.append(add(x, y))
            if odd:
                for u in four(a-1):
                    if u:
                        blocks.extend([scale(x, u), scale(y, u)])
        result = scale(eye(n), 0)
        for rows in blocks:
            result = add(result, gram(rows, metric))
            if not odd:
                assert all(sum(col) % 2 == 0 for col in trans(rows))
        assert all(z % a == 0 for row in add(result, reduced, -1) for z in row)
        assert len(blocks) <= (10 if odd else 1)*n
        return result, len(blocks)

    metric = [[5, 1], [1, 6]]
    odd, num1 = congruence(metric, 5, [1, 0], [0, 1], True, [[7, -3], [-3, 6]])
    even, num2 = congruence(eye(8), 2, [1, -1]+[0]*6, [0, 1, -1]+[0]*5,
                            False, [[2, -3], [-3, 4]])
    assert even[0][1] % 2 == 1 and odd[0][0] % 5 == 7 % 5
    for a, u, disc, cost in ((5, 2, 29, odd), (2, 8, 1, even)):
        n = 2
        threshold = max(256*u*u*a*a*disc*n, 2*a*mode(n, 0)[1])
        r = n*n*threshold
        # Congruence completion with a small supplied lift.
        after = [[2*r, -r], [-r, 2*r]]
        g = add(scale(after, a), cost)
        inv(add(g, cost, -2))
        out, stats = embed(after, 0)
        assert add(cost, scale(gram(out), a)) == g
    assert (num1, num2, even[0][1]) == (7, 2, -3)
    return f"odd_blocks={num1} even_root_blocks={num2} offdiag={even[0][1]}"


def determinant(a):
    if not a:
        return 1
    return sum((-1)**i*z*determinant([row[:i]+row[i+1:] for row in a[1:]])
               for i, z in enumerate(a[0]))


def algebra_case(name):
    # The scalar component is first. Algebra bases are 1,sqrt(2),i,sqrt(2)*i
    # for CM and 1,i,j,k for Hamilton. In the Eisenstein case use 1,omega.
    if name == "Hamilton":
        e, r = 4, 4

        def prod(v, w):
            a, b, c, d = v
            x, y, z, t = w
            return [a*x-b*y-c*z-d*t, a*y+b*x+c*t-d*z,
                    a*z-b*t+c*x+d*y, a*t+b*z-c*y+d*x]

        def star(v):
            return [v[0], -v[1], -v[2], -v[3]]

        def tau(v):
            return v[0]
    elif name == "CM":
        e, r = 4, 2

        def prod(v, w):
            out = [0]*4
            for i, x in enumerate(v):
                for j, y in enumerate(w):
                    out[i ^ j] += x*y*(2 if i & j & 1 else 1)*(-1 if i & j & 2 else 1)
            return out

        def star(v):
            return [v[0], v[1], -v[2], -v[3]]

        def tau(v):
            return 2*v[0]
    else:
        e, r = 2, (1 if name == "real" else 2)
        square = (2, 0) if name == "real" else (-1, -1)

        def prod(v, w):
            a, b = v
            x, y = w
            return [a*x+square[0]*b*y, a*y+b*x+square[1]*b*y]

        def star(v):
            return v[:] if name == "real" else [v[0]-v[1], -v[1]]

        def tau(v):
            return 2*v[0] if name == "real" else v[0]-Q(v[1], 2)

    basis = eye(e)
    for a, b, c in product(basis, repeat=3):
        assert prod(a, prod(b, c)) == prod(prod(a, b), c)
        assert star(prod(a, b)) == prod(star(b), star(a))
    if name == "Hamilton":
        assert prod(basis[1], basis[2]) != prod(basis[2], basis[1])
    pairing = [[tau(prod(star(x), y)) for y in basis] for x in basis]
    trace = [[tau(prod(x, y)) for y in basis] for x in basis]
    bi, gamma = inv(pairing), inv(trace, False)
    disc = determinant(scale(pairing, 2))
    assert disc == {"real": 32, "Eisenstein": 3, "CM": 1024, "Hamilton": 16}[name]
    disc = int(disc)
    mult = r*disc
    assert all((disc*x).denominator == 1 for row in gamma for x in row)
    right = [[prod(x, y) for y in basis] for x in basis]
    for i, a in enumerate(basis):
        for x in basis:
            assert prod(mv(gamma, x), a) == mv(gamma, mv(right[i], x))

    def project(s):
        out = scale(s, 0)
        for i in range(e):
            for j in range(e):
                block = mul(trans(right[i]), mul(s, right[j]))
                out = add(out, block, Q(bi[i][j], r))
        return out

    for i in range(e):
        for j in range(i+1):
            rank_one = outer(basis[i], basis[j])
            v = rank_one if i == j else add(rank_one, trans(rank_one))
            pv = project(v)
            assert project(pv) == pv == trans(pv)
            assert all((mult*x).denominator == 1 for row in pv for x in row)

    u = list(range(1, e+1))
    tru = [prod(u, col) for col in trans(gamma)]
    actual = [[tau(prod(star(x), y)) for y in tru] for x in tru]
    assert actual == scale(project(outer(u, u)), r)

    # Ordered Hermitian products including both off-diagonal orders.
    short = [list(range(i, i+2*e)) for i in (1, 3)]
    short.append([int(i % 3 == 0) for i in range(2*e)])
    original = short*4
    compressed = scale(short, 2)
    assert gram(original) == gram(compressed)

    def hermitian(rows, i, j):
        terms = [prod(star(row[e*i:e*(i+1)]), row[e*j:e*(j+1)]) for row in rows]
        return [sum(col) for col in trans(terms)]

    for i, j in product(range(2), repeat=2):
        assert hermitian(original, i, j) == hermitian(compressed, i, j)

    # A signed lift, with a large traceless correction that makes E indefinite.
    direction = outer(basis[0], basis[0])
    traceless = scale(add(direction, project(direction), -1), mult)
    assert not any(any(row) for row in project(traceless))
    e0 = add(scale(eye(e), 2**32), outer(u, u))
    signed = add(e0, traceless, 2**38)
    assert any(signed[i][i] < 0 for i in range(e))
    p = project(signed)
    inv(p)
    lifted = add(signed, scale([[round(Q(p[i][j]-signed[i][j], mult))
                                 for j in range(e)] for i in range(e)], mult))
    assert all(x.denominator == 1 for row in lifted for x in row)
    err = add(lifted, signed, -1)
    result = add(lifted, project(err), -1)
    assert project(result) == p and all(x.denominator == 1 for row in result for x in row)
    inv(add(result, p, -Q(1, 2)))
    inv(add(scale(p, Q(3, 2)), result, -1))
    return disc, max(abs(x) for row in add(result, p, -1) for x in row)


def check_algebras():
    results = [algebra_case(name) for name in ("real", "Eisenstein", "CM", "Hamilton")]
    assert [y for x, y in results] == [Q(7, 2), Q(8, 3), Q(23, 2), 12]
    return ("real_Eisenstein_CM_Hamilton_D=" + str([x for x, y in results]),
            "indefinite_lifts=4 max_entry_errors=" + str([str(y) for x, y in results]))


def pell_case(m, n, t, exhaustive):
    d = t*t-1

    def times(u, v):
        return (u[0]*v[0]+d*u[1]*v[1], u[0]*v[1]+u[1]*v[0])

    def power(u, k):
        v = (1, 0)
        for _ in range(k):
            v = times(v, u)
        return v

    def plus(u, v):
        return (u[0]+v[0], u[1]+v[1])

    def nonnegative(v):
        a, b = v
        if a >= 0:
            return b >= 0 or a*a >= d*b*b
        return b > 0 and d*b*b >= a*a

    def le(u, v):
        return nonnegative((v[0]-u[0], v[1]-u[1]))

    def mixed(u):
        return times(power(u, m-2), power((u[0], -u[1]), 2))

    def coefficients(rows):
        return [comb(m, k)*sum(a**(m-k)*b**k for a, b in rows) for k in range(m+1)]

    unit = (t, 1)
    rev = (t, -1)
    assert times(unit, rev) == (1, 0)
    rows = [power(unit, j) for j in range(n)]
    total = coefficients(rows)
    bound = n if m == 4 else 2
    assert le((bound+1, 0), (d+1, -2))  # (sqrt(d)-1)^2 >= bound+1
    for l in range(n, 0, -1):
        norm = power(rev, l-1)
        converted = [times(term, norm) for term in rows[:l]]
        xsum, cross = (0, 0), (0, 0)
        for j, u in enumerate(converted):
            assert u == power(rev, l-1-j)
            assert mixed(u) == power(rev, (m-4)*(l-1-j))
            xsum = plus(xsum, power(u, m))
            cross = plus(cross, mixed(u))
        assert le((1, 0), xsum) and not le((2, 0), xsum)
        assert le(cross, (bound, 0))
        assert converted[-1] == (1, 0)
        total = [x-y for x, y in zip(total, coefficients([rows[l-1]]), strict=True)]
        assert total == coefficients(rows[:l-1])
        if exhaustive and l == n:
            # Every possible single row is bounded by the two pure coefficients.
            aa, bb = rows[l-1]
            original = coefficients(rows)
            assert (aa+1)**m > original[0] and (bb+1)**m > original[-1]
            possible = []
            for a in range(-aa, aa+1):
                for b in range(bb+1):
                    if b == 0 and a <= 0:
                        continue
                    u = times((a, b), norm)
                    # The conjugate pure moment is another necessary condition.
                    if (le(power(u, m), xsum) and le(mixed(u), cross)
                            and le(power((u[0], -u[1]), m), (xsum[0], -xsum[1]))):
                        possible.append((a, b))
            assert sorted(possible) == sorted(rows)
            assert sum(1 for a, b in possible if times((a, b), norm)[1] == 0) == 1
    assert total == [0]*(m+1)
    return max(z.bit_length() for z in coefficients(rows))


def check_pell():
    sizes = [pell_case(m, n, n+3 if m == 4 else 4, False)
             for m in (4, 6, 8, 12) for n in (1, 2, 5, 16, 32)]
    exhaustive = [pell_case(4, n, n+3, True) for n in (2, 3, 4)]
    assert len(sizes) == 20 and len(exhaustive) == 3 and max(sizes) == 1098
    return (f"families={len(sizes)} max_N=32 largest_bits={max(sizes)}",
            "quartic_exhaustive_N=2,3,4 surviving_rays=2,3,4")


def check_graph():
    # Small graph sample tests isotropy and the incidence calculation. The
    # asymptotic existence argument uses other ranks and is in the paper.
    p = 5
    count = 0
    for x1, x2, y1, y2 in product(range(p), repeat=4):
        if (x1, x2, y1, y2) == (0, 0, 0, 0):
            continue
        u = ((x1+2*y1) % p, (x2-2*y2) % p)
        v = ((x1-2*y1) % p, (x2+2*y2) % p)
        norm = x1*x1+x2*x2+y1*y1+y2*y2
        assert (dot(u, v)-norm) % p == 0
        hits = sum(v == ((k*u[1]) % p, (-k*u[0]) % p) for k in range(p))
        assert hits <= 1
        if hits:
            assert norm % p == 0
            count += hits
    assert count == 5*(25-1)
    for s in range(1, 129):
        assert 128*s*5**(256*s) < 8**(256*s)
    return f"nonzero_residues={p**4-1} incidences={count} tail_tests=128"


def check_unit():
    def mult(u, v):
        a, b = u
        x, y = v
        return a*x+15*b*y, a*y+b*x

    def plus(u, v):
        return u[0]+v[0], u[1]+v[1]

    def neg(u):
        return -u[0], -u[1]

    def conj(u):
        return u[0], -u[1]

    def ge(u, v):
        a, b = plus(u, neg(v))
        if a >= 0:
            return b >= 0 or a*a >= 15*b*b
        return b > 0 and 15*b*b >= a*a

    def fourth(u):
        sq = mult(u, u)
        return mult(sq, sq)

    def unit(k):
        v = (1, 0)
        for _ in range(abs(k)):
            v = mult(v, (4, 1 if k > 0 else -1))
        return v

    count = units = 0
    indices = set()
    for a, b in product(range(-24, 25), range(-12, 13)):
        if (a, b) == (0, 0):
            continue
        w = (a*a-15*b*b)**2
        assert w
        # Squared ratio between eps^(-2) and eps^2. In the upper test
        # equality is forbidden to enforce the half-open convention.
        for q in range(-12, 13):
            beta = mult((a, b), unit(-q))
            value = mult(beta, beta)
            if ge(value, mult(unit(-2), conj(value))) and not ge(value, mult(unit(2), conj(value))):
                break
        else:
            raise AssertionError("balanced power not found")
        cap = mult((w, 0), unit(2))
        assert ge(cap, fourth(beta)) and ge(cap, fourth(conj(beta)))
        assert mult(beta, unit(q)) == (a, b)
        if w == 1:
            assert beta in ((1, 0), (-1, 0))
            units += 1
        indices.add(q)
        count += 1
    assert count == 1224 and units == 6 and indices == {-1, 0, 1}
    # 8*eps^(-2)/(1-eps^(-4)) < 1/4.
    assert not ge(mult((32, 0), unit(-2)), plus((1, 0), neg(unit(-4))))
    # The pure fourth moment alone allows a gap. The middle moment forbids it.
    k, zero = plus(unit(4), unit(-4))
    assert not zero and k > 2
    assert plus(unit(0), unit(8)) == mult((k, 0), unit(4))
    for j in (0, 2):
        low = unit(-4*j)
        if j == 2:
            low = plus(plus(low, unit(0)), neg(mult((k, 0), unit(-4))))
        high = plus(mult((k, 0), unit(4)), neg(unit(8))) if j == 0 else (0, 0)
        assert low == high
        ej = mult((k, 0), unit(-2))
        assert ge(ej, (Q(1, 4), 0))
    assert k == 3842 and k != 2
    # Independent support count for a consecutive orbit.
    vectors = [tuple(a**(4-j)*b**j for j in range(5)) for a, b in map(unit, range(12))]
    sums = {(0,)*5}
    for x in vectors:
        more = {tuple(y+z for y, z in zip(x, v, strict=True)) for v in sums}
        assert not sums.intersection(more)
        sums.update(more)
    height = max(sum(v[j] for v in vectors) for j in (0, 4))
    assert all(max(map(abs, v)) <= height for v in sums)
    assert len(sums) == 4096 <= (2*height+1)**5 and height.bit_length() == 127
    return (f"balanced={count} units={units} q_range={min(indices)},{max(indices)}",
            f"gap_pure_multiplicity={k} required_middle=2",
            f"quartic_subset_sums={len(sums)} height_bits={height.bit_length()}")


# A second computation in orthogonal coordinates uses prefix projections,
# a recursive inverse, and a different choice of four-square witnesses.
def times(c, a):
    return scale(a, c)


def diag(v):
    return [[x if i == j else 0 for j in range(len(v))] for i, x in enumerate(v)]


def pull(g, a):
    return gram(a, g)


def score(a, v):
    return quad(v, a)


def integer(a):
    assert all(v.denominator == 1 for row in a for v in row)
    return [[int(v) for v in row] for row in a]


def inverse(a, positive=True):
    """Divide-and-conquer inverse via a scalar Schur step, checking inertia."""
    if positive:
        assert a == trans(a)
    x = a[0][0]
    assert x > 0 if positive else x != 0
    t = Q(1, x)
    if len(a) == 1:
        return [[t]]
    b, c = a[0][1:], [row[0] for row in a[1:]]
    d = [[v-t*ci*bj for v, bj in zip(row[1:], b, strict=True)]
         for row, ci in zip(a[1:], c, strict=True)]
    h = inverse(d, positive)
    r, s = [dot(b, u) for u in trans(h)], [dot(c, u) for u in h]
    result = [[t+t*t*dot(r, c)] + [-t*v for v in r]]
    return result + [[-t*z] + row for z, row in zip(s, h, strict=True)]


def two_modes(d, linear):
    ell = (2*d-1).bit_length()
    if not linear:
        return 4096*d*ell, 4096*d*ell, 64*d*ell, 2
    m = 8192*d
    b = 1 + isqrt(isqrt(4*m*d-1))
    return m, m*b*b, 20*d, b


def ranks():
    cases, first = 0, []
    for d in range(1, 2001):
        for linear in (False, True):
            m, t, h, b = two_modes(d, linear)
            assert 64*h <= m and Q(5, 4*m)*(2*d + Q(m, 4)) < 1
            assert Q(1, 2) + Q(4*h, m) <= Q(9, 16)
            if linear:
                assert (b-1)**4 < 32768*d*d <= b**4
                assert h == 20*d and t == 8192*d*b*b and b*b <= 225*d
                if d <= 4:
                    first.append((b, d*d*t, h))
            else:
                ell = (2*d-1).bit_length()
                assert 4*m*d <= 2**(14+3*ell)
                assert 5*d*(18+3*ell) <= 2*h
                assert h <= d*m
                # The endpoints r'=0 and r'=d-l suffice by monotonicity.
                for l in {1, d, (1+d)//2}:
                    assert l*m + (d-l)*two_modes(d-l, False)[0] <= d*m
            cases += 1
    assert cases == 4000 and [z[0] for z in first] == [14, 20, 24, 27]
    return f"modes={cases} t2_d1..4_(B,min,H)={first}"


def four_pairs(k):
    """Two-pair lookup, including the case k=0."""
    pairs = {}
    for a in range(isqrt(k)+1):
        for b in range(isqrt(k-a*a)+1):
            u = a*a+b*b
            if k-u in pairs:
                return (a, b) + pairs[k-u]
            pairs[u] = a, b
            if k-u == u:
                return a, b, a, b
    raise AssertionError("no digit decomposition")


def pivot(p, b):
    x, links, unit, n = [], [], 1, p
    while n:
        digit = (n-1) % (b*b) + 1
        n = (n-digit)//(b*b)
        if x:
            links.append((anchor, b))
        anchor = len(x)
        x.append(unit)
        for a in four_pairs(digit-1):
            if a:
                links.append((anchor, a))
                x.append(a*unit)
        unit *= b
    assert x[0] == 1 and dot(x, x) == p and len(x) == len(links)+1
    for j, (k, u) in enumerate(links, 1):
        assert k < j and x[j] == u*x[k] and 1 <= u <= b
    return x, links


def boundary_digits():
    count = 0
    for b in range(2, 25):
        for p in {1, 2, 3, b*b-1, b*b, b*b+1, b**4-1, b**4, b**4+b*b+1}:
            x, _ = pivot(p, b)
            assert b**(2*((len(x)-1)//5)) <= p
            count += 1
    b = 2**2048
    assert pivot(1+b*b+b**4, b)[0] == [1, b, b*b]
    # Just below a radix transition. Forcing b=14 at R=1 violates the bound.
    for k in range(2, 65):
        for r in (Q(k*k)-Q(1, 31), Q(k*k), Q(k*k)+Q(1, 31), Q(1)):
            a = max(2, isqrt(int(r)))
            assert a*a+1 <= 5*r and r <= 4*a*a
    assert count == 206 and 14*14+1 > 5
    return f"boundary_digits={count} wide_bits={(1+b*b+b**4).bit_length()} radix_tests=252"


class Barrier:
    """Orthogonal source basis with Gram D. All costs are bilinear matrices."""
    def __init__(self, lengths, m, target=False):
        self.d = len(lengths)
        self.D = diag(lengths)
        self.m = m
        self.lam = Q(1, 4 if target else 2)
        self.phi = Q(self.d, self.lam)
        self.cap = Q(1 if target else 5, m)
        self.cost = times(0, self.D)
        self.axes = self.zero = self.steps = self.far = 0
        self.exceptions = []
        self.initial = []  # First two axes, including the two candidate scores.

    def decide(self, k, start, read, change):
        # k is the squared length of this unnormalised output axis.
        m, d = self.m, self.d
        shift = Q(4, m)
        old = add(times(self.lam, self.D), self.cost, -1)
        assert tr(mul(inverse(old), self.D)) == self.phi
        shifted = add(old, self.D, shift)
        h = inverse(shifted)
        h2 = pull(self.D, h)
        gap = self.phi - tr(mul(h, self.D))
        assert gap >= shift*tr(mul(h2, self.D)) > 0
        p = add(h, h2, Q(1, gap))
        v = [0]*d
        spent = 0
        for j in range(start, d):
            assert k <= self.cap*self.D[j][j]
            value = read(j)
            a, rem = divmod(value.numerator, value.denominator)
            theta = Q(rem, value.denominator)
            before = score(p, v)
            v[j] = theta
            left = score(p, v)
            v[j] = theta-1
            right = score(p, v)
            assert (1-theta)*left+theta*right == before+theta*(1-theta)*p[j][j]
            take = a+int(bool(rem) and right < left)
            if self.axes < 2:
                self.initial.append((k, value, take, left, right))
            v[j] = value-take
            change(j, take)
            assert [read(t) for t in range(start, j+1)] == v[start:j+1]
            spent += Q(k, 4)*p[j][j]
            assert k*score(p, v) <= spent <= Q(self.cap*tr(mul(p, self.D)), 4)
            self.steps += 1
            self.far += int(abs(v[j])*2 > 1)
            if abs(v[j])*2 > 1:
                assert min(left, right) < max(left, right)
                self.exceptions.append((self.axes+1, j+1, value, take))
        bound = Q(self.cap*tr(mul(p, self.D)), 4)
        assert k*score(p, v) <= bound < 1
        self.cost = add(self.cost, outer(v), k)
        self.lam += shift
        now = add(times(self.lam, self.D), self.cost, -1)
        new_phi = tr(mul(inverse(now), self.D))
        assert new_phi == self.phi-gap + Q(k*score(h2, v), 1-k*score(h, v))
        assert new_phi < self.phi and self.lam <= Q(9, 16)
        self.phi = new_phi
        self.axes += 1
        self.zero += int(not any(v))


def factor(lengths, r, linear, exceptional=None, shear=True):
    """G=R^t D R, R unit upper triangular. No numerical orthogonalisation."""
    d, D = len(r), diag(lengths)
    g = integer(pull(D, r))
    invr = inverse(r, False)
    assert mul(r, invr) == eye(d)
    m, t, h, b0 = two_modes(d, linear)
    # In primal order z_(d-i)=1/D_i and q_(d-i)=1/min(D_i,...).
    floors = [min(lengths[i:]) for i in range(d)]
    assert min(floors) >= t
    assert prod(Q(p, f) for p, f in zip(lengths, floors, strict=True)) <= d**d
    barrier = Barrier(lengths, m)
    rem, out, anchors, bases = g, [], [], []
    for i, base in enumerate(floors):
        p = rem[i][i]
        assert 1 <= p <= lengths[i]
        b = max(2, isqrt(int(Q(base, m))))
        assert b >= b0 and m*(b*b+1) <= 5*base
        bases.append(b)
        x, links = pivot(p, b)
        assert len(out) + len(x) <= h
        c = rem[i][:]
        c[i] = 0
        # A deliberately very bad affine lift. It can have unbounded norm.
        y = [c[:]] + [[0]*d for _ in links]
        if shear and i+1 < d:
            wrong = (-1)**i * (2**171 + i)
            y[1][-1] += wrong
            y[0][-1] -= wrong*x[1]
        old = barrier.cost
        for u in range(len(x)-1, 0, -1):
            # span of preceding relations is x[:u]^perp in the prefix.
            pref = dot(x[:u], x[:u])
            hat = [-Q(x[u]*z, pref) for z in x[:u]] + [1]
            k = 1+Q(x[u]**2, pref)
            parent, mult = links[u-1]
            assert dot(hat, hat) == k == hat[u]-mult*hat[parent]
            assert dot(hat, x[:u+1]) == 0 and k <= b*b+1

            def read(j):
                w = [sum(hat[a]*y[a][l] for a in range(u+1)) for l in range(d)]
                return Q(dot(w, [row[j] for row in invr]), k)

            def change(j, a):
                y[u][j] -= a
                y[parent][j] += mult*a

            barrier.decide(k, i+1, read, change)
        assert [dot(x, a) for a in trans(y)] == c
        err = [[v-Q(xa*z, p) for v, z in zip(row, c, strict=True)]
               for row, xa in zip(y, x, strict=True)]
        assert gram(err) == pull(add(barrier.cost, old, -1), r)
        for row, z in zip(y, x, strict=True):
            row[i] = z
        out.extend(y)
        anchors.append(y[0])
        rem = add(rem, gram(y), -1)
        assert not any(any(row) for row in rem[:i+1])
        # Recover the Schur complement via the *inverse's* trailing corner.
        gminus = pull(add(D, barrier.cost, -1), r)
        invfull = inverse(gminus)
        if i+1 < d:
            trail = [row[i+1:] for row in invfull[i+1:]]
            assert inverse(trail) == [row[i+1:] for row in rem[i+1:]]
    assert gram(out) == g and len(out) == d + barrier.axes
    assert all(type(v) is int for row in out for v in row)
    left = integer(inverse(anchors, False))
    assert mul(left, anchors) == eye(d)
    if exceptional is not None:
        assert barrier.exceptions == exceptional
        path = [(k, value, take) for k, value, take, _, _ in barrier.initial]
        k1, k2 = Q(152917, 87381), Q(87381, 21845)
        assert path == [(k1, Q(-25600, 152917), 0), (k1, Q(43690496, 152916995), 0),
                        (k2, Q(-25600, 87381), 0), (k2, exceptional[0][2], 1)]
        left, right = barrier.initial[-1][-2:]
        assert 25000000*(left-right) > left+right > 0
        assert [sum(z[i]**2 for z in out[j:]) for i, j in enumerate((0, 10, 30))] == [
            152917, 1999997, 4174616]
    return out, (d, len(out), barrier.axes, barrier.zero, barrier.steps,
                 barrier.far, tuple(bases))


def sweeps():
    result, bits = [], 0
    for d in range(1, 6):
        for lin in (False, True):
            m, t, _, b = two_modes(d, lin)
            # A2 blocks with Gram [[4h,-2h],[-2h,4h]] followed by
            # larger blocks. Their dual norms are (a^2+ab+b^2)/(3h).
            # The largest dual record is 1/(3*ceil(T/3)), exact at 3 | T.
            r, shear = eye(d), eye(d)
            lengths = []
            for i in range(0, d, 2):
                h = ((t+2)//3)*4**(i//2)
                if i+1 < d:
                    lengths.extend((4*h, 3*h))
                    r[i][i+1] = Q(-1, 2)
                else:
                    lengths.append(t if d == 1 else 6*h+5)
            for i in range(d):
                for j in range(i+1, d):
                    shear[i][j] = (-1)**(i+j)*(2**(97+13*i+9*j)+17*j+i)
            rr = mul(r, shear)
            got, info = factor(lengths, rr, lin)
            assert info[-1][0] == b and info[1] <= two_modes(d, lin)[2]
            bits = max(bits, max(abs(x).bit_length() for z in gram(got) for x in z))
            result.append(info)
    assert len(result) == 10 and bits == 372
    exact_min = []
    for d in (3, 4, 5):
        for lin in (False, True):
            # Every last nonzero coordinate has cost at least d^2*T,
            # and the first basis vector attains equality. In each dual projection, the
            # first nonzero covector coordinate gives the shortest bound.
            t = two_modes(d, lin)[1]
            lengths = [d*d*t*(i+1) for i in range(d)]
            r = eye(d)
            for i in range(d):
                for j in range(i+1, d):
                    r[i][j] = 2**(65+3*i+j) + Q((-1)**j*(11*i+7*j+5), 64)
            got, info = factor(lengths, r, lin)
            assert gram(got)[0][0] == d*d*t
            exact_min.append(info)
    assert len(exact_min) == 6
    assert all(z[3] and z[2] >= z[3] for z in result)
    assert sum(z[2]-z[3] for z in result) > 0
    # A reachable non-nearest decision within the row lemma. The first
    # update shifts lambda, so the second potential really is admissible.
    a = Barrier([4096]*2, 16384)
    for row in [[Q(1, 3), Q(1, 3)], [Q(1, 3), Q(1, 2)-Q(1, 2**20)]]:
        a.decide(1, 0, row.__getitem__, lambda j, n: row.__setitem__(j, row[j]-n))
    assert a.far == 1 and row[1] < -Q(1, 2) and a.phi < 4
    # A complete admissible Gram example, as well as the two-row test.
    p, z = 152917, 3413320
    f = 2000000 - Q(10000, p)
    r = [[1, Q(100, p), 0], [0, 1, Q(z, f)], [0, 0, 1]]
    lengths = [p, f, 10**7-Q(z*z, f)]
    assert two_modes(3, False)[0] == 36864 < p < f < lengths[2]
    witness = [(2, 3, Q(6681019576832, 13362039940095), 1)]
    got, bad = factor(lengths, r, False, witness)
    assert gram(got) == [[p, 100, 0], [100, 2000000, z], [0, z, 10**7]]
    plain, plain_stats = factor(lengths, r, False, witness, shear=False)
    assert (plain, plain_stats) == (got, bad)
    assert bad == (3, 44, 41, 15, 37, 1, (2, 7, 10))
    assert sum(z[2] for z in result) == sum(z[1]-z[0] for z in result)
    assert 2*witness[0][2] < 1
    assert pivot(p, 2)[0] == [2**j for j in range(8)] + [256, 256]
    return (f"flags={len(result)} exact_minima={len(exact_min)} max_bits={bits} "
            f"two_axis_far={a.far}",
            f"rows={bad[1]} axes={bad[2]} zero={bad[3]} decisions={bad[4]} "
            f"far={bad[5]} bases={bad[6]} axis=2 column=3 theta={witness[0][2]} take=1")


def pullback():
    n, t = 3, two_modes(3, True)[1]
    s = n*t
    # R^t D R = s * (A2 plus <4>), with two extra opposite columns and zero.
    r = [[1, Q(-1, 2), 0], [0, 1, 0], [0, 0, 1]]
    a = [[2, -1, 0], [-1, 2, 0], [0, 0, 4]]
    c = [[1, 0, 0, 2**312, -2**312, 0], [0, 1, 0, -5, 5, 0], [0, 0, 1, 3, -3, 0]]
    out, _ = factor([2*s, Q(3*s, 2), 4*s], r, True)
    assert gram(mul(out, c)) == times(s, pull(a, c))
    # The two opposite columns and the zero column survive as relations.
    assert all(v[-1] == 0 and v[-2] == -v[-3] for v in mul(out, c))
    assert s == 42467328 and len(out) == 37
    return f"rank=3 columns=6 linear_s={s} rows={len(out)}"


def descent():
    # Three genuine dual-flag failures and a strict extra rank drop.
    # Columns 3,4 disappear together with the first two. The last
    # coordinate has a very different metric at the next restriction.
    a, b, c = 2**83, 2**71, 2**59
    source = [[1, 0, q*a, 0, 0, 0, 0] for q in (-1, 1)]
    source += [[0, 1, 0, q*b, 0, 0, 0] for q in (-1, 1)]
    source += [[0, 0, 0, 0, 1, 0, q*c] for q in (-1, 0, 1)]
    source += [[0, 0, 0, 0, 0, 1, -q*c] for q in (-1, 0, 1)]
    source += [[0]*6+[1]]*4 + [[0]*7]
    # Densify the coordinate system, leaving the lattice unchanged.
    v = eye(7)
    for i in range(16):
        j, k = i % 7, (i+1) % 7
        v[j] = [x+(2**(i+1)+1)*y for x, y in zip(v[j], v[k], strict=True)]
    vi = integer(inverse(v, False))
    assert mul(vi, v) == eye(7)
    original = mul(source, v)
    old = gram(original)
    kept, charges = [], []
    active = original
    for idx, (start, r, l, scale, new) in enumerate(((0, 7, 2, 2, 3), (4, 3, 2, 3, 1),
                                                     (6, 1, 1, 4, 0))):
        local = mul(active, vi)
        assert all(not any(row[:start]) for row in local)
        g = gram([row[start:] for row in local])
        assert g == diag([g[j][j] for j in range(r)])
        assert all(g[j][j] >= scale for j in range(l, r))
        assert g[:l] == [row[:l]+[0]*(r-l) for row in times(scale, eye(l))]
        # Diagonal G makes the last l equal shortest primal directions
        # a valid final l-dimensional span in the greedy dual flag.
        u = [row[start:start+l] for row in vi]
        restrict = mul(active, u)
        gu = gram(restrict)
        assert gu == pull(gram(active), u) == times(scale, eye(l))
        mass = [score(inverse(gu), row) for row in restrict]
        hit = [x for x, w in zip(active, mass, strict=True) if w]
        rest = [x for x, w in zip(active, mass, strict=True) if not w]
        assert sum(mass) == l and len(hit) == l*scale < l*two_modes(r, False)[0]
        assert not any(any(row) for row in mul(rest, u))
        assert max((7-j for j, z in enumerate(trans(mul(rest, vi))) if any(z)), default=0) == new
        if new:
            inverse(gram([row[7-new:] for row in mul(rest, vi)]))
        if idx == 2:
            stale = sum(score(inverse(pull(old, u)), row) for row in restrict)
            assert stale == Q(1, c*c+1) != l
        kept.extend(hit)
        charges.append((r, l, len(hit), new))
        assert add(gram(kept), gram(rest)) == old, "DESCENT: missing whole row on quotient"
        active = rest
    assert charges == [(7, 2, 4, 3), (3, 2, 6, 1), (1, 1, 4, 0)]
    assert len(kept) == 14 and not any(any(row) for row in active)
    # Distinguish minimum attained by a row from true dual minimum.
    rows = [[2, 0], [0, 2], [1, 1], [1, -1]]
    inv = inverse(gram(rows))
    assert inv == times(Q(1, 6), eye(2))
    assert min(score(inv, x) for x in rows) == Q(1, 3) > Q(1, 6)
    # Sharp comparison against 1/M, including equality.
    m = two_modes(2, False)[0]
    assert [Q(1, k) > Q(1, m) for k in (m-1, m, m+1)] == [True, False, False]
    return f"(r,l,support,new)={charges} stale_mass={stale} observed_min=1/3 true_min=1/6"


def ideal():
    # Nonprincipal I=(2,1+s) in Z[s], s^2=-5. F=I^-1=(1,(1+s)/2).
    def ring_mul(z, w):
        return z[0]*w[0]-5*z[1]*w[1], z[0]*w[1]+z[1]*w[0]

    i = [(2, 0), (1, 1)]
    f = [(1, 0), (Q(1, 2), Q(1, 2))]
    assert all(x.denominator == 1 for a, b in product(i, f) for x in ring_mul(a, b))
    assert ring_mul((-1, 0), i[0]) == (-2, 0)
    assert ring_mul((Q(1, 2), Q(-1, 2)), i[1]) == (3, 0)
    assert not any(x*x+5*y*y == 2 for x, y in product(range(-2, 3), repeat=2))
    # The two columns of gamma are dual to f for Re(f*x).
    z = [[1, 0], [Q(1, 5), Q(-2, 5)]]
    assert [[ring_mul(a, b)[0] for b in trans(z)] for a in f] == eye(2)
    assert determinant(diag([2, 10])) == 20
    assert abs(determinant(trans(i))) == 2
    assert abs(determinant(mul(inverse(z, False), trans(i)))) == 5
    outsider = (0, Q(1, 5))
    assert all(ring_mul(outsider, u)[0].denominator == 1 for u in i)
    assert ring_mul(outsider, i[0])[1].denominator == 5
    assert ring_mul(outsider, trans(z)[0])[0].denominator == 5
    integer(mul(inverse(trans(i), False), times(20, z)))
    j = integer(mul(inverse(z, False), mul([[0, -5], [1, 0]], z)))
    assert mul(j, j) == times(-5, eye(2))

    def project(a):
        return times(Q(1, 2), add(a, pull(a, j), Q(1, 5)))

    for u in ((1, 0), (0, 1), (-3, 4)):
        g = [dot(u, v) for v in trans(f)]
        images = trans([ring_mul(g, b) for b in trans(z)])
        assert times(2, project(outer(u))) == pull(diag([1, 5]), images)
    for u in (outer([1, 0]), outer([0, 1]), [[0, 1], [1, 0]]):
        integer(times(40, project(u)))
        assert project(project(u)) == project(u)
    h = outer([1, 0])
    e = add(times(2**34, eye(2)), outer([2, 7]))
    e = integer(add(e, add(h, project(h), -1), 40*2**40))
    p = project(e)
    inverse(p)
    assert min(e[0][0], e[1][1]) < 0
    error = add(p, e, -1)
    delta = [[40*round(Q(x, 40)) for x in row] for row in error]
    result = integer(add(add(e, delta), project(delta), -1))
    assert project(result) == p
    inverse(add(result, p, -Q(1, 2)))
    # Odd multiplier obstruction over Z[sqrt(2)], including any signed sums.
    assert {2*a*b % 2 for a, b in product(range(2), repeat=2)} == {0}
    return "ideal_index=2 trace_index=5 dual_basis=-2+3 D=20 projection=preserved odd_s=blocked"


def hamilton():
    # Matrix of left multiplication in the Lipschitz basis.
    def left(q):
        a, b, c, d = q
        return [[a, -b, -c, -d], [b, a, -d, c],
                [c, d, a, -b], [d, -c, b, a]]

    def pairing(rows, i, j):
        return [sum(dot(trans(left(r[i]))[k], r[j]) for r in rows) for k in range(4)]

    a, b = [[1, 2, 1, 0], [0, 1, 0, -2]], [[2, -3, 0, 1], [1, 0, -3, -1]]
    rows = [add(a, b), add(a, b, -1)]*2
    shorter = [times(2, a), times(2, b)]
    assert gram([x+y for x, y in rows]) == gram([x+y for x, y in shorter])
    for i, j in product(range(2), repeat=2):
        assert pairing(rows, i, j) == pairing(shorter, i, j)
    assert pairing(rows, 0, 1) != pairing(rows, 1, 0)
    return f"4->2 h01={pairing(rows, 0, 1)} h10={pairing(rows, 1, 0)}"


def two(g):
    p, c = g[0]
    z = g[1][1]-Q(c*c, p)
    assert z >= p > 0
    return [p, z], [[1, Q(c, p)], [0, 1]]


def targets():
    # Actual barrier lifts in 20 copies, including unused axes, and exact
    # cubic completion. Neither target Gram contains a unit modulo a=6.
    stats = []
    for odd, l in enumerate(([[6, 3], [3, 8]], [[6, 2], [2, 9]])):
        det = 6*l[1][1]-l[1][0]**2
        a = 6
        assert det > a*a and l[0][0] == a
        assert all(gcd(x, a) > 1 for row in l for x in row)
        assert all(score(l, z) % 2 == 0 for z in product(range(2), repeat=2)) == (not odd)
        tl = max(256*4*a*a*det*2, 2*a*two_modes(2, False)[1])
        s = 6*(2*tl//6+1)+1
        assert s % 6 == 1 and s >= 2*tl
        g = times(s, [[4-odd, 1], [1, 10]])
        lengths, r = two(g)
        ri = inverse(r, False)
        v, w = next((v, w) for v, w in product(product(range(6), repeat=2), repeat=2)
                    if dot(v, [dot(row, w) for row in l]) % a == 1)
        blocks = []
        even = g
        if odd:
            unit = [[0, 0], [1, 0]]
            blocks.append(unit)
            even = add(even, pull(l, unit), -1)
        assert all(even[i][i] % 2 == 0 for i in range(2))
        f = [[even[0][0]//2, even[0][1]], [0, even[1][1]//2]]
        for i in range(2):
            u, z = mul(trans([v]), [eye(2)[i]]), mul(trans([w]), [f[i]])
            blocks.append(add(u, z))
            for x in four_pairs(5):
                if x:
                    blocks.extend([times(x, u), times(x, z)])
        assert len(blocks) <= 20
        while len(blocks) < 20:
            blocks.append(times(0, eye(2)))

        def cost():
            out = times(0, g)
            for y in blocks:
                out = add(out, pull(l, y))
            return out

        assert all(x % a == 0 for row in add(g, cost(), -1) for x in row)
        assert cost()[1][1] > g[1][1]
        lens, t = two(l)
        barrier = Barrier(lengths, 1024, target=True)
        for y in blocks:
            for i in (1, 0):
                def read(j):
                    return Q(mul(t, mul(y, ri))[i][j], a)

                def change(j, q):
                    y[i][j] -= a*q

                barrier.decide(a*a*lens[i], 0, read, change)
        assert barrier.lam == Q(13, 32)
        assert pull(barrier.cost, r) == cost()
        inverse(add(g, cost(), -2))
        residual = integer(times(Q(1, a), add(g, cost(), -1)))
        output, _ = factor(*two(residual), False)
        assert add(cost(), gram(output), a) == g
        stats.append((det, s, barrier.axes, len(output)))
    assert stats == [(39, 5750791, 40, 19), (50, 7372807, 40, 26)]
    even_target = [[6, 3], [3, 8]]
    residues = {score(even_target, v) % 2 for v in product(range(2), repeat=2)}
    assert residues == {0} and (3 * 7372807) % 2 not in residues
    return f"(det,s,axes,final_slots)={stats} odd_norm_mod_2=excluded"


def mul15(x, y):
    a, b = x
    c, d = y
    return a*c+15*b*d, a*d+b*c


def pos(x):
    a, b = x
    if a >= 0 and b >= 0:
        return a+b > 0
    if a <= 0 and b <= 0:
        return False
    return a*a > 15*b*b if a > 0 else a*a < 15*b*b


def diff(x, y):
    return x[0]-y[0], x[1]-y[1]


def unit(k):
    v, step = (1, 0), (4, 1 if k > 0 else -1)
    while k:
        if k % 2:
            v = mul15(v, step)
        step = mul15(step, step)
        k = abs(k)//2
    return v


def cut():
    # Negative and positive q, and exact endpoints of the half-open
    # balancing interval. Compare beta^2 with eps^(+-1)*|N(beta)|.
    count = ties = 0
    seen = set()
    for z in product(range(-37, 38), range(-13, 14)):
        if z == (0, 0):
            continue
        h = abs(z[0]**2-15*z[1]**2)
        lo, hi = (4*h, -h), (4*h, h)
        q = 0
        while True:
            v = mul15(z, unit(-q))
            square = mul15(v, v)
            if pos(diff(lo, square)):
                q -= 1
            elif not pos(diff(hi, square)):
                q += 1
            else:
                break
        assert mul15(v, unit(q)) == z
        assert v[0]**2-15*v[1]**2 in (h, -h)
        assert h != 1 or v in ((-1, 0), (1, 0))
        u, v4 = mul15(square, square)
        assert not pos(diff((u, abs(v4)), (31*h*h, 8*h*h)))
        seen.add(q)
        count += 1
        ties += int(lo == square)
    assert ties > 0 and count == 2024 and min(seen) < 0 < max(seen)
    assert Q(Q(8, 49), 1-Q(1, 7**4)) < Q(1, 4)
    # Pure fourth moment identity. This is a false witness if tested
    # without the middle moment. Also test both cuts including R=0.
    k = 2*unit(4)[0]
    assert k == 3842 and diff((k, 0), unit(-4)) == unit(4)
    assert k != 2 and not pos(diff((1, 0), mul15((4*k, 0), unit(-2))))
    for j in (0, 2):
        low, high = (0, 0), (0, 0)
        for index, weight in ((0, 1), (1, -k), (2, 1)):
            term = mul15((-weight, 0), unit(4*(index-j)))
            if index <= j:
                low = diff(low, term)
            else:
                high = diff(high, (-term[0], -term[1]))
        assert low == high
        assert low == ((1, 0) if j == 0 else (0, 0))
    # With an actual gap the two *proposed* tails need not agree.
    # Demand an integral norm on the lower candidate before comparing them.
    gaps = 0
    for j in range(-9, 10):
        for a in range(1, 9):
            low = diff((1, 0), mul15((a, 0), unit(-4)))
            assert low[0]**2-15*low[1]**2 != 0
            assert pos(diff(low, (Q(3, 4), 0)))
            assert pos(diff((low[0], -low[1]), (Q(1, 3), 0))) or pos(
                diff((-low[0], low[1]), (Q(1, 3), 0)))
            assert mul15(unit(4*j), low) == diff(unit(4*j), mul15((a, 0), unit(4*j-4)))
            gaps += 1
    assert gaps == 152 and ties == 84
    return f"balanced={count} boundary_ties={ties} pure_only={k} gap_tests={gaps}"


def moments(z, m):
    a, b = z
    return tuple(a**(m-i)*b**i for i in range(m+1))


def mass(v):
    # Nonnegative integral contraction (a^2-15b^2)^2 times
    # 1 for m=4 and (a^2+15b^2) for m=6.
    if len(v) == 5:
        return v[0]-30*v[2]+225*v[4]
    return v[0]-15*v[2]-225*v[4]+3375*v[6]


def exhaust():
    # Enumerate full multisets, including nonprimitive rows and arbitrary
    # multiplicity, without using the uniqueness theorem as an oracle.
    counts, total_nodes = [], 0
    for m, radius in ((4, 3), (6, 2)):
        orbit = [unit(k) for k in range(-radius, radius+1)]
        orbit = [(-a, -b) if b < 0 else (a, b) for a, b in orbit]
        moments_all = [moments(z, m) for z in orbit]
        all_v = tuple(map(sum, zip(*moments_all)))
        possible = []
        # Upper bounds from nonnegative pure sums, then contraction.
        b = 0
        while b**m <= all_v[-1]:
            a = 1 if not b else 0
            while a**m <= all_v[0]:
                for x in ((a, -a) if b and a else (a,)):
                    v = moments((x, b), m)
                    assert mass(v) == (x*x-15*b*b)**2*(x*x+15*b*b)**((m-4)//2) > 0
                    if mass(v) <= mass(all_v):
                        possible.append((v, (x, b)))
                a += 1
            b += 1
        possible.sort(reverse=True)
        nodes = 0

        def ways(rem, j):
            nonlocal nodes
            nodes += 1
            if not any(rem):
                return 1
            budget = mass(rem)
            if j == len(possible) or budget <= 0 or min(rem[::2]) < 0:
                return 0
            # Required ratio of a pure moment to the budget may not
            # exceed the largest such ratio among remaining rows.
            for u in (0, m):
                if all(rem[u]*mass(v) > budget*v[u] for v, _ in possible[j:]):
                    return 0
            v, _ = possible[j]
            cap = min([budget//mass(v)] + [rem[i]//v[i] for i in range(0, m+1, 2) if v[i]])
            return sum(ways(tuple(x-k*y for x, y in zip(rem, v, strict=True)), j+1)
                       for k in range(cap+1))

        for mask in range(1, 1 << len(orbit)):
            parts = [v for i, v in enumerate(moments_all) if (mask >> i) & 1]
            target = tuple(map(sum, zip(*parts)))
            assert ways(target, 0) == 1, (m, mask)
        counts.append((m, len(possible), (1 << len(orbit))-1))
        total_nodes += nodes
    assert counts == [(4, 7, 127), (6, 16, 31)]
    assert total_nodes == 6668
    return f"(m,candidates,subsets)={counts} search_nodes={total_nodes}"


def height():
    count = 0
    for m in (4, 6):
        rows = [unit(i) for i in range(-5, 6)]
        sums = {(0,)*(m+1)}
        for a in rows:
            w = moments(a, m)
            new = {tuple(x+y for x, y in zip(v, w, strict=True)) for v in sums}
            assert sums.isdisjoint(new)
            sums.update(new)
        h = max(sum(abs(z[k])**m for z in rows) for k in (0, 1))
        assert all(max(map(abs, v)) <= h for v in sums)
        assert len(sums) == 2048 <= (2*h+1)**(m+1)
        count += len(sums)
        # Independent height estimate from epsilon<8 at large N.
        for n in (1, 2, 13, 128):
            base = [moments(unit(j), m) for j in range(n)]
            assert max(comb(m, i)*sum(v[i] for v in base) for i in range(m+1)) <= (
                2**(m+1)*8**(m*(n-1)))
        # The m+1 finite difference gives a relation between distinct
        # rays. Perform a genuine support-reducing integer weight change.
        v = [moments((1, i), m) for i in range(m+2)]
        coeff = [(-1)**i*comb(m+1, i) for i in range(m+2)]
        initial = [abs(x) for x in coeff]
        changed = [x-y for x, y in zip(initial, coeff, strict=True)]
        assert min(changed) == 0 and sum(x > 0 for x in changed) < len(v)
        assert mul([initial], v) == mul([changed], v)
    assert count == 4096
    return f"distinct_subsets={count} height_cases=8 weight_moves=2"

def check_kernel():
    # The kernel Gram determinant equals the pivot for a primitive row.
    cases = 0
    for b in (2, 3, 5, 7):
        for p in range(2, 129):
            x, k = digits(p, b)
            g = mul(k, trans(k))
            _, norms = gs(k, eye(len(x)))
            assert prod(norms) == p <= (b*b+1)**(len(x)-1)
            assert max(norms) <= b*b+1
            if len(k) <= 5:
                assert determinant(g) == p
            cases += 1
    assert cases == 508
    return f"kernel_determinants={cases} radices=2,3,5,7"


def check_diagonal():
    # The Gaussian matrix with upper-right entry i/2 has integer norms.
    # Odd scaling leaves that off-diagonal entry outside the order.
    count = 0
    for a, b, c, d in product(range(-2, 3), repeat=4):
        size = a*a+b*b+c*c+d*d
        for n in (1, 2**64):
            norm = n*size-(a*d-b*c)
            assert isinstance(norm, int) and 2*norm >= (2*n-1)*size
            count += 1
    assert count == 1250 and all(Q(s, 2).denominator == 2 for s in (1, 3, 2**65+1))
    return f"Gaussian_norms={count} odd_scales_rejected=3"


# Recovery of cliques and comparison with all signed factors.
def forward_check(deg_x, deg_y, f):
    """Nonnegative Newton coefficients for a polynomial in two nonnegative
    integer variables. Check a redundant (vanishing) difference in each.
    """
    table = [[f(i, j) for j in range(deg_y + 2)] for i in range(deg_x + 2)]
    for a in range(deg_x + 2):
        row = table[0]
        for b in range(deg_y + 2):
            if a > deg_x or b > deg_y:
                assert row[0] == 0
            else:
                assert row[0] >= 0, (a, b, row[0])
            row = [z-y for y, z in zip(row, row[1:])]
        table = [[z-y for y, z in zip(first, second)]
                 for first, second in zip(table, table[1:])]


def universal_bounds():
    # d = 4^t, s = 7t. Only integer powers and polynomial inequalities.
    T = 1024
    d, s = 4**T, 7*T
    assert s**64 <= 2**T and (T+1)**64 <= 2*T**64
    assert d >= 512*T*s and (T+1)**2 <= 4*T*T
    # Bound the two possible exponents Z for r >= 3.
    # y is s-2r (small intersections) or s-r (cross edges).
    forward_check(2, 1, lambda x, y:
                  (2*(x+3)+y+8)*(x+1) - 4*comb(x+3, 2))
    forward_check(2, 1, lambda x, y:
                  (x+3+y+8)*(x+1) - (x+3)**2)
    # x=t-T, y=r-3. Tail on the base-two log scale multiplied by 32.
    forward_check(1, 1, lambda x, y:
                  (4*(x+T)-64)*(y+1) - (x+T)*(y+3))
    assert T >= 8 and 2**(T//8)-1 >= 1
    # Union bound for duplicates and for the first type of extra clique.
    forward_check(2, 0, lambda x, y:
                  127*7*(x+T)**2 - 64*9*(x+T))
    forward_check(2, 0, lambda x, y:
                  63*comb(7*(x+T), 2) - 64*(2+14*(x+T)**2+(x+T)))
    # In the second case y=b-1; (b-1)(4t-b) >= 0 for b <= 7t/2.
    forward_check(1, 2, lambda x, y:
                  (7*(x+T)-(1+y))*(1+y) - (4+2*(1+y))*(x+T)
                  - (x+T-1)*(1+y) - y*(4*(x+T)-(1+y)))
    forward_check(1, 1, lambda x, y:
                  8*(x+T-1)*(y+1) - 16 - 5*(x+T)*(y+1))
    # Bound 2*2^-t + sum_b 2^(-tb/2) at the left endpoint.
    v = 2**(T//2)
    assert 4*(v-1) + 2*v*v < v*v*(v-1)
    # Short signed factors. m >= d^2/(256 s^2) and ms >= 2td.
    m = d*d // (128*s*s)
    assert d*d >= 256*s*s and 256*m*s*s >= d*d and m*s >= 2*T*d
    assert d >= 256*s and 6*2*16 < 256 and 4*T <= s
    assert 4*(1 << 16)*49 == 12845056
    return T, 2*T, s, 7, 128, 256, 12845056


def clique_controls(mutate_gram):
    # Exhaust both clean cases and false cliques. The trace is held fixed
    # when the optional mutation corrupts one off-diagonal support bit.
    d, s, m = 6, 3, 3
    sets = tuple(combinations(range(d), s))
    pairs = tuple(set(combinations(S, 2)) for S in sets)
    grams = set()
    ambiguous = good = 0
    for indices in combinations(range(len(sets)), m):
        edges = set().union(*(pairs[i] for i in indices))
        recovered = {i for i, E in enumerate(pairs) if E <= edges}
        assert set(indices) <= recovered
        if len(recovered) > m:
            ambiguous += 1
            continue
        G = {(a, b): int(a == b) + sum(a in sets[i] and b in sets[i]
                                      for i in indices)
             for a in range(d) for b in range(a, d)}
        if mutate_gram and not good:
            G[min(edges)] = 0
        assert sum(G[a, a] for a in range(d)) == d + m*s
        decoded = {i for i, E in enumerate(pairs) if all(G[e] > 0 for e in E)}
        assert decoded == set(indices), "Gram lost a planted clique at fixed trace"
        grams.add(tuple(G.values()))
        good += 1
    assert len(grams) == good
    return len(sets), good+ambiguous, good, ambiguous, len(grams)


def moments_and_signs():
    # Compare explicit summation with hypergeometric sums including truncation.
    cases = visits = total = 0
    for s in range(3, 7):
        d = 2*s
        for a in [0] + list(range(s//2+1, s)):
            L = a or s//2
            F = (set(product(range(a), range(a, s))) if a else
                 set(combinations(range(s), 2)))
            direct = 0
            for Y in combinations(range(d), s):
                visits += 1
                z = sum(i in Y and j in Y for i, j in F)
                direct += 1 << (z if sum(i < s for i in Y) <= L else 0)
            formula = 0
            for i in range(a+1):
                for j in range(s-a+1):
                    z = i*j if a else comb(i+j, 2)
                    mult = comb(a, i)*comb(s-a, j)*comb(d-s, s-i-j)
                    formula += mult << (z if i+j <= L else 0)
            assert direct == formula
            total += direct
            cases += 1
    signed = 0
    for n in range(1, 5):
        xs = [x for x in product(range(-2, 3), repeat=n)
              if sum(z*z for z in x) <= 5]
        assert all(sum(abs(z) for z in x) <= 5 for x in xs)
        assert len(xs) <= 2**5 * comb(n+5, 5)
        signed += len(xs)
    return cases, visits, total, signed


# Lattice alphabets, specialization, cyclotomic identities and shorter pivots.
PAIR_DEGREES = tuple(range(2, 25))
PHASE_CASES = ((3, 31), (4, 65), (6, 157))
BASES = (4, 5, 8, 9)

def count_control():
    letters = ((0, 0), (1, 1), (1, -1), (2, 0))
    # D maps the lattice coordinates below into a parity lattice.
    rows = [(i, ((x+y)//2, (x-y)//2)) for i in range(4) for x, y in letters]
    def transform(v):
        return v[0]+v[1], v[0]-v[1]
    assert sum(sum(a*a for a in transform(v)) for _, v in rows) == 32
    distinct = set()
    for choices in product(range(4), repeat=4):
        col = [int(k % 4 == choices[i]) for k, (i, _) in enumerate(rows)]
        assert sum(t*t for t in col) == 4
        cross = tuple(transform(tuple(sum(col[k]*v[j] for k, (i, v) in enumerate(rows)
                                          if i == slot) for j in range(2))) for slot in range(4))
        assert cross == tuple(letters[j] for j in choices)
        distinct.add(cross)
    assert len(distinct) == 256
    cols = [c for c in product(range(-2, 3), repeat=4) if sum(a*a for a in c) == 4]
    assert len(cols) == 24 and all(sum(map(abs, c)) <= 4 for c in cols)
    u = 1740
    assert u*u < 2**u and (2**(u//16))*comb(u+u//16, u//16) <= 2**(u//2)
    assert 34*3 < 2**7 and 12*2**(288*(4+2)) < 2**u
    return len(distinct), len(cols), u-1728


def segre_control():
    active = [(i, j) for i, j in product(range(4), repeat=2) if i//2 == j//2]
    fibers = {}
    for a, (i, j) in enumerate(active):
        for b, (k, l) in enumerate(active[:a+1]):
            key = tuple(sorted((i, k))), tuple(sorted((j, l)))
            fibers.setdefault(key, []).append((a, b))
    assert sorted(map(len, fibers.values())) == [1]*32 + [2]*2
    cross = 0
    for pairs in fibers.values():
        for a, b in pairs:
            i, j = active[a]
            k, l = active[b]
            if i//2 != k//2:
                cross += 1
                assert len(pairs) == 1
            if i == k or j == l:
                assert len(pairs) == 1
    assert cross == 16
    return sum(map(len, fibers.values())), len(fibers), cross


def order_control():
    # 1 + 7 (m sqrt(2) - floor(m sqrt(2)))^2. Write candidates a+b*m*sqrt(2).
    for m in range(16, 272):
        f = isqrt(2*m*m)
        const = 1 + 7*(f*f+2*m*m)
        cross = -7*f
        possible = []
        for q in range(1+const//(2*m*m)):
            aa = const - 2*m*m*q
            if aa*q >= cross*cross:
                possible.append(q)
                assert aa+2*f*cross+f*f*q == 1 and cross+f*q == 0
        assert possible == [7], "the specialized quadratic data did not recover diag(1,7)"
    assert all(sum(t*t for t in row) != 7 for row in product(range(-2, 3), repeat=3))
    assert 1+1+1+2**2 == 7
    return 256, possible[0], 5


def primes_of(n):
    out = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            out.append(p)
            n //= p
            assert n % p != 0, "conductor must be squarefree"
        p += 1
    if n > 1:
        out.append(n)
    return out


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def divide(a, b):
    assert b[-1] == 1
    a = trim(list(a))
    q = [0]*max(0, len(a)-len(b)+1)
    while len(a) >= len(b):
        k = len(a)-len(b)
        q[k] = a[-1]
        for i, c in enumerate(b):
            a[k+i] -= q[k]*c
        trim(a)
    return trim(q), a


def cyclotomic(n):
    table = {}
    for d in range(1, n+1):
        if n % d:
            continue
        poly = [-1]+[0]*(d-1)+[1]
        for t, factor in table.items():
            if d % t == 0:
                poly, remainder = divide(poly, factor)
                assert not remainder
        table[d] = poly
    return table[n]


class Cyclo:
    def __init__(self, n):
        self.n = n
        self.mod = cyclotomic(n)

    def monomials(self, terms):
        a = [0]*self.n
        for power, coeff in terms:
            a[power % self.n] += coeff
        return divide(a, self.mod)[1]

    def mul(self, a, b):
        c = [0]*(len(a)+len(b))
        for k, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    c[k+j] += x*y
        return divide(c, self.mod)[1]

    def power(self, a, e):
        u = [1]
        for _ in range(e):
            u = self.mul(u, a)
        return u


def gauss_control(mutate):
    # alpha = 1 + 2e*zeta_e in each of the imaginary quadratic cyclotomic fields.
    identities = crt_pairs = local_checks = leading = 0
    for e, n in PHASE_CASES:
        assert n == 1+2*e*{3:-1, 4:0, 6:1}[e]+4*e*e and n % (2*e) == 1
        factors = primes_of(n)
        assert prod(factors) == n
        logs = {}
        for p in factors:
            root = (-pow(2*e, -1, p)) % p
            logs[p] = {pow(root, k, p):k for k in range(e)}
            assert len(logs[p]) == e and pow(root, e, p) == 1
            for a in range(1, e):
                if gcd(a, e) != 1:
                    continue
                for h in range(1, e):
                    k = ((h*pow(a, -1, e)) % e)*((p-1)//e)
                    weights = [pow(x, -k, p) for x in range(1, p)]
                    for l in range(k+1):
                        coeff = sum(w*comb(x, l) for x, w in enumerate(weights, 1)) % p
                        assert (coeff != 0) == (l == k), "wrong first Gauss-sum coefficient"
                        local_checks += 1
                    leading += 1
        cls = {x:sum(logs[p][pow(x, -(p-1)//e, p)] for p in factors) % e
               for x in range(1, n) if gcd(n, x) == 1}
        assert cls[n-1] == 0
        assert all(sum(v == i for v in cls.values())*e == len(cls) for i in range(e))
        rn = Cyclo(n)
        tot = rn.monomials((x, 1) for x in cls)
        assert tot == [(-1)**len(factors)]
        for i in range(e):
            for j in range(e):
                corr = rn.monomials((x-y, 1) for x in cls for y in cls
                                    if (cls[y]-cls[x]) % e == (j-i) % e)
                assert corr == [n*int(i == j)+(1-n)//e], "period autocorrelation"
                crt_pairs += 1
        r = Cyclo(e*n)
        alpha = r.monomials([(0, 1), (n, 2*e)])
        bar = r.monomials([(0, 1), (-n, 2*e)])
        assert r.mul(alpha, bar) == [n]
        for h in range(1, e):
            tau = r.monomials((e*x+n*h*v, 1) for x, v in cls.items())
            conjugate = r.monomials((-e*x-n*h*v, 1) for x, v in cls.items())
            assert r.mul(tau, conjugate) == [n], "Gauss norm"
            lhs = r.power(tau, e)
            exponent = e-h if mutate and (e, h) == (4, 1) else h
            rhs = r.mul(r.power(alpha, exponent), r.power(bar, e-exponent))
            units = (r.monomials([(n*j, sign)]) for j in range(e) for sign in (1, -1))
            assert any(r.mul(rhs, unit) == lhs for unit in units), \
                f"GAUSS: wrong conjugate-ideal exponent in Gauss factorization, e={e}, h={h}, N={n}"
            identities += 1
    assert identities == 10 and crt_pairs == 61 and leading == 26
    assert local_checks == sum(2*sum(1+h*((p-1)//e) for h in range(1, e))
                               for e, n in PHASE_CASES for p in primes_of(n))
    return (len(PHASE_CASES), identities, crt_pairs), (local_checks, leading)


def freq_control():
    count = 0
    for e in PAIR_DEGREES:
        # The integer sum s indexes a power of the moving transcendental phase.
        for s in range(2, 2*e-1):
            columns = {}
            for h in range(1, e):
                k = s-h
                if not h <= k < e:
                    continue
                v = [0]*e
                v[0] += 1
                v[s % e] += 1
                v[h] -= 1
                v[k] -= 1
                columns[h] = v
                count += 1
            for h, v in columns.items():
                assert v[h] == (-2 if h+h == s else -1)
                assert all(not c[h] for j, c in columns.items() if j != h)
    assert count == comb(25, 3)
    # Flat t_h=1 makes W a permutation matrix. Test the Fourier formula mod 11.
    e, p, rho = 5, 11, 3
    assert pow(rho, e, p) == 1 and rho != 1
    W = [[sum((pow(rho, -h*j, p)-1)*pow(rho, -h*i, p)
              for h in range(1, e))*pow(e, -1, p) % p for i in range(1, e)]
         for j in range(1, e)]
    assert W == [[int(i+j == e) for i in range(1, e)] for j in range(1, e)]
    assert all(sum(x != 0 for x in row) == 1 for row in W)
    return len(PAIR_DEGREES), count, comb(e-1, 2)


def three(n):
    # Descending first square, then exact two-square search.
    for x in range(isqrt(n), -1, -1):
        m = n-x*x
        for y in range(1+isqrt(m)):
            z = isqrt(m-y*y)
            if z*z == m-y*y:
                return [x, y, z]
    return None


def short_pivot(p, b):
    assert b >= 4 and p >= 1
    a = 1
    while b**(2*a) <= p:
        a += 1
    prefix = [1]+[b**i//2 for i in range(1, a)]
    if a >= 3:
        for v, w in product((0, 1), repeat=2):
            trial = prefix.copy()
            trial[1] += v
            trial[2] += w
            rem = p-sum(t*t for t in trial)
            if rem % 4 in (1, 2):
                prefix = trial
                break
        else:
            raise AssertionError("missing two-coordinate parity adjustment")
        tail = three(rem)
        assert tail is not None
    else:
        rem = p-sum(t*t for t in prefix)
        for t in range(isqrt(rem)+1):
            rest = three(rem-t*t)
            if rest is not None:
                tail = [t]+rest
                break
        else:
            raise AssertionError("four-square witness")
    x = prefix+[z for z in tail if z]
    assert x[0] == 1 and sum(z*z for z in x) == p
    assert len(x) <= a+(3 if a >= 3 else 4)
    assert b**(2*a-2) <= p < b**(2*a)
    running = 1
    det = Q(1)
    for z in x[1:]:
        kappa = 1+Q(z*z, running)
        assert kappa <= 17*b*b
        det *= kappa
        running += z*z
    assert det == p
    return x, a


def pivot_control():
    pivots = tails = axes = 0
    for b in BASES:
        for p in range(1, 4097):
            x, a = short_pivot(p, b)
            pivots += 1
            tails += int(a >= 3)
            axes += len(x)-1
    assert pivots == 16384 and tails == sum(max(0, 4097-b**4) for b in BASES)
    assert pivots < axes <= 6*pivots
    return pivots, tails, axes


def affine_control():
    # A reversed dual flag with diagonal pivots in decreasing primal order of index.
    d = 3
    M = 2**20*20*d
    assert 3**30 > 4*M*d
    B = 4
    T = M*B*B
    R = 16*T
    G = [[R, R//3+1, -R//5+3], [R//3+1, 2*R, R//4-7], [-R//5+3, R//4-7, 4*R]]
    D = inv(G)
    Y = eye(d)[::-1]
    hats_y, z = gs(Y, D)
    # Strictly increasing z ensures that in each projection the first basis
    # vector is shortest, by looking at the last nonzero integer coefficient.
    assert z[0] < z[1] < z[2] == Q(1, R) <= Q(1, T)
    S = [[Q(0)]*d for _ in range(d)]
    active = [row.copy() for row in G]
    out = []
    first = []
    lam = Q(1, 2)
    delta = Q(16, M)
    axes = 0

    def axpy(v, c, w):
        return [x+c*y for x, y in zip(v, w, strict=True)]

    def barrier(a):
        return inv(add(scale(G, a), S, -1))

    for i in range(d):
        j = d-1-i
        p = active[0][0]
        assert isinstance(p, int) and 0 < p <= Q(1, z[j])
        q = max(z[:j+1])
        b = isqrt(1//(M*q))
        x, _ = short_pivot(p, b)
        h = len(x)
        first.append(len(out))
        c = [0]*(i+1)+active[0][1:]
        block = [[0]*i+[val]+(active[0][1:] if k == 0 else [0]*j)
                 for k, val in enumerate(x)]
        base = [[0]*i+[val]+[Q(val*t, p) for t in active[0][1:]] for val in x]
        kernel = [[(-x[k] if l == 0 else int(k == l)) for l in range(h)] for k in range(1, h)]
        hats, kap = gs(kernel, eye(h))
        assert prod(kap) == p and max(kap) <= 17*b*b
        S0 = S
        for k in reversed(range(h-1)):
            if not j:
                continue
            axes += 1
            phi = tr(mul(barrier(lam), G))
            assert phi <= 2*d
            shifted = barrier(lam+delta)
            drop = phi-tr(mul(shifted, G))
            assert drop > 0
            test = add(shifted, mul(mul(shifted, G), shifted), Q(1, drop))
            v = [Q(0)]*d
            for l in reversed(range(j)):
                row = mv(trans(add(block, base, -1)), hats[k])
                xi = Q(dot(row, mv(D, hats_y[l])), kap[k]*z[l])
                floor = xi.numerator//xi.denominator
                options = [floor] if xi == floor else [floor, floor+1]
                choices = []
                for m in options:
                    w = axpy(v, kap[k]*(xi-m), hats_y[l])
                    choices.append((Q(quad(w, test), kap[k]), m, w))
                score, m, v = min(choices)
                # Use an integer coordinate vector rather than changing the ambient metric.
                delta_block = outer(kernel[k], [int(t) for t in Y[l]])
                block = add(block, delta_block, -m)
            assert v == mv(trans(add(block, base, -1)), hats[k])
            assert score <= Q(17, 4*M)*tr(mul(test, G)) < 1
            S = add(S, outer(v), Q(1, kap[k]))
            lam += delta
            assert tr(mul(barrier(lam), G)) <= phi
        assert mv(trans(block), x) == axpy(c, p, [int(v) for v in eye(d)[i]])
        assert S == add(S0, gram(add(block, base, -1)))
        out.extend(block)
        assert len(out) <= 20*d and lam < 1
        full = add(G, gram(out), -1)
        assert all(full[k] == [0]*d for k in range(i+1))
        active = [row[i+1:] for row in full[i+1:]]
        expected = add(G, S, -1)
        for _ in range(i+1):
            expected = schur(expected, 1)
        assert active == expected, "Schur identity failed in the original metric"
    assert gram(out) == G, "the exact integer factor does not reconstruct the input"
    assert all(type(x) is int for row in out for x in row)
    assert all(out[first[i]][i] == 1 and not any(out[first[i]][:i]) for i in range(d))
    assert axes == first[-1]-(d-1) and axes > 0
    return d, M, T, len(out), axes, G[0][0]


def psd2(a, b, c):
    return a >= 0 and c >= 0 and a*c >= b*b


def pack_control():
    # G0 = [[2,1],[1,1]], t = 8. Its inverse is [[1,-1],[-1,2]].
    traces = []
    for a, b, c in product(range(8, 25), range(-17, 18), range(4, 13)):
        if psd2(a-8, b-4, c-4) and psd2(24-a, 12-b, 12-c):
            traces.append(a-2*b+2*c)
    assert min(traces) == 8 and max(traces) == 24
    # Bounds on base-two logs for Gram volume and factor count, using integers even at huge ranks.
    d = 2**1024
    t = d*1024//32768
    J = 3*256*t
    dim = d*(d+1)//2
    lo = (1024-5-4-512)*dim-1
    hi = (2+2*d)*J
    assert t == 2**1019 and lo > hi
    d = 2**4096
    t = 2**(4096+64)
    J, H = 3*256*t, 20*d
    assert 3*(H+J) < H*2**72 and 4*J <= H*(2**36-1)**2
    lo2 = (4096+64-4-2048)*(d*(d+1)//2)-1
    hi2 = 72*H+36*H*d
    assert lo2 > hi2
    return len(traces), max(traces), int(lo > hi), int(lo2 > hi2)


# Independent enumerations and local checks, including composite degrees.
# Fixed cases. PHI lists coefficients in ascending order. alpha = 1 + b*zeta_e.
FIELDS = (
    (4, -8, 65, (5, 13), (1, 0, 1)),
    (6, -12, 133, (7, 19), (1, -1, 1)),
    (8, -64, 16777217, (97, 257, 673), (1, 0, 0, 0, 1)),
    (9, -18, 34018057, (991, 34327), (1, 0, 0, 1, 0, 0, 1)),
    (12, 24, 331201, (13, 73, 349), (1, 0, -1, 0, 1)),
)
DEGREES = (*range(3, 37), 40, 48, 60)
CLIQUE = ((6, 3, 4), (7, 4, 3))
SIGNED = ((2, 3, 9), (3, 2, 8), (3, 3, 7))
ENDPOINTS = (1024, 1025, 2048)
RADICES = (4, 5, 7, 11)
P_LIMIT = 8192


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p) + 1))


def det(A):
    """Fraction-free elimination with exact divisibility checks."""
    a = [list(v) for v in A]
    n = len(a)
    assert n and all(len(v) == n for v in a)
    sign = prev = 1
    for j in range(n-1):
        r = next((i for i in range(j, n) if a[i][j]), None)
        if r is None:
            return 0
        if j != r:
            sign = -sign
            a[j], a[r] = a[r], a[j]
        for i in range(j+1, n):
            for k in range(j+1, n):
                val = a[i][k]*a[j][j] - a[i][j]*a[j][k]
                assert val % prev == 0
                a[i][k] = val // prev
        prev = a[j][j]
    return sign*a[-1][-1]


def clique_endpoints():
    rs = bs = 0
    for t in ENDPOINTS:
        s, d = 7*t, 4**t
        assert s**64 <= 2**t and (t+1)**64 < 2*t**64
        assert d >= 512*t*s and (t+1)**2 < 4*t*t
        m = d*d//(128*s*s)
        H, L = m//256, m*s+d
        assert 256*m*s*s >= d*d and m*s >= 2*t*d and m <= 2**s
        assert 6*(L+H*d)*16*s <= L*d
        assert 63*comb(s, 2) >= 64*(2*t*s+t+2)
        assert 127*s*t >= 64*9*t
        for r in range(3, s+1):
            if 2*r <= s:
                assert 4*comb(r, 2) <= (s+8)*(r-2)
            assert 4*(r*r//4) <= (s+8)*(r-2)
            # Upper exponent (base 2, times 32), using log_2(s) <= t/64.
            assert t*r + (64-8*t)*(r-2) <= -4*t*(r-2)
            rs += 1
        for b in range(1, (s+1)//2):
            assert 64*(4+2*b)*t + b*t - 63*(s-b)*b + 128 <= -32*t*b
            bs += 1
        for D in (d, d+1, 4*d-1):
            assert 4**t <= D < 4**(t+1)
            assert m*12845056*(2*t)**2 > 256*D**2
    return len(ENDPOINTS), rs, bs, 16*65536*49//4


def clique(d, s, m):
    # Ordered sampling with replacement. Recompute the graph via the Gram.
    rows = tuple(frozenset(x) for x in combinations(range(d), s))
    pairs = tuple(combinations_with_replacement(range(d), 2))
    masks = [tuple(i in x and j in x for i,j in pairs) for x in rows]
    edges = [tuple(i for i,b in enumerate(v) if b and pairs[i][0] != pairs[i][1])
             for v in masks]
    multiplicities = Counter()
    good = dup = fail = tied = near = 0
    for ids in combinations_with_replacement(range(len(rows)), m):
        weight = factorial(m)//prod(factorial(c) for c in Counter(ids).values())
        g = tuple(int(i == j)+sum(masks[x][k] for x in ids)
                  for k,(i,j) in enumerate(pairs))
        plant = set(ids)
        decoded = {x for x,ee in enumerate(edges) if all(g[k] for k in ee)}
        assert plant <= decoded
        if len(plant) != m:
            dup += weight
        elif plant == decoded:
            good += weight
            multiplicities[g] += weight
        else:
            fail += weight
        for y in decoded-plant:
            S = rows[y]
            sizes = [len(rows[x] & S) for x in ids]
            a = max(sizes)
            assert a < s
            if sizes.count(a) > 1:
                tied += weight
            for i in range(m):
                if sizes[i] != a or 2*a <= s:
                    continue
                A = S & rows[ids[i]]
                B = S - A
                total = sum(len(rows[x] & A)*len(rows[x] & B)
                            for k,x in enumerate(ids) if k != i and sizes[k] <= a)
                assert total >= a*(s-a)
                near += weight*int(s-a == 1)
    assert good+dup+fail == len(rows)**m and good*dup*fail*near*tied
    assert set(multiplicities.values()) == {factorial(m)}
    # Small-intersection cover. Every pair uses a different row.
    planted = [set(pair) | {4, 5} for pair in combinations(range(4), 2)]
    assert all(len(x & set(range(4))) == 2 for x in planted)
    assert all(any(set(p) <= x for x in planted) for p in combinations(range(4), 2))
    return good, dup, fail, len(multiplicities), near, tied


def sphere(n, L):
    if n == 0:
        if L == 0:
            yield ()
        return
    r = isqrt(L)
    for first in range(-r, r+1):
        for tail in sphere(n-1, L-first*first):
            yield (first,)+tail


def signed(H, d, L):
    n = H*d
    big = cancel = padded = count = 0
    grams = set()
    for v in sphere(n, L):
        count += 1
        rows = [v[i:i+d] for i in range(0, n, d)]
        assert sum(map(abs, v)) <= L
        big += int(max(map(abs, v)) >= 2)
        padded += int(any(not any(row) for row in rows))
        products = [row[0]*row[1] for row in rows]
        cancel += int(min(products) < 0 < max(products) and not sum(products))
        g = tuple(sum(w[i]*w[j] for w in rows)
                  for i,j in combinations_with_replacement(range(d), 2))
        grams.add(g)
    # Coefficient of q^L in (1+2q+2q^4+...)^n, by an independent recurrence.
    ways = [1]+[0]*L
    for _ in range(n):
        ways = [ways[i]+2*sum(ways[i-j*j] for j in range(1, isqrt(i)+1))
                for i in range(L+1)]
    exact_ball = sum(2**k*comb(n,k)*comb(L,k) for k in range(min(L,n)+1))
    bound = 2**L*comb(n+L,L)
    assert len(grams) <= count == ways[L] <= exact_ball <= bound
    assert big and padded and cancel
    return count, len(grams), big, padded, cancel, exact_ball, bound


def segre_tensor():
    # The lattice M = {(4a-2b,b)}, and R = Z[(1+sqrt5)/2].
    # Normalized trace of (c+d*phi)^2 = (2c^2+2cd+3d^2)/2.
    def norm(c,d):
        return Q(2*c*c+2*c*d+3*d*d,2)
    minimum = None
    half = 0
    for a,b,c,d in product(range(-3,4), repeat=4):
        if not any((a,b,c,d)):
            continue
        val = norm(4*a-2*b,4*c-2*d)+norm(b,d)
        assert val >= 2  # mu(M)*mu(R)/2 = 2
        assert val//1 >= 1
        minimum = min(minimum or val, val)
        half += int(val.denominator == 2)
    # Gram fibers under substitution on the actual product coordinates.
    active = [(i,j) for i in range(8) for j in range(5) if (i<4)==(j<2)]
    def key(u,v):
        return tuple(sorted((u[0],v[0]))),tuple(sorted((u[1],v[1])))
    fibers = Counter(key(u,v) for u,v in combinations_with_replacement(active,2))
    cross = inside = 0
    for u,v in combinations_with_replacement(active,2):
        if (u[0]<4) != (v[0]<4):
            assert fibers[key(u,v)] == 1
            cross += 1
        if u[0] == v[0] or u[1] == v[1]:
            assert fibers[key(u,v)] == 1
            inside += 1
    assert fibers[key((0,0),(1,1))] == 2
    # Enumerate two selector columns independently; recover both from block entries.
    letters = ((0,0),(0,1),(1,1),(1,2))
    assert max((4*x-2*y)**2+y*y for x,y in letters) <= 18
    words = tuple(product(range(4),repeat=4))
    X = [tuple(z for i in range(4) for z in (letters[j] if i==k else (0,0)))
         for k in range(4) for j in range(4)]
    choices = {tuple(sum(X[4*k+w[k]][i] for k in range(4)) for i in range(8)) for w in words}
    assert len(choices)**2 == 4**8
    return len(choices)**2, minimum, half, cross, inside, sum(v==2 for v in fibers.values())


class Ring:
    """Power basis of Z[zeta_e]. Only polynomials of degree below phi(e) are stored."""
    def __init__(self, e, phi):
        self.e, self.f = e, len(phi)-1
        self.units = [a for a in range(e) if gcd(a,e)==1]
        assert self.f == len(self.units) and phi[-1] == 1
        self.one = (1,)+(0,)*(self.f-1)
        powers = [self.one]
        for _ in range(e):
            prev = powers[-1]
            powers.append(tuple((prev[i-1] if i else 0)-prev[-1]*phi[i]
                                for i in range(self.f)))
        assert powers[-1] == self.one and len(set(powers)) == e
        self.roots = powers[:-1]
        # Direct check of the factorization Phi_e(X) = product (X - zeta^a).
        poly = [self.one]
        for a in self.units:
            zero = (0,)*self.f
            poly = [tuple(x-y for x,y in zip(v,self.mul(w,self.roots[a])))
                    for v,w in zip([zero]+poly,poly+[zero])]
        assert poly == [self.scalar(k) for k in phi]

    def scalar(self, c):
        return (c,)+(0,)*(self.f-1)

    def combine(self, pairs):
        acc = [0]*self.f
        for c,i in pairs:
            if c:
                for j,a in enumerate(self.roots[i % self.e]):
                    acc[j] += c*a
        return tuple(acc)

    def mul(self, x, y):
        return self.combine((a*b,i+j) for i,a in enumerate(x) for j,b in enumerate(y))

    def repeat(self, x, k):
        out = self.one
        for _ in range(k):
            out = self.mul(out,x)
        return out

    def conjugate(self, x):
        return self.combine((a,-i) for i,a in enumerate(x))


def jacobi_powers(R, p, chi):
    """Compute tau_p(chi^h)^e via Jacobi sums, independently of ideal valuations.
    If the running character is trivial, the accumulator is already a scalar
    in the cyclotomic base. Do not insert a Gauss sum for that character.
    """
    e = R.e
    pairs = Counter((chi[x],chi[(1-x)%p]) for x in range(2,p))
    assert sum(pairs.values()) == p-2
    result = {}
    for h in range(1,e):
        val, k = R.one, 0
        for _ in range(e):
            if k:
                if (k+h)%e:
                    a = R.combine((cnt,k*u+h*v) for (u,v),cnt in pairs.items())
                    assert R.mul(a,R.conjugate(a)) == R.scalar(p)
                else:
                    a = R.combine([(p,k*chi[-1])])
                val = R.mul(val,a)
            k = (k+h)%e
        assert k == 0 and R.mul(val,R.conjugate(val)) == R.scalar(p**e)
        result[h] = val
    return result


def period_basis(e, n, data):
    # On primitive CRT powers, a period column is the incidence vector of a
    # character fiber. Select one primitive exponent per column by CRT.
    # The resulting minor = I proves saturation. A separate trace test below
    # uses rational Ramanujan sums, without Gauss or Jacobi sums.
    size = prod(p-1 for p,chi in data)
    mass = [1]+[0]*(e-1)
    traces = [[int(i==0 and j==0) for j in range(e)] for i in range(e)]
    minus = 0
    for p,chi in data:
        m = (p-1)//e
        counts = Counter(chi[1:])
        assert counts == Counter({i:m for i in range(e)})
        minus += chi[-1]
        mass = [sum(mass[(i-a)%e]*counts[a] for a in range(e)) for i in range(e)]
        # c_p(x+y) = p 1_{x=-y} - 1. Compute the exceptional pairs directly.
        neg = Counter((chi[x],chi[p-x]) for x in range(1,p))
        local = [[p*neg[a,b]-counts[a]*counts[b] for b in range(e)] for a in range(e)]
        traces = [[sum(traces[(i-a)%e][(j-b)%e]*local[a][b]
                       for a,b in product(range(e),repeat=2)) for j in range(e)]
                  for i in range(e)]
    assert minus % e == 0 and mass == [size//e]*e
    indices = []
    for k in range(e):
        x = 0
        for i,(p,chi) in enumerate(data):
            a = chi.index(k if i==0 else 0,1)
            x += (n//p)*pow(n//p,-1,p)*a
        assert gcd(x,n)==1
        indices.append(sum(chi[x%p] for p,chi in data)%e)
    unit_minor = det([[int(k==i) for k in range(e)] for i in indices])
    assert unit_minor == 1
    # For each p, changing {1,z,...,z^(p-2)} to the nonzero powers is
    # unimodular by 1+z+...+z^(p-1)=0. CRT tensors these local bases.
    L = size//e
    assert all(x % L == 0 for row in traces for x in row)
    form = [[x//L for x in row] for row in traces]
    assert form == [[n*int(i==j)+(1-n)//e for i in range(e)] for j in range(e)]
    assert det(form) == n**(e-1) and sum(map(sum,form)) == e
    return L, unit_minor, det(form), sum(chi[-1]!=0 for _,chi in data)


def field(spec, mutate):
    e,b,n,primes,phi = spec
    assert prod(primes)==n and len(set(primes))==len(primes) and b%(2*e)==0
    assert n%(2*e)==1 and all(prime(p) and p%e==1 for p in primes)
    R = Ring(e,phi)
    alphas = {a:R.combine([(1,0),(b,a)]) for a in R.units}
    assert det([R.mul(alphas[1],v) for v in R.roots[:R.f]]) == n
    global_power = {h:R.one for h in range(1,e)}
    data = []
    vp = small_pi = inverse_tests = 0
    for p in primes:
        r = (-pow(b,-1,p))%p
        powers = {pow(r,i,p):i for i in range(e)}
        assert len(powers)==e and pow(r,e,p)==1
        chi = [None]+[powers[pow(x,-((p-1)//e),p)] for x in range(1,p)]
        data.append((p,chi))
        local = jacobi_powers(R,p,chi)
        # Lift the *actual* root for sigma_a(p). Its a-th power reduces to r.
        # Character and Jacobi calculations above never use the proposed exponent.
        modulus = p**e
        for a in R.units:
            r0, = (x for x in powers if pow(x,a,p)==r)
            lifted = pow(r0,p**(e-1),modulus)
            assert pow(lifted,e,modulus)==1 and lifted%p==r0
            def valuation(x):
                val = sum(c*pow(lifted,i,modulus) for i,c in enumerate(x))%modulus
                t = 0
                while t < e and val%p==0:
                    val //= p
                    t += 1
                return t
            assert [c for c in R.units if valuation(alphas[c])] == [a]
            assert valuation(alphas[a]) == 1
            for h,v in local.items():
                exponent = h*pow(a,-1,e)%e
                if (h*a)%e != exponent:
                    inverse_tests += 1
                if mutate and (e,p,a,h)==(9,991,2,1):
                    exponent = (h*a)%e
                actual = valuation(v)
                assert actual == exponent, (
                    f"Stickelberger valuation mismatch e={e} p={p} a={a} h={h}: "
                    f"Jacobi value {actual}, predicted {exponent}")
                vp += 1
                if p <= 73:
                    k = exponent*((p-1)//e)
                    # Reduce the original character and use Pascal coefficients.
                    weights = [pow(r0,h*chi[x],p) for x in range(1,p)]
                    coeff = [sum(w*comb(x,l) for x,w in enumerate(weights,1))%p
                             for l in range(k+1)]
                    assert coeff[:-1] == [0]*k
                    assert coeff[k] == -pow(factorial(k),-1,p)%p
                    small_pi += 1
        for h,v in local.items():
            # CRT twists have e-th power one.
            global_power[h] = R.mul(global_power[h],v)
    orbit,minor,disc,odd = period_basis(e,n,data)
    eps = []
    twisted = 0
    for h,v in global_power.items():
        target = R.one
        for a,alpha in alphas.items():
            target = R.mul(target,R.repeat(alpha,h*pow(a,-1,e)%e))
        # Enumerate the actual roots of unity, using -zeta as generator for odd e.
        matches = []
        for j in range(e if e%2==0 else 2*e):
            unit = R.combine([((-1)**j if e%2 else 1,j)])
            if R.mul(unit,target)==v:
                matches.append(j)
        assert len(matches)==1, (e,h,"unit multiple not found")
        eps.append(matches[0])
        # Changing the ideal generator to zeta*alpha leaves its ideal unchanged.
        # This is a separate unit test, with no congruence requirement on the new generator.
        shifted = R.one
        for a,alpha in alphas.items():
            term = R.mul(R.roots[a],alpha)
            shifted = R.mul(shifted,R.repeat(term,h*pow(a,-1,e)%e))
        assert shifted == R.mul(target,R.roots[(R.f*h)%e])
        twisted += int(shifted != v)
    assert twisted == e-gcd(e,R.f)
    assert vp == len(primes)*len(R.units)*(e-1)
    return n, orbit, minor, disc, odd, vp, small_pi, inverse_tests, twisted, tuple(eps)


def rank_mod(rows, p):
    a = [list(row) for row in rows]
    r = 0
    for j in range(len(a[0])):
        i = next((k for k in range(r,len(a)) if a[k][j]%p),None)
        if i is None:
            continue
        a[i],a[r] = a[r],a[i]
        inv = pow(a[r][j],-1,p)
        a[r] = [x*inv%p for x in a[r]]
        for i in range(r+1,len(a)):
            c = a[i][j]
            if c:
                a[i] = [(x-c*y)%p for x,y in zip(a[i],a[r])]
        r += 1
    return r


def fourier():
    # Work in split finite fields. A full minor there lifts to characteristic 0.
    tests = ranks = mid = bad_merge = 0
    for e in DEGREES:
        p = e+1
        while not prime(p):
            p += e
        root = next(g for g in range(2,p) if pow(g,e,p)==1
                    and len({pow(g,i,p) for i in range(e)})==e)
        u = [[pow(root,-h*j,p) for j in range(e)] for h in range(e)]
        assert rank_mod([v[1:] for v in u[1:]],p) == e-1
        assert rank_mod([[x-1 for x in v[1:]] for v in u[1:]],p) == e-1
        groups = {}
        for h,k in combinations_with_replacement(range(1,e),2):
            v = [(x-1)*(y-1)%p for x,y in zip(u[h],u[k])]
            groups.setdefault(h+k,[]).append(v)
        for s,rows in groups.items():
            rk = rank_mod(rows,p)
            assert rk == len(rows), ("dependent Fourier functions",e,s)
            if s == e:
                mid += rk
                assert rk == e//2
            ranks += rk
            tests += 1
        # Negative control: using identical phases erases off-diagonal information.
        if e>=3:
            flat = [[sum((u[h][j]-1)*u[h][i] for h in range(1,e))%p
                     for i in range(1,e)] for j in range(1,e)]
            assert flat == [[e*int(i+j==e) for i in range(1,e)] for j in range(1,e)]
            all_rows = [v for rows in groups.values() for v in rows]
            assert rank_mod(all_rows,p) == e-1 < len(all_rows)
            bad_merge += len(all_rows)-(e-1)
    assert ranks == sum(comb(e,2) for e in DEGREES)
    return len(DEGREES), tests, ranks, mid, bad_merge


def pivot_tests():
    # Use exact two-square tables and test EVERY admissible parity choice.
    # Include p=b^(2k)-1, b^(2k), b^(2k)+1 for long and short pivots.
    pairs = {}
    for y in range(isqrt(4**8+1)+1):
        for x in range(y+1):
            pairs.setdefault(x*x+y*y,(x,y))
    def three(n):
        for z in range(isqrt(n),-1,-1):
            if n-z*z in pairs:
                return (z,)+pairs[n-z*z]
        return None
    pivots = trials = long = minors = 0
    max_ratio = Q(0)
    for b in RADICES:
        ps = set(range(1,P_LIMIT+1))
        power = b*b
        while power <= 4**8:
            ps.update((power-1,power,power+1))
            power *= b*b
        for p in sorted(ps):
            pivots += 1
            a = 1
            while b**(2*a) <= p:
                a += 1
            found = False
            for i,j in product(range(2),repeat=2) if a>=3 else [(0,0)]:
                x = [1]+[b**k//2 for k in range(1,a)]
                if a>=3:
                    x[1] += i
                    x[2] += j
                prefix = sum(v*v for v in x)
                rem = p-prefix
                assert rem>=0 and 5*(prefix-1) <= 3*b**(2*a-2)
                assert all(b**k<=4*x[k]<=3*b**k for k in range(1,a))
                if a>=3:
                    if rem%4 not in (1,2):
                        continue
                    tail = three(rem)
                    assert tail is not None
                    long += 1
                else:
                    tail = None
                    for z in range(isqrt(rem),-1,-1):
                        rest = three(rem-z*z)
                        if rest is not None:
                            tail = (z,)+rest
                            break
                    assert tail is not None
                trials += 1
                found = True
                x.extend(sorted((t for t in tail if t),reverse=True))
                assert sum(v*v for v in x) == p and x[0]==1
                assert len(x) <= a+(3 if a>=3 else 4)
                S = 1
                for k in range(1,len(x)):
                    old = S
                    S += x[k]**2
                    ratio = Q(S,old*b*b)
                    assert ratio <= 17
                    max_ratio = max(ratio,max_ratio)
                    if p in (b**(2*a-2), b**(2*a-2)+1, b**(2*a)-1):
                        G = [[u*v+int(ii==jj) for ii,u in enumerate(x[1:k+1])]
                             for jj,v in enumerate(x[1:k+1])]
                        assert det(G)==S
                        minors += 1
            assert found, ("parity obstruction",b,p)
    return pivots, trials, long, minors, max_ratio


def budget():
    # A second route to the stated upper exponent with the shorter pivots.
    for d in (*range(2,1026), 2**128-1, 2**128, 2**128+1):
        L = (2*d-1).bit_length()
        t = 3*L
        H = (t+5)*d
        M = 40*H
        assert 4*M*d <= 16**t and M >= 4*d
        assert Q(1,2)+Q(16*H,M) < 1
        assert Q(17,4)*(Q(2*d,M)+Q(1,16)) < 1
        assert 16*M <= 4096*d*L and H <= 4096*d*d*L
    for v in range(1,17):
        d = 256*v
        p = next(p for p in range(64*v+1,128*v) if prime(p))
        squares = {i*i%p for i in range(p)}
        assert any((-1-a)%p in squares for a in squares)
        assert p*5**d < 8**d and p>64
    return 1027, 16, 40, 640


def psd3(A):
    return (all(A[i][i] >= 0 for i in range(3)) and
            all(A[i][i]*A[j][j]>=A[i][j]**2 for i,j in combinations(range(3),2))
            and det(A)>=0)


def ball():
    # Full 3-dimensional symmetric ball for radius 2. Pull back by a
    # nonorthogonal unimodular matrix; check both matrix inequalities.
    P = ((1,1,0),(0,1,1),(0,0,1))
    assert det(P)==1
    def pull(A):
        return tuple(tuple(sum(P[k][i]*A[k][l]*P[l][j] for k,l in product(range(3),repeat=2))
                           for j in range(3)) for i in range(3))
    def shift(I,c,A,t):
        return tuple(tuple(c*I[i][j]+t*A[i][j] for j in range(3)) for i in range(3))
    I = tuple(tuple(int(i==j) for i in range(3)) for j in range(3))
    G0 = pull(I)
    assert det(G0)==1 and G0 != I
    matrices, even = set(), 0
    for a,b,c,x,y,z in product(range(-2,3),repeat=6):
        E = ((a,x,y),(x,b,z),(y,z,c))
        if not (psd3(shift(I,2,E,1)) and psd3(shift(I,2,E,-1))):
            continue
        # t=8. Subtract the same point -2I of the ball from every E.
        G = pull(shift(I,10,E,1))
        assert psd3(shift(G0,-4,G,1)) and psd3(shift(G0,12,G,-1))
        assert G not in matrices
        matrices.add(G)
        even += int(all(G[i][i]%2==0 for i in range(3)))
    # Exhaust traces <= 6 for 3x2 factors with G0=I, t=2, gamma=1/2.
    # Jensen is also tested with J tightened to the actual charge 6.
    factors = Counter()
    for l in range(7):
        for v in sphere(6,l):
            rowcharges = tuple(v[j]**2+v[j+1]**2 for j in (0,2,4))
            factors[rowcharges] += 1
    assert len(factors) <= comb(9,3)
    assert max(factors.values()) <= 4**6 and sum(factors.values()) <= comb(9,3)*4**6
    # 1+2*sqrt(6/3)<4. Each individual bin is independently checked.
    assert 4*2<9
    for charges,number in factors.items():
        assert sum(charges)<=6
        assert number==prod(sum(1 for _ in sphere(2,q)) for q in charges)
    return len(matrices), even, len(factors), sum(factors.values()), max(factors.values())


def large_counts():
    out = []
    # d=2^k, t=2^l. Volume >= (t/(16 sqrt(d)))^D / 2, also
    # charge 2^d for even diagonals. Round both upper logarithms upwards.
    for k,l,cap in ((128,121,0),(10240,10496,20)):
        d,t = 1<<k,1<<l
        D,J = d*(d+1)//2, 3*256*t
        H = cap*d if cap else J
        lo = (l-4-k//2)*D-1-d
        if H==J:
            cb = 2
            assert 1+2 <= 2**2
            assert d == t*k
        else:
            cb = 0
            while H*(1<<cb) < 3*(H+J):
                cb += 1
            assert 40*l == 41*k
        main = 0
        while H*((1<<main)-1)**2 < 4*J:
            main += 1
        hi = cb*H+main*H*d
        assert k%2==0 and lo>hi and d%256==0 and t%2==0
        out.extend((k,l,cb,main,(lo-hi)//(d*d)))
    return tuple(out)


# Expected signatures for the new tests. See SIGNATURE_LABELS for the fields.
EXPECTED = {
    "LENGTH": (1024,2048,7168,7,128,256,12845056),
    "CLIQUES": (20,1140,780,360,780),
    "MOMENTS": (10,3708,13064,220),
    "CROSS": (256,24,12),
    "SEGRE": (36,34,16),
    "ORDER": (256,7,5),
    "GAUSS": (3,10,61),
    "MODP": (914,26),
    "FREQ": (23,2300,6),
    "PIVOT": (16384,7314,71013),
    "AFFINE": (3,62914560,1006632960,22,13,16106127360),
    "PACK": (289,24,1,1),
    "THRESHOLDS": (515,7210,20,15,38,9),
    "CLIQUE-BOUNDS": (3,28673,14337,12845056),
    "CLIQUE-6-3-4": (32760,43720,83520,1365,622080,187920),
    "CLIQUE-7-4-3": (19740,3605,19530,3290,136080,56700),
    "SIGNED-2-3-9": (876,117,876,60,64,75517,2562560),
    "SIGNED-3-2-8": (1020,27,1020,60,96,40081,768768),
    "SIGNED-3-3-7": (12672,342,8064,2880,1344,224143,1464320),
    "SEGRE-TENSOR": (65536,4,1372,96,66,24),
    "FIELD-4": (65,12,1,65**3,2,12,12,0,2,(0,)*3),
    "FIELD-6": (133,18,1,133**5,2,20,20,0,4,(0,)*5),
    "FIELD-8": (16777217,2064384,1,16777217**7,0,84,0,0,4,(0,)*7),
    "FIELD-9": (34018057,3775860,1,34018057**8,0,96,0,48,6,(0,)*8),
    "FIELD-12": (331201,25056,1,331201**11,2,132,88,0,8,(0,)*11),
    "FREQUENCY": (37,1511,11447,397,10673),
    "PIVOTS": (32777,54081,42609,229,Q(1157,245)),
    "SHIFT-BUDGET": (1027,16,40,640),
    "BALL": (717,83,54,1341,64),
    "COUNTS": (128,121,2,2,14,10240,10496,263,132,45),
}


SIGNATURE_LABELS = {
    "LENGTH": "t log2d s slope density_divisor row_divisor constant",
    "CLIQUES": "subsets lists good ambiguous grams",
    "MOMENTS": "tests visits moment_sum signed_vectors",
    "CROSS": "choices signed_norm4 budget_bits",
    "SEGRE": "gram_pairs monomials cross_terms",
    "ORDER": "conductors forced_diagonal length",
    "GAUSS": "fields identities period_correlations",
    "MODP": "local_checks leading_coefficients",
    "FREQ": "degrees pairs flat_kernel_dimension",
    "PIVOT": "pivots three_square_tails lengths",
    "AFFINE": "dimension M T rows axes gram00",
    "PACK": "matrices max_trace unrestricted_gap_positive linear_gap_positive",
    "THRESHOLDS": "ranks parameters row_ratio t volume_denominator shift_denominator",
    "CLIQUE-BOUNDS": "endpoints intersections near_copies constant",
    "CLIQUE": "good duplicates failures grams near_events tie_events",
    "SIGNED": "matrices grams large_entries_present padded cancellations l1_ball bound",
    "SEGRE-TENSOR": "choices sampled_minimum half_integral cross single_index repeated_index",
    "FIELD": "N orbit minor discriminant negative_signs valuations leading inverse_tests twists units",
    "FREQUENCY": "degrees systems columns sum_e flat_loss",
    "PIVOTS": "pivots trials three_square_tails minors max_scaled_length",
    "SHIFT-BUDGET": "ranks primes M_over_H T_over_H",
    "BALL": "matrices even patterns factors max_per_pattern",
    "COUNTS": "k1 l1 binomial1 packing1 gap1 k2 l2 binomial2 packing2 gap2",
}


def short_thresholds():
    # Every row budget is integral, including the change to the cutoff B=4.
    ranks = (*range(1, 513), 2**256-1, 2**256, 2**256+1)
    count = 0
    for d in ranks:
        for t in range(2, 16):
            H = (t+5)*d
            M = 2**20*H
            B = max(4, ceilroot(4*M*d, 2*t))
            assert M >= 4*d and B*B <= 4*M
            assert 4*M*d <= B**(2*t) and (B == 4 or (B-1)**(2*t) < 4*M*d)
            assert Q(1, 2)+Q(16*H, M) < 1
            assert Q(17, 4)*(Q(2*d, M)+Q(1, 16)) < 1
            assert (B*B)**t <= 16**t*4*M*d
            count += 1
        assert H == 20*d
    # Threshold comparisons at the 20d row cap.
    c = 20
    assert Q(1, 2*(c-1)) < Q(2, c-2) < Q(2, 15)
    return len(ranks), count, c, t, 2*(c-1), (c-2)//2


def check_extensions(args):
    results = {
        "LENGTH": universal_bounds(),
        "CLIQUES": clique_controls(args.mutate_gram),
        "MOMENTS": moments_and_signs(),
        "CROSS": count_control(),
        "SEGRE": segre_control(),
        "ORDER": order_control(),
    }
    results["GAUSS"], results["MODP"] = gauss_control(args.mutate_gauss)
    results["FREQ"] = freq_control()
    results["PIVOT"] = pivot_control()
    results["AFFINE"] = affine_control()
    results["PACK"] = pack_control()
    results["THRESHOLDS"] = short_thresholds()
    results["CLIQUE-BOUNDS"] = clique_endpoints()
    for d, s, m in CLIQUE:
        results[f"CLIQUE-{d}-{s}-{m}"] = clique(d, s, m)
    for h, d, length in SIGNED:
        results[f"SIGNED-{h}-{d}-{length}"] = signed(h, d, length)
    results["SEGRE-TENSOR"] = segre_tensor()
    for spec in FIELDS:
        results[f"FIELD-{spec[0]}"] = field(spec, args.mutate_inverse)
    results["FREQUENCY"] = fourier()
    results["PIVOTS"] = pivot_tests()
    results["SHIFT-BUDGET"] = budget()
    results["BALL"] = ball()
    results["COUNTS"] = large_counts()
    assert tuple(results) == tuple(EXPECTED) and len(results) == 30
    lines = []
    for case, values in results.items():
        assert values == EXPECTED[case], (case, values, EXPECTED[case])
        key = case if case in SIGNATURE_LABELS else case.split("-")[0]
        fields = SIGNATURE_LABELS[key].split()
        lines.append((case, " ".join(f"{k}={v}" for k, v in zip(fields, values, strict=True))))
    return lines


# Integral bilinear length and the small-rank witnesses.


def signed_embedding(G, n):
    """Return column vectors with the input Gram, or None after exhaustive search."""
    m = len(G)
    order = []
    while len(order) < m:
        order.append(
            min(
                (i for i in range(m) if i not in order),
                key=lambda i: (G[i][i], -sum(abs(G[i][j]) for j in order), i),
            )
        )
    count = [0] * (m + 1)

    def dfs(cols, blocks):
        j = len(cols)
        count[j] += 1
        if j == m:
            return tuple(cols[order.index(i)] for i in range(m))
        target = order[j]
        v = [0] * n

        def assign(k, left, needed):
            if k == n:
                if left or any(needed):
                    return None
                return dfs(
                    cols + [tuple(v)], [tuple(vv[h] for vv in cols) + (v[h],) for h in range(n)]
                )
            hi = isqrt(left)
            lo = -hi if any(blocks[k]) else 0
            if k and blocks[k] == blocks[k - 1]:
                hi = min(hi, v[k - 1])
            for x in range(hi, lo - 1, -1):
                rem = left - x * x
                req = [f - x * c for f, c in zip(needed, blocks[k])]
                if any(f * f > rem * h for f, h in zip(req, tails[k])):
                    continue
                v[k] = x
                ans = assign(k + 1, rem, req)
                if ans:
                    return ans

        tails = [[sum(a * a for a in c[k + 1 :]) for c in cols] for k in range(n)]
        return assign(0, G[target][target], [G[t][target] for t in order[:j]])

    ans = dfs([], [()] * n)
    if ans:
        assert mul(ans, trans(ans)) == G
    return ans, tuple(count)


SMALL_WITNESSES = (
    (11, 54, (1, 1, 1, 1, 1, 1, 1, 0)),
    (11, 45, (1, 1, 1, 1, 1, 1, 1, 0)),
    (13, 135, (1, 1, 1, 1, 1, 1, 1, 1, 0)),
    (5, 28, 18, (1, 1, 1, 2, 1, 2, 1, 0)),
    (6, 12, 17, (1, 1, 2, 1, 2, 1, 1, 0)),
    (7, 3, 13, (1, 1, 1, 1, 2, 1, 1, 0)),
)


def orthogonal_sum(*blocks):
    n = sum(map(len, blocks))
    g = [[0] * n for _ in range(n)]
    j = 0
    for b in blocks:
        for i, r in enumerate(b):
            g[j + i][j : j + len(b)] = r
        j += len(b)
    return g


def small_witnesses():
    A = ((2, 1), (1, 2))
    K = ((2, 1), (1, 3))
    out = []
    for g, size, rk in [
        (orthogonal_sum(A, A, A, ((2,),)), 11, 6),
        (orthogonal_sum(((1,),), A, A, K), 11, 7),
        (orthogonal_sum(A, A, A, K), 13, 8),
    ]:
        assert rank_mod(g, 2) == rk
        cols, _ = signed_embedding(g, size)
        assert cols
        assert mul(cols, trans(cols)) == g
        no, c = signed_embedding(g, size - 1)
        assert no is None
        out.append((size, det(g), c))
    edges = ((0, 1), (1, 2), (2, 3), (3, 4), (2, 5))
    E = tuple(
        tuple(2 * (i == j) - int((min(i, j), max(i, j)) in edges) for i in range(6))
        for j in range(6)
    )
    w = (0, 1, 0, 0, 0, 0, 2)
    for r in [5, 6, 7]:
        if r == 7:
            g = orthogonal_sum(E, ((1,),))
        else:
            b = orthogonal_sum(E, ((0,),))
            g = tuple(
                tuple(b[i][j] + w[i] * w[j] + int(i == j == 0 and r == 5) for i in range(7))
                for j in range(7)
            )
        g = list(map(list, g))
        assert rank_mod(g, 2) == r and any(g[j][j] % 2 for j in range(7))
        assert all(det([row[:k] for row in g[:k]]) > 0 for k in range(1, 8))
        n = sum(g[j][j] for j in range(7))
        no, c = signed_embedding(g, n)
        assert no is None
        out.append((r, det(g), n, c))
    assert tuple(out) == SMALL_WITNESSES


def shear(e, k):
    return tuple(tuple(int(i == j) + k * (i + 1 == j) for j in range(e)) for i in range(e))


def unshear(e, k):
    return tuple(tuple((-k) ** (j - i) if j >= i else 0 for j in range(e)) for i in range(e))


def polynomial(G, e):
    out = {}
    for i, row in enumerate(G):
        for j, n in enumerate(row):
            k = tuple(sorted((i // e, j // e))) + tuple(sorted((i % e, j % e)))
            out[k] = out.get(k, 0) + n
    return out


def alternating(H):
    return all(x == -y for a, b in zip(H, trans(H)) for x, y in zip(a, b))


def bilinear():
    """Gram fibers, integral inverses and the skew block equation."""
    C = ((1, 0, 0, 1), (0, 1, -1, 0))
    assert gram(C) != eye(4) and polynomial(gram(C), 2) == polynomial(eye(4), 2)
    # Reusing a common shear leaves this shortening intact.
    T = orthogonal_sum(shear(2, 29), shear(2, 29))
    assert polynomial(gram(mul(C, T)), 2) == polynomial(gram(T), 2)
    # Distinct blocks break the identity. Check singular and scalar blocks too.
    T = orthogonal_sum(eye(2), shear(2, 5))
    assert polynomial(gram(mul(C, T)), 2) != polynomial(gram(T), 2)
    for r, e in [(1, 4), (3, 1), (3, 2), (4, 3)]:
        for row in [[0] * (r * e), list(range(r * e))]:
            G = gram([row])
            M = max(row) ** 2
            t = 4 * M + 1
            T = orthogonal_sum(*(shear(e, i * t) for i in range(r)))
            U = orthogonal_sum(*(unshear(e, i * t) for i in range(r)))
            assert mul(T, U) == mul(U, T) == eye(r * e) and det(T) == 1
            assert gram(mul(mul([row], T), U)) == G
            assert all(abs(x) <= M for line in G for x in line)
    totals = []
    root = ((2, 1), (1, 2))
    for G, e, n in [
        (diag([1, 1, 1, 7]), 2, 7),
        (orthogonal_sum(root, root, ((2, 1), (1, 3))), 3, 10),
    ]:
        columns, _ = signed_embedding(G, n)
        assert columns and signed_embedding(G, n - 1)[0] is None
        A = trans(columns)
        M = max(G[i][i] for i in range(len(G)))
        t = 4 * M + 1
        T = orthogonal_sum(eye(e), shear(e, t))
        inv = orthogonal_sum(eye(e), unshear(e, t))
        assert mul(T, inv) == mul(inv, T) == eye(2 * e)
        assert len(A) == n and mul(mul(A, T), inv) == A
        assert gram(mul(A, T)) == mul(mul(trans(T), G), T)
        choices = range(-2 * M, 2 * M + 1)
        assert all((a + b) % t or a == -b for a in choices for b in choices)
        k = hits = 0
        for z in product(choices, repeat=e * (e - 1) // 2):
            H = [[0] * e for _ in range(e)]
            for (i, j), v in zip(combinations(range(e), 2), z):
                H[i][j], H[j][i] = v, -v
            w = alternating(mul(H, shear(e, t)))
            assert w == (not any(z))
            k += 1
            hits += int(w)
        totals.append((t, k, hits))
    assert totals == [(29, 29, 1), (13, 2197, 1)]
    # Test the exact two-block expansion on the elementary skew generators.
    checks = 0
    for e in range(1, 10):
        N = tuple(tuple(int(i + 1 == j) for j in range(e)) for i in range(e))
        images = []
        for a, b in combinations(range(e), 2):
            H = [[0] * e for _ in range(e)]
            H[a][b], H[b][a] = 1, -1
            NH, HN = mul(trans(N), H), mul(H, N)
            images.append([x for row in add(NH, HN, -1) for x in row])
            assert NH != HN
            for i, j in [(0, 1), (1, 3), (4, 9)]:
                U, V = shear(e, 17 * i), shear(e, 17 * j)
                K = mul(mul(trans(U), H), V)
                assert all(
                    K[x][y] + K[y][x] == 17 * (i - j) * (NH[x][y] - HN[x][y])
                    for x in range(e)
                    for y in range(e)
                )
                checks += 1
        if images:
            assert rank_mod(images, 3) == comb(e, 2)
    assert checks == 360


# Binary row codes, subset tests and changes of basis.


POINTS = range(128)
UNITS = (1, 2, 4, 8, 16, 32, 64)
CHAR = tuple(sum(1 << x for x in POINTS if (x & v).bit_count() & 1) for v in POINTS)
SQUARE = tuple(sum(v << (7 * i) for i in range(7) if v & (1 << i)) for v in POINTS)


def normalize(rows, scores):
    """Return an equivalent multiset. Tie breaking need not be canonical."""
    table = [0] * 128
    span = [0]
    tail = []
    for x in sorted(rows, key=lambda x: (-scores[x], x)):
        if x == 0 or table[x]:
            tail.append(table[x])
        else:
            extra = [x ^ j for j in span]
            for i, y in enumerate(extra, len(span)):
                table[y] = i
            span += extra
    assert len(span) == 128
    return UNITS + tuple(sorted(tail))


def deletions(rows):
    """Append v only if v may be marked for deletion by the invariant rule."""
    # A zero beats everything. Otherwise take a most frequent point.
    cnt = {v: rows.count(v) for v in rows}
    mx = max(cnt.values())
    if 0 in cnt:
        yield 0, None
        return
    if mx > 1:
        candidates = [0] + [x for x in cnt if cnt[x] + 1 >= mx]
    else:
        candidates = POINTS
    # Word weights in the prefix, stored as masks of linear functionals.
    w = [(1 << 128) - 1] + [0] * 8
    for x in rows:
        p = CHAR[x]
        for j in range(8, 0, -1):
            w[j] = (w[j] & ~p) | (w[j - 1] & p)
        w[0] &= ~p
    ties = [x for x in cnt if cnt[x] == mx]
    for v in candidates:
        if v == 0:
            yield 0, None
            continue
        # Among non-coloops of top multiplicity, maximize the incidence
        # counts on words of weights 2,...,8, lexicographically.
        p = CHAR[v]
        if cnt.get(v, 0) + 1 == mx:
            singles = w[1] & ~p
            cur = [x for x in ties if not CHAR[x] & singles]
            lost = False
            for j in range(2, 9):
                if not cur:
                    break
                h = w[j - 1] & p
                s = h.bit_count()
                mask = h | (w[j] & ~p)
                nex = []
                for x in cur:
                    k = (mask & CHAR[x]).bit_count()
                    if k > s:
                        lost = True
                        break
                    if k == s:
                        nex.append(x)
                else:
                    cur = nex
                    continue
                break
            if lost:
                continue
        yield v, w


def weight_profile(rows, v, w):
    if w is None:
        # The zero always wins. Computing a fresh score here only saves duplicates.
        w = [0] * 9
        for j in range(128):
            h = sum((j & x).bit_count() & 1 for x in rows)
            if h <= 8:
                w[h] |= 1 << j
        masks = w[1:]
    else:
        p = CHAR[v]
        masks = [(w[j] & ~p) | (w[j - 1] & p) for j in range(1, 9)]
    result = {}
    for x in rows:
        c = CHAR[x]
        s = 0
        for m in masks:
            s = (s << 7) + (m & c).bit_count()
        result[x] = s
    return result


@lru_cache(maxsize=180000)
def at_most_four(p):
    # Binary elimination on seven packed rows.
    pivots = [0] * 8
    r = 0
    while p:
        x = p & 127
        p >>= 7
        while x:
            i = x.bit_length()
            if not pivots[i]:
                pivots[i] = x
                r += 1
                if r == 5:
                    return False
                break
            x ^= pivots[i]
    return True


def avoids(rows, v):
    # All subsets not containing v have already passed in the parent.
    # Start at the full list and remove up to len(rows)-10 old positions.
    if len(rows) < 10:
        return True
    g = a = b = 0
    for x in rows + (v,):
        g ^= SQUARE[x]
        b ^= a & CHAR[x]
        a ^= CHAR[x]
    for h in range(len(rows) - 9):
        for sub in combinations(rows, h):
            t, lo, hi = g, a, b
            for x in sub:
                t ^= SQUARE[x]
                lo ^= CHAR[x]
                hi ^= lo & CHAR[x]
            if (lo & hi).bit_count() == 24:
                return False
            if at_most_four(t):
                return False
    return True


def binary_census():
    stage = {UNITS}
    counts = []
    for n in range(8, 17):
        nxt = set()
        tests = 0
        for rows in stage:
            for v, w in deletions(rows):
                tests += 1
                if avoids(rows, v):
                    child = rows + (v,)
                    nxt.add(normalize(child, weight_profile(child, v, w)))
        counts.append((n, tests, len(nxt)))

        if n == 15:
            residual = sorted(nxt)
        stage = nxt
    return tuple(counts), residual


# Append these eight rows to the ordered unit basis. Indices start at zero.
BINARY_TYPES = tuple(
    UNITS + tail
    for tail in (
        (0, 0, 0, 0, 57, 92, 110, 115),
        (0, 0, 29, 46, 79, 118, 118, 118),
        (0, 0, 51, 85, 105, 126, 126, 126),
        (0, 15, 15, 15, 60, 86, 106, 127),
        (0, 15, 55, 55, 55, 91, 108, 113),
        (0, 30, 57, 75, 94, 114, 114, 114),
        (0, 51, 60, 60, 60, 86, 106, 115),
        (15, 51, 51, 60, 60, 86, 106, 115),
        (15, 55, 55, 55, 55, 91, 108, 113),
        (15, 55, 55, 55, 91, 91, 108, 113),
        (29, 46, 79, 118, 118, 118, 118, 118),
        (30, 30, 57, 75, 85, 103, 121, 121),
        (39, 60, 60, 78, 91, 114, 114, 114),
        (51, 60, 60, 60, 60, 79, 86, 106),
        (51, 85, 105, 126, 126, 126, 126, 126),
        (57, 94, 94, 94, 94, 103, 108, 114),
        (60, 60, 60, 91, 91, 103, 106, 113),
        (60, 60, 77, 77, 86, 106, 113, 127),
        (60, 91, 91, 103, 103, 103, 106, 113),
        (86, 86, 86, 86, 89, 99, 108, 127),
    )
)
CORE = {0: 1920, 1: 12672, 2: 12672, 3: 1920, 4: 3712, 5: 1920, 6: 1920, 8: 3840}
STAGES = (
    (8, 128, 8),
    (9, 331, 66),
    (10, 1890, 352),
    (11, 7482, 1515),
    (12, 26729, 4752),
    (13, 51216, 8794),
    (14, 73536, 3695),
    (15, 22440, 377),
    (16, 1054, 0),
)


def profiles(rows):
    masks = [0] * 16
    for x in POINTS:
        k = sum((x & v).bit_count() & 1 for v in rows)
        masks[k] |= 1 << x
    return (
        tuple(m.bit_count() for m in masks),
        {v: (rows.count(v), *((m & CHAR[v]).bit_count() for m in masks)) for v in set(rows)},
    )


def isomorphic(src, dst, p, q):
    """All images of a row basis, pruning by labels on occupied points."""
    s, t = Counter(src), Counter(dst)
    if s[0] != t[0] or Counter(p.values()) != Counter(q.values()):
        return False
    vals = {a: [x for x in q if q[x] == a and x] for a in p.values()}
    source = [0]
    levels = []
    for x in sorted(p, key=lambda x: len(vals[p[x]])):
        if x in source:
            continue
        new = [x ^ y for y in source]
        levels.append((vals[p[x]], tuple(p.get(z) for z in new)))
        source += new
    if len(source) != 128:
        return False

    def visit(img, depth):
        if depth == 7:
            return True
        choices, labels = levels[depth]
        for x in choices:
            if x in img:
                continue
            new = [y ^ x for y in img]
            if all(q.get(z) == a for z, a in zip(new, labels)) and visit(img + new, depth + 1):
                return True
        return False

    return visit([0], 0)


def binary_checks():
    bins = defaultdict(list)
    for i, arr in enumerate(BINARY_TYPES):
        assert len(arr) == 15 and arr[:7] == (1, 2, 4, 8, 16, 32, 64)
        hist, p = profiles(arr)
        bins[hist].append((i, p))

    @lru_cache(None)
    def label(arr):
        hist, lab = profiles(arr)
        for i, other in bins[hist]:
            if isomorphic(arr, BINARY_TYPES[i], lab, other):
                return i
        return -1

    assert [label(tuple(sorted(x))) for x in BINARY_TYPES] == list(range(20))
    counts, residual = binary_census()
    assert counts == STAGES and len(residual) == 377
    tally = Counter(label(tuple(sorted(arr))) for arr in residual)
    assert set(tally) == set(range(20))
    # A four-coordinate signed reflection has unknown binary translation z.
    # For each possible z, all translates by row combinations are available.
    # Backward induction from the eight cases tested over the ternary field.
    solved = set(CORE)
    rounds = []
    while len(solved) < len(BINARY_TYPES):
        new = {}
        for i, arr in enumerate(BINARY_TYPES):
            if i in solved:
                continue
            for loc in combinations(range(15), 4):
                if reduce(xor, (arr[j] for j in loc)):
                    continue
                span = {0}
                for j in loc:
                    span |= {x ^ arr[j] for x in span}

                def child(z, loc=loc, arr=arr):
                    return label(tuple(sorted(v ^ z if j in loc else v for j, v in enumerate(arr))))

                if all(any(child(z ^ v) in solved | {-1} for v in span) for z in POINTS):
                    new[i] = loc
                    break
        assert new
        rounds.append(new)
        solved.update(new)
    return tuple(tally[i] for i in range(20)), rounds


def e8_check():
    # Twice a basis of roots, with the last seven a D7 basis.
    b = [(1,) * 8]
    for j in range(1, 7):
        b.append(tuple(2 * ((i == j) - (i == j + 1)) for i in range(8)))
    b.append((0, 0, 0, 0, 0, 0, 2, 2))
    assert abs(det(b)) == 2**8
    assert all(dot(x, x) == 8 for x in b)
    vec = [
        tuple(sum(b[j][i] for j in range(8) if m >> j & 1) for i in range(8)) for m in range(256)
    ]
    assert all(dot(x, x) % 8 == 0 for x in vec)
    singular = {m for m, x in enumerate(vec) if dot(x, x) % 16 == 0}
    assert len(singular) == 136 and 2 * len(singular) - 256 == 16

    # Test membership in four times the root lattice, checking both cosets of D8.
    def equals_start(x):
        y = tuple(a - 4 * (i == 0) for i, a in enumerate(x))
        return all(a % 4 == y[0] % 4 for a in y) and y[0] % 2 == 0 and sum(y) % 8 == 0

    seen = {m for m, x in enumerate(vec) if equals_start(x)}
    assert len(seen) == 1 and seen <= singular - {0}
    stack = list(seen)
    while stack:
        m = stack.pop()
        for j, r in enumerate(b):
            t = dot(vec[m], r)
            assert t % 4 == 0
            c = m ^ (((t // 4) & 1) << j)
            assert c in singular - {0}
            if c not in seen:
                seen.add(c)
                stack.append(c)
    assert seen == singular - {0}
    return len(seen)


TRIALS = {
    0: ((15, 101, 287, 409, 323, 229), (54676, 19181356, 115475, 1023751, 12)),
    1: ((15, 73, 151, 193, 203, 205), (23452, 7098749, 57229, 818359, 4)),
    2: ((14, 73, 139, 149, 154, 187), (5523, 1471170, 32196, 45106, 3)),
    3: ((15, 41, 47, 113, 159, 193), (12091, 3559954, 39767, 259027, 0)),
    4: ((15, 53, 67, 85, 111, 169), (11323, 3137497, 48334, 86361, 0)),
    5: ((14, 56, 71, 95, 104, 129), (1442, 374462, 6658, 11834, 1)),
    6: ((15, 57, 79, 109, 107, 161), (5044, 1429386, 16795, 264064, 2)),
    8: ((15, 61, 47, 89, 91, 213), (7979, 2185516, 33540, 88901, 0)),
}
ORBITS = (12, 36, 6, 18, 54, 4, 2, 2, 54, 108, 36, 1, 2, 1, 6, 1, 1, 24, 1, 8)
MOVES = [
    {
        7: (6, 7, 10, 14),
        11: (6, 7, 9, 12),
        12: (6, 7, 8, 11),
        13: (6, 7, 8, 12),
        15: (6, 8, 13, 14),
        16: (6, 10, 13, 14),
        17: (9, 11, 12, 13),
        18: (6, 8, 13, 14),
        19: (7, 11, 12, 13),
    },
    {9: (8, 9, 11, 12), 10: (10, 11, 12, 13), 14: (10, 11, 12, 13)},
]


def ternary():
    """Recompile from source, then check two complete output lines per array."""
    assert CORE.keys() == TRIALS.keys()
    totals = tuple(map(sum, zip(*(tree for _, tree in TRIALS.values()), strict=True)))
    assert totals == (121530, 38438090, 349994, 2597403, 22)
    source = Path(__file__).resolve().with_name("ternary_certificate.cpp")
    # Send source on stdin so the toolchain need not encode the project path.
    # Keep object, executable and compiler intermediates off the source tree.
    with TemporaryDirectory(prefix="waring-", dir=os.environ.get("TEMP")) as tmp:
        directory = Path(tmp).resolve()
        executable = directory / ("ternary.exe" if os.name == "nt" else "ternary")

        def run(cmd, data):
            process = subprocess.run(
                cmd,
                cwd=directory,
                input=data,
                capture_output=True,
                env=dict(os.environ, TMPDIR=str(directory)),
            )
            if process.returncode or process.stderr:
                raise RuntimeError((cmd, process.returncode, process.stdout, process.stderr))
            return process.stdout.decode("ascii").splitlines()

        flags = ["-static"] if os.name == "nt" else []
        compiler_output = run(
            [
                "g++",
                "-std=c++17",
                "-O3",
                "-pipe",
                "-Wall",
                "-Wextra",
                "-pedantic-errors",
                *flags,
                "-x",
                "c++",
                "-",
                "-o",
                str(executable),
            ],
            source.read_bytes(),
        )
        assert not compiler_output and executable.is_file()
        results = []
        for number, mask in CORE.items():
            rows = BINARY_TYPES[number]
            # Prioritize rows hit by either solution of B x = diag(B).
            rhs = reduce(xor, rows)
            chars = [
                x
                for x in POINTS
                if reduce(xor, (y for y in rows if (x & y).bit_count() % 2), 0) == rhs
            ]
            assert len(chars) == 2

            def key(j, rows=rows, chars=chars):
                hit = any((x & rows[j]).bit_count() % 2 for x in chars)
                return (not hit, rows.count(rows[j]), j)

            order = sorted(range(15), key=key)
            data = " ".join(map(str, (*rows, *order, mask))) + "\n"
            a, b = run([str(executable)], data.encode("ascii"))
            assert a.split()[0] == "single" and b.split()[0] == "tree"
            observed = (tuple(map(int, a.split()[1:])), tuple(map(int, b.split()[1:])))
            assert observed == TRIALS[number], (number, observed, TRIALS[number])
            fixed = tuple(j for j in range(15) if mask >> j & 1)
            results.append((f"TERNARY-{number}", f"positions={fixed} {a} {b}"))
        return results


def triple_span():
    vs = list(product(range(3), repeat=4))
    triples = [x for x in vs if x.count(0) == 1]
    for a in vs:
        if not any(a):
            continue
        lines = [
            x
            for x in triples
            if sum(i * j for i, j in zip(x, a)) % 3 == 0 and rank_mod([a, x], 3) == 2
        ]
        assert lines and rank_mod(lines, 3) == 3
        for y in range(3):
            assert any(
                (y + u * a[i] + v * a[j]) % 3 == 0
                for i, j in combinations(range(4), 2)
                for u, v in product((1, -1), repeat=2)
            )
    return len(vs) - 1


def bits(q, x, sign):
    g, a, b = q
    return g ^ SQUARE[x], a ^ CHAR[x], b ^ ((a if sign > 0 else ~a) & CHAR[x])


def short(q):
    return at_most_four(q[0]) or (q[1] & q[2]).bit_count() == 24


def fourteen_row_control():
    """A residue pair surviving the same test with budget three."""
    rows = BINARY_TYPES[0][:7] + BINARY_TYPES[0][8:]
    q = reduce(lambda a, x: bits(a, x, 1), rows, (0, 0, 0))

    @lru_cache(None)
    def passes(a):
        return all(
            not short(reduce(lambda u, x: bits(u, x, -1), t, q))
            for j in range(4)
            for t in combinations(a, j)
        )

    assert passes(rows)
    vectors = (
        (15480, 0),
        (7281, 3168),
        (7282, 3168),
        (7284, 3168),
        (6320, 0),
        (6448, 0),
        (6704, 0),
    )
    gen = [tuple(((s >> i) & 1) * (1 - 2 * ((m >> i) & 1)) for i in range(14)) for s, m in vectors]
    assert rank_mod(gen, 3) == 7
    relations = set()
    for coeffs in product(range(3), repeat=7):
        z = tuple((sum(a * b for a, b in zip(h, coeffs)) + 1) % 3 - 1 for h in zip(*gen))
        if any(z) and next(x for x in z if x) == 1:
            relations.add(z)
    assert len(relations) == 1093

    def projrank(ix):
        # Subtract the dimension of the kernel supported on ix from |ix|.
        rest = [tuple(x for i, x in enumerate(s) if i not in ix) for s in gen]
        return len(ix) - 7 + rank_mod(rest, 3)

    assert min(projrank(t) for t in combinations(range(14), 4)) >= 2
    cuts = []
    six = 0
    for z in sorted(relations):
        loc = tuple(i for i, x in enumerate(z) if x)
        k = len(loc)
        val = reduce(xor, (rows[i] for i in loc))
        if k == 6:
            six += 1
            assert passes(tuple(sorted(x ^ val if z[i] else x for i, x in enumerate(rows))))
        for j in range((9 - k) // 3 + 1):
            for flip in combinations(loc, j):
                lift = tuple(-2 * x if i in flip else x for i, x in enumerate(z))
                cuts.append(
                    (lift, reduce(xor, (rows[i] for i in loc if i not in flip), 0), 9 - k - 3 * j)
                )

    @lru_cache(None)
    def conflict(a, b):
        q2 = bits(bits(q, a, -1), b, -1)
        return short(q2), tuple(i for i, x in enumerate(rows) if short(bits(q2, x, -1)))

    compatible = 0
    for (u, a, g), (v, b, h) in combinations_with_replacement(cuts, 2):
        if sum(x * y for x, y in zip(u, v)) ** 2 <= g * h:
            compatible += 1
            fail, where = conflict(a, b)
            assert not fail and all(u[i] or v[i] for i in where)
    return len(relations), six, len(cuts), compatible


def binary_square8(x):
    return sum(x << (8 * j) for j in range(8) if x >> j & 1)


def eight_checks():
    # Nonempty dependencies of <=10 distinct nonzero squares have sizes 7,8.
    possible = {}
    for m in range(1, 11):
        dims = [d for d in range(1, m // 2 + 1) if m < (1 << d)]
        if dims:
            possible[m] = dims
    assert possible == {6: [3], 7: [3], 8: [4], 9: [4], 10: [4, 5]}
    assert 6 > 2 ** (3 - 1)  # a self-dual row span would force an affine plane
    # Sum of the squares on a complete subspace or affine cube of dimension >=3.
    for d in [3, 4]:
        assert not reduce(xor, (binary_square8(v) for v in range(1 << d)))
        assert not reduce(xor, (binary_square8((1 << d) | v) for v in range(1 << d)))
    # 9 and the first 10 case leave at most six in a punctured four-space.
    # The self-dual second 10 case leaves six in an affine four-space.
    assert (15 - 9, 15 - 10, 16 - 10) == (6, 5, 6)

    def options(c, t):
        bound = 6 - c
        return {(w, j) for w in (6, 7) for j in range(t + 1) if w + t - 2 * j <= bound}

    assert [options(1, t) for t in range(5)] == [
        set(),
        {(6, 1)},
        {(6, 2), (7, 2)},
        {(6, 2), (6, 3), (7, 3)},
        {(6, 3), (6, 4), (7, 3), (7, 4)},
    ]
    assert [options(2, t) for t in range(4)] == [set(), set(), {(6, 2)}, {(6, 3), (7, 3)}]
    # d=27. A basis point outside the shift span must occur in at least seven extra supports.
    for t in [3, 4]:
        assert (1 << t) - 1 < 27
        bound = comb(3, 2) + 1 if t == 3 else 1 + comb(4, 3)
        assert bound < 7
    # d=26. All basis points occur. Count them along the shared line or affine plane.
    assert 26 % 3 not in {3 % 3, 4 % 3, (4 + 2) % 3}
    assert 28 * 32 > 128 * 6
    assert [s for s in range(25, 34) if 255 * s - comb(s + 1, 2) <= 25 * 255] == [25, 26]
    for s in [25, 26]:
        assert 2 * (s - 25) + 1 < 6
        assert comb(s - (s - 25), 2) > 255
    # Restore one direction. A nonzero difference has two-point fibers.
    for direction in range(1, 256):
        fibers = Counter(min(v, v ^ direction) for v in range(256))
        assert len(fibers) == 128 and set(fibers.values()) == {2}
        for v in range(256):
            assert (min(v, v ^ direction) == 0) == (v in (0, direction))
    for c in range(3, 6):
        r = 28 - c
        K = 6 - c
        assert K - 1 == r - 23 and 2 * K - 1 < 6
    assert 26 - 2 - 23 < 2
    return (7, 8, 25, 26, comb(25, 2))


# Limits of unrestricted embedding, trace counting and sparse row sharing.


def distance2(x):
    return min(x % 1, (-x) % 1) ** 2


def shear_control():
    # P=tI. Each row of W has four t/2 entries with cyclic supports.
    # All nonzero x with norm^2 < 2 are signed unit vectors.
    n = 512
    t = 32 * n + 2
    assert Q(n, 256) == 2 and t % 4 == 2
    W = [{(i + j) % n: t // 2 for j in range(4)} for i in range(n)]
    count = 0
    for row in W:
        for sign in (-1, 1):
            cost = 1 + sum(distance2(Q(sign * w, t)) for w in row.values())
            assert cost >= Q(n, 256), "nonzero top row violates the shear cost"
            count += 1
    assert count == 1024
    # The overlap of the four consecutive positions is 4,3,2,1,0.
    errors = []
    for overlap in range(5):
        entry = Q(t * overlap, 4)
        rounded = (entry + Q(1, 2)) // 1
        errors.append(rounded - entry)
    assert errors == [0, Q(1, 2), 0, Q(1, 2), 0]
    assert n * max(errors) <= n // 2 <= t
    return count


def characters():
    for m in range(2, 4097):
        hits = 3 * m // 4 - (m + 3) // 4 + 1
        assert 3 * hits >= m and 1 - Q(hits, 2 * m) <= Q(5, 6)
        if m <= 128:
            assert hits == sum(4 * j >= m and 4 * j <= 3 * m for j in range(m))
    assert 6 * 257 < 2**11
    assert Q(11, 256) + Q(1, 16) == Q(27, 256) < Q(1, 4)
    assert 2 * 5**4 < 6**4
    # Full finite ensemble for a dyadic diagonal top block.
    counts = Counter()
    for entries in product(range(2), repeat=9):
        n_hit = sum(entries[j] for j in range(3))
        counts[n_hit] += 1
    assert counts == {j: 64 * comb(3, j) for j in range(4)}
    assert sum(Q(c, 2**j) for j, c in counts.items()) == 512 * Q(3, 4) ** 3
    return 4095, sum(counts.values())


def extension():
    P = [[17, 3], [3, 19]]
    W = [[6, 2], [3, 5]]
    t = 16
    shift = t + 10 * len(P)
    Pi = inv(P)
    A = mul(Pi, W)
    assert mul(P, A) == W
    U = mul(trans(A), W)
    R = [[(x + Q(1, 2)) // 1 for x in row] for row in U]
    assert R == trans(R)
    E = [tuple(x - y for x, y in zip(r, s, strict=True)) for r, s in zip(R, U, strict=True)]
    assert 0 < max(abs(x) for r in E for x in r) <= Q(1, 2)
    S = add(scale(eye(2), shift), E)
    Si = inv(S)
    G = [P[i] + W[i] for i in range(2)] + [
        trans(W)[i] + add(R, scale(eye(2), shift))[i] for i in range(2)
    ]
    Gi = inv(G)
    assert mul(G, Gi) == eye(4)
    assert max(Si[i][i] for i in range(2)) <= Q(1, t + 9 * len(P))
    assert max(Pi[i][i] for i in range(2)) <= Q(2, t)
    checks = 0
    for v in product(range(-3, 4), repeat=4):
        x, y = v[:2], v[2:]
        w = tuple(y[j] - dot(x, col) for j, col in enumerate(trans(A)))
        left = dot(v, [dot(row, v) for row in Gi])
        top = dot(x, [dot(row, x) for row in Pi])
        tail = dot(w, [dot(row, w) for row in Si])
        assert left == top + tail and tail >= 0
        assert not any(x) or top >= Q(1, t + 8 * len(P))
        checks += 1
    # Check the exact trace identity independently on a genuine integral factor.
    X = [(2, 0), (0, 3), (1, -1), (0, 0), (0, 0)]
    Y = [(2, 1), (-1, 2), (1, -2), (1, 3), (2, 1)]
    P = gram(X)
    W = mul(trans(X), Y)
    A = mul(inv(P), W)
    negative = [tuple(-x for x in row) for row in mul(X, A)]
    neg_schur = [tuple(-x for x in row) for row in mul(trans(W), A)]
    assert gram(add(Y, negative)) == add(gram(Y), neg_schur)
    return checks


def upper_parameters():
    assert 4 * 9 * 2**4 <= 5**4
    assert 7 * 256 == 1792
    assert 6 * (1 + 1792 // 2) < 2**13 and Q(26, 256) < Q(1, 4)
    cases = 0
    for k in [8192, 8193, 8447, 8448, 16383, 16384]:
        for n in [2**k, 2**k + 1, 2 ** (k + 1) - 1]:
            t = n * (k // 256)
            D = n * (n + 1) // 2
            assert 32 * n <= t and k * n <= 512 * t and 256 * t <= k * n
            assert (2 * isqrt(n) + 1) ** 2 >= n
            assert D * k - 2 > 52 * n * t
            assert 4096 * t >= 2 * (2 * n + 1) * (k + 3)
            assert 2 * (t - 8 * n) > t + 11 * n and t - 8 * n > Q(t, 2)
            assert (
                t + 8 * n < t + 9 * n <= t + 10 * n - Q(n, 2) <= t + 10 * n + Q(n, 2) <= t + 11 * n
            )
            assert (t + 8 * n) + (t + 11 * n) <= 7 * t
            cases += 1
    return cases


def factor_spheres():
    # Canonical row sign (first nonzero positive). Increasing trace enumerates
    # all sums allowing arbitrary repetition and arbitrary nonzero row count.
    totals = []
    wins = []
    for d, cap, heights in [(2, 12, (2, 3, 4)), (3, 9, (2, 3, 4)), (4, 6, (2, 3, 4))]:
        rows = []
        q = isqrt(cap)
        for a in product(range(-q, q + 1), repeat=d):
            p = dot(a, a)
            if not 1 <= p <= cap or next(x for x in a if x) < 0:
                continue
            v = tuple(a[i] * a[j] for i in range(d) for j in range(i, d))
            assert sum(abs(z) for z in a) ** 2 <= p * p
            rows.append((p, v))
        counts = [set() for _ in range(cap + 1)]
        counts[0].add((0,) * (d * (d + 1) // 2))
        for p, v in rows:
            for s in range(p, cap + 1):
                for a in counts[s - p]:
                    counts[s].add(tuple(x + y for x, y in zip(a, v, strict=True)))
        sphere = [1] + [0] * cap
        for n in range(1, d * max(heights) + 1):
            sphere = [
                sphere[k] + 2 * sum(sphere[k - j * j] for j in range(1, isqrt(k) + 1))
                for k in range(cap + 1)
            ]
            if n % d == 0 and n // d in heights:
                for L in range(cap + 1):
                    if len(counts[L]) > sphere[L]:
                        wins.append((d, L, n // d, len(counts[L]), sphere[L]))
                    assert sphere[L] <= 2**L * comb(n + L, L)
                    if L <= n:
                        assert sphere[L] >= 2**L * comb(n, L)
        totals.append((len(rows), sum(map(len, counts)), sphere[-1]))
    assert wins == [
        (2, 8, 2, 49, 24),
        (2, 12, 2, 113, 96),
        (3, 8, 2, 1485, 1020),
        (3, 9, 2, 2615, 876),
    ]
    assert totals == [(18, 521, 31808), (61, 5640, 472760), (116, 4350, 525952)]
    return tuple(totals), len(wins)


def trace_parameters():
    B = 2**12
    A = 2**24
    assert 12 * 2**8 <= B and 18 * 2**7 <= B
    assert 256 * B * 16 == A
    assert sum(Q(j, 2**j) for j in range(128)) == 2 - Q(129, 2**127)
    assert Q(2, 16) + 2 < 5
    assert 128**8 <= 2**128 and 129**8 < 2 * 128**8
    assert 16 * 128**3 <= A * 2**128 and 129**3 < 2 * 128**3
    assert 2**24 * 2 < 2**128
    cases = 0
    for w in (128, 129, 191, 192, 255, 256, 511, 1024, 4096):
        for d in (2**w, 2**w + 1, 2 ** (w + 1) - 1):
            H = (A * d * d + w * w - 1) // (w * w)
            N = H * d
            D = d * (d + 1) // 2
            assert B <= H <= 2**10 * d * d and 16 * w * d * d <= N <= 2**10 * d**3
            assert (4 * d * d) ** 4 * 2 ** (3 * w) <= N**4
            assert 4 * B * d * d <= d * H and N >= 4 * B * d * d
            assert 3 * w - 28 >= 2 * w
            assert D * 16 <= 9 * d * d and D * (3 * w + 15) < 2 * w * d * d
            assert (N - 4) > max(4 * D, 2 * D * (3 * w + 15))
            for L in (1, H // B - 1, H // B, H // B + 1, H, d * d, 4 * d * d):
                if L < 1:
                    continue
                b0 = Q(B * L, H)
                assert b0 <= min(L, d)
                assert Q(256 * d * d, w * w) * b0 <= Q(L, 16)
                assert N >= B * L
                cases += 1
    return cases


def orbit_controls():
    dimensions = 0
    for w in (32768, 32769, 65535, 65536, 131072):
        for d in (2**w, 2 ** (w + 1) - 1):
            H0 = (2**24 * d * d + w * w - 1) // (w * w)
            H = 2**512 * H0
            assert d <= H0 and 32 * H0 <= d * d and H <= d**3
            assert 2 * H <= 2 ** (4 * w) and H >= 8 * w + 8
            assert 2 ** (w // 2) * w <= 8 * d
            assert Q(24 * w, 64) * H + 4 * d <= (w // 2) * H
            assert 256 < 513
            h = min(H, d * d // 16)
            N = h * d
            D = d * (d + 1) // 2
            assert H0 <= h and 16 * w * d * d <= N <= d**3
            assert D * (3 * w + 5) < 2 * w * d * d
            assert 4 * h * 4 * w <= w * d * d and N - 4 > 4 * D
            assert (N - 4) * 2 - w * d * d > 4 * D * (3 * w + 5)
            for L in (H + 1, w * H // 64):
                t = L - 4
                m = (t + w - 1) // w
                assert m * d >= t and m * w <= 2 * L and m + 4 <= H
                assert 4 * (w + 2) < L
            dimensions += 1
    # Independent enumeration of two disjoint, Gram-preserving injections.
    n = 3
    rows = [v for v in product((-1, 0, 1), repeat=n) if any(v) and next(x for x in v if x) > 0]
    e = (1, 0, 0)
    f = (2, 0, 0)
    base = {t for t in combinations_with_replacement(rows, 4) if sum(dot(v, v) for v in t) == 7}
    left = set()
    right = set()
    for t in base:
        a = tuple(sorted(t + (e,) * 4))
        b = tuple(sorted(t + (f,)))
        assert gram(a) == gram(b)
        left.add(a)
        right.add(b)
    assert len(left) == len(right) == len(base) and left.isdisjoint(right)
    assert len(base) == 312
    return dimensions, len(base)


def round_controls():
    assert 2**32 >= 1024 * 16**2 and 4 * 16**2 > 17**2
    assert 4 * 2 <= 3**2 and 6 * (1 + 3) <= 32
    assert Q(1, 128) + Q(1, 8) + Q(1, 128) + Q(1, 8) < (1 - Q(5, 16)) / 2
    assert Q(18, 2048) < Q(1, 24)
    for J in (2**17, 2**17 + 1, 2**18 - 1, 2**18):
        first = (J + 1) // 2
        B = 2 * (J // 4096)
        assert 3 * (J - 1 - first) >= J
        assert B * 2048 <= J <= 2**first and 4 * 2 ** (J - 2) == 2**J
        assert 8 <= B // 2
    checks = 0
    for w in range(16, 161):
        n = 2**w
        for r in range(w + 1):
            p = 2 ** (w - r)
            scores = [
                Q(5 + r, 2**j)
                for j in range(w.bit_length())
                if 4 * 2**j <= w and p > (n >> (4 * 2**j))
            ]
            assert sum(scores, Q(0)) <= 18
            checks += 1
    # Exact expectation of the sample average for a small nontrivial population.
    rows = [(1, 1), (1, 0)]
    budget = 4
    grams = [gram([r]) for r in rows]
    mass = [dot(r, r) for r in rows]
    target = add(*grams)
    pop = [
        tuple(Q(budget * x, m) for line in g for x in line)
        for g, m in zip(grams, mass, strict=True)
    ] + [(Q(0),) * 4]
    mass.append(budget - sum(mass))
    target = tuple(x for r in target for x in r)
    assert [
        Q(sum(m * v[j] for m, v in zip(mass, pop, strict=True)), budget) for j in range(4)
    ] == list(target)
    errors = []
    for q in (1, 2, 3, 4):
        total = Q(0)
        for seq in product(range(3), repeat=q):
            prob = Q(1)
            for r in seq:
                prob *= Q(mass[r], budget)
            estimate = [Q(sum(pop[r][j] for r in seq), q) for j in range(4)]
            total += prob * sum((x - y) ** 2 for x, y in zip(estimate, target, strict=True))
        assert total <= Q(budget**2, q)
        errors.append(total * q)
    assert errors == [Q(5)] * 4
    return checks, errors[0]


def block_controls():
    checks = 0
    for n in range(2, 40):
        for t in range(2, min(n, 8) + 1):
            lower = Q(comb(n, t), comb(t, 2) * comb(n - 2, t - 2))
            assert lower == Q(comb(n, 2), comb(t, 2) ** 2) >= Q(n * n, t**4)
            checks += 1
    for k, Q0, w in product(range(1, 5), (8, 13, 32), (10, 20, 30)):
        for t in range(2, 6):
            denom = Q0 ** (k * t * (t - 1))
            L = 16 * t**4 * denom * (k + 1) * w
            assert L * L == 16 * (k + 1) * w * L * denom * t**4
    # Seven triples on seven labels. No bit (a,coordinate of c) is reused.
    used = set()
    for a in range(7):
        labels = tuple((a + j) % 7 for j in (0, 1, 3))
        bits = {(i, 2 * j + h) for i in labels for j in labels if i != j for h in (0, 1)}
        assert not used & bits
        used |= bits
    assert len(used) == 84
    # Concrete grouping and exact recovery from a shared sum and coordinate rows.
    groups = 0
    for masks in product(range(1, 16), repeat=3):
        A = [
            tuple((i + 1) * (-1) ** j if m & (1 << j) else 0 for j in range(4))
            for i, m in enumerate(masks)
        ]
        if any(masks[i] & masks[j] for i, j in combinations(range(3), 2)):
            continue
        y = tuple(map(sum, trans(A)))
        assert dot(y, y) == sum(dot(a, a) for a in A)
        for i, m in enumerate(masks):
            allowed = set(j for j in range(4) if not (m & (1 << j)))
            restored = list(y)
            for j in allowed:
                restored[j] -= y[j]
            assert tuple(restored) == A[i]
        assert gram(A) != gram([y])
        groups += 1
    # Maximal collection forces a loss of at least one coordinate in other blocks.
    for masks in product(range(1, 8), repeat=4):
        taken = set()
        common = 0
        for block, m in zip((0, 0, 1, 2), masks, strict=True):
            if block not in taken and not m & common:
                taken.add(block)
                common |= m
        for block, m in zip((0, 0, 1, 2), masks, strict=True):
            assert block in taken or (m & ~common).bit_count() < m.bit_count()
    assert groups == 60
    return checks, groups, 7**4


def negative_controls():
    # Two distinct binary cliques collide when multiplicities are allowed.
    left = [(1, 1, 0), (1, 0, 1), (0, 1, 1)]
    right = [(1, 1, 1), (1, 0, 0), (0, 1, 0), (0, 0, 1)]
    assert gram(left) == gram(right) == [[2, 1, 1], [1, 2, 1], [1, 1, 2]]
    # Two disjoint column groups can occupy common rows, with signed cancellation.
    a = [(1, 1), (1, -1)]
    assert gram(a) == scale(eye(2), 2)
    assert gram(a) == gram([(1, 0), (1, 0), (0, 1), (0, 1)])
    # Many distinct orthogonal columns can share the same rows.
    cells = 0
    for q in range(1, 7):
        n = 2**q
        walsh = [tuple((-1) ** ((i & j).bit_count()) for j in range(n)) for i in range(n)]
        assert gram(walsh) == scale(eye(n), n)
        cells += n * n
    # Arbitrarily separated scales. For odd a choose b=(a^2-1)/2.
    # Then a^2+b^2=(b+1)^2.
    # Here each scalar layer has length one, and their sum still has length one.
    for h in range(1, 65):
        a = 2**h + 1
        b = (a * a - 1) // 2
        assert a * a + b * b == (b + 1) ** 2
        assert b * 2 >= (2**h) * a
    # Two columns, independent layers, arbitrarily large ratio and zero mixed term.
    for h in range(1, 65):
        v = 2**h
        assert gram([(1, v), (1, -v)]) == [[2, 0], [0, 2 * v * v]]
    for n in range(1, 9):
        t = 32 * n
        assert t > 4
        for mask in range(1, 1 << n):
            occupied = sum(bool(mask & (1 << i)) for i in range(n) for _ in range(t))
            assert occupied == t * mask.bit_count()
            assert occupied + t * (n - mask.bit_count()) == t * n
    return cells


def check_method_limits():
    expected = {
        "DUAL-UNITS": 1024,
        "DUAL-CHARACTERS": (4095, 512),
        "DUAL-SCHUR": 2401,
        "DUAL-SCALES": 18,
        "TRACE-ALLOCATIONS": 189,
        "TRACE-SPHERES": (((18, 521, 31808), (61, 5640, 472760), (116, 4350, 525952)), 4),
        "ROW-ORBITS": (10, 312),
        "DYADIC": (12905, Q(5)),
        "BLOCKS": (245, 60, 2401),
        "COLLISIONS": 5460,
    }
    reports = (
        ("DUAL-UNITS", shear_control(), "signed units, threshold 2"),
        ("DUAL-CHARACTERS", characters(), "cyclic groups and dyadic matrices"),
        ("DUAL-SCHUR", extension(), "dual evaluations, Schur identity"),
        ("DUAL-SCALES", upper_parameters(), "endpoint dimensions, H/t=1792"),
        ("TRACE-ALLOCATIONS", trace_parameters(), "trace partitions, B=4096 and A=16777216"),
        ("TRACE-SPHERES", factor_spheres(), "(rows, all Grams, last sphere), small-height wins"),
        ("ROW-ORBITS", orbit_controls(), "dimensions, disjoint orbit pairs"),
        ("DYADIC", round_controls(), "dyadic weights, sample variance times sample size"),
        ("BLOCKS", block_controls(), "packings, shared sums, maximal collections"),
        ("COLLISIONS", negative_controls(), "Walsh entries, plus 128 separated-scale tests"),
    )
    assert len(reports) == len(expected)
    assert {tag: value for tag, value, _ in reports} == expected
    return [(tag, f"{value} {title}") for tag, value, title in reports]


def check_new_results():
    bilinear()
    small_witnesses()
    assert e8_check() == 135
    assert eight_checks() == (7, 8, 25, 26, 300)
    assert triple_span() == 80
    assert fourteen_row_control() == (1093, 38, 1028, 158619)
    assert binary_checks() == (ORBITS, MOVES)
    results = [
        ("BLOCK-SHEAR", "unsheared identity, 29 and 2197 skew tests, 360 generator checks"),
        ("SMALL-GRAM", "lengths 11, 11, 13 and three nonrepresentable controls"),
        ("GENUS", "135 nonzero singular classes in one orbit"),
        ("BINARY", "377 records, 20 classes reduced to 11 then 8"),
        ("LIFT-3", "80 perpendicular spans, 240 fifth-row tests"),
        ("CONTROL-14", "1093 relations, 38 reflections, 1028 lifts, 158619 pairs"),
        ("PROJECTION-8", "dependencies 7 or 8, distinct counts 25 or 26, 300 pairs"),
    ]
    return results + ternary() + check_method_limits()


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--mutate", action="store_true",
                        help="corrupt one pivot before the exact Gram comparison")
    parser.add_argument("--mutate-gram", action="store_true",
                        help="erase one clique edge without changing the trace")
    parser.add_argument("--mutate-gauss", action="store_true",
                        help="interchange two conjugate exponents at conductor 65")
    parser.add_argument("--mutate-inverse", action="store_true",
                        help="replace an inverse by its index in degree nine")
    args = parser.parse_args()
    results = (check_budget(), ranks(), check_digits(), boundary_digits(), check_kernel(),
               *check_embeddings(args.mutate), *sweeps(), check_pullback(), pullback(),
               check_trace(), descent(), check_graph(), *check_algebras(), hamilton(),
               ideal(), check_diagonal(), check_target(), targets(), *check_pell(),
               *check_unit(), cut(), exhaust(), height())
    assert len(set(CASES)) == len(CASES) == len(results) == 29
    assert all(isinstance(line, str) and line for line in results)
    lines = list(zip(CASES, results, strict=True)) + check_extensions(args)
    assert len({case for case, _ in lines}) == len(lines) == 59
    lines.extend(check_new_results())
    assert len({case for case, _ in lines}) == len(lines) == 84
    for name, line in lines:
        print(name, line)


if __name__ == "__main__":
    main()
