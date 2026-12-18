"""Exact finite certificates for quadratic Waring bounds and higher even powers.

Python 3.10 or later. All inputs are embedded. Matrix entries are integers or
fractions. The two embedding routines take compatible bases as input and
check every Schur complement and inverse trace. No shortest-vector oracle
or floating-point linear algebra is used.
"""
import argparse
import sys
from fractions import Fraction as Q
from itertools import product
from math import comb, gcd, isqrt, prod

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


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--mutate", action="store_true",
                        help="corrupt one pivot before the exact Gram comparison")
    args = parser.parse_args()
    results = (check_budget(), ranks(), check_digits(), boundary_digits(), check_kernel(),
               *check_embeddings(args.mutate), *sweeps(), check_pullback(), pullback(),
               check_trace(), descent(), check_graph(), *check_algebras(), hamilton(),
               ideal(), check_diagonal(), check_target(), targets(), *check_pell(),
               *check_unit(), cut(), exhaust(), height())
    assert len(set(CASES)) == len(CASES) == len(results) == 29
    assert all(isinstance(line, str) and line for line in results)
    for name, line in zip(CASES, results, strict=True):
        print(name, line)


if __name__ == "__main__":
    main()
