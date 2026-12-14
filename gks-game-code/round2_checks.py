"""Standalone checks from the working notes behind gks-game-subpolynomial.tex: the marker rule, the rounding inequalities and the local-basis protocol. Python 3.10+, no dependencies."""
from itertools import combinations, permutations, product
from math import log, prod
from random import Random

def span(xs):
    s = {0}
    for x in xs:
        s |= {x ^ y for y in s}
    return s

def insert(basis, x):
    while x:
        p = x.bit_length() - 1
        if p not in basis:
            basis[p] = x
            return True
        x ^= basis[p]
    return False

def spread(t, a, m):
    # Polynomial bases modulo x^2+x+1, x^3+x+1, x^4+x+1, x^7+x+1.
    assert 1 <= t <= a and a in (2, 3, 4, 7) and m <= 2**a
    def mul(u, v):
        z = 0
        while v:
            if v & 1:
                z ^= u
            v >>= 1
            u <<= 1
            if u >> a:
                u ^= (1 << a) | 3
        return z
    labels = [x | (mul(x, j) << t) for j in range(m) for x in range(1, 1 << t)]
    assert len(set(labels)) == len(labels) and 0 not in labels
    return labels

def slow(order, H, w, r=1, interventions=None):
    # Direct forward computation, with no knowledge of future order.
    U = set(range(len(H)))
    s, pure = 0, True
    c, v = set(), set()
    for q in order:
        U.remove(q)
        S = span(H[i] for i in U)
        forced = H[q] not in S
        if forced:
            b = int(s not in S)
        else:
            b = int(H[q] not in span(H[i] for i in U if i//w == q//w))
        if b:
            s ^= H[q]
            c.add(q)
        assert s in S
        if interventions is not None and q in interventions:
            bit = interventions[q]
            pure = False
        else:
            bit = b ^ (pure and len(U) < r)
        if bit:
            v.add(q)
    return c, v

def fast(order, H, w):
    # Offline simulator for the same shadow. Reverse scans only compute pivots.
    g, l, piv, c = {}, {}, {}, set()
    for q in reversed(order):
        if insert(g, H[q]):
            piv[q] = H[q]
        if insert(l.setdefault(q//w, {}), H[q]) and q not in piv:
            c.add(q)
    s = syndrome(c, H)
    # Solve in the original pivot columns, tagging combinations by bit mask.
    basis = {}
    for j, x in enumerate(piv.values()):
        tag = 1 << j
        while x:
            p = x.bit_length()-1
            if p not in basis:
                basis[p] = x, tag
                break
            y, z = basis[p]
            x ^= y
            tag ^= z
        assert x
    mask = 0
    while s:
        y, z = basis[s.bit_length()-1]
        s ^= y
        mask ^= z
    c.update(q for j, q in enumerate(piv) if (mask >> j) & 1)
    assert syndrome(c, H) == 0 and order[-1] in piv
    return c

def syndrome(c, H):
    z = 0
    for q in c:
        z ^= H[q]
    return z

def bound(t, a, m):
    R = t+a
    return max(R * 2**(t-1), m*t + (R-1)*(2**(t-1)-1))

def decode(v, H, lookup, t, a, m):
    # Bob sees only the actual ones and public parameters.
    s = syndrome(v, H)
    if s:
        return {lookup[s]}
    w = (1 << t)-1
    groups = [[] for _ in range(m)]
    for q in v:
        groups[q//w].append(H[q])
    h = t*m - len(v)
    assert 0 <= h <= t+a
    J = set(v) if h < t+a else set()
    for j, D in enumerate(groups):
        S = span(D)
        assert len(S) == 1 << len(D)
        if len(D) != t:
            J.update(q for q in range(j*w, (j+1)*w) if H[q] not in S)
    return J

def check_spread(t, a, m, reps=None):
    H = spread(t, a, m)
    lookup = {x:q for q, x in enumerate(H)}
    n, w = len(H), 2**t-1
    rng = Random(1234)
    def samples():
        yield list(range(n))
        for i in range(reps-1):
            p = list(range(n))
            rng.shuffle(p)
            if i % 3 == 1:
                p.sort(key=lambda q: q//w)
            if i % 3 == 2:
                p.sort(key=lambda q: q%w)
            yield p
    orders = permutations(range(n)) if reps is None else samples()
    peak = count = 0
    for order in orders:
        q = order[-1]
        c = fast(order, H, w)
        if n <= 16:
            assert (c, c ^ {q}) == slow(order, H, w)
        for v in (c, c ^ {q}):
            J = decode(v, H, lookup, t, a, m)
            assert q in J and len(J) <= bound(t, a, m)
            if v != c:
                assert J == {q}
            count += 1
            peak = max(peak, len(J))
    B = bound(t, a, m)
    print('spread', (t,a,m), 'outcomes', count, 'peak', peak, 'bound', B,
          'N', B*n, 'exponent', round(log(B,B*n), 9))

def check_markers():
    # Nontrivial distance-five repetition code, columns sum to zero.
    H = [1, 2, 4, 8, 15]
    n, r = len(H), 2
    table = {syndrome(D,H):set(D) for k in range(r+1)
             for D in combinations(range(n), k)}
    assert len(table) == 16
    count = 0
    for order in permutations(range(n)):
        shadow, _ = slow(order,H,n,r)
        for k in range(r+1):
            for I in combinations(order,k):
                if k == r and order[-1] not in I:
                    continue
                for bits in product((0,1),repeat=k):
                    c, v = slow(order,H,n,r,dict(zip(I,bits)))
                    D = table[syndrome(v,H)]
                    assert c == shadow == v ^ D
                    assert len(D) < r or order[-1] in D
                    assert I or len(D) == r
                    count += 1
    print('marker outcomes', count)

def check_rounding():
    # Compare T_j by integer powers. Exact ceilings of T_j / P_i.
    count = 0
    for N in list(range(1,401)) + [10**e for e in (6,12,30,60,100,300,1000)]:
        L = N.bit_length()
        def weights(j):
            return [L**(i*(i+1)//2) for i in range(j)] + [L**(j*(j-1)//2)]
        best, U = 0, N
        for k in range(1,17):
            V = N * prod(weights(k))
            assert V == N * L**((k-1)*k*(k+4)//6)
            if V**(best+1) < U**(k+1):
                best, U = k, V
            d = best+1
            lo, hi = 0, 1 << ((U.bit_length()+d-1)//d)
            while lo+1 < hi:
                mid = (lo+hi)//2
                if mid**d >= U:
                    hi = mid
                else:
                    lo = mid
            P = weights(best)
            M = [(hi+p-1)//p for p in P]
            assert max(P)**d <= U and prod(M) >= N
            assert sum(p*m for p,m in zip(P,M))**d <= (2*d)**d * U
            count += 1
    print('rounding cases', count)

if __name__ == '__main__':
    check_markers()
    check_rounding()
    check_spread(2,2,3)
    check_spread(3,3,2,1000)
    check_spread(4,4,12,1000)
    check_spread(6,7,100,200)
