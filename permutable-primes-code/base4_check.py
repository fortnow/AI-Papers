#!/usr/bin/env python3
"""
Checks for the claim: in base 4 there are only finitely many permutable primes.

Part 1: brute force, every digit multiset of length n <= NB (all digits 0..3),
        list those all of whose distinct arrangements are prime.
Part 2: for 9 <= n <= NMAX and every k (number of 3s among digits {1,3}),
        build the explicit arrangement named in the proof and check that the
        claimed divisor is a proper divisor.
Part 3: independent sanity check with sympy.isprime for 9 <= n <= 16.
"""
from itertools import combinations, combinations_with_replacement, permutations
from sympy import isprime

def val(digs, b=4):            # digs[0] is the units digit
    return sum(d * b**i for i, d in enumerate(digs))

def from_S(n, S):               # 3s at positions in S, 1s elsewhere
    return (4**n - 1)//3 + 2*sum(4**i for i in S)

def from_T(n, T):               # 1s at positions in T, 3s elsewhere
    return 4**n - 1 - 2*sum(4**i for i in T)

# ---------- Part 1 ----------
def brute(b, NB):
    out = []
    for n in range(1, NB+1):
        for ms in combinations_with_replacement(range(b), n):
            if n > 1 and ms[-1] == 0:      # all zeros
                continue
            arr = set(permutations(ms))
            if all(isprime(val(a, b)) for a in arr):
                out.append((n, ''.join(map(str, sorted(ms))),
                            sorted(val(a, b) for a in arr)))
    return out

print("Part 1: base-4 digit multisets (length <= 8) with every arrangement prime")
for n, ms, vals in brute(4, 8):
    print(f"  n={n} digits={ms} values={vals}")

# ---------- Part 2 ----------
def witness(n, k):
    """Return (N, d, reason): N an arrangement of k 3s and n-k 1s, d a proper divisor."""
    l = n - k
    if k == 0:
        N = from_S(n, [])
        d = 2**n + 1 if n % 2 == 0 else 2**n - 1
        return N, d, "repunit"
    if l % 3 == 0:
        return from_S(n, range(k)), 3, "digit sum"
    if min(k, l) >= 4:
        eps = n % 2
        lo, hi = max(0, k - (n+1)//2), min(k, n//2)
        for j in range(lo, hi+1):
            if (eps + 2*k + j) % 5 == 0:
                S = [2*t+1 for t in range(j)] + [2*t for t in range(k-j)]
                return from_S(n, S), 5, "mod 5"
        raise AssertionError("mod 5 window failed")
    if l == 1:
        return from_T(n, [1]), 2**n - 3, "4^n-9"
    if l == 2:
        if n % 2 == 0: return from_T(n, [0, 1]), 5, "l=2"
        if n % 6 == 1: return from_T(n, [0, 1]), 7, "l=2"
        if n % 6 == 3: return from_T(n, [2, 4]), 13, "l=2"
        if n % 6 == 5: return from_T(n, [2, 5]), 7, "l=2"
    if k == 1:
        if n % 2 == 0: return from_S(n, [(n-2)//2]), 2**(n+1) - 1, "k=1 algebraic"
        if n % 6 == 5: return from_S(n, [0]), 7, "k=1"
        if n % 6 == 3: return from_S(n, [4]), 13, "k=1"
    if k == 2:
        if n % 2 == 0: return from_S(n, [0, 1]), 5, "k=2"
        return from_S(n, [0, 2]), 5, "k=2"
    if k == 3:
        if n % 3 == 1: return from_S(n, [1, 2, 4]), 7, "k=3"
        if n % 3 == 2: return from_S(n, [1, 2, 5]), 7, "k=3"
    raise AssertionError(f"uncovered case n={n} k={k}")

NMAX = 400
cnt = 0
for n in range(9, NMAX+1):
    for k in range(0, n+1):
        N, d, why = witness(n, k)
        # N really has k threes and n-k ones in base 4
        digs = []
        M = N
        while M: digs.append(M % 4); M //= 4
        assert len(digs) == n and digs.count(3) == k and digs.count(1) == n-k, (n, k, why)
        assert 1 < d < N and N % d == 0, (n, k, why)
        cnt += 1
print(f"Part 2: all {cnt} cases (9 <= n <= {NMAX}, 0 <= k <= n) have the claimed proper divisor")

# ---------- Part 3 ----------
for n in range(9, 17):
    for k in range(0, n+1):
        assert any(not isprime(from_S(n, S)) for S in combinations(range(n), k)), (n, k)
print("Part 3: independent check, 9 <= n <= 16: every (n,k) has a composite arrangement")
