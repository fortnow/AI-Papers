"""Independent implementation and check of round 2, Section 4 (local-basis block protocol).
Part A: every arrival order of a block, by memoised search over (unseen set, word so far).
Part B: the two table rows, with random, structured and one deliberately worst-case order."""
import sys, time, random
IRRED = {2: 0b111, 3: 0b1011, 4: 0b10011, 5: 0b100101, 6: 0b1000011, 7: 0b10000011}

def gmul(u, v, a):
    z = 0
    while v:
        if v & 1: z ^= u
        v >>= 1; u <<= 1
        if u >> a: u ^= IRRED[a]
    return z

def labels(t, a, m):
    assert 1 <= t <= a and m <= 1 << a
    L = [x | (gmul(x, z, a) << t) for z in range(m) for x in range(1, 1 << t)]
    assert len(set(L)) == len(L) and 0 not in L
    return L

def bound(t, a, m):
    R = t + a
    return max(R << (t - 1), m * t + (R - 1) * ((1 << (t - 1)) - 1))

def coloops(pos, H):
    """pos: list of positions.  Returns (set of positions whose label is outside the span
    of the others, function giving the coordinates of a vector in the chosen basis)."""
    basis = {}                                  # pivot -> (vec, tag)   tag = mask over pos indices
    used = 0
    for k, q in enumerate(pos):
        x, tag = H[q], 1 << k
        while x:
            p = x.bit_length() - 1
            if p in basis:
                y, ty = basis[p]; x ^= y; tag ^= ty
            else:
                basis[p] = (x, tag); break
        if not x:                               # dependent: tag minus own bit is its circuit
            used |= tag ^ (1 << k)
    inbasis = 0
    for _, tg in basis.values():
        inbasis |= tg                           # every position ever tagged into a basis vector
    # basis originals are exactly the positions whose insertion succeeded
    orig = set()
    b2 = {}
    for k, q in enumerate(pos):
        x = H[q]
        while x:
            p = x.bit_length() - 1
            if p in b2: x ^= b2[p]
            else: b2[p] = x; orig.add(k); break
    col = {pos[k] for k in orig if not (used >> k) & 1}
    def coords(s):
        tag = 0
        while s:
            p = s.bit_length() - 1
            y, ty = basis[p]; s ^= y; tag ^= ty
        return {pos[k] for k in range(len(pos)) if (tag >> k) & 1}
    return col, coords

class Block:
    def __init__(self, t, a, m):
        self.t, self.a, self.m = t, a, m
        self.w = (1 << t) - 1
        self.n = m * self.w
        self.R = t + a
        self.H = labels(t, a, m)
        self.look = {x: q for q, x in enumerate(self.H)}
        self.B = bound(t, a, m)
    def shadow_bits(self, U, s):
        """U: list of unseen positions (including the arriving one).  Returns dict q -> shadow
        bit Alice would give q if it arrived now.  Uses only U and s: an online rule."""
        H, w = self.H, self.w
        bcol, coords = coloops(U, H)
        rep = coords(s)                          # s as a sum of basis labels among U
        out = {}
        segs = {}
        for q in U: segs.setdefault(q // w, []).append(q)
        scol = set()
        for z, P in segs.items():
            scol |= coloops(P, H)[0]
        assert bcol <= scol
        for q in U:
            if q in bcol: out[q] = 1 if q in rep else 0
            elif q in scol: out[q] = 1
            else: out[q] = 0
        return out
    def decode(self, ones):
        """Bob.  ones: set of positions holding 1."""
        H, w, t, R = self.H, self.w, self.t, self.R
        s = 0
        for q in ones: s ^= H[q]
        if s:
            return {self.look[s]} if s in self.look else None
        D = {}
        for q in ones: D.setdefault(q // w, []).append(H[q])
        h = self.m * t - len(ones)
        if not 0 <= h <= R: return None
        J = set(ones) if h < R else set()
        for z in range(self.m):
            d = D.get(z, [])
            if len(d) == t: continue
            sp = {0}
            for x in d: sp |= {x ^ y for y in sp}
            if len(sp) != 1 << len(d): return None
            J |= {q for q in range(z * w, (z + 1) * w) if H[q] not in sp}
        return J

def exhaustive(t, a, m):
    blk = Block(t, a, m); n, H = blk.n, blk.H
    t0 = time.time()
    seen = set(); stack = [((1 << n) - 1, 0)]
    finals = {}                                  # codeword -> set of possible last positions
    while stack:
        key = stack.pop()
        if key in seen: continue
        seen.add(key)
        Um, ones = key
        U = [q for q in range(n) if (Um >> q) & 1]
        s = 0
        for q in range(n):
            if (ones >> q) & 1: s ^= H[q]
        bits = blk.shadow_bits(U, s)
        if len(U) == 1:
            q = U[0]
            finals.setdefault(ones | (bits[q] << q), set()).add(q)
            continue
        for q in U:
            stack.append((Um & ~(1 << q), ones | (bits[q] << q)))
    worst_list = worst_true = 0
    for c, lasts in finals.items():
        cs = {q for q in range(n) if (c >> q) & 1}
        J = blk.decode(cs)
        assert J is not None and lasts <= J, "Bob misses a possible last position"
        assert len(J) <= blk.B
        worst_list = max(worst_list, len(J)); worst_true = max(worst_true, len(lasts))
        for q in lasts:
            assert blk.decode(cs ^ {q}) == {q}
    print("  (t,a,m)=%-9s n=%-3d states=%-8d codewords=%-6d worst Bob list=%-3d true max degree=%-3d bound B=%-3d %.0fs" %
          ((t, a, m), n, len(seen), len(finals), worst_list, worst_true, blk.B, time.time() - t0))
    sys.stdout.flush()

# ---- offline simulation of one order (reverse elimination finds the drops) --------------
def run_order(blk, order):
    H, w = blk.H, blk.w
    g = {}; l = {}
    bdrop = set(); sdrop = set()
    for q in reversed(order):
        x = H[q]
        while x:
            p = x.bit_length() - 1
            if p in g: x ^= g[p]
            else: g[p] = x; bdrop.add(q); break
        lz = l.setdefault(q // w, {}); x = H[q]
        while x:
            p = x.bit_length() - 1
            if p in lz: x ^= lz[p]
            else: lz[p] = x; sdrop.add(q); break
    assert bdrop <= sdrop and order[-1] in bdrop
    c = set(); s = 0
    later = [q for q in order if q in bdrop]     # block drops in arrival order
    for i, q in enumerate(order):
        if q in bdrop:
            # s = u + eps*H[q], u in span of labels still unseen; those have rank = #later drops
            rest = later[later.index(q) + 1:]
            b = {}
            for r_ in rest:
                x = H[r_]
                while x:
                    p = x.bit_length() - 1
                    if p in b: x ^= b[p]
                    else: b[p] = x; break
            x = s
            while x:
                p = x.bit_length() - 1
                if p in b: x ^= b[p]
                else: break
            bit = 1 if x else 0
        else:
            bit = 1 if q in sdrop else 0
        if bit: c.add(q); s ^= H[q]
    assert s == 0
    return c

def check_run(blk, order, stats):
    c = run_order(blk, order); q = order[-1]
    J = blk.decode(c)
    assert J is not None and q in J and len(J) <= blk.B
    assert blk.decode(c ^ {q}) == {q}
    stats[0] = max(stats[0], len(J)); stats[1] += 1

def worst_case_order(blk, rng):
    """Carol steers the syndrome so that all but one of the R block drops get shadow bit 0,
    one per segment, and the last position is one of the zeros."""
    t, m, w, R, H, n = blk.t, blk.m, blk.w, blk.R, blk.H, blk.n
    def spanset(vs):
        sp = {0}
        for x in vs: sp |= {x ^ y for y in sp}
        return sp
    while True:                                  # R independent labels from R different segments
        zs = rng.sample(range(m), R)
        f = [z * w + rng.randrange(w) for z in zs]
        if len(spanset([H[q] for q in f])) == 1 << R: break
    target = H[f[0]]                             # only f[0] gets bit 1; the last position is f[-1]
    def basis_with_sum(z, want, must=None):
        """a basis of V_z (as positions), containing `must` if given, whose labels other than
        `must` sum to `want`."""
        P = list(range(z * w, (z + 1) * w))
        for _ in range(20000):
            rng.shuffle(P)
            b = [must] if must is not None else []
            sp = spanset([H[q] for q in b])
            for q in P:
                if H[q] not in sp:
                    b.append(q); sp |= {H[q] ^ y for y in sp}
                if len(b) == t: break
            tot = 0
            for q in b:
                if q != must: tot ^= H[q]
            if want is None or tot == want: return b, tot
        return None, None
    bases = {}; acc = 0
    fz = dict(zip(zs, f))
    free = [z for z in range(m) if z not in fz]
    solve = free[:4]
    for z in range(m):
        if z in solve: continue
        b, tot = basis_with_sum(z, None, fz.get(z)); bases[z] = b; acc ^= tot
    need = acc ^ target                          # must be supplied by the four reserved segments
    segvecs = [[H[q] for q in range(z * w, (z + 1) * w)] for z in solve]
    last = {}
    for x in segvecs[2]:
        for y in segvecs[3]: last[x ^ y] = (x, y)
    found = None
    for x0 in segvecs[0]:
        for x1 in segvecs[1]:
            if (need ^ x0 ^ x1) in last:
                found = (x0, x1) + last[need ^ x0 ^ x1]; break
        if found: break
    assert found, "could not steer the syndrome"
    for z, want in zip(solve, found):
        b, tot = basis_with_sum(z, want); assert b is not None; bases[z] = b
    early = []; mid = []
    for z in range(m):
        bs = set(bases[z])
        early += [q for q in range(z * w, (z + 1) * w) if q not in bs]
        mid += [q for q in bases[z] if q not in f]
    rng.shuffle(early); rng.shuffle(mid)
    tail = f[1:-1]; rng.shuffle(tail)
    return early + mid + [f[0]] + tail + [f[-1]]

if __name__ == "__main__":
    print("A. every order of one block")
    for p in [(2,2,3),(2,2,4),(2,3,4),(2,3,5),(3,3,2),(2,4,5),(2,3,6)]:
        exhaustive(*p)
    print("B. table rows")
    rng = random.Random(7)
    for (t, a, m), reps in [((4,4,12), 3000), ((6,7,100), 300)]:
        blk = Block(t, a, m); n, w = blk.n, blk.w
        t0 = time.time(); st = [0, 0]
        for i in range(reps):
            o = list(range(n)); rng.shuffle(o)
            if i % 4 == 1: o.sort(key=lambda q: q // w)
            if i % 4 == 2: o.sort(key=lambda q: q % w)
            if i % 4 == 3:                        # round robin leaving k per segment
                k = rng.randint(1, t)
                segs = [o_ for o_ in o]
                cnt = {}; head = []; tail = []
                for q in reversed(o):
                    cnt[q // w] = cnt.get(q // w, 0) + 1
                    (tail if cnt[q // w] <= k else head).append(q)
                o = head[::-1] + tail[::-1]
            check_run(blk, o, st)
        wc = [0, 0]
        for _ in range(20 if n < 1000 else 5):
            check_run(blk, worst_case_order(blk, rng), wc)
        print("  (t,a,m)=%s block n=%d: %d sampled orders, worst list %d; %d steered orders, worst list %d; bound %d  %.0fs" %
              ((t, a, m), n, st[1], st[0], wc[1], wc[0], blk.B, time.time() - t0))
