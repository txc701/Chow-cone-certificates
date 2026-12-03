"""Checks behind the matroid-level identities of the tail-order sections.
Python 3, standard library only; run from inside this directory (uses indep.py), or with
PYTHONPATH pointing to it.     usage: semismall_check.py [SEED] [NRANDOM]

All Chow polynomials are computed from lattices of flats by indep.py (Feichtner-Yuzvinsky chain
sums; augmented through sum_F x^{rk F} Hbar_{M/F}).  Three groups of checks.

(A) The Hilbert-series form of the semi-small decomposition (Braden, Huh, Matherne, Proudfoot,
    Wang), for every element i of every test matroid M:
      i not a coloop:
        Hbar_M = Hbar_{M-i} + x sum_{F in S_i, F nonempty} Hbar_{M/(F+i)} Hbar_{M|F}
        H_M    = H_{M-i}    + x sum_{F in S_i}              Hbar_{M/(F+i)} H_{M|F}
      i a coloop:
        Hbar_M = (1+x) Hbar_{M-i} + x sum (same range)      [only if M-i is not empty]
        H_M    = (1+x) H_{M-i}    + x sum (same range)
    where S_i is the set of flats F of M with i not in F, F + i a flat, F != E - i.

(B) The line lemma, for every test matroid R and m = 3, 4, 5:
      Hbar_{R+U(2,m)} = Hbar_{R+B_2} + (m-2)/2 [Hbar_{R+B_2} - (1+x) Hbar_{R+B_1}]
      H_{R+U(2,m)}    = H_{R+B_2}    + (m-2)/2 [H_{R+B_2} - (1+x) H_{R+B_1} + x H_R]

(C) The deletion increments for a rank-three core: for a simple rank-three matroid N', a point e
    that is not a coloop, and k coloops (r = 3 + k),
      Hbar_{N'+B_k} - Hbar_{(N'-e)+B_k} = D_r + (c-2) J_r + (j0-c+1) T_r
      H_{N'+B_k}    - H_{(N'-e)+B_k}    = E_r + (c-2) J_r^+ + (j0-c+1) T_r^+
    with c the number of lines through e, j0 the number of two-point lines through e, and
      2 D_r = A_r - (1+x) A_{r-1},  6 T_r = A_r - (1-x)^2 A_{r-2},
      J_r = D_{r,2} + T_r/2,  2 D_{r,2} = D_r - (1+x) D_{r-1},
      2 E_r = G_r - (1+x) G_{r-1} + x G_{r-2},  3 T_r^+ = E_r + (1+x) E_{r-1},
      3 J_r^+ = 2 E_r - (1+x) E_{r-1}.
    Also checked there: c >= 2, j0 <= c, and j0 <= 1 when c = 2.
These are checks of the statements used in the text, not proofs.
"""
import sys, random, itertools
from fractions import Fraction as Fr
from math import comb
from indep import Matroid, linear, uniform

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 1
NRANDOM = int(sys.argv[2]) if len(sys.argv) > 2 else 14
random.seed(SEED)

# ---------- polynomial helpers (lists of Fractions, lowest degree first) ----------
def trim(p):
    p = [Fr(v) for v in p]
    while p and p[-1] == 0: p.pop()
    return p
def add(*ps):
    n = max((len(p) for p in ps), default=0)
    return trim([sum((p[i] if i < len(p) else 0) for p in ps) for i in range(n)])
def sc(c, p): return trim([Fr(c) * v for v in p])
def mul(a, b):
    a, b = trim(a), trim(b)
    if not a or not b: return []
    out = [Fr(0)] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b): out[i + j] += u * v
    return trim(out)
def xmul(p): return trim([0] + list(p))
P1 = [Fr(1), Fr(1)]

# ---------- matroids as (n, rank function on bitmasks) ----------
def popcount(S): return bin(S).count("1")
def minor(n, rk, keep, contract):
    """restriction to the elements of the mask `keep` after contracting the mask `contract`"""
    els = [e for e in range(n) if keep >> e & 1]
    base = rk(contract)
    def rank(S, els=els, base=base):
        T = contract
        for idx, e in enumerate(els):
            if S >> idx & 1: T |= 1 << e
        return rk(T) - base
    return len(els), rank
def chow_pair(n, rk):
    """(ordinary, augmented) Chow polynomials of the matroid (n, rk)"""
    M = Matroid(n, rk)
    return trim(M.chow()), trim(M.aug())
def dsum(n1, rk1, n2, rk2):
    m1 = (1 << n1) - 1
    return n1 + n2, (lambda S: rk1(S & m1) + rk2(S >> n1))
def U(r, n): return n, (lambda S: min(popcount(S), r))
def flats_of(n, rk):
    out = {}
    for S in range(1 << n):
        r = rk(S); cl = S
        for e in range(n):
            if not S >> e & 1 and rk(S | 1 << e) == r: cl |= 1 << e
        out[cl] = r
    return out

def linear_rank(vectors, p):
    M = linear(vectors, p)     # asserts looplessness
    return M.n, M.rk

def test_matroids():
    out = []
    for r, n in [(1, 1), (1, 3), (2, 2), (2, 3), (2, 4), (3, 3), (3, 4), (3, 5), (4, 4), (4, 6), (2, 5)]:
        out.append(("U(%d,%d)" % (r, n), U(r, n)))
    fano = [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1),(1,1,1)]
    out.append(("Fano", linear_rank(fano, 2)))
    out.append(("M(K4)", linear_rank([(1,0,0),(0,1,0),(0,0,1),(1,1,0),(0,1,1),(1,1,1)], 2)))
    out.append(("U(2,3)+U(1,1)", dsum(*U(2, 3), *U(1, 1))))
    out.append(("U(2,3)+U(2,4)", dsum(*U(2, 3), *U(2, 4))))
    out.append(("U(1,2)+U(2,3)", dsum(*U(1, 2), *U(2, 3))))
    tries = 0
    while len(out) < 16 + NRANDOM and tries < 2000:
        tries += 1
        p = random.choice([2, 3]); r = random.randint(2, 4); n = random.randint(r, 7)
        vecs = [tuple(random.randrange(p) for _ in range(r)) for _ in range(n)]
        if any(all(v == 0 for v in vec) for vec in vecs): continue
        try:
            nr = linear_rank(vecs, p)
        except AssertionError:
            continue
        if nr[1]((1 << n) - 1) != r: continue
        out.append(("random GF(%d) r=%d n=%d #%d" % (p, r, n, tries), nr))
    return out

cnt = {}
def rec(name, ok, info=""):
    c = cnt.setdefault(name, [0, 0]); c[0] += 1
    if not ok:
        c[1] += 1
        if c[1] <= 3: print("   FAIL", name, info)

# ---------- (A) semi-small decomposition, Hilbert-series form ----------
def check_A(name, n, rk):
    full = (1 << n) - 1
    fl = flats_of(n, rk)
    Hb, H = chow_pair(n, rk)
    for i in range(n):
        bi = 1 << i; rest = full & ~bi
        coloop = rk(rest) < rk(full)
        dn, drk = minor(n, rk, rest, 0)
        dHb, dH = chow_pair(dn, drk)
        sum_o, sum_a = [], []
        for F in fl:
            if F & bi or F == rest or (F | bi) not in fl: continue
            cHb, _ = chow_pair(*minor(n, rk, full & ~(F | bi), F | bi))
            rHb, rH = chow_pair(*minor(n, rk, F, 0))
            if F: sum_o = add(sum_o, mul(cHb, rHb))
            sum_a = add(sum_a, mul(cHb, rH))
        if not coloop:
            rec("A: ordinary, non-coloop", Hb == add(dHb, xmul(sum_o)), name)
            rec("A: augmented, non-coloop", H == add(dH, xmul(sum_a)), name)
        else:
            if rest:
                rec("A: ordinary, coloop", Hb == add(mul(P1, dHb), xmul(sum_o)), name)
            else:
                rec("A: ordinary, coloop, M-i empty (Hbar_M = 1)", Hb == [1], name)
            rec("A: augmented, coloop", H == add(mul(P1, dH), xmul(sum_a)), name)

# ---------- (B) line lemma ----------
def check_B(name, n, rk):
    if n > 6: return
    _, HR = chow_pair(n, rk)
    b1 = chow_pair(*dsum(n, rk, *U(1, 1)))
    b2 = chow_pair(*dsum(n, rk, *U(2, 2)))
    beta_o = sc(Fr(1, 2), add(b2[0], sc(-1, mul(P1, b1[0]))))
    beta_a = sc(Fr(1, 2), add(b2[1], sc(-1, mul(P1, b1[1])), xmul(HR)))
    for m in (3, 4, 5):
        if n + m > 11: continue
        L = chow_pair(*dsum(n, rk, *U(2, m)))
        rec("B: line lemma, ordinary", L[0] == add(b2[0], sc(m - 2, beta_o)), "%s m=%d" % (name, m))
        rec("B: line lemma, augmented", L[1] == add(b2[1], sc(m - 2, beta_a)), "%s m=%d" % (name, m))
    # the case R empty
if True:
    e = (0, lambda S: 0)
    check_B("empty matroid", *e)

# ---------- (C) rank-three core ----------
RMAX = 9
A = [[Fr(1)], [Fr(1)]]
for m in range(1, RMAX + 1):
    q = [Fr(0)] * (m + 1)
    for i, v in enumerate(A[m]):
        q[i] += (i + 1) * v; q[i + 1] += (m - i) * v
    A.append(trim(q))
G = [add([1], *[sc(comb(m, s), xmul(A[s])) for s in range(1, m + 1)]) for m in range(RMAX + 1)]
def D1(r): return sc(Fr(1, 2), add(A[r], sc(-1, mul(P1, A[r - 1]))))
def E1(r): return sc(Fr(1, 2), add(G[r], sc(-1, mul(P1, G[r - 1])), xmul(G[r - 2])))
ONEMX2 = [Fr(1), Fr(-2), Fr(1)]
def Tr(r): return sc(Fr(1, 6), add(A[r], sc(-1, mul(ONEMX2, A[r - 2]))))
def D2(r): return sc(Fr(1, 2), add(D1(r), sc(-1, mul(P1, D1(r - 1)))))
def Jr(r): return add(D2(r), sc(Fr(1, 2), Tr(r)))
def Tp(r): return sc(Fr(1, 3), add(E1(r), mul(P1, E1(r - 1))))
def Jp(r): return sc(Fr(1, 3), add(sc(2, E1(r)), sc(-1, mul(P1, E1(r - 1)))))

def simple_rank3():
    out = []
    out.append(("U(3,4)", U(3, 4))); out.append(("U(3,5)", U(3, 5))); out.append(("U(3,6)", U(3, 6)))
    fano = [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1),(1,1,1)]
    out.append(("Fano", linear_rank(fano, 2)))
    out.append(("Fano minus a point", linear_rank(fano[:6], 2)))
    out.append(("U(2,3)+U(1,1)", dsum(*U(2, 3), *U(1, 1))))
    out.append(("U(2,4)+U(1,1)", dsum(*U(2, 4), *U(1, 1))))
    pts = [(a, b, c) for a in range(3) for b in range(3) for c in range(3) if (a, b, c) != (0, 0, 0)]
    proj = []
    for v in pts:                      # one representative of each point of PG(2,3)
        lead = next(x for x in v if x); w = tuple(x * pow(lead, -1, 3) % 3 for x in v)
        if w not in proj: proj.append(w)
    for _ in range(NRANDOM):
        k = random.randint(4, 7)
        vecs = random.sample(proj, k)
        try:
            nr = linear_rank(vecs, 3)
        except AssertionError:
            continue
        if nr[1]((1 << k) - 1) == 3: out.append(("PG(2,3) subset of %d points" % k, nr))
    return out

def check_C(name, n, rk):
    full = (1 << n) - 1
    fl = flats_of(n, rk)
    lines = [F for F, r in fl.items() if r == 2]
    for e in range(n):
        be = 1 << e; rest = full & ~be
        if rk(rest) < 3: continue                       # e is a coloop
        through = [l for l in lines if l & be]
        c = len(through); j0 = sum(1 for l in through if popcount(l) == 2)
        rec("C: c >= 2, j0 <= c, and j0 <= 1 if c = 2", c >= 2 and j0 <= c and (c > 2 or j0 <= 1), name)
        for k in range(0, 3):
            if n + k > 9: continue
            r = 3 + k
            big = chow_pair(*dsum(n, rk, *U(k, k))) if k else chow_pair(n, rk)
            dn, drk = minor(n, rk, rest, 0)
            small = chow_pair(*dsum(dn, drk, *U(k, k))) if k else chow_pair(dn, drk)
            inc_o = add(D1(r), sc(c - 2, Jr(r)), sc(j0 - c + 1, Tr(r)))
            inc_a = add(E1(r), sc(c - 2, Jp(r)), sc(j0 - c + 1, Tp(r)))
            rec("C: ordinary deletion increment", add(big[0], sc(-1, small[0])) == inc_o, "%s e=%d k=%d" % (name, e, k))
            rec("C: augmented deletion increment", add(big[1], sc(-1, small[1])) == inc_a, "%s e=%d k=%d" % (name, e, k))

tm = test_matroids()
for name, (n, rk) in tm:
    check_A(name, n, rk)
    check_B(name, n, rk)
for name, (n, rk) in simple_rank3():
    check_C(name, n, rk)

bad = 0
for k in sorted(cnt):
    v = cnt[k]; print("  %s: %d checks, failures %d" % (k, v[0], v[1])); bad += v[1]
print("test matroids: %d; total checks %d; total failures %d" % (len(tm), sum(v[0] for v in cnt.values()), bad))
sys.exit(1 if bad else 0)
