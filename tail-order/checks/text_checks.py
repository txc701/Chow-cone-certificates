"""Exact checks of the displayed formulas and of the statements of the tail-order sections
(Sections 12-18 of the merged manuscript).  Python 3, standard library only, rational arithmetic.

    usage:  python3 text_checks.py [RMAX] [SEED]        (defaults: RMAX = 11, SEED = 1)

Each check is tagged with the label of the statement it tests.  The checks are tests of the
statements, not proofs.  Chow polynomials of matroids are computed from lattices of flats:
  ordinary:   sum over chains of flats 0 = F_0 < F_1 < ... < F_m of prod (x + ... + x^{rk F_i - rk F_{i-1} - 1})
  augmented:  sum over flats F of x^{rk F} times the ordinary polynomial of the contraction by F.
The script exits with status 1 if any check fails.  The checks called "control" are deliberately
wrong statements; they are counted as passed when they are detected as wrong.

Notation in the labels (paper -> label):
  binomial Eulerian polynomial (A_n with a tilde) -> tA_n       (variable G in the code)
  derangement polynomials (fraktur d_n) -> d_n, and their binomial square (fraktur d^(2)_m) -> d2_m
  [m]_x -> [m]          (1 + x + ... + x^{m-1}; function S in the code)
  Theta_r, L_{r,k}, L^aug_{r,k};  sh = shift, lift, Bt = binomial transform
  theta(j) is the telescoping function of a comparison, vartheta the number of Step 1 of Section 15
"""
import sys, itertools, random
from fractions import Fraction as Fr
from math import comb, factorial

RMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 11
SEED = int(sys.argv[2]) if len(sys.argv) > 2 else 1
random.seed(SEED)

# ---------------------------------------------------------------- bookkeeping
cnt = {}
def rec(name, ok, info=""):
    c = cnt.setdefault(name, [0, 0]); c[0] += 1
    if not ok:
        c[1] += 1
        if c[1] <= 3: print("   FAIL", name, info)
def control(name, detected):
    rec("control: " + name, detected)

# ---------------------------------------------------------------- polynomials
def trim(p):
    p = [Fr(v) for v in p]
    while p and p[-1] == 0: p.pop()
    return p
def add(*ps):
    n = max((len(p) for p in ps), default=0)
    return trim([sum((p[i] if i < len(p) else 0) for p in ps) for i in range(n)])
def sc(c, p): return trim([Fr(c) * v for v in p])
def sub(p, q): return add(p, sc(-1, q))
def mul(a, b):
    a, b = trim(a), trim(b)
    if not a or not b: return []
    out = [Fr(0)] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b): out[i + j] += u * v
    return trim(out)
def xmul(p, e=1): return trim([0] * e + list(p))
def deriv(p): return trim([i * p[i] for i in range(1, len(p))])
def at1(p): return sum(p, Fr(0))
def coef(p, i): return p[i] if 0 <= i < len(p) else Fr(0)
def ppow(p, e):
    out = [Fr(1)]
    for _ in range(e): out = mul(out, p)
    return out
ONE = [Fr(1)]; X = [Fr(0), Fr(1)]; P1 = [Fr(1), Fr(1)]          # 1, x, 1+x
ONEMX = [Fr(1), Fr(-1)]; ONEMX2 = [Fr(1), Fr(-2), Fr(1)]         # 1-x, (1-x)^2
def S(m): return [Fr(1)] * m                                     # 1 + x + ... + x^{m-1};  S(0) = 0

def nonneg(p): return all(v >= 0 for v in p)
def inP(p, D): return len(trim(p)) <= D + 1 and nonneg(p)
def tail(p, D, k):
    assert len(trim(p)) <= D + 1
    return sum((v for i, v in enumerate(p) if abs(2 * i - D) >= k), Fr(0))
def nar(p, q, D):
    """p is narrower than q in P_D"""
    return all(tail(p, D, k) * at1(q) <= tail(q, D, k) * at1(p) for k in range(1, D + 2))
def is_sym(p, D): return len(trim(p)) <= D + 1 and all(coef(p, i) == coef(p, D - i) for i in range(D + 1))
def is_su(p, D): return is_sym(p, D) and nonneg(p) and all(coef(p, i) <= coef(p, i + 1) for i in range(D // 2))
def ratio_cond(p, D): return all((j + 1) * coef(p, j + 1) <= (D - j) * coef(p, j) for j in range(D + 2) if 2 * j + 1 >= D)
def in_R(p, D): return is_su(p, D) and ratio_cond(p, D)
def Phi(p, D):
    assert len(trim(p)) <= D + 1
    return trim([i * coef(p, i) + (D + 1 - i) * coef(p, i - 1) for i in range(D + 2)])

# ---------------------------------------------------------------- matroids
class Matroid:
    def __init__(self, n, rank):
        self.n = n; self.rk = rank; full = (1 << n) - 1; self.r = rank(full)
        fl = {}
        for Sx in range(1 << n):
            r = rank(Sx); cl = Sx
            for e in range(n):
                if not Sx >> e & 1 and rank(Sx | 1 << e) == r: cl |= 1 << e
            fl[cl] = r
        self.fl = fl
        self.flats = sorted(fl.items(), key=lambda t: (t[1], t[0]))
        assert all(rank(1 << e) == 1 for e in range(n)), "loop"
    def chow_from(self, F0):
        r0 = self.fl[F0]; c = {F0: [Fr(1)]}; tot = [Fr(1)]
        for F, r in self.flats:
            if F == F0 or r <= r0 or (F & F0) != F0: continue
            acc = []
            for G, pg in c.items():
                if G != F and (G & F) == G:
                    m = r - self.fl[G]
                    if m >= 2: acc = add(acc, mul(pg, [0] + [1] * (m - 1)))
            c[F] = acc; tot = add(tot, acc)
        return trim(tot)
    def chow(self): return self.chow_from(0)
    def aug(self):
        tot = []
        for F, r in self.flats: tot = add(tot, xmul(self.chow_from(F), r))
        return trim(tot)
def popcount(x): return bin(x).count("1")
def U(r, n): return n, (lambda Sx: min(popcount(Sx), r))
def dsum(*parts):
    offs = []; o = 0
    for n, rk in parts: offs.append((o, n, rk)); o += n
    def rank(Sx): return sum(rk((Sx >> o) & ((1 << n) - 1)) for o, n, rk in offs)
    return o, rank
def minor(n, rk, keep, contract):
    els = [e for e in range(n) if keep >> e & 1]; base = rk(contract)
    def rank(Sx):
        T = contract
        for idx, e in enumerate(els):
            if Sx >> idx & 1: T |= 1 << e
        return rk(T) - base
    return len(els), rank
def linear(vectors, p):
    n = len(vectors); memo = {}
    def rank(Sx):
        if Sx in memo: return memo[Sx]
        rows = [list(vectors[e]) for e in range(n) if Sx >> e & 1]; rk = 0; m = len(vectors[0])
        for col in range(m):
            piv = next((i for i in range(rk, len(rows)) if rows[i][col] % p), None)
            if piv is None: continue
            rows[rk], rows[piv] = rows[piv], rows[rk]; inv = pow(rows[rk][col], -1, p)
            rows[rk] = [v * inv % p for v in rows[rk]]
            for i in range(len(rows)):
                if i != rk and rows[i][col] % p:
                    f = rows[i][col]; rows[i] = [(v - f * y) % p for v, y in zip(rows[i], rows[rk])]
            rk += 1
        memo[Sx] = rk; return rk
    return n, rank
def paving_from_big(r, n, big):
    """paving matroid of rank r on n points: the given sets (pairwise meeting in at most r-2 points,
    each of size >= r) are hyperplanes; every other (r-1)-set is a hyperplane"""
    hyper = [frozenset(b) for b in big]
    for a, b in itertools.combinations(hyper, 2): assert len(a & b) <= r - 2
    for T in itertools.combinations(range(n), r - 1):
        if not any(set(T) <= b for b in hyper): hyper.append(frozenset(T))
    hm = [sum(1 << e for e in H) for H in hyper]
    for T in itertools.combinations(range(n), r - 1):
        t = sum(1 << e for e in T); assert sum(1 for h in hm if h & t == t) == 1
    def rank(Sx):
        k = popcount(Sx)
        if k <= r - 1: return k
        return r - 1 if any(h & Sx == Sx for h in hm) else r
    return (n, rank), [len(H) for H in hyper]
_cache = {}
def chow_pair(n, rk, key=None):
    if key is not None and key in _cache: return _cache[key]
    if n == 0: out = ([Fr(1)], [Fr(1)])
    else:
        M = Matroid(n, rk); out = (M.chow(), M.aug())
    if key is not None: _cache[key] = out
    return out

# ---------------------------------------------------------------- Eulerian and derangement polynomials
NB = 7                                    # brute force up to S_7
def exc(s): return sum(1 for i, v in enumerate(s) if v > i)
def des(s): return sum(1 for i in range(len(s) - 1) if s[i] > s[i + 1])
A_bf, d_bf, Ades_bf = [], [], []
for n in range(NB + 1):
    a = [0] * (n + 1); dd = [0] * (n + 1); ad = [0] * (n + 1)
    for s in itertools.permutations(range(n)):
        a[exc(s)] += 1; ad[des(s)] += 1
        if all(v != i for i, v in enumerate(s)): dd[exc(s)] += 1
    A_bf.append(trim(a)); d_bf.append(trim(dd)); Ades_bf.append(trim(ad))
MM = RMAX + 8                             # how far the sequences are tabulated
A = [ONE, ONE]
for n in range(1, MM + 1):                # A_{n+1} = (1 + n x) A_n + x (1 - x) A_n'
    A.append(add(mul([1, n], A[n]), mul(mul(X, ONEMX), deriv(A[n]))))
d = [ONE, []]
for n in range(1, MM + 1):                # d_{n+1} = n x (d_n + d_{n-1}) + x (1 - x) d_n'
    d.append(add(sc(n, xmul(add(d[n], d[n - 1]))), mul(mul(X, ONEMX), deriv(d[n]))))
for n in range(NB + 1):
    rec("13 recurrence of A_n against permutations by excedances (n <= 7)", A[n] == A_bf[n], n)
    rec("13 recurrence of d_n against derangements by excedances (n <= 7)", d[n] == d_bf[n], n)
    rec("13 excedances and descents are equidistributed (n <= 7)", A_bf[n] == Ades_bf[n], n)
for n in range(1, MM):
    quad = add(mul(P1, A[n]), xmul(add(*[sc(comb(n, k), mul(A[k], A[n - k])) for k in range(1, n)])))
    rec("18 quadratic recurrence A_{n+1} = (1+x)A_n + x sum_{0<k<n} C(n,k) A_k A_{n-k}", A[n + 1] == quad, n)
for n in range(MM + 1):
    rec("13 A_n = sum_k C(n,k) d_k", A[n] == add(*[sc(comb(n, k), d[k]) for k in range(n + 1)]), n)
    rec("13 A_n(1) = n! and A_n symmetric unimodal in P_{n-1}", at1(A[n]) == factorial(n) and (n == 0 or is_su(A[n], n - 1)), n)
G = [add(*[sc(comb(n, j), xmul(A[j], n - j)) for j in range(n + 1)]) for n in range(MM + 1)]
for n in range(MM + 1):
    rec("12 tA_n = sum_j C(n,j) x^{n-j} A_j equals 1 + x sum_{s>=1} C(n,s) A_s",
        G[n] == add(ONE, xmul(add(*[sc(comb(n, s), A[s]) for s in range(1, n + 1)]))), n)
rec("12 listed values of A_n and tA_n", A[0] == [1] and A[1] == [1] and A[2] == [1, 1] and A[3] == [1, 4, 1] and A[5] == [1, 26, 66, 26, 1]
    and G[1] == [1, 1] and G[2] == [1, 3, 1] and G[3] == [1, 7, 7, 1])
rec("13 listed values of d_n", d[2] == [0, 1] and d[3] == [0, 1, 1] and d[4] == [0, 1, 7, 1])

# ================================================================ Section 12: the order
def rand_poly(D, hi=4): return trim([random.randint(0, hi) for _ in range(D + 1)])
def rand_su(D, hi=3):
    half = sorted(random.randint(0, hi) for _ in range(D // 2 + 1))
    return trim([half[min(i, D - i)] for i in range(D + 1)])
for _ in range(4000):
    D = random.randint(0, 6); p, q, u, q2 = (rand_poly(D) for _ in range(4))
    if nar(p, u, D) and nar(u, q, D) and at1(u) > 0:
        rec("12 rule: transitivity through a nonzero middle term", nar(p, q, D))
    if nar(p, q, D) and nar(u, q, D): rec("12 rule: p1, p2 narrower than q => p1 + p2 narrower than q", nar(add(p, u), q, D))
    if nar(p, q, D) and nar(p, q2, D): rec("12 rule: p narrower than q1, q2 => p narrower than q1 + q2", nar(p, add(q, q2), D))
    rec("12 rule: shift by x (ambient degree D+2)", nar(p, q, D) == nar(xmul(p), xmul(q), D + 2)
        and all(tail(p, D, k) == tail(xmul(p), D + 2, k) for k in range(1, D + 4)))
    rec("12 the zero polynomial is narrower than, and wider than, everything", nar([], q, D) and nar(p, [], D))
control("(1+x)^2 is not narrower than x in P_2", not nar([1, 2, 1], X, 2))
rec("12 x is narrower than (1+x)^2 in P_2", nar(X, [1, 2, 1], 2))

# mixture lemma: the identity of the proof, and the statement for numbers
for _ in range(3000):
    n = random.randint(1, 6)
    t = [Fr(random.randint(0, 9)) for _ in range(n + 1)]; m = [Fr(random.randint(0, 9)) for _ in range(n + 1)]
    al = [Fr(random.randint(0, 5)) for _ in range(n + 1)]; be = [Fr(random.randint(0, 5)) for _ in range(n + 1)]
    lhs = sum((al[i] * be[j] - be[i] * al[j]) * t[i] * m[j] for i in range(n + 1) for j in range(n + 1))
    rhs = sum((al[i] * be[j] - be[i] * al[j]) * (t[i] * m[j] - t[j] * m[i]) for i in range(n + 1) for j in range(i + 1, n + 1))
    rec("12 mixture lemma: the identity in the proof", lhs == rhs
        and lhs == sum(al[i] * t[i] for i in range(n + 1)) * sum(be[j] * m[j] for j in range(n + 1))
                 - sum(be[i] * t[i] for i in range(n + 1)) * sum(al[j] * m[j] for j in range(n + 1)))

# the example of the remark: d = 4, flag type (3,3)
f3 = [0, 1, 1]; Pc = trim(mul(f3, f3)[1:])                 # x^{-1} f_3 f_3 = x + 2x^2 + x^3
rec("12 remark (tails and certificates): flag polynomial of (3,3) is x + 2x^2 + x^3", Pc == [0, 1, 2, 1])
rec("12 remark (tails and certificates): Pr(|F_c - 2| >= 1) = 1/2 and Boolean value 54/120 = 9/20",
    tail(Pc, 4, 1) / at1(Pc) == Fr(1, 2) and tail(A[5], 4, 1) / at1(A[5]) == Fr(9, 20))
rec("12 remark (tails and certificates): E|F_c - 2| = 1/2 and E|X_4 - 2| = 7/15",
    sum(abs(i - 2) * v for i, v in enumerate(Pc)) / at1(Pc) == Fr(1, 2)
    and sum(abs(i - 2) * v for i, v in enumerate(A[5])) / at1(A[5]) == Fr(7, 15))
control("the flag type (3,3) is not narrower than the Boolean polynomial in rank 5", not nar(Pc, A[5], 4))

def expect(p, D, phi): return sum(coef(p, i) * phi(i) for i in range(D + 1)) / at1(p)
def bridge(p, q, D, tag):
    """p, q symmetric in P_D, p narrower than q: expectations of convex functions are ordered"""
    if not (at1(p) > 0 and at1(q) > 0): return
    tests = [lambda i: abs(Fr(2 * i - D, 2)), lambda i: Fr(2 * i - D, 2) ** 2, lambda i: Fr(2 * i - D, 2) ** 4,
             lambda i: Fr(2 * i - D, 2) ** 6, lambda i: max(Fr(0), i - Fr(D, 3))]
    for _ in range(6):                                    # random convex functions: random nonnegative second differences
        sd = [random.randint(0, 5) for _ in range(D + 1)]; a0 = random.randint(-5, 5); b0 = random.randint(-5, 5)
        vals = [Fr(a0), Fr(a0 + b0)]
        for i in range(2, D + 1): vals.append(2 * vals[-1] - vals[-2] + sd[i - 1])
        tests.append(lambda i, vals=vals: vals[i])
    for phi in tests:
        rec("12 bridge: narrower and symmetric => E phi smaller for convex phi (%s)" % tag, expect(p, D, phi) <= expect(q, D, phi))
    for _ in range(4):                                    # nondecreasing functions of |i - D/2|
        g = sorted(random.randint(-3, 9) for _ in range(D + 2))
        rec("12 bridge: nondecreasing functions of |X - D/2| (%s)" % tag,
            expect(p, D, lambda i: g[abs(2 * i - D)]) <= expect(q, D, lambda i: g[abs(2 * i - D)]))

# ================================================================ Section 13: tools
# convolution lemma, exhaustively for small integer polynomials
def all_polys(D, hi): return [trim(c) for c in itertools.product(range(hi + 1), repeat=D + 1)]
for D in range(0, 4):
    polys = all_polys(D, 2 if D < 3 else 1)
    pairs = [(p, q) for p in polys for q in polys if nar(p, q, D)]
    for E in range(0, 4):
        us = [u for u in all_polys(E, 2) if is_su(u, E)]
        for p, q in pairs:
            for u in us:
                rec("13 convolution lemma (exhaustive, small coefficients)", nar(mul(p, u), mul(q, u), D + E))
control("convolution with a non-unimodal symmetric factor can fail",
        any(not nar(mul(p, u), mul(q, u), D + 2)
            for D in (1, 2) for p in all_polys(D, 2) for q in all_polys(D, 2) if nar(p, q, D)
            for u in ([1, 0, 1], [2, 0, 2])))
def cen(p, D, k): return at1(p) - tail(p, D, k)
for _ in range(1500):
    D = random.randint(0, 6); E = random.randint(0, 6); p = rand_poly(D); u = rand_su(E); k = random.randint(1, D + E + 2)
    om = lambda z: coef(u, (z + E) // 2) if (z + E) % 2 == 0 and 0 <= (z + E) // 2 <= E else Fr(0)
    h = lambda z: sum(om(y) for y in range(-z - k + 1, -z + k))
    pu = mul(p, u)
    rec("13 convolution proof: cen_k(pu) = sum_i p_i h(2i - D)", cen(pu, D + E, k) == sum(coef(p, i) * h(2 * i - D) for i in range(D + 1)))
    rec("13 convolution proof: h(z) - h(z+2) is the sum of the two brackets",
        all(h(z) - h(z + 2) == (om(-z + k - 1) - om(-z - k - 1)) + (om(-z + k - 2) - om(-z - k)) for z in range(-D - 2, D + 3)))
    top = D + E + k + 4
    dl = {l: h(l) - h(l + 2) for l in range(0, top)}
    rec("13 convolution proof: delta_l >= 0 for l >= 0, and h is even", all(v >= 0 for v in dl.values()) and all(h(z) == h(-z) for z in range(D + 3)))
    rec("13 convolution proof: cen_k(pu) = sum_{l = D mod 2} delta_l cen_{l+1}(p)",
        cen(pu, D + E, k) == sum(dl[l] * cen(p, D, l + 1) for l in range(D % 2, top, 2)))
for _ in range(4000):
    D = random.randint(1, 8)
    def rs():
        half = [random.randint(0, 4) for _ in range(D // 2 + 1)]
        return trim([half[min(i, D - i)] for i in range(D + 1)])
    p, q = rs(), rs()
    th = {D: Fr(0)}
    for j in range(D - 1, -1, -1): th[j] = th[j + 1] - (at1(q) * coef(p, j + 1) - at1(p) * coef(q, j + 1))
    rec("13 telescoping criterion: for symmetric p, q in P_D, p is narrower than q iff theta >= 0 on 2j+1 >= D",
        nar(p, q, D) == all(th[j] >= 0 for j in range(D + 1) if 2 * j + 1 >= D))
for m in range(2, RMAX + 6):
    rec("13 blocks: (1+x)[m-1] = [m] + x[m-2]", mul(P1, S(m - 1)) == add(S(m), xmul(S(m - 2))), m)
    rec("13 blocks: x[m-2] narrower than [m]", nar(xmul(S(m - 2)), S(m), m - 1), m)
    rec("13 blocks: (1+x)[m-1] narrower than [m]", nar(mul(P1, S(m - 1)), S(m), m - 1), m)

# the operator Phi
def rand_sym(D, hi=6):
    half = [random.randint(0, hi) for _ in range(D // 2 + 1)]
    return trim([half[min(i, D - i)] for i in range(D + 1)])
def rand_R(D0=None):
    """a random element of some R_D, built from 1 by the closure operations"""
    p, D = ONE, 0
    for _ in range(random.randint(0, 7)):
        op = random.choice("xpfs")
        if op == "x": p, D = xmul(p), D + 2
        elif op == "p": p, D = mul(P1, p), D + 1
        elif op == "f": p, D = Phi(p, D), D + 1
        else:
            q, E = rand_R()
            while E < D: q, E = mul(P1, q), E + 1
            while D < E: p, D = mul(P1, p), D + 1
            p = add(sc(random.randint(1, 3), p), sc(random.randint(0, 3), q))
    return p, D
for _ in range(1500):
    D = random.randint(0, 7); p = rand_poly(D); E = random.randint(0, 5); q = rand_poly(E)
    rec("13 Phi: Phi_D p = D x p + x(1-x) p'", Phi(p, D) == add(sc(D, xmul(p)), mul(mul(X, ONEMX), deriv(p))))
    rec("13 Phi: mass (Phi_D p)(1) = D p(1), and Phi_D p in P_{D+1}", at1(Phi(p, D)) == D * at1(p) and inP(Phi(p, D), D + 1))
    rec("13 Phi: Leibniz rule", Phi(mul(p, q), D + E) == add(mul(Phi(p, D), q), mul(p, Phi(q, E))))
    rec("13 Phi: Phi_{D+2}(x p) = (x + x^2) p + x Phi_D(p)", Phi(xmul(p), D + 2) == add(mul([0, 1, 1], p), xmul(Phi(p, D))))
    s = rand_sym(D)
    rec("13 Phi preserves symmetry", is_sym(Phi(s, D), D + 1))
    su = rand_su(D)
    rec("13 Phi preserves symmetric unimodality", is_su(Phi(su, D), D + 1))
    # forward comparison with its telescoping function
    a, b, N = Phi(s, D), mul(P1, s), D + 1
    f = lambda j: at1(s) * (2 * j - D) * coef(s, j)
    rec("13 forward: telescoping identity", all(at1(b) * coef(a, j + 1) - at1(a) * coef(b, j + 1) == f(j + 1) - f(j) for j in range(N)))
    rec("13 forward: theta(N) = 0 and theta(j) >= 0 for 2j+1 >= N", f(N) == 0 and all(f(j) >= 0 for j in range(N + 1) if 2 * j + 1 >= N))
    rec("13 forward: Phi_D p narrower than (1+x) p for symmetric p", nar(a, b, N))
for m in range(0, RMAX + 6):
    rec("13 Phi_m((1+x)^m) = 2 m x (1+x)^{m-1}", Phi(ppow(P1, m), m) == (sc(2 * m, xmul(ppow(P1, m - 1))) if m else []), m)
nR = 0
for _ in range(1500):
    p, D = rand_R()
    if D > 14: continue
    nR += 1
    rec("13 closure: the generated polynomial lies in R_D", in_R(p, D))
    rec("13 closure: x p in R_{D+2}", in_R(xmul(p), D + 2))
    rec("13 closure: (1+x) p in R_{D+1}", in_R(mul(P1, p), D + 1))
    rec("13 closure: Phi_D p in R_{D+1}", in_R(Phi(p, D), D + 1))
    a, b, N = xmul(p), mul(P1, Phi(p, D)), D + 2
    f = lambda j: at1(p) * ((D + 1 - j) * coef(p, j - 1) - j * coef(p, j))
    rec("13 reverse: telescoping identity", all(at1(b) * coef(a, j + 1) - at1(a) * coef(b, j + 1) == f(j + 1) - f(j) for j in range(N)))
    rec("13 reverse: theta(N) = 0 and theta(j) >= 0 for 2j+1 >= N", f(N) == 0 and all(f(j) >= 0 for j in range(N + 1) if 2 * j + 1 >= N))
    rec("13 reverse: x p narrower than (1+x) Phi_D p for p in R_D", nar(a, b, N))
# exhaustive closure check for small integer members of R_D
for D in range(0, 7):
    for half in itertools.product(range(4), repeat=D // 2 + 1):
        p = trim([half[min(i, D - i)] for i in range(D + 1)])
        if not in_R(p, D): continue
        rec("13 closure (exhaustive, coefficients <= 3)", in_R(xmul(p), D + 2) and in_R(mul(P1, p), D + 1) and in_R(Phi(p, D), D + 1))
        rec("13 reverse comparison (exhaustive, coefficients <= 3)", nar(xmul(p), mul(P1, Phi(p, D)), D + 2))
control("the reverse comparison fails without the ratio condition",
        any(is_su(p, D) and not nar(xmul(p), mul(P1, Phi(p, D)), D + 2)
            for D in range(2, 7) for half in itertools.product(range(4), repeat=D // 2 + 1)
            for p in [trim([half[min(i, D - i)] for i in range(D + 1)])]))

# recurrence families
def is_family(c, eps, mu, upto):
    ok = in_R(c[0], eps) and c[1] == Phi(c[0], eps)
    for m in range(upto - 1):
        ok = ok and c[m + 2] == add(Phi(c[m + 1], m + 1 + eps), sc(mu(m), xmul(c[m])))
    return ok
fam_a = [xmul(A[m + 1]) for m in range(MM)]
fam_d = d[:MM]
fam_w = [add(*[sc(comb(m, k), mul(d[k], d[m - k])) for k in range(m + 1)]) for m in range(MM)]
def shift(c): return c[1:]
def lift(c): return [add(c[m + 2], mul(P1, c[m + 1]), xmul(c[m])) for m in range(len(c) - 2)]
rec("13 (x A_{m+1}) is a recurrence family of type (2, gamma = 0)", is_family(fam_a, 2, lambda m: 0, MM - 1))
rec("13 (d_m) is a recurrence family of type (0, gamma_m = m+1)", is_family(fam_d, 0, lambda m: m + 1, MM - 1))
rec("13 (d2_m) is a recurrence family of type (0, gamma_m = 2(m+1))", is_family(fam_w, 0, lambda m: 2 * (m + 1), MM - 1))
rec("13 listed values of d2_m", fam_w[0] == [1] and fam_w[1] == [] and fam_w[2] == [0, 2] and fam_w[3] == [0, 2, 2])
control("d_m is not a recurrence family of type (0, m+2)", not is_family(fam_d, 0, lambda m: m + 2, 6))
lifts = [fam_d]
for k in range(1, 4):
    lifts.append(lift(lifts[-1]))
    rec("17 lift lemma: lift^k d is a recurrence family of type (2k, gamma_m = m+1)", is_family(lifts[k], 2 * k, lambda m: m + 1, len(lifts[k]) - 1), k)
rec("17 lift lemma: (lift d)_0 = 2x and (lift d)_1 = 2x + 2x^2", lifts[1][0] == [0, 2] and lifts[1][1] == [0, 2, 2])
rec("17 after the lift lemma: (lift d2)_0 = 3x and (lift d2)_1 = 4x + 4x^2, while Phi_2(3x) = 3x + 3x^2",
    lift(fam_w)[0] == [0, 3] and lift(fam_w)[1] == [0, 4, 4] and Phi([0, 3], 2) == [0, 3, 3])
control("the lift of d2 is not a recurrence family of type (2, gamma_m = 2(m+1))", not is_family(lift(fam_w), 2, lambda m: 2 * (m + 1), 6))
for _ in range(300):                                    # the lift lemma for random families with gamma_m = m + 1
    eps = random.randint(0, 3); c0, D0 = rand_R()
    while D0 < eps: c0, D0 = mul(P1, c0), D0 + 1
    if D0 != eps: continue
    fam = [c0, Phi(c0, eps)]
    for m in range(8): fam.append(add(Phi(fam[m + 1], m + 1 + eps), sc(m + 1, xmul(fam[m]))))
    rec("17 lift lemma: random recurrence families with gamma_m = m+1", is_family(fam, eps, lambda m: m + 1, 8) and is_family(lift(fam), eps + 2, lambda m: m + 1, 6))
shifts_w = [fam_w]
for k in range(1, 5): shifts_w.append(shift(shifts_w[-1]))
families = [("xA", fam_a, 2), ("d", fam_d, 0), ("d2", fam_w, 0)] \
    + [("sh^%d d2" % k, shifts_w[k], k) for k in range(1, 5)] + [("lift^%d d" % k, lifts[k], 2 * k) for k in range(1, 4)]
for name, c, eps in families:
    top = min(len(c) - 1, RMAX + 2)
    for m in range(top):
        rec("13 family members are symmetric unimodal in P_{m+eps}", is_su(c[m], m + eps), (name, m))
        if name in ("xA", "d", "d2") or name.startswith("lift"):
            rec("13 family: c_m in R_{m+eps}", in_R(c[m], m + eps), (name, m))
            rec("13 family: c_{m+1} narrower than (1+x) c_m", nar(c[m + 1], mul(P1, c[m]), m + 1 + eps), (name, m))
            rec("13 family: x c_m narrower than (1+x) c_{m+1}", nar(xmul(c[m]), mul(P1, c[m + 1]), m + 2 + eps), (name, m))
    for N in range(top):
        T = [mul(ppow(P1, N - k), c[k]) for k in range(N + 1)]
        rec("13 chain property: (1+x)^{N-j} c_j narrower than (1+x)^{N-i} c_i for i <= j",
            all(nar(T[j], T[i], N + eps) for i in range(N + 1) for j in range(i, N + 1)), (name, N))

# binomial transforms
def Bt(c, n): return add(*[sc(comb(n, k), mul(ppow(P1, n - k), c[k])) for k in range(n + 1)])
for name, c, eps in families:
    top = min(len(c) - 3, RMAX + 1)
    for n in range(top):
        rec("17 Bt rules (a): Bt_{n+1}(c) = (1+x) Bt_n(c) + Bt_n(sh c)", Bt(c, n + 1) == add(mul(P1, Bt(c, n)), Bt(shift(c), n)), (name, n))
        rec("17 Bt rules (b): Bt_n(lift c) = Bt_{n+2}(c) - (1+x) Bt_{n+1}(c) + x Bt_n(c)",
            Bt(lift(c), n) == add(Bt(c, n + 2), sc(-1, mul(P1, Bt(c, n + 1))), xmul(Bt(c, n))), (name, n))
        rec("17 comparisons (i): Bt_{n+1}(c) narrower than (1+x) Bt_n(c)", nar(Bt(c, n + 1), mul(P1, Bt(c, n)), n + 1 + eps), (name, n))
        rec("17 comparisons (ii): Bt_n(sh c) narrower than Bt_{n+1}(c)", nar(Bt(shift(c), n), Bt(c, n + 1), n + 1 + eps), (name, n))
        rec("17 comparisons (iii): Bt_n(lift c) narrower than Bt_{n+2}(c)", nar(Bt(lift(c), n), Bt(c, n + 2), n + 2 + eps), (name, n))
        # the regrouping used in the proof of (iii)
        O = [mul(ppow(P1, n + 2 - l), c[l]) for l in range(n + 3)]
        I = [xmul(mul(ppow(P1, n - j), c[j])) for j in range(n + 1)]
        rec("17 comparisons (iii): the regrouping in the proof, O'_j narrower than O_j, and O_j(1) = 4 O'_j(1)",
            Bt(lift(c), n) == add(*([sc(comb(n + 1, j), O[j + 1]) for j in range(n + 2)] + [sc(comb(n, j), I[j]) for j in range(n + 1)]))
            and all(nar(I[j], O[j], n + 2 + eps) and 4 * at1(I[j]) == at1(O[j]) for j in range(n + 1)), (name, n))
        rec("17 comparisons (iii): (4 C(n+1,l-1) + C(n,l)) / C(n+2,l) = (l^2 + (2n+1) l + (n+1)(n+2)) / ((n+1)(n+2))",
            all(4 * (comb(n + 1, l - 1) if l else 0) + comb(n, l)
                == Fr(comb(n + 2, l) * (l * l + (2 * n + 1) * l + (n + 2) * (n + 1)), (n + 2) * (n + 1)) for l in range(n + 3)), n)
for n in range(RMAX + 4):
    rec("17 closed forms: A_{n+1} = Bt_n(d2)", A[n + 1] == Bt(fam_w, n), n)
    rec("17 closed forms: tA_n = Bt_n(d)", G[n] == Bt(fam_d, n), n)
    rec("17 closed forms, proof: V_{n+1} = (1+x) V_n + Phi_n(V_n) for V_n = A_{n+1}", A[n + 2] == add(mul(P1, A[n + 1]), Phi(A[n + 1], n)), n)
    if n >= 1:
        cPhi = [Phi(fam_w[k], k) for k in range(n + 1)]
        rec("17 Bt rules (c): Phi_n(Bt_n(c)) = Bt_n(Phi c) + 2 n x Bt_{n-1}(c)   (c = d2)",
            Phi(Bt(fam_w, n), n) == add(Bt(cPhi, n), sc(2 * n, xmul(Bt(fam_w, n - 1)))), n)
        cPhi_d = [Phi(fam_d[k], k) for k in range(n + 1)]
        rec("17 Bt rules (c): Phi_n(Bt_n(c)) = Bt_n(Phi c) + 2 n x Bt_{n-1}(c)   (c = d)",
            Phi(Bt(fam_d, n), n) == add(Bt(cPhi_d, n), sc(2 * n, xmul(Bt(fam_d, n - 1)))), n)
        rec("17 closed forms, proof: Bt_n(sh d2) = Phi_n(Bt_n(d2))", Bt(shift(fam_w), n) == Phi(Bt(fam_w, n), n), n)

# ================================================================ Section 14: uniform matroids
def q_terms(r, aug):
    """the terms q_0, ..., q_{r-1} of rank r"""
    if aug: return [S(r + 1)] + [mul(xmul(A[s]), S(r - s)) for s in range(1, r)]
    return [mul(d[s], S(r - s)) for s in range(r)]
def H_uniform(r, n, aug): return add(*[sc(comb(n, s), q) for s, q in enumerate(q_terms(r, aug))])
for r in range(1, 6):
    for n in range(r, 9):
        if n > 8 or (r >= 4 and n > 7): continue
        Hb, Ha = chow_pair(*U(r, n), key=("U", r, n))
        rec("14 formula for uniform matroids against lattices of flats (ordinary)", Hb == H_uniform(r, n, 0), (r, n))
        rec("14 formula for uniform matroids against lattices of flats (augmented)", Ha == H_uniform(r, n, 1), (r, n))
for r in range(1, RMAX + 1):
    rec("12 Boolean polynomials: the uniform formula at n = r gives A_r and tA_r", H_uniform(r, r, 0) == A[r] and H_uniform(r, r, 1) == G[r], r)
    for aug in (0, 1):
        D = r - 1 + aug; q = q_terms(r, aug)
        rec("14 terms q_s lie in P_D and are symmetric", all(inP(t, D) and is_sym(t, D) for t in q), (r, aug))
        rec("14 q_1 = 0 in the ordinary case; all other q_s are nonzero", all((at1(t) == 0) == ((not aug) and s == 1) for s, t in enumerate(q)), (r, aug))
        if aug:
            for n in range(r, r + 4):
                rec("14 augmented formula in the form 1 + x sum_s C(n,s) A_s [r-s]",
                    H_uniform(r, n, 1) == add(ONE, xmul(add(*[sc(comb(n, s), mul(A[s], S(r - s))) for s in range(r)]))), (r, n))
        # mixture lemma on the chain q_0, ..., q_{r-1} with random weights
        for _ in range(6):
            al = [random.randint(0, 5) for _ in range(r)]; rho = sorted(Fr(random.randint(0, 12), random.randint(1, 4)) for _ in range(r))
            be = [rho[i] * al[i] for i in range(r)]
            rec("12 mixture lemma on the chain q_0, ..., q_{r-1} with random weights",
                nar(add(*[sc(be[i], q[i]) for i in range(r)]), add(*[sc(al[i], q[i]) for i in range(r)]), D), (r, aug))
        rec("14 chain: q_j narrower than q_i for i <= j", all(nar(q[j], q[i], D) for i in range(r) for j in range(i, r)), (r, aug))
        for n in range(r, r + 14):
            rec("14 theorem: U_{r,n+1} narrower than U_{r,n}", nar(H_uniform(r, n + 1, aug), H_uniform(r, n, aug), D), (r, n, aug))
            rec("14 theorem: tail order for U_{r,n}", nar(H_uniform(r, n, aug), H_uniform(r, r, aug), D), (r, n, aug))
        if r <= 8:
            for n in (r + 1, r + 3, 3 * r):
                bridge(H_uniform(r, n, aug), H_uniform(r, r, aug), D, "uniform")

# ================================================================ Section 15: paving matroids
pav_examples = [
    ("Fano", 3, 7, [(0, 1, 3), (1, 2, 4), (2, 3, 5), (3, 4, 6), (4, 5, 0), (5, 6, 1), (6, 0, 2)]),
    ("rank 3, one 4-point line", 3, 7, [(0, 1, 2, 3)]),
    ("rank 3, lines 4+3+3", 3, 8, [(0, 1, 2, 3), (3, 4, 5), (0, 5, 6)]),
    ("rank 4, one 5-point plane", 4, 7, [(0, 1, 2, 3, 4)]),
    ("rank 4, two 4-point planes", 4, 8, [(0, 1, 2, 3), (2, 3, 4, 5)]),
    ("rank 4, Vamos-like: five 4-point planes", 4, 8, [(0, 1, 2, 3), (0, 1, 4, 5), (2, 3, 4, 5), (0, 1, 6, 7), (2, 3, 6, 7)]),
    ("rank 5, one 6-point hyperplane", 5, 8, [(0, 1, 2, 3, 4, 5)]),
    ("rank 5, two 5-point hyperplanes", 5, 8, [(0, 1, 2, 3, 4), (2, 3, 4, 5, 6)]),
    ("rank 4, uniform", 4, 7, []),
    ("rank 3, uniform", 3, 6, []),
]
def g_terms(r, aug): return [xmul(t) for t in q_terms(r - 2, aug)]      # g_0, ..., g_{r-3}
for name, r, n, big in pav_examples:
    (nn, rk), hsizes = paving_from_big(r, n, big)
    Hb, Ha = chow_pair(nn, rk)
    for aug, H in ((0, Hb), (1, Ha)):
        D = r - 1 + aug; q = q_terms(r, aug); g = g_terms(r, aug)
        K = lambda h: xmul(H_uniform(r - 2, h, aug))
        rec("15 decomposition of the Chow polynomials of a paving matroid",
            H == add(*([sc(comb(n, s), q[s]) for s in range(r - 1)] + [K(h) for h in hsizes])), (name, aug))
        rec("15 K_h = sum_s C(h,s) g_s and K_{r-1} = q_{r-1}",
            all(K(h) == add(*[sc(comb(h, s), g[s]) for s in range(r - 2)]) for h in set(hsizes)) and K(r - 1) == q[r - 1], (name, aug))
        rec("15 theorem: tail order for the paving example", nar(H, H_uniform(r, r, aug), D), (name, aug))
        bridge(H, H_uniform(r, r, aug), D, "paving")
    J = [sum(comb(h, s) for h in hsizes) for s in range(r)]
    rec("15 hyperplanes: I_s >= (s+1) C(n,s+1) for s <= r-3", all(J[s] >= (s + 1) * comb(n, s + 1) for s in range(r - 2)), name)
    rec("15 hyperplanes: kappa_s = I_s / C(r-1,s) nondecreasing", all(Fr(J[s], comb(r - 1, s)) <= Fr(J[s + 1], comb(r - 1, s + 1)) for s in range(r - 2)), name)
    rec("15 hyperplanes: at least n hyperplanes", len(hsizes) >= n, name)
derang = [at1(d[s]) for s in range(MM)]
for s in range(1, MM):
    rec("15 derangement numbers: d_s(1) = s d_{s-1}(1) + (-1)^s", derang[s] == s * derang[s - 1] + (-1) ** s, s)
rec("15 derangement numbers d_s(1) for s = 2, ..., 5 are 1, 2, 9, 44", derang[2:6] == [1, 2, 9, 44])
for r in range(3, RMAX + 1):
    for aug in (0, 1):
        D = r - 1 + aug; q = q_terms(r, aug); g = g_terms(r, aug); B = H_uniform(r, r, aug)
        rec("15 K_{r-1} = sum_s C(r-1,s) g_s = q_{r-1}", add(*[sc(comb(r - 1, s), g[s]) for s in range(r - 2)]) == q[r - 1], (r, aug))
        rec("15 g_j narrower than q_i for i <= j+1", all(nar(g[j], q[i], D) for j in range(r - 2) for i in range(j + 2)), (r, aug))
        rec("15 g_j narrower than g_i for i <= j", all(nar(g[j], g[i], D) for i in range(r - 2) for j in range(i, r - 2)), (r, aug))
        pi = [q[0]] + [add(q[s], sc(s, g[s - 1])) for s in range(1, r - 1)]
        rec("15 mixed terms nu_s are nonzero", all(at1(t) > 0 for t in pi), (r, aug))
        rec("15 mixed terms: nu_j narrower than nu_i for 1 <= i <= j (and than q_0)", all(nar(pi[j], pi[i], D) for i in range(r - 1) for j in range(i, r - 1)), (r, aug))
        rec("15 mixed terms: q_{s+1} narrower than q_s + g_s", all(nar(q[s + 1], add(q[s], g[s]), D) for s in range(r - 2)), (r, aug))
        # weights of the main step
        c1 = (lambda s: factorial(s)) if aug else (lambda s: derang[s])
        for s in range(2 if aug else 3, r - 2):
            m = r - s
            beta = Fr(s * c1(s - 1), c1(s)); beta2 = Fr((s + 1) * c1(s), c1(s + 1))
            v = s * at1(g[s - 1]) / at1(pi[s]); v2 = (s + 1) * at1(g[s]) / at1(pi[s + 1]); alpha = Fr(m, 2 * (m - 1))
            rec("15 mixed terms, main case: masses q_s(1) = c_s(1) m, g_{s-1}(1) = c_{s-1}(1)(m-1), g_s(1) = c_s(1)(m-2)",
                at1(q[s]) == c1(s) * m and at1(g[s - 1]) == c1(s - 1) * (m - 1) and at1(g[s]) == c1(s) * (m - 2), (r, aug, s))
            rec("15 mixed terms, main case: 1 - v = m/(m + beta(m-1)), 1 - v' = (m-1)/(m-1+beta'(m-2)), alpha = m/(2m-2)",
                1 - v == Fr(m) / (m + beta * (m - 1)) and 1 - v2 == Fr(m - 1) / (m - 1 + beta2 * (m - 2))
                and alpha == at1(q[s]) / (at1(q[s]) + at1(g[s])), (r, aug, s))
            cond = beta * (m - 1) <= (1 + 2 * beta2) * (m - 2)
            rec("15 mixed terms, main case: alpha(1 - v') <= 1 - v is equivalent to beta(m-1) <= (1+2beta')(m-2)", (alpha * (1 - v2) <= 1 - v) == cond, (r, aug, s))
            exceptional = (not aug) and s == 3 and m == 3
            rec("15 mixed terms, main case: the condition holds except for ordinary s = 3, m = 3", cond == (not exceptional), (r, aug, s))
            if aug: rec("15 mixed terms, main case: augmented beta = beta' = 1", beta == 1 and beta2 == 1, (r, s))
            else:
                rec("15 mixed terms, main case: beta = 1 - (-1)^s/d_s(1), beta' = 1 + (-1)^s/d_{s+1}(1)",
                    beta == 1 - Fr((-1) ** s, derang[s]) and beta2 == 1 + Fr((-1) ** s, derang[s + 1]), (r, s))
                if s == 3: rec("15 mixed terms, main case: ordinary s = 3: beta = 3/2, beta' = 8/9, condition 27(m-1) <= 50(m-2)",
                               beta == Fr(3, 2) and beta2 == Fr(8, 9) and cond == (27 * (m - 1) <= 50 * (m - 2)) and cond == (m >= 4), (r, s))
                else: rec("15 mixed terms, main case: ordinary s >= 4: beta <= 10/9, beta' >= 43/44, 2 beta <= 1 + 2 beta'",
                          beta <= Fr(10, 9) and beta2 >= Fr(43, 44) and 2 * beta <= 1 + 2 * beta2, (r, s))
            # the two bounds on the tail fractions, for every threshold k
            for k in range(1, D + 1):
                fr = lambda p_: tail(p_, D, k) / at1(p_)
                xi, ze = fr(q[s]), fr(g[s])
                rec("15 mixed terms, main case: zeta <= xi, fr(nu_s) >= (1-v) xi + v zeta, fr(nu_{s+1}) <= (1-v')(alpha xi + (1-alpha) zeta) + v' zeta",
                    ze <= xi and fr(pi[s]) >= (1 - v) * xi + v * ze and fr(pi[s + 1]) <= (1 - v2) * (alpha * xi + (1 - alpha) * ze) + v2 * ze, (r, aug, s, k))
        # the three special cases of the lemma
        if not aug:
            rec("15 mixed terms, special case: ordinary nu_2 = q_2 = x[r-2] = nu_1 (g_1 = 0)",
                pi[2] == q[2] and q[2] == xmul(S(r - 2)) and pi[1] == pi[2] if r >= 4 else pi[1] == xmul(S(r - 2)), r)
            if r >= 5: rec("15 mixed terms, special case: ordinary nu_3 = q_3 + 3 g_2 narrower than nu_2 = q_2", nar(pi[3], q[2], D) and pi[2] == q[2], r)
        else:
            rec("15 mixed terms, special case: augmented nu_1 = 2x[r-1]", pi[1] == sc(2, xmul(S(r - 1))), r)
            if r >= 4: rec("15 mixed terms, special case: augmented nu_2 = x(1+x)[r-2] + 2x^2[r-3], narrower than nu_1",
                           pi[2] == add(xmul(mul(P1, S(r - 2))), sc(2, xmul(S(r - 3), 2))) and nar(pi[2], pi[1], D), r)
        # the lower bound, for every threshold k
        for k in range(1, D + 1):
            gap = lambda p: tail(B, D, k) * at1(p) - at1(B) * tail(p, D, k)
            om = [comb(r - 1, s) * gap(g[s]) for s in range(r - 2)]
            Om = [sum(om[:j + 1]) for j in range(r - 2)]
            rec("15 Step 1: the sum of the omega_s equals gap(q_{r-1}) >= 0", Om[-1] == gap(q[r - 1]) and Om[-1] >= 0, (r, aug, k))
            nz = [x for x in om if x != 0]
            rec("15 Step 1: if omega_i > 0 then omega_j >= 0 for j >= i", all(not (nz[i] > 0 and nz[i + 1] < 0) for i in range(len(nz) - 1)), (r, aug, k))
            sstar = next(s for s in range(r - 2) if Om[s] >= 0 and all(x >= 0 for x in om[s + 1:]))
            rec("15 Step 1 (pivot): Omega_j <= 0 for j < s_*", all(Om[j] <= 0 for j in range(sstar)), (r, aug, k))
            theta = Om[sstar] / om[sstar] if om[sstar] != 0 else Fr(0)
            rec("15 Step 1 (pivot): vartheta in [0,1]", 0 <= theta <= 1 and (om[sstar] != 0 or Om[sstar] == 0), (r, aug, k))
            def Lam(n):
                return (sum(comb(n, s) * gap(q[s]) for s in range(r - 1))
                        + Fr((sstar + 1) * Om[sstar], comb(r - 1, sstar)) * comb(n, sstar + 1)
                        + sum((s + 1) * gap(g[s]) * comb(n, s + 1) for s in range(sstar + 1, r - 2)))
            nu = add(q[sstar + 1], sc(theta * (sstar + 1), g[sstar]))
            terms = q[:sstar + 1] + [nu] + pi[sstar + 2:]
            lam = [gap(t) for t in terms]
            rec("15 Step 3: Lambda(r) = 0", Lam(r) == 0, (r, aug, k))
            rec("15 Step 2: Lambda(n) = sum_s C(n,s) gap(P_s)",
                len(terms) == r - 1 and all(Lam(n) == sum(lam[s] * comb(n, s) for s in range(r - 1)) for n in range(r, r + 8)), (r, aug, k))
            rec("15 Step 4: P_j narrower than P_i for i <= j",
                all(nar(terms[j], terms[i], D) for i in range(r - 1) for j in range(i, r - 1)), (r, aug, k))
            chi = [comb(r, s) * lam[s] for s in range(r - 1)]
            nzc = [x for x in chi if x != 0]
            rec("15 Step 5: the numbers C(r,s) Lambda_s change sign at most once (from - to +) and sum to 0",
                sum(chi) == 0 and all(not (nzc[i] > 0 and nzc[i + 1] < 0) for i in range(len(nzc) - 1)), (r, aug, k))
            rec("15 Step 5: Lambda(n) >= 0 for r <= n <= r + 20", all(Lam(n) >= 0 for n in range(r, r + 21)), (r, aug, k))
nu3 = add(q_terms(6, 0)[3], sc(3, g_terms(6, 0)[2])); nu4 = add(q_terms(6, 0)[4], sc(4, g_terms(6, 0)[3]))
rec("15 mixed terms, exceptional case r = 6: nu_3 = x + 5x^2 + 5x^3 + x^4 and nu_4 = x + 12x^2 + 12x^3 + x^4",
    nu3 == [0, 1, 5, 5, 1] and nu4 == [0, 1, 12, 12, 1])
rec("15 mixed terms, exceptional case r = 6: tail fractions 1, 1 (k = 1); 2/26 <= 2/12 (k = 2, 3); 0, 0 (k >= 4)",
    tail(nu3, 5, 1) == at1(nu3) and tail(nu4, 5, 1) == at1(nu4)
    and all(tail(nu4, 5, k) / at1(nu4) == Fr(2, 26) and tail(nu3, 5, k) / at1(nu3) == Fr(2, 12) for k in (2, 3))
    and all(tail(nu3, 5, k) == 0 and tail(nu4, 5, k) == 0 for k in (4, 5, 6)) and nar(nu4, nu3, 5))
g0 = g_terms(5, 0)[0]
rec("15 remark: for r = 5, k = 1 (ordinary) g_0 = x + x^2 + x^3 has tail fraction 2/3 > 9/20, so omega_0 < 0",
    g0 == [0, 1, 1, 1] and tail(g0, 4, 1) / at1(g0) == Fr(2, 3) and tail(A[5], 4, 1) / at1(A[5]) == Fr(9, 20)
    and tail(A[5], 4, 1) * at1(g0) - at1(A[5]) * tail(g0, 4, 1) < 0)
# chain weights in a Boolean lattice: w_s = d_s (ordinary), w_s = x A_s (augmented), computed from the chain recursion
w_o = [ONE]; w_a = [[]]
for s_ in range(1, MM):
    w_o.append(add(*[sc(comb(s_, j), mul(w_o[j], xmul(S(s_ - j - 1)))) for j in range(s_)]))
    w_a.append(add(xmul(S(s_)), *[sc(comb(s_, j), mul(w_a[j], xmul(S(s_ - j - 1)))) for j in range(1, s_)]))
    rec("15 decomposition: chain weights of a Boolean lattice, wt_s = d_s (ordinary) and wt_s = x A_s (augmented)",
        w_o[s_] == d[s_] and w_a[s_] == xmul(A[s_]), s_)
for m in range(2, 9):
    Hb, Ha = chow_pair(*U(2, m), key=("U", 2, m))
    rec("15 rank 2: polynomials 1 + x and 1 + (1+m) x + x^2, and the tail order", Hb == [1, 1] and Ha == [1, 1 + m, 1] and nar(Ha, G[2], 2), m)

# ================================================================ Section 16: semi-small decomposition, line lemma
EMPTY = (0, lambda Sx: 0)
def test_matroids():
    out = [("empty", EMPTY)]
    for r, n in [(1, 1), (1, 3), (2, 2), (2, 3), (2, 4), (3, 3), (3, 4), (3, 5), (4, 4), (4, 6), (2, 5)]:
        out.append(("U(%d,%d)" % (r, n), U(r, n)))
    fano = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1), (1, 1, 1)]
    out.append(("Fano", linear(fano, 2)))
    out.append(("M(K4)", linear([(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (0, 1, 1), (1, 1, 1)], 2)))
    out.append(("U(2,3)+U(1,1)", dsum(U(2, 3), U(1, 1))))
    out.append(("U(2,3)+U(2,4)", dsum(U(2, 3), U(2, 4))))
    out.append(("U(1,2)+U(2,3)", dsum(U(1, 2), U(2, 3))))
    tries = 0
    while len(out) < 30 and tries < 4000:
        tries += 1
        p = random.choice([2, 3]); r = random.randint(2, 4); n = random.randint(r, 7)
        vecs = [tuple(random.randrange(p) for _ in range(r)) for _ in range(n)]
        if any(all(v == 0 for v in vec) for vec in vecs): continue
        nr = linear(vecs, p)
        if nr[1]((1 << n) - 1) != r: continue
        out.append(("random GF(%d) r=%d n=%d #%d" % (p, r, n, tries), nr))
    return out
def flats_of(n, rk):
    out = {}
    for Sx in range(1 << n):
        r = rk(Sx); cl = Sx
        for e in range(n):
            if not Sx >> e & 1 and rk(Sx | 1 << e) == r: cl |= 1 << e
        out[cl] = r
    return out
def check_semismall(name, n, rk):
    full = (1 << n) - 1; fl = flats_of(n, rk); Hb, H = chow_pair(n, rk)
    for i in range(n):
        bi = 1 << i; rest = full & ~bi
        delta = 1 if rk(rest) < rk(full) else 0
        dHb, dH = chow_pair(*minor(n, rk, rest, 0))
        so, sa = [], []
        for F in fl:
            if F & bi or F == rest or (F | bi) not in fl: continue
            cHb, _ = chow_pair(*minor(n, rk, full & ~(F | bi), F | bi))
            rHb, rH = chow_pair(*minor(n, rk, F, 0))
            if F: so = add(so, mul(cHb, rHb))
            sa = add(sa, mul(cHb, rH))
        lead = [1, delta]
        rec("16 proposition (a), (b): deletion of an element (coloop or not), augmented", H == add(mul(lead, dH), xmul(sa)), (name, i))
        if rest: rec("16 proposition (a), (b): deletion of an element (coloop or not), ordinary (E != {i})", Hb == add(mul(lead, dHb), xmul(so)), (name, i))
def check_line(name, n, rk):
    if n > 6: return
    full = (1 << n) - 1; fl = flats_of(n, rk) if n else {0: 0}
    HbR, HR = chow_pair(n, rk)
    def plusB1(nk):                                  # the two Chow polynomials of K + B_1
        return chow_pair(*dsum(nk, U(1, 1)))
    def Tsums(nk):                                   # T(K) ordinary (nonempty proper flats) and augmented (flats != E_K)
        kn, krk = nk; kfull = (1 << kn) - 1; kfl = flats_of(kn, krk) if kn else {0: 0}
        to, ta = [], []
        for F in kfl:
            if F == kfull: continue
            cb, _ = chow_pair(*minor(kn, krk, kfull & ~F, F)); rb, ra = chow_pair(*minor(kn, krk, F, 0))
            if F: to = add(to, mul(cb, rb))
            ta = add(ta, mul(cb, ra))
        return to, ta
    # K + B_1 for K = R and for all minors used below
    to, ta = Tsums((n, rk)); kb, ka = plusB1((n, rk))
    rec("16 proposition (b): CH_{M+U(1,1)} = (1+x) CH_M + x Gamma(M) for nonempty M (off by x for the empty matroid)", kb == add(mul(P1, HbR), xmul(to), sc(-1 if n == 0 else 0, X)), name)
    rec("16 proposition (b): aCH_{M+U(1,1)} = (1+x) aCH_M + x Gamma^aug(M)", ka == add(mul(P1, HR), xmul(ta)), name)
    s1, s2, s1a, s2a = [], [], [], []
    for Gf in fl:
        con = minor(n, rk, full & ~Gf, Gf); res = minor(n, rk, Gf, 0)
        cb, _ = chow_pair(*con); rb, ra = chow_pair(*res)
        cb1, _ = plusB1(con); rb1, ra1 = plusB1(res)
        if Gf: s1 = add(s1, mul(cb1, rb))
        s1a = add(s1a, mul(cb1, ra))
        if Gf != full:
            s2 = add(s2, mul(cb, rb1)); s2a = add(s2a, mul(cb, ra1))
    if n == 0: s2, s2a = [], []                      # the only flat is E_R itself
    rec("16 line lemma, Step 3: Sigma' = Sigma''", s1 == s2, name)
    rec("16 line lemma, Step 3: Sigma'_aug = Sigma''_aug + aCH_M", sub(s1a, s2a) == HR, name)
    b1 = plusB1((n, rk)); b2 = chow_pair(*dsum((n, rk), U(2, 2)))
    rec("16 line lemma, Step 2: CH_{N_2} = (1+x) CH_{M_1} + x (Sigma' + Sigma'')", b2[0] == add(mul(P1, b1[0]), xmul(add(s1, s2))), name)
    rec("16 line lemma, Step 2: aCH_{N_2} = (1+x) aCH_{M_1} + x (Sigma'_aug + Sigma''_aug)", b2[1] == add(mul(P1, b1[1]), xmul(add(s1a, s2a))), name)
    beta_o = sc(Fr(1, 2), sub(b2[0], mul(P1, b1[0])))
    beta_a = sc(Fr(1, 2), add(b2[1], sc(-1, mul(P1, b1[1])), xmul(HR)))
    rec("16 line lemma, Step 4: 2x Sigma' = CH_{N_2} - (1+x) CH_{M_1}, and the augmented analogue with + x aCH_M", beta_o == xmul(s1) and beta_a == xmul(s1a), name)
    prev = b2
    for m in (3, 4, 5):
        if n + m > 11: continue
        Lm = chow_pair(*dsum((n, rk), U(2, m)))
        rec("16 line lemma, Step 1: CH_{N_m} - CH_{N_{m-1}} = x Sigma' (and augmented), for m = 3, 4, 5", sub(Lm[0], prev[0]) == xmul(s1) and sub(Lm[1], prev[1]) == xmul(s1a), (name, m))
        rec("16 line lemma, ordinary", Lm[0] == add(b2[0], sc(m - 2, beta_o)), (name, m))
        rec("16 line lemma, augmented", Lm[1] == add(b2[1], sc(m - 2, beta_a)), (name, m))
        prev = Lm
tm = test_matroids()
for name, (n, rk) in tm:
    if n: check_semismall(name, n, rk)
    check_line(name, n, rk)
control("line lemma with (m-1) in place of (m-2) fails",
        chow_pair(*U(2, 4))[1] != add(G[2], sc(3, sc(Fr(1, 2), add(G[2], sc(-1, mul(P1, G[1])), xmul(G[0]))))))

# ================================================================ Section 17: sums of lines
L = {}; La = {}
for r in range(0, MM):
    L[(r, 0)] = A[r]; La[(r, 0)] = G[r]
for k in range(0, MM):
    for r in range(k + 2, MM):
        L[(r, k + 1)] = sc(Fr(1, 2), sub(L[(r, k)], mul(P1, L[(r - 1, k)])))
    for r in range(2 * k + 2, MM):
        La[(r, k + 1)] = sc(Fr(1, 2), add(La[(r, k)], sc(-1, mul(P1, La[(r - 1, k)])), xmul(La[(r - 2, k)])))
rec("17 listed values of the line coefficients",
    L[(2, 1)] == [] and L[(3, 1)] == [0, 1] and L[(3, 2)] == [0, Fr(1, 2)] and L[(4, 1)] == [0, 3, 3] and L[(4, 2)] == [0, 1, 1]
    and La[(2, 1)] == [0, 1] and La[(3, 1)] == [0, 2, 2])
shw = [fam_w]
for k in range(1, MM - 2): shw.append(shift(shw[-1]))
lfd = [fam_d]
for k in range(1, (MM - 2) // 2): lfd.append(lift(lfd[-1]))
for (r, k), p in sorted(L.items()):
    if r > RMAX + 2 or r < k + 1: continue
    rec("17 closed forms: L_{r,k} = 2^{-k} Bt_{r-1-k}(sh^k d2)", p == sc(Fr(1, 2 ** k), Bt(shw[k], r - 1 - k)), (r, k))
    rec("17 closed forms: L_{r,k} in P_{r-1}, symmetric; zero only for (r,k) = (2,1)", inP(p, r - 1) and is_sym(p, r - 1) and ((at1(p) == 0) == ((r, k) == (2, 1))), (r, k))
for (r, k), p in sorted(La.items()):
    if r > RMAX + 2 or r < 2 * k: continue
    rec("17 closed forms: L^aug_{r,k} = 2^{-k} Bt_{r-2k}(lift^k d)", p == sc(Fr(1, 2 ** k), Bt(lfd[k], r - 2 * k)), (r, k))
    rec("17 closed forms: L^aug_{r,k} in P_r, symmetric, nonzero", inP(p, r) and is_sym(p, r) and at1(p) > 0, (r, k))
for r in range(1, RMAX + 3):
    ks = [k for k in range(0, r) if (r, k) in L and r >= k + 1]
    rec("17 corollary (a): L_{r,j} narrower than L_{r,i} for i <= j", all(nar(L[(r, j)], L[(r, i)], r - 1) for i in ks for j in ks if i <= j), r)
    ka = [k for k in range(0, r) if (r, k) in La and r >= 2 * k]
    rec("17 corollary (b): L^aug_{r,j} narrower than L^aug_{r,i} for i <= j", all(nar(La[(r, j)], La[(r, i)], r) for i in ka for j in ka if i <= j), r)
def esym(a):
    e = [Fr(1)]
    for v in a:
        e = [(e[k] if k < len(e) else 0) + v * (e[k - 1] if k >= 1 else 0) for k in range(len(e) + 1)]
    return e
def H_lines(a, t, aug):
    b = len(a); r = 2 * b + t; e = esym(a); tab = La if aug else L
    return add(*[sc(e[k], tab[(r, k)]) for k in range(b + 1) if e[k] != 0])
for a, t in [((1,), 0), ((2,), 0), ((3,), 1), ((1,), 2), ((2,), 3), ((1, 1), 0), ((2, 1), 0), ((1, 1), 1), ((3, 1), 0), ((2, 2), 0),
             ((2, 1), 1), ((0, 2), 2), ((1, 1, 1), 0), ((2, 1, 1), 0), ((1, 1), 2), ((4,), 2), ((1, 0), 3)]:
    parts = [U(2, v + 2) for v in a] + ([U(t, t)] if t else [])
    if sum(v + 2 for v in a) + t > 10: continue
    Hb, Ha = chow_pair(*dsum(*parts))
    rec("17 expansion of the Chow polynomial of a sum of lines against lattices of flats", Hb == H_lines(a, t, 0), (a, t))
    rec("17 expansion of the augmented Chow polynomial of a sum of lines against lattices of flats", Ha == H_lines(a, t, 1), (a, t))
for _ in range(3000):
    b = random.randint(0, 6); a = [Fr(random.randint(0, 6)) for _ in range(b)]
    e = esym(a) + [Fr(0)] * 3
    get = lambda k: e[k] if 0 <= k < len(e) else Fr(0)
    rec("17 lemma on elementary symmetric polynomials: e_i e_l <= e_j e_j' for i <= j <= l, i + l = j + j'",
        all(get(i) * get(l) <= get(j) * get(i + l - j) for i in range(-1, b + 2) for l in range(i, b + 2) for j in range(i, l + 1)))
for b in range(1, 4):
    for a in itertools.product(range(0, 5), repeat=b):
        if list(a) != sorted(a, reverse=True): continue
        for t in range(0, 4):
            r = 2 * b + t
            if r > RMAX: continue
            for aug in (0, 1):
                D = r - 1 + aug; H = H_lines(a, t, aug); Bool = (G if aug else A)[r]
                rec("17 theorem (a): tail order for sums of lines", nar(H, Bool, D), (a, t, aug))
                for i in range(b):
                    a2 = list(a); a2[i] += 1
                    rec("17 theorem (b): raising one y_i makes the polynomial narrower", nar(H_lines(a2, t, aug), H, D), (a, t, aug, i))
                for i in range(b):
                    for j in range(b):
                        if a[i] >= a[j] + 2:
                            a2 = list(a); a2[i] -= 1; a2[j] += 1
                            rec("17 theorem (c): a balancing transfer makes the polynomial narrower", nar(H_lines(a2, t, aug), H, D), (a, t, aug, i, j))
                s = sum(a)
                bal = [s // b + (1 if i < s % b else 0) for i in range(b)]; one = [s] + [0] * (b - 1)
                rec("17 theorem (d): balanced is narrowest, all excess on one line is widest",
                    nar(H_lines(bal, t, aug), H, D) and nar(H, H_lines(one, t, aug), D), (a, t, aug))
                if r <= 8 and sum(a) > 0: bridge(H, Bool, D, "sums of lines")

# ================================================================ Section 18: rank-three cores
# generating-function identities, as identities of truncated exponential generating functions
NT = RMAX + 3
def egf(seq): return [seq[n] for n in range(NT + 1)]                 # sequences of polynomials, index n
def emul(a, b):                                                       # binomial convolution
    return [add(*[sc(comb(n, k), mul(a[k], b[n - k])) for k in range(n + 1)]) for n in range(min(len(a), len(b)))]
def eadd(*seqs): return [add(*[s[n] for s in seqs]) for n in range(min(len(s) for s in seqs))]
def esc(p, a): return [mul(p, v) for v in a]
def eder(a): return a[1:]
def eeq(a, b):
    n = min(len(a), len(b)); return all(a[i] == b[i] for i in range(n)) and n >= RMAX - 2
cA = egf(A); cG = egf(G)
one_e = [ONE] + [[] for _ in range(NT)]
u_e = eadd(esc(ONEMX, one_e), esc([0, 2], cA))                         # u = 1 - x + 2 x A
dA, ddA, dddA = eder(cA), eder(eder(cA)), eder(eder(eder(cA)))
rec("18 A' = (1-x) A + x A^2", eeq(dA, eadd(esc(ONEMX, cA), esc(X, emul(cA, cA)))))
rec("18 A'' = u A'", eeq(ddA, emul(u_e, dA)))
rec("18 u^2 = (1-x)^2 + 4 x A'", eeq(emul(u_e, u_e), eadd(esc(ONEMX2, one_e), esc([0, 4], dA))))
rec("18 A''' = 6 x (A')^2 + (1-x)^2 A'", eeq(dddA, eadd(esc([0, 6], emul(dA, dA)), esc(ONEMX2, dA))))
rec("18 tA' = tA (1 + x A)", eeq(eder(cG), emul(cG, eadd(one_e, esc(X, cA)))))
cE = esc(X, emul(cG, dA))                                             # E = x G A'
rec("18 x tA A' is the generating function of L^aug_{j+2,1}", all(cE[j] == La[(j + 2, 1)] for j in range(len(cE))))
rec("18 (L^aug)' = L^aug (3u + 1 + x)/2", eeq(eder(cE), esc([Fr(1, 2)], emul(cE, eadd(esc([3], u_e), esc(P1, one_e))))))
rec("18 tA'' - (1+x) tA' + x tA = 2 x tA A'", eeq(eadd(eder(eder(cG)), esc(sc(-1, P1), eder(cG)), esc(X, cG)), esc([0, 2], emul(cG, dA))))
def Tr(r): return sc(Fr(1, 6), sub(A[r], mul(ONEMX2, A[r - 2])))
cL = [L[(j + 2, 1)] for j in range(NT - 1)]                           # the series of L_{j+2,1}
cAm1 = eadd(cA, esc([-1], one_e))                                     # A - 1
rec("18 series of L_{j+2,1}: twice it equals A'' - (1+x) A' = (u - 1 - x) A', and it equals x (A - 1) A'",
    eeq(esc([2], cL), eadd(ddA, esc(sc(-1, P1), dA))) and eeq(esc([2], cL), emul(eadd(u_e, esc(sc(-1, P1), one_e)), dA))
    and eeq(cL, esc(X, emul(cAm1, dA))))
rec("18 series of Theta_{j+3} is (A''' - (1-x)^2 A')/6 = x (A')^2",
    eeq([Tr(j + 3) for j in range(NT - 3)], esc(X, emul(dA, dA))))
rec("18 series of 2 L_{j+3,2} - Theta_{j+3} is L' - (1+x) L - x (A')^2 = 2 x (A - 1) L",
    eeq([sub(sc(2, L[(j + 3, 2)]), Tr(j + 3)) for j in range(NT - 3)], eadd(eder(cL), esc(sc(-1, P1), cL), esc(sc(-1, X), emul(dA, dA))))
    and eeq(eadd(eder(cL), esc(sc(-1, P1), cL), esc(sc(-1, X), emul(dA, dA))), esc([0, 2], emul(cAm1, cL))))
rec("18 series identities: x tA' A' = L^aug (u+1+x)/2, x tA A'' = L^aug u, x tA L = L^aug (u-1-x)/2",
    eeq(esc(X, emul(eder(cG), dA)), esc([Fr(1, 2)], emul(cE, eadd(u_e, esc(P1, one_e)))))
    and eeq(esc(X, emul(cG, ddA)), emul(cE, u_e))
    and eeq(esc(X, emul(cG, cL)), esc([Fr(1, 2)], emul(cE, eadd(u_e, esc(sc(-1, P1), one_e))))))
rec("18 Theta_3 = x and Theta_4 = 2x + 2x^2", Tr(3) == [0, 1] and Tr(4) == [0, 2, 2])
for r in range(3, RMAX + 3):
    n = r - 3
    i1 = xmul(add(*[sc(comb(n, k), mul(A[k + 1], A[r - 2 - k])) for k in range(n + 1)]))
    i2 = xmul(add(*[sc(comb(n, k), mul(A[k], A[r - 1 - k])) for k in range(1, n + 1)]))
    i3 = xmul(add(*[sc(comb(n, k), mul(A[k], L[(r - 1 - k, 1)])) for k in range(1, n + 1)]))
    i4 = xmul(add(*[sc(comb(n, k), mul(G[k + 1], A[r - 2 - k])) for k in range(n + 1)]))
    i5 = xmul(add(*[sc(comb(n, k), mul(G[k], A[r - 1 - k])) for k in range(n + 1)]))
    i6 = xmul(add(*[sc(comb(n, k), mul(G[k], L[(r - 1 - k, 1)])) for k in range(n + 1)]))
    Lr, Lr1 = La[(r, 1)], mul(P1, La[(r - 1, 1)])
    rec("18 convolution (i)", i1 == Tr(r), r)
    rec("18 convolution (ii)", i2 == sub(L[(r, 1)], Tr(r)), r)
    rec("18 convolution (iii)", i3 == sub(L[(r, 2)], sc(Fr(1, 2), Tr(r))), r)
    rec("18 convolution (iv)", i4 == sc(Fr(1, 3), add(Lr, Lr1)), r)
    rec("18 convolution (v)", i5 == sc(Fr(1, 3), sub(sc(2, Lr), Lr1)), r)
    rec("18 convolution (vi)", i6 == sc(Fr(1, 3), sub(Lr, sc(2, Lr1))), r)
    rec("18 x sum_k C(r-3,k) tA_k A_{r-2-k} = L^aug_{r-1,1}", xmul(add(*[sc(comb(n, k), mul(G[k], A[r - 2 - k])) for k in range(n + 1)])) == La[(r - 1, 1)], r)
    T = Tr(r); N = r - 1
    rec("18 Theta_r has nonnegative coefficients, is symmetric in P_{r-1} and nonzero", inP(T, N) and is_sym(T, N) and at1(T) > 0, r)
    rec("18 Theta_r narrower than A_r", nar(T, A[r], N), r)
    rec("18 6 Theta_r(1) = r!, 2 L_{r,1}(1) = (r-2)(r-1)!, 2 L_{r,1} = Phi_{r-2}(A_{r-1})",
        6 * at1(T) == factorial(r) and 2 * at1(L[(r, 1)]) == (r - 2) * factorial(r - 1) and sc(2, L[(r, 1)]) == Phi(A[r - 1], r - 2), r)
    # Theta_r narrower than A_r by the central-difference lemma: q = A_r, u = A_{r-2}, p = q - (1-x)^2 u, theta(j) = q(1)(u_{j-1} - u_j)
    a, b, uu = sc(6, T), A[r], A[r - 2]
    f = lambda j: at1(b) * (coef(uu, j - 1) - coef(uu, j))
    rec("18 Theta_r narrower than A_r: telescoping identity, theta(N) = 0, theta(j) >= 0 for 2j+1 >= N",
        all(at1(b) * coef(a, j + 1) - at1(a) * coef(b, j + 1) == f(j + 1) - f(j) for j in range(N)) and f(N) == 0
        and all(f(j) >= 0 for j in range(N + 1) if 2 * j + 1 >= N), r)
    # L_{r,1} narrower than Theta_r
    a, b = sc(2, L[(r, 1)]), sc(6, T); al, et = A[r - 1], A[r - 2]
    f = lambda j: factorial(r - 1) * ((2 * j + 2 - r) * coef(al, j) - (r - 2) * (coef(et, j - 1) - coef(et, j)))
    rec("18 L_{r,1} vs Theta_r: telescoping identity with theta(j) = (r-1)! [(2j+2-r) alpha_j - (r-2)(eta_{j-1} - eta_j)]",
        all(at1(b) * coef(a, j + 1) - at1(a) * coef(b, j + 1) == f(j + 1) - f(j) for j in range(N)) and f(N) == 0, r)
    rec("18 L_{r,1} vs Theta_r: theta(j)/(r-1)! = [(2j+2-r)(j+1) + r-2] eta_j + (r-2-j)(2j-r) eta_{j-1}",
        all(f(j) == factorial(r - 1) * (((2 * j + 2 - r) * (j + 1) + r - 2) * coef(et, j) + (r - 2 - j) * (2 * j - r) * coef(et, j - 1)) for j in range(N + 1)), r)
    rec("18 L_{r,1} vs Theta_r: theta(j) >= 0 for 2j >= r-2", all(f(j) >= 0 for j in range(N + 1) if 2 * j >= r - 2), r)
    if r % 2 == 1:
        j = (r - 1) // 2
        rec("18 L_{r,1} vs Theta_r: case 2j = r-1: theta(j)/(r-1)! = 3j eta_j - (j-1) eta_{j-1}", f(j) == factorial(r - 1) * (3 * j * coef(et, j) - (j - 1) * coef(et, j - 1)), r)
        if j >= 2:
            ze = A[r - 3]
            rec("18 L_{r,1} vs Theta_r: eta_{j-1} = 2j zeta_{j-1} and eta_j >= (j-1) zeta_{j-1}",
                coef(et, j - 1) == 2 * j * coef(ze, j - 1) and coef(et, j) >= (j - 1) * coef(ze, j - 1), r)
    else:
        j = (r - 2) // 2
        rec("18 L_{r,1} vs Theta_r: case 2j = r-2: theta(j) = 0", f(j) == 0, r)
    rec("18 L_{r,1} narrower than Theta_r", nar(L[(r, 1)], T, N), r)
    rec("18 L_{r,2} narrower than Theta_r", nar(L[(r, 2)], T, N) if (r, 2) in L else True, r)
    rec("18 L^aug_{r,1} narrower than (1+x) L^aug_{r-1,1} and than tA_r", nar(Lr, Lr1, r) and nar(Lr, G[r], r), r)
for n in range(1, MM - 1):
    al = A[n + 1]; et = A[n]
    rec("18 Eulerian numbers: A_{n+1,j} = (j+1) A_{n,j} + (n+1-j) A_{n,j-1}", all(coef(al, j) == (j + 1) * coef(et, j) + (n + 1 - j) * coef(et, j - 1) for j in range(n + 2)), n)
control("convolution (i) with 5 in place of 6 fails", xmul(add(*[sc(comb(1, k), mul(A[k + 1], A[2 - k])) for k in range(2)])) != sc(Fr(1, 5), sub(A[4], mul(ONEMX2, A[2]))))

def simple_rank3():
    out = [("U(3,4)", U(3, 4)), ("U(3,5)", U(3, 5)), ("U(3,6)", U(3, 6))]
    fano = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1), (1, 1, 1)]
    out.append(("Fano", linear(fano, 2))); out.append(("Fano minus a point", linear(fano[:6], 2)))
    out.append(("U(2,3)+U(1,1)", dsum(U(2, 3), U(1, 1)))); out.append(("U(2,4)+U(1,1)", dsum(U(2, 4), U(1, 1))))
    out.append(("U(2,5)+U(1,1)", dsum(U(2, 5), U(1, 1))))
    proj = [v for v in itertools.product(range(3), repeat=3) if any(v) and next(x for x in v if x) == 1]
    tries = 0
    while len(out) < 24 and tries < 500:
        tries += 1
        k = random.randint(4, 7); vecs = random.sample(proj, k); nr = linear(vecs, 3)
        if nr[1]((1 << k) - 1) == 3: out.append(("PG(2,3), %d points #%d" % (k, tries), nr))
    return out
def check_core(name, n, rk):
    full = (1 << n) - 1; fl = flats_of(n, rk); lines = [F for F, r in fl.items() if r == 2]
    for kk in range(0, 3):
        if n + kk > 9: continue
        r = 3 + kk
        big = chow_pair(*(dsum((n, rk), U(kk, kk)) if kk else (n, rk)))
        rec("18 theorem: tail order for a simple rank-three matroid plus coloops", nar(big[0], A[r], r - 1) and nar(big[1], G[r], r), (name, kk))
        bridge(big[0], A[r], r - 1, "rank-three cores"); bridge(big[1], G[r], r, "rank-three cores")
        for e in range(n):
            be = 1 << e; rest = full & ~be
            if rk(rest) < 3: continue                                # e is a coloop
            through = [l for l in lines if l & be]
            ell = len(through); ell2 = sum(1 for l in through if popcount(l) == 2)
            if kk == 0: rec("18 facts: ell >= 2, ell_2 <= ell, ell_2 <= 2 ell - 3", ell >= 2 and ell2 <= ell and ell2 <= 2 * ell - 3, (name, e))
            dn, drk = minor(n, rk, rest, 0)
            small = chow_pair(*(dsum((dn, drk), U(kk, kk)) if kk else (dn, drk)))
            inc_o = sub(big[0], small[0]); inc_a = sub(big[1], small[1])
            T = Tr(r)
            form_o = add(L[(r, 1)], sc(ell - 2, L[(r, 2)]) if ell != 2 else [], sc(Fr(2 * ell2 - ell, 2), T))
            form_a = add(sc(Fr(ell + ell2, 3), La[(r, 1)]), sc(-Fr(2 * ell - 3 - ell2, 3), mul(P1, La[(r - 1, 1)])))
            rec("18 ordinary increment = L_{r,1} + (ell-2) L_{r,2} + (ell_2 - ell/2) Theta_r", inc_o == form_o, (name, e, kk))
            rec("18 augmented increment = ((ell+ell_2)/3) L^aug_{r,1} - ((2ell-3-ell_2)/3)(1+x) L^aug_{r-1,1}", inc_a == form_a, (name, e, kk))
            rec("18 increments have nonnegative coefficients", nonneg(inc_o) and nonneg(inc_a), (name, e, kk))
            rec("18 ordinary increment narrower than Theta_r and than A_r", nar(inc_o, T, r - 1) and nar(inc_o, A[r], r - 1), (name, e, kk))
            rec("18 augmented increment narrower than L^aug_{r,1} and than tA_r", nar(inc_a, La[(r, 1)], r) and nar(inc_a, G[r], r), (name, e, kk))
            # the contraction by e has the lattice of flats of U(2, ell)
            cb, _ = chow_pair(*(dsum(minor(n, rk, rest, be), U(kk, kk)) if kk else minor(n, rk, rest, be)))
            rec("18 contraction by e: Chow polynomial A_{r-1} + (ell-2) L_{r-1,1}", cb == add(A[r - 1], sc(ell - 2, L[(r - 1, 1)])), (name, e, kk))
for name, (n, rk) in simple_rank3(): check_core(name, n, rk)
rec("18 example: U(3,4): increments 3x and 4x + 4x^2; CH = 1 + 7x + x^2, aCH = 1 + 11x + 11x^2 + x^3",
    sub(chow_pair(*U(3, 4))[0], A[3]) == [0, 3] and sub(chow_pair(*U(3, 4))[1], G[3]) == [0, 4, 4]
    and chow_pair(*U(3, 4))[0] == [1, 7, 1] and chow_pair(*U(3, 4))[1] == [1, 11, 11, 1]
    and add(L[(3, 1)], L[(3, 2)], sc(Fr(3, 2), Tr(3))) == [0, 3] and sc(2, La[(3, 1)]) == [0, 4, 4])
# central-difference lemma on random inputs
for _ in range(3000):
    D = random.randint(2, 9); u = rand_su(D - 2, 4)
    half = [random.randint(0, 9) for _ in range(D // 2 + 1)]
    q_ = trim([half[min(i, D - i)] for i in range(D + 1)])
    p_ = sub(q_, mul(ONEMX2, u))
    if not nonneg(p_): continue
    th = lambda j: at1(q_) * (coef(u, j - 1) - coef(u, j))
    rec("18 central-difference lemma: p = q - (1-x)^2 u >= 0, q symmetric, u symmetric unimodal => p narrower than q",
        nar(p_, q_, D) and at1(p_) == at1(q_)
        and all(at1(q_) * coef(p_, j + 1) - at1(p_) * coef(q_, j + 1) == th(j + 1) - th(j) for j in range(D))
        and th(D) == 0 and all(th(j) >= 0 for j in range(D + 1) if 2 * j + 1 >= D))

# the deletion remark: tails are not monotone under deletion of a non-coloop point
cols = [(1, 2, 2, 2, 2), (0, 1, 0, 0, 2), (1, 1, 0, 2, 0), (0, 1, 1, 1, 2), (1, 1, 2, 1, 1), (1, 0, 0, 2, 0), (1, 1, 2, 2, 0), (0, 0, 1, 0, 2)]
M8 = linear(cols, 3); M7 = linear(cols[:5] + cols[6:], 3)
h8 = chow_pair(*M8)[0]; h7 = chow_pair(*M7)[0]
rec("12 remark (deletion): the two Chow polynomials", h8 == [1, 84, 279, 84, 1] and h7 == [1, 65, 217, 65, 1] and M7[1]((1 << 7) - 1) == 5)
rec("12 remark (deletion): tail fractions 170/449 > 132/349, both below 9/20",
    tail(h8, 4, 1) / at1(h8) == Fr(170, 449) and tail(h7, 4, 1) / at1(h7) == Fr(132, 349) and Fr(170, 449) > Fr(132, 349) and Fr(170, 449) < Fr(9, 20))
rec("12 remark (deletion): M is not narrower than M minus e, both satisfy the tail order, and e is not a coloop", (not nar(h8, h7, 4)) and nar(h8, A[5], 4) and nar(h7, A[5], 4))

# ---------------------------------------------------------------- report
bad = 0; tot = 0
for k in sorted(cnt):
    v = cnt[k]; tot += v[0]; bad += v[1]
    print("  %-118s %7d checks, failures %d" % (k, v[0], v[1]))
print("RMAX = %d, SEED = %d: %d statements, %d checks, %d failures" % (RMAX, SEED, len(cnt), tot, bad))
sys.exit(1 if bad else 0)
