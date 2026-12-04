"""Evidence for the tail order outside the four classes where it is proved.
Python 3, standard library only; run from inside this directory (uses indep.py).
    usage: python3 run2.py SEED COUNT        (the quoted count is: run2.py 1 1500)

Tests thirteen named matroids (two of them on 11 points) and COUNT random draws of matroids
representable over GF(2), GF(3), GF(5), of ranks 3 to 6 on at most 10 points (draws of smaller
rank are skipped).  Some entries belong to the classes where the tail order is proved.  For each matroid
both polynomials (Chow and augmented Chow) are computed from the lattice of flats and every
central tail is compared with that of the Boolean matroid of the same rank, which is computed in
the same way.  This is evidence, not a proof; the sample is not a list up to isomorphism.
"""
import itertools, random, sys
from functools import lru_cache
from indep import *
random.seed(int(sys.argv[1]))
@lru_cache(None)
def _boolean(r,aug):
    B=uniform(r,r); return tuple(B.aug() if aug else B.chow())
def boolean(r,aug): return list(_boolean(r,aug))
def test(name,M,stats,show=False):
    r=M.r
    for aug,P in ((0,M.chow()),(1,M.aug())):
        deg=r-1+aug; v=tail_violations(P,boolean(r,aug),deg)
        stats[0]+=1
        if v:
            stats[1]+=1; print("TAIL ORDER FAILS:",name,"aug" if aug else "ord","k=",v,"H=",P,"Boolean=",boolean(r,aug))
        elif show: print(f"  {name:40s} {'aug' if aug else 'ord'} holds  H={P}")
def is_paving(M):
    return all(M.rk(sum(1<<e for e in T))==M.r-1 for T in itertools.combinations(range(M.n),M.r-1))
stats=[0,0]; nonpav=0
# named non-paving examples
def dsum(parts):   # parts: list of (r_i,n_i) uniform summands
    offs=[]; o=0
    for r,n in parts: offs.append((o,r,n)); o+=n
    def rank(S): return sum(min(bin((S>>o)&((1<<n)-1)).count("1"),r) for o,r,n in offs)
    return Matroid(o,rank)
named=[("U23+U23",dsum([(2,3),(2,3)])),("U11+U35",dsum([(1,1),(3,5)])),("U24+U24",dsum([(2,4),(2,4)])),
       ("U12+U12+U12 (parallel pairs)",dsum([(1,2),(1,2),(1,2)])),("U23+U23+U23",dsum([(2,3),(2,3),(2,3)])),
       ("U25+U35",dsum([(2,5),(3,5)])),("U11+U11+U48",dsum([(1,1),(1,1),(4,8)])),("U34+U34 (two circuits)",dsum([(3,4),(3,4)]))]
# graphic K5, K_{3,3}
def graphic(nv,edges):
    vecs=[]
    for a,b in edges:
        v=[0]*nv; v[a]=1; v[b]=1; vecs.append(tuple(v))
    return linear(vecs,2)
named.append(("M(K5)",graphic(5,list(itertools.combinations(range(5),2)))))
named.append(("M(K33)",graphic(6,[(i,3+j) for i in range(3) for j in range(3)])))
named.append(("M(wheel W5)",graphic(6,[(0,i) for i in range(1,6)]+[(i,i%5+1) for i in range(1,6)])))
# projective geometries
named.append(("PG(3,2)... rank 4 over GF(2), all 15 points restricted to 11",linear([tuple((x>>i)&1 for i in range(4)) for x in range(1,12)],2)))
named.append(("PG(2,3) (13 points) restricted to 11",linear([v for v in itertools.product(range(3),repeat=3) if any(v) and next(x for x in v if x)==1][:11],3)))
for name,M in named:
    if not is_paving(M): nonpav+=1
    test(name+("" if is_paving(M) else "  [not paving]"),M,stats,show=True)
# random linear matroids
T=int(sys.argv[2])
for t in range(T):
    p=random.choice((2,2,3,5)); r=random.choice((3,4,4,5,5,6)); n=random.randint(r+1,10)
    pts=[v for v in itertools.product(range(p),repeat=r) if any(v) and next(x for x in v if x)==1]
    if len(pts)<n: continue
    vecs=random.sample(pts,n)
    M=linear(vecs,p)
    if M.r!=r: continue
    if not is_paving(M): nonpav+=1
    test(f"random GF({p}) r={r} n={n} #{t}",M,stats)
print(f"matroids x variants tested: {stats[0]}, failures: {stats[1]}, non-paving matroids among them: {nonpav}")
