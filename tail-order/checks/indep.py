"""Chow polynomials of a matroid computed from its lattice of flats.

ordinary:   Hbar_M(x) = sum over chains of flats  0 = F_0 < F_1 < ... < F_m  (m >= 0)
            of prod_i (x + ... + x^{rk F_i - rk F_{i-1} - 1})        (Feichtner-Yuzvinsky basis)
augmented:  H_M(x) = sum_F x^{rk F} Hbar_{M/F}(x)                     (Ferroni-Matherne-Stevens-Vecchi)
"""
import itertools, random, sys
from math import comb
from fractions import Fraction

def padd(p,q):
    n=max(len(p),len(q)); return [(p[i] if i<len(p) else 0)+(q[i] if i<len(q) else 0) for i in range(n)]
def pmul(p,q):
    r=[0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q): r[i+j]+=a*b
    return r
def trim(p):
    p=list(p)
    while len(p)>1 and p[-1]==0: p.pop()
    return p

class Matroid:
    def __init__(self,n,rank):
        self.n=n; self.rk=rank; full=(1<<n)-1; self.r=rank(full)
        fl={}
        for S in range(1<<n):
            r=rank(S); cl=S
            for e in range(n):
                if not S>>e&1 and rank(S|1<<e)==r: cl|=1<<e
            fl[cl]=r
        self.flats=sorted(fl.items(), key=lambda t:(t[1],t[0]))
        assert all(rank(1<<e)==1 for e in range(n)), "loop"
    def chow_from(self,F0):
        """Hbar of the interval [F0,E]"""
        r0=dict(self.flats)[F0]
        c={F0:[1]}; tot=[1]
        for F,r in self.flats:
            if F==F0 or r<=r0 or (F&F0)!=F0: continue
            acc=[0]
            for G,pg in c.items():
                if G!=F and (G&F)==G:
                    m=r-self._r[G]
                    if m>=2: acc=padd(acc,pmul(pg,[0]+[1]*(m-1)))
            c[F]=acc; tot=padd(tot,acc)
        return trim(tot)
    def chow(self):
        self._r=dict(self.flats); return self.chow_from(0)
    def aug(self):
        self._r=dict(self.flats); tot=[0]
        for F,r in self.flats:
            tot=padd(tot,[0]*r+self.chow_from(F))
        return trim(tot)

def tails(p,deg):
    p=list(p)+[0]*(deg+1-len(p)); a=[0]*(deg+1)
    for i,v in enumerate(p): a[abs(2*i-deg)]+=v
    for j in range(deg-1,-1,-1): a[j]+=a[j+1]
    return a
def tail_violations(P,B,deg):
    a=tails(P,deg); b=tails(B,deg)
    return [k for k in range(1,deg+1) if a[k]*b[0]>b[k]*a[0]]

def uniform(r,n): return Matroid(n,lambda S:min(bin(S).count("1"),r))
def paving(r,n,hyper):
    hm=[sum(1<<e for e in H) for H in hyper]
    # every (r-1)-subset must lie in exactly one hyperplane
    for T in itertools.combinations(range(n),r-1):
        t=sum(1<<e for e in T); assert sum(1 for h in hm if h&t==t)==1,(T,)
    def rank(S):
        k=bin(S).count("1")
        if k<=r-1: return k
        return r-1 if any(h&S==S for h in hm) else r
    return Matroid(n,rank), hyper
def paving_from_big(r,n,big):
    """hyperplanes: the given big sets (pairwise meeting in <= r-2 points) plus all uncovered (r-1)-sets"""
    hyper=[tuple(b) for b in big]
    for T in itertools.combinations(range(n),r-1):
        if not any(set(T)<=set(b) for b in big): hyper.append(T)
    return paving(r,n,hyper)
def linear(vectors,p):
    n=len(vectors)
    from functools import lru_cache
    @lru_cache(None)
    def rank(S):
        rows=[list(vectors[e]) for e in range(n) if S>>e&1]; rk=0; m=len(vectors[0])
        for col in range(m):
            piv=next((i for i in range(rk,len(rows)) if rows[i][col]%p),None)
            if piv is None: continue
            rows[rk],rows[piv]=rows[piv],rows[rk]; inv=pow(rows[rk][col],-1,p)
            rows[rk]=[x*inv%p for x in rows[rk]]
            for i in range(len(rows)):
                if i!=rk and rows[i][col]%p:
                    f=rows[i][col]; rows[i]=[(x-f*y)%p for x,y in zip(rows[i],rows[rk])]
            rk+=1
        return rk
    return Matroid(n,rank)
