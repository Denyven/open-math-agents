"""Enumerate ordinary-prime states for the residual-23 branch of Erdős 1052.

Run with Python 3. The original terminal envelope is --depth 0. Use --depth 2
for the two-level prime-chain envelope proved in PrimeChainEnvelope.lean.
For the wider terminal windows add --factors 15,120,960,7680. This computes
a search tree; it is separate from kernel verification of its arithmetic.
The underlying terminal-price descent follows @drdedge's reduction #44080.
"""
import argparse
from functools import cache as remember
from fractions import Fraction as Q
from math import prod, ceil, isqrt
from functools import lru_cache
from collections import Counter
import json

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--depth", type=int, default=2)
parser.add_argument("--limit", type=int, default=6)
parser.add_argument("--factors", default="5,15,40")
args = parser.parse_args()
if args.depth < 0 or args.limit <= 0:
    parser.error("depth must be nonnegative and limit positive")
factors = tuple(int(factor) for factor in args.factors.split(","))
if not factors or min(factors) <= 0:
    parser.error("window factors must be positive")
SPECIAL = {31,61}
SMALL_DIVISORS = (3,5,7,11,13,17,19,23,29,31,37,41,43,47)

@remember
def excess(q, depth):
    if depth == 0:
        return Q(2, q-1)
    next_excess = Q(2, 2*args.limit*q-2)
    for j in range(1, args.limit):
        p = 2*j*q-1
        if any(1 < divisor < p and p % divisor == 0 for divisor in SMALL_DIVISORS):
            continue
        next_excess = max(next_excess, excess(p, depth-1))
    return (1+Q(1, q))*(1+next_excess)-1

@lru_cache(None)
def maybe_prime(p):
    if p < 2:
        return False
    for t in (2,3,5,7,11,13,17,19,23,29,31,37,41):
        if p % t == 0:
            return p == t
    if p < 1849:
        return True
    return all(pow(t,p,p) == t%p for t in (2,3,5,7,11))

def rows(b,c,X,H):
    out=[]
    for mask in range(1 << len(X)):
        v=prod(x for i,x in enumerate(X) if mask>>i&1)
        for j in range(c+2):
            q=2*v-1
            if b<q<=H and j and q%2097152 == 1 and maybe_prime(q):
                return None
            if j<=c:
                n=2*v
                k=1
                while n-1<=H:
                    if b<n-1 and maybe_prime(n-1):
                        out.append((n-1,k,j,mask))
                    n*=2
                    k+=1
            v*=3
    return sorted(out)

def minimal_prices(c,X,H,rows,z):
    base=Q(2,H-1)
    weights=[c]+[1]*len(X)
    unique={}
    for p,k,j,mask in rows:
        if p<z or (not j and not mask):
            continue
        coeff=(j,)+tuple(1 if mask>>i&1 else 0 for i in range(len(X)))
        rhs=excess(p,args.depth)-base*sum(coeff)
        if rhs>unique.get(coeff,Q(0)):
            unique[coeff]=rhs
    A=list(unique)
    n=len(A)
    d=len(weights)
    tab=[[Q(a[i]) for a in A]+[Q(int(i==j)) for j in range(d)]+[Q(w)] for i,w in enumerate(weights)]
    tab.append([-unique[a] for a in A]+[Q(0)]*(d+1))
    # Bland's rule on the dual packing program. Its slack prices are primal witnesses.
    basis=list(range(n,n+d))
    while True:
        col=next((j for j,a in enumerate(tab[-1][:-1]) if a<0),None)
        if col is None:
            break
        _,_,r=min((tab[i][-1]/row[col],basis[i],i) for i,row in enumerate(tab[:-1]) if row[col]>0)
        p=tab[r][col]
        tab[r]=[x/p for x in tab[r]]
        for i in range(d+1):
            if i!=r and tab[i][col]:
                f=tab[i][col]
                tab[i]=[a-f*b for a,b in zip(tab[i],tab[r])]
        basis[r]=col
    prices=[base+tab[-1][n+i] for i in range(d)]
    return prices

def max_e(z):
    for k in range(1,max(z.bit_length()+24,32)):
        q=2**k-1
        if q>=z and q not in SPECIAL and maybe_prime(q):
            return k
    return max(z.bit_length()+24,32)

def choose(b,c,D,X):
    K=3**(c+1)*prod(X)
    if D>=2*K:
        return ('full',)
    gap=1-Q(D,2*K)-Q(1,2**100)
    assert gap>0
    best=None
    for factor in factors:
        H=max(b,ceil(factor*(c+len(X)+2)/gap),2)
        table=rows(b,c,X,H)
        if table is None:
            continue
        zs=sorted({b+1,H+1}|{p+1 for p,k,j,m in table})
        def candidate(z):
            e=max_e(z)
            prices=minimal_prices(c,X,H,table,z)
            total=Q(1,max(2097153,min(H,6*z-1)))+Q(8,3*(2**e-2))+c*prices[0]+sum(prices[1:])
            if total>=gap:
                return None
            kids=[(p,k,j,m) for p,k,j,m in table if p<z and p not in SPECIAL]
            return (z,H,e,prices,kids)
        lo,hi=0,len(zs)-1
        if not candidate(zs[hi]):
            continue
        while lo<hi:
            mid=(lo+hi)//2
            if candidate(zs[mid]):
                hi=mid
            else:
                lo=mid+1
        v=candidate(zs[lo])
        if best is None or (len(v[4]),H)<(len(best[4]),best[1]):
            best=v
        if not best[4]:
            break
    if best is None:
        raise ArithmeticError(('no cutoff',b,c,D,X))
    return best

cache={}
def walk(b,c,D,X,depth=0):
    key=(b,c,D,X)
    if key in cache:
        return
    v=choose(b,c,D,X)
    if v==('full',):
        cache[key]={'depth':depth,'full':True}
        return
    z,H,e,prices,kids=v
    children=[]
    cache[key]={'depth':depth,'z':z,'H':H,'e':e,'prices':[str(x) for x in prices],'kids':children}
    for p,k,j,m in kids:
        X1=tuple(sorted([x for i,x in enumerate(X) if not(m>>i&1)]+[p]))
        child=(p,c-j,D*2**k,X1)
        children.append((k,j,m,child))
        walk(*child,depth+1)
if __name__ == "__main__":
    root = (23, 1, 1048576, (11,13,19,23))
    walk(*root)
    print("states", len(cache), "maximum depth", max(node["depth"] for node in cache.values()))
    print("first ordinary primes", [entry[-1][0] for entry in cache[root]["kids"]])
