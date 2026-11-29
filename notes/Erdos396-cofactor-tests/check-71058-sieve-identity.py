"""Independent direct tests of the cofactor carry criterion and its large-prime model."""
from array import array
from itertools import product
from math import comb, exp, fsum, isqrt, log1p
from pathlib import Path
import json

work = Path(__file__).resolve().parent
cases = [(k,M,L,d) for k,M in [(1,6),(2,12),(3,30)] for L,d in [(3,2),(3,3),(3,4),(4,2),(4,3),(5,2)]]
top = max(max(M*2**(d*L),2**((d+1)*L)) for k,M,L,d in cases)
least = array("I",range(top+1))
for p in range(2,isqrt(top)+1):
    if least[p]==p:
        for n in range(p*p,top+1,p):
            if least[n]==n:
                least[n]=p
primes = [i for i in range(2,top+1) if least[i]==i]
def divisors(n):
    while 1<n:
        p=least[n]
        yield p
        while n%p==0:
            n//=p
def tests(n,p,i):
    # The endpoint and cofactor tests use separate quotient/remainder formulas.
    pw=p*p
    ordinary=False
    while pw<=2*n:
        if pw<=2*(n%pw):
            ordinary=True
            break
        pw*=p
    q=(n-i)//p
    w=p
    shifted=False
    while p*w<=2*(p*q+i):
        if p*w<=2*(p*(q%w)+i):
            shifted=True
            break
        w*=p
    assert ordinary==shifted,(n,p,i)
    if n<=160:
        assert ((p<=2*i) or ordinary)==(comb(2*n,n)%p==0),(n,p,i)
    return ordinary
rows=[]
for k,M,L,d in cases:
    T=2**(d*L)
    C=2**L
    B=2*k+2
    tested=0
    tail=full=loss=0
    for t in range(T):
        n=M*(t+1)-1
        bad=[]
        for i in range(k+1):
            for p in divisors(n-i):
                if B<p:
                    assert n%p==i
                    tested+=1
                    if not tests(n,p,i):
                        bad.append(p)
        high=all(p<=C for p in bad)
        tail+=high
        full+=not bad
        loss+=bool(bad) and high
    assert full+loss==tail
    ceiling=2**((d+1)*L)
    model=exp(fsum(log1p(-(k+1)/p) for p in primes if C<=p<ceiling))
    rows.append(dict(k=k,M=M,L=L,d=d,T=T,tested=tested,tail=tail,full=full,loss=loss,
                     model_approx=model,tail_to_model_approx=(tail/T)/model))
out=dict(cases=len(cases),starts=sum(r["T"] for r in rows),tested=sum(r["tested"] for r in rows),rows=rows)
path=work/"rank-71058-sieve-experiments.json"
path.write_text(json.dumps(out,indent=2)+"\n")
print(out["cases"],out["starts"],out["tested"],min(r["tail_to_model_approx"] for r in rows),max(r["tail_to_model_approx"] for r in rows))
