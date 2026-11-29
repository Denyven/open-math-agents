"""Exact small-prefix counts for the simple large-prime cofactor test.

For each offset u, sieve the progression M(t+1)-u. Kummer's carry count is
evaluated on the cofactor after a single p is removed; removing p from a
multiple shifts all base-p digits by one place. Verify a deterministic sample
using trial division and valuations at the original binomial endpoint.
"""
from math import comb, factorial, gcd, isqrt, lcm, prod
from pathlib import Path
import json
import sys

def primes_to(limit):
    sieve = bytearray([1]) * (limit+1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(limit)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit-p*p)//p+1)
    return [i for i in range(2, limit+1) if sieve[i]]

def carries(n, p):
    total = 0
    twice = 2*n
    while twice:
        n //= p
        twice //= p
        total += twice-2*n
    return total

def v_at(n, p):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v

def calculate(s, count):
    endpoint = 2*s
    M = lcm(factorial(s), lcm(*range(1, s+1))*prod(primes_to(endpoint)))
    limit = isqrt(M*count)
    primes = primes_to(max(limit, endpoint))
    coprime = [(p, pow(M, -1, p)) for p in primes if p <= limit and gcd(M, p)==1]
    one, full = [bytearray([1])*count for _ in range(2)]
    for u in range(1,s+1):
        vals = [M*(t+1)-u for t in range(count)]
        residual = vals.copy()
        # Every screened-out small prime divides M; its valuation at this
        # offset is exactly its valuation in u.
        for p in primes:
            if p>endpoint: break
            exponent = v_at(u, p)
            if exponent:
                power=p**exponent
                assert M% (p*power)==0
                residual = [m//power for m in residual]
        def charge(t,p,v):
            if not one[t]: return
            value = carries(vals[t]//p,p)
            if value<v:
                full[t]=0
                if v==1: one[t]=0
        for p, inv in coprime:
            for t in range((u*inv-1)%p, count, p):
                if not one[t]: continue
                q = residual[t]//p
                assert q*p==residual[t]
                v=1
                while q%p==0:
                    q//=p
                    v+=1
                residual[t]=q
                charge(t,p,v)
        for t, p in enumerate(residual):
            if one[t] and p>1:
                charge(t,p,1)
    def trial(t):
        n=M*(t+1)-1
        good, complete=True,True
        for i in range(s):
            m=n-i
            q=m
            for p in primes:
                if p*p>q: break
                if q%p: continue
                v=v_at(q,p)
                q//=p**v
                if p>endpoint:
                    if v==1 and carries(m//p,p)==0: good=False
                    if carries(n,p)<v: complete=False
            if q>endpoint:
                if carries(m//q,q)==0: good=False
                if carries(n,q)==0: complete=False
        return good,complete
    sample=set(range(min(50,count)))|set(range(0,count,max(1,count//41)))
    sample.update(i for i in range(count) if full[i] or one[i] and i<500)
    if len(sample)>190:
        sample={*sorted(sample)[:95],*sorted(sample)[-95:]}
    for t in sample:
        assert trial(t)==(bool(one[t]),bool(full[t])),(s,t,trial(t),one[t],full[t])
    assert all(a>=b for a,b in zip(one,full))
    first = next((i for i,ok in enumerate(full) if ok),None)
    return {'s':s,'M':M,'tested':count,'simple_cofactor_pass':sum(one),'full_window_pass':sum(full),
            'first_full_n':None if first is None else M*(first+1)-1,'trial_checked':len(sample)}

if __name__=='__main__':
    for n in range(1,65):
        for p in primes_to(2*n):
            assert carries(n,p)==v_at(comb(2*n,n),p)
    count=int(sys.argv[1]) if len(sys.argv)>1 else 20000
    lengths=[int(x) for x in sys.argv[2:]] or list(range(1,8))
    data=[]
    for s in lengths:
        row=calculate(s,count)
        data.append(row)
        print(json.dumps(row),flush=True)
    output=Path(__file__).resolve().parent/('rank-cofactor-window-counts-'+str(count)+'.json')
    output.write_text(json.dumps(data,indent=2)+'\n')
