"""Mixed derivatives on nested suffixes in the multivariate binomial basis."""
from functools import lru_cache
from math import comb, prod
from pathlib import Path
import json
import sys
import time


def compositions_below(n, limit):
    if n == 0:
        yield ()
        return
    for part in range(limit+1):
        for tail in compositions_below(n-1,limit-part):
            yield (part,*tail)


class Nilpotent:
    def __init__(self,m):
        self.m = m
        self.size = 1<<m
        self.mask = self.size-1
        self.one = (1,)+(0,)*(self.size-1)
        self.splits = []
        for mask in range(self.size):
            parts = [0]
            j = mask
            while j:
                parts.append(j)
                j = (j-1)&mask
            self.splits.append(tuple((i,mask^i) for i in parts))

    def mul(self,a,b):
        return tuple(sum(a[i]*b[j] for i,j in pairs) for pairs in self.splits)

    def power(self,base,exponent):
        result = self.one
        while exponent:
            if exponent&1:
                result = self.mul(result,base)
            exponent //= 2
            if exponent:
                base = self.mul(base,base)
        return result

    @lru_cache(None)
    def site_power(self, plateau, exp):
        active = (1<<plateau)-1
        falling = [prod(exp-j for j in range(i)) for i in range(self.m+1)]
        return tuple(falling[mask.bit_count()] if mask&~active == 0 else 0
                     for mask in range(self.size))

    def value(self,gaps):
        counts = list(gaps)
        counts[0] += 1
        counts[-1] += 1
        n = sum(counts)
        K = 2*n-2
        powers = [self.site_power(j,n) for j in range(self.m+1)]
        average = tuple(sum(c*row[k] for c,row in zip(counts,powers))//n
                        for k in range(self.size))
        assert all(sum(c*row[k] for c,row in zip(counts,powers))%n == 0
                   for k in range(self.size))
        left = self.power(average,K)[-1]
        twice_product = self.one
        for j,c in enumerate(counts):
            if c:
                twice_product = self.mul(twice_product,self.site_power(j,2*c))
        right = self.one
        for j,c in enumerate(counts):
            if not c:
                continue
            others = self.mul(twice_product,self.site_power(j,-2))
            own = self.site_power(j,K)
            right = self.mul(right,self.power(tuple(a+b for a,b in zip(own,others)),c))
        raw = (left*2**n-right[-1])*2**self.m
        assert raw%2**n == 0
        return raw//2**n


def audit(m):
    start = time.monotonic()
    D = 2*m
    calculator = Nilpotent(m)
    coeffs = {b:calculator.value(b) for b in compositions_below(m+1,D)}
    original = dict(coeffs)
    for axis in range(m+1):
        for fixed in compositions_below(m,D):
            keys = [(*fixed[:axis],i,*fixed[axis:]) for i in range(D-sum(fixed)+1)]
            column = [coeffs[key] for key in keys]
            for key in keys:
                coeffs[key] = column[0]
                column = [b-a for a,b in zip(column,column[1:])]
    terms = [(b,c) for b,c in coeffs.items() if c]
    neg = [(b,c) for b,c in terms if c<0]
    rebuilt = dict(coeffs)
    for axis in reversed(range(m+1)):
        for fixed in compositions_below(m,D):
            keys = [(*fixed[:axis],i,*fixed[axis:]) for i in range(D-sum(fixed)+1)]
            basis = [rebuilt[k] for k in keys]
            for i,key in enumerate(keys):
                rebuilt[key] = sum(comb(i,j)*basis[j] for j in range(i+1))
    assert rebuilt == original
    for trial in range(8):
        b = tuple((trial*7+(j+1)**2)%9 for j in range(m+1))
        expect = sum(c*prod(comb(x,i) for x,i in zip(b,k)) for k,c in terms
                     if all(i<=x for x,i in zip(b,k)))
        assert expect == calculator.value(b)
    result = dict(order=m,scale=2**m,degree_bound=D,
                  highest_observed_degree=max((sum(k) for k,c in terms),default=0),
                  interpolation_points=len(coeffs),nonzero_coefficients=len(terms),
                  negative_coefficients=len(neg),first_negative=neg[:4],
                  recomposed_grid=len(rebuilt),independent_points=8,
                  seconds=round(time.monotonic()-start,2))
    out = Path(__file__).resolve().parent / ("rank-mo-121687-newton-"+str(m)+".json")
    out.write_text(json.dumps(dict(result=result,terms=terms),separators=(",",":"))+"\n")
    print(json.dumps(result),flush=True)
    return result


if __name__ == "__main__":
    for arg in sys.argv[1:] or ["4"]:
        audit(int(arg))
