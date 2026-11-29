"""Read coefficients directly from two large integers via Kronecker substitution."""
from itertools import combinations
from math import comb, prod
from pathlib import Path
import json
import sys


def sides(n, increments):
    x = []
    total = 0
    for y in increments:
        total += y
        x.append(total)
    k = 2*n-2
    left = (2**n)*sum(v**n for v in x)**k
    right = (n**k)*prod(v**k+prod(x[j] for j in range(n) if j != i)**2
                        for i,v in enumerate(x))
    return left, right


def audit(n, gaps):
    degree = n*(2*n-2)
    radix = degree+1
    mask = [int(i == 0 or i in gaps) for i in range(n)]
    left_unit, right_unit = sides(n, mask)
    width = max(1, (max(left_unit,right_unit).bit_length()+7)//8)
    y = [0]*n
    y[0] = 1
    for j,i in enumerate(gaps):
        y[i] = 1 << (8*width*radix**j)
    left, right = sides(n,y)
    length = (degree*radix**(len(gaps)-1)+1)*width
    encodings = [v.to_bytes(length,"little") for v in (left,right)]
    sums = [0,0]
    checked = zeros = 0
    for pos in range(length//width):
        exponent_sum = 0
        number = pos
        for _ in gaps:
            number,digit = divmod(number,radix)
            exponent_sum += digit
        assert number == 0
        a,b = (int.from_bytes(v[pos*width:(pos+1)*width],"little") for v in encodings)
        if exponent_sum>degree:
            assert a == b == 0
            continue
        assert a >= b, (n,gaps,pos,a-b)
        checked += 1
        zeros += int(a==b)
        sums[0] += a
        sums[1] += b
    assert checked == comb(degree+len(gaps),len(gaps))
    assert sums == [left_unit,right_unit]
    return checked,zeros


if __name__ == "__main__":
    limit = int(sys.argv[1]) if len(sys.argv)>1 else 8
    full = []
    for n in (3,4):
        covered,zero = audit(n,tuple(range(1,n)))
        full.append(dict(n=n,covered=covered,zero=zero))
    slices = []
    for n in range(3,limit+1):
        total = zero = 0
        for gaps in combinations(range(1,n),2):
            covered,empty = audit(n,gaps)
            total += covered
            zero += empty
        slices.append(dict(n=n,triples=comb(n-1,2),coefficient_checks=total,zero=zero))
    data = dict(exhaustive=full,three_increment_slices=slices)
    out = Path(__file__).resolve().parent / ("rank-mo-121687-literal-slices-"+str(limit)+".json")
    out.write_text(json.dumps(data,indent=2)+"\n")
    print(json.dumps(data))
