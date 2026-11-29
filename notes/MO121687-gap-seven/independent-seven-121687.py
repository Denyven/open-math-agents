"""Verify labelled seventh derivatives using only univariate truncated polynomials."""
from hashlib import sha256
from math import comb, prod
from pathlib import Path
from random import Random
import gzip
import json
import sys

M = 7
ONE = (1,) + (0,) * M


def product(a, b):
    return tuple(sum(a[i] * b[k-i] for i in range(k+1)) for k in range(M+1))


def power(a, n):
    answer = ONE
    while n:
        if n & 1:
            answer = product(answer, a)
        n //= 2
        if n:
            a = product(a, a)
    return answer


def site(slope, exponent):
    return tuple(comb(exponent, d) * slope ** d if d <= exponent else 0 for d in range(M+1))


def direct(gaps):
    counts = list(gaps)
    counts[0] += 1
    counts[-1] += 1
    n = sum(counts)
    K = 2*n-2
    common = 2**n * n**K
    mixed = 0
    for mask in range(1<<M):
        slopes = tuple((mask & ((1<<j)-1)).bit_count() for j in range(M+1))
        sites = [site(s, n) for s in slopes]
        raw_sum = tuple(sum(c * a[d] for c, a in zip(counts, sites)) for d in range(M+1))
        left = power(raw_sum, K)[M]
        right = ONE
        for j, count in enumerate(counts):
            if count == 0:
                continue
            others = ONE
            for i, c in enumerate(counts):
                others = product(others, site(slopes[i], 2*(c-int(i==j))))
            own = site(slopes[j], K)
            right = product(right, power(tuple(x+y for x,y in zip(own,others)),count))
        sign = (-1)**(M-mask.bit_count())
        mixed += sign * (left * 2**n - right[M] * n**K)
    result, remainder = divmod(mixed*2**M, common)
    assert remainder == 0
    return result


def check(terms):
    assert len(terms) == 167622
    keys = [tuple(k) for k,_ in terms]
    assert len(keys) == len(set(keys))
    assert all(len(k) == M+1 and min(k) >= 0 for k in keys)
    assert max(map(sum,keys)) == 13 and min(c for _,c in terms) == 7956480
    rng = Random(121687)
    points = [(0,)*8, (2,0,1,0,0,5,0,9)] + [tuple(rng.randrange(11) for _ in range(8)) for _ in range(6)]
    rows = []
    for point in points:
        tables = [[comb(b, i) if i <= b else 0 for i in range(15)] for b in point]
        recovered = sum(c * prod(table[i] for table,i in zip(tables,k)) for k,c in terms)
        expected = direct(point)
        assert expected == recovered
        rows.append(dict(gaps=point, scaled_mixed_derivative=str(expected)))
    return rows


if __name__ == "__main__":
    source = Path(sys.argv[1])
    if source.suffix == ".gz":
        terms = json.loads(gzip.decompress(source.read_bytes()))
    else:
        terms = json.loads(source.read_bytes())["terms"]
    payload = json.dumps(terms,separators=(",",":")).encode()
    print(json.dumps(dict(sha256=sha256(payload).hexdigest(),independent_evaluations=check(terms)),indent=2))
