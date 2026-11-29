"""Compare simple supports for each exact count in the 2-mod-3 class.

An unused simple anchor gets at most one donor. For an upper bound, permit
each residue class its own smallest possible donor, dropping the restriction
that two different classes cannot both use the same anchor. All comparisons
with the Euler product use integers.
"""
from itertools import combinations
from math import isqrt, prod
from pathlib import Path
import argparse
import json

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("anchors", type=int, nargs="?", default=10)
parser.add_argument("--one", type=int, help="number of anchors selected from the 1-mod-3 primes")
args = parser.parse_args()
if not 1 <= args.anchors <= 15:
    parser.error("choose one to fifteen anchors")
folder = Path(__file__).resolve().parent
limit = 5000
sieve = bytearray(b"\x01") * (limit+1)
sieve[:2] = b"\0\0"
for q in range(2,isqrt(limit)+1):
    if sieve[q]:
        sieve[q*q::q] = b"\0" * ((limit-q*q)//q+1)
primes = [p for p in range(5,limit) if sieve[p]]
if args.one is None:
    anchors = primes[:args.anchors]
    suffix = str(args.anchors)
else:
    if not 0 <= args.one <= args.anchors:
        parser.error("the number from the 1-mod-3 class must fit the anchor count")
    anchors = sorted([p for p in primes if p%3==1][:args.one]
                     +[p for p in primes if p%3==2][:args.anchors-args.one])
    suffix = f"{args.anchors}-one{args.one}"
tail = [p for p in primes if p not in anchors]
binary = {19,163,1459,17497,52489,87211,135433,139483,1220347,5419387,6049243,
          28934011,227862073,272010961}
assert all(pow(2,3**9,q)==q-1 for q in binary.intersection(anchors))
hits = {p: {q for q in anchors if (p+1)%q==0} for p in primes}
worst = {h: None for h in (1,2,3)}
feasible = {h: 0 for h in (1,2,3)}

for count in range(len(anchors)+1):
    for chosen in combinations(anchors,count):
        anchor_set = set(chosen)
        two_count = sum(p%3==2 for p in chosen)
        if two_count > 3:
            continue
        spent = {q: int(q in binary)+sum(q in hits[p] for p in chosen) for q in chosen}
        if any(c>1 for c in spent.values()):
            continue
        saturated = {q for q,c in spent.items() if c}
        free = anchor_set - saturated
        positions = {}
        ordinary = {1: [], 2: []}
        for p in tail:
            if hits[p] & saturated:
                continue
            relevant = free & hits[p]
            if relevant:
                # Assign a donor hitting several eligible anchors to the smallest.
                # Every simple anchor still has at most one actual donor, and
                # this deterministic assignment gives disjoint numeric slots.
                positions.setdefault((p%3,min(relevant)),p)
            else:
                ordinary[p%3].append(p)
        # A missing position is replaced by the sieve limit. For certificates
        # below that limit it cannot affect the prefix of eligible candidates.
        candidate = {r: sorted(ordinary[r]+[positions.get((r,q),limit) for q in free]) for r in (1,2)}
        for h in (1,2,3):
            if two_count > h:
                continue
            base = list(chosen)+candidate[2][:h-two_count]
            assert len(base)==len(chosen)+h-two_count and all(p<limit for p in base)
            num = 251182840351*prod(p*(p+1) for p in base)
            den = 229323571200*prod(p*p+1 for p in base)
            crossed = num>=2*den
            if crossed:
                row = dict(lower=len(base), chosen=chosen, class_two=base[len(chosen):],
                           base_sufficient=True)
            for i,p in enumerate([] if crossed else candidate[1],1):
                if p>=limit:
                    break
                before = num,den
                num *= p*(p+1)
                den *= p*p+1
                if num>=2*den:
                    row = dict(lower=len(base)+i,chosen=chosen,class_two=base[len(chosen):],
                               cut=p,previous_upper=before[0]/before[1])
                    crossed = True
                    break
            if not crossed:
                row = dict(lower=len(base)+sum(p<limit for p in candidate[1])+1,
                           chosen=chosen,truncated=True)
            feasible[h]+=1
            if worst[h] is None or row["lower"]<worst[h]["lower"]:
                worst[h]=row

result = dict(anchors=anchors,ceiling=limit,count=feasible,extremal=worst)
(folder/f"odd-mixed-anchors-{suffix}.json").write_text(json.dumps(result,indent=1)+"\n")
print(anchors,[(h,feasible[h],worst[h]["lower"]) for h in (1,2,3)])
