"""Independently verify primality, both factorizations, and every claimed binomial valuation."""
from math import isqrt, prod
from pathlib import Path
import json

data=json.loads(Path(__file__).with_name("paired-nontrivial-witness.json").read_text())
assert data["start"]==70020105129170771310930243
assert [e["endpoint"] for e in data["endpoints"]]==[data["start"],data["start"]+9]
all_primes={p for endpoint in data["endpoints"] for p,_,_ in endpoint["rows"]}
limit=isqrt(max(all_primes))
is_prime=bytearray([1])*(limit+1)
is_prime[:2]=bytes(2)
for p in range(2,isqrt(limit)+1):
    if is_prime[p]:
        is_prime[p*p::p]=bytes((limit-p*p)//p+1)
trial_primes=[i for i in range(2,limit+1) if is_prime[i]]
for p in all_primes:
    assert p>=2
    for q in trial_primes:
        if q*q>p:
            break
        assert p%q!=0,p

for item in data["endpoints"]:
    endpoint=item["endpoint"]
    rows=item["rows"]
    assert len({p for p,_,_ in rows})==len(rows)
    assert prod(p**a for p,a,_ in rows)==prod(range(endpoint-8,endpoint+1))
    for p,need,supplied in rows:
        level=p
        actual=0
        while level<=2*endpoint:
            actual+=(2*endpoint)//level-2*(endpoint//level)
            level*=p
        assert actual==supplied and actual>=need>0,(endpoint,p)
    print(endpoint,len(rows),"prime valuations verified")
