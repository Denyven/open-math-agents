"""Exact minimum average valuation for long stationary prime-chain residue paths."""
import argparse
from fractions import Fraction
import json
from math import gcd
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("modulus",type=int)
parser.add_argument("--start",type=int,choices=(5,7),default=5)
args=parser.parse_args()
m=args.modulus
residues=[r for r in range(m) if gcd(r*(r+1),m)==1]
vertices={r:i for i,r in enumerate(residues)}
period=1
while pow(16,period,m)!=1:
    period+=1
edges=[]
for ri,r in enumerate(residues):
    for t in range(period):
        h=args.start+4*t
        successor=(r+1)*pow(pow(2,h,m),-1,m)%m
        if successor in vertices:
            edges.append((ri,vertices[successor],h))
n=len(vertices)
bound=10**9
dist=[[0]*n]
for step in range(n):
    prior=dist[-1]
    curr=[bound]*n
    for x,y,cost in edges:
        curr[y]=min(curr[y],prior[x]+cost)
    dist.append(curr)
rate=min(max(Fraction(dist[-1][v]-dist[k][v],n-k) for k in range(n) if dist[k][v]<bound) for v in range(n) if dist[-1][v]<bound)
num,den=rate.numerator,rate.denominator
potential=[0]*n
for step in range(n):
    changed=False
    for x,y,h in edges:
        new=potential[x]+num-den*h
        if potential[y]<new:
            potential[y]=new
            changed=True
    if not changed:
        break
assert all(num<=den*h+potential[y]-potential[x] for x,y,h in edges)
result=dict(modulus=m,start=args.start,num=num,den=den,period=period,maximum=max(potential),
            potential={str(r):potential[i] for i,r in enumerate(residues)})
folder=Path(__file__).resolve().parent
(folder/f"rate-{m}-{args.start}.json").write_text(json.dumps(result,indent=2)+"\n")
print(m,args.start,len(residues),len(edges),rate,max(potential),flush=True)
