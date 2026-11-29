"""Recover a shortest tight residue cycle for the dual 11/2 average bound."""
from collections import deque
import json
from pathlib import Path

folder=Path(__file__).resolve().parent
table=json.loads((folder/"rate-403-5.json").read_text())
weights={int(k):v for k,v in table["potential"].items()}
edges={x:[] for x in weights}
for x in weights:
    for h in (5,9,13,17):
        y=((x+1)*pow(pow(2,h,403),-1,403))%403
        if y in weights and 2*h+weights[y]-weights[x]==11:
            edges[x].append((y,h))
cycles=[]
for root in weights:
    queue=deque([(root,[])])
    visited={root}
    while queue:
        v,path=queue.popleft()
        for y,h in edges[v]:
            extended=path+[(v,h)]
            if y==root:
                cycles.append(extended)
                queue.clear()
                break
            if y not in visited:
                visited.add(y)
                queue.append((y,extended))
best=min(cycles,key=lambda path:(len(path),path))
assert 2*sum(h for _,h in best)==11*len(best)
for i,(x,h) in enumerate(best):
    y=best[(i+1)%len(best)][0]
    assert (1+x-pow(2,h,403)*y)%403==0
result={"cycle":best,"length":len(best),"total":sum(h for _,h in best)}
(folder/"sharp-cycle.json").write_text(json.dumps(result,indent=2)+"\n")
print(result)
