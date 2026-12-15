from itertools import product, combinations
from collections import deque
import json
A=((5,3,1,0,6,2,0),(0,4,2,5,1,3,1)); q=0; n=len(A[0]); F=lambda z: ((z//n+1)%2)*n+A[z//n][z%n]
def run(x,w):
 for a in w:x=A[a][x]
 return x
def cyc(z):
 seen={}; path=[]
 while z not in seen:seen[z]=len(path);path.append(z);z=F(z)
 return path[seen[z]:],seen[z]
cycles=sorted({tuple(sorted(cyc(z)[0])) for z in range(2*n)})
R=[sorted(z%n for c in cycles for z in c if z//n==i) for i in range(2)]
C=[sorted({z%n for j in range(2) for z in cyc(j*n+q)[0] if z//n==i}) for i in range(2)]
D=[max(cyc(i*n+x)[1] for x in range(n)) for i in range(2)]
assert all(cyc(i*n+q)[1]==0 for i in range(2))
assert all(len(R[i])==len(R[0]) and len(C[i])==len(C[0]) for i in range(2))
for x in range(n):
 seen={x}; todo=[x]
 for y in todo:
  for a in range(2):
   z=A[a][y]
   if z not in seen:seen.add(z);todo.append(z)
 assert len(seen)==n
# independent subset BFS finds reset word
full=frozenset(range(n)); todo=deque([(full,())]); seen={full}
while todo:
 S,w=todo.popleft()
 if len(S)==1:reset=w;break
 for a in range(2):
  T=frozenset(A[a][x] for x in S)
  if T not in seen:seen.add(T);todo.append((T,w+(a,)))
else:raise AssertionError('not synchronizing')
name=lambda w: ''.join('ab'[a] for a in w)
folds=[]
for i in range(2):
 tail=tuple((i+j)%2 for j in range(D[i])); pairs=[(x,y) for x,y in combinations(R[i],2) if x in C[i] or y in C[i]]
 counts=[];hits=[]
 for k in range(8):
  count=0
  for w in product(range(2),repeat=k):
   for x,y in pairs:
    if run(x,w+tail)==run(y,w+tail):count+=1;hits.append((name(w),x,y,run(x,w+tail)))
  counts.append(count)
  if count:break
 folds.append(dict(phase=i,tail=name(tail),tested_pairs=len(pairs),hit_counts=counts,shortest_hits=hits))
for k in range(30):
 hits=[(name(w),x,run(q,w)) for w in product(range(2),repeat=k) for x in range(n) if x!=q and run(q,w)==run(x,w)]
 if hits:break
out=dict(A=A,q=q,cycles=cycles,R=R,C=C,D=D,h=n-len(R[0]),r=len(R[0])-len(C[0]),reset=name(reset),folds=folds,mu=k,mergers=hits)
assert min(len(x['hit_counts'])-1 for x in folds)==6 and out['h']+out['r']==5
print(json.dumps(out,indent=2))
