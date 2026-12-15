from itertools import product
from collections import Counter
from random import Random
import json

def analyze(A):
 n=len(A[0]);N=n*n;rev=[[] for _ in range(N)]
 for a in A:
  for x in range(n):
   for y in range(n):rev[a[x]*n+a[y]].append(x*n+y)
 d=[-1]*N;todo=[p*n+p for p in range(n)]
 for p in todo:d[p]=0
 for p in todo:
  for j in rev[p]:
   if d[j]<0:d[j]=d[p]+1;todo.append(j)
 if min(d)<0:return None
 for q in range(n):
  seen={q};todo=[q]
  for x in todo:
   for a in A:
    if a[x] not in seen:seen.add(a[x]);todo.append(a[x])
  if len(seen)!=n:return None
 mu=[min(d[q*n+p] for p in range(n) if p!=q) for q in range(n)];B=[x+n-1 for x in mu];W=[None]*n
 # Bound from the earlier proof; only strict improvements and exact upper-bound witnesses need inspection.
 layer={tuple(range(n)):()};seen=set(layer);l=0
 while layer and l<max(B):
  l+=1;nxt={}
  for t,w in layer.items():
   for a,g in enumerate(A):
    z=tuple(g[x] for x in t)
    if z in seen:continue
    seen.add(z);v=w+(a,)
    for q in range(n):
     if B[q]==mu[q] or l>B[q]:continue
     x=q;vis={}
     while x not in vis:vis[x]=len(vis);x=z[x]
     dep=vis[x]
     if dep and l*dep<=B[q]:B[q]=l*dep;W[q]=(''.join('ab'[a] for a in v),dep)
    nxt[z]=v
  layer=nxt
 assert all(w is not None for w in W)
 return mu,B,W

def main():
 stats={};rng=Random(121517);witness=None
 for label,gen in [('exhaustive4',((a,b) for a in product(range(4),repeat=4) for b in product(range(4),repeat=4))),('nearperm',None)]:
  def sample():
   for _ in range(3000):
    n=rng.choice([5,6,7,8,9]);A=[]
    for i in range(2):
     a=list(range(n));rng.shuffle(a)
     for _ in range(rng.randint(1,2)):a[rng.randrange(n)]=rng.randrange(n)
     A.append(a)
    yield A
  count=Counter();maximum=-1;ex=None
  for A in gen if gen is not None else sample():
   z=analyze(A)
   if z is None:continue
   mu,B,W=z;count['machines']+=1
   for q,(u,b) in enumerate(zip(mu,B)):
    count['roots']+=1;count['gap_'+str(b-u)]+=1
    if b-u>maximum:maximum=b-u;ex=dict(A=A,q=q,mu=u,B=b,W=W[q])
  stats[label]=dict(count=count,maximum=maximum,witness=ex);print(label,stats[label],flush=True)
 json.dump(stats,open('gap_results.json','w'),indent=2)
if __name__=='__main__':main()
