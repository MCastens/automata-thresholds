from probe import sharp
from gap import analyze
from itertools import product
import json

def depth(t,q):
 x=q;seen={}
 while x not in seen:seen[x]=len(seen);x=t[x]
 return seen[x],list(seen)[seen[x]:]
def wordmap(A,w):
 t=list(range(len(A[0])))
 for a in w:t=[A[a][x] for x in t]
 return t

def shortest_power(A,q):
 n=len(A[0]);seen={tuple(range(n))};layer={tuple(range(n)):()};l=0
 while layer:
  l+=1;nxt={};best=None
  for t,w in layer.items():
   for a,g in enumerate(A):
    z=tuple(g[x] for x in t)
    if z in seen:continue
    seen.add(z);v=w+(a,);x=q;P=set(range(n))-{q}
    for d in range(1,n+1):
     x=z[x];P={z[y] for y in P}
     if x in P:
      if best is None or d<best[0]:best=(d,''.join('ab'[a] for a in v))
      break
    nxt[z]=v
  if best is not None:return l,best,len(seen)
  layer=nxt
 raise AssertionError('no periodic merger')

rows=[];periods=[];sharp_rows=[];words=0
for n in range(3,51):
 A=([max(0,x-1) for x in range(n)],[n-1]+[0]*(n-1));mu,B,W=analyze(A)
 assert mu[0]==1 and B[0]==n
 t=wordmap(A,[0,1]+[0]*(n-2));assert t[0]==t[1]==1 and depth(t,0)[0]==1
 if n<=12:
  for l in range(1,n):
   for w in product(range(2),repeat=l):
    assert depth(wordmap(A,w),0)[0]==0;words+=1
 rows.append(dict(n=n,mu=mu[0],B=B[0],witness=W[0]))
for m in range(5,151):
 A=sharp(m);ja=m-1 if m%2==0 else m;first=3*m-1-ja;second=ja-1
 w=[i%2 for i in range(first)]+[(first-1+i)%2 for i in range(second)]
 t=wordmap(A,w);d,C=depth(t,m);assert d==1 and len(w)==3*m-2
 expected=[0,m+2] if m%2 else [0]+[v for j in range(1,m-1,2) for v in (m+j,j)]+[2*m-1,m+2]
 assert C==expected,(m,C,expected)
 sharp_rows.append(dict(m=m,n=2*m+1,period_cost=len(w),cycle_length=len(C)))
 if m<=20:
  l,b,s=shortest_power(A,m);assert l==(m+2 if m%2 else m+1) and b[0]==3
  periods.append(dict(m=m,n=2*m+1,min_period=l,min_depth_at_length=b[0],word=b[1],transformations_seen=s))
print('gap family sizes',len(rows),'short-word literal replays',words,'sharp cycle replays',len(sharp_rows),'exact shortest power period sizes',len(periods))
json.dump(dict(gap_family=rows,short_word_replays=words,sharp_cycle_replays=sharp_rows,shortest_power_period=periods),open('extra_results.json','w'),indent=2)
