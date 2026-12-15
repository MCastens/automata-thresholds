from probe import sharp,anchored
from collections import deque
import json

def run(A,w,x):
 for a in w:x=A[a][x]
 return x

def shortest_period(A,q):
 n=len(A[0]);identity=tuple(range(n));seen={identity};layer={identity:()};l=0
 while layer:
  l+=1;nxt={}
  for z,w in layer.items():
   for a,g in enumerate(A):
    y=tuple(g[x] for x in z)
    if y in seen:continue
    seen.add(y);v=w+(a,);x=q;vis={}
    while x not in vis:vis[x]=len(vis);x=y[x]
    d=vis[x]
    if d:return l,d,''.join('ab'[a] for a in v),len(seen)
    nxt[y]=v
  layer=nxt
 raise AssertionError('no transient word')

def gateway(A,m):
 e=int(m%2==0);g=(1-e,2*m);n=len(A[0]);checked=0
 def cls(x,y):
  x,y=sorted((x,y))
  if x==y:return 0
  if y<m and (x+y==1 or y-x==2):return 1
  if x<m<=y and x+y-m==m+e:return 2
  if x<m<=y and x+y-m==m+2+e:return 4
  return 3
 for x in range(n):
  for y in range(x+1,n):
   c=cls(x,y)
   if c==4:continue
   for a in A:
    u,v=a[x],a[y];d=cls(u,v);checked+=1
    assert d!=4
    if d==0:assert u==v==0
    if c==3 and d!=3:assert (x,y)==g and d==1
 return checked

def anchored_witness(A,m):
 q=m;ja=m-1 if m%2==0 else m;first=3*m-1-ja;second=ja-1;p=m-1-(ja-m+1)
 w=[i%2 for i in range(first)]+[(first-1+i)%2 for i in range(second)]
 assert run(A,w,q)==run(A,w,p)==0 and len(w)==3*m-2
 v=w+[i%2 for i in range(p)]
 assert run(A,v,q)==run(A,v,p)==p
 return p,len(v)

rows=[];checks=0
for m in range(5,51):
 A=sharp(m);n=len(A[0]);mu,alpha,p=anchored(A);witness,length=anchored_witness(A,m);expected=4*m-4+(m%2==0)
 assert mu[m]==3*m-2 and alpha[m]==length==expected
 assert all(mu[x]<=alpha[x]<=mu[x]+n-1 for x in range(n))
 checks+=gateway(A,m)
 row=dict(m=m,n=n,mu=mu[m],alpha=alpha[m],anchor=witness)
 if m<=18:row['shortest_transient_period']=shortest_period(A,m)
 rows.append(row)
 if m in [5,6,10,15,18,20,30,40,50]:print(row,flush=True)
print('gateway transitions',checks, 'roots',sum(r['n'] for r in rows),flush=True)
json.dump(dict(rows=rows,gateway_transitions=checks,roots=sum(r['n'] for r in rows)),open('results.json','w'),indent=2)
