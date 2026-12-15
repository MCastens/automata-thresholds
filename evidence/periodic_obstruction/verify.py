from math import isqrt
from itertools import product
from collections import deque
import json,random

def prime(p):return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def lines(K,p):
 L={}
 for i in range(K+1):
  for j in range(K+1-i):
   if not i+j:continue
   a,b=(1,(-i*pow(j,-1,p))%p) if j else (0,1)
   L.setdefault((a,b),set()).update((a*x+b*y)%p for x in range(i+1) for y in range(j+1))
 return L
def outside(L,p,z):
 x,y=z;return all((a*x+b*y)%p not in C for (a,b),C in L.items())
def add(p,x,y):return ((x[0]+y[0])%p,(x[1]+y[1])%p)
def sub(p,x,y):return ((x[0]-y[0])%p,(x[1]-y[1])%p)
e1=(1,0);e2=(0,1)
def choose(K):
 p=max(5,K+1)
 while True:
  if prime(p):
   L=lines(K,p);s=t=None
   for x in range(p):
    for y in range(p):
     z=x,y
     if not outside(L,p,z):continue
     if s is None and outside(L,p,add(p,z,e1)):s=z
     if s is not None and z[0]!=s[0] and z!=add(p,s,e1) and outside(L,p,add(p,z,e2)):
      t=z;break
    if t is not None:break
   if t is not None:return p,L,s,t
  p+=1

def step(p,s,t,z,a):
 if a==0:return add(p,z,e1)
 z1=add(p,z,e2)
 return add(p,z1,e1) if z==s else add(p,z1,e2) if z==t else z1
def apply(p,s,t,z,w):
 for a in w:z=step(p,s,t,z,a)
 return z
def transport(p,s,t,x,y,z):
 d=sub(p,z,x);k=next(k for k in range(p) if (x[0]+k)%p not in (s[0],t[0]) and (y[0]+k)%p not in (s[0],t[0]))
 return [0]*k+[1]*d[1]+[0]*((d[0]-k)%p)
def merge(p,s,t,x,y):
 w=[];cuts=0;blocked=sub(p,t,s);rev=sub(p,s,t)
 while x!=y:
  d=sub(p,y,x)
  if d[0] and d!=blocked:z=s;delta=e1
  else:
   assert d!=rev;z=t;delta=e2
  v=transport(p,s,t,x,y,z);xx,yy=apply(p,s,t,x,v),apply(p,s,t,y,v)
  assert xx==z and yy==add(p,z,d) and yy not in (s,t)
  x,y=step(p,s,t,xx,1),step(p,s,t,yy,1)
  assert sub(p,y,x)==sub(p,d,delta)
  w+=v+[1];cuts+=1;assert cuts<=2*p-1
 return w,cuts
def check_periods(K,p,s,t):
 bad={s,t,add(p,s,e1),add(p,t,e2)};checks=words=0
 for k in range(1,K+1):
  for w in product(range(2),repeat=k):
   z=(0,0)
   for _ in range(p):
    for a in w:
     assert z not in bad;z=step(p,s,t,z,a);checks+=1
   assert z==(0,0);words+=1
 return words,checks
def exact_root(p,s,t):
 n=p*p
 def idx(z):return z[0]*p+z[1]
 A=[[idx(step(p,s,t,(i//p,i%p),a)) for i in range(n)] for a in range(2)]
 seen=set(range(1,n));todo=deque((j,0) for j in seen)
 while todo:
  v,d=todo.popleft();x,y=divmod(v,n)
  for a in A:
   xx,yy=a[x],a[y]
   if xx==yy:return d+1
   z=xx*n+yy
   if z not in seen:seen.add(z);todo.append((z,d+1))
 raise AssertionError('no merge')
def main():
 rng=random.Random(20261215);rows=[]
 for K in range(1,10):
  p,L,s,t=choose(K);bad={s,t,add(p,s,e1),add(p,t,e2)}
  assert all(outside(L,p,z) for z in bad)
  ww,ss=check_periods(K,p,s,t);max_cuts=checks=0
  for i in range(p):
   for j in range(p):
    if not i+j:continue
    d=(i,j);blocked=sub(p,t,s);rev=sub(p,s,t);cuts=0
    while d!=(0,0):
     if d[0] and d!=blocked:d=sub(p,d,e1)
     else:assert d!=rev;d=sub(p,d,e2)
     cuts+=1;assert cuts<=2*p-1
    max_cuts=max(max_cuts,cuts);checks+=1
  replay=0
  for _ in range(50):
   x=(rng.randrange(p),rng.randrange(p));y=(rng.randrange(p),rng.randrange(p))
   if x==y:continue
   w,c=merge(p,s,t,x,y);assert apply(p,s,t,x,w)==apply(p,s,t,y,w);replay+=1
  w=transport(p,s,t,(0,0),e1,s)+[1];assert apply(p,s,t,(0,0),w)==apply(p,s,t,e1,w)
  mu=exact_root(p,s,t) if p<=23 else None
  row=dict(K=K,p=p,n=p*p,s=s,t=t,line_count=sum(map(len,L.values())),directions=len(L),literal_period_words=ww,literal_steps=ss,difference_checks=checks,max_cuts=max_cuts,actual_pair_word_replays=replay,root_merging_witness_length=len(w),exact_root_mu=mu)
  rows.append(row);print(row,flush=True);json.dump(rows,open('results.json','w'),indent=2)
if __name__=='__main__':main()
