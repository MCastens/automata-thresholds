from verify import *

def explicit(K):
 p=max(5,K*(K+1)+1)
 while not prime(p):p+=1
 return p,(1,(-K)%p),(2,(-K-1)%p)

def main():
 rows=[];rng=random.Random(1953)
 for K in range(1,31):
  p,s,t=explicit(K);L=lines(K,p);bad={s,t,add(p,s,e1),add(p,t,e2)}
  assert len(bad)==3 and all(outside(L,p,z) for z in bad)
  assert s[0]!=t[0] and t!=add(p,s,e1)
  # Direct determinant inequality over all period count vectors and forbidden points.
  det_checks=0
  for i in range(1,K):
   for j in range(1,K-i+1):
    for x,y in [(1,K),(2,K),(2,K+1)]:
     v=j*x+i*y
     assert i*j<v<p-i*j;det_checks+=1
  # Explicit exact merging word; before first hit of bad set, dynamics are pure translations.
  z=(0,0);q2=(1,p-1);w=[0]+[1]*(p-K+1)
  assert len(w)==p-K+2
  for a in w[:-1]:
   assert z not in bad;z=step(p,s,t,z,a);q2=step(p,s,t,q2,a)
  assert z==s and q2==t and step(p,s,t,z,1)==step(p,s,t,q2,1)
  assert min(x+y for x,y in bad)==p-K+1
  mu=exact_root(p,s,t) if p<=23 else None
  if mu is not None:assert mu==len(w)
  ww,ss=check_periods(K,p,s,t) if K<=8 else (0,0)
  replay=0
  for _ in range(5 if K<=8 else 0):
   x=(rng.randrange(p),rng.randrange(p));y=(rng.randrange(p),rng.randrange(p))
   if x==y:continue
   v,c=merge(p,s,t,x,y);assert apply(p,s,t,x,v)==apply(p,s,t,y,v);replay+=1
  rows.append(dict(K=K,p=p,n=p*p,determinant_checks=det_checks,period_words=ww,period_steps=ss,merger_length=len(w),exact_bfs=mu,actual_pair_replays=replay))
  print(rows[-1],flush=True);json.dump(rows,open("explicit_results.json","w"),indent=2)
 json.dump(rows,open('explicit_results.json','w'),indent=2)
if __name__=='__main__':main()
