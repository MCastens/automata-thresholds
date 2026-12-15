from itertools import product,combinations
from collections import deque,Counter
import random,json

def distances(A):
 n=len(A[0]);pairs=list(combinations(range(n),2));idx={p:i for i,p in enumerate(pairs)};m=len(pairs); rev=[[] for _ in range(m+1)]
 for j,(x,y) in enumerate(pairs):
  for a in A:
   u,v=a[x],a[y]; rev[m if u==v else idx[tuple(sorted((u,v)))]].append(j)
 def bfs(targets):
  d=[-1]*(m+1);todo=list(targets)
  for j in todo:d[j]=0
  for j in todo:
   for i in rev[j]:
    if d[i]<0:d[i]=d[j]+1;todo.append(i)
  return d
 d=bfs([m]);
 if min(d)<0:return None
 for x in range(n):
  seen={x};todo=[x]
  for y in todo:
   for a in A:
    if a[y] not in seen:seen.add(a[y]);todo.append(a[y])
  if len(seen)<n:return None
 return pairs,idx,bfs,d,[min(d[idx[tuple(sorted((q,r)))]] for r in range(n) if q!=r) for q in range(n)]

def cert(A,period,pairs,idx,bfs):
 n=len(A[0]);ell=len(period);N=n*ell;F=[((i+1)%ell)*n+A[a][x] for i,a in enumerate(period) for x in range(n)]
 ind=[0]*N
 for z in F:ind[z]+=1
 peeled=[z for z in range(N) if not ind[z]]
 for z in peeled:
  y=F[z];ind[y]-=1
  if not ind[y]:peeled.append(y)
 cycles=[];cy=[-1]*N
 for z in range(N):
  if ind[z] and cy[z]<0:
   y=z;c=[]
   while cy[y]<0:cy[y]=len(cycles);c.append(y);y=F[y]
   cycles.append(c)
 depth=[0]*N
 for z in reversed(peeled):depth[z]=1+depth[F[z]]
 R=[{x for x in range(n) if ind[i*n+x]} for i in range(ell)];k=len(R[0]);h=n-k
 D=[max(depth[i*n+x] for x in range(n)) for i in range(ell)]
 fd=[]
 for i in range(ell):
  im=[]
  for x in range(n):
   z=i*n+x
   for _ in range(D[i]):z=F[z]
   im.append(z)
  fd.append(bfs([len(pairs)]+[j for j,(x,y) in enumerate(pairs) if im[x]==im[y]]))
 out=[]
 for q in range(n):
  dd=[depth[i*n+q] for i in range(ell) if depth[i*n+q]]
  if dd:out.append((min(dd),True,'transient'));continue
  trans={}
  for i in range(ell):
   z=i*n+q
   for t in range(len(cycles[cy[z]])):
    trans[z]=min(t,trans.get(z,t));z=F[z]
  C=[{x for x in range(n) if i*n+x in trans} for i in range(ell)];c=len(C[0]);r=k-c;L=max(trans.values())
  if k==1:out.append((min(D),True,"reset"));continue
  fs=[min(fd[i][idx[tuple(sorted((x,y)))]] for x in C[i] for y in R[i] if x!=y) for i in range(ell)]
  # f candidate generalized; conservative bound of prior theorem
  candidate=h+max(1,r)
  b=min(L+candidate+D[i] for i in range(ell) if fs[i]<=candidate) if min(fs)<=candidate else 10**9
  analytic=L+h+1+min(D) if r<=1 else 10**9
  out.append((min(b,analytic),r<=1,'coverage' if r<=1 else 'fold' if b<10**9 else 'fail'))
 return out

def analyze(A):
 z=distances(A)
 if z is None:return
 pairs,idx,bfs,d,mu=z;n=len(A[0]);periods=[(0,),(1,),(0,1),(0,0,1),(0,1,1)]
 P=[cert(A,p,pairs,idx,bfs) for p in periods]
 for t in range(3):
  upto=[2,3,5][t]
  for q in range(n):
   z=min(P[i][q][0] for i in range(upto));assert z>=mu[q] or z==10**9
 return mu,P

def main():
 rng=random.Random(61539);out={}
 for key,gen in [('exhaustive_n4',((a,b) for a in product(range(4),repeat=4) for b in product(range(4),repeat=4))),('random',None)]:
  def sample():
   for j in range(5000):
    n=rng.choice([6,8,10,12,16,20]);A=[]
    for _ in range(2):
     a=list(range(n));rng.shuffle(a)
     for _ in range(rng.randint(1,max(1,n//3))):a[rng.randrange(n)]=rng.randrange(n)
     A.append(a)
    yield A
  S=Counter();witness=None
  for A in (gen if gen is not None else sample()):
   z=analyze(A)
   if z is None:continue
   mu,P=z;n=len(mu);S['machines']+=1;S['roots']+=n
   for q in range(n):
    if mu[q]>=n: S['hard']+=1
    for k in (2,3,5):
     analytical=any(P[i][q][1] for i in range(k));candidate=min(P[i][q][0] for i in range(k))<10**9
     S[f'analytic_{k}']+=analytical;S[f'candidate_{k}']+=candidate
     if mu[q]>=n:S[f'hard_analytic_{k}']+=analytical;S[f'hard_candidate_{k}']+=candidate
     if k==5 and not candidate and witness is None:witness=dict(A=A,q=q,mu=mu[q])
  out[key]=dict(stats=S,first_failure=witness);print(key,out[key],flush=True)
 for A,q in [(((2,3,6,4,6,0,5),(1,0,5,5,4,3,6)),4),(((5,3,1,0,6,2,0),(0,4,2,5,1,3,1)),0)]:
  mu,P=analyze(A);print('witness',q,mu[q],[p[q] for p in P],flush=True)
 with open('adaptive_results.json','w') as f:json.dump(out,f,indent=2)
if __name__=='__main__':main()
