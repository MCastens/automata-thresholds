from collections import deque
def machine(k,t,j):
 l=2*k+j;n=l+t
 a=[l+1]+[min(l,x+(-1)**x) for x in range(1,l+1)]+[2*k-1]+[min(n-1,l+x+(-1)**x) for x in range(2,t)]
 b=[2*k]+[min(l,x-(-1)**x) for x in range(1,l+1)]+[min(n-1,l+x-(-1)**x) for x in range(1,t)]
 return l,a,b
def exact(k,t,j,trace=False):
 l,a,b=machine(k,t,j);n=len(a)
 I=[ [ [x for x,u in enumerate(f) if u==y] for y in range(n)] for f in [a,b] ]
 Q=deque((x,x,0,()) for x in range(n));S=set()
 while Q:
  x,y,d,path=Q.popleft()
  if x==l or y==l:
   if x!=y:return path if trace else d-l-4*k+1
  for i,f in enumerate(I):
   for u in f[x]:
    for v in f[y]:
     p=tuple(sorted([u,v]))
     if u!=v and p not in S:
      S.add(p);Q.append((*p,d+1,path+((i,u if u<=l else l-u,v if v<=l else l-v),) if trace else ()))
if __name__=='__main__':
 counts=[0,0,0]
 for k in range(2,13):
  for t in range(2*k,2*k+14):
   for j in range(2*(t-k),4*(t-k)+9):
    e=0 if j<4*(t-k) else 1 if t==2*k else 2
    assert exact(k,t,j)==e,(k,t,j)
    counts[e]+=1
 print("K.4 grid:",counts,sum(counts),"passed")
