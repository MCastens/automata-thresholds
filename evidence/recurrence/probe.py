from collections import deque

def anchored(A):
 n=len(A[0]);N=n*n;rev=[[] for _ in range(N)]
 for a in A:
  for x in range(n):
   for y in range(n):rev[a[x]*n+a[y]].append(x*n+y)
 def bfs(targets):
  d=[-1]*N;todo=list(targets)
  for i in todo:d[i]=0
  for i in todo:
   for j in rev[i]:
    if d[j]<0:d[j]=d[i]+1;todo.append(j)
  return d
 d=bfs([p*n+p for p in range(n)]);mu=[min(d[q*n+p] for p in range(n) if p!=q) for q in range(n)]
 alpha=[n*n]*n;anchors=[None]*n
 for p in range(n):
  ds=bfs([p*n+p]);
  for q in range(n):
   if q!=p and ds[q*n+p]>=0 and ds[q*n+p]<alpha[q]:alpha[q]=ds[q*n+p];anchors[q]=p
 return mu,alpha,anchors

def sharp(m):
 n=2*m+1;A=[list(range(n)) for _ in range(2)]
 for off,k in [(0,m),(m,m+1)]:
  for i in range(k-1):g=A[i%2];g[off+i],g[off+i+1]=off+i+1,off+i
 A[(m-1)%2][m-1]=m+(3 if m%2==0 else 2);A[m%2][-1]=0
 return A
if __name__=='__main__':
 for m in range(5,31):
  mu,alpha,p=anchored(sharp(m));print(2*m+1,mu[m],alpha[m],p[m],max(alpha),alpha.index(max(alpha)))
