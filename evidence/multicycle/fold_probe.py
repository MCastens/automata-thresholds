from itertools import product, combinations
from collections import deque, Counter
import random,json,time

def analyze(A,period,stats):
    n=len(A[0]); l=len(period); N=n*l
    F=[((j+1)%l)*n+A[period[j]][x] for j in range(l) for x in range(n)]
    indeg=[0]*N
    for z in F: indeg[z]+=1
    Q=deque(i for i in range(N) if not indeg[i]); peeled=[]
    while Q:
        z=Q.popleft(); peeled.append(z); y=F[z]; indeg[y]-=1
        if not indeg[y]: Q.append(y)
    cyc=[-1]*N; cycles=[]
    for z in range(N):
        if indeg[z] and cyc[z]<0:
            c=[]; y=z
            while cyc[y]<0:
                cyc[y]=len(cycles); c.append(y); y=F[y]
            cycles.append(c)
    if len(cycles)<2:return
    # Strong connectivity
    for a in (A,):
        adj=[[] for _ in range(n)]
        for t in a:
            for x,y in enumerate(t):adj[y].append(x)
        for rev in (False,True):
            seen={0}; todo=[0]
            for x in todo:
                for y in (adj[x] if rev else [t[x] for t in a]):
                    if y not in seen:seen.add(y);todo.append(y)
            if len(seen)<n:return
    pairs=list(combinations(range(n),2)); idx={p:i for i,p in enumerate(pairs)}; m=len(pairs)
    rev=[[] for _ in range(m+1)]
    for i,(x,y) in enumerate(pairs):
        for a,t in enumerate(A):
            u,v=t[x],t[y]; j=m if u==v else idx[tuple(sorted((u,v)))];rev[j].append((i,a))
    def bfs(target):
        d=[-1]*(m+1); step=[None]*(m+1); todo=deque(target)
        for i in target:d[i]=0
        while todo:
            j=todo.popleft()
            for i,a in rev[j]:
                if d[i]<0:d[i]=d[j]+1;step[i]=(a,j);todo.append(i)
        return d,step
    dist,step=bfs([m]);
    if min(dist)<0:return
    stats['machines']+=1;stats['max_cycles']=max(stats['max_cycles'],len(cycles));
    R=[{x for x in range(n) if indeg[j*n+x]} for j in range(l)]; k=len(R[0]);h=n-k
    assert all(len(r)==k for r in R)
    depth=[0]*N
    for z in reversed(peeled):depth[z]=1+depth[F[z]]
    D=[max(depth[j*n+x] for x in range(n)) for j in range(l)]
    # terminal projection and its pair-distance independently of marked root
    folds=[]
    for j in range(l):
        im=[]
        for x in range(n):
            z=j*n+x
            for t in range(D[j]):z=F[z]
            im.append(z)
        targets=[i for i,(x,y) in enumerate(pairs) if im[x]==im[y]]+[m]
        fd,fs=bfs(targets)
        fmin=min(fd[idx[p]] for p in combinations(sorted(R[j]),2))
        assert fmin<=h+1,(A,period,j,fmin,h)
        folds.append((fd,fs));stats['fold_phase_checks']+=1
    def apply(x,w):
        for a in w:x=A[a][x]
        return x
    def suffix(i,steps):
        w=[]
        while steps[i] is not None:
            a,i=steps[i];w.append(a)
        return w
    for q in range(n):
        stats['roots']+=1
        mu=min(dist[idx[tuple(sorted((q,r)))]] for r in range(n) if r!=q)
        # shortest periodic transport to each reachable recurrent phase, retaining witnesses
        trans={}
        for j in range(l):
            z=j*n+q
            if cyc[z]<0:continue
            for t in range(len(cycles[cyc[z]])):
                if z not in trans or t<len(trans[z]):trans[z]=[period[(j+s)%l] for s in range(t)]
                z=F[z]
        if not trans:continue
        C=[{x for x in range(n) if j*n+x in trans} for j in range(l)]
        U=set(range(n))-set.union(*C); L=max(map(len,trans.values()))
        reachable={}
        for z,w in trans.items():
            j,x=divmod(z,n)
            for y in R[j]-{x}:
                i=idx[tuple(sorted((x,y)))]
                if i not in reachable or len(w)<len(reachable[i][0]):reachable[i]=(w,x,y)
        if not reachable:continue
        r=k-len(C[0]); f=min(min(folds[j][0][idx[p]] for p in combinations(sorted(R[j]),2) if set(p)&C[j]) for j in range(l))
        if r>=2:
            stats['multi_uncovered']+=1
            for key,bound in [('h+1',h+1),('h+r',h+r),('h+r+1',h+r+1),('h+choose(r,2)+1',h+r*(r-1)//2+1),('n-1',n-1)]:
                if f>bound:
                    stats[key]+=1
                    if stats[key]==1: print('counterexample',key,dict(A=A,q=q,h=h,r=r,f=f,period=period),flush=True)
            stats['max_excess_h+r+1']=max(stats['max_excess_h+r+1'],f-h-r-1)

def main():
    out={}; s=Counter()
    for a in product(range(4),repeat=4):
        for b in product(range(4),repeat=4):analyze((a,b),(0,1),s)
    out['exhaustive_n4_binary']=dict(s);print(out,flush=True)
    rng=random.Random(20261215)
    for l in (2,3,4):
        s=Counter()
        for j in range(12000):
            n=rng.choice([5,6,7,8,10,12,16,20,24,32]);A=[]
            for a in range(l):
                if j%3==0:t=[rng.randrange(n) for _ in range(n)]
                else:
                    t=list(range(n));rng.shuffle(t)
                    for _ in range(rng.randrange(1, max(2,n//(3 if j%3==1 else 8)+1))):t[rng.randrange(n)]=rng.randrange(n)
                A.append(t)
            analyze(A,tuple(range(l)),s)
        out[f'random_period_{l}']=dict(s);print(l,dict(s),flush=True)
    with open('fold_probe_results.json','w') as f:json.dump(out,f,indent=2)
if __name__=='__main__':main()
