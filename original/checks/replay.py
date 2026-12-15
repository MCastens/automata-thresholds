#!/usr/bin/env python3
"""Independent replay of constructive certificates on original transition tables."""
from math import gcd
from random import Random
from collections import deque
import sys

def build(m,j):
    M=[2*x for x in m]; e=[0,j[0]%2]; B=[0,m[0]];n=sum(m); f=[list(range(n)) for _ in range(2)]
    def state(i,r):return B[i]+(m[i]-1-r if r<m[i] else r-m[i])
    def letter(i,r):return (1^e[i])^(r%2)
    for i in range(2):
        first=e[i]^((m[i]-1)%2)
        for x in range(m[i]-1):
            g=f[first^(x%2)];g[B[i]+x],g[B[i]+x+1]=B[i]+x+1,B[i]+x
        f[e[i]][B[i]+m[i]-1]=state(1-i,j[1-i])
    return f,state,letter

def candidates(m,j,i,x):
    M=[2*v for v in m]; S=[M[k]-j[k] for k in range(2)]; P=sum(S); B=[0,S[0]]; delta=j[0]-j[1]
    def h(k,z):return (B[k]+z-j[k])%P
    def cycle(hh):
        hh%=P;k=int(hh>=S[0]);return k,j[k]+hh-B[k]
    for z in [m[i]-1-x,m[i]+x]:
        root=(i,z);hh=h(i,z)
        if z<j[i]:
            dep=j[i]-z;partner=(i,z+P) if dep>=P else cycle(hh)
            yield root,partner,[dep],"alternating transient"
            continue
        for k in range(2):
            dep=(B[k]-hh)%P or P
            if dep<=j[k]:yield root,(k,j[k]-dep),[dep],"alternating cycle"
        if not (0<delta<P and max(j)<P):continue
        H1=max(0,S[0]-delta);H2=H1+delta;d=j[0]-S[0]+1+H1
        for H,G in [(H1,H2),(H2,H1)]:
            t=(H-hh)%P
            yield root,cycle(G-t),[t,d],"one reflection"
        if i==1 and j[0]+delta<M[0]:
            t=M[1]-z
            yield root,cycle(delta-t),[t,j[0]+1,j[1]+1],"two reflections"

def word(letter,root,blocks):
    a=letter(*root);w=[]
    for k,t in enumerate(blocks):
        if k:a^=1
        for _ in range(t):w.append(a);a^=1
    return w

def exact(f):
    n=len(f[0]);rev=[[] for _ in range(n*n)];d=[-1]*(n*n);todo=deque()
    for x in range(n):
        d[x*n+x]=0;todo.append(x*n+x)
        for y in range(x+1,n):
            for g in f:
                u,v=sorted((g[x],g[y]));rev[u*n+v].append(x*n+y)
    while todo:
        p=todo.popleft()
        for x in rev[p]:
            if d[x]<0:d[x]=d[p]+1;todo.append(x)
    sync=all(d[x*n+y]>=0 for x in range(n) for y in range(x+1,n))
    return sync,[min((d[min(x,y)*n+max(x,y)] for y in range(n) if x!=y and d[min(x,y)*n+max(x,y)]>=0),default=-1) for x in range(n)]

def check(m,j,roots=None,exact_check=False):
    assert j[0]>=j[1] and j[0]%2==j[1]%2
    n=sum(m);lim=3*n//2-3;f,state,letter=build(m,j);P=2*n-sum(j);sync=gcd(P,j[0]-j[1])==2
    if exact_check:
        actual,mu=exact(f);assert actual==sync
    if not sync:return 0,0,0,0
    checks=two=essential=0;largest=0
    for i,x in (roots if roots is not None else [(i,x) for i in range(2) for x in range(m[i])]):
        cand=sorted(candidates(m,j,i,x),key=lambda c:sum(c[2]));assert cand,(m,j,i,x)
        root,p,blocks,kind=cand[0];w=word(letter,root,blocks);q=state(*root);v=state(*p);assert q!=v and letter(*root)==letter(*p)
        assert len(w)<=lim,(m,j,i,x,blocks,lim)
        if exact_check: assert 0<mu[q]<=len(w)
        for a in w:q,v=f[a][q],f[a][v]
        assert q==v,(m,j,i,x,blocks)
        checks+=1;two+=kind=="two reflections";essential+=all(sum(c[2])>lim for c in cand if c[3]!="two reflections");largest=max(largest,len(w))
    return checks,two,essential,largest

def main():
    maxn=int(sys.argv[1]) if len(sys.argv)>1 else 24
    print('n,parameter_tuples,synchronizing,root_checks,two_reflection_selected,two_reflection_needed_among_candidates,largest_constructed',flush=True)
    for n in range(10,maxn+1):
        cnt=sync=checks=two=essential=mx=0
        for a in range(1,n):
            m=[a,n-a]
            for ja in range(2*a):
                for jb in range(ja%2,min(ja+1,2*m[1]),2):
                    j=[ja,jb];cnt+=1
                    x,t,e,z=check(m,j,exact_check=n<=12);sync+=bool(x);checks+=x;two+=t;essential+=e;mx=max(mx,z)
        print(n,cnt,sync,checks,two,essential,mx,sep=',',flush=True)
    rng=Random(20261212);cnt=checks=two=ess=mx=0
    for _ in range(1200):
        n=rng.randint(25,600);a=rng.randrange(1,n);m=[a,n-a];j=[rng.randrange(2*m[0]),rng.randrange(2*m[1])];j[1]=(j[1]//2)*2+j[0]%2
        if j[0]<j[1]:m.reverse();j.reverse()
        roots=[(i,rng.randrange(m[i])) for i in range(2) for _ in range(4)]
        x,t,e,z=check(m,j,roots=roots);cnt+=bool(x);checks+=x;two+=t;ess+=e;mx=max(mx,z)
    print('random_25_600',1200,cnt,checks,two,ess,mx,sep=',',flush=True)
    # Verify odd lower family from original letter definitions, independently of potential.
    print('odd_m,n,exact_mu,explicit_word_length,corank_a,corank_b',flush=True)
    for m in list(range(5,61))+[100,200]:
        n=2*m+1;a,b=list(range(n)),list(range(n));f=[a,b]
        for off,k in [(0,m),(m,m+1)]:
            for i in range(k-1):g=f[i%2];g[off+i],g[off+i+1]=off+i+1,off+i
        f[(m-1)%2][m-1]=m+(3 if m%2==0 else 2);f[m%2][-1]=0
        ja=m-1 if m%2==0 else m;first=3*m-1-ja;second=ja-1
        w=[i%2 for i in range(first)]+[(first-1+i)%2 for i in range(second)]
        q=m;p=m-1-(ja-m+1)
        for l in w:q,p=f[l][q],f[l][p]
        assert q==p and len(w)==3*m-2
        sync,mu=exact(f);assert sync and mu[m]==max(mu)==len(w)
        print(m,n,mu[m],len(w),n-len(set(a)),n-len(set(b)),sep=',',flush=True)
if __name__=='__main__':main()
