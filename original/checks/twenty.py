"""Standard Python only. Check the twenty-state witness from the two transition rows."""
from itertools import combinations
from collections import deque
Q=range(20)
T=((1,0,3,2,5,4,7,6,9,8,10,12,11,14,13,16,15,18,17,0),
   (0,2,1,4,3,6,5,8,7,12,11,10,13,12,15,14,17,16,19,18))
def reach(x):
    seen={x}
    for _ in Q: seen.update({f[i] for i in seen for f in T})
    return len(seen)
assert all(reach(i)==20 for i in Q)
print("Strongly connected")
print("Ranks",*[len(set(a)) for a in T])
defects=[(i,k) for k,a in enumerate(T) for i in Q if a[a[i]]!=i]
assert set(defects)=={(19,0),(9,1)}
print("Defects",defects)
def pair(x,y):return tuple(sorted((x,y)))
rev={p:[] for p in combinations(Q,2)}
words={}; todo=deque()
for p in rev:
    for k,a in enumerate(T):
        x,y=map(a.__getitem__,p)
        if x==y:
            if p not in words:words[p]=str(k);todo.append(p)
        else:rev[pair(x,y)].append((p,str(k)))
while todo:
    q=todo.popleft()
    for p,k in rev[q]:
        if p not in words:words[p]=k+words[q];todo.append(p)
assert len(words)==190
def run(x,w):
    for k in w:x=T[int(k)][x]
    return x
assert all(run(x,w)==run(y,w) for (x,y),w in words.items())
S=set(Q); reset=''
while len(S)>1:
    u=words[tuple(sorted(S)[:2])]
    reset+=u
    S={run(x,u) for x in S}
assert len({run(x,reset) for x in Q})==1
print('Reset witness',reset)
dist=[len(words[pair(x,10)]) if x!=10 else '-' for x in Q]
print('Distances to 10',*dist)
L,x,w=min((len(words[pair(x,10)]),x,words[pair(x,10)]) for x in Q if x!=10)
print('Threshold, partner, word, output',L,x,w,run(10,w))
assert L==27>4*20//3
