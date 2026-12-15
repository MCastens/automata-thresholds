from itertools import product
Q=range(7)
def run(x,w):
 for a in w:x=A[int(a)][x]
 return x
def orbit(i,x):
 z=(i,x); o=[]
 while z not in o:
  o.append(z);j,y=z;z=(1-j,A[j][y])
 return o[o.index(z):],o.index(z)
def words(n):
 for k in range(n+1):
  for w in product('01',repeat=k):yield ''.join(w)
for A,q in [([[2,3,6,4,6,0,5],[1,0,5,5,4,3,6]],4),([[5,3,1,0,6,2,0],[0,4,2,5,1,3,1]],0)]:
 todo=[(tuple(Q),'')]
 seen=set()
 for s,w in todo:
  if len(s)==1:break
  for a in '01':
   t=tuple(sorted({run(x,a) for x in s}))
   if t not in seen:todo.append((t,w+a));seen.add(t)
 print('reset',w)
 for i in [0,1]:
  R=[x for x in Q if not orbit(i,x)[1]]
  C=[x for x in Q if any((i,x) in orbit(j,q)[0] for j in [0,1])]
  D=max(orbit(i,x)[1] for x in Q)
  T=('01'*8)[i:i+D]
  print(R,C,D,T,next((w,x,y) for w in words(8) for x in C for y in R if x!=y and run(x,w+T)==run(y,w+T)))
 print(next((w,y) for w in words(8) for y in Q if y!=q and run(q,w)==run(y,w)))
