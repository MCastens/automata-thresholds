from verify import *
rows=[]
for B in range(0,9):
 for K in range(1,13):
  p=max(5,B+3,K+2*B+2,K*(K+2*B+1)+1)
  while not prime(p):p+=1
  s=(B+1,(-K-B)%p);t=(B+2,(-K-B-1)%p);bad={s,t,add(p,s,e1)}
  assert add(p,t,e2)==add(p,s,e1)
  L=lines(K,p);count=0
  for x in range(B+1):
   for y in range(B+1-x):
    for z in bad:
     assert outside(L,p,sub(p,z,(x,y)));count+=1
  w=[0]*(B+1)+[1]*(p-K-B+1)
  assert len(w)==p-K+2 and apply(p,s,t,(0,0),w)==apply(p,s,t,(1,p-1),w)
  assert min(x+y for x,y in bad)==p-K+1
  rows.append(dict(B=B,K=K,p=p,n=p*p,offset_checks=count,merger_length=len(w)))
json.dump(rows,open('prefix_results.json','w'),indent=2)
print(len(rows),sum(x['offset_checks'] for x in rows))
