from adaptive import analyze
from collections import Counter
import json
S=Counter();rows=[]
for m in range(5,51):
 n=2*m+1;A=[list(range(n)) for _ in range(2)]
 for off,k in [(0,m),(m,m+1)]:
  for i in range(k-1):g=A[i%2];g[off+i],g[off+i+1]=off+i+1,off+i
 A[(m-1)%2][m-1]=m+(3 if m%2==0 else 2);A[m%2][-1]=0
 mu,P=analyze(A);q=m;assert mu[q]==3*m-2
 row=dict(n=n,mu=mu[q],periods=[p[q] for p in P]);rows.append(row)
 S['machines']+=1;S['roots']+=n;S['extremal_analytic']+=any(p[q][1] for p in P);S['extremal_candidate']+=min(p[q][0] for p in P)<10**9
 S['extremal_single_letter_analytic']+=any(p[q][1] for p in P[:2]);S['extremal_single_letter_candidate']+=min(p[q][0] for p in P[:2])<10**9
print(S);print(rows[0],rows[-1]);json.dump(dict(summary=S,rows=rows),open('sharp_control_results.json','w'),indent=2)
