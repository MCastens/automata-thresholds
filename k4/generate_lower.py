import z3 as z
k,t,l,e,x,y,u,v,d,b=z.Ints('k t l e x y u v d b')
E=z.Or(z.And(l<4*t-2*k,e==0),z.And(l>=4*t-2*k,z.Or(z.And(t==2*k,e==1),z.And(t>2*k,e==2))))
p=z.And(k>=2,t>=2*k,l>=2*t,b>=0,b<=1,E)
def back(x,u):
 return [z.And(x>=0,x%2==b,x<l,u==x+1),z.And(x>=2,x%2!=b,u==x-1),z.And(x<0,x%2==b,x>1-t,u==x-1),z.And(x<0,x%2!=b,u==x+1),z.And(x==1-t,x%2==b,u==x),z.And(x==2*k-1,b==0,u==-1),z.And(x==2*k,b==1,u==0),z.And(x==l,x%2==b,u==x)]
rules=dict(A='x≥0 ∧ y≥0 ∧ x+y=2*k-1 ∧ y+1≤d',
 U='1≤x ∧ x≤2*k-2 ∧ x-y=2*k-1 ∧ -y≤d',
 T='1≤x ∧ x≤t-1 ∧ y= -x ∧ x+1≤d',
 R='t≤x ∧ x≤2*t-1 ∧ y=x+1-2*t ∧ x+1≤d',
 D='x≥0 ∧ y≥0 ∧ x+y=2*t-1 ∧ 2*t+y≤d',
 V='x≤0 ∧ y≤0 ∧ x+y=1-2*k ∧ 2*k-x≤d',
 H='2*t-2*k+1≤x ∧ x≤3*t-2*k-1 ∧ y=2*t-2*k-x ∧ x+4*k-1≤d',
 J='3*t-2*k≤x ∧ x≤4*t-2*k-1 ∧ y=x+1-4*t+2*k ∧ x+4*k-1≤d',
 S='x+4*k-1+e≤d ∧ y+4*k-1+e≤d')
def mk(s,x,y,d):
 return z.And(*[eval(q.replace('≥','>=').replace('≤','<=').replace('=','==').replace('<==','<=').replace('>==','>='),globals(),dict(x=x,y=y,d=d)) for q in s.split(' ∧ ')])
out=open('Lower.lean','w')
def line(s):print(s,file=out)
line("""import Path
namespace Gap
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
inductive Box (k t e d x y : Int) : Prop where""")
for key,q in rules.items():line(f'  | {key} (h : '+q+')')
line("""def ok (k t e d x y : Int) := Box k t e d x y ∨ Box k t e d y x
variable {k t l e d x y u v b : Int} {c : Bool}
""")
def gen(s,depth):
 indent="  "*depth
 if s.check()==z.unsat:
  line(indent+'omega')
  return
 model=s.model()
 for key,q in rules.items():
  for i,(X,Y) in enumerate([(u,v),(v,u)]):
   expr=mk(q,X,Y,d+1)
   if not z.is_true(model.eval(expr,model_completion=True)):continue
   if s.check(z.Not(expr))==z.unsat:
    line(indent+'apply Or.in'+('r' if i else 'l')+'; apply Box.'+key+'; omega')
    return
 for zexpr,cl in [(e==0,'e = 0'),(t==2*k,'t = 2*k'),(x<=y,'x ≤ y'),(x==0,'x = 0'),(y==0,'y = 0'),(u==0,'u = 0'),(v==0,'v = 0'),(u<t,'u < t'),(v<t,'v < t'),(u<0,'u < 0'),(v<0,'v < 0'),(u<3*t-2*k,'u < 3*t-2*k'),(v<3*t-2*k,'v < 3*t-2*k'),(u==v,'u = v'),(u==1,'u = 1'),(v==1,'v = 1')]:
  if s.check(zexpr)==z.sat and s.check(z.Not(zexpr))==z.sat:
   line(indent+'by_cases z'+str(depth)+' : '+cl)
   for a in (zexpr,z.Not(zexpr)):
    line(indent+'·')
    s.push();s.add(a);gen(s,depth+1);s.pop()
   return
 raise ValueError(model)
cases=' | '.join(['hh']*8)
for key,q in rules.items():
 line(f"""theorem push{key} (p : Params k t l e) ({'_' if key=='S' else ''}hb : 0 ≤ b ∧ b ≤ 1)
    (h : {q}) (hx : back k t l b x u) (hy : back k t l b y v) :
    ok k t e (d+1) u v := by
  rcases p with ⟨_,_,_,_⟩
  rcases hx with {cases}""")
 s=z.Solver();s.add(p,mk(q,x,y,d))
 for first in back(x,u):
  line('  ·')
  s.push();s.add(first)
  if s.check()==z.unsat:line('    omega')
  else:
   line('    rcases hy with '+cases.replace('hh','zz'))
   for second in back(y,v):
    line('    ·')
    s.push();s.add(second);gen(s,3);s.pop()
  s.pop()
line("""theorem push (p : Params k t l e) (hb : 0 ≤ b ∧ b ≤ 1)
    (h : Box k t e d x y) (hx : back k t l b x u) (hy : back k t l b y v) :
    ok k t e (d+1) u v := by
  cases h with""")
for key in rules:line(f'  | {key} h => exact push{key} p hb h hx hy')
