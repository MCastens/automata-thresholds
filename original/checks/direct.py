"""Independent potential check on unordered physical state pairs, with no execution phases."""
from z3 import *
m,h,i,j,x,y,c=Ints("m h i j x y c")
e=If(m%2==0,h,0)
u=m-1+h-e
def size(i):return m+i*h
def valid(i,x):return And(0<=i,i<=1,0<=x,x<size(i))
def step(i,x):
    start=If(i==0,0,If(h==1,0,(m-1)%2))
    right=(x+start)%2==c
    leave=And(right,x==size(i)-1)
    return If(leave,1-i,i),If(leave,If(i==0,2+e,0),If(right,x+1,If(x==0,0,x-1)))
def safe(i,x,j,y):return And(valid(i,x),valid(j,y),Or(i==j,x+y!=m+2+e))
def mx(a,b):return If(a>b,a,b)
def V(i,x,j,y):
    gap=lambda k,z:If(k==0,0,m+h-1-z)
    return If(And(i==j,x==y),0,
            If(And(i==0,j==0,Or(x+y==1,x-y==2,y-x==2)),u+m-1-mx(x,y),
            If(And(i!=j,x+y==m+e),h-e+If(i==0,x,y),
            2*m-2+mx(gap(i,x),gap(j,y)))))
p=i,x,j,y
q=step(i,x)+step(j,y)
def check(label,formula):
    solver=Solver()
    solver.add(m>=5,h>=0,h<=1,c>=0,c<=1,valid(i,x),valid(j,y),Not(formula))
    outcome=solver.check()
    print(label,outcome)
    if outcome==sat:print(solver.model())
    assert outcome==unsat
check("root",Implies(And(i==1,x==0,Or(j!=1,y!=0)),And(safe(*p),V(*p)==3*m-3+h)))
check("diagonal",Implies(And(i==j,x==y),V(*p)==0))
check("symmetry",V(*p)==V(j,y,i,x))
check("positive",Implies(Or(i!=j,x!=y),V(*p)>0))
check("induction",Implies(safe(*p),safe(*q)))
check("one letter",Implies(safe(*p),V(*q)>=V(*p)-1))
