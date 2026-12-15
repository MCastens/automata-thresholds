import Std
namespace Physical
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
abbrev Point := Bool × Int
def size (m h : Int) (i : Bool) := if i then m+h else m
def extra (m h : Int) := if m%2=0 then h else 0
def valid (m h : Int) (p : Point) := 0 ≤ p.2 ∧ p.2 < size m h p.1
def step (m h c : Int) (p : Point) : Point :=
  let start := if p.1 then (if h=1 then 0 else (m-1)%2) else 0
  if (p.2+start)%2=c then
    if p.2=size m h p.1-1 then (!p.1, if p.1 then 0 else 2+extra m h)
    else (p.1,p.2+1)
  else (p.1,max 0 (p.2-1))
def safe (m h : Int) (p q : Point) : Prop :=
  valid m h p ∧ valid m h q ∧ (p.1=q.1 ∨ p.2+q.2 ≠ m+2+extra m h)
def V (m h : Int) (p q : Point) : Int :=
  let e := extra m h
  let gap := fun r : Point => if r.1 then m+h-1-r.2 else 0
  if p.1=q.1 ∧ p.2=q.2 then 0
  else if p.1=false ∧ q.1=false ∧ (p.2+q.2=1 ∨ p.2-q.2=2 ∨ q.2-p.2=2)
  then 2*m-2+h-e-max p.2 q.2
  else if p.1≠q.1 ∧ p.2+q.2=m+e then h-e+(if p.1 then q.2 else p.2)
  else 2*m-2+max (gap p) (gap q)
def Good (m h c : Int) (p q : Point) :=
  safe m h (step m h c p) (step m h c q) ∧
  V m h p q ≤ V m h (step m h c p) (step m h c q) + 1

end Physical
