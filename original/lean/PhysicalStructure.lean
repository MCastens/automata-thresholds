import Potentials
namespace Physical

def color (m h : Int) (i : Bool) (x : Int) :=
  (x + if i then (if h=1 then 0 else (m-1)%2) else 0)%2

def terminal (m h : Int) (i : Bool) : Point := (i,size m h i-1)
def gate (m h : Int) (i : Bool) : Point × Int :=
  (terminal m h i, color m h i (size m h i-1))

variable {m h : Int}

inductive Reach (m h : Int) : Point → Point → Prop
| refl (p) : Reach m h p p
| edge (p c) (hc : 0 ≤ c ∧ c ≤ 1) : Reach m h p (step m h c p)
| trans {p q r} : Reach m h p q → Reach m h q r → Reach m h p r

theorem directions (i : Bool) (x : Int) (hx : 0 ≤ x) (hs : x+1 < size m h i) :
    Reach m h (i,x) (i,x+1) ∧ Reach m h (i,x+1) (i,x) := by
  have hc : 0 ≤ color m h i x ∧ color m h i x ≤ 1 := by unfold color; omega
  constructor
  · have H := Reach.edge (m:=m) (h:=h) (i,x) _ hc
    simpa [step,color,show x ≠ size m h i - 1 by omega] using H
  · have H := Reach.edge (m:=m) (h:=h) (i,x+1) _ hc
    have neq : color m h i (x+1) ≠ color m h i x := by unfold color; omega
    unfold color at neq
    simpa [step,color,neq,show max 0 x = x by omega] using H

theorem via_zero (i : Bool) (x : Int) (hx : 0 ≤ x) (hs : x < size m h i) :
    Reach m h (i,0) (i,x) ∧ Reach m h (i,x) (i,0) := by
  by_cases h0 : x = 0
  · subst x; exact ⟨.refl _,.refl _⟩
  have prev := via_zero i (x-1) (by omega) (by omega)
  have adj := directions (m:=m) (h:=h) i (x-1) (by omega) (by omega)
  rw [Int.sub_add_cancel] at adj
  exact ⟨prev.1.trans adj.1,adj.2.trans prev.2⟩
termination_by x.toNat
decreasing_by omega

theorem withinPath (i : Bool) (x y : Int) (hp : valid m h (i,x)) (hq : valid m h (i,y)) :
    Reach m h (i,x) (i,y) :=
  (via_zero (m:=m) (h:=h) i x hp.1 hp.2).2.trans (via_zero i y hq.1 hq.2).1

def landing (m h : Int) (i : Bool) := if i then 0 else 2+extra m h

theorem exit_eq (m h : Int) (i : Bool) :
    step m h (color m h i (size m h i-1)) (terminal m h i) = (!i, landing m h i) := by
  simp [step,terminal,color,landing]

theorem strongPhysical (hm : m ≥ 5) (hh : 0 ≤ h ∧ h ≤ 1)
    (p q : Point) (hp : valid m h p) (hq : valid m h q) : Reach m h p q := by
  rcases p with ⟨i,x⟩
  rcases q with ⟨j,y⟩
  by_cases hsame : i = j
  · subst j; exact withinPath i x y hp hq
  have hn : j = !i := by cases i <;> cases j <;> simp_all
  subst j
  have ht : valid m h (terminal m h i) := by cases i <;> simp [terminal,valid,size] <;> omega
  have hl : valid m h (!i,landing m h i) := by
    cases i <;> simp [landing,valid,size,extra] <;> repeat' first | omega | split
  have hc : 0 ≤ color m h i (size m h i-1) ∧ color m h i (size m h i-1) ≤ 1 := by unfold color; omega
  have HE := Reach.edge (m:=m) (h:=h) (terminal m h i) _ hc
  rw [exit_eq] at HE
  exact ((withinPath i x _ hp ht).trans HE).trans (withinPath _ _ y hl hq)

theorem gate_spec (hm : m ≥ 5) (hh : 0 ≤ h ∧ h ≤ 1)
    (i : Bool) (x c : Int) (hp : valid m h (i,x)) (hc : 0 ≤ c ∧ c ≤ 1) :
    step m h c (step m h c (i,x)) ≠ (i,x) ↔
    x = size m h i-1 ∧ c = color m h i x := by
  have bounds : 0 ≤ x ∧ x < size m h i := hp
  by_cases hr : color m h i x = c
  · by_cases ht : x = size m h i-1
    · subst x; subst c
      change step _ _ _ (step _ _ _ (terminal m h i)) ≠ _ ↔ _
      rw [exit_eq]
      have hsmall : landing m h i < size m h (!i) - 1 := by
        cases i <;> simp [landing,size,extra] <;> repeat' first | omega | split
      have hne := Int.ne_of_lt hsmall
      simp [step,hne]
      cases i <;> simp <;> repeat' first | split | simp
    · have hnext : color m h i (x+1) ≠ c := by unfold color at *; omega
      unfold color at hr hnext
      simp [step,hr,ht,hnext,show max 0 x=x by omega]
  · have nhr := Ne.symm hr
    unfold color at hr
    by_cases hx : x=0
    · subst x; simp at hr; simp [step,hr,nhr,show max (0:Int) (-1)=0 by decide]
    · have hprev : color m h i (x-1) = c := by unfold color; omega
      unfold color at hprev
      simp [step,hr,nhr,show max 0 (x-1)=x-1 by omega,hprev,show x-1 ≠ size m h i-1 by omega]
#print axioms strongPhysical
#print axioms gate_spec
end Physical
