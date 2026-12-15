import Std
namespace Sharp
set_option maxHeartbeats 4000000
-- A and B denote the two entry phases. L is the budget.
def Candidates (a b A B x i : Int) : Prop :=
  let S := 2*a-A
  let P := S+2*b-B
  let δ := A-B
  let H := max 0 (S-δ)
  let d := A-S+1+H
  let L := 3*(a+b)/2-3
  let optionAt := fun (z j off : Int) =>
    let h := off+z-j
    let dep := fun k => if k-h > 0 then k-h else k-h+P
    let rot := fun k => if k-h ≥ 0 then k-h else k-h+P
    (z < j ∧ j-z ≤ L) ∨
    (j ≤ z ∧ ((dep 0 ≤ A ∧ dep 0 ≤ L) ∨ (dep S ≤ B ∧ dep S ≤ L) ∨
      rot H+d ≤ L ∨ rot (H+δ)+d ≤ L))
  let twice := fun z => B ≤ z ∧ A+δ < 2*a ∧ 2*b-z+A+B+2 ≤ L
  (i=0 ∧ (optionAt (a-1-x) A 0 ∨ optionAt (a+x) A 0)) ∨
  (i=1 ∧ (optionAt (b-1-x) B S ∨ optionAt (b+x) B S ∨ twice (b-1-x) ∨ twice (b+x)))

theorem targets (a b A B : Int)
    (ha : A < 2*a) (hb : B < 2*b) (hp : 0 ≤ B) (hlt : B < A)
    (hP : A < 2*a-A+2*b-B) (he : (A+B)%2 = 0) :
    let S := 2*a-A
    let P := S+2*b-B
    let δ := A-B
    let H := max 0 (S-δ)
    let d := A-S+1+H
    (0 ≤ H ∧ H < S ∧ S ≤ H+δ ∧ H+δ < P ∧ (H+δ-H)%2=0 ∧
     1 ≤ d ∧ d ≤ A ∧ S-1-H+d=A ∧ P-1-(H+δ)+d=2*b) ∧
    (A+δ < 2*a → 0 < δ ∧ 0 ≤ 2*a-1-A-δ ∧ 2*a-1-A-δ ≤ 2*a-1 ∧
     2*a-1-A+A+1=2*a ∧ 2*a-1-A-δ+A+1=2*a-δ ∧ 0 ≤ δ-1 ∧
     δ-1 ≤ 2*a-1 ∧ δ-1+B+1=A ∧ 2*b-1-B+B+1=2*b) := by
  dsimp
  omega

theorem coverage (a b A B x i : Int)
    (ha : A < 2*a) (hb : B < 2*b) (hp : 0 ≤ B) (hlt : B < A)
    (hP : A < 2*a-A+2*b-B) (he : (A+B)%2 = 0)
    (hn : 10 ≤ a+b) (hx : 0 ≤ x) (hi : 0 ≤ i ∧ i ≤ 1)
    (hr : if i=0 then x<a else x<b) : Candidates a b A B x i := by
  have gap : B+2 ≤ A := by omega
  have small : A < a+b := by omega
  unfold Candidates
  dsimp only
  by_cases h : i=0
  · simp only [h, if_true] at hr
    left
    refine ⟨h, ?_⟩
    by_cases t : a-1-x < A
    · exact Or.inl (Or.inl (by omega))
    right
    right
    refine ⟨by omega, ?_⟩
    by_cases u : a-x ≤ B
    · right; left; split <;> omega
    right; right; left
    split <;> omega
  · simp only [h, if_false] at hr
    right
    refine ⟨by omega, ?_⟩
    by_cases t : b-1-x < B
    · exact Or.inl (Or.inl (by omega))
    right
    by_cases u : b-x ≤ A
    · left; right; refine ⟨by omega, Or.inl ?_⟩; split <;> omega
    by_cases v : A+(A-B) < 2*a ∧ 2*b-(b+x)+A+B+2 ≤ 3*(a+b)/2-3
    · right; right; exact ⟨by omega, v⟩
    left; right
    refine ⟨by omega, Or.inr (Or.inr (Or.inl ?_))⟩
    split <;> omega

#print axioms targets
#print axioms coverage
end Sharp
