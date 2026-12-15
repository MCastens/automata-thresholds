import Fold
namespace Fold

def binary (w : List Nat) : Prop := ∀ a ∈ w, a=0 ∨ a=1

theorem hit_iff (m : A) (T : List Nat) (n x y : Nat) :
    hit m T n x y = true ↔
      ∃ w : List Nat, binary w ∧ w.length ≤ n ∧ run m (run m x w) T = run m (run m y w) T := by
  induction n generalizing x y with
  | zero =>
    constructor
    · intro e; exact ⟨[],by simp [binary],by simp,beq_iff_eq.mp e⟩
    · rintro ⟨w,_,l,e⟩
      have h : w=[] := List.length_eq_zero_iff.mp (by omega)
      subst w
      exact beq_iff_eq.mpr e
  | succ n ih =>
    simp only [hit,Bool.or_eq_true,beq_iff_eq,ih]
    constructor
    · rintro ((e|⟨w,b,l,e⟩)|⟨w,b,l,e⟩)
      · exact ⟨[],by simp [binary],by simp,e⟩
      · exact ⟨0::w,by simpa [binary] using b,by simp; omega,e⟩
      · exact ⟨1::w,by simpa [binary] using b,by simp; omega,e⟩
    · rintro ⟨w,b,l,e⟩
      cases w with
      | nil => exact .inl (.inl e)
      | cons a w =>
        have b' : binary w := fun i hi => b i (List.mem_cons_of_mem _ hi)
        have le : w.length ≤ n := by simp at l; omega
        rcases b a (by simp) with rfl|rfl
        · exact .inl (.inr ⟨w,b',le,e⟩)
        · exact .inr ⟨w,b',le,e⟩

def realizes (m : A) (R C T : List Nat) (w : List Nat) :=
  binary w ∧ ∃ x ∈ C, ∃ y ∈ R, x ≠ y ∧
    run m (run m x w) T = run m (run m y w) T

theorem exactDist_iff (m : A) (R C T : List Nat) (n : Nat) (pos : 0 < n) :
    exactDist m R C T n = true ↔
      (∃ w, realizes m R C T w ∧ w.length = n) ∧
      (∀ w, realizes m R C T w → n ≤ w.length) := by
  have e (t : Nat) :
      (C.any fun x => R.any fun y => x != y && hit m T t x y) = true ↔
        ∃ w, realizes m R C T w ∧ w.length ≤ t := by
    simp only [List.any_eq_true,Bool.and_eq_true,bne_iff_ne,hit_iff]
    constructor
    · rintro ⟨x,a,y,b,c,w,d,f,g⟩
      exact ⟨w,⟨d,x,a,y,b,c,g⟩,f⟩
    · rintro ⟨w,⟨d,x,a,y,b,c,g⟩,f⟩
      exact ⟨x,a,y,b,c,w,d,f,g⟩
  unfold exactDist
  rw [Bool.and_eq_true]
  simp only [Bool.not_eq_true', ←Bool.not_eq_true, e]
  constructor
  · rintro ⟨no,⟨w,h,l⟩⟩
    have lower (v : List Nat) (r : realizes m R C T v) : n≤v.length := by
      apply Classical.byContradiction
      intro short
      exact no ⟨v,r,by omega⟩
    exact ⟨⟨w,h,by have := lower w h; omega⟩,lower⟩
  · rintro ⟨⟨w,h,l⟩,all⟩
    exact ⟨fun ⟨v,r,e⟩ => by have := all v r; omega,⟨w,h,by omega⟩⟩

theorem second_merger :
    (∃ w, realizes second Q [0] [] w ∧ w.length=7) ∧
    (∀ w, realizes second Q [0] [] w → 7≤w.length) :=
  (exactDist_iff _ _ _ _ _ (by decide)).mp mu2

#print axioms exactDist_iff
#print axioms second_merger
end Fold
