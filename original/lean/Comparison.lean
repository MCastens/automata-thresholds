import Sharp
namespace Alycon

def BinaryBound (n K : Nat) : Prop :=
  ∀ D : DFA n, Strong D → Sync D → ∀ q : Fin n,
    ∃ w, Merges D q w ∧ w.length ≤ K

theorem exceeds_four_thirds (n : Nat) (hn : n=20 ∨ 22 ≤ n) :
    ¬ BinaryBound n (4*n/3) := by
  intro ub
  obtain ⟨D,q,sc,sy,_,w,⟨_,h⟩,len⟩ := (sharp_two_defect n (by omega)).2
  obtain ⟨z,hz,k⟩ := ub D sc sy q
  have t := h z hz
  omega

theorem twenty :
    ∃ (D : DFA 20) (q : Fin 20), Strong D ∧ Sync D ∧ TwoDefects D ∧
      Threshold D q 27 := (sharp_two_defect 20 (by decide)).2

theorem negative_answer :
    ¬ (∀ n : Nat, 8 ≤ n → BinaryBound n (4*n/3)) :=
  fun h => exceeds_four_thirds 20 (Or.inl rfl) (h 20 (by decide))

#print axioms exceeds_four_thirds
#print axioms twenty
#print axioms negative_answer
end Alycon

namespace Alycon
/-- No fixed additive allowance works, even if an arbitrary finite initial range is discarded. -/
theorem unbounded_gap (C N : Nat) :
    ∃ n : Nat, N ≤ n ∧ ¬ BinaryBound n (4*n/3+C) := by
  let n := 6*(C+N+4)
  refine ⟨n, by unfold n; omega, ?_⟩
  intro ub
  obtain ⟨D,q,sc,sy,_,w,⟨_,h⟩,len⟩ := (sharp_two_defect n (by unfold n; omega)).2
  obtain ⟨z,hz,k⟩ := ub D sc sy q
  have t := h z hz
  unfold n at len k
  omega
#print axioms unbounded_gap
end Alycon
