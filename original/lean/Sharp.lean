import Classify
import Attainment
namespace Alycon
/-- Every eligible root merges within K presses, and at least one has exact threshold K. -/
def Extremal (n K : Nat) : Prop :=
  (∀ D : DFA n, Strong D → Sync D → TwoDefects D → ∀ q : Fin n,
    ∃ w : Word, Merges D q w ∧ w.length ≤ K) ∧
  (∃ (D : DFA n) (q : Fin n), Strong D ∧ Sync D ∧ TwoDefects D ∧ Threshold D q K)

theorem sharp_two_defect (n : Nat) (hn : 10 ≤ n) : Extremal n (3*n/2-3) :=
  ⟨fun _ sc sy td => Duo.upper hn sc sy td, Physical.Family.attained n hn⟩

theorem unique_max {n K J : Nat} (a : Extremal n K) (b : Extremal n J) : K=J := by
  have le {u v : Nat} (hu : Extremal n u) (hv : Extremal n v) : u ≤ v := by
    obtain ⟨D,q,sc,sy,td,w,⟨_,h⟩,rfl⟩ := hu.2
    obtain ⟨z,hz,l⟩ := hv.1 D sc sy td q
    exact Nat.le_trans (h z hz) l
  exact Nat.le_antisymm (le a b) (le b a)

theorem M2_iff (n K : Nat) (hn : 10 ≤ n) :
    Extremal n K ↔ K=3*n/2-3 :=
  ⟨fun h => unique_max h (sharp_two_defect n hn),fun h => h.symm ▸ sharp_two_defect n hn⟩

#print axioms sharp_two_defect
#print axioms M2_iff
end Alycon
