import Automata
namespace Alycon
variable {n : Nat} {D : DFA n}

/-- Values of v outside [0,n) are ignored. The parity condition permits swapping letter names. -/
structure Path (D : DFA n) where
  v : Nat → Fin n
  color : Nat → Bool
  inj : ∀ i j, i < n → j < n → v i = v j → i = j
  onto : ∀ x, ∃ i, i < n ∧ v i = x
  parity : ∀ i j, i%2 = j%2 → color i = color j
  down : ∀ i, i+1 < n → D (v (i+1)) (color i) = v i
  up : ∀ i, i+1 < n → D (v i) (color i) = v (i+1)

namespace Path
variable (P : Path D)

def Short (D : DFA n) (x : Fin n) := ∃ w, Merges D x w ∧ w.length ≤ n-2

theorem d2 (clash : ∃ a, D (P.v 0) a = D (P.v 2) a) (i : Nat) (hi : i+2 < n) :
    ∃ w, run D (P.v i) w = run D (P.v (i+2)) w ∧ w.length = i+1 := by
  induction i with
  | zero =>
    obtain ⟨a,e⟩ := clash
    exact ⟨[a],e,rfl⟩
  | succ i ih =>
    obtain ⟨w,e,h⟩ := ih (by omega)
    refine ⟨P.color i :: w, ?_, by simp [h]⟩
    simp only [run]
    rw [P.down i (by omega),P.parity i (i+2) (by omega),P.down (i+2) hi]
    exact e

theorem pair_short (i j : Nat) (hi : i < n) (hj : j < n) (ne : i ≠ j) (x : Fin n)
    (hx : x = P.v i ∨ x = P.v j) (w : Word)
    (e : run D (P.v i) w = run D (P.v j) w) (h : w.length ≤ n-2) : Short D x := by
  have diff : P.v i ≠ P.v j := fun he => ne (P.inj i j hi hj he)
  rcases hx with rfl|rfl
  · exact ⟨w,⟨_,Ne.symm diff,e⟩,h⟩
  · exact ⟨w,⟨_,diff,e.symm⟩,h⟩

/-- One orientation covers A and its reflection B. -/
theorem adjacent_exit (hn : 4 ≤ n) (clash : ∃ a, D (P.v 0) a = D (P.v 2) a)
    (x : Fin n) : Short D x := by
  obtain ⟨k,hk,rfl⟩ := P.onto x
  let i := if k+2 < n then k else k-2
  have hi : i+2 < n := by unfold i; split <;> omega
  obtain ⟨w,e,h⟩ := P.d2 clash i hi
  apply P.pair_short i (i+2) (by omega) hi (by omega) _ _ w e (by omega)
  unfold i
  split
  · exact .inl rfl
  · right; congr 1; omega

theorem sOdd (s : Nat) (hs : s < n) (odd : s%2=1)
    (clash : ∃ a, D (P.v 0) a = D (P.v s) a) (i : Nat) (hi : 2*i < s) :
    ∃ w, run D (P.v i) w = run D (P.v (s-i)) w ∧ w.length = i+1 := by
  induction i with
  | zero =>
    obtain ⟨a,e⟩ := clash
    exact ⟨[a],e,rfl⟩
  | succ i ih =>
    obtain ⟨w,e,h⟩ := ih (by omega)
    refine ⟨P.color i :: w, ?_, by simp [h]⟩
    simp only [run]
    rw [P.down i (by omega),P.parity i (s-(i+1)) (by omega),
      P.up _ (by omega),show s-(i+1)+1 = s-i by omega]
    exact e

theorem end_prefix (hn : 5 ≤ n) (odd : n%2 = 1)
    (clash : ∃ a, D (P.v 0) a = D (P.v (n-2)) a)
    (k : Nat) (hk : k ≤ n-2) : Short D (P.v k) := by
  let i := min k (n-2-k)
  have hi : 2*i < n-2 := by unfold i; omega
  obtain ⟨w,e,h⟩ := P.sOdd (n-2) (by omega) (by omega) clash i hi
  apply P.pair_short i (n-2-i) (by omega) (by omega) (by omega) _ _ w e (by omega)
  by_cases hki : k = i
  · exact .inl (congrArg P.v hki)
  · right; congr 1; unfold i at *; omega

theorem end_exit (hn : 5 ≤ n) (odd : n%2 = 1)
    (clash : ∃ a, D (P.v 0) a = D (P.v (n-2)) a)
    (Q : Path D) (opp : Q.v 0 = P.v (n-1))
    (clash' : ∃ a, D (Q.v 0) a = D (Q.v (n-2)) a) (x : Fin n) : Short D x := by
  obtain ⟨k,hk,rfl⟩ := P.onto x
  by_cases h : k ≤ n-2
  · exact P.end_prefix hn odd clash k h
  · rw [show k = n-1 by omega,← opp]
    exact Q.end_prefix hn odd clash' 0 (by omega)

#print axioms adjacent_exit
#print axioms end_exit
end Path
end Alycon
