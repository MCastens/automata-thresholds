import Connectivity
namespace Torus
variable (d : Params)

theorem listSync (q : Q d) (l : List (Q d)) :
    ∃ w, ∀ x ∈ l, run d w x = run d w q := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons x l ih =>
    obtain ⟨u,h⟩ := ih
    obtain ⟨v,hv⟩ := allPairs d (run d u x) (run d u q)
    refine ⟨u++v,?_⟩
    intro y mem
    rw [cat,cat]
    rcases List.mem_cons.mp mem with rfl|m
    · exact hv
    · rw [h y m]

theorem sync : ∃ w, ∀ x y : Q d, run d w x = run d w y := by
  let l := (List.finRange d.p).flatMap fun i => (List.finRange d.p).map fun j => (i,j)
  have full (x : Q d) : x ∈ l := by rcases x with ⟨i,j⟩; simp [l,List.finRange,List.mem_ofFn]
  obtain ⟨w,h⟩ := listSync d (pt d 0 0) l
  exact ⟨w,fun x y => (h x (full x)).trans (h y (full y)).symm⟩

/-- The full quantified construction, including the ordinary merger threshold. -/
theorem family :
    (∀ x y, ∃ word, run d word x = y) ∧
    (∃ word, ∀ x y, run d word x = run d word y) ∧
    (∃ w, (w.length : Int) = (d.p:Int)-d.K+2 ∧
      ∃ q, q ≠ pt d 0 0 ∧ run d w q = run d w (pt d 0 0)) ∧
    (∀ w q, q ≠ pt d 0 0 → run d w q = run d w (pt d 0 0) →
      (d.p:Int)-d.K+2 ≤ (w.length:Int)) ∧
    ∀ v w, (v.length:Int) ≤ d.B → (1 ≤ (w.length:Int) ∧ (w.length:Int) ≤ d.K) →
      ∀ r q, q ≠ pt d 0 0 → run d (v++power w r) q ≠ run d (v++power w r) (pt d 0 0) := by
  refine ⟨strong d, sync d, exactThreshold d, lower d,?_⟩
  intro v w hv hw r q hn he
  exact hn (obstruction d v w hv hw r q he.symm).symm

theorem parametersExist (K B : Int) (k : 1 ≤ K) (b : 0 ≤ B) :
    ∃ d : Params, d.K = K ∧ d.B = B := by
  let p := (5 + K+2*B+1 + K*(K+2*B+1)).toNat
  have mul := Int.mul_nonneg (show 0 ≤ K by omega) (show 0 ≤ K+2*B+1 by omega)
  have h : (p:Int) = 5 + K+2*B+1 + K*(K+2*B+1) := by dsimp [p]; omega
  exact ⟨⟨p,K,B,by omega,k,b,by omega,by omega⟩,rfl,rfl⟩

#print axioms family
#print axioms parametersExist
end Torus
