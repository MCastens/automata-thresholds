import Std
namespace Gap
def step (M x : Nat) (b : Bool) := if b then (if x=0 then M else 0) else x-1
def run (M : Nat) (w : List Bool) (x : Nat) := w.foldl (step M) x
variable {M : Nat}
theorem pair (v : List Bool) (h : v.length < M) :
    ∃ z, M ≤ z+v.length ∧ ((run M v 0=0 ∧ run M v M=z) ∨
    (run M v 0=z ∧ run M v M=0)) := by
  generalize he : v.reverse = l
  have hv : v=l.reverse := by simp [← he]
  clear he
  subst v
  induction l with
  | nil => exact ⟨M,by simp,Or.inl ⟨rfl,rfl⟩⟩
  | cons b v ih =>
    rw [List.reverse_cons] at h ⊢
    simp only [List.length_append,List.length_singleton] at h ⊢
    obtain ⟨z,hz,e⟩ := ih (by omega)
    have nz : z ≠ 0 := by omega
    refine ⟨if b then M else z-1,by split <;> omega,?_⟩
    unfold run at *
    rcases e with ⟨u,t⟩|⟨u,t⟩ <;> cases b <;> simp [List.foldl_append,u,t,step,nz]
theorem splitWord (w : List Bool) (h : w.length ≤ M) :
    run M w 0=0 ∨ ∃ z r : Nat, r ≤ w.length ∧ M+r ≤ z+w.length ∧ 0 < r ∧ run M w 0=z ∧ ∀ x, r ≤ x → run M w x=0 := by
  induction w with
  | nil => exact .inl rfl
  | cons b v ih =>
    simp only [List.length_cons] at h ⊢
    cases b
    · rcases ih (by omega) with e|⟨z,r,a,l,b,c,d⟩
      · exact .inl e
      · exact .inr ⟨z,r+1,by omega,by omega,by omega,c,fun x hx => d (x-1) (by omega)⟩
    · obtain ⟨z,hz,e⟩ := pair v (by omega : v.length < M)
      rcases e with ⟨u,t⟩|⟨u,t⟩
      · right
        refine ⟨z,1,by omega,by omega,by omega,t,fun x hx => ?_⟩
        have ne : x ≠ 0 := by omega
        simpa [run,step,ne] using u
      · exact .inl t
theorem recurrent (w : List Bool) (h : w.length ≤ M) :
    run M w (run M w 0)=0 := by
  rcases splitWord w h with e|⟨z,r,a,l,b,c,d⟩
  · rw [e,e]
  · rw [c]; exact d z (by omega)
theorem dec (M x k : Nat) : run M (List.replicate k false) x=x-k := by
  induction k generalizing x with
  | zero => simp [run]
  | succ k ih =>
    rw [List.replicate_succ]
    exact (ih (x-1)).trans (by omega)
theorem attain (h : 2 ≤ M) : ∃ w : List Bool, w.length=M+1 ∧ run M w 0=1 ∧ run M w 1=1 := by
  refine ⟨false::true::List.replicate (M-1) false,by simp;omega,?_,?_⟩ <;>
    exact (dec M M (M-1)).trans (by omega)
#print axioms recurrent
#print axioms attain
end Gap
