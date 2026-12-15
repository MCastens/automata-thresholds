import Std

/-! Private proof candidate. Written for Lean 4.19.0 / Std.
    This source has NOT been compiled in the present environment.
    It formalizes the compositional soundness obligations, not the full
    common-repair two-source cycle theorem or the Hall cardinality lemma. -/
namespace RootTransport

variable {Q A : Type}

def run (D : Q → A → Q) (x : Q) : List A → Q
  | [] => x
  | a :: w => run D (D x a) w

theorem run_append (D : Q → A → Q) (x : Q) (u v : List A) :
    run D x (u ++ v) = run D (run D x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => exact ih (D x a)

def Safe (D : Q → A → Q) (k : Nat) (p : Q → Q) : Prop :=
  ∀ x y, x ≠ y → ∃ w : List A, w.length ≤ k ∧
    (run D x w = run D y w ∨ (run D x w = p x ∧ run D y w = p y))

theorem safe_id (D : Q → A → Q) : Safe D 0 (fun x => x) := by
  intro x y h
  exact ⟨[], Nat.le_refl 0, Or.inr ⟨rfl, rfl⟩⟩

theorem safe_comp {D : Q → A → Q} {k l : Nat} {p r : Q → Q}
    (hp : Safe D k p) (hr : Safe D l r) :
    Safe D (k+l) (fun x => r (p x)) := by
  intro x y hxy
  obtain ⟨u, hu, h⟩ := hp x y hxy
  rcases h with hm | ⟨hx,hy⟩
  · exact ⟨u, by omega, Or.inl hm⟩
  · by_cases hsame : p x = p y
    · exact ⟨u, by omega, Or.inl (hx.trans (hsame.trans hy.symm))⟩
    · obtain ⟨v,hv,hvout⟩ := hr (p x) (p y) hsame
      refine ⟨u ++ v, ?_, ?_⟩
      · simp only [List.length_append]; omega
      · rw [run_append, run_append, hx, hy]
        exact hvout

inductive SafeChain (D : Q → A → Q) : Nat → (Q → Q) → Prop where
  | nil : SafeChain D 0 (fun x => x)
  | step {k l : Nat} {p r : Q → Q} :
      SafeChain D k p → Safe D l r → SafeChain D (k+l) (fun x => r (p x))

theorem chain_sound {D : Q → A → Q} {k : Nat} {p : Q → Q}
    (h : SafeChain D k p) : Safe D k p := by
  induction h with
  | nil => exact safe_id D
  | step hchain hs ih => exact safe_comp ih hs

-- An actual merger, not a computation over an enlarged alphabet.
theorem merge_from_safe {D : Q → A → Q} {k : Nat} {p : Q → Q}
    (hs : Safe D k p) (onto : ∀ v, ∃ r, p r = v)
    (q v : Q) (a : A) (hne : p q ≠ v) (hc : D (p q) a = D v a) :
    ∃ r : Q, ∃ w : List A, r ≠ q ∧ w.length ≤ k+1 ∧ run D q w = run D r w := by
  obtain ⟨r,hr⟩ := onto v
  have hqr : q ≠ r := by
    intro h
    subst r
    exact hne hr
  obtain ⟨w,hw,h⟩ := hs q r hqr
  rcases h with hm | ⟨hx,hy⟩
  · exact ⟨r,w,Ne.symm hqr,by omega,hm⟩
  · refine ⟨r,w ++ [a],Ne.symm hqr,?_,?_⟩
    · simp only [List.length_append,List.length_cons,List.length_nil]; omega
    · rw [run_append, run_append, hx, hy, hr]
      exact hc

-- Three distinct defective inputs cannot all belong to a two-element pair.
theorem three_avoid (x y d e f : Q) (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    (x ≠ d ∧ y ≠ d) ∨ (x ≠ e ∧ y ≠ e) ∨ (x ≠ f ∧ y ≠ f) := by
  classical
  by_cases hx : x = d
  · by_cases hy : y = e
    · exact Or.inr (Or.inr ⟨fun h => hdf (hx.symm.trans h),fun h => hef (hy.symm.trans h)⟩)
    · exact Or.inr (Or.inl ⟨fun h => hde (hx.symm.trans h),hy⟩)
  · by_cases hy : y = d
    · by_cases hx' : x = e
      · exact Or.inr (Or.inr ⟨fun h => hef (hx'.symm.trans h),fun h => hdf (hy.symm.trans h)⟩)
      · exact Or.inr (Or.inl ⟨hx',fun h => hde (hy.symm.trans h)⟩)
    · exact Or.inl ⟨hx,hy⟩

theorem common_three_safe (D : Q → A → Q) (p : Q → Q)
    (d e f : Q) (a b c : A) (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (ha : ∀ z, z ≠ d → D z a = p z)
    (hb : ∀ z, z ≠ e → D z b = p z)
    (hc : ∀ z, z ≠ f → D z c = p z) : Safe D 1 p := by
  intro x y hxy
  rcases three_avoid x y d e f hde hdf hef with ⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact ⟨[a],by simp,Or.inr ⟨ha x hx,ha y hy⟩⟩
  · exact ⟨[b],by simp,Or.inr ⟨hb x hx,hb y hy⟩⟩
  · exact ⟨[c],by simp,Or.inr ⟨hc x hx,hc y hy⟩⟩

-- Root-specific coverage. Each partner can have a different witnessing
-- common word. The marked state and its partner use that SAME word.
def Reach (D : Q → A → Q) (q x : Q) (T : Nat) (S : Q → Prop) : Prop :=
  ∀ z, S z → ∃ r : Q, ∃ w : List A, r ≠ q ∧ w.length ≤ T ∧
    run D q w = x ∧ run D r w = z

def MergeWithin (D : Q → A → Q) (q : Q) (T : Nat) : Prop :=
  ∃ r : Q, ∃ w : List A, r ≠ q ∧ w.length ≤ T ∧ run D q w = run D r w

def GuardStep (D : Q → A → Q) (x y : Q) (k g : Nat) (S U : Q → Prop) : Prop :=
  ∀ z, U z → ∃ u : Q, S u ∧
    ((∃ w : List A, w.length ≤ k+g ∧ run D x w = run D u w) ∨
     (∃ w : List A, w.length ≤ k ∧ run D x w = y ∧ run D u w = z))

theorem guarded_step_sound {D : Q → A → Q} {q x y : Q} {T k g : Nat}
    {S U : Q → Prop} (h : Reach D q x T S) (step : GuardStep D x y k g S U) :
    MergeWithin D q (T+k+g) ∨ Reach D q y (T+k) U := by
  classical
  by_cases hm : MergeWithin D q (T+k+g)
  · exact Or.inl hm
  · right
    intro z hz
    obtain ⟨u,hu,hcase⟩ := step z hz
    obtain ⟨r,v,hr,hv,hx,hy⟩ := h u hu
    rcases hcase with ⟨w,hw,heq⟩ | ⟨w,hw,h1,h2⟩
    · exfalso
      apply hm
      refine ⟨r,v ++ w,hr,?_,?_⟩
      · simp only [List.length_append]; omega
      · rw [run_append,run_append,hx,hy]; exact heq
    · refine ⟨r,v ++ w,hr,?_,?_,?_⟩
      · simp only [List.length_append]; omega
      · rw [run_append,hx]; exact h1
      · rw [run_append,hy]; exact h2

#print axioms safe_comp
#print axioms chain_sound
#print axioms merge_from_safe
#print axioms common_three_safe
#print axioms guarded_step_sound
end RootTransport
