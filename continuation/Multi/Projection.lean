import Multi
import Cover
namespace Multi
variable {Q A : Type} [DecidableEq Q]

private theorem perm_of_subset {l r : List Q} (nd : l.Nodup)
    (sub : l ⊆ r) (len : r.length ≤ l.length) : l.Perm r := by
  induction l generalizing r with
  | nil =>
    have e : r = [] := by simpa using len
    simp [e]
  | cons a l ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    have m : a ∈ r := sub (by simp)
    apply (List.perm_cons a).mpr ?_ |>.trans (List.perm_cons_erase m).symm
    exact ih nd (fun x hx => List.mem_erase_of_ne (fun (e : x=a) => ne (e ▸ hx)) |>.mpr
      (sub (by simp [hx]))) (by rw [List.length_erase_of_mem m]; simp at len; omega)

omit [DecidableEq Q] in
private theorem parity_perm (f : Q → Bool) {l r : List Q} (h : l.Perm r) :
    par f l = par f r := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [par,ih]
  | swap a b l =>
    simp [par]
    generalize f a = x
    generalize f b = y
    generalize par f l = z
    decide +revert
  | trans _ _ i j => exact i.trans j

omit [DecidableEq Q] in
private theorem parity_map (f : Q → Bool) (g : Q → Q) (l : List Q) :
    par f (l.map g) = par (f ∘ g) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [par,ih]

theorem countingOfImage (step : Q → A → Q) (R : List Q) (T : Q → Q)
    (nd : R.Nodup) (identity : ∀ x ∈ R, T x = x) (ontoR : ∀ x, T x ∈ R)
    (v : List A) (f : Q → Bool)
    (hit : par ((f ∘ T) ∘ act step v) R ≠ par (f ∘ T) R) :
    ∃ x ∈ R, ∃ y ∈ R, x ≠ y ∧ T (act step v x) = T (act step v y) := by
  apply Classical.byContradiction
  intro h
  let g := T ∘ act step v
  have inj (x y : Q) (hx : x ∈ R) (hy : y ∈ R) (he : g x = g y) : x = y :=
    Classical.byContradiction (fun hn => h ⟨x,hx,y,hy,hn,he⟩)
  have nr : (R.map g).Nodup := by
    unfold List.Nodup at *
    rw [List.pairwise_map]
    exact nd.imp_of_mem (fun hx hy hxy eq => hxy (inj _ _ hx hy eq))
  have pp : (R.map g).Perm R := perm_of_subset nr
    (fun x hx => by obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx; exact ontoR (act step v y))
    (by simp)
  have agree (l : List Q) (ident : ∀ x ∈ l, T x=x) : par (f ∘ T) l = par f l := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [par,par,show (f ∘ T) a = f a by simp [ident a (by simp)]]
      rw [ih (fun x hx => ident x (List.mem_cons_of_mem _ hx))]
  have eq := agree R identity
  rw [eq] at hit
  exact hit ((parity_map f g R).symm.trans (parity_perm f pp))

end Multi

namespace Multi
variable {Q A : Type} [DecidableEq Q]

/-- Derives the projected fold bound from the actual suffix action on the
recurrent states. The suffix maps all states into the image of those states
and acts injectively on them. A root can reach every pair touching the
accessible part, whose complement in the recurrent set has size at most one. -/
theorem phaseBound (step : Q → A → Q) (R E : List Q) (tail : List A)
    (nd : R.Nodup) (k : 2 ≤ R.length) (complement : ∀ x, x ∉ E ↔ x ∈ R)
    (image : ∀ x, ∃ y ∈ R, act step tail y = act step tail x)
    (inj : ∀ x ∈ R, ∀ y ∈ R, act step tail x = act step tail y → x = y)
    (w : List A) (s : Q) (reset : ∀ x, act step w x = s)
    (accessible : Q → Prop) (q : Q) (L : Nat)
    (uncovered : ∀ x ∈ R, ∀ y ∈ R, ¬accessible x → ¬accessible y → x=y)
    (arrival : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → accessible x →
      ∃ u : List A, u.length ≤ L ∧ act step u q=x ∧ ∃ z, act step u z=y) :
    ∃ a : List A, a.length ≤ L+E.length+1+tail.length ∧
      ∃ z, z ≠ q ∧ act step a q = act step a z := by
  let T := fun x => Classical.choose (image x)
  have prop x := Classical.choose_spec (image x)
  have id (x : Q) (hx : x ∈ R) : T x = x := inj _ (prop x).1 x hx (prop x).2
  apply theoremB step R T E (fun x hx => id x ((complement x).mp hx))
    (fun x hx => (complement x).mpr hx) nd k w s reset q L tail
  · intro x y h
    rw [← (prop x).2,← (prop y).2]
    exact congrArg (act step tail) h
  · exact countingOfImage step R T nd id (fun x => (prop x).1)
  · intro x hx y hy ne
    by_cases a : accessible x
    · obtain ⟨u,m,e,z,f⟩ := arrival x hx y hy ne a
      exact ⟨u,m,z,fun h => ne (e.symm.trans (h ▸ f)),Or.inl ⟨e,f⟩⟩
    · have b : accessible y := Classical.byContradiction (fun c => ne (uncovered x hx y hy a c))
      obtain ⟨u,m,e,z,f⟩ := arrival y hy x hx ne.symm b
      exact ⟨u,m,z,fun h => ne (f.symm.trans (h ▸ e)),Or.inr ⟨e,f⟩⟩

#print axioms phaseBound
end Multi
