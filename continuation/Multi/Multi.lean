import Std
namespace Multi
variable {Q A : Type}
def add (f g : Q → Bool) := fun x => f x ^^ g x

-- A descending chain with m strict steps. Its last space can interpolate
-- arbitrary values outside a list of h exceptional coordinates.
theorem chain (S : Nat → (Q → Bool) → Prop)
    (down : ∀ i j, i ≤ j → ∀ f, S j f → S i f)
    (closed : ∀ i f g, S i f → S i g → S i (add f g))
    (m : Nat) (E : List Q)
    (extn : ∀ f : Q → Bool, ∃ g, S m g ∧ ∀ x, x ∉ E → f x = g x)
    (strict : ∀ i, i < m → ∃ f, S i f ∧ ¬ S (i+1) f) :
    m ≤ E.length := by
  classical
  induction m generalizing E with
  | zero => omega
  | succ m ih =>
    obtain ⟨p,hp,hn⟩ := strict m (by omega)
    obtain ⟨g,hg,agree⟩ := extn p
    have ex : ∃ x ∈ E, p x ≠ g x := by
      apply Classical.byContradiction
      intro h
      apply hn
      have eq : p = g := by
        funext x
        by_cases b : x ∈ E
        · exact Classical.byContradiction (fun d => h ⟨x,b,d⟩)
        exact agree x b
      exact eq.symm ▸ hg
    obtain ⟨x,hx,ne⟩ := ex
    have he : ∀ f : Q → Bool, ∃ g, S m g ∧ ∀ y, y ∉ E.erase x → f y = g y := by
      intro f
      obtain ⟨u,hu,a⟩ := extn f
      by_cases b : f x = u x
      · refine ⟨u,down _ _ (by omega) _ hu,?_⟩
        intro y hy
        by_cases eq : y = x
        · exact eq.symm ▸ b
        exact a y (by simpa [List.mem_erase_of_ne eq] using hy)
      refine ⟨add u (add p g),closed _ _ _ (down _ _ (by omega) _ hu)
        (closed _ _ _ hp (down _ _ (by omega) _ hg)),?_⟩
      intro y hy
      by_cases eq : y = x
      · subst y
        unfold add
        revert b ne
        generalize f x = v
        generalize u x = w
        generalize p x = r
        generalize g x = s
        decide +revert
      have ny : y ∉ E := by simpa [List.mem_erase_of_ne eq] using hy
      simp [add, a y ny, agree y ny]
    have := ih _ he (fun i hi => strict i (by omega))
    rw [List.length_erase_of_mem hx] at this
    have : 0 < E.length := List.length_pos_of_mem hx
    omega

def par (f : Q → Bool) : List Q → Bool
  | [] => false
  | x::xs => f x ^^ par f xs

theorem linear (f g : Q → Bool) (xs : List Q) :
    par (add f g) xs = (par f xs ^^ par g xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [par, ih, add]
    generalize f x = a
    generalize g x = b
    generalize par f xs = c
    generalize par g xs = d
    decide +revert

variable (step : Q → A → Q) (R : List Q)
def act (w : List A) (x : Q) := w.foldl step x

def stable (i : Nat) (f : Q → Bool) :=
  ∀ w : List A, w.length ≤ i → par (f ∘ act step w) R = par f R

theorem descend (i j : Nat) (le : i ≤ j) (f : Q → Bool)
    (h : stable step R j f) : stable step R i f :=
  fun w b => h w (Nat.le_trans b le)

theorem plus (i : Nat) (f g : Q → Bool)
    (hf : stable step R i f) (hg : stable step R i g) :
    stable step R i (add f g) := by
  intro w hw
  change par (add (f ∘ act step w) (g ∘ act step w)) R = _
  rw [linear, linear, hf w hw, hg w hw]

theorem extend (i : Nat)
    (same : ∀ f, stable step R i f → stable step R (i+1) f)
    (w : List A) (f : Q → Bool) (hf : stable step R i f) :
    par (f ∘ act step w) R = par f R := by
  rw [← List.reverse_reverse w]
  generalize w.reverse = z
  induction z generalizing f with
  | nil => rfl
  | cons a w ih =>
    rw [List.reverse_cons]
    have one := same f hf [a] (by simp)
    have aux : ∀ u : List A,
        f ∘ act step (u ++ [a]) = (f ∘ act step [a]) ∘ act step u := by
      intro u
      funext x
      simp [act]
    rw [aux, ih, one]
    intro u hu
    rw [← aux, one]
    exact same f hf _ (by simp; omega)

-- T is a retraction onto R after relabelling its image.
theorem escape (T : Q → Q) (E : List Q)
    (fixes : ∀ x, x ∉ E → T x = x)
    (w : List A) (p : Q → Bool)
    (hit : par ((p ∘ T) ∘ act step w) R ≠ par (p ∘ T) R) :
    ∃ v : List A, v.length ≤ E.length+1 ∧
      ∃ f : Q → Bool, par ((f ∘ T) ∘ act step v) R ≠ par (f ∘ T) R := by
  apply Classical.byContradiction
  intro no
  have extn : ∀ f : Q → Bool, ∃ g, stable step R (E.length+1) g ∧
      ∀ x, x ∉ E → f x = g x := by
    intro f
    refine ⟨f ∘ T, ?_, fun x hx => by simp [fixes x hx]⟩
    intro v hv
    exact Classical.byContradiction (fun h => no ⟨v,hv,f,h⟩)
  have strict : ∀ i, i < E.length+1 →
      ∃ f, stable step R i f ∧ ¬ stable step R (i+1) f := by
    intro i hi
    apply Classical.byContradiction
    intro h
    have same : ∀ f, stable step R i f → stable step R (i+1) f :=
      fun f hf => Classical.byContradiction fun e => h ⟨f,hf,e⟩
    apply hit
    apply extend step R i same
    intro v hv
    exact Classical.byContradiction (fun e => no ⟨v,by omega,p,e⟩)
  have := chain _ (descend step R) (plus step R) _ _ extn strict
  omega

theorem zeroPar (f : Q → Bool) (l : List Q) (z : ∀ x ∈ l, f x = false) :
    par f l = false := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp [par,z a (by simp), ih (fun x h => z x (by simp [h]))]

theorem theoremB [DecidableEq Q] (T : Q → Q) (E : List Q)
    (fixes : ∀ x, x ∉ E → T x = x)
    (disj : ∀ x ∈ R, x ∉ E)
    (nd : R.Nodup) (k : 2 ≤ R.length)
    (w : List A) (s : Q) (reset : ∀ x, act step w x = s)
    (q : Q) (L : Nat) (tail : List A)
    (project : ∀ x y, T x = T y → act step tail x = act step tail y)
    (counting : ∀ (v : List A) (f : Q → Bool),
      par ((f ∘ T) ∘ act step v) R ≠ par (f ∘ T) R →
      ∃ x ∈ R, ∃ y ∈ R, x ≠ y ∧ T (act step v x) = T (act step v y))
    (transport : ∀ x ∈ R, ∀ y ∈ R, x ≠ y →
      ∃ u : List A, u.length ≤ L ∧ ∃ z, z ≠ q ∧
      ((act step u q = x ∧ act step u z = y) ∨
       (act step u q = y ∧ act step u z = x))) :
    ∃ a : List A, a.length ≤ L + E.length + 1 + tail.length ∧
      ∃ z, z ≠ q ∧ act step a q = act step a z := by
  have pick : ∃ t ∈ R, t ≠ T s := by
    match R with
    | [] => simp at k
    | [a] => simp at k
    | a::b::l =>
      by_cases h : a = T s
      · refine ⟨b,by simp,?_⟩
        simp at nd
        exact fun e => nd.1.1 (h.trans e.symm)
      exact ⟨a,by simp,h⟩
  obtain ⟨t,ht,ne⟩ := pick
  let p := fun x => decide (t = x)
  have onR : ∀ x ∈ R, (p ∘ T) x = decide (t = x) :=
    fun x hx => by simp [p, fixes x (disj x hx)]
  have single : ∀ l : List Q, l.Nodup → t ∈ l →
      (∀ x ∈ l, (p ∘ T) x = decide (t = x)) → par (p ∘ T) l = true := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro d m e
      obtain ⟨n,d⟩ := List.nodup_cons.mp d
      have e' := fun x (hx : x ∈ l) => e x (by simp [hx])
      rw [par,e a (by simp)]
      by_cases eq : t = a
      · rw [zeroPar _ l (fun x hx => by
          rw [e' x hx]
          exact decide_eq_false fun h => n (eq ▸ h.symm ▸ hx))]
        simp [eq]
      simp [eq, ih d (by simpa [eq] using m) e']
  have hit : par ((p ∘ T) ∘ act step w) R ≠ par (p ∘ T) R := by
    rw [single R nd ht onR, zeroPar _ R (fun x _ => by simp [reset,p,ne])]
    decide
  obtain ⟨v,hv,f,hf⟩ := escape step R T E fixes w p hit
  obtain ⟨x,hx,y,hy,d,e⟩ := counting v f hf
  obtain ⟨u,hu,z,hz,h⟩ := transport x hx y hy d
  refine ⟨u ++ v ++ tail,by simp; omega,z,hz,?_⟩
  have j := project _ _ e
  rcases h with ⟨b,c⟩ | ⟨b,c⟩
  · simp only [act,List.foldl_append] at *
    rw [b,c,j]
  · simp only [act,List.foldl_append] at *
    rw [b,c,j]

#print axioms theoremB
end Multi
