import Std

namespace Alycon
abbrev Word := List Bool
abbrev DFA (n : Nat) := Fin n → Bool → Fin n
variable {n : Nat} (D : DFA n)

def run (x : Fin n) : Word → Fin n
  | [] => x
  | a :: w => run (D x a) w

theorem run_append (x : Fin n) (u v : Word) :
    run D x (u ++ v) = run D (run D x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => exact ih (D x a)

def Strong : Prop := ∀ x y, ∃ w, run D x w = y
def Sync : Prop := ∃ w, ∀ x y, run D x w = run D y w
def Merges (q : Fin n) (w : Word) := ∃ x, x ≠ q ∧ run D q w = run D x w
def Shortest (q : Fin n) (w : Word) :=
  Merges D q w ∧ ∀ v, Merges D q v → w.length ≤ v.length
def Threshold (q : Fin n) (k : Nat) := ∃ w, Shortest D q w ∧ w.length = k
def rank (w : Word) := ((List.finRange n).map (fun x => run D x w)).eraseDups.length
def fiber (w : Word) (y : Fin n) := (List.finRange n).filter (fun x => run D x w == y)
def Defect (p : Fin n × Bool) := D (D p.1 p.2) p.2 ≠ p.1
def TwoDefects := ∃ p q, p ≠ q ∧ ∀ r, Defect D r ↔ r = p ∨ r = q

theorem threshold_unique {q : Fin n} {i j : Nat}
    (h : Threshold D q i) (k : Threshold D q j) : i = j := by
  obtain ⟨w, ⟨hw, lw⟩, rfl⟩ := h
  obtain ⟨v, ⟨hv, lv⟩, rfl⟩ := k
  exact Nat.le_antisymm (lw v hv) (lv w hw)

abbrev Pair (n : Nat) := Fin n × Fin n × Bool
def F (p : Pair n) : Pair n := (D p.1 p.2.2, D p.2.1 p.2.2, !p.2.2)
def J (p : Pair n) : Pair n := (p.1, p.2.1, !p.2.2)
theorem J_involutive (p : Pair n) : J (J p) = p := by simp [J]

inductive Trace : Pair n → Pair n → Word → Prop
  | done (p) : Trace p p []
  | advance {p q w} : Trace (F D p) q w → Trace p q (p.2.2 :: w)
  | reflect {p q w} : Trace (J p) q w → Trace p q w

theorem trace_sound {p q : Pair n} {w} (h : Trace D p q w) :
    run D p.1 w = q.1 ∧ run D p.2.1 w = q.2.1 := by
  induction h with
  | done => exact ⟨rfl,rfl⟩
  | advance _ ih => exact ih
  | reflect _ ih => exact ih

theorem trace_complete (p : Pair n) (w : Word) : ∃ q, Trace D p q w := by
  induction w generalizing p with
  | nil => exact ⟨p, .done p⟩
  | cons a w ih =>
    rcases p with ⟨x,y,b⟩
    obtain ⟨q,h⟩ := ih (F D (x,y,a))
    have t : Trace D (x,y,a) q (a::w) := .advance h
    refine ⟨q, ?_⟩
    cases a <;> cases b
    · exact t
    · exact .reflect t
    · exact .reflect t
    · exact t

structure Certificate (q : Fin n) (k : Nat) where
  safe : Pair n → Prop
  V : Pair n → Int
  initial : ∀ x, x ≠ q → safe (q,x,false) ∧ (k : Int) ≤ V (q,x,false)
  diag : ∀ p, safe p → p.1 = p.2.1 → V p = 0
  advance : ∀ p, safe p → safe (F D p) ∧ V p ≤ V (F D p) + 1
  reflect : ∀ p, safe p → safe (J p) ∧ V p = V (J p)

variable {q : Fin n} {k : Nat} (C : Certificate D q k)
include C in
theorem trace_bound {p r : Pair n} {w} (t : Trace D p r w) (s : C.safe p) :
    C.safe r ∧ C.V p ≤ C.V r + w.length := by
  induction t with
  | done => exact ⟨s, by simp⟩
  | @advance p r w _ ih =>
    obtain ⟨s',h⟩ := C.advance p s
    obtain ⟨sr,h'⟩ := ih s'
    exact ⟨sr, by simp only [List.length_cons]; omega⟩
  | @reflect p r w _ ih =>
    obtain ⟨s',h⟩ := C.reflect p s
    rw [h]
    exact ih s'

include C in
theorem lower_bound (w : Word) (hw : Merges D q w) : k ≤ w.length := by
  obtain ⟨x,hx,he⟩ := hw
  obtain ⟨r,t⟩ := trace_complete D (q,x,false) w
  obtain ⟨a,b⟩ := trace_sound D t
  obtain ⟨s,h⟩ := C.initial x hx
  obtain ⟨sr,h'⟩ := trace_bound D C t s
  have hr := C.diag r sr (a.symm.trans (he.trans b))
  omega

include C in
theorem exact_threshold (w : Word) (hw : Merges D q w) (len : w.length = k) :
    Threshold D q k := by
  exact ⟨w, ⟨hw, fun v hv => len.symm ▸ lower_bound D C v hv⟩, len⟩
#print axioms exact_threshold
end Alycon

namespace Alycon
variable {n : Nat} (D : DFA n)

/-- Connectivity by edges that reverse under the same letter. -/
inductive Rev : Fin n → Fin n → Prop
  | refl (x) : Rev x x
  | edge (x a) : D (D x a) a = x → Rev x (D x a)
  | symm {x y} : Rev x y → Rev y x
  | trans {x y z} : Rev x y → Rev y z → Rev x z

theorem exit_exists {x y : Fin n} {w : Word}
    (hw : run D x w = y) (h : ¬Rev D x y) :
    ∃ p, Defect D p ∧ Rev D x p.1 ∧ ¬Rev D x (D p.1 p.2) := by
  suffices ∀ (v : Word) (z : Fin n), Rev D x z → run D z v = y →
      ∃ p, Defect D p ∧ Rev D x p.1 ∧ ¬Rev D x (D p.1 p.2) from
    this w x (.refl _) hw
  intro v
  induction v with
  | nil =>
    intro z hz e
    change z = y at e
    exact (h (e ▸ hz)).elim
  | cons a v ih =>
    intro z hz e
    by_cases r : Rev D x (D z a)
    · exact ih _ r e
    · exact ⟨(z,a), fun t => r (.trans hz (.edge z a t)), hz, r⟩

/-- Either one reversible component, or two with one exit each. -/
theorem component_classification (sc : Strong D) (two : TwoDefects D) :
    (∀ x y, Rev D x y) ∨
    ∃ p q : Fin n × Bool,
      (∀ r, Defect D r ↔ r = p ∨ r = q) ∧
      ¬Rev D p.1 q.1 ∧
      (∀ z, Rev D z p.1 ∨ Rev D z q.1) ∧
      Rev D (D p.1 p.2) q.1 ∧ Rev D (D q.1 q.2) p.1 := by
  classical
  by_cases h : ∀ x y, Rev D x y
  · exact .inl h
  right
  simp only [Classical.not_forall] at h
  obtain ⟨x,y,h⟩ := h
  obtain ⟨u,hu⟩ := sc x y
  obtain ⟨v,hv⟩ := sc y x
  obtain ⟨p,hp,xp,ep⟩ := exit_exists D hu h
  obtain ⟨q,hq,yq,eq⟩ := exit_exists D hv (fun r => h (.symm r))
  have sep : ¬Rev D p.1 q.1 := fun r => h (.trans (.trans xp r) (.symm yq))
  have ne : p ≠ q := by intro e; subst q; exact sep (.refl _)
  obtain ⟨a,b,_,ab⟩ := two
  have all : ∀ r, Defect D r ↔ r = p ∨ r = q := by
    intro r
    rw [ab]
    rcases (ab p).mp hp with ha|ha <;> rcases (ab q).mp hq with hb|hb <;>
      rw [ha,hb] at ne ⊢ <;> first | exact (ne rfl).elim | exact Iff.rfl | exact or_comm
  have cover : ∀ z, Rev D z p.1 ∨ Rev D z q.1 := by
    intro z
    by_cases zp : Rev D z p.1
    · exact .inl zp
    obtain ⟨w,hw⟩ := sc z p.1
    obtain ⟨r,hr,zr,_⟩ := exit_exists D hw zp
    rcases (all r).mp hr with e|e
    · exact .inl (e ▸ zr)
    · exact .inr (e ▸ zr)
  refine ⟨p,q,all,sep,cover,?_,?_⟩
  · exact (cover _).resolve_left (fun r => ep (.trans xp (.symm r)))
  · exact (cover _).resolve_right (fun r => eq (.trans yq (.symm r)))

theorem only_one_reversible_letter (p : Fin n × Bool) (hp : Defect D p)
    (a : Bool) (ha : D (D p.1 a) a = p.1) : a = !p.2 := by
  have ne : a ≠ p.2 := fun e => hp (e ▸ ha)
  cases a <;> cases h : p.2 <;> simp_all
#print axioms component_classification
end Alycon
