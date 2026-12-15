import Projection
import FiniteOrbit
namespace Multi
open Return FiniteOrbit
variable {Q A I : Type}
variable (step : Q → A → Q) (advance : I → I) (letter : I → A)

def phaseStep (s : I × Q) := (advance s.1, step s.2 (letter s.1))
def periodicWord (i : I) : Nat → List A
| 0 => []
| n+1 => periodicWord i n ++ [letter (it advance i n)]

theorem periodRun (i : I) (x : Q) (n : Nat) :
    it (phaseStep step advance letter) (i,x) n =
      (it advance i n, act step (periodicWord advance letter i n) x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [it,ih,phaseStep,act,periodicWord]

theorem injectiveClock (inj : ∀ a b, advance a=advance b → a=b) (n : Nat) (x y : I)
    (e : it advance x n = it advance y n) : x=y := by
  induction n with
  | zero => exact e
  | succ n ih => exact ih (inj _ _ e)

/-- An instruction segment transports the recurrent states bijectively onto
those of its ending phase. In particular this recovers a distinct partner. -/
theorem periodicTransport (inj : ∀ a b, advance a=advance b → a=b)
    (i : I) (n : Nat) (y : Q) (h : recurrent (phaseStep step advance letter) (it advance i n,y)) :
    ∃ x, recurrent (phaseStep step advance letter) (i,x) ∧
      act step (periodicWord advance letter i n) x = y := by
  obtain ⟨⟨j,x⟩,hx,e⟩ := preimage (phaseStep step advance letter) _ n h
  rw [periodRun] at e
  have ph := congrArg Prod.fst e
  have st := congrArg Prod.snd e
  obtain rfl := injectiveClock advance inj n j i ph
  exact ⟨x,hx,st⟩

theorem periodicInj (i : I) (x y : Q) (n : Nat)
    (hx : recurrent (phaseStep step advance letter) (i,x))
    (hy : recurrent (phaseStep step advance letter) (i,y))
    (e : act step (periodicWord advance letter i n) x =
      act step (periodicWord advance letter i n) y) : x=y := by
  have h := recurrentInj (phaseStep step advance letter) n hx hy (by rw [periodRun,periodRun,e])
  exact congrArg Prod.snd h

def accessible (q : Q) (L : Nat) (i : I) (x : Q) :=
    ∃ j n, n ≤ L ∧ it advance j n = i ∧ act step (periodicWord advance letter j n) q = x

theorem periodLength (i : I) (n : Nat) : (periodicWord advance letter i n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [periodicWord,ih]

theorem actualPhaseBound [DecidableEq Q]
    (inj : ∀ a b, advance a=advance b → a=b)
    (i : I) (R E : List Q) (D : Nat) (nd : R.Nodup) (k : 2≤R.length)
    (recurrentList : ∀ x, x ∈ R ↔ recurrent (phaseStep step advance letter) (i,x))
    (complement : ∀ x, x ∉ E ↔ x ∈ R)
    (allEnter : ∀ x, recurrent (phaseStep step advance letter) (it (phaseStep step advance letter) (i,x) D))
    (w : List A) (s : Q) (reset : ∀ x, act step w x = s)
    (q : Q) (L : Nat) (allButOne : ∀ x ∈ R, ∀ y ∈ R,
       ¬accessible step advance letter q L i x → ¬accessible step advance letter q L i y → x=y) :
    ∃ a : List A, a.length ≤ L+E.length+1+D ∧
      ∃ z, z ≠ q ∧ act step a q = act step a z := by
  have h := phaseBound step R E (periodicWord advance letter i D) nd k complement
  have hImage (x : Q) :
      ∃ y ∈ R, act step (periodicWord advance letter i D) y =
        act step (periodicWord advance letter i D) x := by
    have e := allEnter x
    rw [periodRun] at e
    obtain ⟨y,hy,eq⟩ := periodicTransport step advance letter inj _ _ _ e
    exact ⟨y,(recurrentList y).mpr hy,eq⟩
  have injective (x : Q) (hx : x ∈ R) (y : Q) (hy : y ∈ R) :=
    periodicInj step advance letter i x y D ((recurrentList x).mp hx) ((recurrentList y).mp hy)
  obtain ⟨a,ha,hz⟩ := h hImage injective w s reset (accessible step advance letter q L i) q L allButOne (by
    intro x _ y hy _ a
    obtain ⟨j,n,l,e,f⟩ := a
    have cyc := (recurrentList y).mp hy
    rw [← e] at cyc
    obtain ⟨z,_,e'⟩ := periodicTransport step advance letter inj j n y cyc
    exact ⟨periodicWord advance letter j n,by rwa [periodLength],f,z,e'⟩)
  exact ⟨a,by simpa [periodLength] using ha,hz⟩

theorem boundedEntry (phases : List I) (holes : I → List Q)
    (full : ∀ i, i ∈ phases) (h : Nat) (len : ∀ i, (holes i).length=h)
    (complete : ∀ i x, ¬recurrent (phaseStep step advance letter) (i,x) → x ∈ holes i)
    (i : I) (x : Q) :
    recurrent (phaseStep step advance letter)
      (it (phaseStep step advance letter) (i,x) (phases.length*h)) := by
  let transientList := phases.flatMap (fun j => (holes j).map (j,·))
  have count : transientList.length=phases.length*h := by
    dsimp [transientList]
    clear full
    induction phases with
    | nil => simp
    | cons j l ih => simp [ih,len,Nat.succ_mul,Nat.add_comm]
  rw [←count]
  apply enters
  intro n nn
  generalize eq : it (phaseStep step advance letter) (i,x) n = p at nn ⊢
  obtain ⟨j,y⟩ := p
  exact List.mem_flatMap.mpr ⟨j,full j,List.mem_map.mpr ⟨y,complete j y nn,rfl⟩⟩

theorem phasePairCover
    (inj : ∀ a b, advance a=advance b → a=b) (q : Q) (L : Nat)
    (missing : List (Q×Q)) (sync : ∃ w : List A, ∀ x y, act step w x = act step w y)
    (cover : ∀ x y, x ≠ y →
      (x,y) ∈ missing ∨ (y,x) ∈ missing ∨
      (∃ i, accessible step advance letter q L i x ∧ recurrent (phaseStep step advance letter) (i,y)) ∨
      (∃ i, accessible step advance letter q L i y ∧ recurrent (phaseStep step advance letter) (i,x)))
    (inhabited : ∃ i x y, x ≠ y ∧ accessible step advance letter q L i x ∧
      recurrent (phaseStep step advance letter) (i,y)) :
    ∃ z, z≠q ∧ ∃ w : List A, w.length ≤ L+missing.length+1 ∧ act step w q=act step w z := by
  have reach (x y : Q) (ne : x ≠ y) (i : I) (a : accessible step advance letter q L i x)
      (r : recurrent (phaseStep step advance letter) (i,y)) : Cover.reach step q L x y := by
    obtain ⟨j,n,l,e,f⟩ := a
    rw [←e] at r
    obtain ⟨z,_,g⟩ := periodicTransport step advance letter inj j n y r
    exact ⟨z,fun h => ne (f.symm.trans (h ▸ g)),periodicWord advance letter j n,by rwa [periodLength],f,g⟩
  obtain ⟨w,merge⟩ := sync
  obtain ⟨i,x,y,ne,a,r⟩ := inhabited
  apply Cover.bound step q L missing _ x y (reach x y ne i a r) w (merge x y)
  intro a b ne
  rcases cover a b ne with m|m|⟨i,c,d⟩|⟨i,c,d⟩
  · exact Or.inl m
  · exact Or.inr (Or.inl m)
  · exact Or.inr (Or.inr (Or.inl (reach a b ne i c d)))
  · exact Or.inr (Or.inr (Or.inr (reach b a ne.symm i c d)))

#print axioms boundedEntry
#print axioms phasePairCover
#print axioms periodicTransport
#print axioms actualPhaseBound
end Multi
