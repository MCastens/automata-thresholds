import Fold
import FiniteOrbit
namespace Fold
open Return

def next (m : A) (p : Nat×Nat) := (1-p.1,m p.1 p.2)

theorem orbitSpec (m : A) (z t : Nat×Nat) (n : Nat) :
    t ∈ orbit m n z ↔ ∃ k, 0<k ∧ k≤n ∧ it (next m) z k=t := by
  induction n generalizing z with
  | zero => simp [orbit] <;> omega
  | succ n ih =>
    obtain ⟨i,x⟩ := z
    change t ∈ next m (i,x) :: orbit m n (next m (i,x)) ↔ _
    rw [List.mem_cons,ih]
    constructor
    · rintro (rfl|⟨k,h,l,e⟩)
      · exact ⟨1,by omega,by omega,rfl⟩
      · exact ⟨1+k,by omega,by omega,by simpa [Return.add,it] using e⟩
    · rintro ⟨k,h,l,e⟩
      by_cases one : k=1
      · subst k
        exact Or.inl e.symm
      · right
        exact ⟨k-1,by omega,by omega,by rw [←show 1+(k-1)=k by omega,Return.add] at e;exact e⟩

def phaseList := [0,1].flatMap fun i => Q.map fun x => (i,x)

theorem phaseList_len : phaseList.length = 14 := by decide +kernel

theorem phase_closed (m : A) (closed : ∀ x<7, ∀ i<2, m i x <7)
    (z : Nat × Nat) (h : z ∈ phaseList) :
    ∀ n, it (next m) z n ∈ phaseList := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    let p := it (next m) z n
    change p ∈ phaseList at ih
    change next m p ∈ phaseList
    obtain ⟨i,x⟩ := p
    simp [phaseList,Q,next] at ih ⊢
    have i2 : i < 2 := by omega
    have x7 : x<7 := by rcases ih with h|h <;> exact h.1
    have mlt := closed x x7 i i2
    by_cases e : i=0
    · exact Or.inr ⟨mlt,by omega⟩
    · exact Or.inl ⟨mlt,by omega⟩

theorem recurs_iff (m : A) (closed : ∀ x<7, ∀ i<2, m i x <7)
    (z : Nat×Nat) (mem : z ∈ phaseList) :
    recurs m z = true ↔ FiniteOrbit.recurrent (next m) z := by
  unfold recurs
  rw [List.contains_iff_mem,orbitSpec]
  constructor
  · rintro ⟨k,pos,_,e⟩
    exact ⟨k,pos,e⟩
  · intro h
    obtain ⟨k,pos,b,e⟩ := FiniteOrbit.boundedReturn (next m) phaseList
      (phase_closed m closed z mem) h
    exact ⟨k,pos,by simpa [phaseList_len] using b,e⟩

theorem tailExec (m : A) (i x d : Nat) (phase : i<2) :
    it (next m) (i,x) d = ((i+d)%2,run m x (tailW i d)) := by
  induction d with
  | zero =>
    have h : i%2=i := Nat.mod_eq_of_lt phase
    simp [it,tailW,run,h]
  | succ d ih =>
    have tails : tailW i (d+1) = tailW i d ++ [(i+d)%2] := by simp [tailW,List.range_succ]
    rw [it,ih,tails]
    simp [next,run]
    omega

theorem firstEntry (m : A) (closed : ∀ x<7, ∀ i<2, m i x<7)
    (i d : Nat) (phase : i<2)
    (enter : (Q.all fun x => recurs m ((i+d)%2,run m x (tailW i d))) = true)
    (least : (List.range d).any (fun t => Q.all fun x =>
      recurs m ((i+t)%2, run m x (tailW i t))) = false) :
    (∀ x<7, FiniteOrbit.recurrent (next m) (it (next m) (i,x) d)) ∧
    (∀ j<d, ∃ x<7, ¬FiniteOrbit.recurrent (next m) (it (next m) (i,x) j)) := by
  have mem (x : Nat) (small : x<7) : (i,x) ∈ phaseList := by
    simp [phaseList,Q]
    omega
  have rec (x j : Nat) (small : x<7) :
      recurs m ((i+j)%2,run m x (tailW i j)) = true ↔
        FiniteOrbit.recurrent (next m) (it (next m) (i,x) j) := by
    rw [←tailExec m i x j phase]
    exact recurs_iff m closed _ (phase_closed m closed _ (mem x small) j)
  constructor
  · intro x hx
    exact (rec x d hx).mp (List.all_eq_true.mp enter x (by simpa [Q] using hx))
  · intro j hj
    apply Classical.byContradiction
    intro none
    have all : (Q.all fun x => recurs m ((i+j)%2,run m x (tailW i j))) = true := by
      apply List.all_eq_true.mpr
      intro x hx
      have small : x<7 := by simpa [Q] using hx
      exact (rec x j small).mpr (Classical.byContradiction (fun no => none ⟨x,small,no⟩))
    have yes : (List.range d).any (fun t => Q.all fun x =>
        recurs m ((i+t)%2,run m x (tailW i t))) = true :=
      List.any_eq_true.mpr ⟨j,by simpa using hj,all⟩
    rw [least] at yes
    exact Bool.noConfusion yes

theorem boundedCycleOrbit (m : A) (closed : ∀ x<7, ∀ i<2, m i x<7)
    (z t : Nat×Nat) (mem : z ∈ phaseList) (rec : FiniteOrbit.recurrent (next m) z) :
    t ∈ orbit m 14 z ↔ ∃ n, it (next m) z n=t := by
  rw [orbitSpec]
  constructor
  · rintro ⟨n,_,_,e⟩
    exact ⟨n,e⟩
  · rintro ⟨n,e⟩
    obtain ⟨k,p,l,h⟩ := FiniteOrbit.boundedReach _ _ (phase_closed m closed z mem) rec n
    exact ⟨k,p,by simpa [phaseList_len] using l,h.trans e⟩

#print axioms boundedCycleOrbit
#print axioms orbitSpec
#print axioms recurs_iff
#print axioms firstEntry
end Fold
