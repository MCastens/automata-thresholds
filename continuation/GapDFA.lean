import Gap
import Automata
import FiniteOrbit
namespace Gap
open Alycon

def machine (M : Nat) : DFA (M+1) := fun x b =>
  ⟨step M x.val b,by
    have h := x.isLt
    cases b <;> simp [step] <;> first | omega | (split <;> omega)⟩

theorem runVal (M : Nat) (x : Fin (M+1)) (w : Word) :
    (Alycon.run (machine M) x w).val = Gap.run M w x.val := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih => exact ih (machine M x b)

def zero (M : Nat) : Fin (M+1) := ⟨0,by omega⟩

def anchoring (D : DFA (M+1)) (q : Fin (M+1)) (w : Word) :=
  ∃ p, p ≠ q ∧ Alycon.run D q w = p ∧ Alycon.run D p w = p

theorem properties {M : Nat} (h : 2 ≤ M) :
    Strong (machine M) ∧ Sync (machine M) ∧ Threshold (machine M) (zero M) 1 ∧
    (∃ w, w.length=M+1 ∧ anchoring (machine M) (zero M) w) ∧
    (∀ w, anchoring (machine M) (zero M) w → M+1≤w.length) ∧
    (∀ w, w.length≤M →
       Alycon.run (machine M) (Alycon.run (machine M) (zero M) w) w = zero M) := by
  let one : Fin (M+1) := ⟨1,by omega⟩
  have twice (w : Word) (l : w.length≤M) :
      Alycon.run (machine M) (Alycon.run (machine M) (zero M) w) w = zero M := by
    apply Fin.ext
    rw [runVal,runVal]
    exact recurrent w l
  have neutral (x : Fin (M+1)) : Alycon.run (machine M) x (List.replicate M false) = zero M := by
    apply Fin.ext
    rw [runVal,dec]
    have e := x.isLt
    change x.val-M=0
    omega
  refine ⟨?_,⟨_,fun x y => (neutral x).trans (neutral y).symm⟩,?_,?_,?_,twice⟩
  · intro x y
    refine ⟨List.replicate M false ++ true :: List.replicate (M-y.val) false,?_⟩
    rw [run_append,neutral]
    apply Fin.ext
    rw [runVal]
    change Gap.run M (List.replicate (M-y.val) false) M = y.val
    rw [dec]
    have e := y.isLt
    omega
  · refine ⟨[false],⟨⟨one,by intro e; exact Nat.noConfusion (congrArg Fin.val e),rfl⟩,?_⟩,rfl⟩
    intro w hw
    cases w with
    | nil => obtain ⟨_,n,e⟩ := hw; exact False.elim (n e.symm)
    | cons a w => simp
  · obtain ⟨w,l,e,f⟩ := attain h
    refine ⟨w,l,one,by intro e; exact Nat.noConfusion (congrArg Fin.val e),Fin.ext ?_,Fin.ext ?_⟩ <;> rw [runVal]
    · exact e
    · exact f
  · intro w ⟨p,ne,e,f⟩
    apply Classical.byContradiction
    intro hn
    have t := twice w (by omega)
    rw [e,f] at t
    exact ne t

def action (M : Nat) (w : Word) (x : Fin (M+1)) := Alycon.run (machine M) x w

theorem exactTransientCost {M : Nat} (h : 2 ≤ M) :
    (∃ w : Word, w.length=M+1 ∧ ¬FiniteOrbit.recurrent (action M w) (zero M) ∧
      FiniteOrbit.recurrent (action M w) (Return.it (action M w) (zero M) 1)) ∧
    (∀ w : Word, ¬FiniteOrbit.recurrent (action M w) (zero M) →
      ∀ d, 0<d → M+1 ≤ w.length*d) := by
  obtain ⟨_,_,_,⟨w,len,p,ne,e,f⟩,_,twice⟩ := properties h
  constructor
  · have stays (n : Nat) : Return.it (action M w) (zero M) (n+1) = p := by
      induction n with
      | zero => exact e
      | succ n ih => exact (congrArg (action M w) ih).trans f
    refine ⟨w,len,?_,⟨1,by decide,?_⟩⟩
    · rintro ⟨k,pos,ret⟩
      rw [show k=(k-1)+1 by omega,stays] at ret
      exact ne ret
    · change action M w (action M w (zero M)) = action M w (zero M)
      change action M w (zero M) = p at e
      rw [e]
      exact f
  · intro u transient d pos
    have long : M+1 ≤ u.length := by
      apply Classical.byContradiction
      intro short
      exact transient ⟨2,by decide,twice u (by omega)⟩
    exact Nat.le_trans long (Nat.le_mul_of_pos_right _ pos)

#print axioms properties
#print axioms exactTransientCost
end Gap
