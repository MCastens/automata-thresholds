import Family
import Automata
namespace Torus
open Alycon
variable (d : Params)

def encode (x : Q d) : Fin (d.p*d.p) :=
  ⟨x.1.val+x.2.val*d.p,by
    have a := x.1.isLt
    have b := x.2.isLt
    have c := Nat.mul_le_mul_right d.p (show x.2.val+1≤d.p by omega)
    rw [Nat.add_mul, Nat.one_mul] at c
    omega⟩

def decode (x : Fin (d.p*d.p)) : Q d :=
  have pos : 0 < d.p := by have := d.p4; omega
  (⟨x.val%d.p,Nat.mod_lt _ pos⟩,⟨x.val/d.p,(Nat.div_lt_iff_lt_mul pos).mpr x.isLt⟩)

theorem decodeEncode (x : Q d) : decode d (encode d x) = x := by
  have hp : 0<d.p := by have := d.p4; omega
  apply Prod.ext <;> apply Fin.ext
  · simp [decode,encode,Nat.mod_eq_of_lt x.1.isLt]
  · simp [decode,encode,Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt x.1.isLt]

theorem encodeDecode (x : Fin (d.p*d.p)) : encode d (decode d x) = x := by
  apply Fin.ext
  change x.val%d.p+x.val/d.p*d.p=x.val
  rw [Nat.mul_comm (x.val/d.p), Nat.mod_add_div]

def machine : Alycon.DFA (d.p*d.p) := fun x a => encode d (step d a (decode d x))

theorem bridge (x : Q d) (w : Alycon.Word) :
    Alycon.run (machine d) (encode d x) w = encode d (Torus.run d w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    change Alycon.run (machine d) (encode d (step d a (decode d (encode d x)))) w =
      encode d (Torus.run d w (step d a x))
    rw [decodeEncode,ih]

def root := encode d (pt d 0 0)

/-- Canonical Fin-state version on the very same DFA definitions as M2_iff. -/
theorem officialFamily :
    Alycon.Strong (machine d) ∧ Alycon.Sync (machine d) ∧
    Alycon.Threshold (machine d) (root d) ((d.p:Int)-d.K+2).toNat ∧
    ∀ v w : Alycon.Word, (v.length:Int) ≤ d.B →
      (1 ≤ (w.length:Int) ∧ (w.length:Int) ≤ d.K) → ∀ r,
        ¬ Alycon.Merges (machine d) (root d) (v++power w r) := by
  obtain ⟨strong,reset,⟨best,bestLen,p,pne,h⟩,least,obstruct⟩ := family d
  refine ⟨?_,?_,⟨best,⟨?_,?_⟩,by omega⟩,?_⟩
  · intro x y
    obtain ⟨w,e⟩ := strong (decode d x) (decode d y)
    refine ⟨w,?_⟩
    conv => lhs; rw [← encodeDecode d x,bridge,e,encodeDecode]
  · obtain ⟨w,e⟩ := reset
    refine ⟨w,?_⟩
    intro x y
    calc
      Alycon.run (machine d) x w = encode d (Torus.run d w (decode d x)) := by
        rw [← bridge,encodeDecode]
      _ = encode d (Torus.run d w (decode d y)) := congrArg _ (e _ _)
      _ = Alycon.run (machine d) y w := by rw [← bridge,encodeDecode]
  · refine ⟨encode d p,?_ ,?_⟩
    · intro e
      exact pne (by simpa [root,decodeEncode] using congrArg (decode d) e)
    · rw [root,bridge,bridge,h]
  · intro v ⟨y,ne,e⟩
    have neq : decode d y ≠ pt d 0 0 := fun f => ne (by simpa [root,encodeDecode] using congrArg (encode d) f)
    have ey : Torus.run d v (decode d y) = Torus.run d v (pt d 0 0) := by
      rw [root,← encodeDecode d y,bridge,bridge] at e
      exact by simpa [decodeEncode] using congrArg (decode d) e.symm
    have := least v _ neq ey
    omega
  · intro v w hv hw r ⟨y,ne,e⟩
    have neq : decode d y ≠ pt d 0 0 := fun f => ne (by simpa [root,encodeDecode] using congrArg (encode d) f)
    apply obstruct v w hv hw r _ neq
    rw [root,← encodeDecode d y,bridge,bridge] at e
    simpa [decodeEncode] using congrArg (decode d) e.symm

#print axioms officialFamily
end Torus
