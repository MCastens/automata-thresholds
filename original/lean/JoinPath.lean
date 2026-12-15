import OnePath
import Closed

namespace Alycon.Path
variable {n : Nat} {D : DFA n} (P : Path D)

noncomputable def idx (x : Fin n) := (P.onto x).choose
theorem idx_spec (x : Fin n) : P.idx x < n ∧ P.v (P.idx x) = x := (P.onto x).choose_spec
theorem iv (i : Nat) (h : i<n) : P.idx (P.v i) = i :=
  P.inj _ _ (P.idx_spec _).1 h (P.idx_spec _).2

def bit (a : Bool) : Int := if a=P.color 0 then 0 else 1

theorem bits (alt : ∀ i, P.color (i+1) ≠ P.color i) (i : Nat) :
    P.bit (P.color i) = (i:Int)%2 := by
  unfold bit
  by_cases h : i%2=0
  · rw [if_pos (P.parity i 0 (by omega))]; omega
  · rw [P.parity i 1 (by omega), if_neg (alt 0)]; omega

theorem same (alt : ∀ i, P.color (i+1) ≠ P.color i) (i : Nat) (b : Bool) :
    (i:Int)%2=P.bit b ↔ b=P.color i := by
  rw [← P.bits alt]
  unfold bit
  cases b <;> cases P.color i <;> cases P.color 0 <;> decide

noncomputable def chart (hn : 5 ≤ n) (alt : ∀ i, P.color (i+1) ≠ P.color i) :
    Closed.Chart D ((n:Int)-1) (P.idx (D (P.v 0) (P.color 1)))
      (P.idx (D (P.v (n-1)) (P.color (n-1)))) where
  pos x := P.idx x
  letter := P.bit
  bounds x := by have := (P.idx_spec x).1; omega
  bit b := by unfold bit; split <;> omega
  surj i hi h := ⟨P.v i.toNat,by rw [P.iv _ (by omega)]; omega⟩
  action x b := by
    obtain ⟨i,hi,rfl⟩ := P.onto x
    rw [P.iv _ hi]
    unfold Closed.move
    simp only [P.same alt]
    split
    · rename_i hb
      subst b
      split
      · have : i=n-1 := by omega
        rw [this]
      · rw [P.up _ (by omega),P.iv _ (by omega)]; omega
    · rename_i hb
      cases i with
      | zero =>
        have h := alt 0
        have he : b=P.color 1 := by
          cases b <;> cases e : P.color 1 <;> cases g : P.color 0 <;> simp_all
        rw [he,if_pos (by omega)]
      | succ i =>
        have h := alt i
        have he : b=P.color i := by
          cases b <;> cases e : P.color (i+1) <;> cases g : P.color i <;> simp_all
        rw [he,P.down _ hi,P.iv _ (by omega),if_neg (by omega)]; omega

def rev (_hn : 5 ≤ n) : Path D where
  v i := P.v (n-1-i)
  color i := P.color ((n+i)%2)
  inj i j hi hj e := by have := P.inj _ _ (by omega) (by omega) e; omega
  onto x := by
    obtain ⟨i,hi,rfl⟩ := P.onto x
    exact ⟨n-1-i,by omega,by congr 1;omega⟩
  parity i j h := P.parity _ _ (by omega)
  down i hi := by
    rw [P.parity _ (n-1-(i+1)) (by omega),P.up _ (by omega)]
    congr 1; omega
  up i hi := by
    rw [P.parity _ (n-1-(i+1)) (by omega),show n-1-i=n-1-(i+1)+1 by omega,P.down _ (by omega)]
