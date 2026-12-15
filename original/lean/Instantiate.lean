import Bridge
import Sync
namespace Physical.Family
open Alycon
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
variable (f : Family)
def E := extra f.m f.h
def L : Int := f.m+1-(f.h:Int)+f.E
def period : Int := 2*f.L+2*f.h+2
def offset : Int := 1-2*(f.h:Int)+2*f.E
def baseH (p : Point) : Int := if p.1 then f.L else 0
def raw (p : Point) (b : Bool) : Int :=
  let s := if p.1 then (if f.h=1 then 0 else ((f.m:Int)-1)%2) else 0
  let z := if (p.2+s)%2=digit b then p.2+1 else -p.2
  if p.1 then f.L+2+f.E+z else f.E-(f.h:Int)+z
def depth (p : Point) (b : Bool) := (f.baseH p - f.raw p b).toNat
theorem ep : 0 ≤ f.E ∧ f.E ≤ 1 := by
  have := f.hh
  unfold E extra
  split <;> omega
theorem lp : 0 < f.L ∧ f.L < f.period := by
  have := f.ep
  have := f.hh
  have := f.hm
  unfold period L
  omega
theorem point_par (p : Point) (b : Bool) :
    (f.raw p b - (f.E-(f.h:Int)+1+digit b)) % 2 = 0 := by
  have := f.hh
  rcases p with ⟨_|_,r⟩ <;> cases b <;> simp [raw,L,E,extra,digit] <;>
    repeat' first | omega | split
theorem point_range (p : Point) (b : Bool) (hp : valid f.m f.h p) (hd : f.depth p b = 0) :
    0 ≤ f.raw p b ∧ f.raw p b < f.period ∧ (f.raw p b < f.L ↔ p.1 = false) := by
  have := f.lp
  have := f.ep
  have := f.hh
  unfold depth at hd
  unfold period L
  rcases p with ⟨_|_,r⟩ <;> simp [raw,baseH,L,valid,size] at hp hd ⊢ <;>
    split <;> omega
theorem point_advance (p : Point) (b : Bool) (hp : valid f.m f.h p) :
    let q := step f.m f.h (digit b) p
    (f.raw q (!b) = f.raw p b + 1 ∨ (f.raw q (!b) = 0 ∧ f.raw p b + 1 = f.period)) ∧
    f.depth q (!b) = f.depth p b - 1 := by
  have := f.hm
  have := f.hh
  rcases p with ⟨_|_,r⟩ <;> cases b <;>
    simp [valid,size] at hp <;>
    simp only [step,size,digit,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] <;>
    (repeat' split) <;>
    simp [depth,baseH,raw,period,L,E,size,extra,digit] <;>
    repeat' first | omega | split

theorem point_inj (p q : Point) (b : Bool) (hp : valid f.m f.h p) (hq : valid f.m f.h q)
    (same : p.1 = q.1) (hr : f.raw p b = f.raw q b) : p=q := by
  rcases p with ⟨i,r⟩
  rcases q with ⟨j,s⟩
  change i = j at same
  subst j
  cases i <;> simp [raw,valid,size] at hp hq hr ⊢ <;>
    split at hr <;> split at hr <;> omega

theorem point_flip (p : Point) (b : Bool) :
    f.raw p (!b) + f.raw p b =
    f.offset + (if p.1 then 2 + f.period else 0) := by
  rcases p with ⟨_|_,r⟩ <;> cases b <;>
    simp [raw,digit,offset,period] <;> repeat' first | omega | split

noncomputable def arcs : Arcs f.machine where
  P := f.period
  A := f.L
  C := f.offset
  δ := 2
  left := f.lp.1
  right := f.lp.2
  h x := f.raw (f.point x)
  d x := f.depth (f.point x)
  parity x y b := by
    have := f.point_par (f.point x) b
    have := f.point_par (f.point y) b
    omega
  inc x b := by
    rw [f.act]
    rcases (f.point_advance _ b (f.ok x)).1 with h|⟨l,r⟩
    · rw [h]
    · rw [l,r,Int.emod_self,Int.zero_emod]
  step x b := by
    rw [f.act]
    exact (f.point_advance _ b (f.ok x)).2
  unique x y b dx dy e := by
    obtain ⟨u,v,c⟩ := f.point_range _ b (f.ok x) dx
    obtain ⟨r,s,g⟩ := f.point_range _ b (f.ok y) dy
    rw [Int.emod_eq_of_lt u v,Int.emod_eq_of_lt r s] at e
    rw [e] at c
    apply f.inj
    apply f.point_inj _ _ b (f.ok x) (f.ok y) _ e
    have t := c.symm.trans g
    cases l : (f.point x).1 <;> cases r : (f.point y).1 <;> simp [l,r] at t ⊢
  flip x b dx := by
    obtain ⟨u,v,c⟩ := f.point_range _ b (f.ok x) dx
    simp only [Int.emod_eq_of_lt u v,c]
    have g := f.point_flip (f.point x) b
    cases z : (f.point x).1 <;> simp [z] at g ⊢
    · rw [show f.raw (f.point x) (!b) = f.offset - f.raw (f.point x) b by omega]
    · rw [show f.raw (f.point x) (!b) = f.offset + 2 - f.raw (f.point x) b + f.period by omega,
          Int.add_emod_self]
theorem synchronizing : Sync f.machine := f.arcs.delta_two rfl
#print axioms synchronizing
end Physical.Family
