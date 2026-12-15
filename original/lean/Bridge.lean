import Automata
import Potentials
namespace Physical
open Alycon

structure Family where
  m : Nat
  h : Nat
  hm : 5 ≤ m
  hh : h ≤ 1

namespace Family
variable (f : Family)
abbrev n := 2*f.m+f.h
def point (x : Fin f.n) : Point :=
  if x.val < f.m then (false, x.val) else (true, (x.val : Int) - f.m)

theorem ok (x : Fin f.n) : valid f.m f.h (f.point x) := by
  have h := x.isLt
  unfold n at h
  unfold point
  split <;> simp [valid,size] <;> omega

theorem inj {x y : Fin f.n} (e : f.point x = f.point y) : x = y := by
  apply Fin.ext
  unfold point at e
  split at e <;> split at e <;> simp at e <;> omega

theorem onto (p : Point) (hp : valid f.m f.h p) : ∃ x, f.point x = p := by
  rcases p with ⟨_|_,r⟩ <;> simp [valid,size] at hp
  · refine ⟨⟨r.toNat,by unfold n; omega⟩,?_⟩
    unfold point
    simp [show r.toNat < f.m by omega]; omega
  · refine ⟨⟨f.m+r.toNat,by unfold n; omega⟩,?_⟩
    unfold point
    rw [if_neg (by simp)]; simp; omega

def digit (b : Bool) : Int := if b then 1 else 0

theorem step_ok (p : Point) (hp : valid f.m f.h p) (b : Bool) :
    valid f.m f.h (step f.m f.h (digit b) p) := by
  have := f.hm
  have := f.hh
  rcases p with ⟨_|_,r⟩ <;> simp [valid,size] at hp <;>
    simp [step,extra,size] <;> repeat' first | split | (simp [valid,size,extra] <;> repeat' first | split | omega)

noncomputable def machine : DFA f.n := fun x b =>
  (f.onto _ (f.step_ok _ (f.ok x) b)).choose

theorem act (x : Fin f.n) (b : Bool) :
    f.point (f.machine x b) = step f.m f.h (digit b) (f.point x) :=
  (f.onto _ (f.step_ok _ (f.ok x) b)).choose_spec

theorem exec (x : Fin f.n) (w : Word) :
    f.point (Alycon.run f.machine x w) = Physical.run f.m f.h (f.point x) w := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih =>
    rw [Alycon.run, ih, f.act, Physical.run]; rfl

def root : Fin f.n := ⟨f.m, by have := f.hm; unfold n; omega⟩

theorem root_eq : f.point f.root = (true,0) := by simp [point,root]

end Family
end Physical
