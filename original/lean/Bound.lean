import Bridge

namespace Physical.Family
open Alycon
variable (f : Family)
theorem bound (w : Word) (hw : Merges f.machine f.root w) : 3*f.n/2-3 ≤ w.length := by
  obtain ⟨x,hx,he⟩ := hw
  have hm := f.hm
  have hh := f.hh
  have sep : f.point x ≠ (true,0) := fun e => hx (f.inj (e.trans f.root_eq.symm))
  have eq := congrArg f.point he
  rw [f.exec, f.exec, f.root_eq] at eq
  have b := Physical.lower f.m f.h (by omega) (by omega) _ (f.ok x) sep w eq
  unfold n
  omega

#print axioms bound
end Physical.Family
