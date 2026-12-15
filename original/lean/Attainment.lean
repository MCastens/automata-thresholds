import Words
import Bound
import Strong
import Defects
import Instantiate

open Alycon
namespace Physical.Family
theorem exactRoot (f : Family) : Threshold f.machine f.root (3*f.n/2-3) := by
  have hm := f.hm
  have hh := f.hh
  obtain ⟨p,w,hp,ne,eq,len⟩ := Physical.matching f.m f.h (by omega) (by omega)
  obtain ⟨x,hx⟩ := f.onto p hp
  have merge : Merges f.machine f.root w := by
    refine ⟨x, fun e => ne (hx.symm.trans (by rw [e, f.root_eq])), f.inj ?_⟩
    rw [f.exec, f.exec, f.root_eq, hx, eq]
  have size : w.length = 3*f.n/2-3 := by unfold n; omega
  exact ⟨w, ⟨merge, fun v hv => by rw [size]; exact f.bound v hv⟩, size⟩

theorem attained (n : Nat) (hn : 10 ≤ n) :
    ∃ (D : DFA n) (q : Fin n), Strong D ∧ Sync D ∧ TwoDefects D ∧
      Threshold D q (3*n/2-3) := by
  let f : Family := ⟨n/2,n%2,by omega,by omega⟩
  have e : n = f.n := by simp only [Family.n,f]; omega
  rw [e]
  exact ⟨f.machine,f.root,f.connected,f.synchronizing,f.twoDefects,f.exactRoot⟩

#print axioms attained
end Physical.Family
