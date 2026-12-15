import PhysicalStructure
import Bridge
open Alycon
namespace Physical.Family
variable (f : Family)
def encode (p : Fin f.n × Bool) : Point × Int := (f.point p.1, digit p.2)

theorem encode_inj {p q : Fin f.n × Bool} (he : f.encode p = f.encode q) : p = q := by
  rcases p with ⟨x,b⟩
  rcases q with ⟨y,c⟩
  simp [encode] at he
  have := f.inj he.1
  subst y
  cases b <;> cases c <;> simp_all [digit]

theorem gates_exist (i : Bool) : ∃ p, f.encode p = gate f.m f.h i := by
  have := f.hm
  have ht : valid f.m f.h (terminal f.m f.h i) := by
    cases i <;> simp [valid,size,terminal] <;> omega
  obtain ⟨x,hx⟩ := f.onto _ ht
  let c := color f.m f.h i (size f.m f.h i - 1)
  have hc : c = 0 ∨ c = 1 := by unfold c color; omega
  rcases hc with h|h
  · exact ⟨(x,false),Prod.ext hx h.symm⟩
  · exact ⟨(x,true),Prod.ext hx h.symm⟩

theorem gate_iff (p : Fin f.n × Bool) : Defect f.machine p ↔
    f.encode p = gate f.m f.h false ∨ f.encode p = gate f.m f.h true := by
  have := f.hm
  have := f.hh
  rcases p with ⟨x,b⟩
  change f.machine (f.machine x b) b ≠ x ↔ _
  have injiff (y : Fin f.n) : y = x ↔ f.point y = f.point x :=
    ⟨fun e => congrArg _ e, f.inj⟩
  unfold Ne
  rw [injiff,f.act,f.act]
  have hv := f.ok x
  simp only [encode]
  generalize f.point x = q at hv ⊢
  rcases q with ⟨i,z⟩
  have hc : 0 ≤ digit b ∧ digit b ≤ 1 := by cases b <;> decide
  have spec := gate_spec (by omega) (by omega) i z _ hv hc
  unfold Ne at spec
  rw [spec]
  cases i <;> simp [gate,terminal] <;> intro e <;> rw [e]

theorem twoDefects : TwoDefects f.machine := by
  obtain ⟨p,hp⟩ := f.gates_exist false
  obtain ⟨q,hq⟩ := f.gates_exist true
  refine ⟨p,q,?_,?_⟩
  · intro e
    subst q
    rw [hp] at hq
    simp [gate,terminal] at hq
  · intro r
    rw [gate_iff,← hp,← hq]
    exact or_congr ⟨f.encode_inj, congrArg _⟩ ⟨f.encode_inj, congrArg _⟩
#print axioms twoDefects
end Physical.Family
