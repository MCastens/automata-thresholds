import Bridge
import PhysicalStructure

namespace Physical.Family
open Alycon
variable (f : Family)

theorem realize {p q : Point} (r : Reach f.m f.h p q) (x : Fin f.n) (e : f.point x = p) :
    ∃ w, f.point (Alycon.run f.machine x w) = q := by
  induction r generalizing x with
  | refl => exact ⟨[],e⟩
  | edge p c hc =>
    have he : ∃ b, digit b = c := by
      by_cases h : c = 0
      · exact ⟨false,h.symm⟩
      · exact ⟨true,show (1:Int) = c by omega⟩
    obtain ⟨b,h⟩ := he
    exact ⟨[b],by simp [Alycon.run, f.act, h,e]⟩
  | trans _ _ a b =>
    obtain ⟨u,hu⟩ := a x e
    obtain ⟨v,hv⟩ := b _ hu
    exact ⟨u ++ v,by rw [run_append]; exact hv⟩

theorem connected : Strong f.machine := by
  intro x y
  have := f.hm
  have := f.hh
  obtain ⟨w,hw⟩ := f.realize (strongPhysical (by omega) (by omega) _ _ (f.ok x) (f.ok y)) x rfl
  exact ⟨w,f.inj hw⟩

#print axioms connected
end Physical.Family
