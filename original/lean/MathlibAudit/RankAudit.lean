import Automata
import Mathlib.Data.Finset.Card

namespace Alycon
variable {n : Nat} (D : DFA n)
def imageOf (s : Finset (Fin n)) (w : Word) := s.image (fun x => run D x w)

theorem post_rank (s : Finset (Fin n)) (u v : Word) :
    (imageOf D s (u ++ v)).card ≤ (imageOf D s u).card := by
  have eq : imageOf D s (u ++ v) = imageOf D (imageOf D s u) v := by
    simp [imageOf, Finset.image_image, run_append, Function.comp_def]
  rw [eq]
  exact Finset.card_image_le

theorem prefix_fiber (x y : Fin n) (u v : Word) (h : run D x u = run D y u) :
    run D x (u ++ v) = run D y (u ++ v) := by
  rw [run_append, run_append, h]

#print axioms post_rank
#print axioms prefix_fiber
end Alycon
