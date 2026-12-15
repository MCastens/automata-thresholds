import Std
namespace Single
-- B is the large block. f sends B except z to one singleton.
-- The second point y just arrived from an initial point.
-- g moves z and maps B either inside B or to one point.
theorem shortPair {Q : Type} (B : Q → Prop) (f g : Q → Q) (z r : Q)
    (bz : B z) (bf : B (f z)) (byr : B (f r))
    (far : f r ≠ z) (far2 : g (f r) ≠ z)
    (move : g z ≠ z)
    (collapse : ∀ x y, B x → B y → x ≠ z → y ≠ z → f x = f y)
    (regular : (∀ x, B x → B (g x)) ∨ (∀ x y, B x → B y → g x = g y)) :
    f (f z) = f (f r) ∨ g (f z) = g (f r) ∨ f (g (f z)) = f (g (f r)) := by
  by_cases eq : f z = z
  · rw [eq]
    rcases regular with reg | one
    · exact Or.inr (Or.inr (collapse _ _ (reg _ bz) (reg _ byr) move far2))
    · exact Or.inr (Or.inl (one _ _ bz byr))
  · exact Or.inl (collapse _ _ bf byr eq far)
#print axioms shortPair
