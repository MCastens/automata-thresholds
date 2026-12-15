import Lower
namespace Gap
set_option maxHeartbeats 4000000
variable {k t l e d x y u v b : Int} {c : Bool}
def run (k t l : Int) (x : Int) (w : List Bool) := w.foldl (fun z a => step k t l a z) x

theorem collision (p : Params k t l e) (hx : back k t l b x u) (hy : back k t l b x v)
    (hn : u ≠ v) : ok k t e 1 u v := by
  rcases p with ⟨_,_,_,_⟩
  have orr : (u = 0 ∧ v = 2*k-1) ∨ (v = 0 ∧ u = 2*k-1) ∨
      (u = -1 ∧ v = 2*k-2) ∨ (v = -1 ∧ u = 2*k-2) := by
    rcases hx with h | h | h | h | h | h | h | h <;>
      rcases hy with g | g | g | g | g | g | g | g <;> omega
  rcases orr with h|h|h|h
  · right; apply Box.A; omega
  · left; apply Box.A; omega
  · right; apply Box.U; omega
  · left; apply Box.U; omega

theorem relax (H : Box k t e d x y) (a : d ≤ b) : Box k t e b x y := by
  cases H with
  | A h => apply Box.A; omega
  | U h => apply Box.U; omega
  | T h => apply Box.T; omega
  | R h => apply Box.R; omega
  | D h => apply Box.D; omega
  | V h => apply Box.V; omega
  | H h => apply Box.H; omega
  | J h => apply Box.J; omega
  | S h => apply Box.S; omega

theorem cert (p : Params k t l e) (w : List Bool) (sx : state t l x) (sy : state t l y)
    (hn : x ≠ y) (hit : run k t l x w = run k t l y w) :
    ok k t e w.length x y := by
  induction w generalizing x y with
  | nil => exact False.elim (hn hit)
  | cons a w ih =>
    have hx := inv (c := a) p sx rfl
    have hy := inv (c := a) p sy rfl
    simp only [List.length_cons, Int.natCast_add, Int.natCast_one]
    by_cases he : step k t l a x = step k t l a y
    · rw [he] at hx
      rcases collision p hx hy hn with h|h
      · left; exact relax h (by omega)
      · right; exact relax h (by omega)
    have hb : 0 ≤ (a.toNat : Int) ∧ (a.toNat : Int) ≤ 1 := by cases a <;> decide
    rcases ih (closed (c:=a) p sx) (closed (c:=a) p sy) he hit with h | h
    · exact push p hb h hx hy
    · exact Or.symm (push p hb h hy hx)

theorem limit (p : Params k t l e) (h : Box k t e d x y) (endpt : x = l ∨ y = l) :
    l+4*k-1+e ≤ d := by
  rcases p with ⟨_,_,_,_⟩
  cases h <;> omega

theorem lower (p : Params k t l e) (w : List Bool) (sy : state t l y)
    (hn : l ≠ y) (hit : run k t l l w = run k t l y w) :
    l+4*k-1+e ≤ w.length := by
  have sl : state t l l := by rcases p with ⟨_,_,_,_⟩; unfold state; omega
  rcases cert p w sl sy hn hit with h | h
  · exact limit p h (Or.inl rfl)
  · exact limit p h (Or.inr rfl)
#print axioms lower
