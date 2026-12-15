import Case00
import Case01
import Case02
import Case03
import Case04
import Case05
import Case06
import Case07
import Case08
import Case09
import Case10
import Case11
import Case12
import Case13
import Case14
import Case15
namespace Physical
theorem single (m h c : Int) (p q : Point)
    (hm : m ≥ 5) (hh : h=0 ∨ h=1) (hc : 0 ≤ c ∧ c ≤ 1)
    (hs : safe m h p q) : Good m h c p q := by
  rcases p with ⟨i,x⟩
  rcases q with ⟨j,y⟩
  have hr : m%2=0 ∨ m%2=1 := by omega
  rcases hh with rfl|rfl <;> rcases hr with hr|hr <;> cases i <;> cases j
  · exact local_00falsefalse m c x y hm hr hc hs
  · exact local_00falsetrue m c x y hm hr hc hs
  · exact local_00truefalse m c x y hm hr hc hs
  · exact local_00truetrue m c x y hm hr hc hs
  · exact local_01falsefalse m c x y hm hr hc hs
  · exact local_01falsetrue m c x y hm hr hc hs
  · exact local_01truefalse m c x y hm hr hc hs
  · exact local_01truetrue m c x y hm hr hc hs
  · exact local_10falsefalse m c x y hm hr hc hs
  · exact local_10falsetrue m c x y hm hr hc hs
  · exact local_10truefalse m c x y hm hr hc hs
  · exact local_10truetrue m c x y hm hr hc hs
  · exact local_11falsefalse m c x y hm hr hc hs
  · exact local_11falsetrue m c x y hm hr hc hs
  · exact local_11truefalse m c x y hm hr hc hs
  · exact local_11truetrue m c x y hm hr hc hs
def run (m h : Int) (p : Point) : List Bool → Point
  | [] => p
  | b::w => run m h (step m h (if b then 1 else 0) p) w

theorem transport (m h : Int) (hm : m ≥ 5) (hh : h=0 ∨ h=1)
    (p q : Point) (w : List Bool) (hs : safe m h p q) :
    V m h p q ≤ V m h (run m h p w) (run m h q w) + w.length := by
  induction w generalizing p q with
  | nil => simp [run]
  | cons b w ih =>
    have t := single m h (if b then 1 else 0) p q hm hh (by split <;> omega) hs
    have u := ih _ _ t.1
    have v := t.2
    simp only [run, List.length_cons]
    omega

theorem lower (m h : Int) (hm : m ≥ 5) (hh : h=0 ∨ h=1)
    (q : Point) (hq : valid m h q) (hne : q ≠ (true,0))
    (w : List Bool) (he : run m h (true,0) w = run m h q w) :
    3*(2*m+h)/2-3 ≤ (w.length : Int) := by
  have init : safe m h (true,0) q ∧ V m h (true,0) q = 3*m-3+h := by
    rcases q with ⟨i,y⟩
    cases i <;> simp [safe, valid, size, V, extra] at hq hne ⊢ <;>
      repeat' first | split | omega
  have t := transport m h hm hh _ _ w init.1
  rw [he, init.2] at t
  have diag : V m h (run m h q w) (run m h q w) = 0 := by simp [V]
  rw [diag] at t
  omega

#print axioms lower
end Physical

