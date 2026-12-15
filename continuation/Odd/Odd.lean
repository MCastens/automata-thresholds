import Words
namespace Physical.Odd
set_option maxHeartbeats 15000000
set_option maxRecDepth 4096

def ordinary (m : Int) (p q : Point) : Prop :=
  p ≠ q ∧
  (p.1=false → q.1=false → p.2+q.2≠1 ∧ p.2-q.2≠2 ∧ q.2-p.2≠2) ∧
  (p.1≠q.1 → p.2+q.2≠m+extra m 1)
def gate (m : Int) (p q : Point) : Prop :=
  (p=(false,1-extra m 1) ∧ q=(true,m)) ∨
  (q=(false,1-extra m 1) ∧ p=(true,m))

theorem localRules (m c : Int) (p q : Point) (hm : m ≥ 5)
    (hc : 0 ≤ c ∧ c ≤ 1) (hs : safe m 1 p q) :
    (p ≠ q → step m 1 c p = step m 1 c q → step m 1 c p = (false,0)) ∧
    (ordinary m p q → ¬gate m p q → ordinary m (step m 1 c p) (step m 1 c q)) := by
  rcases p with ⟨i,x⟩
  rcases q with ⟨j,y⟩
  have hr : m%2=0 ∨ m%2=1 := by omega
  rcases hr with hr|hr <;> cases i <;> cases j <;>
    simp [ordinary,gate,safe,valid,step,size,extra,hr,Int.max_def] at hs ⊢ <;>
    repeat' first | split | (simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true, and_true, true_and, false_and, and_false, not_true_eq_false, imp_self, implies_true, false_implies, true_implies]) | omega

#print axioms localRules

theorem mustVisit (m : Int) (hm : m ≥ 5) (p q : Point)
    (w : List Bool) (hs : safe m 1 p q) (ho : ordinary m p q)
    (he : run m 1 p w = run m 1 q w) :
    ∃ u v, w = u ++ v ∧ gate m (run m 1 p u) (run m 1 q u) ∧
      2*m-2 ≤ (v.length : Int) := by
  induction w generalizing p q with
  | nil => exact False.elim (ho.1 (by simpa [run] using he))
  | cons b w ih =>
    by_cases g : gate m p q
    · refine ⟨[],b::w,rfl,by simpa [run] using g,?_⟩
      have t := transport m 1 hm (.inr rfl) p q (b::w) hs
      rw [he] at t
      have d : V m 1 (run m 1 q (b::w)) (run m 1 q (b::w)) = 0 := by simp [V]
      rw [d] at t
      simp only [List.length_cons]
      rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [V,extra] at t <;>
        repeat' first | split at t | omega
    · let c : Int := if b then 1 else 0
      have hc : 0 ≤ c ∧ c ≤ 1 := by unfold c; split <;> omega
      obtain ⟨u,v,h,g',l⟩ := ih _ _ (single m 1 c p q hm (.inr rfl) hc hs).1
        ((localRules m c p q hm hc hs).2 ho g) (by simpa only [run,c] using he)
      exact ⟨b::u,v,by simp [h],by simpa only [run,c] using g',l⟩

#print axioms mustVisit
end Physical.Odd
