import Easy
import Cycle
import Coverage
namespace Duo.Model
variable (M : Model)
set_option maxHeartbeats 4000000
def budget := 3*(M.a+M.b)/2-3

theorem hard (i : Bool) (x : Int) (hx : 0 ≤ x) (hx' : x < M.len i)
    (h : M.B < M.A) (p : M.A < M.P) (hn : 10 ≤ M.a+M.b)
    (low : M.ent i ≤ M.len i-1-x) :
    M.wins (i,M.len i+x) M.budget := by
  have b := M.bounds
  have e := M.parity
  have c : M.cyclic (i,M.len i+x) := by simp only [cyclic,good]; omega
  by_cases z : 2*M.len i-(M.len i+x) ≤ M.ent (!i)
  · exact M.nextEntry _ _ _ c z (by cases i <;> simp [len,budget] at * <;> omega)
  have p' := p
  unfold P S at p'
  let H := max 0 (M.S-(M.A-M.B))
  let d := M.A-M.S+1+H
  have t := Sharp.targets M.a M.b M.A M.B b.2.2.1 b.2.2.2 b.1 h p' e
  change (0 ≤ H ∧ H < M.S ∧ M.S ≤ H+(M.A-M.B) ∧ H+(M.A-M.B) < M.P ∧
      (H+(M.A-M.B)-H)%2=0 ∧ 1 ≤ d ∧ d ≤ M.A ∧ M.S-1-H+d=M.A ∧
      M.P-1-(H+(M.A-M.B))+d=2*M.b) ∧ _ at t
  obtain ⟨⟨l,u,v,w,_,hd,_,ha,hb⟩,_⟩ := t
  have one := M.once _ _ _ hd ha hb
  have useOne (k : Int) (hk : 0 ≤ k) (he : M.raw (i,M.len i+x)+k=H ∨
      M.raw (i,M.len i+x)+k=H+M.P) (hle : k+d ≤ M.budget) :
      M.wins (i,M.len i+x) M.budget := by
    refine M.rotate _ _ _ k.toNat _ _ c ?_ ?_ (by simp) ?_ ?_ one (by omega)
    · simp [cyclic,good,ent,len]; unfold S at u; omega
    · simp [cyclic,good,ent,len]; unfold P at w; omega
    · simp [same,raw,off,ent]; omega
    · simp only [raw,off,ent] at he ⊢; simp; omega
  cases i
  · apply useOne (M.a-x-(M.A-M.B)) <;>
      simp [len,ent,raw,off,budget,d,H,P,S] at * <;> omega
  · by_cases y : M.A+M.A-M.B < 2*M.a ∧ M.b-x+M.A+M.B+2 ≤ M.budget
    · refine M.rotate _ _ _ (M.b-x).toNat _ _ c ?_ ?_ ?_ ?_ ?_ (M.twice h y.1) ?_ <;>
        simp [cyclic,good,len,ent,raw,off,P,same] at * <;> omega
    apply useOne (M.b-x+H) <;>
      simp [len,ent,raw,off,budget,d,H,P,S] at * <;> omega

theorem unequal (i : Bool) (x : Int) (hx : 0 ≤ x) (hx' : x < M.len i)
    (h : M.B < M.A) (hn : 10 ≤ M.a+M.b) :
    M.wins (i,M.len i-1-x) M.budget ∨ M.wins (i,M.len i+x) M.budget := by
  have b := M.bounds
  have sz : M.len i ≤ M.a+M.b ∧ M.ent i < 2*M.len i ∧ M.ent i ≤ M.A := by
    cases i <;> simp [len,ent] <;> omega
  have big : M.a+M.b ≤ M.budget := by unfold budget; omega
  by_cases p : M.A < M.P
  · by_cases low : M.ent i ≤ M.len i-1-x
    · exact Or.inr (M.hard _ _ hx hx' h p hn low)
    unfold P S at p
    exact Or.inl (M.transient _ _ (by simp [good]; omega) (by simp; omega) (by simp; omega))
  right
  have g : M.good (i,M.len i+x) := by simp [good]; omega
  by_cases u : M.len i+x < M.ent i
  · exact M.transient _ _ g u (by simp; omega)
  exact M.deep _ false _ ⟨g,by simp; omega⟩ (by simp [ent]; omega) (by unfold P S at *; omega)
#print axioms unequal
end Duo.Model
