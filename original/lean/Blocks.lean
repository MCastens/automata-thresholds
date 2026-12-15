import Phase
namespace Duo.Model
variable (M : Model)

theorem advance (i : Bool) (r : Int) (t : Nat) (e : r + t < 2*M.len i) :
    M.go (i,r) t = (i,r+t) := by
  induction t generalizing r with
  | zero => simp [go]
  | succ t ih =>
    have h : r+1 ≠ 2*M.len i := by omega
    simp only [go,F,h,if_false]
    rw [ih _ (by omega)]
    congr 1
    omega

theorem depart (i : Bool) (r : Int) (t : Nat) (e : r + t = 2*M.len i) (h : 0 < t) :
    M.go (i,r) t = (!i,M.ent (!i)) := by
  induction t generalizing r with
  | zero => omega
  | succ t ih =>
    by_cases z : t=0
    · subst t
      have u : r+1 = 2*M.len i := by omega
      simp [go,F,u]
    · have u : r+1 ≠ 2*M.len i := by omega
      simp only [go,F,u,if_false]
      exact ih _ (by omega) (by omega)

theorem finish {p q : Pt} (t : Nat) (e : M.go p t = M.go q t) :
    M.Meet p q t := by
  simpa using (Meet.block (M:=M) (p:=p) (q:=q) (l:=0) t (by rw [e]; exact Meet.done _))

theorem once (H δ d : Int) (hd : 1 ≤ d) (ha : M.S-1-H+d=M.A)
    (hb : M.P-1-(H+δ)+d=2*M.b) :
    M.Meet (false,M.A+H) (true,M.B+(H+δ)-M.S) d := by
  have b := M.bounds
  unfold P at hb
  unfold S at ha hb
  apply Meet.turn
  suffices M.go (M.J (false,M.A+H)) d.toNat =
      M.go (M.J (true,M.B+(H+δ)-M.S)) d.toNat by
    simpa [Int.toNat_of_nonneg (show 0 ≤ d by omega)] using M.finish d.toNat this
  simp only [J,len,S,Bool.false_eq_true,if_false,if_true]
  rw [M.advance false _ _ (by simp [len]; omega), M.depart true _ _ (by simp [len]; omega) (by omega)]
  simp [ent]
  omega

theorem twice (hlt : M.B < M.A) (h : M.A+M.A-M.B < 2*M.a) :
    M.Meet (false,M.A) (false,M.A+M.A-M.B) (M.A+M.B+2) := by
  have b := M.bounds
  apply Meet.turn
  rw [show M.A+M.B+2 = ((M.A+1).toNat : Int) + ((M.B+1).toNat : Int) by omega]
  apply Meet.block
  simp only [J,len,Bool.false_eq_true,if_false,if_true]
  rw [M.depart false _ _ (by simp [len]; omega) (by omega), M.advance false _ _ (by simp [len]; omega)]
  apply Meet.turn
  apply M.finish
  simp only [J,len,ent,Bool.not_false,Bool.false_eq_true,if_false,if_true]
  rw [M.depart true _ _ (by simp [len]; omega) (by omega), M.advance false _ _ (by simp [len]; omega)]
  simp [ent]
  omega

#print axioms once
#print axioms twice
end Duo.Model
