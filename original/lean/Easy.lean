import Blocks
namespace Duo.Model
variable (M : Model)
private theorem viaEntry (p : Pt) (i : Bool) (t L : Int) (hp : M.cyclic p)
    (ht : 0 < t) (hb : t ≤ M.ent i) (le : t ≤ L)
    (hs : (M.raw p + t - M.off i)%2=0)
    (hw : M.go p t.toNat = (i,M.ent i)) : M.wins p L := by
  have hi : M.ent i < 2*M.len i := by
    have h := M.bounds
    cases i <;> simp [ent,len] <;> omega
  refine ⟨(i,M.ent i-t),t,?_,?_,?_,?_,le⟩
  · simp only [good]; constructor <;> omega
  · intro e
    subst p
    simp only [cyclic] at hp
    omega
  · unfold same
    rw [show M.raw (i,M.ent i-t) = M.off i - t by simp only [raw]; omega]
    omega
  · have eq : t = (t.toNat : Int) + 0 := by omega
    have w := Meet.block (M:=M) (p:=p) (q:=(i,M.ent i-t)) (l:=0) t.toNat
    rw [hw, M.advance i (M.ent i-t) _ (by omega),
        show M.ent i-t+(t.toNat : Int) = M.ent i by omega] at w
    exact eq.symm ▸ w (Meet.done _)

theorem nextEntry (i : Bool) (r L : Int) (hp : M.cyclic (i,r))
    (small : 2*M.len i-r ≤ M.ent (!i)) (le : 2*M.len i-r ≤ L) :
    M.wins (i,r) L := by
  have h := hp
  simp only [cyclic,good] at h
  apply M.viaEntry _ (!i) _ _ hp (by omega) small le
  · have par := M.parity
    cases i <;> simp [raw,off,ent,len,S] <;> omega
  · exact M.depart _ _ _ (by omega) (by omega)

private theorem addGo (p : Pt) (u v : Nat) :
    M.go p (u+v) = M.go (M.go p u) v := by
  induction u generalizing p with
  | zero => simp [go]
  | succ u ih => rw [Nat.succ_add,go]; exact ih (M.F p)

theorem deep (p : Pt) (i : Bool) (L : Int) (hp : M.cyclic p)
    (big : M.P ≤ M.ent i) (le : M.P ≤ L) : M.wins p L := by
  obtain ⟨j,r⟩ := p
  have h := hp
  simp only [cyclic,good] at h
  have hdist : 2*M.len j-r+(2*M.len (!j)-M.ent (!j)) ≤ M.P := by
    cases j <;> simp [len,ent,P,S] at h ⊢ <;> omega
  have hj : M.ent (!j) < 2*M.len (!j) := by
    have hb := M.bounds
    cases j <;> simp [ent,len] <;> omega
  by_cases e : i = j
  · subst i
    apply M.viaEntry _ j (2*M.len j-r+(2*M.len (!j)-M.ent (!j))) L hp
      (by omega) (by omega) (by omega)
    · have par := M.parity
      cases j <;> simp [raw,off,ent,len,S] <;> omega
    · rw [show (2*M.len j-r+(2*M.len (!j)-M.ent (!j))).toNat =
          (2*M.len j-r).toNat+(2*M.len (!j)-M.ent (!j)).toNat by omega,
          M.addGo, M.depart j _ _ (by omega) (by omega),
          M.depart (!j) _ _ (by omega) (by omega)]
      simp
  · have e' : i = !j := by cases i <;> cases j <;> simp_all
    rw [e'] at big
    exact M.nextEntry _ _ _ hp (by omega) (by omega)
#print axioms nextEntry
#print axioms deep
end Duo.Model
