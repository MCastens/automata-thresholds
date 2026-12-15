import Projection
namespace Duo.Model.Paths
open Alycon
variable {n : Nat} {M : Model} {D : DFA n} (R : M.Paths D)
theorem finv {p : Pt} (hp : M.good p) :
    M.raw p % M.P = (M.raw (M.F p)-1)%M.P := by
  rcases (M.F_info hp).2.2 with h|h
  · rw [h,Int.add_sub_cancel]
  · rw [show M.raw p=M.raw (M.F p)-1+M.P by omega,Int.add_emod_self]
theorem jinv (p : Pt) (he : M.A=M.B) :
    M.raw p % M.P = (2*M.a-1-2*M.A-M.raw (M.J p))%M.P := by
  rcases p with ⟨i,r⟩
  cases i
  · congr 1; simp [raw,J,off,len,ent]; omega
  · have e : M.raw (true,r) = 2*M.a-1-2*M.A-M.raw (M.J (true,r))+M.P := by
      simp [raw,J,off,len,ent,P,S]; omega
    rw [e, Int.add_emod_self]

theorem invariant (he : M.A=M.B) (w : Word) (p q : Pt)
    (hp : M.good p) (hq : M.good q) (hc : R.color p = R.color q)
    (eq : run D (R.state p) w = run D (R.state q) w) :
    M.raw p%M.P=M.raw q%M.P := by
  induction w generalizing p q with
  | nil => rw [R.distinguish hp hq eq hc]
  | cons b w ih =>
    have step (u v : Pt) (hu : M.good u) (hv : M.good v)
        (bu : R.color u=b) (bv : R.color v=b)
        (e : run D (R.state u) (b::w) = run D (R.state v) (b::w)) :
        M.raw u%M.P=M.raw v%M.P := by
      have z := ih _ _ (M.F_info hu).1 (M.F_info hv).1
        (by rw [R.Fcolor hu,R.Fcolor hv,bu,bv]) (by rw [R.act hu,R.act hv,bu,bv]; exact e)
      rw [finv hu,finv hv,Int.sub_emod,z,← Int.sub_emod]
    by_cases h : R.color p=b
    · exact step p q hp hq h (hc.symm.trans h) eq
    have f := Bool.eq_not_of_ne (Ne.symm h)
    have z := step _ _ (Jgood hp) (Jgood hq) (by rw [R.Jcolor hp,← f])
      (by rw [R.Jcolor hq,← hc,← f]) (by rw [R.Jstate,R.Jstate]; exact eq)
    rw [jinv p he,jinv q he,Int.sub_emod,z,← Int.sub_emod]

theorem allRoots (hn : 10 ≤ n) (sz : M.a+M.b=n) (hs : Sync D)
    (onto : ∀ y, ∃ p, M.good p ∧ R.state p = y) (x : Fin n) :
    ∃ w, Merges D x w ∧ (w.length:Int) ≤ M.budget := by
  have b := M.bounds
  obtain ⟨⟨i,r⟩,hp,ex⟩ := onto x
  by_cases he : M.A=M.B
  · let p : Pt := (i,r)
    let y : Fin n := if x.val=0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have ne : y ≠ x := by
      intro z
      have t := congrArg Fin.val z
      unfold y at t
      split at t <;> simp at t <;> omega
    obtain ⟨s,gs,ys⟩ := onto y
    obtain ⟨q,hq,ey,hc⟩ : ∃ q, M.good q ∧ R.state q=y ∧ R.color p=R.color q := by
      by_cases h : R.color p=R.color s
      · exact ⟨s,gs,ys,h⟩
      · exact ⟨M.J s,Jgood gs,(R.Jstate _).trans ys,by rw [R.Jcolor gs]; exact Bool.eq_not_of_ne h⟩
    obtain ⟨v,hv⟩ := hs
    have e := R.invariant he v p q hp hq hc (hv _ _)
    have le (z : Pt) (g : M.good z) : M.ent z.1-z.2 ≤ M.A.toNat := by
      unfold ent; unfold good at g; split <;> omega
    have m := M.same_res p q M.A.toNat hp hq (le _ hp) (le _ hq) e
    obtain ⟨w,l,u⟩ := R.real m hp hq hc
    change R.state p = x at ex
    rw [ex,ey] at u
    exact ⟨w,⟨y,ne,u⟩,by unfold budget; omega⟩
  simp only [good] at hp
  let k := M.pos (i,r)
  have rng : 0 ≤ k ∧ k < M.len i := by simp [k,pos]; split <;> omega
  have both : (i,M.len i-1-k)=(i,r) ∧ (i,M.len i+k)=M.J (i,r) ∨
      (i,M.len i-1-k)=M.J (i,r) ∧ (i,M.len i+k)=(i,r) := by
    simp [k,pos,J]; split <;> omega
  rcases M.unequal i k rng.1 rng.2 (by omega) (by omega) with a | a
  · have z := R.sound (by simp [good];omega) a
    rcases both with h|h <;> rw [h.1] at z
    · rwa [ex] at z
    · rwa [R.Jstate,ex] at z
  · have z := R.sound (by simp [good];omega) a
    rcases both with h|h <;> rw [h.2] at z
    · rwa [R.Jstate,ex] at z
    · rwa [ex] at z
#print axioms allRoots
end Duo.Model.Paths
