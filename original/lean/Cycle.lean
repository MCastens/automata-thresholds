import Phase
namespace Duo.Model
variable (M : Model)
theorem posP : 0 < M.P := by
  have := M.bounds
  unfold P S
  omega
theorem evenP : M.P % 2 = 0 := by
  have := M.parity
  unfold P S
  omega
theorem cycle_range {p : Pt} (hp : M.cyclic p) : 0 ≤ M.raw p ∧ M.raw p < M.P := by
  have := M.bounds
  rcases p with ⟨_|_,x⟩ <;> simp [cyclic,good,len,ent,raw,off,P,S] at hp ⊢ <;> omega
theorem at_res (r : Int) (h : 0 ≤ r) (h' : r < M.P) : ∃ p, M.cyclic p ∧ M.raw p = r := by
  have := M.bounds
  unfold P S at h'
  by_cases e : r < M.S
  · refine ⟨(false,M.A+r),?_⟩
    unfold S at e
    simp [cyclic,good,len,ent,raw,off]; omega
  · refine ⟨(true,M.B+r-M.S),?_⟩
    unfold S at e
    simp [cyclic,good,len,ent,raw,off,S]; omega
theorem cycle_inj {p q : Pt} (hp : M.cyclic p) (hq : M.cyclic q) (e : M.raw p = M.raw q) : p = q := by
  rcases p with ⟨_|_,x⟩ <;> rcases q with ⟨_|_,y⟩ <;>
    simp [cyclic,good,len,ent,raw,off,S] at hp hq e ⊢ <;> omega
theorem F_info {p : Pt} (hp : M.good p) :
    M.good (M.F p) ∧
    (M.ent (M.F p).1 - (M.F p).2 ≤ M.ent p.1 - p.2 - 1 ∨ M.ent (M.F p).1 = (M.F p).2) ∧
    (M.raw (M.F p) = M.raw p + 1 ∨ M.raw (M.F p) + M.P = M.raw p + 1) := by
  have := M.bounds
  rcases p with ⟨_|_,x⟩ <;> simp [good,len,F] at hp ⊢ <;>
    split <;> simp [len,ent,raw,off,P,S] <;> omega
theorem reach (p : Pt) (t : Nat) (hp : M.good p) (ht : M.ent p.1 - p.2 ≤ t) :
    M.cyclic (M.go p t) ∧ M.raw (M.go p t) = (M.raw p + t) % M.P := by
  induction t generalizing p with
  | zero =>
    have c : M.cyclic p := ⟨hp, by omega⟩
    obtain ⟨l,r⟩ := M.cycle_range c
    exact ⟨c,by simp [go,Int.emod_eq_of_lt l r]⟩
  | succ t ih =>
    obtain ⟨u,v,w⟩ := M.F_info hp
    obtain ⟨c,h⟩ := ih (M.F p) u (by omega)
    refine ⟨c,?_⟩
    simp only [go,h]
    rcases w with w|w
    · congr 1; omega
    · rw [show M.raw p + ↑(t+1 : Nat) = M.raw (M.F p) + t + M.P by omega, Int.add_emod_self]
theorem go_cycle (p : Pt) (t : Nat) (hp : M.cyclic p) :
    M.cyclic (M.go p t) ∧ M.raw (M.go p t) = (M.raw p + t) % M.P :=
  M.reach p t hp.1 (by have := hp.2; omega)

theorem sub_par (r : Int) : r % M.P % 2 = r % 2 :=
  Int.emod_emod_of_dvd _ (Int.dvd_of_emod_eq_zero M.evenP)

theorem rotate (p r s : Pt) (t : Nat) (l L : Int) (hp : M.cyclic p)
    (hr : M.cyclic r) (hs : M.cyclic s) (ne : s ≠ r) (par : M.same r s)
    (eq : M.raw p + t = M.raw r ∨ M.raw p + t = M.raw r + M.P)
    (meet : M.Meet r s l) (le : (t:Int)+l ≤ L) : M.wins p L := by
  have h := M.posP
  have e := M.evenP
  obtain ⟨u,v⟩ := M.cycle_range hr
  obtain ⟨x,y⟩ := M.cycle_range hs
  have pr : M.go p t = r := by
    obtain ⟨c,g⟩ := M.go_cycle p t hp
    apply M.cycle_inj c hr
    rw [g]
    rcases eq with eq|eq
    · rw [eq,Int.emod_eq_of_lt u v]
    · rw [eq,Int.add_emod_self,Int.emod_eq_of_lt u v]
  obtain ⟨q,hq,z⟩ := M.at_res ((M.raw s - t) % M.P)
    (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ h)
  have qs : M.go q t = s := by
    obtain ⟨c,g⟩ := M.go_cycle q t hq
    apply M.cycle_inj c hs
    rw [g,z,Int.emod_add_emod,Int.sub_add_cancel,Int.emod_eq_of_lt x y]
  refine ⟨q,t+l,hq.1,?_,?_,.block t (by rw [pr,qs]; exact meet),le⟩
  · intro a; subst q; exact ne (qs.symm.trans pr)
  · unfold same at par ⊢
    have := M.sub_par (M.raw s - t)
    omega

theorem transient (p : Pt) (L : Int) (hp : M.good p)
    (ht : p.2 < M.ent p.1) (le : M.ent p.1-p.2 ≤ L) : M.wins p L := by
  have h := M.posP
  obtain ⟨q,hq,z⟩ := M.at_res (M.raw p % M.P)
    (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ h)
  let t := (M.ent p.1 - p.2).toNat
  obtain ⟨cp,gp⟩ := M.reach p t hp (by unfold t; omega)
  obtain ⟨cq,gq⟩ := M.go_cycle q t hq
  have eq := M.cycle_inj cp cq (by rw [gp,gq,z,Int.emod_add_emod])
  refine ⟨q,(t : Int)+0,hq.1,?_,?_,.block t (by rw [eq]; exact .done _),by unfold t; omega⟩
  · intro a; subst q; exact (Int.not_le.mpr ht) hq.2
  · unfold same
    have := M.sub_par (M.raw p)
    omega
#print axioms rotate
#print axioms transient

theorem same_res (p q : Pt) (t : Nat) (hp : M.good p) (hq : M.good q)
    (ht : M.ent p.1 - p.2 ≤ t) (hu : M.ent q.1 - q.2 ≤ t)
    (e : M.raw p % M.P = M.raw q % M.P) : M.Meet p q t := by
  obtain ⟨cp,gp⟩ := M.reach p t hp ht
  obtain ⟨cq,gq⟩ := M.reach q t hq hu
  have eq := M.cycle_inj cp cq (by rw [gp,gq,Int.add_emod,e,← Int.add_emod])
  have hb : M.Meet p q (t + (0:Int)) := .block t (by rw [eq]; exact .done _)
  simpa using hb
end Duo.Model
