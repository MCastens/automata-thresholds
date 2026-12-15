import Paths
import Upper
namespace Duo.Model.Paths
open Alycon Alycon.Indexing
variable {n : Nat} {M : Model} {D : DFA n} (R : M.Paths D)
set_option maxHeartbeats 3000000

theorem Jstate (p : Pt) : R.state (M.J p) = R.state p := by
  simp [state,idx,J,Int.min_comm,show 2*M.len p.1-1-(2*M.len p.1-1-p.2)=p.2 by omega]

theorem Jgood {p : Pt} (hp : M.good p) : M.good (M.J p) := by
  simp [good,J] at *; omega

theorem Jcolor {p : Pt} (hp : M.good p) : R.color (M.J p) = !R.color p := by
  unfold good at hp
  simp only [color,J,col]
  split <;> split <;> first | omega | simp

theorem distinguish {p q : Pt} (hp : M.good p) (hq : M.good q)
    (hs : R.state p = R.state q) (hc : R.color p = R.color q) : p=q := by
  unfold good at hp hq
  have z := R.inj _ _ _ _ (by unfold idx; omega) (by unfold idx; omega) hs
  rcases p with ⟨i,r⟩
  rcases q with ⟨j,s⟩
  simp only [idx] at z
  obtain ⟨rfl,h⟩ := z
  simp only [color,col] at hc
  simp only at hp hq
  congr 1
  split at hc <;> split at hc <;> first | omega | simp at hc

theorem compat {p q : Pt} (hp : M.good p) (hq : M.good q) :
    R.color p = R.color q ↔ M.same p q := by
  have e := R.orient false
  have u := M.bounds
  have v := M.parity
  simp [ent,col] at e
  rcases p with ⟨i,r⟩
  rcases q with ⟨j,s⟩
  cases i <;> cases j <;>
    simp [good,len,color,col,same,raw,off,ent,S] at hp hq ⊢ <;>
    cases l : (R.root false).2 <;> cases k : (R.root true).2 <;>
    by_cases l1 : r.toNat%2=0 <;> by_cases l2 : s.toNat%2=0 <;> simp [l,k,l1,l2] at e ⊢ <;> omega

theorem act {p : Pt} (hp : M.good p) :
    R.state (M.F p) = D (R.state p) (R.color p) := by
  rcases p with ⟨i,r⟩
  simp only [good] at hp
  simp only [state,color,F]
  split
  · rename_i h
    have t : M.idx (i,r) = 0 := by simp [idx]; omega
    have g : col (R.root i) r.toNat = (R.root i).2 := by unfold col; split <;> first | omega | rfl
    rw [t,g,v]
    simpa using (R.dest (!i)).symm
  · rename_i h
    by_cases u : r+1 < M.len i
    · rw [show M.idx (i,r)=r.toNat by simp [idx]; omega,
          show M.idx (i,r+1)=r.toNat+1 by simp [idx]; omega,v]
    by_cases w : r+1 = M.len i
    · rw [show M.idx (i,r)=r.toNat by simp [idx]; omega,
          show M.idx (i,r+1)=r.toNat by simp [idx]; omega]
      exact (R.loop i _ (by omega)).symm
    let z := (2*M.len i-2-r).toNat
    have colEq : col (R.root i) r.toNat = col (R.root i) z := by
      unfold col z; split <;> split <;> first | rfl | omega
    rw [show M.idx (i,r)=z+1 by simp [idx,z]; omega,
        show M.idx (i,r+1)=z by simp [idx,z]; omega,colEq]
    exact (R.edges i z (by unfold z; omega)).1.symm

theorem Fcolor {p : Pt} (hp : M.good p) : R.color (M.F p) = !R.color p := by
  rcases p with ⟨i,r⟩
  simp only [good] at hp
  simp only [color,F]
  split
  · have e := R.orient (!i)
    simp only [Bool.not_not] at e
    rw [e]
    unfold col; split <;> first | omega | rfl
  rw [show (r+1).toNat=r.toNat+1 by omega]
  exact Bool.eq_not_of_ne (alt _ _)

theorem forward (t : Nat) (p q : Pt) (hp : M.good p) (hq : M.good q)
    (hc : R.color p = R.color q) :
    M.good (M.go p t) ∧ M.good (M.go q t) ∧ R.color (M.go p t) = R.color (M.go q t) ∧
    ∃ w : Word, w.length=t ∧ run D (R.state p) w = R.state (M.go p t) ∧
      run D (R.state q) w = R.state (M.go q t) := by
  induction t generalizing p q with
  | zero => exact ⟨hp,hq,hc,[],rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨h,k,l,w,e,a,b⟩ := ih _ _ (M.F_info hp).1 (M.F_info hq).1 (by rw [R.Fcolor hp,R.Fcolor hq,hc])
    refine ⟨h,k,l,R.color p::w,by simp [e],?_,?_⟩
    · rw [run,← R.act hp]; exact a
    · rw [run,hc,← R.act hq]; exact b

theorem real {p q : Pt} {l : Int} (meet : M.Meet p q l) (hp : M.good p) (hq : M.good q)
    (hc : R.color p = R.color q) :
    ∃ w : Word, (w.length : Int)=l ∧ run D (R.state p) w = run D (R.state q) w := by
  induction meet with
  | done p => exact ⟨[],rfl,rfl⟩
  | turn _ ih =>
    obtain ⟨w,e,u⟩ := ih (Jgood hp) (Jgood hq) (by rw [R.Jcolor hp,R.Jcolor hq,hc])
    rw [R.Jstate,R.Jstate] at u
    exact ⟨w,e,u⟩
  | block t _ ih =>
    obtain ⟨h,k,l,w,e,a,b⟩ := R.forward t _ _ hp hq hc
    obtain ⟨v,f,u⟩ := ih h k l
    exact ⟨w++v,by simp [e,f],by rw [run_append,run_append,a,b,u]⟩

theorem sound {p : Pt} {L : Int} (hp : M.good p) (hw : M.wins p L) :
    ∃ w, Merges D (R.state p) w ∧ (w.length:Int) ≤ L := by
  obtain ⟨q,l,hq,ne,par,m,le⟩ := hw
  have c := (R.compat hp hq).mpr par
  obtain ⟨w,e,u⟩ := R.real m hp hq c
  exact ⟨w,⟨_,fun z => ne (R.distinguish hq hp z c.symm),u⟩,by omega⟩
end Duo.Model.Paths
