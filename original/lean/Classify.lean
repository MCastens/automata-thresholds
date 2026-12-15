import Projected
import Single
namespace Duo
open Alycon Alycon.Indexing
variable {n : Nat} {D : DFA n} {p q : Fin n × Bool} {k l : Nat}
def code (p q : Fin n × Bool) : Int := if p.2=q.2 then 0 else 1

theorem entry (s : Segment D p k) (inward : Rev D p.1 (D q.1 q.2)) :
    ∃ A : Int, 0 ≤ A ∧ A < 2*k ∧ A%2=code p q ∧
    col p A.toNat = (!(q.2)) ∧
    D q.1 q.2 = v D p (min A (2*k-1-A)).toNat := by
  obtain ⟨i,hi,h⟩ := (s.cover _).mp inward
  have c : code p q=0 ∨ code p q=1 := by unfold code; split <;> simp
  let A : Int := if (i:Int)%2=code p q then i else 2*(k:Int)-1-i
  have e : A%2=code p q := by unfold A; split <;> omega
  refine ⟨A,by unfold A;split <;> omega,by unfold A;split <;> omega,e,?_,?_⟩
  · have ha : 0 ≤ A := by unfold A; split <;> omega
    unfold col
    unfold code at e
    split at e
    · rename_i g; rw [if_pos (by omega),g]
    · rename_i g; rw [if_neg (by omega)]; exact Bool.eq_not_of_ne g
  · rw [show (min A (2*k-1-A)).toNat=i by unfold A; split <;> omega,h]

def conclusion (D : DFA n) :=
  ∀ x, ∃ w, Merges D x w ∧ w.length ≤ 3*n/2-3

theorem ordered (hn : 10 ≤ n) (hs : Sync D) (s : Segment D p k) (t : Segment D q l)
    (sep : ¬Rev D p.1 q.1) (cover : ∀ z, Rev D z p.1 ∨ Rev D z q.1)
    (lp : D (v D p (k-1)) (col p (k-1)) = v D p (k-1))
    (lq : D (v D q (l-1)) (col q (l-1)) = v D q (l-1))
    (A B : Int) (hA : 0 ≤ A ∧ A < 2*k ∧ A%2=code p q ∧
      col p A.toNat = (!(q.2)) ∧ D q.1 q.2 = v D p (min A (2*k-1-A)).toNat)
    (hB : 0 ≤ B ∧ B < 2*l ∧ B%2=code q p ∧
      col q B.toNat = (!(p.2)) ∧ D p.1 p.2 = v D q (min B (2*l-1-B)).toNat)
    (ord : B ≤ A) : conclusion D := by
  obtain ⟨a,b,c,d,e⟩ := hA
  obtain ⟨u,w,f,g,h⟩ := hB
  have par : (A+B)%2=0 := by rw [show code q p=code p q by simp [code,eq_comm]] at f; omega
  let M : Model := ⟨k,l,A,B,⟨u,ord,b,w⟩,par⟩
  have lk : (M.len false).toNat = k := by simp [M,Model.len]
  have ll : (M.len true).toNat = l := by simp [M,Model.len]
  have ne (i j : Nat) (hi : i<k) (hj : j<l) : v D p i ≠ v D q j := by
    intro eq
    exact sep (.trans ((s.cover _).mpr ⟨i,hi,eq⟩) (.symm ((t.cover _).mpr ⟨j,hj,rfl⟩)))
  let R : M.Paths D := {
    root := fun i => if i then q else p
    inj := by
      intro i j r z hr hz val
      cases i <;> cases j <;> simp only [lk,ll,Bool.false_eq_true,if_false,if_true] at hr hz val ⊢
      · exact ⟨trivial,s.inj _ _ hr hz val⟩
      · exact (ne _ _ hr hz val).elim
      · exact (ne _ _ hz hr val.symm).elim
      · exact ⟨trivial,t.inj _ _ hr hz val⟩
    edges := by
      intro i j hj
      cases i
      · rw [lk] at hj; exact s.edges j hj
      · rw [ll] at hj; exact t.edges j hj
    loop := by
      intro i j hj
      cases i
      · rw [lk] at hj; rw [show j=k-1 by omega]; exact lp
      · rw [ll] at hj; rw [show j=l-1 by omega]; exact lq
    dest := by intro i; cases i; exact e; exact h
    orient := by intro i; cases i; exact d; exact g }
  have onto (x : Fin n) : ∃ z, M.good z ∧ R.state z=x := by
    rcases cover x with r|r
    · obtain ⟨i,hi,eq⟩ := (s.cover _).mp (.symm r)
      refine ⟨(false,i),by simp [Model.good,Model.len,M];omega,?_⟩
      have zi : M.idx (false,i)=i := by simp [Model.idx,Model.len,M]; omega
      simp only [Model.Paths.state,zi]; exact eq
    · obtain ⟨i,hi,eq⟩ := (t.cover _).mp (.symm r)
      refine ⟨(true,i),by simp [Model.good,Model.len,M];omega,?_⟩
      have zi : M.idx (true,i)=i := by simp [Model.idx,Model.len,M]; omega
      simp only [Model.Paths.state,zi]; exact eq
  have total := s.total t sep cover
  have size : M.a+M.b=n := by simp only [M]; omega
  intro x
  obtain ⟨v,hv,le⟩ := R.allRoots hn size hs onto x
  unfold Model.budget at le
  rw [size] at le
  exact ⟨v,hv,by omega⟩

theorem upper (hn : 10 ≤ n) (sc : Strong D) (hs : Sync D) (two : TwoDefects D) :
    conclusion D := by
  rcases component_classification D sc two with one|⟨p,q,defs,sep,cover,c1,c2⟩
  · obtain ⟨p,q,pq,f⟩ := two
    obtain ⟨P,_,_,altP⟩ := single ((f p).mpr (.inl rfl)) one
    intro x
    obtain ⟨w,hw,le⟩ := P.fromChart altP hn ⟨p,q,pq,f⟩ hs x
    exact ⟨w,hw,by omega⟩
  have hp := (defs p).mpr (.inl rfl)
  have hq := (defs q).mpr (.inr rfl)
  obtain ⟨k,s⟩ := segment hp
  obtain ⟨l,t⟩ := segment hq
  have lp := s.loop hp (by
    intro z dz hz
    rcases (defs z).mp dz with rfl|rfl
    · rfl
    · exact (sep hz).elim)
  have lq := t.loop hq (by
    intro z dz hz
    rcases (defs z).mp dz with rfl|rfl
    · exact (sep (.symm hz)).elim
    · rfl)
  obtain ⟨A,hA⟩ := entry s (.symm c2)
  obtain ⟨B,hB⟩ := entry t (.symm c1)
  by_cases o : B ≤ A
  · exact ordered hn hs s t sep cover lp lq A B hA hB o
  exact ordered hn hs t s (fun r => sep (.symm r)) (fun z => (cover z).symm) lq lp B A hB hA (by omega)
#print axioms upper
end Duo
