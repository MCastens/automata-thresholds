import Exact
import Cover
namespace Torus
variable (d : Params)

theorem plusMod (x y : Int) : (x + y % d.p) % d.p = (x+y) % d.p := by
  rw [Int.add_comm x, Int.emod_add_emod,Int.add_comm y]

theorem safeColumns (x u : Int) :
    ∃ n : Nat, n < d.p ∧
      (x+n)%d.p ≠ (d.B+1)%d.p ∧ (x+n)%d.p ≠ (d.B+2)%d.p ∧
      (u+n)%d.p ≠ (d.B+1)%d.p ∧ (u+n)%d.p ≠ (d.B+2)%d.p := by
  let bad := [((d.B+1)-x)%d.p, ((d.B+2)-x)%d.p, ((d.B+1)-u)%d.p, ((d.B+2)-u)%d.p]
  let R := fun t (n : Nat) => 1≤n ∧ n≤5 ∧ t = ((n:Int)-1)%d.p
  apply Classical.byContradiction
  intro no
  have p4 := d.p4
  have inj : ∀ t i j, R t i → R t j → i=j := by
    intro t i j ⟨i1,i5,ei⟩ ⟨j1,j5,ej⟩
    have e := (Int.emod_sub_cancel_right (i := 1)).mp (ei.symm.trans ej)
    have em := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e
    by_cases q : i=j
    · exact q
    · have abs : 0 < (if i>j then (i:Int)-j else (j:Int)-i) ∧
          (if i>j then (i:Int)-j else (j:Int)-i) < d.p := by split <;> omega
      have z : (if i>j then (i:Int)-j else (j:Int)-i)%d.p = 0 := by
        split
        · exact em
        · exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e.symm
      rw [Int.emod_eq_of_lt (by omega) abs.2] at z
      omega
  have cover : ∀ j, 1≤j → j≤5 → ∃ t∈bad, R t j := by
    intro j hj hj'
    apply Classical.byContradiction
    intro em
    apply no
    have cancelShift (a b : Int) (eq : (a+(↑(j-1):Int))%d.p = b%d.p) :
          ((b-a)%d.p) = ((j:Int)-1)%d.p := by
        rw [← show a+(b-a)=b by omega, Int.emod_add_cancel_left] at eq
        rw [show (↑(j-1):Int)=(j:Int)-1 by omega] at eq
        exact eq.symm
    refine ⟨j-1,by omega,?_,?_,?_,?_⟩
    · exact fun eq => em ⟨_,by simp [bad],hj,hj',cancelShift x (d.B+1) eq⟩
    · exact fun eq => em ⟨_,by simp [bad],hj,hj',cancelShift x (d.B+2) eq⟩
    · exact fun eq => em ⟨_,by simp [bad],hj,hj',cancelShift u (d.B+1) eq⟩
    · exact fun eq => em ⟨_,by simp [bad],hj,hj',cancelShift u (d.B+2) eq⟩
  have := Cover.count R inj bad 5 cover
  simp [bad] at this

theorem translate (x y u v a b : Int) :
    ∃ w, w.length ≤ 3*(d.p-1) ∧ run d w (pt d x y) = pt d (x+a) (y+b) ∧
      run d w (pt d u v) = pt d (u+a) (v+b) := by
  obtain ⟨n,hn,hx,hx',hu,hu'⟩ := safeColumns d x u
  let j := (b%d.p).toNat
  let k := ((a-n)%d.p).toNat
  have p4 := d.p4
  have hj : (j:Int) = b%d.p := by
    dsimp [j]
    have := Int.emod_nonneg b (show (d.p:Int) ≠ 0 by omega)
    omega
  have hk : (k:Int) = (a-n)%d.p := by
    dsimp [k]
    have := Int.emod_nonneg (a-n) (show (d.p:Int) ≠ 0 by omega)
    omega
  refine ⟨List.replicate n false ++ List.replicate j true ++ List.replicate k false, ?_, ?_, ?_⟩
  · have jl := Int.emod_lt_of_pos b (show (0:Int)<d.p by omega)
    have kl := Int.emod_lt_of_pos (a-n) (show (0:Int)<d.p by omega)
    simp only [List.length_append,List.length_replicate]
    omega
  · rw [cat,cat,horiz,vert,horiz]
    · apply pointCongr d
      · rw [hk, plusMod, show x+(n:Int)+(a-n)=x+a by omega]
      · rw [hj, plusMod]
    · intro i _
      exact ⟨fun e => hx (ptEq d e).1,fun e => hx' (ptEq d e).1⟩
  · rw [cat,cat,horiz,vert,horiz]
    · apply pointCongr d
      · rw [hk, plusMod, show u+(n:Int)+(a-n)=u+a by omega]
      · rw [hj, plusMod]
    · intro i _
      exact ⟨fun e => hu (ptEq d e).1,fun e => hu' (ptEq d e).1⟩

theorem strong (x y : Q d) : ∃ w, run d w x = y := by
  obtain ⟨w,_,e,_⟩ := translate d x.1.val x.2.val x.1.val x.2.val (y.1.val-x.1.val) (y.2.val-x.2.val)
  refine ⟨w,?_⟩
  rw [reps,show (x.1.val:Int)+(y.1.val-x.1.val)=y.1.val by omega,
    show (x.2.val:Int)+(y.2.val-x.2.val)=y.2.val by omega,reps] at e
  exact e

def mergeable (x y : Q d) := ∃ w, run d w x = run d w y

theorem move {x y u v : Q d} (w : List Bool)
    (hx : run d w x=u) (hy : run d w y=v) (h : mergeable d u v) : mergeable d x y := by
  obtain ⟨t,e⟩ := h
  exact ⟨w++t,by rw [cat,cat,hx,hy,e]⟩

theorem norm (x y : Int) {a b : Int} (h : mergeable d (pt d 0 0) (pt d a b)) :
    mergeable d (pt d x y) (pt d (x+a) (y+b)) := by
  obtain ⟨w,_,e,f⟩ := translate d x y (x+a) (y+b) (-x) (-y)
  simp only [Int.add_right_neg] at e
  rw [show x+a + -x=a by omega,show y+b + -y=b by omega] at f
  exact move d w e f h

theorem offsetS (i j : Int) (hi : 0<i ∧ i<d.p) (hj : 0≤j ∧ j<d.p)
    (caseSplit : ¬(i=1 ∧ j=(d.p:Int)-1))
    (h : mergeable d (pt d 0 0) (pt d (i-1) j)) :
    mergeable d (pt d 0 0) (pt d i j) := by
  let x := d.B+1
  let y := -(d.K+d.B)
  obtain ⟨w,_,e,f⟩ := translate d 0 0 i j x y
  simp only [Int.zero_add] at e
  rw [Int.add_comm i,Int.add_comm j] at f
  apply move d w e f
  have ns : pt d (x+i) (y+j) ≠ s d := by
    intro eq
    have g := (ptEq d eq).1
    rw [← show x+0=d.B+1 by simp [x],Int.emod_add_cancel_left] at g
    rw [Int.emod_eq_of_lt (by omega) (by omega),Int.zero_emod] at g
    omega
  have nt : pt d (x+i) (y+j) ≠ t d := by
    intro eq
    obtain ⟨a,b⟩ := ptEq d eq
    have p4 := d.p4
    have t1 : (x+1)%d.p=(d.B+2)%d.p := by dsimp [x]; congr 1; omega
    have t2 : (y+(-1))%d.p=(-(d.K+d.B+1))%d.p := by dsimp [y]; congr 1; omega
    rw [← t1, Int.emod_add_cancel_left, Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at a
    rw [←t2, Int.emod_add_cancel_left, Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_add_self_emod (a := -1),Int.emod_eq_of_lt (by omega) (by omega)] at b
    exact caseSplit ⟨a,by omega⟩
  have es : step d true (pt d x y) = pt d (x+1) (y+1) := by
    have ex : pt d x y = s d := rfl
    rw [step,if_pos ⟨rfl,Or.inl ex⟩,z,shiftPt]
    simp only [dx,dy,if_true,Int.add_zero,z]
    congr 1 <;> dsimp [x,y] <;> omega
  have et : step d true (pt d (x+i) (y+j)) = pt d (x+i) (y+j+1) := by
    rw [step,if_neg (by simp [ns,nt]),shiftPt]
    simp [dx,dy]
  apply move d [true] es et
  rw [show x+i=(x+1)+(i-1) by omega,show y+j+1=(y+1)+j by omega]
  exact norm d _ _ h

theorem offsetT (i j : Int) (hi : 0≤i ∧ i<d.p) (hj : 0<j ∧ j<d.p)
    (caseSplit : ¬(i=(d.p:Int)-1 ∧ j=1))
    (h : mergeable d (pt d 0 0) (pt d i (j-1))) :
    mergeable d (pt d 0 0) (pt d i j) := by
  let x := d.B+2
  let y := -(d.K+d.B+1)
  obtain ⟨w,_,e,f⟩ := translate d 0 0 i j x y
  simp only [Int.zero_add] at e
  rw [Int.add_comm i,Int.add_comm j] at f
  apply move d w e f
  have nt : pt d (x+i) (y+j) ≠ t d := by
    intro eq
    have g := (ptEq d eq).2
    rw [← show y+0=-(d.K+d.B+1) by simp [y],Int.emod_add_cancel_left] at g
    rw [Int.emod_eq_of_lt (by omega) (by omega),Int.zero_emod] at g
    omega
  have ns : pt d (x+i) (y+j) ≠ s d := by
    intro eq
    obtain ⟨a,b⟩ := ptEq d eq
    have p4 := d.p4
    have t1 : (x+(-1))%d.p=(d.B+1)%d.p := by dsimp [x]; congr 1; omega
    have t2 : (y+1)%d.p=(-(d.K+d.B))%d.p := by dsimp [y]; congr 1; omega
    rw [←t1, Int.emod_add_cancel_left, Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_add_self_emod (a := -1),Int.emod_eq_of_lt (by omega) (by omega)] at a
    rw [←t2,Int.emod_add_cancel_left,Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at b
    exact caseSplit ⟨by omega,b⟩
  have es : step d true (pt d x y) = pt d x (y+2) := by
    have ex : pt d x y = t d := rfl
    rw [step,if_pos ⟨rfl,Or.inr ex⟩,z,shiftPt]
    simp only [dx,dy,if_true,Int.add_zero,z]
    congr 1
    dsimp [y]
    omega
  have et : step d true (pt d (x+i) (y+j)) = pt d (x+i) (y+j+1) := by
    rw [step,if_neg (by simp [ns,nt]),shiftPt]
    simp [dx,dy]
  apply move d [true] es et
  rw [show y+j+1=(y+2)+(j-1) by omega]
  exact norm d _ _ h

theorem pairSync (i j : Nat) (hi : i<d.p) (hj : j<d.p) :
    mergeable d (pt d 0 0) (pt d i j) := by
  have p4 := d.p4
  induction i generalizing j with
  | zero =>
    induction j with
    | zero => exact ⟨[],rfl⟩
    | succ j ih =>
      apply offsetT d 0 (j+1) (by omega) (by omega) (by omega)
      simpa using ih (by omega)
  | succ i ih =>
    by_cases blocked : i+1=1 ∧ j=d.p-1
    · apply offsetT d (i+1) j (by omega) (by omega) (by omega)
      apply offsetS d (i+1) (j-1) (by omega) (by omega) (by omega)
      have e := ih (j := j-1) (by omega) (by omega)
      rw [show ((i:Int)+1)-1=i by omega,show (j:Int)-1=(↑(j-1):Int) by omega]
      exact e
    · apply offsetS d (i+1) j (by omega) (by omega) (by omega)
      simpa using ih (j := j) (by omega) hj

theorem allPairs (x y : Q d) : mergeable d x y := by
  let i := res d ((y.1.val:Int)-x.1.val)
  let j := res d ((y.2.val:Int)-x.2.val)
  have h := norm d (x.1.val) (x.2.val)
      (pairSync d i.val j.val i.isLt j.isLt)
  rw [reps] at h
  have e : pt d ((x.1.val:Int)+i.val) ((x.2.val:Int)+j.val)=y := by
    rw [←reps d y]
    apply pointCongr d <;> dsimp [i,j] <;> rw [val,plusMod] <;> congr 1 <;> omega
  rwa [e] at h

#print axioms strong
#print axioms allPairs
end Torus
