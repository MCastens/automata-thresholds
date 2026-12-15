import Std
namespace Torus
set_option maxHeartbeats 1000000
theorem bound {i j K B X C x y u v : Int}
    (h : 0 ≤ i ∧ 0 ≤ j ∧ 1 ≤ i+j ∧ i+j ≤ K)
    (a : 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ B)
    (b : B+1 ≤ X ∧ X ≤ B+2 ∧ K+B ≤ C ∧ C ≤ K+B+1)
    (c : 0 ≤ u ∧ u ≤ i ∧ 0 ≤ v ∧ v ≤ j) :
    0 < j*(X-x-u)+i*(C+y+v) ∧ j*(X-x-u)+i*(C+y+v) ≤ K*(K+2*B+1) := by
  have id : j*(X-x-u)+i*(C+y+v) = j*(X-x)+i*(C+y+v-j) + j*(i-u) := by
    simp only [Int.mul_sub,Int.mul_comm j i];omega
  constructor
  · rw [id]
    have z := Int.mul_nonneg (show 0 ≤ j by omega) (show 0 ≤ i-u by omega)
    by_cases hz : j = 0
    · subst j; simp; exact Int.mul_pos (by omega) (by omega)
    · have p := Int.mul_pos (show 0 < j by omega) (show 0 < X-x by omega)
      have r := Int.mul_nonneg (show 0 ≤ i by omega) (show 0 ≤ C+y+v-j by omega)
      omega
  · have top := Int.mul_le_mul_of_nonneg_right h.2.2.2 (show 0 ≤ K+2*B+1 by omega)
    rw [Int.add_mul] at top
    have t := Int.mul_le_mul_of_nonneg_left (show C+y+v ≤ K+2*B+1+j by omega) h.1
    rw [Int.mul_add i (K+2*B+1) j,Int.mul_comm i j] at t
    by_cases hz : j = 0
    · simp [hz] at *;omega
    have z := Int.mul_le_mul_of_nonneg_left (show X-x-u+i ≤ K+2*B+1 by omega) h.2.1
    rw [Int.mul_add] at z;omega

theorem avoid {i j K B X C x y u v P r : Int}
    (h : 0 ≤ i ∧ 0 ≤ j ∧ 1 ≤ i+j ∧ i+j ≤ K)
    (a : 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ B)
    (b : B+1 ≤ X ∧ X ≤ B+2 ∧ K+B ≤ C ∧ C ≤ K+B+1)
    (c : 0 ≤ u ∧ u ≤ i ∧ 0 ≤ v ∧ v ≤ j)
    (hp : K*(K+2*B+1) < P)
    (e : (x+r*i+u)%P = X%P) (f : (y+r*j+v)%P = (-C)%P) : False := by
  obtain ⟨m,hm⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e.symm)
  obtain ⟨n,hn⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp f)
  have dv : P ∣ j*(X-x-u)+i*(C+y+v) := by
    refine ⟨j*m+i*n,?_⟩
    have a1 := congrArg (fun z => j*z) hm
    have a2 := congrArg (fun z => i*z) hn
    simp only [Int.mul_sub,Int.mul_add,Int.mul_neg,Int.mul_left_comm j r,Int.mul_left_comm i r,
      Int.mul_left_comm j P,Int.mul_left_comm i P,Int.mul_comm j i] at a1 a2 ⊢
    omega
  obtain ⟨pos,le⟩ := bound h a b c
  have := Int.le_of_dvd pos dv
  omega

structure Params where
  p : Nat
  K : Int
  B : Int
  p4 : 4 < (p:Int)
  k1 : 1 ≤ K
  b0 : 0 ≤ B
  big : K*(K+2*B+1) < (p:Int)
  wide : K+2*B+1 < (p:Int)
abbrev Q (d : Params) := Fin d.p × Fin d.p
variable (d : Params)
def res (x : Int) : Fin d.p := ⟨(x%d.p).toNat,by
  have := d.p4
  have := Int.emod_lt_of_pos x (show (0:Int) < d.p by omega);omega⟩
theorem val (x : Int) : ((res d x).val:Int)=x%d.p := by
  have := d.p4
  have := Int.emod_nonneg x (show (d.p:Int) ≠ 0 by omega)
  simp only [res];omega
def pt (x y : Int) : Q d := (res d x,res d y)
def s := pt d (d.B+1) (-(d.K+d.B))
def t := pt d (d.B+2) (-(d.K+d.B+1))
def z := pt d (d.B+2) (-(d.K+d.B))
def Clear (x : Q d) := x ≠ s d ∧ x ≠ t d ∧ x ≠ z d
def dx (a : Bool) : Int := if a then 0 else 1
def dy (a : Bool) : Int := if a then 1 else 0
def shift (a : Bool) (x : Q d) := pt d (x.1.val+dx a) (x.2.val+dy a)
def step (a : Bool) (x : Q d) := shift d a
  (if a = true ∧ (x=s d ∨ x=t d) then z d else x)
def run (w : List Bool) (x : Q d) := w.foldl (fun u b => step d b u) x
theorem cat (u v : List Bool) (x : Q d) :
    run d (u++v) x = run d v (run d u x) := by simp [run,List.foldl_append]
theorem resEq {x y : Int} (e : res d x = res d y) : x%d.p=y%d.p := by
  rw [←val,←val,e]
theorem ptEq {x y a b : Int} (e : pt d x y = pt d a b) :
    x%d.p=a%d.p ∧ y%d.p=b%d.p :=
  ⟨resEq d (congrArg Prod.fst e),resEq d (congrArg Prod.snd e)⟩
theorem cancel {x y : Fin d.p} (c : Int)
    (e : ((x.val:Int)+c)%d.p=(y.val+c)%d.p) : x=y := by
  have h := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e
  rw [show (x.val:Int)+c-(y.val+c) = x.val-(y.val:Int) by omega] at h
  have g := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at g
  exact Fin.ext (by omega)
theorem shiftInj (a : Bool) (x y : Q d) (e : shift d a x = shift d a y) : x=y := by
  obtain ⟨h,g⟩ := ptEq d e
  exact Prod.ext (cancel d _ h) (cancel d _ g)
theorem shiftPt (a : Bool) (x y : Int) :
    shift d a (pt d x y) = pt d (x+dx a) (y+dy a) := by
  simp only [shift,pt,val]
  unfold res; simp only [Int.emod_add_emod]
theorem unique (a : Bool) (x y : Q d) (h : Clear d x)
    (e : step d a x = step d a y) : x=y := by
  have ee := shiftInj d a _ _ e
  simp [h.1,h.2.1] at ee
  split at ee
  · exact (h.2.2 ee).elim
  · exact ee

def X (u : List Bool) : Int := u.count false
def Y (u : List Bool) : Int := u.count true
theorem counts (u : List Bool) : 0 ≤ X u ∧ 0 ≤ Y u ∧ X u + Y u = u.length := by
  induction u with
  | nil => simp [X,Y]
  | cons a v ih =>
    cases a <;> simp [X,Y,List.count_cons] at * <;> omega
theorem freeRun (w : List Bool) (x y : Int)
    (safe : ∀ u v, w=u++v → Clear d (pt d (x+X u) (y+Y u))) :
    run d w (pt d x y) = pt d (x+X w) (y+Y w) ∧
    ∀ r, run d w (pt d x y) = run d w r → pt d x y = r := by
  induction w generalizing x y with
  | nil => simp [run,X,Y]
  | cons a w ih =>
    have c : Clear d (pt d x y) := by simpa [X,Y] using safe [] (a::w) rfl
    have e : step d a (pt d x y) = pt d (x+dx a) (y+dy a) := by
      simp only [step];rw [if_neg (by simp [c.1,c.2.1]),shiftPt]
    obtain ⟨g,h⟩ := ih (x+dx a) (y+dy a) (by
      intro u v eq
      have b := safe (a::u) v (by simp [eq])
      have ex : x+dx a+X u=x+X (a::u) := by cases a <;> simp [dx,X,List.count_cons] <;> omega
      have ey : y+dy a+Y u=y+Y (a::u) := by cases a <;> simp [dy,Y,List.count_cons] <;> omega
      rwa [ex,ey])
    change run d w (step d a (pt d x y)) = _ ∧ ∀ r, run d w (step d a (pt d x y)) = run d w (step d a r) → _
    rw [e,g]
    constructor
    · congr 1 <;> cases a <;> simp [dx,dy,X,Y,List.count_cons] <;> omega
    · intro r eq
      apply unique d a _ _ c
      rw [e]; exact h _ (g.trans eq)

theorem safeLine (i j x y u v r : Int)
    (h : 0 ≤ i ∧ 0 ≤ j ∧ 1 ≤ i+j ∧ i+j ≤ d.K)
    (a : 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ d.B)
    (c : 0 ≤ u ∧ u ≤ i ∧ 0 ≤ v ∧ v ≤ j) :
    Clear d (pt d (x+r*i+u) (y+r*j+v)) := by
  constructor
  · intro eq;obtain ⟨e,f⟩ := ptEq d eq
    exact avoid h a (by omega) c d.big e f
  constructor
  · intro eq;obtain ⟨e,f⟩ := ptEq d eq
    exact avoid h a (by omega) c d.big e f
  · intro eq;obtain ⟨e,f⟩ := ptEq d eq
    exact avoid h a (by omega) c d.big e f

def power (w : List Bool) : Nat → List Bool
| 0 => []
| r+1 => power w r ++ w

theorem obstruction (v w : List Bool) (hv : (v.length:Int) ≤ d.B)
    (hw : 1 ≤ (w.length:Int) ∧ (w.length:Int) ≤ d.K)
    (r : Nat) (p : Q d)
    (eq : run d (v++power w r) (pt d 0 0) = run d (v++power w r) p) : pt d 0 0 = p := by
  have k := d.k1
  have a := counts v
  have b := counts w
  have g := freeRun d v 0 0 (by
    intro u t e
    have c := counts u
    have len := congrArg List.length e
    simp at len
    simpa using safeLine d 1 0 (X u) (Y u) 0 0 0 (by omega) (by omega) (by omega))
  have iter : ∀ n : Nat,
      run d (v++power w n) (pt d 0 0) =
        pt d (X v+n*X w) (Y v+n*Y w) ∧
      ∀ q, run d (v++power w n) (pt d 0 0) = run d (v++power w n) q → pt d 0 0 = q := by
    intro n
    induction n with
    | zero => simpa [power] using g
    | succ n ih =>
      have h := freeRun d w (X v+n*X w) (Y v+n*Y w) (by
        intro u t e
        have c := counts u
        have cu : X w=X u+X t := by simp [e,X,List.count_append]
        have cv : Y w=Y u+Y t := by simp [e,Y,List.count_append]
        have ct := counts t
        exact safeLine d _ _ _ _ _ _ n (by omega) (by omega) (by omega))
      rw [power,←List.append_assoc,cat,ih.1]
      constructor
      · simpa [Int.add_mul,Int.add_assoc] using h.1
      · intro q e
        rw [cat] at e
        apply ih.2
        rw [ih.1];exact h.2 _ e
  exact (iter r).2 p eq
#print axioms obstruction
