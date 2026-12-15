import Period
namespace Torus
variable (d : Params)

theorem pointCongr {x y u v : Int}
    (hx : x % d.p = u % d.p) (hy : y % d.p = v % d.p) :
    pt d x y = pt d u v :=
  Prod.ext (Fin.ext (congrArg Int.toNat hx)) (Fin.ext (congrArg Int.toNat hy))

theorem reps (x : Q d) : pt d x.1.val x.2.val = x := by
  rcases x with ⟨a,b⟩
  have temp (u : Fin d.p) : res d (u.val:Int) = u := by
    apply Fin.ext
    have e := val d u.val
    rw [Int.emod_eq_of_lt (by omega) (by have := u.isLt; omega)] at e
    omega
  exact Prod.ext (temp a) (temp b)

theorem runCons (a : Bool) (w : List Bool) (x : Q d) :
    run d (a::w) x = run d w (step d a x) := rfl

theorem horiz (n : Nat) (x y : Int) :
    run d (List.replicate n false) (pt d x y) = pt d (x+n) y := by
  induction n generalizing x with
  | zero => simp [run]
  | succ n ih =>
    rw [List.replicate_succ,runCons,step,if_neg (by simp),shiftPt]
    simp [dx,dy,ih]
    congr 1
    omega

theorem belowClear (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x+y < (d.p:Int)-d.K+1) : Clear d (pt d x y) := by
  have k := d.k1
  have b := d.b0
  have wide := d.wide
  have rx : x % d.p = x := Int.emod_eq_of_lt hx (by omega)
  have ry : y % d.p = y := Int.emod_eq_of_lt hy (by omega)
  have red (X C : Int) (hX : d.B+1 ≤ X ∧ X ≤ d.B+2)
      (hC : d.K+d.B ≤ C ∧ C ≤ d.K+d.B+1)
      (sum : X-C ≥ 1-d.K) (eq : pt d x y = pt d X (-C)) : False := by
    obtain ⟨ex,ey⟩ := ptEq d eq
    rw [rx,Int.emod_eq_of_lt (by omega) (by omega)] at ex
    have c : (-C)%d.p = (d.p:Int)-C := by
      rw [Int.emod_eq_add_self_emod (a := -C), show -C+(d.p:Int)=(d.p:Int)-C by omega, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [ry,c] at ey
    omega
  exact ⟨red _ _ (by omega) (by omega) (by omega),
    red _ _ (by omega) (by omega) (by omega),
    red _ _ (by omega) (by omega) (by omega)⟩

theorem lower (w : List Bool) (p : Q d) (ne : p ≠ pt d 0 0)
    (eq : run d w p = run d w (pt d 0 0)) : (d.p:Int)-d.K+2 ≤ w.length := by
  apply Classical.byContradiction
  intro short
  cases e : w.reverse with
  | nil =>
      have em : w = [] := by rw [←List.reverse_reverse w,e]; rfl
      subst w
      exact ne eq
  | cons a rev =>
      have em : w = rev.reverse ++ [a] := by rw [←List.reverse_reverse w,e,List.reverse_cons]
      rw [em,cat,cat] at eq
      have len : (w.length:Int) = (rev.reverse.length:Int)+1 := by rw [em]; simp
      have h := freeRun d rev.reverse 0 0 (by
        intro u v eq
        have le := congrArg List.length eq
        rw [List.length_append] at le
        have c := counts u
        exact belowClear d _ _ (by omega) (by omega) (by omega))
      apply ne
      apply (h.2 p ?_).symm
      dsimp [run] at eq ⊢
      apply unique d a
      · rw [show List.foldl (fun u b => step d b u) (pt d 0 0) rev.reverse = _ from h.1]
        have c := counts rev.reverse
        exact belowClear d _ _ (by omega) (by omega) (by omega)
      · exact eq.symm

theorem vert (n : Nat) (x y : Int)
    (safe : ∀ j : Nat, j<n → pt d x (y+j) ≠ s d ∧ pt d x (y+j) ≠ t d) :
    run d (List.replicate n true) (pt d x y) = pt d x (y+n) := by
  induction n generalizing y with
  | zero => simp [run]
  | succ n ih =>
    have here := safe 0 (by omega)
    simp only [Int.natCast_zero,Int.add_zero] at here
    rw [List.replicate_succ,runCons,step,if_neg (by simp [here.1,here.2]),shiftPt]
    simp only [dx,dy,if_true,Int.add_zero]
    rw [ih]
    · congr 1; omega
    · intro j hj
      simpa [Int.add_assoc,Int.add_comm (1:Int)] using safe (j+1) (by omega)

theorem exactThreshold :
    ∃ w : List Bool, (w.length:Int)=(d.p:Int)-d.K+2 ∧
      ∃ p : Q d, p ≠ pt d 0 0 ∧ run d w p = run d w (pt d 0 0) := by
  let a := (d.B+1).toNat
  let b := ((d.p:Int)-d.K-d.B).toNat
  have k := d.k1
  have b0 := d.b0
  have wd := d.wide
  have ha : (a:Int) = d.B+1 := by dsimp [a]; omega
  have hb : (b:Int) = (d.p:Int)-d.K-d.B := by dsimp [b]; omega
  have h1 : ∀ j : Nat, j < b → pt d (d.B+1) j ≠ s d ∧ pt d (d.B+1) j ≠ t d := by
    intro j hj
    exact ⟨(belowClear d _ _ (by omega) (by omega) (by omega)).1,
      (belowClear d _ _ (by omega) (by omega) (by omega)).2.1⟩
  have h2 : ∀ j : Nat, j < b → pt d (d.B+2) (-1+j) ≠ s d ∧ pt d (d.B+2) (-1+j) ≠ t d := by
    intro j hj
    constructor
    · intro e
      have h := (ptEq d e).1
      rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at h
      omega
    · intro e
      have h := (ptEq d e).2
      have target : (-(d.K+d.B+1))%d.p = (b:Int)-1 := by
        rw [Int.emod_eq_add_self_emod (a := -(d.K+d.B+1))]
        rw [show -(d.K+d.B+1)+(d.p:Int) = (b:Int)-1 by omega,Int.emod_eq_of_lt (by omega) (by omega)]
      rw [target] at h
      by_cases jz : j = 0
      · rw [jz] at h
        simp only [Int.natCast_zero,Int.add_zero] at h
        rw [Int.emod_eq_add_self_emod (a := -1),Int.emod_eq_of_lt (by omega) (by omega)] at h
        omega
      · rw [Int.emod_eq_of_lt (by omega) (by omega)] at h
        omega
  refine ⟨List.replicate a false ++ List.replicate b true ++ [true],?_,pt d 1 (-1),?_,?_⟩
  · simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil,Int.natCast_add]
    omega
  · intro eq
    have h := (ptEq d eq).1
    have p4 := d.p4
    rw [Int.emod_eq_of_lt (by omega) (by omega),Int.zero_emod] at h
    omega
  · rw [cat,cat,cat,cat,horiz,horiz,ha,Int.zero_add,show 1+(d.B+1)=d.B+2 by omega,vert d b (d.B+2) (-1) h2,vert d b (d.B+1) 0 (by simpa using h1)]
    have es : pt d (d.B+1) (0+(b:Int)) = s d := by
      apply pointCongr d rfl
      rw [Int.emod_eq_add_self_emod (a := -(d.K+d.B))]
      congr 1; omega
    have et : pt d (d.B+2) (-1+(b:Int)) = t d := by
      apply pointCongr d rfl
      rw [Int.emod_eq_add_self_emod (a := -(d.K+d.B+1))]
      congr 1; omega
    rw [es,et]
    simp [run,step]

#print axioms lower
#print axioms exactThreshold
end Torus
