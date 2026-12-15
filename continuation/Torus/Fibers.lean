import Family
namespace Torus
variable (d : Params)

def diverted (x : Q d) := x=s d ∨ x=t d
instance (x : Q d) : Decidable (diverted d x) := by unfold diverted; infer_instance
def fiberInput (x : Q d) := diverted d x ∨ x=z d

theorem tripleDistinct : s d ≠ t d ∧ s d ≠ z d ∧ t d ≠ z d := by
  have k := d.k1
  have b := d.b0
  have w := d.wide
  have p := d.p4
  have horizontal : (d.B+1)%d.p ≠ (d.B+2)%d.p := by
    rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  refine ⟨fun e => horizontal (ptEq d e).1, fun e => horizontal (ptEq d e).1, ?_⟩
  intro eq
  have h := (ptEq d eq).2
  rw [Int.neg_emod_eq_sub_emod,Int.neg_emod_eq_sub_emod,
    Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at h
  omega

theorem verticalFiber (x y : Q d) :
    step d true x = step d true y ↔ x=y ∨ (fiberInput d x ∧ fiberInput d y) := by
  have e (u : Q d) : step d true u = shift d true (if diverted d u then z d else u) := by
    simp [step,diverted]
  rw [e,e]
  constructor
  · intro eq
    have h := shiftInj d true _ _ eq
    by_cases a : diverted d x <;> by_cases b : diverted d y
    · exact Or.inr ⟨Or.inl a,Or.inl b⟩
    · simp [a,b] at h
      exact Or.inr ⟨Or.inl a,Or.inr h.symm⟩
    · simp [a,b] at h
      exact Or.inr ⟨Or.inr h,Or.inl b⟩
    · exact Or.inl (by simpa [a,b] using h)
  · rintro (rfl|⟨a,b⟩)
    · rfl
    have g (u : Q d) (h : fiberInput d u) : (if diverted d u then z d else u)=z d := by
      rcases h with p|rfl
      · simp [p]
      · split <;> rfl
    rw [g x a,g y b]

theorem allRoots (q : Q d) :
    ∃ w, w.length ≤ 3*(d.p-1)+1 ∧ ∃ p, p ≠ q ∧ run d w p = run d w q := by
  let x := (q.1.val:Int)
  let y := (q.2.val:Int)
  let p := pt d (x+1) y
  have e := reps d q
  obtain ⟨w,l,hq,hp⟩ := translate d x y (x+1) y ((d.B+1)-x) (-(d.K+d.B)-y)
  have ea : x+((d.B+1)-x)=d.B+1 := by omega
  have eb : x+1+((d.B+1)-x)=d.B+2 := by omega
  have ec : y+ (-(d.K+d.B)-y)=-(d.K+d.B) := by omega
  rw [ea,ec] at hq
  rw [eb,ec] at hp
  refine ⟨w++[true], by simp [l], p, ?_, ?_⟩
  · intro eq
    rw [←e] at eq
    have a := (ptEq d eq).1
    have b := Int.emod_add_cancel_left.mp (show (x+1)%d.p=(x+0)%d.p by simpa using a)
    have p4 := d.p4
    rw [Int.emod_eq_of_lt (by omega) (by omega),Int.zero_emod] at b
    omega
  · rw [cat,cat,← e]
    change step d true (run d w p)=step d true (run d w (pt d x y))
    rw [hp,hq,verticalFiber]
    exact Or.inr ⟨Or.inr rfl,Or.inl (Or.inl rfl)⟩

theorem prefixObstruction (v w u extra : List Bool) (hv : (v.length:Int) ≤ d.B)
    (hw : 1 ≤ (w.length:Int) ∧ (w.length:Int) ≤ d.K)
    (r : Nat) (split : u++extra=v++power w r) (p : Q d)
    (eq : run d u (pt d 0 0)=run d u p) : pt d 0 0 = p := by
  apply obstruction d v w hv hw r p
  rw [←split,cat,cat,eq]

#print axioms verticalFiber
#print axioms tripleDistinct
#print axioms allRoots
#print axioms prefixObstruction
end Torus
