import Automata
namespace Alycon
variable {n : Nat} {D : DFA n}

/-- A local certificate for a two-arc eventual cycle. No merger hypothesis.
Depth counts forward steps until reaching the cycle. -/
structure Arcs (D : DFA n) where
  P : Int
  A : Int
  C : Int
  δ : Int
  left : 0 < A
  right : A < P
  h : Fin n → Bool → Int
  d : Fin n → Bool → Nat
  parity : ∀ x y b, (h y b - h x b) % 2 = 0
  inc : ∀ x b, h (D x b) (!b) % P = (h x b + 1) % P
  step : ∀ x b, d (D x b) (!b) = d x b - 1
  unique : ∀ x y b, d x b = 0 → d y b = 0 → h x b % P = h y b % P → x = y
  flip : ∀ x b, d x b = 0 →
    h x (!b) % P = (C + (if h x b % P < A then 0 else δ) - h x b % P) % P

namespace Arcs
variable (T : Arcs D)

theorem turn (x y : Fin n) (b : Bool) (t : Nat) :
    ∃ (w : Word) (e : Bool), ∀ z, z = x ∨ z = y →
       T.d (run D z w) e = T.d z b - t ∧
       T.h (run D z w) e % T.P = (T.h z b + t) % T.P := by
  induction t generalizing x y b with
  | zero => exact ⟨[],b,fun z _ => by simp [run]⟩
  | succ t ih =>
    obtain ⟨w,e,H⟩ := ih (D x b) (D y b) (!b)
    refine ⟨b :: w,e,fun z hz => ?_⟩
    obtain ⟨u,v⟩ := H (D z b) (by rcases hz with rfl|rfl <;> simp)
    simp only [run]
    constructor
    · rw [u,T.step]; omega
    · rw [v,Int.add_emod (T.h (D z b) (!b)), T.inc, ← Int.add_emod]
      congr 1; omega

theorem place (x y : Fin n) (b : Bool) (i j : Int)
    (hi : 0 ≤ i) (hij : i ≤ j) (hj : j < T.P)
    (gap : (T.h y b - T.h x b) % T.P = (j-i) % T.P) :
    ∃ (w : Word) (e : Bool),
       T.d (run D x w) e = 0 ∧ T.d (run D y w) e = 0 ∧
       T.h (run D x w) e % T.P = i ∧ T.h (run D y w) e % T.P = j := by
  let m := T.d x b + T.d y b
  let a := i - T.h x b - (m : Int)
  have ha : 0 ≤ a % T.P := Int.emod_nonneg _ (by omega)
  obtain ⟨w,e,H⟩ := T.turn x y b (m + (a % T.P).toNat)
  obtain ⟨dx,hx⟩ := H x (.inl rfl)
  obtain ⟨dy,hy⟩ := H y (.inr rfl)
  refine ⟨w,e,by unfold m at *; omega,by unfold m at *; omega,?_,?_⟩
  · rw [hx,Int.natCast_add,Int.toNat_of_nonneg ha,← Int.add_assoc,Int.add_emod_emod]
    rw [show T.h x b + m + a = i by unfold a; omega,Int.emod_eq_of_lt hi (by omega)]
  · rw [hy,Int.natCast_add,Int.toNat_of_nonneg ha,← Int.add_assoc,Int.add_emod_emod]
    rw [show T.h y b + m + a = T.h y b - T.h x b + i by unfold a; omega,
        Int.add_emod,gap,← Int.add_emod,Int.sub_add_cancel,Int.emod_eq_of_lt (by omega) hj]

/-- One cross-arc reflection and a swap reduce a multiplier by one. -/
theorem eliminate (k : Nat) (x y : Fin n) (b : Bool)
    (gap : (T.h y b - T.h x b) % T.P = ((k : Int) * T.δ) % T.P) :
    ∃ w, run D x w = run D y w := by
  have hp : 0 < T.P := Int.lt_trans T.left T.right
  induction k generalizing x y b with
  | zero =>
    obtain ⟨w,e,dx,dy,u,v⟩ := T.place x y b 0 0 (by omega) (by omega) hp (by simpa using gap)
    exact ⟨w,T.unique _ _ e dx dy (u.trans v.symm)⟩
  | succ k ih =>
    let r := ((↑(k+1 : Nat) : Int) * T.δ) % T.P
    have hr : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have hr' : r < T.P := Int.emod_lt_of_pos _ hp
    by_cases hz : r = 0
    · obtain ⟨w,e,dx,dy,u,v⟩ := T.place x y b 0 0 (by omega) (by omega) hp (by rw [gap]; simpa using hz)
      exact ⟨w,T.unique _ _ e dx dy (u.trans v.symm)⟩
    have hl := T.left
    have hu := T.right
    let i := max 0 (T.A-r)
    have hi : i < T.A := by unfold i; omega
    have hj : ¬ i+r < T.A := by unfold i; omega
    obtain ⟨w,e,dx,dy,u,v⟩ := T.place x y b i (i+r) (by unfold i; omega)
      (by omega) (by unfold i; omega) (by rw [gap,show i+r-i = r by omega,Int.emod_eq_of_lt hr hr'])
    have g : (T.h (run D x w) (!e) - T.h (run D y w) (!e)) % T.P =
          ((k : Int) * T.δ) % T.P := by
      rw [Int.sub_emod,T.flip _ _ dx,T.flip _ _ dy,u,v,if_pos hi,if_neg hj,
          Int.emod_sub_emod,Int.sub_emod_emod,show T.C + 0 - i - (T.C + T.δ - (i+r)) = r - T.δ by omega]
      unfold r
      rw [Int.emod_sub_emod,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_sub_cancel]
    obtain ⟨z,he⟩ := ih _ _ _ g
    exact ⟨w ++ z,by rw [run_append,run_append]; exact he.symm⟩

theorem pairwise_reset (merge : ∀ x y, ∃ w, run D x w = run D y w) : Sync D := by
  have contract (xs : List (Fin n)) :
      ∃ w, ∀ x ∈ xs, ∀ y ∈ xs, run D x w = run D y w := by
    induction xs with
    | nil => exact ⟨[],by simp⟩
    | cons a xs ih =>
      obtain ⟨w,hw⟩ := ih
      cases xs with
      | nil => exact ⟨[],by simp⟩
      | cons c cs =>
        obtain ⟨v,hv⟩ := merge (run D a w) (run D c w)
        have h (x) (hx : x ∈ a :: c :: cs) : run D x (w ++ v) = run D (run D c w) v := by
          rw [run_append]
          rcases List.mem_cons.mp hx with rfl|hx
          · exact hv
          · rw [hw x hx c (by simp)]
        exact ⟨w ++ v,fun x hx y hy => (h x hx).trans (h y hy).symm⟩
  obtain ⟨w,h⟩ := contract (List.finRange n)
  have mem (x : Fin n) : x ∈ List.finRange n := List.mem_iff_getElem.mpr ⟨x.val,by simp,by simp⟩
  exact ⟨w,fun x y => h x (mem x) y (mem y)⟩

/-- A Bézout witness for the gcd-two criterion suffices. -/
theorem bezout (u v : Int) (eq : u * T.δ + v * T.P = 2) : Sync D := by
  apply pairwise_reset
  intro x y
  let a := T.h y false - T.h x false
  let t := a / 2
  have p : a % 2 = 0 := T.parity x y false
  have e : a = t * 2 := by unfold t; omega
  have pos := Int.lt_trans T.left T.right
  have hn : 0 ≤ t*u % T.P := Int.emod_nonneg _ (by omega)
  apply T.eliminate (t*u % T.P).toNat x y false
  change a % T.P = _
  rw [Int.toNat_of_nonneg hn]
  calc
    a % T.P = (t * (u * T.δ + v * T.P)) % T.P := by rw [eq, ← e]
    _ = (t*u*T.δ) % T.P := by rw [Int.mul_add,← Int.mul_assoc,← Int.mul_assoc t v,Int.add_mul_emod_self]
    _ = _ := by rw [Int.mul_emod (t*u),Int.mul_emod (t*u % T.P) T.δ,Int.emod_emod]

theorem delta_two (eq : T.δ = 2) : Sync D := T.bezout 1 0 (by simp [eq])

#print axioms delta_two
end Arcs
end Alycon
