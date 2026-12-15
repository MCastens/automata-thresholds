import Exact
namespace Gap
set_option maxHeartbeats 1500000
variable {k t l e d x y u v b : Int} {c : Bool}
def M (k t l d x y : Int) := ∃ w : List Bool, (w.length : Int) = d ∧ run k t l x w = run k t l y w

theorem add (h : M k t l d x y) (a : Bool) (s : step k t l a u = x) (r : step k t l a v = y)
    (he : b = d+1) : M k t l b u v := by
  obtain ⟨w, hw, hm⟩ := h
  refine ⟨a::w, ?_, ?_⟩
  · simp only [List.length_cons]; omega
  · change run k t l (step k t l a u) w = run k t l (step k t l a v) w
    rw [s,r,hm]

theorem ladder {P : Int → Prop} {a z : Int} (lo : a ≤ z) (ha : P a)
    (hs : ∀ i, a ≤ i → i < z → P i → P (i+1)) : P z := by
  suffices h : ∀ n : Nat, a+n ≤ z → P (a+n) by
    have h' := h (z-a).toNat (by omega)
    rwa [show a + ((z-a).toNat : Int) = z by omega] at h'
  intro n
  induction n with
  | zero => simpa using fun (_ : a ≤ z) => ha
  | succ n ih =>
    intro hn
    rw [show a+((n.succ : Nat) : Int) = a+n+1 by omega]
    exact hs _ (by omega) (by omega) (ih (by omega))

theorem parity (i : Int) : ∃ a : Bool, i%2 = a.toNat := by
  by_cases h : i%2 = 0
  · exact ⟨false, by simpa⟩
  · exact ⟨true, by simp; omega⟩

theorem climb (hz : 0 ≤ x) (_hl : x+1 ≤ l) (ha : x%2 = c.toNat) :
    step k t l c (x+1) = x := by
  unfold step
  (repeat' split) <;> omega

def dep (t x : Int) := max (-x) (x+1-2*t)
theorem turn (p : Params k t l e) (hz : 1 ≤ x) (hl : x < 2*t-1) (ha : x%2 = c.toNat) :
    step k t l c (dep t (x+1)) = dep t x := by
  rcases p with ⟨_,_,_,_⟩
  cases c <;> simp [step, dep] at * <;> (repeat' split) <;> omega

theorem base (p : Params k t l e) : M k t l (2*t) (2*t-1) 0 := by
  have a := p.hk
  have b := p.ht
  have g := p.hl
  have init : M k t l 1 (2*k-1) 0 := by
    refine ⟨[true], rfl, ?_⟩
    change step k t l true (2*k-1) = step k t l true 0
    simp [step]; (repeat' split) <;> omega
  have m : M k t l 2 1 (dep t 1) := by
    have h : M k t l 1 0 (2*k-1) := by
      obtain ⟨w,hw,hr⟩ := init
      exact ⟨w,hw,hr.symm⟩
    apply add h false
    · simp [step]
    · rw [show dep t 1 = -1 by unfold dep; omega]; simp [step]
    · rfl
  have f := ladder (P:=fun i => M k t l (i+1) i (dep t i)) (a:=1) (z:=2*t-1)
    (by omega) m (by
      intro i hi hi' ih
      obtain ⟨c,hc⟩ := parity i
      exact add ih c (climb (by omega) (by omega) hc) (turn p hi hi' hc) rfl)
  dsimp only at f
  rwa [show dep t (2*t-1) = 0 by unfold dep; omega, show 2*t-1+1=2*t by omega] at f

theorem fork (p : Params k t l e) : M k t l (2*t+(2*k-1)) (2*t-2*k) (2*k-1) := by
  have a := p.hk
  have b := p.ht
  have g := p.hl
  have f := ladder (P:=fun i => M k t l (2*t+i) (2*t-1-i) i) (a:=0) (z:=2*k-1)
    (by omega) (by simpa using base p) (by
      intro i hi hi' ih
      obtain ⟨c,hc⟩ := parity i
      apply add ih c _ (climb hi (by omega) hc) (by omega)
      unfold step
      (repeat' split) <;> omega)
  dsimp only at f
  rwa [show 2*t-1-(2*k-1) = 2*t-2*k by omega] at f

theorem branch (p : Params k t l e) :
    M k t l (2*t+2*k) (2*t-2*k+1) (-1) := by
  have a := p.hk
  have b := p.ht
  have g := p.hl
  apply add (fork p) false
  · apply climb <;> first | omega | simp <;> omega
  · simp [step]
  · omega

theorem short (p : Params k t l e) (h : l < 4*t-2*k) :
    M k t l (l+4*k-1) l (dep t (l-(2*t-2*k))) := by
  have a := p.hk
  have b := p.ht
  have g := p.hl
  have m := ladder (P:=fun i => M k t l (i+4*k-1) i (dep t (i-(2*t-2*k))))
    (a:=2*t-2*k+1) (z:=l) (by omega) (by
      dsimp only
      rw [show 2*t-2*k+1+4*k-1 = 2*t+2*k by omega,
          show dep t (2*t-2*k+1-(2*t-2*k)) = -1 by unfold dep; omega]
      exact branch p) (by
      intro i hi hi' ih
      obtain ⟨c,hc⟩ := parity i
      rw [show i+1-(2*t-2*k) = i-(2*t-2*k)+1 by omega]
      apply add ih c (climb (by omega) (by omega) hc)
      · apply turn p <;> omega
      · omega)
  exact m

theorem long (p : Params k t l e) (h : l ≥ 4*t-2*k) :
    M k t l (l+4*k-1+e) l (l-(2*t-2*k)) := by
  have a := p.hk
  have b := p.ht
  have g := p.hl
  have z := p.he
  have init : M k t l (2*t-2*k+4*k-1+e) (2*t-2*k) 0 := by
    by_cases w : t = 2*k
    · obtain ⟨ww, hh, rr⟩ := fork p
      have rev : M k t l (2*t+(2*k-1)) (2*k-1) (2*t-2*k) := ⟨ww, hh, rr.symm⟩
      apply add rev true
      · simp [step]; (repeat' split) <;> omega
      · simp [step]; omega
      · omega
    · apply add (branch p) false
      · simp [step]; (repeat' split) <;> omega
      · simp [step]
      · omega
  exact ladder (P:=fun i => M k t l (i+4*k-1+e) i (i-(2*t-2*k)))
    (a:=2*t-2*k) (z:=l) (by omega) (by simpa using init) (by
      intro i hi hi' ih
      obtain ⟨c,hc⟩ := parity i
      rw [show i+1-(2*t-2*k) = i-(2*t-2*k)+1 by omega]
      apply add ih c (climb (by omega) (by omega) hc)
      · apply climb <;> omega
      · omega)

def Exact (k t l d : Int) :=
  (∃ y, state t l y ∧ l ≠ y ∧ M k t l d l y) ∧
  ∀ y, state t l y → l ≠ y → ∀ w : List Bool,
    run k t l l w = run k t l y w → d ≤ w.length

theorem K4 (k t j : Int) (hk : k ≥ 2) (ht : t ≥ 2*k) (hj : 2*t ≤ 2*k+j) :
    Exact k t (2*k+j) (2*k+j+4*k-1+
      (if j < 4*(t-k) then 0 else if t = 2*k then 1 else 2)) := by
  let l := 2*k+j
  let e : Int := if j < 4*(t-k) then 0 else if t = 2*k then 1 else 2
  have p : Params k t l e := by
    refine ⟨hk,ht,hj,?_⟩
    unfold l e
    (repeat' split) <;> omega
  change Exact k t l (l+4*k-1+e)
  have hl := p.hl
  constructor
  · by_cases h : l < 4*t-2*k
    · have he := p.he
      rw [show e = 0 by omega, Int.add_zero]
      exact ⟨_, by unfold state dep; omega, by unfold dep; omega, short p h⟩
    · exact ⟨_, by unfold state; omega, by omega, long p (by omega)⟩
  · intro y sy hn w hit
    exact lower p w sy hn hit
#print axioms K4
