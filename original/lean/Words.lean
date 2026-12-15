import Potentials
namespace Physical
set_option maxHeartbeats 5000000

def pos (m h : Int) (i : Bool) (r : Int) : Point :=
  (i,if r < size m h i then size m h i - 1 - r else r - size m h i)

def baseBit (m h : Int) (i : Bool) :=
  size m h i + (if i then (if h=1 then 0 else (m-1)%2) else 0)

def alt (c : Int) : Nat → List Bool
  | 0 => []
  | k+1 => decide (c%2=1) :: alt (c+1) k

theorem len_alt (c : Int) (k : Nat) : (alt c k).length = k := by
  induction k generalizing c <;> simp_all [alt]

theorem along (m h : Int) (i : Bool) (r c : Int) (k : Nat)
    (start : 0 ≤ r) (stop : r+k < 2 * size m h i)
    (par : c%2 = (baseBit m h i + r)%2) :
    run m h (pos m h i r) (alt c k) = pos m h i (r+k) := by
  induction k generalizing r c with
  | zero => simp [alt,run]
  | succ k ih =>
    have singleStep : step m h (if decide (c%2=1) then 1 else 0) (pos m h i r)
         = pos m h i (r+1) := by
      unfold baseBit at par
      simp only [step,pos,decide_eq_true_eq,Prod.mk.injEq,Int.max_def]
      let a : Int := if i then (if h=1 then 0 else (m-1)%2) else 0
      generalize ha : (if i then (if h=1 then 0 else (m-1)%2) else 0 : Int) = z at *
      clear ha a
      repeat' first | omega | split | (apply Prod.ext <;> first | rfl | (simp only <;> omega))
    simp only [alt, run, singleStep]
    rw [ih (r+1) (c+1) (by omega) (by omega) (by omega)]
    congr 1
    omega

theorem join (m h : Int) (p : Point) (w v : List Bool) :
    run m h p (w ++ v) = run m h (run m h p w) v := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih => simp [run, ih]

def seg (c k : Int) : List Bool := alt c k.toNat ++ [decide ((c+k)%2=1)]

theorem segment (m h : Int) (i : Bool) (r c k : Int) (p q : Point)
    (pin : p = pos m h i r)
    (start : 0 ≤ r) (hk : 0 ≤ k) (stop : r+k < 2 * size m h i)
    (par : c%2 = (baseBit m h i + r)%2)
    (pout : step m h ((c+k)%2) (pos m h i (r+k)) = q) :
    run m h p (seg c k) = q := by
  unfold seg
  rw [join,pin,along _ _ _ _ _ _ start (by omega) par,Int.toNat_of_nonneg hk]
  simp only [run,decide_eq_true_eq]
  rw [show (if (c+k)%2=1 then 1 else 0 : Int) = (c+k)%2 by split <;> omega]
  exact pout

def u (m h : Int) := m - 1 + h - extra m h
def firstC (m h : Int) := if h=1 then 0 else (m-1)%2

theorem seg0 (m h : Int) (hm : m ≥ 5) (hh : h=0 ∨ h=1) :
    run m h (true,0) (seg (firstC m h) (m+h-1)) = (pos m h false (u m h)) := by
  apply segment m h true (m+h)
  all_goals
    have hr : m%2=0 ∨ m%2=1 := by omega
    rcases hh with rfl|rfl <;> rcases hr with hr|hr <;>
      simp [step, pos, u, baseBit, firstC, extra, size, hr, Int.max_def] <;>
        repeat' first | omega | rfl | split | (apply Prod.ext <;> first | rfl | (simp only <;> omega))

theorem seg1 (m h : Int) (hm : m ≥ 5) (hh : h=0 ∨ h=1) :
    run m h (pos m h false (u m h+2-m-h)) (seg (firstC m h) (m+h-1)) = (pos m h false (u m h+2)) := by
  apply segment m h false (u m h+2-m-h)
  all_goals
    have hr : m%2=0 ∨ m%2=1 := by omega
    rcases hh with rfl|rfl <;> rcases hr with hr|hr <;>
      simp [step, pos, u, baseBit, firstC, extra, size, hr, Int.max_def] <;>
        repeat' first | omega | rfl | split | (apply Prod.ext <;> first | rfl | (simp only <;> omega))

theorem seg2 (m h : Int) (hm : m ≥ 5) (hh : h=0 ∨ h=1) :
    run m h (pos m h false (u m h)) (seg (m+u m h) (2*m-3-u m h)) = (pos m h false 1) := by
  apply segment m h false (u m h)
  all_goals
    have hr : m%2=0 ∨ m%2=1 := by omega
    rcases hh with rfl|rfl <;> rcases hr with hr|hr <;>
      simp [step, pos, u, baseBit, firstC, extra, size, hr, Int.max_def] <;>
        repeat' first | omega | rfl | split | (apply Prod.ext <;> first | rfl | (simp only <;> omega))

theorem seg3 (m h : Int) (hm : m ≥ 5) (hh : h=0 ∨ h=1) :
    run m h (pos m h false (u m h+2)) (seg (m+u m h) (2*m-3-u m h)) = (pos m h true (2*(m+h)+1-u m h)) := by
  apply segment m h false (u m h+2)
  all_goals
    have hr : m%2=0 ∨ m%2=1 := by omega
    rcases hh with rfl|rfl <;> rcases hr with hr|hr <;>
      simp [step, pos, u, baseBit, firstC, extra, size, hr, Int.max_def] <;>
        repeat' first | omega | rfl | split | (apply Prod.ext <;> first | rfl | (simp only <;> omega))

theorem seg4 (m h : Int) (hm : m ≥ 5) (hh : h=0 ∨ h=1) :
    run m h (pos m h false 1) (seg (m+1) (u m h-2)) = (false,0) := by
  apply segment m h false (1)
  all_goals
    have hr : m%2=0 ∨ m%2=1 := by omega
    rcases hh with rfl|rfl <;> rcases hr with hr|hr <;>
      simp [step, pos, u, baseBit, firstC, extra, size, hr, Int.max_def] <;>
        repeat' first | omega | rfl | split | (apply Prod.ext <;> first | rfl | (simp only <;> omega))

theorem seg5 (m h : Int) (hm : m ≥ 5) (hh : h=0 ∨ h=1) :
    run m h (pos m h true (2*(m+h)+1-u m h)) (seg (m+1) (u m h-2)) = (false,0) := by
  apply segment m h true (2*(m+h)+1-u m h)
  all_goals
    have hr : m%2=0 ∨ m%2=1 := by omega
    rcases hh with rfl|rfl <;> rcases hr with hr|hr <;>
      simp [step, pos, u, baseBit, firstC, extra, size, hr, Int.max_def] <;>
        repeat' first | omega | rfl | split | (apply Prod.ext <;> first | rfl | (simp only <;> omega))

def witness (m h : Int) :=
   (seg (firstC m h) (m+h-1) ++ seg (m+u m h) (2*m-3-u m h)) ++ seg (m+1) (u m h-2)

theorem matching (m h : Int) (hm : m ≥ 5) (hh : h=0 ∨ h=1) :
    ∃ (q : Point) (w : List Bool), valid m h q ∧ q ≠ (true,0) ∧
    run m h (true,0) w = run m h q w ∧ (w.length : Int) = 3*(2*m+h)/2-3 := by
  refine ⟨pos m h false (u m h+2-m-h), witness m h, ?_, ?_, ?_, ?_⟩
  · simp [valid,pos,size,u,extra]
    repeat' first | omega | split | constructor
  · simp [pos]
  · unfold witness
    rw [join,join,seg0 m h hm hh,seg2 m h hm hh,seg4 m h hm hh,
        join,join,seg1 m h hm hh,seg3 m h hm hh,seg5 m h hm hh]
  · simp [witness,seg,len_alt,u,extra]
    split <;> omega

#print axioms matching
end Physical
