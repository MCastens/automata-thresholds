import Std
namespace Gap
set_option maxHeartbeats 3000000
structure Params (k t l e : Int) : Prop where
  hk : 2 ≤ k
  ht : 2*k ≤ t
  hl : 2*t ≤ l
  he : (l < 4*t - 2*k ∧ e = 0) ∨
       (l ≥ 4*t - 2*k ∧ ((t = 2*k ∧ e = 1) ∨ (t > 2*k ∧ e = 2)))
def state (t l x : Int) := 1-t ≤ x ∧ x ≤ l
-- Signed u_i=i, J=0, v_i=-i. false = a, true = b.
def step (k t l : Int) (c : Bool) (x : Int) : Int :=
 if x = 0 then (if c then 2*k else -1)
 else if x = -1 ∧ c = false then 2*k-1
 else if x > 0 then (if x % 2 = c.toNat then min l (x+1) else x-1)
 else (if x % 2 = c.toNat then max (1-t) (x-1) else x+1)
variable {k t l e x y u v d : Int} {c : Bool}
theorem closed (p : Params k t l e) (s : state t l x) :
    state t l (step k t l c x) := by
  rcases p with ⟨_,_,_,_⟩
  unfold state at *
  unfold step
  (repeat' split) <;> omega

def back (k t l b x u : Int) : Prop :=
  (0 ≤ x ∧ x%2 = b ∧ x < l ∧ u = x+1) ∨
  (2 ≤ x ∧ x%2 ≠ b ∧ u = x-1) ∨
  (x < 0 ∧ x%2 = b ∧ x > 1-t ∧ u = x-1) ∨
  (x < 0 ∧ x%2 ≠ b ∧ u = x+1) ∨
  (x = 1-t ∧ x%2 = b ∧ u = x) ∨
  (x = 2*k-1 ∧ b = 0 ∧ u = -1) ∨
  (x = 2*k ∧ b = 1 ∧ u = 0) ∨
  (x = l ∧ x%2 = b ∧ u = x)
theorem inv (p : Params k t l e) (s : state t l u) (h : step k t l c u = x) :
    back k t l c.toNat x u := by
  rcases p with ⟨_,_,_,_⟩
  unfold state at s
  unfold back
  cases c <;> simp only [step,Bool.toNat_false,Bool.toNat_true,Bool.true_eq_false,if_true,Bool.false_eq_true,if_false,and_false,and_true] at *
  · split at h
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    split at h
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    split at h
    · split at h
      · by_cases z : u = l
        · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; omega
        · apply Or.inr; apply Or.inl; omega
      · apply Or.inl; omega
    · split at h
      · by_cases z : u = 1-t
        · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
        · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
      · apply Or.inr; apply Or.inr; apply Or.inl; omega
  · split at h
    · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
    split at h
    · split at h
      · by_cases z : u = l
        · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; omega
        · apply Or.inr; apply Or.inl; omega
      · apply Or.inl; omega
    · split at h
      · by_cases z : u = 1-t
        · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
        · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; omega
      · apply Or.inr; apply Or.inr; apply Or.inl; omega

