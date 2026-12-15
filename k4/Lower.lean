import Path
namespace Gap
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
inductive Box (k t e d x y : Int) : Prop where
  | A (h : x≥0 ∧ y≥0 ∧ x+y=2*k-1 ∧ y+1≤d)
  | U (h : 1≤x ∧ x≤2*k-2 ∧ x-y=2*k-1 ∧ -y≤d)
  | T (h : 1≤x ∧ x≤t-1 ∧ y= -x ∧ x+1≤d)
  | R (h : t≤x ∧ x≤2*t-1 ∧ y=x+1-2*t ∧ x+1≤d)
  | D (h : x≥0 ∧ y≥0 ∧ x+y=2*t-1 ∧ 2*t+y≤d)
  | V (h : x≤0 ∧ y≤0 ∧ x+y=1-2*k ∧ 2*k-x≤d)
  | H (h : 2*t-2*k+1≤x ∧ x≤3*t-2*k-1 ∧ y=2*t-2*k-x ∧ x+4*k-1≤d)
  | J (h : 3*t-2*k≤x ∧ x≤4*t-2*k-1 ∧ y=x+1-4*t+2*k ∧ x+4*k-1≤d)
  | S (h : x+4*k-1+e≤d ∧ y+4*k-1+e≤d)
def ok (k t e d x y : Int) := Box k t e d x y ∨ Box k t e d y x
variable {k t l e d x y u v b : Int} {c : Bool}

theorem pushA (p : Params k t l e) (hb : 0 ≤ b ∧ b ≤ 1)
    (h : x≥0 ∧ y≥0 ∧ x+y=2*k-1 ∧ y+1≤d) (hx : back k t l b x u) (hy : back k t l b y v) :
    ok k t e (d+1) u v := by
  rcases p with ⟨_,_,_,_⟩
  rcases hx with hh | hh | hh | hh | hh | hh | hh | hh
  ·
    rcases hy with zz | zz | zz | zz | zz | zz | zz | zz
    ·
      omega
    ·
      apply Or.inl; apply Box.A; omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      apply Or.inl; apply Box.T; omega
    ·
      omega
    ·
      omega
  ·
    rcases hy with zz | zz | zz | zz | zz | zz | zz | zz
    ·
      apply Or.inl; apply Box.A; omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
  ·
    omega
  ·
    omega
  ·
    omega
  ·
    rcases hy with zz | zz | zz | zz | zz | zz | zz | zz
    ·
      apply Or.inr; apply Box.T; omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
  ·
    omega
  ·
    omega
theorem pushU (p : Params k t l e) (hb : 0 ≤ b ∧ b ≤ 1)
    (h : 1≤x ∧ x≤2*k-2 ∧ x-y=2*k-1 ∧ -y≤d) (hx : back k t l b x u) (hy : back k t l b y v) :
    ok k t e (d+1) u v := by
  rcases p with ⟨_,_,_,_⟩
  rcases hx with hh | hh | hh | hh | hh | hh | hh | hh
  ·
    rcases hy with zz | zz | zz | zz | zz | zz | zz | zz
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      by_cases z3 : e = 0
      ·
        by_cases z4 : t = 2*k
        ·
          by_cases z5 : v = 0
          ·
            apply Or.inl; apply Box.A; omega
          ·
            apply Or.inl; apply Box.U; omega
        ·
          by_cases z5 : v = 0
          ·
            apply Or.inl; apply Box.A; omega
          ·
            apply Or.inl; apply Box.U; omega
      ·
        by_cases z4 : t = 2*k
        ·
          by_cases z5 : v = 0
          ·
            apply Or.inl; apply Box.A; omega
          ·
            apply Or.inl; apply Box.U; omega
        ·
          by_cases z5 : v = 0
          ·
            apply Or.inl; apply Box.A; omega
          ·
            apply Or.inl; apply Box.U; omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
  ·
    rcases hy with zz | zz | zz | zz | zz | zz | zz | zz
    ·
      omega
    ·
      omega
    ·
      apply Or.inl; apply Box.U; omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
  ·
    omega
  ·
    omega
  ·
    omega
  ·
    omega
  ·
    omega
  ·
    omega
theorem pushT (p : Params k t l e) (hb : 0 ≤ b ∧ b ≤ 1)
    (h : 1≤x ∧ x≤t-1 ∧ y= -x ∧ x+1≤d) (hx : back k t l b x u) (hy : back k t l b y v) :
    ok k t e (d+1) u v := by
  rcases p with ⟨_,_,_,_⟩
  rcases hx with hh | hh | hh | hh | hh | hh | hh | hh
  ·
    rcases hy with zz | zz | zz | zz | zz | zz | zz | zz
    ·
      omega
    ·
      omega
    ·
      apply Or.inl; apply Box.T; omega
    ·
      omega
    ·
      apply Or.inl; apply Box.R; omega
    ·
      omega
    ·
      omega
    ·
      omega
  ·
    rcases hy with zz | zz | zz | zz | zz | zz | zz | zz
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      apply Or.inl; apply Box.T; omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
  ·
    omega
  ·
    omega
  ·
    omega
  ·
    rcases hy with zz | zz | zz | zz | zz | zz | zz | zz
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      apply Or.inl; apply Box.V; omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
  ·
    rcases hy with zz | zz | zz | zz | zz | zz | zz | zz
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      apply Or.inl; apply Box.V; omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
  ·
    omega
theorem pushR (p : Params k t l e) (hb : 0 ≤ b ∧ b ≤ 1)
    (h : t≤x ∧ x≤2*t-1 ∧ y=x+1-2*t ∧ x+1≤d) (hx : back k t l b x u) (hy : back k t l b y v) :
    ok k t e (d+1) u v := by
  rcases p with ⟨_,_,_,_⟩
  rcases hx with hh | hh | hh | hh | hh | hh | hh | hh
  ·
    rcases hy with zz | zz | zz | zz | zz | zz | zz | zz
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      apply Or.inl; apply Box.R; omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
  ·
    rcases hy with zz | zz | zz | zz | zz | zz | zz | zz
    ·
      apply Or.inl; apply Box.D; omega
    ·
      omega
    ·
      apply Or.inl; apply Box.R; omega
    ·
      omega
    ·
      apply Or.inl; apply Box.T; omega
    ·
      omega
    ·
      omega
    ·
      omega
  ·
    omega
  ·
    omega
  ·
    omega
  ·
    omega
  ·
    rcases hy with zz | zz | zz | zz | zz | zz | zz | zz
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      apply Or.inl; apply Box.V; omega
    ·
      omega
    ·
      omega
    ·
      omega
  ·
    omega
theorem pushD (p : Params k t l e) (hb : 0 ≤ b ∧ b ≤ 1)
    (h : x≥0 ∧ y≥0 ∧ x+y=2*t-1 ∧ 2*t+y≤d) (hx : back k t l b x u) (hy : back k t l b y v) :
    ok k t e (d+1) u v := by
  rcases p with ⟨_,_,_,_⟩
  rcases hx with hh | hh | hh | hh | hh | hh | hh | hh
  ·
    rcases hy with zz | zz | zz | zz | zz | zz | zz | zz
    ·
      omega
    ·
      apply Or.inl; apply Box.D; omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      apply Or.inl; apply Box.H; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      omega
  ·
    rcases hy with zz | zz | zz | zz | zz | zz | zz | zz
    ·
      apply Or.inl; apply Box.D; omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
  ·
    omega
  ·
    omega
  ·
    omega
  ·
    rcases hy with zz | zz | zz | zz | zz | zz | zz | zz
    ·
      apply Or.inr; apply Box.H; omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
  ·
    rcases hy with zz | zz | zz | zz | zz | zz | zz | zz
    ·
      apply Or.inl; apply Box.S; omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
  ·
    omega
theorem pushV (p : Params k t l e) (hb : 0 ≤ b ∧ b ≤ 1)
    (h : x≤0 ∧ y≤0 ∧ x+y=1-2*k ∧ 2*k-x≤d) (hx : back k t l b x u) (hy : back k t l b y v) :
    ok k t e (d+1) u v := by
  rcases p with ⟨_,_,_,_⟩
  rcases hx with hh | hh | hh | hh | hh | hh | hh | hh
  ·
    rcases hy with zz | zz | zz | zz | zz | zz | zz | zz
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      apply Or.inl; apply Box.U; omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
  ·
    omega
  ·
    rcases hy with zz | zz | zz | zz | zz | zz | zz | zz
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      apply Or.inl; apply Box.V; omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
  ·
    rcases hy with zz | zz | zz | zz | zz | zz | zz | zz
    ·
      apply Or.inr; apply Box.U; omega
    ·
      omega
    ·
      apply Or.inl; apply Box.V; omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
  ·
    rcases hy with zz | zz | zz | zz | zz | zz | zz | zz
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
  ·
    omega
  ·
    omega
  ·
    omega
theorem pushH (p : Params k t l e) (hb : 0 ≤ b ∧ b ≤ 1)
    (h : 2*t-2*k+1≤x ∧ x≤3*t-2*k-1 ∧ y=2*t-2*k-x ∧ x+4*k-1≤d) (hx : back k t l b x u) (hy : back k t l b y v) :
    ok k t e (d+1) u v := by
  rcases p with ⟨_,_,_,_⟩
  rcases hx with hh | hh | hh | hh | hh | hh | hh | hh
  ·
    rcases hy with zz | zz | zz | zz | zz | zz | zz | zz
    ·
      omega
    ·
      omega
    ·
      apply Or.inl; apply Box.H; omega
    ·
      omega
    ·
      apply Or.inl; apply Box.J; omega
    ·
      omega
    ·
      omega
    ·
      omega
  ·
    rcases hy with zz | zz | zz | zz | zz | zz | zz | zz
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
  ·
    omega
  ·
    omega
  ·
    omega
  ·
    omega
  ·
    omega
  ·
    rcases hy with zz | zz | zz | zz | zz | zz | zz | zz
    ·
      omega
    ·
      omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      omega
    ·
      apply Or.inl; apply Box.H; omega
    ·
      omega
    ·
      omega
    ·
      omega
theorem pushJ (p : Params k t l e) (hb : 0 ≤ b ∧ b ≤ 1)
    (h : 3*t-2*k≤x ∧ x≤4*t-2*k-1 ∧ y=x+1-4*t+2*k ∧ x+4*k-1≤d) (hx : back k t l b x u) (hy : back k t l b y v) :
    ok k t e (d+1) u v := by
  rcases p with ⟨_,_,_,_⟩
  rcases hx with hh | hh | hh | hh | hh | hh | hh | hh
  ·
    rcases hy with zz | zz | zz | zz | zz | zz | zz | zz
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      apply Or.inl; apply Box.J; omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
  ·
    rcases hy with zz | zz | zz | zz | zz | zz | zz | zz
    ·
      apply Or.inl; apply Box.S; omega
    ·
      omega
    ·
      apply Or.inl; apply Box.J; omega
    ·
      omega
    ·
      apply Or.inl; apply Box.H; omega
    ·
      omega
    ·
      omega
    ·
      omega
  ·
    omega
  ·
    omega
  ·
    omega
  ·
    omega
  ·
    omega
  ·
    rcases hy with zz | zz | zz | zz | zz | zz | zz | zz
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
theorem pushS (p : Params k t l e) (_hb : 0 ≤ b ∧ b ≤ 1)
    (h : x+4*k-1+e≤d ∧ y+4*k-1+e≤d) (hx : back k t l b x u) (hy : back k t l b y v) :
    ok k t e (d+1) u v := by
  rcases p with ⟨_,_,_,_⟩
  rcases hx with hh | hh | hh | hh | hh | hh | hh | hh
  ·
    rcases hy with zz | zz | zz | zz | zz | zz | zz | zz
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
  ·
    rcases hy with zz | zz | zz | zz | zz | zz | zz | zz
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
  ·
    rcases hy with zz | zz | zz | zz | zz | zz | zz | zz
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
  ·
    rcases hy with zz | zz | zz | zz | zz | zz | zz | zz
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
  ·
    rcases hy with zz | zz | zz | zz | zz | zz | zz | zz
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
  ·
    rcases hy with zz | zz | zz | zz | zz | zz | zz | zz
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      omega
    ·
      apply Or.inl; apply Box.S; omega
  ·
    rcases hy with zz | zz | zz | zz | zz | zz | zz | zz
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
  ·
    rcases hy with zz | zz | zz | zz | zz | zz | zz | zz
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
    ·
      apply Or.inl; apply Box.S; omega
theorem push (p : Params k t l e) (hb : 0 ≤ b ∧ b ≤ 1)
    (h : Box k t e d x y) (hx : back k t l b x u) (hy : back k t l b y v) :
    ok k t e (d+1) u v := by
  cases h with
  | A h => exact pushA p hb h hx hy
  | U h => exact pushU p hb h hx hy
  | T h => exact pushT p hb h hx hy
  | R h => exact pushR p hb h hx hy
  | D h => exact pushD p hb h hx hy
  | V h => exact pushV p hb h hx hy
  | H h => exact pushH p hb h hx hy
  | J h => exact pushJ p hb h hx hy
  | S h => exact pushS p hb h hx hy
