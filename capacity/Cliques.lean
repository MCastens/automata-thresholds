import Capacity
namespace Capacity
variable {Q A : Type} {δ : A → Q → Q} {S : List Q} {h : Nat}
def clique (δ : A → Q → Q) (h : Nat) (B : Q → Bool) :=
  ∀ x y, B x → B y → x ≠ y → ∃ u, List.length u ≤ h ∧ run δ u x = run δ u y
def row (s : Nat) (B : Q → Bool) : Row Q := fun x => (if B x then (s : Int) else 0) - 1

theorem countValue (s : Nat) (B : Q → Bool) (w : List A) :
    eval δ S w (row s B) =
    ↑(S.countP fun x => B (run δ w x)) * (s : Int) - (S.length : Int) := by
  induction S with
  | nil => simp [eval,val]
  | cons x l ih =>
    simp only [eval,val,List.map_cons,List.sum_cons] at *
    rw [ih,List.countP_cons]
    simp only [pull,row] at *
    cases e : B (run δ w x) <;> simp [e,Int.add_mul] <;> omega

theorem cliqueBound (nod : S.Nodup) (B : Q → Bool) (cl : clique δ h B) (w : List A)
    (safe : ∀ u : List A, u.length ≤ h → ¬ compress δ S (w++u)) :
    (S.countP fun x => B (run δ w x)) ≤ 1 := by
  induction S with
  | nil => simp
  | cons x l ih =>
    obtain ⟨nxl,nd⟩ := List.nodup_cons.mp nod
    have low := ih nd (by
      intro u hu bad
      obtain ⟨i,hi,j,hj,hij,e⟩ := bad
      exact safe u hu ⟨i,by simp [hi],j,by simp [hj],hij,e⟩)
    rw [List.countP_cons]
    split
    next hx =>
      have z : ¬ 0 < (l.countP fun a => B (run δ w a)) := by
        intro b
        obtain ⟨y,hy,hby⟩ := List.countP_pos_iff.mp b
        have ne : x ≠ y := by intro eq; subst y; exact nxl hy
        by_cases eq : run δ w x = run δ w y
        · exact safe [] (by simp) ⟨x,by simp,y,by simp [hy],ne,by simpa using eq⟩
        obtain ⟨u,hu,hit⟩ := cl _ _ hx hby eq
        apply safe u hu
        refine ⟨x,by simp,y,by simp [hy],ne,?_⟩
        simpa only [run,List.foldl_append] using hit
      omega
    next => omega

def covers (s : Nat) (bs : List (Q → Bool)) :=
  ∀ x, (bs.countP fun B => B x) * s ≥ bs.length

theorem totalValue (s : Nat) (bs : List (Q → Bool)) (x : Q) :
    total (bs.map (row s)) x =
      ↑((bs.countP fun B => B x)*s) - (bs.length : Int) := by
  induction bs with
  | nil => simp [total]
  | cons B bs ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    rw [ih,List.countP_cons]
    cases e : B x <;> simp [row,e,Nat.add_mul] <;> omega

theorem liftClique (nod : S.Nodup) (bs : List (Q → Bool)) (cov : covers S.length bs)
    (all : ∀ B ∈ bs, clique δ h B) (B : Q → Bool) (mem : B ∈ bs) :
    certified δ S h (row S.length B) := by
  refine ⟨[],bs.map (row S.length),row S.length B,h,by simp,rfl,List.mem_map_of_mem mem,?_,?_⟩
  · intro x
    rw [totalValue]
    have := cov x
    omega
  · intro w safe r hr
    obtain ⟨D,hd,rfl⟩ := List.mem_map.mp hr
    rw [countValue]
    have low := cliqueBound nod D (all D hd) w safe
    have p := Int.mul_le_mul_of_nonneg_right
      (show ((S.countP fun x => D (run δ w x)) : Int) ≤ 1 by omega)
      (show (0:Int) ≤ S.length by omega)
    simpa using (show ((S.countP fun x => D (run δ w x)) : Int) * S.length -
      (S.length:Int) ≤ 0 by rw [Int.one_mul] at p; omega)

def diff (x y : Q) (f : Row Q) := f x - f y
theorem diffTest (x y : Q) : test (diff x y) := by
  intro a b f g
  unfold diff mix
  rw [Int.mul_sub,Int.mul_sub]
  omega

def separated (bs : List (Q → Bool)) (z : Q) :=
  bs.Nodup ∧ (∀ D ∈ bs, D z = false) ∧
  ∀ B ∈ bs, ∃ x, B x = true ∧ ∀ D ∈ bs, B ≠ D → D x = false

theorem first {bs : List (Q → Bool)} {z : Q} (sep : separated bs z) (s : Nat)
    (pos : 0 < s) : Tri (bs.map (row s)) := by
  induction bs with
  | nil => exact .nil
  | cons B bs ih =>
    obtain ⟨nd,miss,wit⟩ := sep
    obtain ⟨out,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨x,hx,h⟩ := wit B (by simp)
    refine Tri.cons (diff x z) (diffTest _ _) ?_ ?_ (ih ?_)
    · simp [diff,row,hx,miss B (by simp)]; omega
    · intro f hf
      obtain ⟨D,hd,rfl⟩ := List.mem_map.mp hf
      have ne : B ≠ D := by intro eq; subst D; exact out hd
      simp [diff,row,h D (by simp [hd]) ne,miss D (by simp [hd])]
    · refine ⟨nd',fun D hd => miss D (by simp [hd]),?_⟩
      intro D hd
      obtain ⟨y,hy,g⟩ := wit D (by simp [hd])
      exact ⟨y,hy,fun E he => g E (by simp [he])⟩

-- A split of one former cell supplies an independent extra constraint.
theorem bonus (states : List Q) (all : ∀ x, x ∈ states)
    (sync : Reset δ) (sc : Strong δ) (non : 0 < S.length) (nod : S.Nodup)
    (bs ds base : List (Q → Bool)) (cb : covers S.length bs) (cd : covers S.length ds)
    (pb : ∀ B ∈ bs, clique δ h B) (pd : ∀ B ∈ ds, clique δ h B)
    (sub : ∀ B ∈ base, B ∈ bs) (size : base.length + 1 = S.length)
    (x y z : Q) (sep : separated base z)
    (same : ∀ B ∈ base, B x = B y) (D : Q → Bool) (hd : D ∈ ds)
    (dx : D x = true) (dy : D y = false) :
    ∃ w : List A, compress δ S w ∧ w.length + S.length ≤ h + states.length := by
  have t : Tri (row S.length D :: base.map (row S.length)) := by
    refine Tri.cons (diff x y) (diffTest _ _) ?_ ?_ (first sep _ non)
    · simp [diff,row,dx,dy]; omega
    · intro f hf
      obtain ⟨B,hb,rfl⟩ := List.mem_map.mp hf
      simp [diff,row,same B hb]
  obtain ⟨w,hw,b⟩ := transfer states all sync sc non t (by simp) h (by
    intro f hf
    rcases List.mem_cons.mp hf with rfl|hf
    · exact liftClique nod ds cd pd D hd
    · obtain ⟨B,hb,rfl⟩ := List.mem_map.mp hf
      exact liftClique nod bs cb pb B (sub B hb))
  exact ⟨w,hw,by simpa [size] using b⟩
#print axioms liftClique
#print axioms bonus
