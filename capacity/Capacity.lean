import Std
namespace Capacity
variable {Q A : Type}
abbrev Row (Q : Type) := Q → Int
def mix (a b : Int) (f g : Row Q) : Row Q := fun x => a * f x - b * g x
def test (L : Row Q → Int) := ∀ a b f g, L (mix a b f g) = a * L f - b * L g
inductive Tri : List (Row Q) → Prop
| nil : Tri []
| cons {f : Row Q} {fs : List (Row Q)} (L : Row Q → Int) (lin : test L)
    (diag : L f ≠ 0) (off : ∀ g ∈ fs, L g = 0) (tail : Tri fs) : Tri (f::fs)

theorem reduce {fs : List (Row Q)} {g : Row Q} (t : Tri (fs ++ [g])) (x : Q)
    (h : g x ≠ 0) : Tri (fs.map fun f => mix (g x) (f x) f g) := by
  induction fs with
  | nil => exact .nil
  | cons f fs ih =>
    cases t with
    | cons L lin diag off tail =>
      have z := off g (by simp)
      apply Tri.cons L lin _ _ (ih tail)
      · rw [lin,z,Int.mul_zero,Int.sub_zero]; exact Int.mul_ne_zero h diag
      · intro w hw
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hw
        rw [lin,z,off y (by simp [hy])]
        simp

theorem lastNonzero {fs : List (Row Q)} {g : Row Q} (t : Tri (fs ++ [g])) :
    ∃ x, g x ≠ 0 := by
  induction fs with
  | cons _ _ ih => cases t with | cons _ _ _ _ tail => exact ih tail
  | nil =>
    cases t with
    | cons L lin diag _ _ =>
      apply Classical.byContradiction
      intro bad
      have hz : ∀ x, g x = 0 := fun x => Classical.byContradiction (fun h => bad ⟨x,h⟩)
      have z : mix 0 0 g g = g := by funext x; simp [mix,hz]
      have eq := lin 0 0 g g
      rw [z] at eq
      exact diag (by simpa using eq)

theorem dimension (states : List Q) (fs : List (Row Q)) (t : Tri fs)
    (supp : ∀ f ∈ fs, ∀ x, x ∉ states → f x = 0) : fs.length ≤ states.length := by
  generalize hn : states.length = n
  induction n using Nat.strongRecOn generalizing states fs with
  | ind n ih =>
    have rev := List.reverse_reverse fs
    generalize fs.reverse = rs at rev
    subst fs
    cases rs with
    | nil => simp
    | cons g rest =>
      simp only [List.reverse_cons] at *
      let fs := rest.reverse
      obtain ⟨x,h⟩ := lastNonzero t
      have mem : x ∈ states := Classical.byContradiction fun a => h (supp g (by simp) x a)
      obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp mem
      have bd := ih (l++r).length (by simp at hn; simp; omega) (l++r) _ (reduce t x h) (by
        intro w hw y hy
        obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hw
        by_cases e : x = y
        · subst y; simp [mix,Int.mul_comm]
        have out : y ∉ l ++ x::r := by simp at hy; simp [hy,Ne.symm e]
        simp [mix,supp f (by simp [hf]) y out,supp g (by simp) y out]) rfl
      simp at hn bd ⊢
      omega

def run (δ : A → Q → Q) (w : List A) (x : Q) := w.foldl (fun q a => δ a q) x
def val (S : List Q) (f : Row Q) := (S.map f).sum
def pull (δ : A → Q → Q) (w : List A) (f : Row Q) : Row Q := fun x => f (run δ w x)
def eval (δ : A → Q → Q) (S : List Q) (w : List A) (f : Row Q) :=
  val S (pull δ w f)

theorem linear (δ : A → Q → Q) (S : List Q) (w : List A) : test (eval δ S w) := by
  intro a b f g
  induction S with
  | nil => simp [eval,val]
  | cons x s ih =>
    simp only [eval,val,List.map_cons,List.sum_cons] at *
    rw [ih,Int.mul_add,Int.mul_add]
    simp only [pull,mix] at *
    omega

theorem append (δ : A → Q → Q) (S : List Q) (u v : List A) (f : Row Q) :
    eval δ S u (pull δ v f) = eval δ S (u++v) f := by
  unfold eval pull run; simp only [List.foldl_append]

variable {δ : A → Q → Q} {S : List Q} {fs : List (Row Q)}
-- Prefix tests certify independence of successively longer suffixes.
theorem chain (t : Tri fs) {f : Row Q} (mem : f ∈ fs)
    (u v : List A) (hit : eval δ S (u++v) f ≠ 0)
    (short : ∀ w : List A, w.length < (u++v).length → ∀ g ∈ fs, eval δ S w g = 0) :
    ∃ gs : List (Row Q), Tri gs ∧ gs.length = fs.length + v.length ∧
    ∀ g ∈ gs, ∃ w : List A, w.length ≤ v.length ∧ ∃ y ∈ fs, g = pull δ w y := by
  induction v generalizing u with
  | nil =>
    exact ⟨fs,t,by simp,fun g hg => ⟨[],by simp,g,hg,rfl⟩⟩
  | cons a v ih =>
    obtain ⟨gs,tg,lg,pr⟩ := ih (u++[a]) (by simpa using hit) (by simpa using short)
    refine ⟨pull δ (a::v) f :: gs, Tri.cons (eval δ S u) (linear δ S u) ?_ ?_ tg,?_,?_⟩
    · rwa [append]
    · intro g hg
      obtain ⟨w,hw,y,hy,rfl⟩ := pr g hg
      rw [append]
      exact short _ (by simp; omega) _ hy
    · simp [lg,Nat.add_assoc]
    · intro g hg
      rcases List.mem_cons.mp hg with h|h
      · exact ⟨a::v,Nat.le_refl _,f,mem,h⟩
      · obtain ⟨w,hw,hy⟩ := pr g h
        exact ⟨w,by simp; omega,hy⟩

theorem escape (states : List Q) (all : ∀ x, x ∈ states) (t : Tri fs)
    (someHit : ∃ w : List A, ∃ f ∈ fs, eval δ S w f ≠ 0) :
    ∃ w : List A, w.length + fs.length ≤ states.length ∧ ∃ f ∈ fs, eval δ S w f ≠ 0 := by
  obtain ⟨w,hw⟩ := someHit
  generalize len : w.length = n
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    classical
    by_cases small : ∃ z : List A, z.length < n ∧ ∃ f ∈ fs, eval δ S z f ≠ 0
    · obtain ⟨z,hz,h⟩ := small
      exact ih z.length hz z h rfl
    obtain ⟨f,mem,hit⟩ := hw
    obtain ⟨gs,tg,lg,_⟩ := chain t mem [] w (δ:=δ) (S:=S) hit (by
      intro z hz g hg
      apply Classical.byContradiction
      exact fun h => small ⟨z,by simpa [len] using hz,g,hg,h⟩)
    have dw := dimension states gs tg (fun _ _ x h => (h (all x)).elim)
    exact ⟨w,by omega,f,mem,hit⟩

def Reset (δ : A → Q → Q) := ∃ u : List A, ∃ y, ∀ x, run δ u x = y
def Strong (δ : A → Q → Q) := ∀ x y, ∃ v : List A, run δ v x = y
def compress (δ : A → Q → Q) (S : List Q) (w : List A) :=
  ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ run δ w x = run δ w y

theorem constant (w : List A) (f : Row Q) (x : Q) (hx : ∀ y, run δ w y = x) :
    eval δ S w f = S.length * f x := by
  induction S with
  | nil => simp [eval,val]
  | cons y ys ih =>
    simp only [eval,val,List.map_cons,List.sum_cons] at *
    rw [ih]; simp [pull,hx,Int.add_mul,Int.add_comm]

theorem hit (sync : Reset δ) (sc : Strong δ) (non : 0 < S.length)
    (t : Tri fs) (ne : fs ≠ []) : ∃ w : List A, ∃ f ∈ fs, eval δ S w f ≠ 0 := by
  obtain ⟨l,g,eq⟩ : ∃ l g, fs = l ++ [g] := by
    have rev := List.reverse_reverse fs
    generalize fs.reverse = r at rev
    cases r with
    | nil => exact (ne (by simpa using rev.symm)).elim
    | cons g r => exact ⟨r.reverse,g,by simpa using rev.symm⟩
  subst fs
  obtain ⟨x,hx⟩ := lastNonzero t
  obtain ⟨u,y,hu⟩ := sync
  obtain ⟨v,hv⟩ := sc y x
  have he : ∀ z, run δ (u++v) z = x := by
    intro z
    show run δ (u++v) z = x
    unfold run at *
    rw [List.foldl_append,hu,hv]
  refine ⟨u++v,g,by simp,?_⟩
  rw [constant _ _ _ he]
  exact Int.mul_ne_zero (by omega) hx

def total (ws : List (Row Q)) (x : Q) := (ws.map (fun f => f x)).sum

theorem sumVal (S : List Q) (w : List A) (ws : List (Row Q)) :
    (ws.map (eval δ S w)).sum = eval δ S w (total ws) := by
  induction S with
  | nil =>
    induction ws with
    | nil => rfl
    | cons f r ih => simp [eval,val] at *
                     exact ih
  | cons x s ih =>
    have add : ∀ r : List (Row Q), (r.map (eval δ (x::s) w)).sum =
        total r (run δ w x) + (r.map (eval δ s w)).sum := by
      intro r
      induction r with
      | nil => simp [total]
      | cons f r h =>
        simp only [List.map_cons,List.sum_cons]
        rw [h]
        simp only [eval,val,pull,total,List.map_cons,List.sum_cons]
        omega
    rw [add,ih]; rfl

theorem balance (ws : List (Row Q)) (L : Row Q → Int)
    (cap : ∀ f ∈ ws, L f ≤ 0) :
    (ws.map L).sum ≤ 0 ∧ ((ws.map L).sum ≥ 0 → ∀ f ∈ ws, L f = 0) := by
  induction ws with
  | nil => simp
  | cons f r ih =>
    have hf := cap f (by simp)
    obtain ⟨hr,hz⟩ := ih (fun g hg => cap g (by simp [hg]))
    simp only [List.map_cons,List.sum_cons]
    refine ⟨by omega,?_⟩
    intro h g hg
    rcases List.mem_cons.mp hg with rfl|h'
    · omega
    · exact hz (by omega) g h'

theorem aggregate (ws : List (Row Q)) (cover : ∀ x, total ws x ≥ 0)
    (w : List A) (cap : ∀ f ∈ ws, eval δ S w f ≤ 0) :
    ∀ f ∈ ws, eval δ S w f = 0 := by
  apply (balance ws _ cap).2
  rw [sumVal]
  clear cap
  induction S with
  | nil => simp [eval,val]
  | cons x s ih =>
    have h := cover (run δ w x)
    simp only [eval,val,pull,List.map_cons,List.sum_cons] at *
    omega

-- Each row can have its own certificate, its own prefix delay and its own
-- collection of signed capacity constraints.
def certified (δ : A → Q → Q) (S : List Q) (H : Nat) (f : Row Q) :=
  ∃ (v : List A) (ws : List (Row Q)) (g : Row Q) (h : Nat),
  v.length + h ≤ H ∧ f = pull δ v g ∧ g ∈ ws ∧ (∀ x, total ws x ≥ 0) ∧
  ∀ w : List A, (∀ u : List A, u.length ≤ h → ¬ compress δ S (w++u)) →
    ∀ r ∈ ws, eval δ S w r ≤ 0

theorem transfer (states : List Q) (all : ∀ x, x ∈ states)
    (sync : Reset δ) (sc : Strong δ) (non : 0 < S.length)
    (t : Tri fs) (ne : fs ≠ []) (H : Nat)
    (hc : ∀ f ∈ fs, certified δ S H f) :
    ∃ w : List A, compress δ S w ∧ w.length + fs.length ≤ H + states.length := by
  classical
  obtain ⟨w,hw,f,hf,he⟩ := escape states all t (hit sync sc non t ne)
  obtain ⟨v,ws,g,h,hv,rfl,hg,cover,cap⟩ := hc f hf
  rw [append] at he
  apply Classical.byContradiction
  intro bad
  apply he
  apply aggregate ws cover _ _ g hg
  apply cap
  intro u hu comp
  exact bad ⟨_,comp,by simp; omega⟩

#print axioms dimension
#print axioms escape
#print axioms transfer
