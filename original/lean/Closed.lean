import Automata
namespace Alycon.Closed
set_option maxHeartbeats 1500000
variable {N t u : Int}
def move (N t u x c : Int) :=
  if x%2=c then if x=N then u else x+1
  else if x=0 then t else x-1

def keep (D S : Int → Prop) (x y : Int) :=
  ((x-y)%2=0 ∧ (D (x-y) ∨ D (y-x))) ∨ ((x+y)%2=1 ∧ S (x+y))

structure Rules (N t u : Int) (D S : Int → Prop) : Prop where
  pos : ∀ d, D d → d>0
  leftD : ∀ d, D d → keep D S t (d-1)
  rightD : ∀ d, D d → keep D S (N-d+1) u
  leftS : ∀ s, S s → s<N → keep D S t (s+1)
  rightS : ∀ s, S s → s>N → keep D S (s-N-1) u
  both : S N → N%2=1 → keep D S t u

variable {D S : Int → Prop}
theorem sym {x y} (h : keep D S x y) : keep D S y x := by
  unfold keep at *
  rw [Int.add_comm y x]
  rcases h with ⟨e,r⟩|h
  · exact .inl ⟨by omega,r.symm⟩
  · exact .inr h

theorem ordered (R : Rules N t u D S) {x y c : Int}
    (hc : 0 ≤ c ∧ c ≤ 1) (hx : 0 ≤ x) (hy : y ≤ N) (xy : x < y) (h : keep D S x y) :
    keep D S (move N t u x c) (move N t u y c) := by
  rcases h with ⟨e,d⟩|⟨e,s⟩
  · have d' := d.resolve_left (fun r => by have := R.pos _ r; omega)
    have eq : x%2=y%2 := by omega
    by_cases b : y%2=c
    · simp only [move,eq,b,↓reduceIte,show x≠N by omega]
      by_cases a : y=N
      · rw [if_pos a,show x+1=N-(y-x)+1 by omega]
        exact R.rightD _ d'
      · rw [if_neg a]
        exact .inl ⟨by omega,.inr (by rw [show y+1-(x+1)=y-x by omega]; exact d')⟩
    · simp only [move,eq,b,↓reduceIte,show y≠0 by omega]
      by_cases a : x=0
      · rw [if_pos a,show y-1=y-x-1 by omega]
        exact R.leftD _ d'
      · rw [if_neg a]
        exact .inl ⟨by omega,.inr (by rw [show y-1-(x-1)=y-x by omega]; exact d')⟩
  · unfold move
    split <;> split <;> split <;> split
    all_goals first | exfalso; omega | skip
    · right; rw [show x+1+(y-1)=x+y by omega]; exact ⟨e,s⟩
    · exact R.both (by rw [show x+y=N by omega] at s; exact s) (by omega)
    · rw [show y+1=x+y+1 by omega]
      exact R.leftS _ s (by omega)
    · rw [show x-1=x+y-N-1 by omega]
      exact R.rightS _ s (by omega)
    · right; rw [show x-1+(y+1)=x+y by omega]; exact ⟨e,s⟩

theorem flipped (a : t%2=1) (b : (N-u)%2=1) :
    Rules N t u (fun _ => False) (fun s => s%2=1) := by
  constructor <;> simp [keep] <;> intros <;> omega

theorem one (a : t%2=1) (b : (N-u)%2=0) (c : t>1) (hu : 0≤u) :
    Rules N t u (fun d => d=2 ∨ d=t-1)
      (fun s => s=N+1+u-2 ∨ s=N+1+u-(t-1) ∨ s=N+1+u+2 ∨ s=N+1+u+(t-1)) := by
  constructor <;> (try simp only [keep]) <;> intros <;> omega

theorem inside (a : t%2=0) (b : (N-u)%2=0) (c : t<N) (hu : 0<u) :
    Rules N t u (fun d => d=2) (fun s => s=t+1 ∨ s=u+N-1) := by
  constructor <;> (try simp only [keep]) <;> intros <;> omega

theorem extreme (a : N%2=0) (b : u%2=0) (hu : 0<u) :
    Rules N N u (fun d => d=2 ∨ d=u) (fun s => s=N+1 ∨ s=N+u-1) := by
  constructor <;> (try simp only [keep]) <;> intros <;> omega

variable {n : Nat} {A : DFA n}

structure Chart (A : DFA n) (N t u : Int) where
  pos : Fin n → Int
  letter : Bool → Int
  bounds : ∀ x, 0 ≤ pos x ∧ pos x ≤ N
  bit : ∀ b, 0 ≤ letter b ∧ letter b ≤ 1
  surj : ∀ i, 0 ≤ i → i ≤ N → ∃ x, pos x = i
  action : ∀ x b, pos (A x b) = move N t u (pos x) (letter b)

variable (C : Chart A N t u)
theorem distinct (R : Rules N t u D S) {x y : Int} (H : keep D S x y) : x ≠ y := by
  rcases H with ⟨_,d|d⟩|⟨o,_⟩
  · have := R.pos _ d; omega
  · have := R.pos _ d; omega
  · omega

theorem blocked (R : Rules N t u D S) {i : Int} (hi : 0≤i) (le : i≤N)
    (k : keep D S 0 i) (sync : Sync A) (C : Chart A N t u) : False := by
  obtain ⟨a,ha⟩ := C.surj 0 (by omega) (by omega)
  obtain ⟨b,hb⟩ := C.surj i hi le
  obtain ⟨w,h⟩ := sync
  have e := h a b
  have init : keep D S (C.pos a) (C.pos b) := by rw [ha,hb]; exact k
  clear h ha hb
  induction w generalizing a b with
  | nil => exact distinct R init (congrArg C.pos e)
  | cons c w ih =>
    apply ih (A a c) (A b c) e
    rw [C.action,C.action]
    rcases Int.lt_or_gt_of_ne (distinct R init) with d|d
    · exact ordered R (C.bit _) (C.bounds a).1 (C.bounds b).2 d init
    · exact sym (ordered R (C.bit _) (C.bounds b).1 (C.bounds a).2 d (sym init))

def Chart.reverse (C : Chart A N t u) : Chart A N (N-u) (N-t) where
  pos x := N-C.pos x
  letter b := (N+1-C.letter b)%2
  bounds x := by have := C.bounds x; omega
  bit b := by omega
  surj i l h := by
    obtain ⟨x,e⟩ := C.surj (N-i) (by omega) (by omega)
    exact ⟨x,by omega⟩
  action x b := by
    have := C.bit b
    rw [C.action]
    unfold move
    repeat' first | split | omega

theorem necessary (C : Chart A N t u) (h : Sync A) (hn : N≥3)
    (ht : 1≤t ∧ t≤N) (hu : 0≤u ∧ u<N) :
    (t=1 ∧ (N-u)%2=0) ∨ (u=N-1 ∧ t%2=0) ∨ (N%2=0 ∧ t=N ∧ u=0) := by
  by_cases l : t%2=1
  · by_cases r : (N-u)%2=1
    · exact (blocked (flipped l r) (i:=1) (by omega) (by omega) (by simp [keep]) h C).elim
    by_cases a : t=1
    · omega
    exact (blocked (one l (by omega) (by omega) hu.1) (i:=2) (by omega) (by omega)
      (by simp [keep]) h C).elim
  by_cases r : (N-u)%2=1
  · by_cases a : u=N-1
    · omega
    exact (blocked (one r (by omega) (by omega) (by omega)) (i:=2) (by omega) (by omega)
      (by simp [keep]) h C.reverse).elim
  by_cases a : t=N
  · subst t
    by_cases b : u=0
    · omega
    exact (blocked (extreme (by omega) (by omega) (by omega)) (i:=2) (by omega)
      (by omega) (by simp [keep]) h C).elim
  by_cases b : u=0
  · subst u
    have rev : Chart A N N (N-t) := by simpa using C.reverse
    exact (blocked (extreme (by omega) (by omega) (by omega)) (i:=2) (by omega)
      (by omega) (by simp [keep]) h rev).elim
  exact (blocked (inside (by omega) (by omega) (by omega) (by omega)) (i:=2)
    (by omega) (by omega) (by simp [keep]) h C).elim

#print axioms necessary
end Alycon.Closed
