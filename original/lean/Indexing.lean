import OnePath
namespace Alycon.Indexing

theorem pigeon (k : Nat) (f : Nat → Nat) (l : List Nat)
    (mem : ∀ i, i < k → f i ∈ l)
    (inj : ∀ i j, i < k → j < k → f i = f j → i = j) : k ≤ l.length := by
  induction k generalizing l with
  | zero => omega
  | succ k ih =>
    have h := mem k (by omega)
    have hl : l.length > 0 := by cases l <;> simp_all
    have ht : k ≤ (l.erase (f k)).length := by
      refine ih _ ?_ (fun i j hi hj => inj i j (by omega) (by omega))
      intro i hi
      have ne : f i ≠ f k := fun e => (Nat.ne_of_lt hi) (inj i k (by omega) (by omega) e)
      rw [List.mem_erase_of_ne ne]
      exact mem i (by omega)
    rw [List.length_erase_of_mem h] at ht
    omega

variable {n : Nat} {D : DFA n} {p : Fin n × Bool}

theorem count {k : Nat} (f : Nat → Fin n)
    (inj : ∀ i j, i < k → j < k → f i = f j → i = j) : k ≤ n := by
  have h := pigeon k (fun i => (f i).val) (List.range n)
    (fun i _ => List.mem_range.mpr (f i).isLt)
    (fun i j hi hj e => inj i j hi hj (Fin.ext e))
  simpa using h

theorem exactCount {k : Nat} (f : Nat → Fin n)
    (inj : ∀ i j, i < k → j < k → f i = f j → i = j)
    (onto : ∀ x, ∃ i, i < k ∧ f i = x) : k = n := by
  let g (i : Nat) := if h : i < n then (onto ⟨i,h⟩).choose else 0
  have gi (i : Nat) (hi : i < n) : g i < k ∧ (f (g i)).val = i := by
    simp only [g,dif_pos hi]
    exact ⟨(onto ⟨i,hi⟩).choose_spec.1,congrArg Fin.val (onto ⟨i,hi⟩).choose_spec.2⟩
  have h := pigeon n g (List.range k) (fun i hi => List.mem_range.mpr (gi _ hi).1)
    (fun i j hi hj e => by rw [←(gi i hi).2,e,(gi j hj).2])
  exact Nat.le_antisymm (count f inj) (by simpa using h)

def col (p : Fin n × Bool) (i : Nat) := if i%2 = 0 then !p.2 else p.2
def v (D : DFA n) (p : Fin n × Bool) : Nat → Fin n
| 0 => p.1
| i+1 => D (v D p i) (col p i)

theorem alt (p : Fin n × Bool) (i : Nat) : col p (i+1) ≠ col p i := by
  unfold col
  split <;> split <;> first | omega | simp

def Edge (D : DFA n) (p : Fin n × Bool) (i : Nat) :=
  D (v D p (i+1)) (col p i) = v D p i ∧ v D p (i+1) ≠ v D p i

theorem twoColors (a b c : Bool) (ne : a ≠ b) : c = a ∨ c = b := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem fresh (hp : Defect D p) (k : Nat) (ok : ∀ i, i ≤ k → Edge D p i)
    (inj : ∀ i j, i ≤ k → j ≤ k → v D p i = v D p j → i = j)
    (i : Nat) (hi : i ≤ k) : v D p (k+1) ≠ v D p i := by
  intro e
  have eq := (ok k (Nat.le_refl k)).1
  rw [e] at eq
  have lt : i < k := by
    have ne : i ≠ k := by intro r; subst i; exact (ok k (Nat.le_refl k)).2 e
    omega
  have co : col p k ≠ col p i := by
    intro l
    rw [l] at eq
    have r := inj (i+1) k (by omega) (by omega) eq
    exact alt p i (r.symm ▸ l)
  cases i with
  | zero =>
    have c : col p k = p.2 := by
      change col p k ≠ !p.2 at co
      exact (twoColors (!p.2) p.2 _ (by simp)).resolve_left co
    rw [c] at eq
    apply hp
    change D (D (v D p 0) p.2) p.2 = v D p 0
    rw [eq,← c]
    exact e
  | succ i =>
    have c := (twoColors _ _ _ (alt p i)).resolve_left co
    rw [c,(ok i (by omega)).1] at eq
    have := inj i k (by omega) (by omega) eq
    omega

structure Segment (D : DFA n) (p : Fin n × Bool) (k : Nat) : Prop where
  pos : 0 < k
  inj : ∀ i j, i < k → j < k → v D p i = v D p j → i = j
  cover : ∀ x, Rev D p.1 x ↔ ∃ i, i < k ∧ v D p i = x
  edges : ∀ i, i+1 < k → Edge D p i
  stop : ¬Edge D p (k-1)

theorem distinct (hp : Defect D p) (k : Nat) (ok : ∀ i, i+1 < k → Edge D p i) :
    ∀ i j, i < k → j < k → v D p i = v D p j → i = j := by
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro i j hi hj e
    cases k with
    | zero => omega
    | succ k =>
      have prev := ih (fun a ha => ok a (by omega))
      have ne := fresh hp k (fun a ha => ok a (by omega)) (fun i j a b => prev i j (by omega) (by omega))
      by_cases ri : i = k+1
      · subst i; by_cases rj : j = k+1
        · omega
        · exact (ne j (by omega) e).elim
      by_cases rj : j = k+1
      · subst j; exact (ne i (by omega) e.symm).elim
      exact prev i j (by omega) (by omega) e

theorem endpoint (hp : Defect D p) (k : Nat) (ok : ∀ i, i+1 < k → Edge D p i)
    (pos : 0 < k) (stop : ¬Edge D p (k-1)) : Segment D p k := by
  refine ⟨pos,distinct hp k ok,?_,ok,stop⟩
  let M (x : Fin n) := ∃ i, i < k ∧ v D p i = x
  have closed (x : Fin n) (a : Bool) (h : D (D x a) a = x) (hx : M x) : M (D x a) := by
    obtain ⟨i,hi,rfl⟩ := hx
    by_cases eq : a = col p i
    · subst a
      by_cases lt : i+1 < k
      · exact ⟨i+1,lt,rfl⟩
      refine ⟨i,hi,?_⟩
      rw [show k-1 = i by omega] at stop
      exact Eq.symm (Classical.byContradiction (fun ne => stop ⟨h,ne⟩))
    cases i with
    | zero =>
      have ea := only_one_reversible_letter D p hp a h
      exact (eq ea).elim
    | succ i =>
      have ea := (twoColors _ _ _ (alt p i)).resolve_left eq
      rw [ea,(ok i hi).1]
      exact ⟨i,by omega,rfl⟩
  have inv (x y : Fin n) (r : Rev D x y) : M x ↔ M y := by
    induction r with
    | refl => exact Iff.rfl
    | edge x a h =>
      refine ⟨closed x a h,fun H => ?_⟩
      have g := closed (D x a) a (by rw [h]) H
      rwa [h] at g
    | symm _ ih => exact ih.symm
    | trans _ _ ih ig => exact ih.trans ig
  intro x
  constructor
  · intro r; exact (inv _ _ r).mp ⟨0,pos,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    induction i with
    | zero => exact .refl _
    | succ i ih => exact .trans (ih (by omega)) (.edge _ _ (ok i hi).1)

theorem segment (hp : Defect D p) : ∃ k, Segment D p k := by
  suffices ∀ t, (∃ k, Segment D p k) ∨ (∀ i, i < t → Edge D p i) by
    rcases this n with e|g
    · exact e
    · have := count _ (distinct hp (n+1) (fun i hi => g i (by omega)))
      omega
  intro t
  induction t with
  | zero => right; intros; omega
  | succ t ih =>
    rcases ih with e|g
    · exact .inl e
    by_cases ht : Edge D p t
    · right; intro i hi; by_cases e : i=t
      · exact e.symm ▸ ht
      · exact g i (by omega)
    · exact .inl ⟨t+1, endpoint hp _ (fun i hi => g i (by omega)) (by omega) ht⟩

theorem single (hp : Defect D p) (all : ∀ x y, Rev D x y) :
    ∃ P : Path D, P.v 0 = p.1 ∧ P.color 0 = !p.2 ∧ (∀ i, P.color (i+1) ≠ P.color i) := by
  obtain ⟨k,s⟩ := segment hp
  have onto := fun x => (s.cover x).mp (all _ _)
  have kn := exactCount _ s.inj onto
  subst k
  exact ⟨⟨v D p, col p, s.inj, onto, fun i j e => by simp [col,e],
    fun i hi => (s.edges i hi).1, fun _ _ => rfl⟩,rfl,rfl,alt p⟩

theorem Segment.loop {k : Nat} (s : Segment D p k) (_hp : Defect D p)
    (only : ∀ r, Defect D r → Rev D p.1 r.1 → r=p) :
    D (v D p (k-1)) (col p (k-1)) = v D p (k-1) := by
  have pos := s.pos
  by_cases hd : Defect D (v D p (k-1),col p (k-1))
  · have eq := only _ hd ((s.cover _).mpr ⟨k-1,by omega,rfl⟩)
    have z := s.inj (k-1) 0 (by omega) pos (congrArg Prod.fst eq)
    have c : col p (k-1) = p.2 := congrArg Prod.snd eq
    simp [z,col] at c
  · unfold Defect at hd
    exact Classical.byContradiction (fun ne => s.stop ⟨Classical.byContradiction hd,ne⟩)

theorem other_endpoint {P : Path D} (altP : ∀ i, P.color (i+1) ≠ P.color i)
    (two : TwoDefects D) (hn : 2 ≤ n) :
    Defect D (P.v (n-1),P.color (n-1)) ∧ Defect D (P.v 0,!P.color 0) := by
  let a := (P.v (n-1),P.color (n-1))
  let b := (P.v 0,!P.color 0)
  have classify (r : Fin n × Bool) (d : Defect D r) : r=a ∨ r=b := by
    rcases r with ⟨x,c⟩
    obtain ⟨i,hi,rfl⟩ := P.onto x
    by_cases eq : c = P.color i
    · subst c
      by_cases e : i = n-1
      · subst i; exact .inl rfl
      exfalso
      apply d
      simp only [P.up i (by omega),P.down i (by omega)]
    · cases i with
      | zero =>
        rw [Bool.eq_not_of_ne eq]; exact .inr rfl
      | succ i =>
        have h := (twoColors _ _ _ (altP i)).resolve_left eq
        subst c
        exfalso
        apply d
        simp only [P.down i hi,P.up i hi]
  obtain ⟨r,t,ne,all⟩ := two
  have dr := (all r).mpr (.inl rfl)
  have dt := (all t).mpr (.inr rfl)
  change Defect D a ∧ Defect D b
  rcases classify _ dr with e|e <;> rcases classify _ dt with f|f <;>
    rw [e,f] at ne <;> rw [e] at dr <;> rw [f] at dt <;> first | exact (ne rfl).elim | exact ⟨dr,dt⟩ | exact ⟨dt,dr⟩

theorem Segment.total {k l : Nat} {q : Fin n × Bool} (s : Segment D p k) (t : Segment D q l)
    (sep : ¬Rev D p.1 q.1) (all : ∀ z, Rev D z p.1 ∨ Rev D z q.1) : k+l=n := by
  let f (i : Nat) := if i < k then v D p i else v D q (i-k)
  have ne (i j : Nat) (hi : i < k) (hj : j < l) : v D p i ≠ v D q j := by
    intro e
    exact sep (.trans ((s.cover _).mpr ⟨i,hi,e⟩) (.symm ((t.cover _).mpr ⟨j,hj,rfl⟩)))
  apply exactCount f
  · intro i j hi hj h
    unfold f at h
    split at h <;> split at h
    · exact s.inj _ _ (by omega) (by omega) h
    · exact (ne _ _ (by omega) (by omega) h).elim
    · exact (ne _ _ (by omega) (by omega) h.symm).elim
    · have := t.inj _ _ (by omega) (by omega) h; omega
  · intro x
    rcases all x with h|h
    · obtain ⟨i,hi,e⟩ := (s.cover _).mp (.symm h)
      exact ⟨i,by omega,by simp [f,hi,e]⟩
    · obtain ⟨i,hi,e⟩ := (t.cover _).mp (.symm h)
      exact ⟨k+i,by omega,by simp [f,e,show ¬ k+i < k by omega,Nat.add_sub_cancel_left]⟩

#print axioms single
#print axioms other_endpoint
#print axioms Segment.total
#print axioms Segment.loop
end Alycon.Indexing
