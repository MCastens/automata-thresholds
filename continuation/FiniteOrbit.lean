import Cover
import Return
namespace FiniteOrbit
variable {Q : Type}
open Return

def recurrent (f : Q → Q) (x : Q) := ∃ k, 0 < k ∧ it f x k = x

theorem positiveMinimum (P : Nat → Prop) (n : Nat) (p : P n) :
    ∃ k, P k ∧ ∀ m, P m → k≤m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ j, j<n ∧ P j
    · obtain ⟨j,l,h⟩ := h
      exact ih j l h
    · exact ⟨n,p,fun j e => by
        apply Classical.byContradiction
        intro g
        exact h ⟨j,by omega,e⟩⟩

theorem boundedReturn (f : Q → Q) (l : List Q) (closed : ∀ j, it f x j ∈ l)
    (rec : recurrent f x) : ∃ k, 0<k ∧ k≤l.length ∧ it f x k=x := by
  obtain ⟨m,p,e⟩ := rec
  obtain ⟨k,⟨pos,ret⟩,min⟩ := positiveMinimum (fun k => 0<k ∧ it f x k=x) m ⟨p,e⟩
  refine ⟨k,pos,?_,ret⟩
  apply Cover.count (fun u j => 1≤j ∧ j≤k ∧ u=it f x (j-1)) ?_ l k
  · exact fun j hj h' => ⟨_,closed _,hj,h',rfl⟩
  · intro u i j ⟨ai,bi,ei⟩ ⟨aj,bj,ej⟩
    have descending (s t : Nat) (hs : s < t) (ht : t<k)
        (same : it f x s=it f x t) : False := by
      let r := k-t
      have htr : t+r=k := by dsimp [r]; omega
      have e : it f x (s+r)=x := by rw [Return.add,same,←Return.add,htr,ret]
      have lower := min (s+r) ⟨by dsimp [r];omega,e⟩
      dsimp [r] at lower
      omega
    by_cases a : i<j
    · exact False.elim (descending (i-1) (j-1) (by omega) (by omega) (ei.symm.trans ej))
    by_cases b : j<i
    · exact False.elim (descending (j-1) (i-1) (by omega) (by omega) (ej.symm.trans ei))
    omega

theorem periodicImage (f : Q → Q) (x : Q) (n : Nat) (h : recurrent f x) :
    recurrent f (it f x n) := by
  obtain ⟨k,pos,e⟩ := h
  refine ⟨k,pos,?_⟩
  rw [← Return.add,Nat.add_comm,Return.add,e]

theorem recurrentInj (f : Q → Q) (n : Nat) {x y : Q}
    (hx : recurrent f x) (hy : recurrent f y) (eq : it f x n = it f y n) : x=y := by
  obtain ⟨kx,kxp,kxe⟩ := hx
  obtain ⟨ky,kyp,kye⟩ := hy
  have multiple (q : Q) (k : Nat) (h : it f q k=q) (j : Nat) :
      it f q (k*j)=q := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.mul_succ,Return.add,ih,h]
  let L := kx*ky*(n+1)
  have a : it f x L=x := by
    dsimp [L]
    rw [Nat.mul_assoc]
    exact multiple x kx kxe _
  have b : it f y L=y := by
    dsimp [L]
    rw [Nat.mul_comm kx ky,Nat.mul_assoc]
    exact multiple y ky kye _
  have prod : 0<kx*ky := Nat.mul_pos kxp kyp
  have le : n ≤ L := by
    dsimp [L]
    rw [Nat.mul_comm]
    exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ prod)
  have diff : n+(L-n)=L := by omega
  rw [←diff, Return.add,eq,←Return.add,diff,b] at a
  exact a.symm

theorem preimage (f : Q → Q) (x : Q) (n : Nat) (h : recurrent f x) :
    ∃ y, recurrent f y ∧ it f y n=x := by
  obtain ⟨k,kpos,ret⟩ := h
  have repeatReturn (j : Nat) : it f x (k*j)=x := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.mul_succ,Return.add,ih,ret]
  have le : n ≤ k*(n+1) := Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ kpos)
  let m := k*(n+1)-n
  refine ⟨it f x m,periodicImage f x m ⟨k,kpos,ret⟩,?_⟩
  rw [← Return.add,show m+n=k*(n+1) by dsimp [m]; omega,repeatReturn]

theorem enters (f : Q → Q) (x : Q) (l : List Q)
    (outside : ∀ j, ¬recurrent f (it f x j) → it f x j ∈ l) :
    recurrent f (it f x l.length) := by
  apply Classical.byContradiction
  intro no
  have early (j : Nat) (le : j≤l.length) : ¬recurrent f (it f x j) := by
    intro h
    apply no
    conv => arg 2; rw [← show j+(l.length-j)=l.length by omega,Return.add]
    exact periodicImage f _ _ h
  have count := Cover.count
    (fun y j => 0<j ∧ j≤l.length+1 ∧ it f x (j-1)=y) ?_ l (l.length+1)
    (fun j jt jt' => ⟨_,outside _ (early _ (by omega)),jt,jt',rfl⟩)
  · omega
  · intro y i j ⟨i0,il,ei⟩ ⟨j0,jl,ej⟩
    have repeatImpossible (a b : Nat) (lt : a<b) (le : b≤l.length)
        (e : it f x a=it f x b) : False := by
      apply early a (by omega)
      refine ⟨b-a,by omega,?_⟩
      rw [←Return.add,show a+(b-a)=b by omega,← e]
    by_cases lt : i<j
    · exact False.elim (repeatImpossible (i-1) (j-1) (by omega) (by omega) (ei.trans ej.symm))
    by_cases lt' : j<i
    · exact False.elim (repeatImpossible (j-1) (i-1) (by omega) (by omega) (ej.trans ei.symm))
    omega

theorem boundedReach (f : Q → Q) (l : List Q) (closed : ∀ j, it f x j ∈ l)
    (rec : recurrent f x) (j : Nat) :
    ∃ k, 0<k ∧ k≤l.length ∧ it f x k=it f x j := by
  obtain ⟨period,pos,le,e⟩ := boundedReturn f l closed rec
  have repeatReturn (j : Nat) : it f x (period*j)=x := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.mul_succ,Return.add,ih,e]
  by_cases jz : j=0
  · exact ⟨period,pos,le,by simpa [jz,it] using e⟩
  let k := (j-1)%period+1
  have kp : 0<k := by dsimp [k]; omega
  have kl : k≤period := by dsimp [k];exact Nat.succ_le_of_lt (Nat.mod_lt _ pos)
  refine ⟨k,kp,Nat.le_trans kl le,?_⟩
  have parts := Nat.mod_add_div (j-1) period
  have eq : j=period*((j-1)/period)+k := by dsimp [k]; omega
  calc
    it f x k = it f (it f x (period*((j-1)/period))) k := by rw [repeatReturn]
    _ = it f x (period*((j-1)/period)+k) := (Return.add ..).symm
    _ = it f x j := congrArg (it f x) eq.symm

#print axioms boundedReach
#print axioms preimage
#print axioms enters
#print axioms boundedReturn
#print axioms recurrentInj
end FiniteOrbit
