import Std
namespace Return
variable {X A : Type}
def it (f : X → X) (x : X) : Nat → X
| 0 => x
| n+1 => f (it f x n)
theorem add (f : X → X) (x : X) (i j : Nat) :
    it f x (i+j)=it f (it f x i) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg f ih
def pow (u : List A) : Nat → List A
| 0 => []
| n+1 => pow u n ++ u
theorem exec (δ : X → A → X) (u : List A) (x : X) (n : Nat) :
    (pow u n).length=u.length*n ∧ (pow u n).foldl δ x=it (fun y => u.foldl δ y) x n := by
  induction n with
  | zero => simp [pow,it]
  | succ n ih => simp [pow,it,ih.1,ih.2,Nat.mul_succ]
theorem merge (δ : X → A → X) (u : List A) (q : X) (d k : Nat)
    (hk : 0<k) (f : X → X)
    (hf : f = fun y => u.foldl δ y)
    (transient : ∀ i, 0<i → it f q i ≠ q)
    (cycle : it f (it f q d) k=it f q d) :
    ∃ p, p≠q ∧ (pow u d).length=u.length*d ∧ (pow u d).foldl δ p=(pow u d).foldl δ q := by
  refine ⟨it f q k,transient k hk,(exec δ u q d).1,?_⟩
  rw [(exec δ u _ d).2,(exec δ u q d).2,← hf,← add,Nat.add_comm,add,cycle]
theorem anchor (δ : X → A → X) (w v : List A) (q p : X)
    (e : w.foldl δ q=w.foldl δ p) (h : v.foldl δ (w.foldl δ q)=p) :
    (w++v).foldl δ q=p ∧ (w++v).foldl δ p=p := by simp [← e,h]
#print axioms merge
#print axioms anchor
end Return
