import Std
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace Fold
abbrev A := Nat → Nat → Nat
def first : A := fun i x =>
  (if i == 0 then [2,3,6,4,6,0,5] else [1,0,5,5,4,3,6])[x]?.getD 0
def second : A := fun i x =>
  (if i == 0 then [5,3,1,0,6,2,0] else [0,4,2,5,1,3,1])[x]?.getD 0
def Q := List.range 7
def run (m : A) (x : Nat) (w : List Nat) := w.foldl (fun y i => m i y) x
def bits (s : String) := s.toList.map (fun c => if c == '0' then (0 : Nat) else 1)
def reach (m : A) (y : Nat) : Nat → Nat → Bool
| 0,x => x == y
| n+1,x => x == y || reach m y n (m 0 x) || reach m y n (m 1 x)
def valid (m : A) (s : String) := Q.all fun x =>
  m 0 x < 7 && m 1 x < 7 && run m x (bits s) == run m 0 (bits s) &&
  Q.all (fun y => reach m y 6 x)
theorem sc1 : valid first "000110010000001000" = true := by decide +kernel
theorem sc2 : valid second "00101000101100101000010100" = true := by decide +kernel
def orbit (m : A) : Nat → Nat × Nat → List (Nat × Nat)
| 0,_ => []
| n+1,(i,x) => let z := (1-i,m i x); z :: orbit m n z
def recurs (m : A) (z : Nat × Nat) := (orbit m 14 z).contains z
def tailW (i d : Nat) := (List.range d).map (fun t => (i+t)%2)
def phase (m : A) (q i d : Nat) (R C : List Nat) :=
  let enters := fun t => Q.all fun x => recurs m ((i+t)%2,run m x (tailW i t))
  recurs m (i,q) && enters d && !(List.range d).any enters &&
  Q.filter (fun x => recurs m (i,x)) == R &&
  Q.filter (fun x => [0,1].any fun j => (orbit m 14 (j,q)).contains (i,x)) == C
def hit (m : A) (T : List Nat) : Nat → Nat → Nat → Bool
| 0,x,y => run m x T == run m y T
| n+1,x,y => run m x T == run m y T ||
  hit m T n (m 0 x) (m 0 y) || hit m T n (m 1 x) (m 1 y)
def exactDist (m : A) (R C T : List Nat) (n : Nat) :=
  let found := fun t => C.any fun x => R.any fun y => x != y && hit m T t x y
  !found (n-1) && found n
def cert (m : A) (q i d h r f : Nat) (R C : List Nat) :=
  phase m q i d R C && R.length + h == 7 && C.length + r == R.length &&
  decide (h+r < f) && exactDist m R C (tailW i d) f
theorem f10 : cert first 4 0 2 2 2 5 [1,3,4,5,6] [3,4,6] = true := by decide +kernel
theorem f11 : cert first 4 1 3 2 2 5 [0,3,4,5,6] [4,5,6] = true := by decide +kernel
theorem f20 : cert second 0 0 1 1 4 6 [0,1,2,3,4,5] [0,3] = true := by decide +kernel
theorem f21 : cert second 0 1 1 1 4 6 [0,1,2,3,5,6] [0,5] = true := by decide +kernel
theorem mu1 : exactDist first Q [4] [] 1 = true := by decide +kernel
theorem mu2 : exactDist second Q [0] [] 7 = true := by decide +kernel
#print axioms sc1
#print axioms sc2
#print axioms f10
#print axioms f11
#print axioms f20
#print axioms f21
#print axioms mu1
#print axioms mu2
end Fold
