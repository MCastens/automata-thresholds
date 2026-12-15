import Specification
namespace Fold
set_option maxHeartbeats 16000000

def twelve : A := fun i x =>
  (if i == 0 then [4,11,1,9,10,2,0,11,3,5,6,7] else [10,1,5,7,4,9,11,8,9,3,0,6])[x]?.getD 0

def eight : A := fun i x =>
  (if i == 0 then [0,6,7,5,4,3,1,2] else [4,5,1,1,2,0,6,3])[x]?.getD 0

def tableCertificate (m : A) (n q i d : Nat) (R C : List Nat) : Bool :=
  let S := List.range n
  let recur := fun z => (orbit m (2*n) z).contains z
  let enters := fun t => S.all fun x => recur ((i+t)%2,run m x (tailW i t))
  recur (i,q) && enters d && !(List.range d).any enters &&
  S.filter (fun x => recur (i,x)) == R &&
  S.filter (fun x => [0,1].any fun j => (orbit m (2*n) (j,q)).contains (i,x)) == C

theorem twelvePhaseZero : tableCertificate twelve 12 4 0 3 [0,3,4,5,6,7,8,9,10,11] [0,4] = true := by decide +kernel
theorem twelvePhaseOne : tableCertificate twelve 12 4 1 2 [0,2,3,4,5,6,7,9,10,11] [4,10] = true := by decide +kernel
theorem eightPhaseZero : tableCertificate eight 8 1 0 2 [0,1,2,3,4,5,6] [1,5,6] = true := by decide +kernel
theorem eightPhaseOne : tableCertificate eight 8 1 1 1 [0,1,3,4,5,6,7] [1,3,6] = true := by decide +kernel

def minimumProjected (m : A) (R C : List Nat) (phase depth length : Nat) :=
    let T := tailW phase depth
    (∃ w, realizes m R C T w ∧ w.length=length) ∧
    ∀ w, realizes m R C T w → length ≤ w.length

theorem twelveFoldZero : minimumProjected twelve [0,3,4,5,6,7,8,9,10,11] [0,4] 0 3 6 := by
  exact (exactDist_iff _ _ _ _ _ (by decide)).mp (by decide +kernel)
theorem twelveFoldOne : minimumProjected twelve [0,2,3,4,5,6,7,9,10,11] [4,10] 1 2 4 := by
  exact (exactDist_iff _ _ _ _ _ (by decide)).mp (by decide +kernel)
theorem eightFoldZero : minimumProjected eight [0,1,2,3,4,5,6] [1,5,6] 0 2 5 := by
  exact (exactDist_iff _ _ _ _ _ (by decide)).mp (by decide +kernel)
theorem eightFoldOne : minimumProjected eight [0,1,3,4,5,6,7] [1,3,6] 1 1 5 := by
  exact (exactDist_iff _ _ _ _ _ (by decide)).mp (by decide +kernel)

#print axioms twelvePhaseZero
#print axioms twelvePhaseOne
#print axioms eightPhaseZero
#print axioms eightPhaseOne
#print axioms twelveFoldZero
#print axioms twelveFoldOne
#print axioms eightFoldZero
#print axioms eightFoldOne
end Fold
