import Phase
import Indexing
namespace Duo.Model
open Alycon Alycon.Indexing
variable {n : Nat} (M : Model)
def idx (p : Pt) := (min p.2 (2*M.len p.1-1-p.2)).toNat
structure Paths (D : DFA n) where
  root : Bool → Fin n × Bool
  inj : ∀ i j k l, k < (M.len i).toNat → l < (M.len j).toNat →
    v D (root i) k = v D (root j) l → i=j ∧ k=l
  edges : ∀ i k, k+1 < (M.len i).toNat → Edge D (root i) k
  loop : ∀ i k, k+1 = (M.len i).toNat → D (v D (root i) k) (col (root i) k) = v D (root i) k
  dest : ∀ i, D (root (!i)).1 (root (!i)).2 = v D (root i) (M.idx (i,M.ent i))
  orient : ∀ i, col (root i) (M.ent i).toNat = !(root (!i)).2
namespace Paths
variable {M : Model} {D : DFA n} (R : M.Paths D)
def state (p : Pt) := v D (R.root p.1) (M.idx p)
def color (p : Pt) := col (R.root p.1) p.2.toNat
end Paths
end Duo.Model
