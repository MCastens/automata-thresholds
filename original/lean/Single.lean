import JoinPath
import Indexing
namespace Alycon.Path
open Indexing
variable {n : Nat} {D : DFA n}
theorem fromChart (P : Path D) (altP : ∀ i, P.color (i+1) ≠ P.color i)
    (hn : 10 ≤ n) (two : TwoDefects D) (hs : Sync D) (x : Fin n) : Short D x := by
  have h5 : 5 ≤ n := by omega
  obtain ⟨du,dt⟩ := other_endpoint altP two (by omega)
  have eq : (!P.color 0) = P.color 1 := (Bool.eq_not_of_ne (altP 0)).symm
  rw [eq] at dt
  let t := D (P.v 0) (P.color 1)
  let u := D (P.v (n-1)) (P.color (n-1))
  have lt := P.idx_spec t
  have lu := P.idx_spec u
  have nt : P.idx t ≠ 0 := by
    intro z
    have e := lt.2
    rw [z] at e
    apply dt
    change D t (P.color 1) = P.v 0
    exact (congrArg (fun y => D y (P.color 1)) e.symm).trans e.symm
  have nu : P.idx u ≠ n-1 := by
    intro z
    have e := lu.2
    rw [z] at e
    apply du
    change D u (P.color (n-1)) = P.v (n-1)
    exact (congrArg (fun y => D y (P.color (n-1))) e.symm).trans e.symm
  have ht : 1 ≤ (P.idx t : Int) ∧ (P.idx t : Int) ≤ (n:Int)-1 := by omega
  have hu : 0 ≤ (P.idx u : Int) ∧ (P.idx u : Int) < (n:Int)-1 := by omega
  have r := Closed.necessary (P.chart h5 altP) hs (by omega) ht hu
  let Q := P.rev h5
  rcases r with ⟨a,_⟩|⟨a,_⟩|⟨a,b,c⟩
  · apply P.adjacent_exit (by omega) _ x
    refine ⟨P.color 1, ?_⟩
    change (P.idx t : Int)=1 at a
    exact (lt.2.symm.trans (congrArg P.v (show P.idx t = 1 by omega))).trans (P.down 1 (by omega)).symm
  · apply Q.adjacent_exit (by omega) _ x
    refine ⟨P.color (n-1), ?_⟩
    change (P.idx u : Int)=(n:Int)-1-1 at a
    change D (P.v (n-1)) _ = D (P.v (n-1-2)) _
    rw [show n-1-2=n-3 by omega]
    exact (lu.2.symm.trans (congrArg P.v (show P.idx u = n-3+1 by omega))).trans
      (by rw [P.parity (n-1) (n-3) (by omega), P.up _ (by omega)])
  · change (P.idx t : Int)=(n:Int)-1 at b
    change (P.idx u : Int)=0 at c
    apply P.end_exit h5 (by omega) _ Q rfl _ x
    · refine ⟨P.color 1, ?_⟩
      exact (lt.2.symm.trans (congrArg P.v (show P.idx t = n-2+1 by omega))).trans
        (by rw [P.parity 1 (n-2) (by omega),P.up _ (by omega)])
    · refine ⟨P.color (n-1), ?_⟩
      change D (P.v (n-1)) _ = D (P.v (n-1-(n-2))) _
      rw [show n-1-(n-2)=1 by omega]
      exact (lu.2.symm.trans (congrArg P.v (show P.idx u = 0 by omega))).trans
        (by rw [P.parity (n-1) 0 (by omega)]; exact (P.down 0 (by omega)).symm)
#print axioms fromChart
end Alycon.Path
