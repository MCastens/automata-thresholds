import Automata
namespace Duo
open Alycon
abbrev Pt := Bool × Int
structure Model where
  a : Int
  b : Int
  A : Int
  B : Int
  bounds : 0 ≤ B ∧ B ≤ A ∧ A < 2*a ∧ B < 2*b
  parity : (A+B)%2=0
namespace Model
variable (M : Model)
def len (i : Bool) := if i then M.b else M.a
def ent (i : Bool) := if i then M.B else M.A
def S := 2*M.a-M.A
def P := M.S+2*M.b-M.B
def off (i : Bool) := if i then M.S else 0
def raw (p : Pt) := M.off p.1 + p.2 - M.ent p.1
def good (p : Pt) := 0 ≤ p.2 ∧ p.2 < 2*M.len p.1
def pos (p : Pt) := if p.2 < M.len p.1 then M.len p.1-1-p.2 else p.2-M.len p.1
def J (p : Pt) : Pt := (p.1,2*M.len p.1-1-p.2)
def F (p : Pt) : Pt := if p.2+1=2*M.len p.1 then (!p.1,M.ent (!p.1)) else (p.1,p.2+1)
def go (p : Pt) : Nat → Pt
| 0 => p
| t+1 => go (M.F p) t
def cyclic (p : Pt) := M.good p ∧ M.ent p.1 ≤ p.2
def same (p q : Pt) := (M.raw p - M.raw q)%2=0
inductive Meet : Pt → Pt → Int → Prop
| done (p) : Meet p p 0
| turn {p q l} : Meet (M.J p) (M.J q) l → Meet p q l
| block {p q l} (t : Nat) : Meet (M.go p t) (M.go q t) l → Meet p q (t+l)
def wins (p : Pt) (L : Int) := ∃ q l, M.good q ∧ q ≠ p ∧ M.same p q ∧ M.Meet p q l ∧ l ≤ L
end Model
end Duo
