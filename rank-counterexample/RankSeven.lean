import Std
namespace RankSeven
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
abbrev State := Fin 7
abbrev Letter := Fin 3
abbrev Word := List Letter
def rows : List (List State) := [[2, 2, 0, 4, 3, 6, 5],
  [3, 1, 3, 2, 5, 4, 6],
  [1, 2, 0, 4, 3, 5, 6]]
def step (x : State) (c : Letter) : State := ((rows[c.val]?).getD [])[x.val]?.getD 0
def run (x : State) : Word → State
| [] => x
| c::w => run (step x c) w
def rank (w : Word) := ((List.finRange 7).map (fun x => run x w)).eraseDups.length
def merges (w : Word) := ∃ x : State, x ≠ 6 ∧ run x w = run 6 w
def shortest (w : Word) := merges w ∧ ∀ v, merges v → w.length ≤ v.length
def potential : List (List Nat) := [[0, 1, 1, 6, 4, 8, 10],
  [1, 0, 2, 3, 6, 7, 10],
  [1, 2, 0, 5, 7, 9, 9],
  [6, 3, 5, 0, 10, 8, 10],
  [4, 6, 7, 10, 0, 9, 9],
  [8, 7, 9, 8, 9, 0, 10],
  [10, 10, 9, 10, 9, 10, 0]]
def V (x y : State) := ((potential[x.val]?).getD [])[y.val]?.getD 0
def paths : List (List Word) := [[[], [2], [0], [1], [1, 0], [1, 0, 1], [1, 0, 1, 0]],
  [[0, 0], [], [0], [0, 1], [0, 1, 0], [0, 1, 0, 1], [0, 1, 0, 1, 0]],
  [[0], [0, 2], [], [1], [1, 0], [1, 0, 1], [1, 0, 1, 0]],
  [[1, 0], [1, 0, 2], [1], [], [0], [0, 1], [0, 1, 0]],
  [[0, 1, 0], [0, 1, 0, 2], [0, 1], [0], [], [1], [1, 0]],
  [[1, 0, 1, 0], [1, 0, 1, 0, 2], [1, 0, 1], [1, 0], [1], [], [0]],
  [[0, 1, 0, 1, 0], [0, 1, 0, 1, 0, 2], [0, 1, 0, 1], [0, 1, 0], [0, 1], [0], []]]
def walk (x y : State) : Word := ((paths[x.val]?).getD [])[y.val]?.getD []
def reset : Word := [0, 1, 2, 2, 1, 0, 1, 0, 2, 1, 0, 1, 0, 2, 1, 2, 1, 2, 2, 1, 2, 1]
def high : Word := [0, 2, 1, 2, 2, 2, 1, 2, 1]
def low : Word := [0, 1, 0, 1, 0, 2, 1, 0, 1]
theorem stronglyConnected : ∀ x y : State, ∃ w, run x w = y := by
  have h : ∀ x y : State, run x (walk x y) = y := by decide +kernel
  exact fun x y => ⟨_, h x y⟩
theorem synchronizing : ∃ w, ∀ x : State, run x w = 3 := by
  exact ⟨reset, by decide +kernel⟩
theorem drop : ∀ (x y : State) (c : Letter), V x y ≤ V (step x c) (step y c) + 1 := by decide +kernel
theorem bound (x y : State) (w : Word) (he : run x w = run y w) : V x y ≤ w.length := by
  induction w generalizing x y with
  | nil =>
    change x=y at he
    have h : ∀ x : State, V x x = 0 := by decide +kernel
    rw [he,h]; exact Nat.zero_le _
  | cons c w ih =>
    have k := ih (step x c) (step y c) he
    exact Nat.le_trans (drop x y c) (Nat.add_le_add_right k 1)
theorem minimum (v : Word) (hv : merges v) : 9 ≤ v.length := by
  obtain ⟨x,hx,h⟩ := hv
  have u : ∀ y : State, y ≠ 6 → 9 ≤ V y 6 := by decide +kernel
  exact Nat.le_trans (u x hx) (bound x 6 v h)
theorem counterexample : (∀ x y : State, ∃ w, run x w = y) ∧
    (∃ w, ∀ x : State, run x w = 3) ∧
    (∃ w, shortest w ∧ w.length=9 ∧ rank w=5 ∧ w.length + rank w > 2*7-1) ∧
    (∃ w, shortest w ∧ w.length=9 ∧ rank w=4) := by
  refine ⟨stronglyConnected, synchronizing, ⟨high, ⟨⟨2, by decide, by decide +kernel⟩, minimum⟩, rfl, ?_, ?_⟩,
    ⟨low, ⟨⟨4, by decide, by decide +kernel⟩, minimum⟩, rfl, ?_⟩⟩ <;> decide +kernel
#print axioms counterexample
end RankSeven
