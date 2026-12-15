import Lean
import Lean.Replay
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [mod] := args | throw <| IO.userError "Supply one module name"
  let (data, _) ← readModuleData (← findOLean mod.toName)
  let base ← importModules data.imports {} 0
  let mut skipped := 0
  let mut news : Std.HashMap Name ConstantInfo := {}
  for v in data.constants do
    if v.isUnsafe || v.isPartial then
      skipped := skipped + 1
      continue
    if let .axiomInfo _ := v then
      throw <| IO.userError s!"new axiom {v.name}"
    news := news.insert v.name v
  let checked ← Environment.replay news base
  for (name,_) in news.toList do
    unless checked.contains name do
      throw <| IO.userError s!"Missing {name}"
  if mod == "Sharp" then
    for n in [`Alycon.M2_iff, `Alycon.sharp_two_defect] do
      unless news.contains n do throw <| IO.userError s!"Missing theorem {n}"
  IO.println s!"OK {mod} replayed {news.size} skipped_unsafe_or_partial {skipped}"
