import Lean.Replay
import Lean.Environment
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [path] := args | throw (IO.userError "Expected the ordered list of modules")
  let units := (← IO.FS.readFile path).splitOn "\n" |>.filter (· != "")
  let env ← importModules #[{module := `Mathlib}] {} 0
  let mut kernel := env.toKernelEnv
  let mut total := 0
  let mut skipped := 0
  for unit in units do
    let fname ← findOLean unit.toName
    let parts ← readModuleDataParts #[fname]
    let some (data, _) := parts.back? | throw (IO.userError unit)
    let mut constants : Std.HashMap Name ConstantInfo := {}
    for name in data.constNames, ci in data.constants do
      if let .axiomInfo _ := ci then throw (IO.userError s!"new axiom {name} in {unit}")
      -- Lean.Kernel.Environment.replay ignores unsafe and partial implementation
      -- declarations. Count these explicitly. No safe proof can depend on them.
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped + 1
        continue
      constants := constants.insert name ci
    kernel ← kernel.replay constants
    total := total + constants.size
    IO.println s!"replayed {unit} ({constants.size})"
    (← IO.getStdout).flush
  IO.println s!"Replayed {units.length} modules and {total} safe declarations over Mathlib. Excluded {skipped} implementation declarations."
