import Lean
import Lean.Replay
import Lean.Util.FoldConsts

/-!
# Replay the arithmetic step in a fresh Lean environment

The proof must have the exact R3.H1 type. Check that it reaches the
simultaneous approximation theorem and never reaches the problem placeholder.
-/

open Lean

def results : List Name :=
  [`OMA.solution, `SmoothSim.arithmetic, `SmoothSim.simultaneous]

def collectTerms (env : Lean.Environment) (targets : List Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut found : Std.HashMap Name ConstantInfo := {}
  let mut pending := targets
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if found.contains n then continue
    let some ci := env.constants.map₁[n]? | throw (IO.userError s!"Missing declaration {n}")
    if ci.isUnsafe || ci.isPartial then
      throw (IO.userError s!"The proof depends on an unsafe or partial declaration {n}")
    found := found.insert n ci
    for m in ci.getUsedConstantsAsSet do
      if !found.contains m then pending := m :: pending
    match ci with
    | .inductInfo v => pending := v.all ++ pending
    | .quotInfo _ => pending := `Eq :: pending
    | .axiomInfo _ =>
      if ![`propext, `Classical.choice, `Quot.sound].contains n then
        throw (IO.userError s!"Unexpected axiom {n}")
      IO.println s!"Used axiom {n}"
    | _ => pure ()
  return found

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `ArithmeticH1}] {} 0
  let data ← collectTerms env [`OMA.solution]
  let ext := data.fold (fun acc n _ => if (`OAI).isPrefixOf n then acc+1 else acc) 0
  IO.println s!"Reached {data.size} declarations, including {ext} named under OAI."
  if data.contains `OMA.S_mo_468790.main then
    throw (IO.userError "The proof uses the upstream placeholder")
  let some (.thmInfo proof) := data[`OMA.solution]?
    | throw (IO.userError "Missing arithmetic proof")
  unless proof.type == mkConst `OMA.R_mo_468790_R3.H1 do
    throw (IO.userError "The type differs from R3.H1")
  if ext == 0 then throw (IO.userError "Expected to reach the period library")
  for n in results do
    let some (.thmInfo _) := data[n]? | throw (IO.userError s!"Missing dependency {n}")
  IO.println "Exact R3.H1 type. No dependency on the upstream placeholder."
  let fresh ← Lean.Environment.replay data (← mkEmptyEnvironment)
  for n in results do
    let some (.thmInfo thm) := fresh.toKernelEnv.find? n
      | throw (IO.userError s!"Replay missed {n}")
    unless thm.type == data[n]!.type do throw (IO.userError s!"Changed type for {n}")
    IO.println s!"Fresh kernel verified {n}"
