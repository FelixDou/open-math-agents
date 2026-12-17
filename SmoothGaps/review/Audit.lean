import Lean
import Lean.Replay
import Lean.Util.FoldConsts

/-!
# Independent kernel replay on Lean 4.33.1

Start only at the combined theorem. Check that both submitted declarations
and the arithmetic proof occur in its dependency graph and that the original
placeholder does not. Reject axioms outside the standard three before replay.
-/

open Lean

def results : List Name :=
  [`SmoothSim.published, `OMA.R_mo_468790_R3.main, `OMA.solution, `SmoothSim.arithmetic]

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
  let env ← importModules #[{module := `Submitted}] {} 0
  let data ← collectTerms env [`SmoothSim.published]
  let ext := data.fold (fun acc n _ => if (`OAI).isPrefixOf n then acc+1 else acc) 0
  IO.println s!"Reached {data.size} declarations, including {ext} named under OAI."
  if data.contains `OMA.S_mo_468790.main then
    throw (IO.userError "The proof uses the upstream placeholder")
  let some (.thmInfo target) := env.constants.map₁[`OMA.S_mo_468790.main]?
    | throw (IO.userError "Missing reference declaration")
  let some (.thmInfo proof) := data[`SmoothSim.published]?
    | throw (IO.userError "Missing density proof")
  unless proof.type == target.type do
    throw (IO.userError "The type differs from the reference declaration")
  for n in results do
    let some (.thmInfo _) := data[n]? | throw (IO.userError s!"Missing dependency {n}")
  IO.println "Exact upstream type. No dependency on the upstream placeholder."
  let fresh ← Lean.Environment.replay data (← mkEmptyEnvironment)
  for n in results do
    let some (.thmInfo thm) := fresh.toKernelEnv.find? n
      | throw (IO.userError s!"Replay missed {n}")
    unless thm.type == data[n]!.type do throw (IO.userError s!"Changed type for {n}")
    IO.println s!"Fresh kernel verified {n}"
