import Lean
import Lean.Replay
import Lean.Util.FoldConsts

/-!
A standalone check of the declarations reachable from the stated results.
No declarations from this diagnostic program are imported by the proofs.
Unlike an ordinary axiom query, this walk reads the proof terms directly
and then replays the selected declarations with Lean's kernel.
-/

open Lean

def roots : List Name :=
  [`OMA.S_mo_468790.main, `OMA.solution, `SmoothGap.rate, `SmoothGap.log_ratio_natural]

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

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `ExceptionalGaps}] {} 0
  let data ← collectTerms env roots
  let fromOAI := data.fold (fun acc n _ => if (`OAI).isPrefixOf n then acc+1 else acc) 0
  IO.println s!"The proofs use {data.size} declarations, including {fromOAI} named under OAI."
  for n in roots do
    let some (.thmInfo _) := data[n]? | throw (IO.userError s!"Expected a theorem at {n}")
  if args == ["--list"] then return
  let fresh ← (← mkEmptyEnvironment).toKernelEnv.replay data
  for n in roots do
    let some (.thmInfo thm) := fresh.find? n | throw (IO.userError s!"Replay missed {n}")
    unless thm.type == data[n]!.type do throw (IO.userError s!"Changed type for {n}")
    IO.println s!"Fresh kernel verified {n}"
