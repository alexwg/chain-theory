import Lean
import ChainTheory.Inputs

/- ChainTheory.Needs: what each result of Part R needs, taken from the theorems' statements as Lean holds them.
   Prints the lines from which needs_table.py makes the table "What each result of Part R needs" (Sec. S45). -/

open Lean

/-- For each theorem of `Inputs.Result`, in the order of the source, the inputs, steps, and citations among its hypotheses. -/
def needs (pre : Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let mut out : Array (Nat × String) := #[]
  for (n, ci) in env.constants.toList do
    if n.getPrefix == pre ++ `Result && !n.isInternal && (ci matches .thmInfo _) then
      let cs := ci.type.getUsedConstants.filter fun c => [pre ++ `Input, pre ++ `Step, pre ++ `Cited].contains c.getPrefix &&
        ((env.find? c).map (·.type.getForallBody == .sort .zero)).getD false
      let ns := cs.map fun c => s!"{c.getPrefix.getString!}.{c.getString!}"
      let line := (← findDeclarationRanges? n).map (·.range.pos.line) |>.getD 0
      out := out.push (line, s!"{n.getString!}: {" ".intercalate ns.toList}")
  for (_, l) in out.qsort (fun a b => a.1 < b.1) do logInfo l

run_cmd needs `ChainTheory.Inputs
