import Lean

/-! Report the complete type and every outer proof argument, including
anonymous implication binders. The argument index counts all binders.
An assumption packaged in a structure is visible in the printed type
but its fields need a separate mathematical review. -/
open Lean Meta Elab Command

elab "#premises " n:ident : command => liftTermElabM do
  let name := n.getId
  let info ← getConstInfo name
  IO.println s!"THEOREM {name}"
  IO.println (← ppExpr info.type)
  forallTelescopeReducing info.type fun xs _ => do
    for x in xs, i in [:xs.size] do
      let d ← x.fvarId!.getDecl
      if ← isProp d.type then
        IO.println s!"INPUT {name} {i+1} {d.userName} | {← ppExpr d.type}"
