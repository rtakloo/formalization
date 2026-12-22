import QuadraticTwists

/-!
Dump for `tools/premises.py`: every Prop-valued predicate of the
development, and for every theorem and definition its conclusion and the
predicates occurring in its hypotheses.  The audit script computes from
this which predicates are discharged and which remain premises.

Lines are tab separated.  `C <name>` marks a predicate.  `D <name>
<conclusion head or -> <predicates in the hypotheses>` describes a
theorem or definition.
-/

open Lean Meta Elab Command

namespace QuadraticTwists.Tools

def propValued (t : Expr) : MetaM Bool :=
  forallTelescopeReducing t fun _ body => return body == mkSort levelZero

def ours (n : Name) : Bool := (`QuadraticTwists).isPrefixOf n && !n.isInternal

end QuadraticTwists.Tools

open QuadraticTwists.Tools in
run_cmd liftTermElabM do
  let env ← getEnv
  let mut cands : NameSet := {}
  for (n, ci) in env.constants.toList do
    unless ours n do continue
    match ci with
    | .inductInfo i => if ← propValued i.type then cands := cands.insert n
    | .defnInfo i => if ← propValued i.type then cands := cands.insert n
    | _ => pure ()
  for n in cands.toList do
    IO.println s!"C\t{n}"
  for (n, ci) in env.constants.toList do
    unless ours n do continue
    if cands.contains n then continue
    let keep := match ci with
      | .thmInfo _ => true
      | .defnInfo _ => true
      | _ => false
    unless keep do continue
    -- `forallTelescope`, not the reducing form: a Prop-valued definition
    -- must not be unfolded, or a theorem that concludes it is not seen to
    -- discharge it.
    let out ← forallTelescope ci.type fun xs concl => do
      let head := match concl.getAppFn.constName? with
        | some h => if cands.contains h then toString h else "-"
        | none => "-"
      let mut hyps : NameSet := {}
      for x in xs do
        let ty ← inferType x
        for c in ty.getUsedConstants do
          if cands.contains c then hyps := hyps.insert c
      return s!"D\t{n}\t{head}\t{String.intercalate "," (hyps.toList.map toString)}"
    IO.println out
