# Working protocol for manin/

Read the repository instructions and the current [register](Dependencies.tsv), [inventory](docs/Inventory.md) and [current handoff](docs/Next.md). Apply the installed lean4-formalize, lean4-prove and lean4-review skills. Use lean4-doctor for environment problems and lean4-checkpoint at handoff. Work against [v1](https://arxiv.org/pdf/2612.37749v1) until a version comparison is recorded.

## Parallel work

One coordinator owns the imports, shared definitions, dependency register and integration. Agree on Lean types and labels before splitting work. Assign each formalizer a separate module. Preserve other agents’ edits. For the next round, assign the two formalizers and two independent review roles below.

| Next assignment | Deliverable | Check before integration |
|---|---|---|
| Formalizer A, §6 | Construct PhaseSlices on local models | Weighted charts, admissibility and continuous pullbacks |
| Formalizer B, §6 | Prove the uniform limit in Corollary 6.4 | Scalar limit, unfolding, box bounds and equicontinuity |
| Source auditor | Compare the hypotheses to the paper and trace citations to primary statements | Check measures, field degrees, quantifiers and uniformity |
| Independent verifier | Rebuild, inspect actual application types and run the audit | Record commands, failures and remaining premises |

After the common argument, split work on (S), (H) and (G). Keep the input (21.2) local to the semisimple criterion and separate the general cusp proof from the compact and example-specific routes. Do not assume (V0) for every case. Record dependencies separately for the three cases before claiming coverage.

## Premises and evidence

* Use a definition of type Prop for a named open result on specified data. Take it as a theorem argument. Supply its proof at the call site when ready. Check the new theorem's elaborated type for hidden or renamed versions of the old premise.
* A literature entry needs the exact source and version, theorem number, statement with quantifier order, normalization comparison and review status. Keep its application to this paper as a separate proof obligation. Do not import a project axiom or assume an internal result as literature.
* In the TSV, `checked` refers to the Lean declaration with its actual parameters. `open` marks work still required. `reference` marks an external source. An edge names a prerequisite for the intended application, including those still open. List only dependencies relevant to that route. Keep external sources as leaves.
* Put each public theorem on its own line starting with `theorem` or `lemma` in namespace Manin. Use one ordinary import per line. Add the module to the library's import closure and update the register. The Python source checks assume these conventions. They cannot detect mathematical circularity hidden inside parameters.
* Recheck each touched file with `lake env lean`, then run `python3 check.py`. A reviewer independent of the proof author checks scope, noncircularity and correspondence with the paper. Report unresolved obligations and the exact tests executed. Do not commit or push without explicit permission.

## Checking individual axioms

Keep the stock Lean collector over all imported project declarations as the authoritative check. For a per-name report, add the fully qualified declaration to the `requested` array in [Audit.lean](Audit.lean) and a separate `#check` below. The batched report follows reverse references in the checked kernel environment, including inductive constructors and cycles. On a compiler upgrade compare the dependency cases to `Lean/Util/CollectAxioms.lean` and the per-name output to ordinary `#print axioms` commands. The report is independent of the TSV graph.
