# From the local residue data to counting in §6

[The conditional counting theorem](../Manin/NilFromResidues.lean) uses the same raw measures and local heights as [the scalar volume proof](NilMeasures.md). For every nontrivial character pulled back from a stage quotient, it takes a [family of residue charts](../Manin/NilFamily.lean). The operator estimate, mass of a tube, selection of the finite exceptional set, and phase hypothesis are all deductions.

## One component, one partition

Choose a geometric component where the additive map has a pole of order m > 0. The tube U here is the part over this component. For d the dimension of X and p the residue cardinality, [NilResidue](../Manin/NilResidue.lean) uses one finite partition indexed by all N residue points of that component. Each piece has raw mass (p − 1)/p^(d+1). Thus the full tube has mass N(p − 1)/p^(d+1). All J exceptional residue points count towards this mass.

The assumed point counts are N = p^(d−1) + O(p^(d−3/2)) and J = O(p^(d−2)). For d = 1 the latter forces eventual absence of exceptional points. [TubeSize](../Manin/TubeSize.lean) chooses constants A and C for the two errors. For p at least 2, (2A)² and 4(2C+2m), [the shell proof](../Manin/NilShellBounds.lean) gives both bounds below. It applies the digit calculation away from the exceptional points, allowing the trivial bound on the others.

* The character integral has modulus at most 1/2.
* Each coset has probability at most (2C + 2m)/p, hence at most 1/4.

The local input includes the residue field, the truncated ring and characters, the point identities of [ShellPoint](../Manin/ShellData.lean), the phase integrability and a unit bound. [The p-adic calculation](PadicShell.md) supplies the finite characters and point identities using one local character and the normal coordinate. The N in this discussion is the actual count. The main term parameter of the underlying shell estimate is p^(d−1).

## From scalar bounds to actions

[NilLocalChart](../Manin/NilLocalChart.lean) uses a product chart for Haar measure and the global height decomposition. It requires the raw local measure to be the inverse-height density times local Haar measure. The local height is constant on U, so [conditioning](../Manin/TubeDensity.lean) gives the same probability from either measure. No Artin factor enters this identity.

[TubeRepresentation](../Manin/TubeRepresentation.lean) constructs the isometric representation on L² of the quotient by composing with the measure-preserving right action. [TubePullback](../Manin/TubePullback.lean) transports the character and invariance equations and supplies integrability. In the first layer the phase acts by scalars on the eligible vectors. In higher layers the integral line, conjugation, commutator and conductor identities give the coset estimate of Lemma 5.1. In either case [NilOperator](../Manin/NilOperator.lean) gives a norm bound of one half times the original norm on continuous eigenvectors invariant under the specified local level. This assertion would fail for arbitrary vectors, since the constant function is fixed.

## Remaining realizations

Identify each conjugated character with a single rational form of the appropriate sign, and choose one pole and splitting field for that form. Realize the local layer identities, including the integral direction, and the residue models uniformly outside finitely many places. Prove the action, level, Haar and height identities, the point counts and the connection of the pointwise digit shifts with the actual charts. The local chart assumes commutation with all other coordinate levels. The simultaneous choice of the finite exceptional set then follows from the cofinite estimates. The application still requires the global quotient, scalar presentations and geometric measure identifications described in [NilMean](NilMean.md).
