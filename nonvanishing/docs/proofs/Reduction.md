# From the explicit Fourier sum to (2.1) and (2.3)

Source. Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §§5–8. Start with the [square trace](SquareTrace.md). [StationaryPhase](StationaryPhase.md) gives a relative proof of (2.3) and reduces (2.1) to the leading lattice decomposition `Reduction.Separated`.

## Two possible choices of the integrals

The proof uses the finite sum over retained dyadic pieces at each triple. The [expansion argument](ExpansionAt.md) allows this choice while keeping the original spectrum and the uncut leading term in the final estimate. [CandidateTrace](../../QuadraticTwists/CandidateTrace.lean) bounds the omitted terms and [StationWeight](StationWeight.md) controls the difference in the main term. No assumption concerning the extension of an individual integral to the entire quadrant occurs in the final theorem.

An earlier route extracts the uncut integrals first. [Exterior](../../QuadraticTwists/Exterior.lean) proves the exact splitting and [Localization](../../QuadraticTwists/Localization.lean) gives sufficient conditions to control it. This route would require separate extension estimates.

## The finite sum in §§7–8

[Hyperbola](../../QuadraticTwists/Hyperbola.lean) reindexes the dual sum exactly from pairs $(r,u\mid r)$ with $r\le R$ to $uv\le R$. The identity `split_dual` isolates the diagonal error, the difference between the actual integrals and the saddle model, and the finite leading sum. `Reduction.Separated η δ` asks for an exact representation of this last sum valid for all real tests of modulus at most one. `Packets` specifies the count, the moduli and the lattice box estimates with budget $C K^\delta$.

[SaddleMellin](SaddleMellin.md) separates the two actual weights and bounds the Mellin cost. [Poisson](Poisson.md) and [Separation](Separation.md) give finite tensor identities given the primary data. [MobiusBox](MobiusBox.md) treats the Möbius step and grouped lattice weights. The direct [TraceBounds](TraceBounds.md) argument instantiates all three, bounding the actual dual sum without using `Reduction.Separated`.

[Reduction.construct_of_expansion](../../QuadraticTwists/Reduction.lean) builds `TraceError.SquareConstruction` and applies [Aggregate](Aggregate.md) with δ = ε/2. See [MixedReduction](MixedReduction.md) for the distinct-character case. Fixed-pair estimates alone do not supply the growing-conductor result.
