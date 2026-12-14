# From the explicit Fourier sum to (2.1) and (2.3)

Source. Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §§5–8. Start with the [square trace](SquareTrace.md). The two obligations `Reduction.Stationary` and `Reduction.Separated` are statements about different expressions. Neither is treated as a standard input.

## The integrals in §6

For fixed $u,v>0$, put $Z=q^2v$. [Exterior](../../QuadraticTwists/Exterior.lean) extracts all candidate triples $(c,a,b)$ with $c>0$, $0<ab<Z$ and $c\mid Z-ab$. This is a finite set, even when Z = 1. `transform_series` reassembles one candidate integral over the whole quadrant by dominated convergence with majorant the absolute kernel. Each packet splits off its finite candidate sum. `outside_sum` proves convergence of the remaining iterated series and `support` proves that every contributing pair is nonzero with $ab\le 0$ or $ab\ge Z$. The boundary $ab=Z$ stays outside.

[Localization](../../QuadraticTwists/Localization.lean) restricts the series to the [finite window](FiniteWindow.md). `estimate` bounds the exterior contribution by the window truncation error, the norm of the exterior series within the window, and the sum of absolute errors in extending the cut candidates to full integrals. Only the first of these three estimates is supplied by the truncation theorem. `stationary` shows that it suffices to prove `Localization.Bounds ξ η` for one allowed ξ. Its three requirements are

- a uniform $O(K^{-2})$ bound on the retained exterior sum,
- the same bound for the summed extension errors,
- `SaddleSum.Boxes` for each contributing candidate. These data specify the pieces, their Fourier estimates and the two costs in assembling them.

The first two bounds are sufficient conditions for this route. [Angular](Angular.md) supplies the exact angular integral with the radial Jacobian. [FiniteTrace](FiniteTrace.md) checks the reduction to a finite frequency range. [SaddleSum](SaddleSum.md) proves the arithmetic summation including the gcd, multiplicity and endpoint estimates. It also bounds the finite main term without assuming separation. [Pointwise](../../QuadraticTwists/Pointwise.lean) therefore gives (2.3) assuming `Reduction.Stationary` and the external inputs. The constants are uniform for positive sign and $q^2r\le K^{1-\eta}$.

## The finite sum in §§7–8

[Hyperbola](../../QuadraticTwists/Hyperbola.lean) reindexes the dual sum exactly from pairs $(r,u\mid r)$ with $r\le R$ to $uv\le R$. The identity `split_dual` isolates the diagonal error, the difference between the actual integrals and the saddle model, and the finite leading sum. `Reduction.Separated η δ` asks for an exact representation of this last sum valid for all real tests of modulus at most one. `Packets` specifies the count, the moduli and the lattice box estimates with budget $C K^\delta$.

[SaddleMellin](SaddleMellin.md) separates the two actual weights and bounds the Mellin cost. [Poisson](Poisson.md) and [Separation](Separation.md) give finite tensor identities given the primary data. [MobiusBox](MobiusBox.md) treats the Möbius step and grouped lattice weights. Instantiating these constructions together with uniform costs for the particular finite sum is open.

[Reduction.construct](../../QuadraticTwists/Reduction.lean) supplies `TraceError.SquareConstruction` from these two obligations and the stated general results. `equation_2_1` applies [Aggregate](Aggregate.md) with δ = ε/2. See [MixedReduction](MixedReduction.md) for the distinct-character case. The fixed-pair bounds do not supply growing-conductor uniformity.
