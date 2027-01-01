# Formalization of the §13 measure conventions

Companion to [HomogeneousAudit.md](HomogeneousAudit.md), on branch `manin/2612-37749-claude-hom-audit`, based on bootstrap `4e5da2b`. Source: arXiv:2612.37749v1, §2 (measures) and §13.

**Proposition 13.1 stays open, and so does every register row named below.** The theorems here are statements about local fields and numbers. None is yet applied to the groups G, G_z or the orbit.

## Part A. Local measures and the discriminant (checked and independently reviewed)

K is a number field, d its discriminant, v a finite place, N(v) its norm, e the exponent of v in the different of 𝓞 K over ℤ, V_v = N(v)^(−e/2). All names have the prefix `hom_local_`. The theorems assume only what is shown: K a number field, a Borel structure on K_v, and, where a measure μ appears, that it is an additive Haar measure.

| Theorem | Statement | Module |
|---|---|---|
| `different_norm` | The norm of the different is the absolute discriminant | HomLocalDiscriminant |
| `discriminant_product` | ∏ over finite v of N(v)^e is the absolute discriminant | HomLocalProduct |
| `volume_product`, `volume_add` | ∏ V_v^n = \|d\|^(−n/2), and the factors for m and k multiply to the factor for m + k | HomLocalProduct |
| `convention` | \|d\|^(−n/2) ∏ c_v = ∏ V_v^n c_v, **if c_v = 1 for almost all v** | HomLocalProduct |
| `double_factor` | Using both factors agrees with using one only if n = 0 or \|d\| = 1 | HomLocalProduct |
| `ball_measure`, `normal_iff`, `normal_unique` | μ(O_v) μ(D_v⁻¹) = 1 exactly when μ(O_v) = V_v; there is exactly one such μ | HomLocalBall, HomLocalNormal |
| `character_apply`, `character_unique`, `character_product` | The character ψ_v is exp(2πi Tr a) on a in K integral at the other finite places; it is the only continuous one; the product over finite v is exp(2πi Tr a) | HomLocalCharacter, HomLocalGlobal |
| `annihilator` | The annihilator of π^(−m) O_v is π^(m−e) O_v | HomLocalCharacter |
| `self_dual_iff`, `self_dual_unique` | Fourier inversion holds for all locally constant compactly supported functions exactly when μ(O_v) = V_v; there is exactly one such μ | HomLocalSelfDual |
| `infinity_covolume` | With Lebesgue measure at real places and twice planar measure at complex places, 𝓞 K has covolume \|d\|^(1/2) | HomLocalInfinity |
| `volume_one` | That covolume times ∏ V_v is 1. This is a numerical identity, not a statement about the adele quotient | HomLocalInfinity |

Supporting lemmas are in HomLocalDual, HomLocalApprox and HomLocalFourier.

### What Part A leaves open

1. **Convergent products.** `convention` needs c_v = 1 for almost all v. The volumes of actual groups do not satisfy this: for SL₂ the factor is 1 − N(v)^(−2) at every v. A version for convergent products, with convergence factors where needed, is required before any comparison of Tamagawa measures.
2. **Archimedean self-duality.** The factor two at complex places is the definition of `homLocalInfinityMeasure`. No archimedean character is defined and no inversion is proved there.
3. **Local trace.** ψ_v is not identified with the standard character of ℚ_p composed with the trace from K_v to ℚ_p.
4. **Sign.** ψ_v uses exp(+2πi Tr) at finite places. A global character trivial on K then needs exp(−2πi Tr) at infinity. The manuscript does not state a sign, and the self-dual measure does not depend on it.
5. **Measures on adelic objects.** There is no measure on the adeles, no vol(𝔸/F) = 1, no measure |ω|_v on G, G_z or the orbit, and no Tamagawa measure or τ(G_z).

Consequently `hom-measure-normalization` is supported in part but not discharged. The rows `hom-right-haar-data`, `hom-period-model`, `hom-unfold-data`, `hom-unfold-application` and `hom-covers` are untouched by Part A.

### Sources

- arXiv:2612.37749v1, §2 and the proof of Proposition 13.1: self-dual local measures, twice planar measure at complex places.
- T. Kaletha, Appendix B, Definition B.0.7 and Example B.0.8 (pp. 132–137, read in extracted text). Read literally, the definition uses self-dual measures and the explicit factor |Δ|^(−dim/2), and the example gives O_v self-dual volume 1 at every finite place. `self_dual_iff` shows that the volume is N(v)^(−e/2), which differs from 1 when v is ramified, and `double_factor` shows the effect of using both. This is our reading of the source; the source itself is not formalized.
- Weil, Ono and the other Tamagawa number references were not consulted for Part A.

### Checks

- Author: Formalizer A (Opus). Reviewer: a separate Opus agent that wrote none of the proofs and had fixed its expected statements before seeing them. Both were directed by the same lead session.
- The reviewer reran `lean -j1 Manin/HomLocal<X>.lean` (Lean 4.19.0, pinned Mathlib) on each of the eleven files: exit 0, no warnings.
- `#print axioms` by the reviewer on 26 declarations, and by the author on all 73 theorems and 9 definitions: only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `admit`, `axiom` or `native_decide` in the files.
- **Not run:** `lake build`, `Audit.lean` and `check.py`. The modules are not imported in `Manin.lean` or registered in `Dependencies.tsv`, because those are shared files. `check.py` will report this until the integrator adds them.
- Small correction to make: HomLocalDiscriminant.lean:28 says "inverse discriminant" and should say "inverse absolute discriminant".

### Proposed for the integrator

Import lines for `Manin.lean`: `Manin.HomLocal` followed by Approx, Ball, Character, Discriminant, Dual, Fourier, Global, Infinity, Normal, Product, SelfDual. Each public theorem needs a register row. `hom-measure-normalization` should keep status `open`, and may list `different_norm`, `volume_product`, `self_dual_iff`, `self_dual_unique`, `infinity_covolume` and `volume_one` as partial inputs.

## Part B. Right-Haar disintegration

In progress (`HomHaar*.lean`). Not reviewed and not part of this checkpoint.
