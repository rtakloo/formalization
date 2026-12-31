# From local measures to the unipotent count

[The conditional theorem](../Manin/NilFromPlaces.lean) joins the scalar argument of Lemma 3.3 to the quotient argument of [Corollary 6.4](NilMean.md) and the counting argument of §4. Proposition 3.1 is stated for (H) and (G). For the unipotent case in §6, we use the untwisted product calculation directly.

## The two local normalizations

Fix the indexing set of finite primes and a finite type of infinite places. For each place v take a finite measure μᵥ on a nonempty open group Oᵥ, with full support. Its intended value is inverse local height times the local Haar measure. Write ηᵥ for a dense open embedding into the compact local space Yᵥ. The data include an extension field for each boundary component over the base field.

* [NilPlaces](../Manin/NilPlaces.lean) keeps the local product of the extension zeta factors fixed when the exceptional set changes. At infinity the factor is one. [NilPresentation](../Manin/NilPresentation.lean) defines the corrected local measure by pushing μᵥ along ηᵥ and multiplying by the inverse factor.
* [OpenProbability](../Manin/OpenProbability.lean) shows that this scalar disappears on normalization. Full support follows from density. The complement of the orbit has mass zero for this pushforward.
* [NilMass](../Manin/NilMass.lean) uses the first-contact estimates to bound the sum of the absolute deviations of the corrected masses from one. Summing logarithms gives an unordered product with positive value, including all exceptional places. The global factor is the product of the positive **full** zeta residues. The actual group Haar measure must already have the required discriminant normalization.

## What a presentation supplies

For every finite test support choose exceptional places containing that support, an enumeration of the remaining places, integral subsets and a measurable map from the restricted product with the exceptional factors to the adelic group. The pushforward must be the given inverse-height weighted group measure. The height must decompose on this map, and the compact coordinates must agree with the local embeddings. No surjectivity of the presenting map is used. The raw measures and heights are fixed across presentations.

The other inputs are the field counts for the enlarged moduli, measurable local heights, nonnegativity at good places and the untwisted contact data. [NilGood](../Manin/NilGood.lean) constructs the latter from unit integral mass, the cell data, reduction fibers and exceptional covers. [NilFactors](../Manin/NilFactors.lean) computes the scalars for the finite tests. [NilAdelic](../Manin/NilAdelic.lean) uses the empty support for the mass product, then all finite supports for the volume limit and translated box estimate. Neither volume estimate is assumed in the resulting counting theorem.

## Boundary comparison

For an independently given geometric measure, agreement on the open orbit leaves the boundary mass undetermined. [OrbitEquality](../Manin/OrbitEquality.lean) gives an exact criterion using the pullback and boundary nullity. For a boundary covered by open charts assume the **full** restricted measure in each chart pushes forward to a measure absolutely continuous with respect to product additive Haar measure.

[ZeroPolynomial](../Manin/ZeroPolynomial.lean) proves polynomial zero sets null. [ChartPolynomial](../Manin/ChartPolynomial.lean) uses a nonzero boundary equation algebraic over the coordinates. After removing powers of the indeterminate from a relation, its nonzero constant coefficient vanishes on the projected boundary. [AlgebraicCharts](../Manin/AlgebraicCharts.lean) permits a finite extension of fraction fields. [PolynomialCharts](../Manin/PolynomialCharts.lean) also gives a rational variant that covers zeros of denominators. Compactness reduces the open cover to finitely many charts.

## Scope of the conclusion

The joint theorem assumes the global measure identification, β equal to one, the lattice and slice normalizations, the quotient and central actions, PhaseSlices, metric ratios, cone and height hypotheses, and the pointwise identity of group coordinates with the sampled points. For a Borel pseudometrizable product, finiteness gives outer regularity. [OrbitTest](../Manin/OrbitTest.lean) evaluates the local factors at every group point. This yields [uniform sharp and smoothed counts](NilTranslates.md) for each fixed finite product of bounded locally constant factors. The factors enter these two counts. The deep translated limit is stated for continuous tests.

The arithmetic application still needs the actual local embeddings and chart comparisons, the restricted products with these Haar and height identities, the quotient and character data, and the geometric identifications in §§1–2. The chart lemmas give a separate way to compare a geometric measure with the pushforward. They do not by themselves construct arithmetic charts.
