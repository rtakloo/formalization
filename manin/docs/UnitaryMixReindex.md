# Finite reindexing of the §35 mixing sum

`UnitaryMixReindex.lean` isolates the finite partition step between the
ideal-tuple sum and the dyadic-parent expression used by A97. The parent
union is disjoint because the half-open dyadic index of each positive norm
is unique. `unitary_mix_parent_sum` proves the corresponding exact sum
identity for any complex coefficient.

`unitary_mix_reindex_of_window` obtains one finite offset range from a
nonnegative height-window radius and a bound on the truncated shift. For
every class tuple and target, it rewrites a finite class-specific tuple sum
as the sum over all of its dyadic parents. The input finite set `S` supports
the coefficient `g`; it need not contain entire parents. Every tuple in
`S` has the selected narrow classes and is squarefree. A nonzero height
test on `S` lies in the translated ball. Outside `S`, `g` vanishes; outside
the dyadic parents, the height test vanishes by the cover theorem. These
two zero statements justify enlargement to their union without an assumed
sum identity. The reciprocal ideal norm, complex test value and arbitrary
coefficient `g` are preserved pointwise.

This is a finite combinatorial bridge. It does not identify the actual
quotient integral or contact-coset coefficient with `g`, prove the centered
frame estimate, or construct the stage-uniform approximation required by
`UnitaryMixCutoff`. Those are separate §35 application obligations.
