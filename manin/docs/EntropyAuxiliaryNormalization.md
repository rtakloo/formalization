# §30 auxiliary sample normalization

`EntropyAuxiliaryNormalization.lean` proves the finite product law used by the
auxiliary-copy construction in Proposition 30.2 has total mass one and that
each fixed stage integer has marginal mass `1/T`. It assumes
`T > 0`, a normalized weight on the retained coordinates, and a normalized
weight on each later block coordinate. It does not assume strict positivity;
zero-weight atoms remain in the raw sample.

The results are normalization identities; they give a probability law once
coordinate nonnegativity is supplied. The factors
correspond to the original later tail and `T` identical auxiliary tails, with
an independent uniform stage coordinate of weight `1/T`. The proof applies
finite product-of-sums identities twice and sums the uniform stage weights.
It does not condition on a regularity or good event.

The application to the manuscript's sample still needs a bijection between
the recursively generated list slots and this finite dependent family, plus
proof that the actual prime/coset coordinate weights and retained coordinates
have the stated normalization. The stage-slice fiber comparison, later-stage
independence, insertion-rule identification, and logarithmic grid estimate
also remain open. This module does not prove Proposition 30.2.
