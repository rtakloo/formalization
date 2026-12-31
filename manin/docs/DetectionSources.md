# Brauer classes and boundary characters in Lemma 8.2

In [v1, pp. 42–43](https://arxiv.org/pdf/2612.37749v1#page=42), normalize the algebraic Brauer classes at the identity of the open group G. The variety X is smooth, projective and geometrically rational, and G is isomorphic as a variety to T × Aⁿ. Use all places for the cohomological localization maps.

## Restriction and pullback

Restriction from a smooth variety in characteristic zero to a dense open is injective on Brauer groups. The missing divisorial residues characterize its image. See [Loughran, §2.1.3, (2.3), p. 2551](https://ems.press/content/serial-article-files/32325#page=13).

For a class coming from X one can justify the factorization through T by considering the rational map from T × (P¹)ⁿ to X defined on G. Properness gives an extension in codimension one on the smooth source. Purity extends the pulled-back Brauer class. Repeated projection then identifies the Brauer group with that of T. See Poonen, *Rational points on varieties*, [Corollary 6.8.5, p. 198](https://math.mit.edu/~poonen/papers/Qpoints.pdf#page=212) and [Lemma 6.9.8, p. 200](https://math.mit.edu/~poonen/papers/Qpoints.pdf#page=214). For the quasi-trivial boundary torus R use its embedding as an open in affine space and the rational map from projective space induced by R → T → X. The same extension and [Proposition 6.9.9](https://math.mit.edu/~poonen/papers/Qpoints.pdf#page=214) show the pullback is constant. Its value at the identity is zero.

Geometric rationality implies that the geometric Brauer group vanishes by [Poonen, Proposition 6.9.10](https://math.mit.edu/~poonen/papers/Qpoints.pdf#page=214). The rational point splits off constant classes and kills the final obstruction in the low-degree Hochschild–Serre sequence, identifying the normalized group with H¹(F, Pic X̄). See [Colliot-Thélène and Skorobogatov, 2019 draft, Proposition 4.3.2 and Remark 4.3.3, pp. 110–111](https://wwwf.imperial.ac.uk/~anskor/brauer.pdf#page=110).

For the comparison of orders one needs the geometric character, boundary and Picard exact sequence for G. Its middle term is a permutation lattice. Shapiro and vanishing of H¹(Fⱼ, ℤ) give zero first cohomology there. The long exact sequence now identifies the kernel on second cohomology with H¹(F, Pic X̄), of order β(X). The related calculation in [Loughran, §4.4.2, p. 2569](https://ems.press/content/serial-article-files/32325#page=31) assumes a toric compactification. The geometric sequence for G still has to be realized.

## Evaluation

[Loughran, Lemmas 4.1 and 4.2, p. 2566](https://ems.press/content/serial-article-files/32325#page=28) identify the normalized algebraic Brauer group of T functorially with H²(F, X*(T)) and give bilinearity. [Theorem 4.5 and Corollary 4.6, pp. 2567–2568](https://ems.press/content/serial-article-files/32325#page=29) give surjectivity onto the continuous ℚ/ℤ-dual of T(𝔸)/T(F) with kernel B(T), and B(R) = 0 for the rational torus R. By [equation (4.5), p. 2564](https://ems.press/content/serial-article-files/32325#page=26), B(T) is dual to the finite kernel of localization in H¹(F,T). Its order is s_T.

Use x ↦ exp(2πix) to interpret the finite order lifts for circle-valued characters. To produce a common annihilator, split the inclusion of geometric lattices over ℤ and sum its conjugates under a finite splitting group. On the lattice the composite is multiplication by the order of that group. Transport to the morphisms of tori, then to the adelic quotients. Surjectivity as an algebraic group morphism alone would be insufficient to conclude surjectivity on adelic points. On the real section divisibility forces every character killed by boundary pullback to be trivial. Restriction to the kernel of the logarithm and extension along the section therefore identify the two pullback kernels.

## The character sum

[Loughran, §2.2, p. 2552](https://ems.press/content/serial-article-files/32325#page=14) gives locally constant adelic evaluation. Use the sum of local invariants for each class. The separate zero locus in that source imposes vanishing of each local invariant, a stronger condition than the Brauer–Manin condition used here.

Density uses smooth étale charts, which induce local homeomorphisms by [Poonen, Proposition 3.5.73, pp. 85–86](https://math.mit.edu/~poonen/papers/Qpoints.pdf#page=99). A proper closed subvariety has empty interior in these smooth local charts. Properness of X lets one restrict just finitely many coordinates in a basic adelic neighborhood, choose points in the open orbit at these places and take the identity elsewhere. The actual density statement, comparison of the algebraic maps with evaluation, character lifts, orders and local constancy on the given compactification remain application obligations.

Once these inputs are supplied, the finite source surjects onto the selected characters. Each fiber has size s_T. Two lifts agree on the dense adelic image of G, hence everywhere by continuity. The finite sum from §2 gives β(X) times the indicator of the Brauer–Manin set after multiplying the selected character sum by s_T.
