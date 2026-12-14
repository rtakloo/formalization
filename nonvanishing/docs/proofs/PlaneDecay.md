# Large positive discriminant on the log plane

The paper's §6 discards boxes where the angular and radial cutoffs cannot meet. The Lean proof for $\Delta>32K$ uses two integrations by parts on the log plane and a determinant identity. This is an alternative derivation for this range, with the same error budget as the argument in the paper.

Put $S=C\sin t$, $m=(x+y)/2$ and $\Phi=Se^m-Ae^x-Be^y-\nu t$. The identity in [PlaneDecay](../../QuadraticTwists/PlaneDecay.lean) is
$$
4B e^{-x}\partial_x\Phi+2S e^{-m}\partial_y\Phi=S^2-4AB.
$$
The crossed terms cancel exactly. On the [middle angular range](LargeDelta.md) the right side is at least $K^2$. This uses $\Delta^2=C^2-4AB$ and $|C\cos t|\le8K$. Either individual derivative is allowed to vanish.

[PlaneParts](PlaneParts.md) proves the two integration identities by Fubini and one-dimensional integration by parts. [PlaneBound](../../QuadraticTwists/PlaneBound.lean) works with tests $e^{ax+by}\partial_x^i\partial_y^j W(x,y)$. Each use of the identity replaces $(a,b)$ by either $(a-1,b)$ or $(a-1/2,b-1/2)$ and raises at most one derivative order. The [mixed derivative bounds](WindowJets.md) and common compact support control every fixed test in this recursion.

When $0<R\le S^2-4AB$ and $|B|\le8C$, `Plane.iterate` gives a constant times $(C/R)^n$. Taking $R=K^2$ and $n>2s$ yields arbitrary decay $K^{-s}$ from $C\le4\pi K^{3/2}$. The theorem `Plane.estimate` supplies `Frequency.PlaneEstimate` directly using only the Mellin contour input. The [high-angle bound](HighAngle.md) and the [low-angle bound](AngleDecay.md) handle the complement. [CandidateTrace.inactive](../../QuadraticTwists/CandidateTrace.lean) joins the resulting estimate with the [small discriminant argument](SmallDelta.md).
