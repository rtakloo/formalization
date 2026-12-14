"""Regression checks for the two trace arguments and the size thresholds.

Run after check.sh --record. Inspect.lean displays the hypotheses. Reachability
here checks which proofs the endpoints actually use, not the validity of any
explicit external input.
"""
from pathlib import Path

base = Path(__file__).resolve().parents[1]
index = (base / "Theorems.tsv").read_text().splitlines()[1:]
names = [row.split("\t")[2] for row in index]
rows = (base / "verification/dependencies.tsv").read_text().splitlines()[1:]
graph = {}
for row in rows:
    name, direct, closure, definitions = row.split("\t")
    if name in graph:
        raise ValueError(f"Duplicate entry {name}")
    graph[name] = set(closure.split()), set(definitions.split())
    if not set(direct.split()) <= graph[name][0]:
        raise ValueError(f"Missing direct dependency in {name}")
if list(graph) != names:
    raise ValueError("Regenerate the proof inventory and dependency report together")

prefix = "QuadraticTwists."
old_routes = {
    "Arithmetic.Reduction.Separated", "Arithmetic.MixedReduction.Separated",
    "Arithmetic.TraceError.SquareConstruction", "Arithmetic.TraceError.MixedConstruction",
    "Arithmetic.Reduction.Stationary", "Arithmetic.MixedReduction.Stationary",
}


def check(endpoint, required, *, smoothing=False):
    proofs, definitions = graph[prefix + endpoint]
    missing = {prefix + dep for dep in required} - proofs
    stale = {prefix + dep for dep in old_routes} & definitions
    if missing or stale:
        raise ValueError(f"{endpoint} missing {missing} or retained {stale}")
    if (prefix + "Arithmetic.Sieve.Smoothing" in definitions) != smoothing:
        raise ValueError(f"Unexpected smoothing dependency status for {endpoint}")
    print(f"{endpoint} checked with {len(proofs)} public proof dependencies")


lattice = ["Lattice.differencing", "Lattice.firstDerivative"]
trace = lattice + [
    "Scaled.reindex", "Scaled.atom_bound", "MobiusBox.dual_bound", "Scaled.absorb",
    "Arithmetic.Cost.divisorBound", "Arithmetic.StationaryPhase.expansion",
]
check("Lattice.lemma_3_1", lattice)
check("Scaled.lemma_7_1", ["Scaled.primary", "Poisson.full_separation"])
check("Arithmetic.TraceBounds.equation_2_1", trace + [
    "Scaled.primary", "Arithmetic.DualFinal.square_main",
])
check("Arithmetic.TraceBounds.equation_2_4", trace + [
    "Scaled.mixed_factors", "Arithmetic.DualFinal.mixed_main", "Arithmetic.classification",
])
sieve = "Arithmetic.Sieve."
checked = ["Arithmetic.TraceBounds.equation_2_1", sieve + "sharp_insertion"]
check(sieve + "harmonic_nonvanishing", checked + [sieve + "sharp_second_mean"])
tested = checked + [sieve + "local_second", "Arithmetic.Transfer.clip_limit",
                    "Arithmetic.Transfer.approximation", sieve + "clipped_moments"]
check(sieve + "both_nonzero", tested)
check(sieve + "sharp_density_from_formulas", tested + [
    sieve + "clip_leakage", "Arithmetic.Transfer.from_formulas",
])
check(sieve + "sharp_quarter", tested + [sieve + "sharp_density"])
check(sieve + "density_of_harmonic_smoothing", tested + [sieve + "clip_domination"],
      smoothing=True)
check("Arithmetic.Joint.pair_of_cross_estimates", tested + [sieve + "projection_remainder"])

# The exact size bound uses the smoothing interface internally. Check the
# actual estimates, not just the conditional implication above.
transfer = "Arithmetic.Transfer."
typical = [
    "Typical.quadrature", "Typical.inversion", "Typical.compare_profile",
    "Typical.compare_prime", "Typical.model_moment", "Typical.product_bound", "Typical.estimates",
]
cost = [
    sieve + "taper_cost_raw", sieve + "profile_insertion_normalized",
    sieve + "boundary_ratio", "Squarefree.logEnergy_le",
]
smooth = typical + cost + [sieve + "harmonic_smoothing"]
check(sieve + "lemma_10_1", typical)
check(sieve + "density_from_formulas", tested + smooth + [transfer + "from_formulas"],
      smoothing=True)
check(sieve + "quarter", tested + smooth + [sieve + "density"], smoothing=True)
check(transfer + "lemma_11_1", [transfer + name for name in
                               ("local_product", "euler_squared", "euler_part", "lemma11_1")])
check(sieve + "continuous_moments", [
    sieve + "local_second", sieve + "approx_centered", transfer + "harmonic_vertical",
    transfer + "satoTate_ortho",
])
local = [transfer + name for name in (
    "from_formulas", "satoTate_ortho", "cheb_noAtoms", "cheb_openPos", "vertical_trace",
    "harmonic_vertical", "ordinary_vertical", "continuous_trace", "local_result",
    "continuity_set", "box_frontier", "box_positive", "approximate_clip", "natural_test",
)]
check(sieve + "local_from_formulas", smooth + local + [
    sieve + "local_second", sieve + "missed_absolute", sieve + "test_tangent",
], smoothing=True)
check("Arithmetic.Joint.pair_size_of_cross_estimates", tested + smooth + [
    sieve + "clipped_miss", sieve + "projection_remainder", "PairData.joint_size",
], smoothing=True)
