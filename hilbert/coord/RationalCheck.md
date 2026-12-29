# Replaying the rational application check

The following test uses the published declarations for the [reverse lift](../HilbertHarmonicReverseAxis.lean), [whole space](../HilbertHarmonicWholeNew.lean) and [two rational branches](../HilbertHarmonicReverseNew.lean) together. It takes the conclusion of `harmonic_reverse_new` at this revision, replaces the reverse premise by finite volume, supplies the rational different lemma, and checks the resulting anonymous example. The proof term also checks the whole-space theorem on the same data. The latter result is separately used in the [mathematical application](RationalApplications.md). This is a compatibility check and adds no indexed theorem.

Run from the `hilbert/` directory with the compiled Hilbert modules and their dependencies on `LEAN_PATH`, using Lean 4.19.0. The generator uses the exact layout of the source at this revision.

```sh
scratch=$(mktemp -d) || exit 1
python3 - > "$scratch/RationalJointCheck.lean" <<'PYTHON' || exit 1
from pathlib import Path
src=Path('HilbertHarmonicReverseNew.lean').read_text()
x=src[:src.index(' := by\n  intro U d I k V₀ reverse')].replace('theorem harmonic_reverse_new','example')
x='import HilbertHarmonicReverseAxis\nimport HilbertHarmonicWholeNew\n'+x[:x.index('/-!')] + x[x.index('noncomputable section'):]
x=x[:x.index('include hN in')]+'include hN in\n'+x[x.index('example {Λ'):]
x=x[:x.index('    (cover :')] + x[x.index('    (ξ :'):]
x=x[:x.index('    let d :=')] + '    ∀ (_finite : IsFiniteMeasure (traceVolume F₀ η))\n    '+x[x.index('(_spherical :'):]
x+=""":= by
  intro U finite spherical strong
  have reverse := harmonic_reverse_axis N D hN hD Y₀ A t r data H x H_eq η finite
    ξ s axis ha₀ Q spec support dim products spherical strong
  have _whole := harmonic_whole_new N D hN hD Y₀ A H x H_eq η ξ s Q spec support dim products reverse
  exact harmonic_reverse_new (Λ := Λ) N D hN hD Y₀ A t r data V un ram
    H x H_eq η ν ρ₀ μ₀ mass hm hρ₀ v u hu₀ (harmonic_rat_different_cover E)
    ξ s axis ha₀ η₁ m μ hm₁ hμ Q spec support h₀ hh₀ ind principal model bern dim
    products G input reverse spherical strong

end QuadraticTwists.Hilbert.Hecke
"""
x=x.replace('atTop):= by','atTop) := by')
print(x,end='')
PYTHON
shasum -a 256 "$scratch/RationalJointCheck.lean"
lean "$scratch/RationalJointCheck.lean"
```

Checked source SHA-256 `14a60eeeb7bef9a7c4232b04517dfb1499ef4f94b712b38fd89fd7fa0a57d3d8`
