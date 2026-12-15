# Classical recovery snapshot 2 • 15 December 2026, Chicago

Unverified work in progress. Keep these files outside the Lean source tree until individually checked. Compare with main first. Source manuscript SHA-256 0df8d62c4ac05a088b90b023aab2f1190eb265af470ef0161aa775663ab456d9. Use Lean 4.19.0 and pinned Mathlib. Restore only missing modules from recovery/unchecked, run lake build QuadraticTwists.Module for each dependency in order, regenerate via python3 tools/index.py, bash check.sh --record and python3 tools/coverage.py, then refresh SHA256SUMS.

ListCharacters and ListTransfer recover the interrupted §20.1 work. Growing modules implement list estimates and transfer. SmallProduct and VariableList target §20.3. Resonator covers §§20.4–5. DiffTrace and SimpleZero cover §21. ClassicalFour covers §4. No Hilbert work. No changes on this branch imply a result is complete.
