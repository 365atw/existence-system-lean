module

public import Mathlib

/-!
# KL15. The trace identity

For every real `m` and shift `δ`, the pair `mφ − δ` and `m(1 − φ) + δ` has sum `m`.

* `piSwapTrace` defines the trace reading of §7.3 of the Note.
* `piSwap_eq_m` proves the identity by cancellation.

The theorem does not claim uniqueness among possible readings or assign physical units.

All mathematics: Kari A Light.
-/

@[expose] public section

open Real
open scoped goldenRatio

namespace ExistenceSystem.KL15

/-- The trace reading of `π_swap(m·φ)` supplied by §7.3 (Note L1040): `A' + B'`, with
`A = mφ`, `B = m(1-φ)`, `A' = A - δ`, `B' = B + δ`. -/
noncomputable def piSwapTrace (m δ : ℝ) : ℝ := (m * φ - δ) + (m * (1 - φ) + δ)

/-- Note line 114: "pi_swap(m . phi) = m as an algebraic identity at every coil (trace-only determinacy of section 7.3)." -/
theorem piSwap_eq_m (m δ : ℝ) : piSwapTrace m δ = m := by
  unfold piSwapTrace
  ring

end ExistenceSystem.KL15

end
