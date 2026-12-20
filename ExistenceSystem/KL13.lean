module

public import Mathlib

/-!
# KL13. Positivity at every finite coil

Starting from `r₀ > 0`, repeated multiplication by `φ⁻³` keeps the residual positive.

* `residual` defines the recurrence from §7.0 of the Note.
* `residual_pos` proves the assertion by induction with the initial and multiplier
  positivity hypotheses explicit.

KL12 applies this result to its scalar predicates. KL14 studies convergence.
KL18 uses the same recurrence in a separate definition.

All mathematics: Kari A Light.
-/

@[expose] public section

open Real
open scoped goldenRatio

namespace ExistenceSystem.KL13

/-- The near-touch residual of the coil law, taken as given: `r_0` given and
`r_{k+1} = φ^{-3} * r_k`. -/
noncomputable def residual (r₀ : ℝ) : ℕ → ℝ
  | 0 => r₀
  | (k + 1) => (φ ^ 3)⁻¹ * residual r₀ k

/-- Note line 110: "r_0 > 0 and phi^{-3} > 0 give r_k > 0 for every finite k; no configuration is bound at any finite coil."

The positivity is the statement proved. "no configuration is bound at any finite coil" is her
clause for KL12's *configuration*, whose type the Note does not give; that type is not encoded. -/
theorem residual_pos (r₀ : ℝ) (hr : 0 < r₀) (hφ : 0 < (φ ^ 3)⁻¹) (k : ℕ) :
    0 < residual r₀ k := by
  induction k with
  | zero => simpa [residual] using hr
  | succ k ih => simpa [residual] using mul_pos hφ ih

end ExistenceSystem.KL13

end
