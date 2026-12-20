module

public import ExistenceSystem.KL13

/-!
# KL12. Free and bound residuals

A nonnegative residual is either positive (`free`) or zero (`bound`).

* `free_iff_not_bound_of_nonneg` proves the dichotomy.
* `residual_free` and `not_bound_residual` apply it at each finite index of
  `KL13.residual`, starting from `r₀ > 0`.

Both predicates concern a real number. The configuration mentioned in §7.1 of the Note
has no separate type here.

All mathematics: Kari A Light.
-/

@[expose] public section

open Real
open scoped goldenRatio

namespace ExistenceSystem.KL12

/-- Note line 108 (list form): "A configuration is **free** while the near-touch residual `r > 0` and
**bound** when `r = 0`."

Note lines 993–995 (body): "**Definition (KL12 — free and bound).** Let `r_k` be the near-touch
residual at coil `k`, with `r_0 > 0` and `r_{k+1} = φ^{-3} r_k` (the coil law; Appendix B). A
configuration is **free** while `r > 0` and **bound** when `r = 0`."

Here `free` tests the scalar residual directly. -/
def free (r : ℝ) : Prop := 0 < r

/-- A residual is bound when `r = 0` (Note L108, L993–L995). -/
def bound (r : ℝ) : Prop := r = 0

/-- On the ascent (`0 ≤ r`) the two halves of the definition are exclusive and exhaustive: a residual
is `free` exactly when it is not `bound`. This is the sense in which her "free while `r > 0`" and
"bound when `r = 0`" partition the non-negative residuals. -/
theorem free_iff_not_bound_of_nonneg {r : ℝ} (hr : 0 ≤ r) : free r ↔ ¬ bound r :=
  ⟨fun h => ne_of_gt h, fun h => lt_of_le_of_ne hr (Ne.symm h)⟩

/-- The coil residual is `free` at every finite coil. With `r_0 > 0` the near-touch residual stays
positive, by KL13's positivity (`ExistenceSystem.KL13.residual_pos`), read through `free`. -/
theorem residual_free (r₀ : ℝ) (hr : 0 < r₀) (k : ℕ) : free (KL13.residual r₀ k) :=
  KL13.residual_pos r₀ hr (by positivity) k

/-- Note line 110 and the Corollary at Note line 999: "No configuration is bound at any finite coil."
Read through KL12's predicates: with `r_0 > 0` the coil residual is `free`, hence not `bound`, at
every finite coil `k`. -/
theorem not_bound_residual (r₀ : ℝ) (hr : 0 < r₀) (k : ℕ) : ¬ bound (KL13.residual r₀ k) := by
  have h : free (KL13.residual r₀ k) := residual_free r₀ hr k
  exact (free_iff_not_bound_of_nonneg (le_of_lt h)).mp h

end ExistenceSystem.KL12

end
