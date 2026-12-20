module

public import ExistenceSystem.TheThing.Integers
import Mathlib.Tactic.IntervalCases

/-!
# Units and small norms in `ℤ[√−5]`

The norm form `a² + 5b²` takes only square values below 5. This determines
the units and excludes elements of norm 2 or 3.

All mathematics: Kari A Light.
-/

@[expose] public section

noncomputable section

open scoped NumberField nonZeroDivisors

open NumberField Ideal

namespace ExistenceSystem.TheThing

/-! ## Units -/

/-- A value of the norm form below 5 requires `b = 0`. -/
private lemma eq_zero_of_normForm_lt_five {a b n : ℤ} (h : a ^ 2 + 5 * b ^ 2 = n)
    (hn : n < 5) : b = 0 := by
  by_contra hb
  have hsq : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have hone : 1 ≤ b ^ 2 := by omega
  nlinarith [sq_nonneg a]

/-- At norm 1, the coefficient of `δ` vanishes and the constant coefficient is `±1`. -/
lemma eq_one_or_neg_one_of_norm_eq_one {x : 𝓞 K} (h1 : Algebra.norm ℤ x = 1) :
    x = 1 ∨ x = -1 := by
  have hx' : x = pairO (intA x) (intB x) := coe_eq_pair x
  rw [hx', intNorm_pair] at h1
  have hb : intB x = 0 := eq_zero_of_normForm_lt_five h1 (by decide)
  have ha : intA x = 1 ∨ intA x = -1 := by
    have : (intA x) ^ 2 = 1 := by simpa [hb] using h1
    exact sq_eq_one_iff.mp this
  rcases ha with ha | ha
  · left
    rw [hx', ha, hb]
    apply RingOfIntegers.ext
    rw [coe_pairO, map_one, map_zero, zero_mul, add_zero]
    exact (map_one (algebraMap (𝓞 K) K)).symm
  · right
    rw [hx', ha, hb]
    apply RingOfIntegers.ext
    rw [coe_pairO, map_neg, map_one, map_zero, zero_mul, add_zero]
    exact (map_neg (algebraMap (𝓞 K) K) 1).symm

/-- The units of `𝓞 K` are precisely `±1`. Every unit has nonnegative integral norm
which is itself a unit, so its norm must be 1. -/
theorem isUnit_iff (x : 𝓞 K) : IsUnit x ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro hx
    have hunit : IsUnit (Algebra.norm ℤ x) := hx.map (Algebra.norm ℤ)
    have hpm : Algebra.norm ℤ x = 1 ∨ Algebra.norm ℤ x = -1 :=
      (Int.isUnit_iff.mp hunit)
    have hpos : 0 ≤ Algebra.norm ℤ x := norm_nonneg x
    have h1 : Algebra.norm ℤ x = 1 := by
      rcases hpm with h | h
      · exact h
      · linarith
    exact eq_one_or_neg_one_of_norm_eq_one h1
  · intro h
    rcases h with rfl | rfl
    · exact isUnit_one
    · exact isUnit_one.neg

lemma isUnit_of_norm_eq_one {x : 𝓞 K} (h1 : Algebra.norm ℤ x = 1) : IsUnit x :=
  (isUnit_iff x).mpr (eq_one_or_neg_one_of_norm_eq_one h1)

/-- If both coordinates are nonzero, conjugation cannot multiply `x` by either unit. -/
lemma not_associated_conjO {x : 𝓞 K} (ha : intA x ≠ 0) (hb : intB x ≠ 0) :
    ¬ Associated x (conjO x) := by
  rintro ⟨u, hu⟩
  rcases (isUnit_iff (u : 𝓞 K)).mp u.isUnit with h | h
  · have heq : x = conjO x := by simpa [h] using hu
    have := congrArg intB heq
    rw [intB_conjO] at this
    omega
  · have heq : -x = conjO x := by simpa [h] using hu
    have := congrArg intA heq
    rw [intA_neg, intA_conjO] at this
    omega

/-! ## The norm form misses 2 and 3 -/

/-- Between 1 and 5 the only possible norm is 4, the next square after 1. -/
private lemma normForm_not_between_one_and_four {a b n : ℤ} (h₁ : 1 < n) (h₄ : n < 4) :
    a ^ 2 + 5 * b ^ 2 ≠ n := by
  intro h
  have hb : b = 0 := eq_zero_of_normForm_lt_five h (by omega)
  simp only [hb, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at h
  rcases le_or_gt a (-2) with ha | ha
  · nlinarith
  rcases le_or_gt 2 a with ha' | ha'
  · nlinarith
  interval_cases a <;> norm_num at h <;> omega

/-- No element of `𝓞 K` has norm 2. -/
theorem no_norm_two (a b : ℤ) : a ^ 2 + 5 * b ^ 2 ≠ 2 :=
  normForm_not_between_one_and_four (by decide) (by decide)

/-- No element of `𝓞 K` has norm 3. -/
theorem no_norm_three (a b : ℤ) : a ^ 2 + 5 * b ^ 2 ≠ 3 :=
  normForm_not_between_one_and_four (by decide) (by decide)

end ExistenceSystem.TheThing
