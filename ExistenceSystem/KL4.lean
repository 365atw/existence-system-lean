module

public import Mathlib
public import ExistenceSystem.KL20
public import ExistenceSystem.KL6

/-!
# KL4. Irrationality and quadratic lifts

A real number admits no nontrivial integer relation with 1 exactly when it is irrational,
but this need not give a pair of conjugate quadratic roots.

* `neverCloses_iff_irrational` proves the equivalence.
* `AdmitsLift` asks for two distinct real roots of a common monic integer quadratic.
  `discriminator` gives a Liouville number with no such lift.
  `goldenRatio_neverCloses_and_admitsLift` shows that φ has both properties.
* `never_closing_and_zero_cost` combines the star's integer independence (KL20) with
  invariance under uniform perpendicular shifts (KL6) for a term with index sum zero.

The crystallographic restriction and Hurwitz's approximation theorem are outside this result.

All mathematics: Kari A Light.
-/

@[expose] public section

open Real Polynomial

open scoped goldenRatio

namespace ExistenceSystem.KL4

open ExistenceSystem.Icosahedral ExistenceSystem.Quadratic

/-! ## Arithmetic fact 1: the never-closing is irrationality (Note L689, L691)

"*Irrationality* supplies the **injectivity** … the ratio lands on no whole number" (L689, L691). A
real winding `x` **never closes** when it admits no nontrivial integer relation `a + b x = 0`. -/

/-- Note L691: "the ratio still lands on no whole number." A real winding `x` **never closes** if the
only integer relation `a + b x = 0` it satisfies is the trivial one. -/
def NeverCloses (x : ℝ) : Prop := ∀ a b : ℤ, (a : ℝ) + b * x = 0 → a = 0 ∧ b = 0

/-- **Note L691: "Never-closing is shared by *every* irrational."** A winding never closes iff it is
irrational — the single arithmetic fact behind *irrational-never-lands*. -/
theorem neverCloses_iff_irrational (x : ℝ) : NeverCloses x ↔ Irrational x := by
  constructor
  · intro h hmem
    obtain ⟨q, hq⟩ := hmem
    have hxval : ((q.den : ℤ) : ℝ) * x = ((q.num : ℤ) : ℝ) := by
      rw [← hq, Rat.cast_def]
      have hdR : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_ne_zero q)
      push_cast
      field_simp
    have hrel : ((-q.num : ℤ) : ℝ) + ((q.den : ℤ) : ℝ) * x = 0 := by
      rw [hxval]; push_cast; ring
    have hb0 := (h (-q.num) (q.den : ℤ) hrel).2
    exact (Rat.den_ne_zero q) (by exact_mod_cast hb0)
  · intro hirr a b hab
    rcases eq_or_ne b 0 with hb | hb
    · subst hb
      simp only [Int.cast_zero, zero_mul, add_zero] at hab
      exact ⟨by exact_mod_cast hab, rfl⟩
    · exfalso
      have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
      apply hirr
      refine ⟨(-a : ℚ) / (b : ℚ), ?_⟩
      push_cast
      rw [div_eq_iff hbR]
      linear_combination -hab

/-- The golden ratio never closes (it is irrational). The never-closing at the discriminator value. -/
theorem goldenRatio_neverCloses : NeverCloses φ :=
  (neverCloses_iff_irrational φ).mpr goldenRatio_irrational

/-! ## The concrete face: 2cos(2π/5) = 1/φ, irrational (Note L683) -/

/-- **Note L683: "2cos(2π/5)=1/φ".** The five-fold cosine equals the inverse golden ratio — the same
value whose irrationality is "*the same* statement" as the star admitting no integer relation. -/
theorem two_cos_eq_inv_goldenRatio : 2 * Real.cos (2 * π / 5) = φ⁻¹ := by
  have hinv : φ⁻¹ = φ - 1 := by rw [inv_goldenRatio, ← one_sub_goldenConj]; ring
  rw [hinv, show (2 * π / 5 : ℝ) = 2 * (π / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hgold : φ = (1 + Real.sqrt 5) / 2 := rfl
  rw [hgold]
  linear_combination (1 / 4 : ℝ) * h5

/-- **Note L683, the irrationality.** `2cos(2π/5)` is irrational: *irrational-never-lands* at the
geometric value. -/
theorem irrational_two_cos_two_pi_div_five : Irrational (2 * Real.cos (2 * π / 5)) := by
  rw [two_cos_eq_inv_goldenRatio, inv_goldenRatio]
  exact goldenConj_irrational.neg

/-- **Note L683, as never-closing.** The five-fold cosine never lands on a whole number. -/
theorem two_cos_neverCloses : NeverCloses (2 * Real.cos (2 * π / 5)) :=
  (neverCloses_iff_irrational _).mpr irrational_two_cos_two_pi_div_five

/-! ## Arithmetic fact 2: the lift needs a Galois conjugate (Note L689, L691)

"*Quadratic algebraicity* supplies the **space** … the Galois conjugate σ(φ)=1−φ is exactly what
produces Q_i^⊥, hence E_⊥, hence the lift to ℤ⁶" (L689). "The Ascent is the property of being
algebraic of degree two" (L691). The definition below
asks for distinct roots without imposing irreducibility. -/

/-- The lift in the Note (L689, L691) requires a second real root `y ≠ x` of
the same monic integer quadratic `t² = b t + c`. Reducible quadratics are allowed.
For the golden ratio the second root is its Galois conjugate. -/
def AdmitsLift (x : ℝ) : Prop :=
  ∃ (b c : ℤ) (y : ℝ), y ≠ x ∧ x ^ 2 = (b : ℝ) * x + (c : ℝ) ∧ y ^ 2 = (b : ℝ) * y + (c : ℝ)

/-- **Note L689: "σ(φ)=1−φ".** The golden ratio admits the lift: `φ` and its Galois conjugate
`ψ = 1 − φ` are the two roots of the monic integer quadratic `t² = t + 1`. -/
theorem goldenRatio_admitsLift : AdmitsLift φ := by
  refine ⟨1, 1, ψ, (goldenConj_neg.trans goldenRatio_pos).ne, ?_, ?_⟩
  · push_cast; rw [goldenRatio_sq]; ring
  · push_cast; rw [goldenConj_sq]; ring

/-- **Note L691: "The lift dies. There is no Galois conjugate."** A transcendental winding admits no
lift: it is a root of no integer quadratic at all, so it has no conjugate. -/
theorem not_admitsLift_of_transcendental {x : ℝ} (hx : Transcendental ℤ x) : ¬ AdmitsLift x := by
  rintro ⟨b, c, _, -, hx2, -⟩
  apply hx
  refine ⟨X ^ 2 - (C b * X + C c), ?_, ?_⟩
  · exact (monic_X_pow_sub (lt_of_le_of_lt degree_linear_le (by decide))).ne_zero
  · have hae : (aeval x) (X ^ 2 - (C b * X + C c)) = x ^ 2 - ((b : ℝ) * x + (c : ℝ)) := by
      simp only [map_sub, map_add, map_mul, map_pow, aeval_X, map_intCast, eq_intCast]
    rw [hae, hx2]; ring

/-! ## The discriminator (Note L691) -/

/-- **Note L691, "The discriminator."** A transcendental winding `never-closes` (shared by *every*
irrational) yet admits **no lift** (the Ascent needs algebraic degree two): replacing φ by a
transcendental winding keeps the never-closing but kills the lift. A Liouville number witnesses it. -/
theorem discriminator : ∃ x : ℝ, NeverCloses x ∧ ¬ AdmitsLift x := by
  have hL : Liouville (liouvilleNumber 2) := liouville_liouvilleNumber (le_refl 2)
  exact ⟨liouvilleNumber 2,
    (neverCloses_iff_irrational _).mpr hL.irrational,
    not_admitsLift_of_transcendental hL.transcendental⟩

/-- **Note L689–L691, at the discriminator value.** The golden ratio sits on *both* sides: it never
closes (irrational) **and** admits the lift (quadratic integer). That both halves hold at φ is why
the never-closing and the zero cost are one theorem at φ. -/
theorem goldenRatio_neverCloses_and_admitsLift : NeverCloses φ ∧ AdmitsLift φ :=
  ⟨goldenRatio_neverCloses, goldenRatio_admitsLift⟩

/-! ## Integer independence and shift invariance (Note L685) -/

/-- "The never-closing and the zero cost are one theorem." (Note L685)
The first conjunct is the injectivity result of KL20. The second uses the zero index sum
to show that the given term stays constant under every perpendicular shift (KL6). -/
theorem never_closing_and_zero_cost {M : ℕ} (c : Fin M → (Fin 6 → ℤ)) (h : ∑ m, c m = 0) (A : ℂ) :
    (∀ n : Fin 6 → ℤ, piParallel (fun i => (n i : ℝ)) = 0 → n = 0)
      ∧ (∀ w₀, KL6.phasonTerm c A w₀ = A) :=
  ⟨fun n hn => KL20.no_integer_relation n hn, (KL6.no_pinning c h A).1⟩

end ExistenceSystem.KL4

end
