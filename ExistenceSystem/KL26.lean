module

public import Mathlib
public import ExistenceSystem.KL24
public import ExistenceSystem.KL9

/-!
# KL26. The reduced random walk

At a fixed time, three centered components with the specified variances give total
variance `6 Γ kB T t / vol` under pairwise independence.

* `IsReducedMeanWalk` assumes the moments and independence. `unbiased_random_walk`
  computes the mean of the sum and the sum of variances. `total_walk_variance` relates them
  to the variance of the sum.
* `selector_zero_bits` uses equality of two measures. `forgetting_rate_vanishes`
  takes the volume limit at fixed time. `thermodynamic_limit_conservation` uses KL9
  with a deterministic derivative formula and zero flux.
* `omDensity_eq_zero_iff` and `omDensity_minimiser` characterize the pointwise minimum
  for positive mobility. `zero_noise_minimiser_is_gradient_flow` specializes to KL24.

There is no construction of Brownian motion, a stationary law or a path measure.

All mathematics: Kari A Light.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace ExistenceSystem.KL26

/-! ## §1. The unbiased random walk and its displayed variance (Note L941–L946)

Each component has prescribed variance `walkIntensity · t`. Summing the three
variances gives `displacedVariance`. -/

/-- Note L941, the per-component variance rate of the fluctuation–dissipation relation
`⟨ξ_l ξ_m⟩ = 2Γ_⊥ k_BT δ_lm δδδ`: each of the three mean components acquires variance
`2Γ_⊥ k_BT/|Ω|` per unit time. -/
noncomputable def walkIntensity (Γ kB T vol : ℝ) : ℝ := 2 * Γ * kB * T / vol

/-- Note L944, the displayed mean-square displacement rate: `⟨|Δw̄(t)|²⟩ = 6Γ_⊥ k_BT/|Ω| · t`
— the sum of the three components' variances (the factor `6 = 3 · 2`). -/
noncomputable def displacedVariance (Γ kB T vol t : ℝ) : ℝ := 6 * Γ * kB * T / vol * t

/-- Assumptions on three real random variables at a single time `t` (Note L941–L946).
Each is square integrable with mean zero and variance `walkIntensity Γ kB T vol * t`.
The variables are pairwise independent. No relation between different times is imposed. -/
structure IsReducedMeanWalk {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (X : Fin 3 → Ω → ℝ) (Γ kB T vol t : ℝ) : Prop where
  /-- Each mean component is square-integrable. -/
  memLp : ∀ i, MemLp (X i) 2 μ
  /-- The three mean components are pairwise independent (the diagonal `δ_lm` correlator). -/
  indep : ∀ i j, i ≠ j → IndepFun (X i) (X j) μ
  /-- Note L944, "**unbiased**": each component has zero mean — the walk has no drift. -/
  mean_zero : ∀ i, ∫ ω, X i ω ∂μ = 0
  /-- Note L941: each component has variance `2Γ_⊥ k_BT/|Ω| · t`. -/
  var_eq : ∀ i, variance (X i) μ = walkIntensity Γ kB T vol * t

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
  (X : Fin 3 → Ω → ℝ) (Γ kB T vol t : ℝ)

/-- "it performs an unbiased random walk" (Note L944). Here unbiased means
that the sum has mean zero, since each component has mean zero. -/
theorem walk_unbiased [IsProbabilityMeasure μ]
    (hw : IsReducedMeanWalk μ X Γ kB T vol t) :
    ∫ ω, (∑ i, X i ω) ∂μ = 0 := by
  rw [integral_finsetSum Finset.univ
    (fun i _ => (hw.memLp i).integrable (by norm_num))]
  simp [hw.mean_zero]

/-- **Note L944, the displayed `⟨|Δw̄(t)|²⟩ = 6Γ_⊥ k_BT/|Ω| · t`.** For an unbiased
(zero-mean) walk the mean-square displacement is the sum of the three component variances; each is
`walkIntensity · t = 2Γ_⊥ k_BT/|Ω| · t` (`var_eq`), so the total is
`3 · 2Γ_⊥ k_BT/|Ω| · t = 6Γ_⊥ k_BT/|Ω| · t` — exactly her displayed rate (`6 = 3 · 2`). -/
theorem mean_square_displacement
    (hw : IsReducedMeanWalk μ X Γ kB T vol t) :
    (∑ i, variance (X i) μ) = displacedVariance Γ kB T vol t := by
  have h : (∑ i : Fin 3, variance (X i) μ) = ∑ _i : Fin 3, walkIntensity Γ kB T vol * t :=
    Finset.sum_congr rfl (fun i _ => hw.var_eq i)
  rw [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp only [walkIntensity, displacedVariance, nsmul_eq_mul]
  ring

/-- By pairwise independence the variance of the sum equals the sum of the
three component variances in `mean_square_displacement` (Note L944). -/
theorem total_walk_variance [IsProbabilityMeasure μ]
    (hw : IsReducedMeanWalk μ X Γ kB T vol t) :
    variance (∑ i, X i) μ = displacedVariance Γ kB T vol t := by
  have hpair : Set.Pairwise (↑(Finset.univ : Finset (Fin 3)))
      (fun i j => IndepFun (X i) (X j) μ) :=
    fun i _ j _ hij => hw.indep i j hij
  rw [IndepFun.variance_sum (fun i _ => hw.memLp i) hpair]
  exact mean_square_displacement μ X Γ kB T vol t hw

/-- Under `IsReducedMeanWalk`, the sum of the displacements has expectation
zero and the three variances add to `6 Γ kB T t / vol` (Note L944). -/
theorem unbiased_random_walk [IsProbabilityMeasure μ]
    (hw : IsReducedMeanWalk μ X Γ kB T vol t) :
    (∫ ω, (∑ i, X i ω) ∂μ = 0) ∧
      ((∑ i, variance (X i) μ) = displacedVariance Γ kB T vol t) :=
  ⟨walk_unbiased μ X Γ kB T vol t hw, mean_square_displacement μ X Γ kB T vol t hw⟩

/-! ## §2. Relative entropy of equal measures (Note L947) -/

section HaarSelector

variable {T : Type*} {mT : MeasurableSpace T} (stat haar : Measure T)

/-- "As a selector it carries exactly zero bits." (Note L947)
If `stat = haar` and `haar` is σ-finite, their Kullback–Leibler divergence vanishes.
Both are arbitrary measures. The name `haar` suggests the intended application,
but there is no group structure, invariance or uniqueness hypothesis. -/
theorem selector_zero_bits [SigmaFinite haar] (hstat : stat = haar) :
    InformationTheory.klDiv stat haar = 0 := by
  rw [hstat]
  exact InformationTheory.klDiv_self haar

end HaarSelector

/-! ## §3. Consequence 2 — the forgetting rate vanishes with system size (Note L948)

"The drift is ∝ 1/|Ω|. In the thermodynamic limit w̄ is strictly conserved." The variance rate
`displacedVariance = 6Γ_⊥ k_BT/|Ω| · t` tends to `0` as `|Ω| → ∞`. -/

/-- For fixed `t`, the variance formula tends to zero as the volume tends
to infinity (Note L948). -/
theorem forgetting_rate_vanishes (Γ kB T t : ℝ) :
    Tendsto (fun vol : ℝ => displacedVariance Γ kB T vol t) atTop (𝓝 0) := by
  have hrw : (fun vol : ℝ => displacedVariance Γ kB T vol t)
      = fun vol : ℝ => (6 * Γ * kB * T * t) / vol := by
    funext vol; simp only [displacedVariance]; ring
  rw [hrw]
  exact tendsto_const_nhds.div_atTop tendsto_id

/-- "In the thermodynamic limit w̄ is strictly conserved" (Note L948).
This is KL9's deterministic conservation law under the mean derivative and zero
flux hypotheses. The preceding variance limit does not supply these hypotheses. -/
theorem thermodynamic_limit_conservation (mean : ℝ → ℝ) (Γ : ℝ) (fluxInt : ℝ → ℝ)
    (hmean_rate : ∀ t, HasDerivAt mean (Γ * fluxInt t) t) (hflux : ∀ t, fluxInt t = 0) :
    ∀ t₁ t₂, mean t₁ = mean t₂ :=
  ExistenceSystem.KL9.mean_conserved mean Γ fluxInt hmean_rate hflux

/-! ## §4. Pointwise Onsager–Machlup density (Note L949)

The Note refers to a "most probable path" using Onsager–Machlup [34].
The statements below minimize the density over velocities for a given gradient. -/

section OnsagerMachlup

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Note L949, the Onsager–Machlup dissipation density `(4Γ_⊥)⁻¹|ẇ + Γ_⊥ δJ/δw|²`. Here `wdot` is
`ẇ` and `g` is the functional gradient `δJ/δw`; the time–space integral of this density is her action. -/
noncomputable def omDensity (Γ : ℝ) (wdot g : F) : ℝ := (4 * Γ)⁻¹ * ‖wdot + Γ • g‖ ^ 2

/-- Positive mobility makes the dissipation density nonnegative (Note L949). -/
theorem omDensity_nonneg {Γ : ℝ} (hΓ : 0 < Γ) (wdot g : F) : 0 ≤ omDensity Γ wdot g := by
  unfold omDensity
  have h4 : (0 : ℝ) ≤ (4 * Γ)⁻¹ := by positivity
  positivity

/-- For positive mobility the dissipation density vanishes precisely at
the gradient-flow velocity `−Γ • g` (Note L949). -/
theorem omDensity_eq_zero_iff {Γ : ℝ} (hΓ : 0 < Γ) (wdot g : F) :
    omDensity Γ wdot g = 0 ↔ wdot = -(Γ • g) := by
  unfold omDensity
  have h4 : (4 * Γ)⁻¹ ≠ 0 := by
    have : (4 : ℝ) * Γ ≠ 0 := by positivity
    exact inv_ne_zero this
  rw [mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h h4
    · have hz : ‖wdot + Γ • g‖ = 0 := by
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
        exact this
      have : wdot + Γ • g = 0 := norm_eq_zero.mp hz
      exact eq_neg_of_add_eq_zero_left this
  · intro h
    right
    rw [h]
    simp

/-- For positive mobility the velocity `−Γ • g` minimizes the dissipation
density for the given gradient `g` (Note L949). -/
theorem omDensity_minimiser {Γ : ℝ} (hΓ : 0 < Γ) (g : F) (wdot : F) :
    omDensity Γ (-(Γ • g)) g ≤ omDensity Γ wdot g := by
  have h0 : omDensity Γ (-(Γ • g)) g = 0 := (omDensity_eq_zero_iff hΓ _ g).mpr rfl
  rw [h0]
  exact omDensity_nonneg hΓ wdot g

open ExistenceSystem.KL24 ExistenceSystem.EulerLagrange in
/-- In KL24's one-variable formula the dissipation density vanishes exactly
when the velocity equals `Γ` times the stress derivative (Note L949). -/
theorem zero_noise_minimiser_is_gradient_flow {N : ℕ} (a : Fin N → ℂ)
    (c : Fin N → Σ M : ℕ, Fin M → (Fin 6 → ℤ)) (hadm : ∀ j, (∑ m, (c j).2 m) = 0)
    {Γ : ℝ} (hΓ : 0 < Γ) (stress : ℝ → ℝ) (x : ℝ) (wdot : ℝ) :
    omDensity Γ wdot (EulerLagrange.el (deriv (landauScalar a c)) stress x) = 0
      ↔ wdot = Γ * deriv stress x := by
  rw [omDensity_eq_zero_iff hΓ, gradient_only_divergence a c hadm stress x]
  rw [smul_eq_mul, mul_neg, neg_neg]

end OnsagerMachlup

end ExistenceSystem.KL26

end
