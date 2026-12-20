module

public import Mathlib
public import ExistenceSystem.Lucas

/-!
# KL18. Conjugate powers and the residual

At every coil `k`, the real numbers `φ^(3k)` and `(1 − φ)^(3k)` add to the Lucas number
`L_(3k)` and multiply to `(−1)^k`.

* `fold_coil`, `norm_pair` and `norm_pair_abs` give the sum, signed product and absolute product.
* `face_par_irrational` and `face_perp_irrational` show that neither face is rational for `k ≥ 1`.
* `residual_pos` gives positivity at each finite coil for `r₀ > 0`.
  `residual_tendsto_zero` gives the limit for any real initial value.
* `piswap_trace` gives the trace identity of KL15 for every shift.

The statements quantify over coil indices. There is no separate notion of a distinguished coil.

All mathematics: Kari A Light.
-/

@[expose] public section

open Real
open scoped goldenRatio

namespace ExistenceSystem.KL18

/-! ## 0. Lucas numbers

Note L1061/L1261 names "the Lucas numbers [Lucas 1878]"; reference [68] (L1407): "The identity
`φⁿ + σ(φ)ⁿ = Lₙ`". The sequence `ExistenceSystem.Lucas.lucas` starts at 2 and 1 and
satisfies `Lₙ₊₂ = Lₙ₊₁ + Lₙ`. -/
abbrev lucas : ℕ → ℤ := Lucas.lucas

@[simp] theorem lucas_zero : lucas 0 = 2 := rfl
@[simp] theorem lucas_one : lucas 1 = 1 := rfl
theorem lucas_add_two (n : ℕ) : lucas (n + 2) = lucas (n + 1) + lucas n := rfl

/-! ## 1. The fold of the two conjugate faces is a Lucas number

Note L1061: "The fold of the two conjugate faces is an exact whole number,
$$\varphi^{n}+\sigma(\varphi)^{n}=L_{n},$$ the Lucas numbers [Lucas 1878]."
Here `σ(φ) = ψ = Real.goldenConj` (`Real.one_sub_goldenConj`: `1 - φ = ψ`). -/

/-- `σ(φ) = 1 - φ`, i.e. Mathlib's `ψ` is `1 - φ` (Note Taxonomy L214: `σ(φ) = 1 - φ`). -/
theorem goldenConj_eq_one_sub : ψ = 1 - φ := (one_sub_goldenConj).symm

/-- Note L1061 / B.5 L1261: `φⁿ + σ(φ)ⁿ = Lₙ` for every `n`. -/
theorem goldenRatio_pow_add_goldenConj_pow (n : ℕ) :
    φ ^ n + ψ ^ n = (lucas n : ℝ) :=
  Lucas.goldenRatio_pow_add_goldenConj_pow n

/-! ## 2. The Pisot mechanism

Note L1062: "The mechanism is that `φ` is a Pisot number: its conjugate is negative and shrinking,
so the alternating powers vanish and carry the sum onto an integer [Pisot 1938]." (B.5 L1263 repeats
it.) The proof uses `σ(φ) < 0` and `|σ(φ)| < 1`. -/

/-- "its conjugate is negative" — `σ(φ) < 0` (Mathlib `Real.goldenConj_neg`). -/
theorem conj_neg : ψ < 0 := goldenConj_neg

/-- "and shrinking" — `|σ(φ)| < 1`. -/
theorem conj_abs_lt_one : |ψ| < 1 :=
  abs_lt.2 ⟨neg_one_lt_goldenConj, lt_trans goldenConj_neg one_pos⟩

/-- "the alternating powers vanish": `σ(φ)ⁿ → 0`. This is the exact content of the Pisot mechanism
that "carr[ies] the sum onto an integer" — the fold is `Lₙ` exactly for every `n`
(`goldenRatio_pow_add_goldenConj_pow`), while the free face `σ(φ)ⁿ` tends to `0`. -/
theorem goldenConj_pow_tendsto_zero :
    Filter.Tendsto (fun n : ℕ => ψ ^ n) Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_abs_lt_one conj_abs_lt_one

/-! ## 3. The coil faces, the fold at every coil, and the base case

Note B.5 L1263: "the coil-`k` face is `φ^{±3k}` … it must be stated as the every-third"; so the fold
at coil `k` is `L_{3k}`. Note L1062: "At coil 0 both faces equal 1 and the fold is 2, which is `L₀`;
the identity holds there as the base case." -/

/-- "The landing is general: the fold is exact at every coil" (L1070): the fold of the coil-`k`
faces `φ^{3k}` and `σ(φ)^{3k}` is the whole number `L_{3k}`. -/
theorem fold_coil (k : ℕ) : φ ^ (3 * k) + ψ ^ (3 * k) = (lucas (3 * k) : ℝ) :=
  goldenRatio_pow_add_goldenConj_pow (3 * k)

/-- Note L1062: "At coil 0 both faces equal 1 and the fold is 2, which is `L₀`." -/
theorem fold_coil_zero : φ ^ (3 * 0) + ψ ^ (3 * 0) = 2 := by norm_num

/-! ## 4. For every `k ≥ 1` neither face alone is a whole number

Note L1062: "For every `k ≥ 1` neither face alone is a whole number." Formalised as irrationality
(stronger than "not a whole number"), via `φ^{m+1} = φ·F_{m+1} + F_m` and the irrationality of
`φ`, `ψ`. -/

theorem goldenRatio_pow_succ_irrational (m : ℕ) : Irrational (φ ^ (m + 1)) := by
  rw [← goldenRatio_mul_fib_succ_add_fib m]
  exact (goldenRatio_irrational.mul_natCast (by simp)).add_natCast _

theorem goldenConj_pow_succ_irrational (m : ℕ) : Irrational (ψ ^ (m + 1)) := by
  rw [← goldenConj_mul_fib_succ_add_fib m]
  exact (goldenConj_irrational.mul_natCast (by simp)).add_natCast _

/-- The parallel face `φ^{3k}` is irrational for `k ≥ 1`. -/
theorem face_par_irrational (k : ℕ) (hk : 1 ≤ k) : Irrational (φ ^ (3 * k)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show 3 * k ≠ 0 by omega)
  rw [hm]; exact goldenRatio_pow_succ_irrational m

/-- The perpendicular face `σ(φ)^{3k}` is irrational for `k ≥ 1`. -/
theorem face_perp_irrational (k : ℕ) (hk : 1 ≤ k) : Irrational (ψ ^ (3 * k)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show 3 * k ≠ 0 by omega)
  rw [hm]; exact goldenConj_pow_succ_irrational m

/-! ## 5. The norm of the pair

Note L1064: "The norm of the pair is exactly 1 at every coil (Appendix B.3, product column)."
B.3 L1251 / B.6 L1267: `N(π∥·π⊥) = (-1)ᵏ` once signs are restored. Engine: `N(φ) = φ·ψ = -1`
(Mathlib `Real.goldenRatio_mul_goldenConj`), so `N(φ^{3k}) = (φψ)^{3k} = (-1)^{3k} = (-1)ᵏ`. -/

/-- `N(φ^{3k}) = φ^{3k}·σ(φ)^{3k} = (-1)ᵏ` (the signed reading, B.3/B.6). -/
theorem norm_pair (k : ℕ) : φ ^ (3 * k) * ψ ^ (3 * k) = (-1) ^ k := by
  rw [← mul_pow, goldenRatio_mul_goldenConj, pow_mul]; norm_num

/-- "The norm of the pair is exactly 1 at every coil" — the absolute-value reading, `|N| = 1`. -/
theorem norm_pair_abs (k : ℕ) : |φ ^ (3 * k) * ψ ^ (3 * k)| = 1 := by
  rw [norm_pair]; simp [abs_pow]

/-! ## 6. "None is arrived at": the residual is strictly positive at every finite coil (KL13)

Note L1058 (headline), L1060, L1070. KL18(a) cites KL13: "At every finite coil the residual is
strictly positive, so no configuration is bound." The coil law is KL12/§7.0 L981, B.4 L1253:
`r₀ > 0`, `r_{k+1} = φ⁻³·r_k`. The limit at zero is proved separately by `residual_tendsto_zero`. -/

/-- The near-touch residual (Note §7.0 L981, B.4 L1253), `r_{k+1} = φ⁻³·r_k`. -/
noncomputable def residual (r₀ : ℝ) : ℕ → ℝ
  | 0 => r₀
  | (k + 1) => (φ ^ 3)⁻¹ * residual r₀ k

/-- Note L997 (KL13): "`r₀ > 0` and `φ⁻³ > 0`, so `r_k > 0` for every finite coil `k`." -/
theorem residual_pos (r₀ : ℝ) (hr : 0 < r₀) (k : ℕ) : 0 < residual r₀ k := by
  induction k with
  | zero => exact hr
  | succ k ih =>
    have : 0 < (φ ^ 3)⁻¹ := by positivity
    exact mul_pos this ih

/-- Note §7.0 L983: "*The residuals converge to `0`*." The ratio `φ⁻³ ∈ (0,1)`, so `r_k → 0`. -/
theorem residual_tendsto_zero (r₀ : ℝ) :
    Filter.Tendsto (residual r₀) Filter.atTop (nhds 0) := by
  have hclosed : ∀ k, residual r₀ k = (φ ^ 3)⁻¹ ^ k * r₀ := by
    intro k
    induction k with
    | zero => simp [residual]
    | succ k ih => rw [residual, ih, pow_succ]; ring
  have hlt : (φ ^ 3)⁻¹ < 1 := by
    rw [inv_lt_one₀ (by positivity)]
    calc (1 : ℝ) < φ := one_lt_goldenRatio
      _ = φ ^ 1 := (pow_one φ).symm
      _ ≤ φ ^ 3 := pow_le_pow_right₀ one_lt_goldenRatio.le (by norm_num)
  have hpos : 0 ≤ (φ ^ 3)⁻¹ := by positivity
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one hpos hlt).mul_const r₀
  simp only [zero_mul] at this
  exact this.congr (fun k => (hclosed k).symm)

/-! ## 7. Part (b): the operator's determinate reading returns `m` at every coil (KL15, §7.3)

Note L1066: "**(b)** The operator's determinate reading returns `m` at every coil (KL15, §7.3)."
§7.3 L1019/L1040: with `A = mφ`, `B = m·σ(φ) = m(1-φ)`, the fired pair is `(A-δ, B+δ)` and the
trace `A'+B' = m` "as an algebraic identity, for every `δ`". See `KL15.piSwap_eq_m` for the same identity. -/

/-- Note §7.3 L1040: `π_swap(m·φ) = A' + B' = m`, "as an algebraic identity, for every `δ`",
with `A = mφ`, `B = m(1-φ)`, `A' = A - δ`, `B' = B + δ`. -/
theorem piswap_trace (m δ : ℝ) : (m * φ - δ) + (m * (1 - φ) + δ) = m := by ring

end ExistenceSystem.KL18

end
