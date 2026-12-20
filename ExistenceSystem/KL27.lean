module

public import ExistenceSystem.Quadratic
public import ExistenceSystem.KL18

/-!
# KL27. The Exact and Free Theorem

Conjugation on ℚ(√5) splits the field into the rational scalars and the trace-zero line.

* `fold_eq_lucas` and `diff_eq_sqrt5_fib` give the sum and difference of the two real
  powers `φ^(3k)` and `(1 − φ)^(3k)` as `L_(3k)` and `√5 F_(3k)`.
* `traceForm_self_adjoint` gives self-adjointness for the trace form.
* `reflection_decomposition` splits a field element into its symmetric and antisymmetric
  parts. `fixed_iff_scalar` and `antifixed_iff_trace_zero` identify the two eigenspaces.

The first calculation is over ℝ. The reflection statements use `Quadratic.K` over ℚ.

All mathematics: Kari A Light.
-/

@[expose] public section

open Real
open scoped goldenRatio
open QuadraticAlgebra

namespace ExistenceSystem.KL27

/-! ## Part A — the two faces: a Lucas number added, a Fibonacci number subtracted

Note L138/L1048. The faces are `φ^{3k}` and `σ(φ)^{3k} = ψ^{3k}`. -/

/-- Note L1048: the fold of the two faces is "a whole number `L_{3k}`" — reuses KL18's Lucas identity. -/
theorem fold_eq_lucas (k : ℕ) : φ ^ (3 * k) + ψ ^ (3 * k) = (KL18.lucas (3 * k) : ℝ) :=
  KL18.fold_coil k

/-- Note L1048: the difference of the two faces is "`√5·F_{3k}`" (Binet; Mathlib `Real.coe_fib_eq`). -/
theorem diff_eq_sqrt5_fib (k : ℕ) :
    φ ^ (3 * k) - ψ ^ (3 * k) = √5 * (Nat.fib (3 * k) : ℝ) := by
  have h5 : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
  have hfib := Real.coe_fib_eq (3 * k)
  rw [eq_div_iff h5.ne'] at hfib
  rw [← hfib]; ring

/-! ## Part B — one reflection, two eigenspaces, `+1` and `-1`

Her field `ℚ(√5)` is `QuadraticAlgebra ℚ 1 1` (the algebra `ω² = 1 + ω`, so `ω = φ`); `σ = star`
(`star ω = 1 - ω = σ(φ)`); the trace form is `(x, y) ↦ trace (x·y)`. -/

/-- Her field `ℚ(√5)`, carried by `QuadraticAlgebra ℚ 1 1`. One `Fact` instance, in
`ExistenceSystem.Quadratic`, makes this a field. -/
abbrev K := Quadratic.K

/-- There is no rational `r` with `r² = 1 + r`. Proved in `ExistenceSystem.Quadratic`. -/
theorem no_rational_root : ∀ r : ℚ, r ^ 2 ≠ 1 + 1 * r :=
  Quadratic.no_rational_root

/-- Note L138: `σ` "of order two". `σ² = id`. -/
theorem sigma_involutive (x : K) : star (star x) = x := star_star x

/-- Note L138/L1044: `σ` "is self-adjoint for the trace form": `Tr(σ(x)·y) = Tr(x·σ(y))`. -/
theorem traceForm_self_adjoint (x y : K) :
    QuadraticAlgebra.trace (star x * y) = QuadraticAlgebra.trace (x * star y) := by
  rw [← trace_star (star x * y), star_mul', star_star]

/-- Note L1048: "The `+1` side is the fold `x+σ(x)`" — the fold is fixed by `σ` (`+1` eigenvector). -/
theorem fold_fixed (x : K) : star (x + star x) = x + star x := by
  rw [star_add, star_star, add_comm (star x) x]

/-- Note L1044/L1048: the fold `x + σ(x)` equals the trace, a scalar (image of `algebraMap ℚ`). The
whole-number value `L_{3k}` at the faces is the real-valued fold proved separately in Part A
(`fold_eq_lucas`); it is not proved here for the coil face in `K`. -/
theorem fold_eq_algebraMap_trace (x : K) :
    x + star x = algebraMap ℚ K (QuadraticAlgebra.trace x) :=
  (algebraMap_trace_eq_add_star x).symm

/-- Note L1048: "The `-1` side is the trace-zero line" — the difference is negated by `σ` (`-1` eigenvector). -/
theorem diff_antifixed (x : K) : star (x - star x) = -(x - star x) := by
  rw [star_sub, star_star]; ring

/-- The difference `x - σ(x)` lies on the trace-zero line (Note §7.3: where `δ` is confined, L1025–L1027). -/
theorem diff_trace_zero (x : K) : QuadraticAlgebra.trace (x - star x) = 0 := by
  rw [map_sub, trace_star, sub_self]

/-- "Two eigenspaces … the two faces split between them": every element is its `+1` part (the fold,
one-half) plus its `-1` part (the difference, one-half). -/
theorem reflection_decomposition (x : K) :
    x = (2⁻¹ : ℚ) • (x + star x) + (2⁻¹ : ℚ) • (x - star x) := by
  apply QuadraticAlgebra.ext <;>
    simp only [re_smul, im_smul, re_add, im_add, re_sub, im_sub, re_star, im_star,
      smul_eq_mul] <;> ring

/-- The `+1` eigenspace of `σ` is exactly the scalars `ℚ` (the fold/trace side). -/
theorem fixed_iff_scalar (x : K) : star x = x ↔ ∃ q : ℚ, algebraMap ℚ K q = x := by
  have him : star x = x ↔ x.im = 0 := by
    rw [QuadraticAlgebra.ext_iff]
    simp only [re_star, im_star, one_mul]
    constructor
    · rintro ⟨h, _⟩; linarith
    · intro h; simp [h]
  rw [him]
  constructor
  · intro h
    exact ⟨x.re, by rw [QuadraticAlgebra.ext_iff]; simp [h]⟩
  · rintro ⟨q, rfl⟩; simp

/-- The `-1` eigenspace of `σ` is exactly the trace-zero line (Note §7.3, where `δ` is confined). -/
theorem antifixed_iff_trace_zero (x : K) :
    star x = -x ↔ QuadraticAlgebra.trace x = 0 := by
  rw [QuadraticAlgebra.ext_iff, trace_def]
  simp only [re_star, im_star, re_neg, im_neg, one_mul]
  constructor
  · rintro ⟨h, _⟩; linarith
  · intro h; exact ⟨by linarith, trivial⟩

/-- `σ = star` fixes the scalars (image of `algebraMap ℚ`). -/
theorem star_algebraMap_rat (q : ℚ) :
    star (algebraMap ℚ K q) = algebraMap ℚ K q := by
  apply QuadraticAlgebra.ext <;> simp

/-- Note L138: "eigenvalues `+1` and `-1` and nothing else." Any `σ`-eigenvalue `μ : ℚ` of a nonzero vector
is `+1` or `-1`. -/
theorem eigenvalue_eq_one_or_neg_one (μ : ℚ) (x : K) (hx : x ≠ 0) (h : star x = μ • x) :
    μ = 1 ∨ μ = -1 := by
  have hx2 : x = (μ ^ 2) • x := by
    have hc := congrArg star h
    rw [star_star, Algebra.smul_def, star_mul', star_algebraMap_rat, ← Algebra.smul_def,
        h, smul_smul, ← sq] at hc
    exact hc
  rw [Algebra.smul_def] at hx2
  have hz : (algebraMap ℚ K (μ ^ 2) - 1) * x = 0 := by
    rw [sub_mul, one_mul, ← hx2, sub_self]
  rcases mul_eq_zero.1 hz with hc | hc
  · have h1 : algebraMap ℚ K (μ ^ 2) = algebraMap ℚ K 1 := by
      rw [map_one]; exact sub_eq_zero.1 hc
    have : μ ^ 2 = 1 := algebraMap_injective h1
    rw [pow_two] at this
    exact mul_self_eq_one_iff.1 this
  · exact absurd hc hx

end ExistenceSystem.KL27

end
