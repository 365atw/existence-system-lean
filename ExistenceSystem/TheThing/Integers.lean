module

public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.GroupTheory.Index
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# An integral basis for `K = ℚ(√−5)`

The basis `1, δ` gives the discriminant `−20` and the norm form `a² + 5b²`.
The signature `(0, 1)` then gives a Minkowski bound below 3.

All mathematics: Kari A Light.
-/

@[expose] public section

noncomputable section

open scoped Real NumberField nonZeroDivisors

open Polynomial NumberField InfinitePlace Ideal Nat Module

namespace ExistenceSystem.TheThing

/-! ## The One Piece

`K = ℚ(√−5)`, `δ² = −5`. -/

/-- The defining polynomial `X² + 5` of `ℚ(√−5)`. -/
def poly : ℚ[X] := X ^ 2 + C 5

lemma poly_monic : poly.Monic := monic_X_pow_add_C 5 (by decide)

lemma poly_natDegree : poly.natDegree = 2 := by
  simp [poly, natDegree_X_pow_add_C]

lemma poly_ne_zero : poly ≠ 0 := poly_monic.ne_zero

/-- `X² + 5` is irreducible over `ℚ`: a square in `ℚ` is nonnegative, and `−5` is not. -/
lemma poly_irreducible : Irreducible poly := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · simp [poly, natDegree_X_pow_add_C, Finset.mem_Icc]
  · intro r hr
    have hr' : r ^ 2 + 5 = 0 := by
      simpa [poly, IsRoot.def, eval_add, eval_pow, eval_X, eval_C] using hr
    have : (0 : ℚ) ≤ -5 := by linarith [sq_nonneg r, hr']
    norm_num at this

instance : Fact (Irreducible poly) := ⟨poly_irreducible⟩

/-- `K = ℚ(√−5)`, as `ℚ[X] / (X² + 5)`. -/
abbrev K : Type := AdjoinRoot poly

/-- The adjoined root `δ = √−5`. -/
def δ : K := AdjoinRoot.root poly

/-- `δ² = −5`. -/
lemma delta_sq : δ ^ 2 = -5 := by
  have h0 : AdjoinRoot.mk poly (X ^ 2 + C (5 : ℚ)) = 0 := by
    unfold poly
    simpa using (AdjoinRoot.mk_self (X ^ 2 + C (5 : ℚ)))
  have h1 : AdjoinRoot.mk poly (X ^ 2 + C (5 : ℚ)) =
      (AdjoinRoot.mk poly X) ^ 2 + AdjoinRoot.mk poly (C (5 : ℚ)) := by
    simp [map_add, map_pow]
  rw [h1, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h0
  simpa [δ, map_ofNat] using eq_neg_of_add_eq_zero_left h0

lemma delta_isIntegral : IsIntegral ℤ δ := by
  refine ⟨X ^ 2 + C 5, monic_X_pow_add_C 5 (by decide), ?_⟩
  simp [aeval_def, eval₂_add, eval₂_pow, eval₂_X, eval₂_C, delta_sq]

/-- The conjugate automorphism `δ ↦ −δ`. -/
noncomputable def conj : K →ₐ[ℚ] K :=
  AdjoinRoot.liftAlgHom poly (Algebra.ofId ℚ K) (-δ) <| by
    have hδ : δ ^ 2 = -5 := delta_sq
    simp [poly, eval₂_add, eval₂_pow, eval₂_X, eval₂_C, map_ofNat, hδ]

@[simp] lemma conj_δ : conj δ = -δ := by
  unfold conj
  exact AdjoinRoot.liftAlgHom_root poly (Algebra.ofId ℚ K) (-δ) _

lemma conj_rat (a : ℚ) : conj (algebraMap ℚ K a) = algebraMap ℚ K a :=
  conj.commutes a

/-! ## Coordinates on the power basis `{1, δ}` -/

noncomputable def pb₀ : PowerBasis ℚ K := AdjoinRoot.powerBasis poly_ne_zero

lemma pb₀_dim : pb₀.dim = 2 := by
  simp [pb₀, AdjoinRoot.powerBasis_dim, poly_natDegree]

/-- Power basis indexed by `Fin 2`, so `basis 0 = 1` and `basis 1 = δ`. -/
noncomputable def pb : PowerBasis ℚ K where
  gen := δ
  dim := 2
  basis := pb₀.basis.reindex (finCongr pb₀_dim)
  basis_eq_pow i := by
    rw [Basis.reindex_apply, PowerBasis.coe_basis]
    dsimp
    simp [pb₀, δ]

@[simp] lemma pb_dim : pb.dim = 2 := rfl

@[simp] lemma pb_gen : pb.gen = δ := rfl

/-- `pb.basis` on the literal index type `Fin 2`. -/
noncomputable def b2 : Basis (Fin 2) ℚ K := pb.basis

lemma pb_basis_zero : b2 0 = 1 :=
  (pb.basis_eq_pow (0 : Fin 2)).trans (pow_zero _)

lemma pb_basis_one : b2 1 = δ :=
  (pb.basis_eq_pow (1 : Fin 2)).trans ((pow_one _).trans pb_gen)

/-- Rational coordinate of `1` in `x = a + b δ`. -/
noncomputable def ratA (x : K) : ℚ := b2.repr x 0

/-- Rational coordinate of `δ` in `x = a + b δ`. -/
noncomputable def ratB (x : K) : ℚ := b2.repr x 1

lemma expand (x : K) : x = algebraMap ℚ K (ratA x) + algebraMap ℚ K (ratB x) * δ := by
  have h := b2.sum_repr x
  rw [Fin.sum_univ_two] at h
  simp only [ratA, ratB, pb_basis_zero, pb_basis_one, Algebra.smul_def, mul_one] at h
  exact h.symm

lemma ratA_add (x y : K) : ratA (x + y) = ratA x + ratA y := by simp [ratA]
lemma ratB_add (x y : K) : ratB (x + y) = ratB x + ratB y := by simp [ratB]
lemma ratA_smul (c : ℚ) (x : K) : ratA (c • x) = c * ratA x := by simp [ratA]
lemma ratB_smul (c : ℚ) (x : K) : ratB (c • x) = c * ratB x := by simp [ratB]

lemma ratAB_coord (a b : ℚ) :
    ratA (algebraMap ℚ K a + algebraMap ℚ K b * δ) = a ∧
      ratB (algebraMap ℚ K a + algebraMap ℚ K b * δ) = b := by
  have hx : algebraMap ℚ K a + algebraMap ℚ K b * δ =
      a • b2 0 + b • b2 1 := by
    simp [pb_basis_zero, pb_basis_one, Algebra.smul_def]
  constructor
  · rw [hx]
    simp [ratA, map_add, map_smul, Basis.repr_self, Finsupp.single_eq_same, Finsupp.single_eq_of_ne]
  · rw [hx]
    simp [ratB, map_add, map_smul, Basis.repr_self, Finsupp.single_eq_same, Finsupp.single_eq_of_ne]

lemma coord_unique {a b a' b' : ℚ}
    (h : algebraMap ℚ K a + algebraMap ℚ K b * δ =
      algebraMap ℚ K a' + algebraMap ℚ K b' * δ) :
    a = a' ∧ b = b' := by
  have h1 := (ratAB_coord a b).1
  have h2 := (ratAB_coord a b).2
  have h1' := (ratAB_coord a' b').1
  have h2' := (ratAB_coord a' b').2
  rw [h] at h1 h2
  exact ⟨h1.symm.trans h1', h2.symm.trans h2'⟩

lemma conj_coord (a b : ℚ) :
    conj (algebraMap ℚ K a + algebraMap ℚ K b * δ) =
      algebraMap ℚ K a - algebraMap ℚ K b * δ := by
  simp [map_add, map_mul, conj_rat, conj_δ, sub_eq_add_neg, neg_mul]

lemma mul_conj_coord (a b : ℚ) :
    (algebraMap ℚ K a + algebraMap ℚ K b * δ) *
        (algebraMap ℚ K a - algebraMap ℚ K b * δ) =
      algebraMap ℚ K (a ^ 2 + 5 * b ^ 2) := by
  rw [sub_eq_add_neg]
  ring_nf
  simp [delta_sq, map_add, map_mul, map_pow, map_ofNat]

/-- `N(a + bδ) = a² + 5b²`. -/
lemma fieldNorm_coord (a b : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ K a + algebraMap ℚ K b * δ) = a ^ 2 + 5 * b ^ 2 := by
  classical
  set x : K := algebraMap ℚ K a + algebraMap ℚ K b * δ
  rw [Algebra.norm_eq_matrix_det b2, Matrix.det_fin_two]
  have hx : x = a • b2 0 + b • b2 1 := by
    simp [x, pb_basis_zero, pb_basis_one, Algebra.smul_def, mul_one]
  have h0 : x * b2 0 = a • b2 0 + b • b2 1 := by
    rw [pb_basis_zero, mul_one, hx, pb_basis_zero]
  have h1 : x * b2 1 = (-5 * b) • b2 0 + a • b2 1 := by
    rw [pb_basis_one]
    have hxδ : x * δ = algebraMap ℚ K (-5 * b) + algebraMap ℚ K a * δ := by
      simp only [x]
      calc
        (algebraMap ℚ K a + algebraMap ℚ K b * δ) * δ
            = algebraMap ℚ K a * δ + algebraMap ℚ K b * (δ * δ) := by ring
        _ = algebraMap ℚ K a * δ + algebraMap ℚ K b * (-5) := by rw [← pow_two, delta_sq]
        _ = algebraMap ℚ K (-5 * b) + algebraMap ℚ K a * δ := by
            simp [map_mul, map_neg, map_ofNat, mul_comm]
            ring
    rw [hxδ]
    simp [pb_basis_zero, pb_basis_one, Algebra.smul_def, mul_one]
  have repr0 (c0 c1 : ℚ) : b2.repr (c0 • b2 0 + c1 • b2 1) 0 = c0 := by
    simp [map_add, map_smul, Basis.repr_self_apply, smul_eq_mul]
  have repr1 (c0 c1 : ℚ) : b2.repr (c0 • b2 0 + c1 • b2 1) 1 = c1 := by
    simp [map_add, map_smul, Basis.repr_self_apply, smul_eq_mul]
  have h00 : Algebra.leftMulMatrix b2 x 0 0 = a := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, h0, repr0]
  have h11 : Algebra.leftMulMatrix b2 x 1 1 = a := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, h1, repr1]
  have h10 : Algebra.leftMulMatrix b2 x 1 0 = b := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, h0, repr1]
  have h01 : Algebra.leftMulMatrix b2 x 0 1 = -5 * b := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, h1, repr0]
  rw [h00, h11, h10, h01]
  ring

lemma finrank_K : finrank ℚ K = 2 := by
  simpa [pb] using pb.finrank

/-! ## Two integrality lemmas -/

/-- If `t ∈ ℚ` and `5t²` is integral, then `t` is integral. In lowest terms the square
of the denominator must divide 5. -/
lemma rat_of_five_sq_int {t : ℚ} {m : ℤ} (h : 5 * t ^ 2 = (m : ℚ)) :
    ∃ y : ℤ, (y : ℚ) = t := by
  have hden_pos : 0 < t.den := t.den_pos
  rw [← Rat.num_div_den t] at h
  have hz : (5 : ℤ) * t.num ^ 2 = (t.den : ℤ) ^ 2 * m := by
    have hden0 : (t.den : ℚ) ≠ 0 := by exact_mod_cast hden_pos.ne'
    apply_fun (fun q : ℚ => q * (t.den : ℚ) ^ 2) at h
    field_simp at h
    exact_mod_cast h
  have hcop : IsCoprime ((t.den : ℤ) ^ 2) (t.num ^ 2) := by
    have hc : IsCoprime (t.den : ℤ) t.num :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_natCast] using t.reduced.symm)
    exact hc.pow
  have hdvd : (t.den : ℤ) ^ 2 ∣ (5 : ℤ) := by
    refine hcop.dvd_of_dvd_mul_left ⟨m, ?_⟩
    calc
      t.num ^ 2 * 5 = 5 * t.num ^ 2 := by ring
      _ = (t.den : ℤ) ^ 2 * m := hz
  have hdvd_nat : t.den ^ 2 ∣ 5 := by exact_mod_cast hdvd
  have hle : t.den ^ 2 ≤ 5 := Nat.le_of_dvd (by decide) hdvd_nat
  have hden_le : t.den ≤ 2 := by
    by_contra hlt
    have : 3 ≤ t.den := by omega
    nlinarith
  have hden : t.den = 1 := by
    interval_cases t.den
    · rfl
    · exfalso
      have h4 : 4 ∣ 5 := by simpa using hdvd_nat
      have : ¬ (4 ∣ 5) := by decide
      exact this h4
  refine ⟨t.num, ?_⟩
  rw [← Rat.num_div_den t, hden]
  norm_num

/-- If `X² + 5Y² = 4N`, then both coordinates are even since squares are 0 or 1 modulo 4. -/
lemma even_of_sq_sum_mod_four {X Y N : ℤ} (h : X ^ 2 + 5 * Y ^ 2 = 4 * N) :
    (∃ a : ℤ, X = 2 * a) ∧ (∃ b : ℤ, Y = 2 * b) := by
  have hsum : X ^ 2 + Y ^ 2 = 4 * (N - Y ^ 2) := by
    linear_combination h - 4 * Y ^ 2
  have hmod : (X ^ 2 + Y ^ 2) % 4 = 0 := by
    rw [hsum]
    omega
  have hx : ∃ a : ℤ, X = 2 * a := by
    rcases X.even_or_odd' with ⟨k, hk | hk⟩
    · exact ⟨k, hk⟩
    · rcases Y.even_or_odd' with ⟨m, hm | hm⟩
      · have h1 : (X ^ 2 + Y ^ 2) % 4 = 1 := by
          have hxsq : X ^ 2 = 4 * (k * (k + 1)) + 1 := by
            rw [hk]; ring
          have hysq : Y ^ 2 = 4 * m ^ 2 := by
            rw [hm]; ring
          rw [hxsq, hysq]
          omega
        omega
      · have h2 : (X ^ 2 + Y ^ 2) % 4 = 2 := by
          have hxsq : X ^ 2 = 4 * (k * (k + 1)) + 1 := by
            rw [hk]; ring
          have hysq : Y ^ 2 = 4 * (m * (m + 1)) + 1 := by
            rw [hm]; ring
          rw [hxsq, hysq]
          omega
        omega
  have hy : ∃ b : ℤ, Y = 2 * b := by
    rcases Y.even_or_odd' with ⟨m, hm | hm⟩
    · exact ⟨m, hm⟩
    · rcases X.even_or_odd' with ⟨k, hk | hk⟩
      · have h1 : (X ^ 2 + Y ^ 2) % 4 = 1 := by
          have hxsq : X ^ 2 = 4 * k ^ 2 := by
            rw [hk]; ring
          have hysq : Y ^ 2 = 4 * (m * (m + 1)) + 1 := by
            rw [hm]; ring
          rw [hxsq, hysq]
          omega
        omega
      · have h2 : (X ^ 2 + Y ^ 2) % 4 = 2 := by
          have hxsq : X ^ 2 = 4 * (k * (k + 1)) + 1 := by
            rw [hk]; ring
          have hysq : Y ^ 2 = 4 * (m * (m + 1)) + 1 := by
            rw [hm]; ring
          rw [hxsq, hysq]
          omega
        omega
  exact ⟨hx, hy⟩

/-! ## The ring of integers is `ℤ[δ]` -/

/-- Write an algebraic integer as `x = a + bδ` with rational coordinates. The trace
`2a` and norm `a² + 5b²` are integers. Hence `5(2b)²` is integral and so is `2b`.
Reducing `(2a)² + 5(2b)²` modulo 4 forces both doubled coordinates to be even. -/
lemma isIntegral_coord {x : K} (hx : IsIntegral ℤ x) :
    ∃ a b : ℤ, ratA x = a ∧ ratB x = b := by
  set a : ℚ := ratA x
  set b : ℚ := ratB x
  have hxab : x = algebraMap ℚ K a + algebraMap ℚ K b * δ := expand x
  have hx' : IsIntegral ℤ (conj x) := map_isIntegral_int conj hx
  have hsum : IsIntegral ℤ (x + conj x) := hx.add hx'
  have hprod : IsIntegral ℤ (x * conj x) := hx.mul hx'
  have hconj : conj x = algebraMap ℚ K a - algebraMap ℚ K b * δ := by
    rw [hxab]
    exact conj_coord a b
  have hsumK : x + conj x = algebraMap ℚ K (2 * a) := by
    rw [hxab, conj_coord a b]
    simp [map_add, map_mul, two_mul, sub_eq_add_neg]
    ring
  have hprodK : x * conj x = algebraMap ℚ K (a ^ 2 + 5 * b ^ 2) := by
    rw [hxab, conj_coord a b]
    exact mul_conj_coord a b
  have h2a : IsIntegral ℤ (2 * a : ℚ) := by
    rw [← isIntegral_algebraMap_iff (A := ℚ) (B := K)]
    exact hsumK ▸ hsum
  have hN : IsIntegral ℤ (a ^ 2 + 5 * b ^ 2 : ℚ) := by
    rw [← isIntegral_algebraMap_iff (A := ℚ) (B := K)]
    exact hprodK ▸ hprod
  obtain ⟨X, hX⟩ := IsIntegrallyClosed.isIntegral_iff.mp h2a
  obtain ⟨N, hNq⟩ := IsIntegrallyClosed.isIntegral_iff.mp hN
  -- `X = 2a`, `N = a² + 5b²` in `ℚ`
  have hXq : (X : ℚ) = 2 * a := by
    simpa using hX
  have hNrat : (N : ℚ) = a ^ 2 + 5 * b ^ 2 := by
    simpa using hNq
  -- `5 (2b)² = 4N − X²`
  have hfive : 5 * (2 * b) ^ 2 = (4 * N - X ^ 2 : ℤ) := by
    have hring : 5 * (2 * b) ^ 2 = 4 * (a ^ 2 + 5 * b ^ 2) - (2 * a) ^ 2 := by ring
    rw [hring, ← hNrat, ← hXq]
    push_cast
    ring
  obtain ⟨Y, hY⟩ := rat_of_five_sq_int hfive
  -- `X` and `Y = 2b` are even
  have hXY : X ^ 2 + 5 * Y ^ 2 = 4 * N := by
    have hYq : (Y : ℚ) = 2 * b := hY
    have hcast : (Int.cast (X ^ 2 + 5 * Y ^ 2) : ℚ) = Int.cast (4 * N) := by
      push_cast
      rw [hXq, hYq, hNrat]
      ring
    exact Rat.intCast_injective hcast
  obtain ⟨hXe, hYe⟩ := even_of_sq_sum_mod_four hXY
  obtain ⟨aZ, haZ⟩ := hXe
  obtain ⟨bZ, hbZ⟩ := hYe
  -- `a = aZ`, `b = bZ`
  have ha : a = aZ := by
    have : (X : ℚ) = 2 * (aZ : ℚ) := by exact_mod_cast haZ
    linarith [hXq]
  have hb : b = bZ := by
    have hYq : (Y : ℚ) = 2 * b := hY
    have : (Y : ℚ) = 2 * (bZ : ℚ) := by exact_mod_cast hbZ
    linarith
  exact ⟨aZ, bZ, ha, hb⟩

/-- `δ` as an algebraic integer. -/
noncomputable def δO : 𝓞 K := ⟨δ, delta_isIntegral⟩

@[simp] lemma coe_δO : (δO : K) = δ := rfl

@[simp] lemma δO_sq : δO ^ 2 = -5 := by
  apply RingOfIntegers.ext
  simp only [RingOfIntegers.coe_eq_algebraMap, map_pow, coe_δO, delta_sq, map_neg, map_ofNat]

lemma pair_isIntegral (a b : ℤ) :
    IsIntegral ℤ (algebraMap ℤ K a + algebraMap ℤ K b * δ) := by
  apply IsIntegral.add
  · exact isIntegral_algebraMap
  · exact isIntegral_algebraMap.mul delta_isIntegral

/-- The element `a + b δ` of `𝒪_K`. -/
noncomputable def pairO (a b : ℤ) : 𝓞 K :=
  ⟨algebraMap ℤ K a + algebraMap ℤ K b * δ, pair_isIntegral a b⟩

@[simp] lemma coe_pairO (a b : ℤ) :
    (pairO a b : K) = algebraMap ℤ K a + algebraMap ℤ K b * δ := rfl

lemma coe_pairO_rat (a b : ℤ) :
    (pairO a b : K) = algebraMap ℚ K (a : ℚ) + algebraMap ℚ K (b : ℚ) * δ := by
  simp [map_intCast]

/-- Integer coordinate of `1`. -/
noncomputable def intA (x : 𝓞 K) : ℤ :=
  Classical.choose (isIntegral_coord x.property)

/-- Integer coordinate of `δ`. -/
noncomputable def intB (x : 𝓞 K) : ℤ :=
  Classical.choose (Classical.choose_spec (isIntegral_coord x.property))

lemma intAB_spec (x : 𝓞 K) : ratA (x : K) = intA x ∧ ratB (x : K) = intB x :=
  Classical.choose_spec (Classical.choose_spec (isIntegral_coord x.property))

lemma expand_int (x : 𝓞 K) :
    (x : K) = algebraMap ℤ K (intA x) + algebraMap ℤ K (intB x) * δ := by
  have h := expand (x : K)
  rw [(intAB_spec x).1, (intAB_spec x).2] at h
  simpa [map_intCast] using h

lemma intA_pair (a b : ℤ) : intA (pairO a b) = a := by
  have h := (intAB_spec (pairO a b)).1
  have hc := (ratAB_coord (a : ℚ) (b : ℚ)).1
  rw [← coe_pairO_rat] at hc
  exact Rat.intCast_injective (h.symm.trans hc)

lemma intB_pair (a b : ℤ) : intB (pairO a b) = b := by
  have h := (intAB_spec (pairO a b)).2
  have hc := (ratAB_coord (a : ℚ) (b : ℚ)).2
  rw [← coe_pairO_rat] at hc
  exact Rat.intCast_injective (h.symm.trans hc)

/-- Every algebraic integer is uniquely `a + bδ` with `a, b ∈ ℤ`.
The ring of integers is `ℤ[δ]`, and `{1, δ}` is an integral basis. -/
theorem int_coord_unique (x : 𝓞 K) :
    ∃! p : ℤ × ℤ, (x : K) = algebraMap ℤ K p.1 + algebraMap ℤ K p.2 * δ := by
  refine ⟨(intA x, intB x), expand_int x, ?_⟩
  intro ⟨a, b⟩ hab
  have ha : ratA (x : K) = (a : ℚ) := by
    have := (ratAB_coord (a : ℚ) (b : ℚ)).1
    simpa [hab, map_intCast] using this
  have hb : ratB (x : K) = (b : ℚ) := by
    have := (ratAB_coord (a : ℚ) (b : ℚ)).2
    simpa [hab, map_intCast] using this
  exact Prod.ext
    (Rat.intCast_injective (ha.symm.trans (intAB_spec x).1))
    (Rat.intCast_injective (hb.symm.trans (intAB_spec x).2))

lemma intA_add (x y : 𝓞 K) : intA (x + y) = intA x + intA y := by
  apply Rat.intCast_injective
  calc
    (intA (x + y) : ℚ) = ratA (x + y : K) := (intAB_spec _).1.symm
    _ = ratA (x : K) + ratA (y : K) := ratA_add _ _
    _ = (intA x : ℚ) + (intA y : ℚ) := by rw [(intAB_spec x).1, (intAB_spec y).1]
    _ = ((intA x + intA y : ℤ) : ℚ) := (Int.cast_add (intA x) (intA y)).symm

lemma intB_add (x y : 𝓞 K) : intB (x + y) = intB x + intB y := by
  apply Rat.intCast_injective
  calc
    (intB (x + y) : ℚ) = ratB (x + y : K) := (intAB_spec _).2.symm
    _ = ratB (x : K) + ratB (y : K) := ratB_add _ _
    _ = (intB x : ℚ) + (intB y : ℚ) := by rw [(intAB_spec x).2, (intAB_spec y).2]
    _ = ((intB x + intB y : ℤ) : ℚ) := (Int.cast_add (intB x) (intB y)).symm

lemma intA_zsmul (n : ℤ) (x : 𝓞 K) : intA (n • x) = n * intA x := by
  apply Rat.intCast_injective
  have hcoe : algebraMap (𝓞 K) K (n • x) = (n : ℚ) • (x : K) := by
    rw [map_zsmul, zsmul_eq_mul, Algebra.smul_def]
    congr 1
  calc
    (intA (n • x) : ℚ) = ratA (algebraMap (𝓞 K) K (n • x)) := (intAB_spec _).1.symm
    _ = ratA ((n : ℚ) • (x : K)) := by rw [hcoe]
    _ = (n : ℚ) * ratA (x : K) := ratA_smul _ _
    _ = (n : ℚ) * intA x := by rw [(intAB_spec x).1]
    _ = ((n * intA x : ℤ) : ℚ) := (Int.cast_mul n (intA x)).symm

lemma intB_zsmul (n : ℤ) (x : 𝓞 K) : intB (n • x) = n * intB x := by
  apply Rat.intCast_injective
  have hcoe : algebraMap (𝓞 K) K (n • x) = (n : ℚ) • (x : K) := by
    rw [map_zsmul, zsmul_eq_mul, Algebra.smul_def]
    congr 1
  calc
    (intB (n • x) : ℚ) = ratB (algebraMap (𝓞 K) K (n • x)) := (intAB_spec _).2.symm
    _ = ratB ((n : ℚ) • (x : K)) := by rw [hcoe]
    _ = (n : ℚ) * ratB (x : K) := ratB_smul _ _
    _ = (n : ℚ) * intB x := by rw [(intAB_spec x).2]
    _ = ((n * intB x : ℤ) : ℚ) := (Int.cast_mul n (intB x)).symm

/-- `𝒪_K ≃ ℤ²` on the basis `{1, δ}`. -/
noncomputable def coordEquiv : 𝓞 K ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun x i := if i = 0 then intA x else intB x
  invFun v := pairO (v 0) (v 1)
  left_inv x := by
    apply RingOfIntegers.ext
    rw [coe_pairO]
    dsimp
    simp [reduceIte]
    exact (expand_int x).symm
  right_inv v := by
    ext i
    fin_cases i
    · simp [intA_pair, if_pos (by rfl : (0 : Fin 2) = 0)]
    · simp [intB_pair, if_neg (by decide : (1 : Fin 2) ≠ 0)]
  map_add' x y := by
    ext i
    fin_cases i
    · simp [intA_add, if_pos (by rfl : (0 : Fin 2) = 0)]
    · simp [intB_add, if_neg (by decide : (1 : Fin 2) ≠ 0)]
  map_smul' n x := by
    ext i
    by_cases hi : i = 0
    · rw [hi]
      simpa [zsmul_eq_mul] using intA_zsmul n x
    · have h1 : i = 1 := by
        apply Fin.ext
        have hlt : i.val < 2 := i.isLt
        have hne : i.val ≠ 0 := fun hv => hi (Fin.ext hv)
        omega
      rw [h1]
      simpa [zsmul_eq_mul] using intB_zsmul n x

/-- Integral basis `{1, δ}`. -/
noncomputable def intBasis : Basis (Fin 2) ℤ (𝓞 K) :=
  Basis.ofEquivFun coordEquiv

lemma intBasis_zero : intBasis 0 = 1 := by
  apply RingOfIntegers.ext
  simp [intBasis, Basis.coe_ofEquivFun, coordEquiv, coe_pairO, Pi.single_eq_same,
    Pi.single_eq_of_ne, map_one, map_zero, mul_zero, add_zero, reduceIte]

lemma intBasis_one : intBasis 1 = δO := by
  apply RingOfIntegers.ext
  simp [intBasis, Basis.coe_ofEquivFun, coordEquiv, coe_pairO, coe_δO, Pi.single_eq_same,
    Pi.single_eq_of_ne, map_one, map_zero, mul_zero, add_zero, reduceIte]

/-! ## Discriminant -/

/-- The field discriminant is `Δ_K = −20`. -/
theorem discr_eq_neg_twenty : discr K = -20 := by
  classical
  have hsep : Algebra.IsSeparable ℚ K := inferInstance
  have hpb : Algebra.discr ℚ pb₀.basis = -20 := by
    rw [Algebra.discr_powerBasis_eq_norm (K := ℚ) (pb := pb₀)]
    have hmin : minpoly ℚ pb₀.gen = poly :=
      AdjoinRoot.minpoly_powerBasis_gen_of_monic poly_monic
    have hder : (minpoly ℚ pb₀.gen).derivative = C (2 : ℚ) * X := by
      rw [hmin, poly, derivative_add, derivative_X_pow, derivative_C, pow_one, add_zero]
      simp
    have ha : aeval pb₀.gen (minpoly ℚ pb₀.gen).derivative =
        algebraMap ℚ K 2 * pb₀.gen := by
      rw [hder]
      simp [aeval_mul, aeval_X, aeval_C]
    rw [ha, map_mul (Algebra.norm ℚ), finrank_K]
    have h2 : Algebra.norm ℚ (algebraMap ℚ K (2 : ℚ)) = 4 := by
      rw [Algebra.norm_algebraMap, finrank_K]
      norm_num
    have hδ : Algebra.norm ℚ pb₀.gen = 5 := by
      have hgen := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb₀
      rw [hgen, pb₀_dim, hmin]
      simp [poly, coeff_add, coeff_X_pow, coeff_C]
    rw [h2, hδ]
    norm_num
  have hloc :=
    Algebra.discr_localizationLocalization (R := ℤ) (Rₘ := ℚ) (M := nonZeroDivisors ℤ)
      (Sₘ := K) (b := intBasis)
  have hfun : (intBasis.localizationLocalization ℚ (nonZeroDivisors ℤ) K : Fin 2 → K) =
      (b2 : Fin 2 → K) := by
    ext i
    fin_cases i <;>
      simp [Basis.localizationLocalization_apply, intBasis_zero, intBasis_one, pb_basis_zero,
        pb_basis_one, coe_δO, map_one]
  have hre : Algebra.discr ℚ (b2 : Fin 2 → K) = Algebra.discr ℚ pb₀.basis := by
    have hcomp : (b2 : Fin 2 → K) = pb₀.basis ∘ ⇑(finCongr pb₀_dim).symm := by
      ext i
      simp [b2, pb, Basis.coe_reindex]
    rw [hcomp, Algebra.discr_reindex]
  have hdiscQ :
      Algebra.discr ℚ (intBasis.localizationLocalization ℚ (nonZeroDivisors ℤ) K) = -20 := by
    rw [hfun, hre, hpb]
  have hZ : (Algebra.discr ℤ intBasis : ℚ) = -20 := by
    rw [hloc] at hdiscQ
    exact hdiscQ
  have hbasis : Algebra.discr ℤ intBasis = discr K := discr_eq_discr K intBasis
  apply (Int.cast_injective (α := ℚ))
  rw [← hbasis]
  exact hZ

/-! ## The norm form -/

/-- `N(a + bδ) = a² + 5b²` on the ring of integers. -/
theorem intNorm_pair (a b : ℤ) :
    Algebra.norm ℤ (pairO a b) = a ^ 2 + 5 * b ^ 2 := by
  apply (Int.cast_injective (α := ℚ))
  rw [Algebra.coe_norm_int]
  simpa [coe_pairO_rat] using fieldNorm_coord (a : ℚ) (b : ℚ)

lemma coe_eq_pair (x : 𝓞 K) : x = pairO (intA x) (intB x) := by
  apply Subtype.ext
  exact (expand_int x).trans (coe_pairO (intA x) (intB x)).symm

lemma norm_nonneg (x : 𝓞 K) : 0 ≤ Algebra.norm ℤ x := by
  rw [coe_eq_pair x, intNorm_pair]
  nlinarith [sq_nonneg (intA x), sq_nonneg (intB x)]

lemma norm_eq_zero_iff (x : 𝓞 K) : Algebra.norm ℤ x = 0 ↔ x = 0 := by
  rw [coe_eq_pair x, intNorm_pair]
  constructor
  · intro h
    have ha : intA x = 0 := by nlinarith [sq_nonneg (intA x), sq_nonneg (intB x)]
    have hb : intB x = 0 := by nlinarith [sq_nonneg (intA x), sq_nonneg (intB x), h]
    apply RingOfIntegers.ext
    rw [coe_pairO, ha, hb, map_zero, zero_mul, add_zero]
    rfl
  · intro h
    have hcoe : algebraMap ℤ K (intA x) + algebraMap ℤ K (intB x) * δ = 0 := by
      have := congrArg (fun z : 𝓞 K => (z : K)) h
      rw [coe_pairO] at this
      simpa [map_zero] using this
    have hz : algebraMap ℚ K (intA x : ℚ) + algebraMap ℚ K (intB x : ℚ) * δ =
        algebraMap ℚ K 0 + algebraMap ℚ K 0 * δ := by
      simpa [map_intCast, map_zero] using hcoe
    obtain ⟨ha, hb⟩ := coord_unique hz
    have ha' : intA x = 0 := Rat.intCast_injective ha
    have hb' : intB x = 0 := Rat.intCast_injective hb
    simp [ha', hb']

/-! ## Conjugation on the ring of integers -/

/-- Conjugate on `ℤ[δ]`: `a + bδ ↦ a − bδ`. -/
noncomputable def conjO (x : 𝓞 K) : 𝓞 K := pairO (intA x) (-intB x)

lemma conjO_pair (a b : ℤ) : conjO (pairO a b) = pairO a (-b) := by
  simp [conjO, intA_pair, intB_pair]

lemma intA_neg (x : 𝓞 K) : intA (-x) = -intA x := by
  rw [← neg_one_zsmul]
  simpa using intA_zsmul (-1) x

lemma intB_neg (x : 𝓞 K) : intB (-x) = -intB x := by
  rw [← neg_one_zsmul]
  simpa using intB_zsmul (-1) x

lemma intA_conjO (x : 𝓞 K) : intA (conjO x) = intA x := by
  simp [conjO, intA_pair]

lemma intB_conjO (x : 𝓞 K) : intB (conjO x) = -intB x := by
  simp [conjO, intB_pair]

lemma mul_pair_conj (a b : ℤ) :
    pairO a b * pairO a (-b) = algebraMap ℤ (𝓞 K) (a ^ 2 + 5 * b ^ 2) := by
  apply RingOfIntegers.ext
  change (pairO a b : K) * (pairO a (-b) : K) = algebraMap ℤ K (a ^ 2 + 5 * b ^ 2)
  rw [coe_pairO, coe_pairO, map_neg]
  have hδ : δ ^ 2 = -5 := delta_sq
  ring_nf
  rw [hδ]
  ring_nf
  simp [map_add, map_mul, map_pow, map_ofNat, map_neg]

lemma mul_conjO (x : 𝓞 K) : x * conjO x = algebraMap ℤ (𝓞 K) (Algebra.norm ℤ x) := by
  have hx : x = pairO (intA x) (intB x) := coe_eq_pair x
  rw [hx, conjO_pair, mul_pair_conj, intNorm_pair]

/-- Conjugation preserves the norm because changing the sign of `b` preserves `a² + 5b²`. -/
lemma intNorm_conjO (x : 𝓞 K) : Algebra.norm ℤ (conjO x) = Algebra.norm ℤ x := by
  rw [coe_eq_pair x, conjO_pair, intNorm_pair, intNorm_pair, neg_sq]

/-! ## Signature `(0, 1)` and the Minkowski bound -/

lemma not_isReal (phi : K →+* ℂ) : ¬ ComplexEmbedding.IsReal phi := by
  intro hphi
  let psi : K →+* ℝ := ComplexEmbedding.IsReal.embedding hphi
  have hpsi : (psi δ) ^ 2 = -5 := by
    have h := congrArg psi delta_sq
    simpa [map_pow, map_neg, map_ofNat] using h
  have hnn : 0 ≤ (psi δ) ^ 2 := sq_nonneg _
  linarith

/-- A real embedding would send `δ` to a real square root of `−5`, so there are no real places. -/
theorem nrRealPlaces_eq_zero : nrRealPlaces K = 0 := by
  rw [nrRealPlaces_eq_zero_iff]
  refine ⟨fun w => ?_⟩
  rw [InfinitePlace.isComplex_iff]
  exact not_isReal (InfinitePlace.embedding w)

/-- One complex place. -/
theorem nrComplexPlaces_eq_one : nrComplexPlaces K = 1 := by
  have h := card_add_two_mul_card_eq_rank K
  rw [nrRealPlaces_eq_zero, finrank_K] at h
  omega

/-- The Minkowski bound on the norm of an integral ideal representing a given class. -/
noncomputable def minkowskiBound : ℝ :=
  (4 / π) ^ nrComplexPlaces K *
    ((finrank ℚ K)! / (finrank ℚ K) ^ (finrank ℚ K) * √|discr K|)

/-- `M_K = (4/π) √5 < 3`. -/
theorem minkowskiBound_lt_three : minkowskiBound < 3 := by
  rw [minkowskiBound, nrComplexPlaces_eq_one, finrank_K, discr_eq_neg_twenty, pow_one]
  have hpi : (3.14 : ℝ) < π := Real.pi_gt_d2
  have habs : √|(-20 : ℤ)| = 2 * √(5 : ℝ) := by
    have h20 : |(-20 : ℤ)| = (20 : ℤ) := by simp [abs_neg]
    have hcast : (|(-20 : ℤ)| : ℝ) = 20 := by simp [h20]
    rw [show √|(-20 : ℤ)| = √(|(-20 : ℤ)| : ℝ) from rfl, hcast]
    rw [show (20 : ℝ) = (2 : ℝ) ^ 2 * 5 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  rw [Nat.factorial_two, habs]
  have hform : (4 / π) * (((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ 2 * (2 * √(5 : ℝ))) =
      (4 / π) * √(5 : ℝ) := by
    field_simp
    norm_num
  rw [hform, div_mul_eq_mul_div, div_lt_iff₀ Real.pi_pos]
  have hleft : 0 ≤ 4 * √(5 : ℝ) := by positivity
  have hright : 0 ≤ 3 * (3.14 : ℝ) := by positivity
  have hsq : (4 * √(5 : ℝ)) ^ 2 < (3 * (3.14 : ℝ)) ^ 2 := by
    have h5 : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith [h5]
  have hlt : 4 * √(5 : ℝ) < 3 * (3.14 : ℝ) := (sq_lt_sq₀ hleft hright).mp hsq
  have hpi' : 3 * (3.14 : ℝ) < 3 * π := by gcongr
  linarith

end ExistenceSystem.TheThing
