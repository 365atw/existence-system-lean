module

public import Mathlib
public import ExistenceSystem.IcosahedralRep

/-!
# KL23. The Real-Type Two-Rate Theorem

The two degree-three characters are orthogonal and both Frobenius–Schur indicators equal 1.

* `inequivalent`, `fsIndicator_chi3` and `fsIndicator_chi3'` establish the character identities.
* `mixed_block_vanishes`, `par_block_scalar` and `perp_block_scalar` use implications
  whose premises are those identities. For the given blocks, the implications amount to
  assuming that the mixed blocks vanish and the diagonal blocks are scalar.
* `two_rate` also assumes positive semidefiniteness on each diagonal block.
  A nonzero vector in each space then shows that the two scalars are nonnegative.

The group action, equivariance and Onsager symmetry are absent. The inequalities in
the Note at L808 allow either rate to be zero.

All mathematics: Kari A Light.
-/

@[expose] public section

namespace ExistenceSystem.KL23

open ExistenceSystem.IcosahedralRep
open ExistenceSystem.Quadratic
open scoped QuadraticAlgebra InnerProductSpace

/-! ## Part A — the Frobenius–Schur indicator `ν = +1` (Note L811)

The computation uses the two degree-three characters and the conjugacy classes in
`ExistenceSystem.IcosahedralRep`. -/

/-- The five conjugacy classes written out, so sums over `IcosaClass` reduce to the five summands. -/
private lemma sum_over_classes {M : Type*} [AddCommMonoid M] (f : IcosaClass → M) :
    ∑ c, f c = f .e + f .c5 + f .c5sq + f .c3 + f .c2 := by
  rw [← classEquiv.symm.sum_comp f]
  repeat rw [Fin.sum_univ_succ]
  simp [classEquiv, add_zero, ← add_assoc]

/-- Note L811: the class of `g²`, read off her indicator computation
`ν(χ)=1/60[3+15·3+20·0+12(χ(5A)+χ(5B))]`. The identity squares to the identity; the 15 involutions
(`15C₂`) square to the identity; the 20 three-cycles (`20C₃`) square within their class; and the two
five-fold classes `12C₅`, `12C₅²` square into each other (so `12(χ(5A)+χ(5B))` is their joint
contribution). -/
def sqClass : IcosaClass → IcosaClass
  | .e => .e
  | .c5 => .c5sq
  | .c5sq => .c5
  | .c3 => .c3
  | .c2 => .e

/-- Note L811: the Frobenius–Schur indicator `ν(χ)=|Y|⁻¹∑_g χ(g²)`, grouped by conjugacy class as
`(1/60)∑_c |c|·χ(g²)` with `g²` in class `sqClass c`. -/
noncomputable def fsIndicator (χ : IcosaClass → K) : K :=
  algebraMap ℚ K (60 : ℚ)⁻¹ *
    ∑ c, algebraMap ℚ K (classSize c : ℚ) * χ (sqClass c)

set_option linter.unusedSimpArgs false in
set_option linter.unnecessarySeqFocus false in
/-- Note L811: `ν(Γ₃)=+1` — `Γ₃` is of real type. The golden ratio cancels: the two five-fold classes
contribute `12·(1−φ)+12·φ`. -/
theorem fsIndicator_chi3 : fsIndicator chi3 = 1 := by
  have hsum : ∑ c, algebraMap ℚ K (classSize c : ℚ) * chi3 (sqClass c) = algebraMap ℚ K 60 := by
    rw [sum_over_classes]
    simp only [classSize, sqClass, chi3]
    apply QuadraticAlgebra.ext <;>
      simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add,
        QuadraticAlgebra.im_add, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
        QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_one,
        QuadraticAlgebra.im_one, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero,
        QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, QuadraticAlgebra.re_natCast,
        QuadraticAlgebra.im_natCast, ← QuadraticAlgebra.C_eq_algebraMap, QuadraticAlgebra.re_C,
        QuadraticAlgebra.im_C] <;>
      norm_num
  unfold fsIndicator
  rw [hsum, ← map_mul, inv_mul_cancel₀ (by norm_num : (60 : ℚ) ≠ 0), map_one]

set_option linter.unusedSimpArgs false in
set_option linter.unnecessarySeqFocus false in
/-- Note L811: `ν(Γ₃')=+1` — the phason irrep `Γ₃'` is of real type, which is "equivalent to `Γ₃'` having
Frobenius–Schur indicator `+1`" (Note L813) and is what gives a single well-defined positive relaxation
rate. -/
theorem fsIndicator_chi3' : fsIndicator chi3' = 1 := by
  have hsum : ∑ c, algebraMap ℚ K (classSize c : ℚ) * chi3' (sqClass c) = algebraMap ℚ K 60 := by
    rw [sum_over_classes]
    simp only [classSize, sqClass, chi3']
    apply QuadraticAlgebra.ext <;>
      simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add,
        QuadraticAlgebra.im_add, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
        QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_one,
        QuadraticAlgebra.im_one, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero,
        QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, QuadraticAlgebra.re_natCast,
        QuadraticAlgebra.im_natCast, ← QuadraticAlgebra.C_eq_algebraMap, QuadraticAlgebra.re_C,
        QuadraticAlgebra.im_C] <;>
      norm_num
  unfold fsIndicator
  rw [hsum, ← map_mul, inv_mul_cancel₀ (by norm_num : (60 : ℚ) ≠ 0), map_one]

/-- Note L811, corroboration: "a real irreducible module of complex type has even dimension" — `dim E_⊥=3`
is odd, excluding complex type independently of the indicator. -/
theorem dim_perp_not_complex_type : ¬ (2 ∣ (3 : ℕ)) := by decide

/-- Note L811, corroboration: "one of quaternionic type dimension divisible by four" — `dim E_⊥=3`
excludes quaternionic type independently of the indicator. -/
theorem dim_perp_not_quaternionic_type : ¬ (4 ∣ (3 : ℕ)) := by decide

/-! ## Part B — inequivalence and irreducibility (reused from `IcosahedralRep`)

Note L514: "because the summands are **inequivalent**, Schur's lemma … admits no intertwiner between
them." These are the character-level facts that discharge the premises of Schur's lemma below. -/

/-- Note L811/L514: `Γ₃` and `Γ₃'` are inequivalent — their character inner product is `0`. Reuses
`IcosahedralRep.charInner_chi3_cross`. -/
theorem inequivalent : charInner chi3 chi3' = 0 := charInner_chi3_cross

/-- Note L811: "Their characters differ on the class `12C₅` (`φ` against `1−φ`)." -/
theorem chi_ne_on_c5 : chi3 .c5 ≠ chi3' .c5 := by
  intro h
  have him := congrArg QuadraticAlgebra.im h
  simp only [chi3, chi3', QuadraticAlgebra.im_omega, QuadraticAlgebra.im_sub,
    QuadraticAlgebra.im_one] at him
  norm_num at him

/-- `Γ₃` is irreducible: its self character inner product is `1`. Reuses
`IcosahedralRep.charInner_chi3_self`. -/
theorem irreducible_chi3 : charInner chi3 chi3 = 1 := charInner_chi3_self

/-! ## Part C. The block hypotheses and nonnegative rates

The spaces are arbitrary real inner product spaces. The group `Y`, its action and equivariance
are not modelled. Each assumed implication gives the conclusion of Schur's lemma for the
specified maps under a proved character identity. It is equivalent to that block conclusion.
Positive semidefiniteness supplies the sign of each scalar. -/

/-- A positive-semidefinite scalar block has a nonnegative scalar: if `G = c·𝟏` and `⟪G v, v⟫ ≥ 0` for
all `v`, then `0 ≤ c`. This is the second-law step (Note L808, "`Γ_∥,Γ_⊥≥0`"). -/
private theorem scalar_nonneg_of_psd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] (G : E →ₗ[ℝ] E) (c : ℝ) (hG : G = c • LinearMap.id)
    (hpsd : ∀ v : E, 0 ≤ ⟪G v, v⟫_ℝ) : 0 ≤ c := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have h0 := hpsd v
  rw [hG] at h0
  simp only [LinearMap.smul_apply, LinearMap.id_apply] at h0
  rw [real_inner_smul_left] at h0
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hvv : (0 : ℝ) < ⟪v, v⟫_ℝ := by
    rw [real_inner_self_eq_norm_mul_norm]; exact mul_pos hnorm hnorm
  by_contra hneg
  rw [not_le] at hneg
  exact absurd h0 (not_le.mpr (mul_neg_of_neg_of_pos hneg hvv))

section TwoRate

variable {E_par : Type*} [NormedAddCommGroup E_par] [InnerProductSpace ℝ E_par]
variable {E_perp : Type*} [NormedAddCommGroup E_perp] [InnerProductSpace ℝ E_perp]

/-- For these two maps, assume the vanishing implication of Schur's lemma
(Note L811). `inequivalent` supplies its premise `charInner chi3 chi3' = 0`. -/
theorem mixed_block_vanishes
    (Gpm : E_perp →ₗ[ℝ] E_par) (Gmp : E_par →ₗ[ℝ] E_perp)
    (mixedVanishOfInequivalent : charInner chi3 chi3' = 0 → Gpm = 0 ∧ Gmp = 0) :
    Gpm = 0 ∧ Gmp = 0 :=
  mixedVanishOfInequivalent inequivalent

/-- For the perpendicular block assume the scalar implication and positive
semidefiniteness (Note L808). The indicator identity gives a scalar, and testing
on a nonzero vector gives its nonnegativity. -/
theorem perp_block_scalar [Nontrivial E_perp]
    (Gmm : E_perp →ₗ[ℝ] E_perp)
    (scalarOfRealTypePerp : fsIndicator chi3' = 1 → ∃ c : ℝ, Gmm = c • LinearMap.id)
    (secondLawPerp : ∀ v : E_perp, 0 ≤ ⟪Gmm v, v⟫_ℝ) :
    ∃ Γ_perp : ℝ, 0 ≤ Γ_perp ∧ Gmm = Γ_perp • LinearMap.id := by
  obtain ⟨c, hc⟩ := scalarOfRealTypePerp fsIndicator_chi3'
  exact ⟨c, scalar_nonneg_of_psd Gmm c hc secondLawPerp, hc⟩

/-- For the parallel block assume the scalar implication and positive
semidefiniteness (Note L808). The same argument gives a nonnegative scalar. -/
theorem par_block_scalar [Nontrivial E_par]
    (Gpp : E_par →ₗ[ℝ] E_par)
    (scalarOfRealTypePar : fsIndicator chi3 = 1 → ∃ c : ℝ, Gpp = c • LinearMap.id)
    (secondLawPar : ∀ u : E_par, 0 ≤ ⟪Gpp u, u⟫_ℝ) :
    ∃ Γ_par : ℝ, 0 ≤ Γ_par ∧ Gpp = Γ_par • LinearMap.id := by
  obtain ⟨c, hc⟩ := scalarOfRealTypePar fsIndicator_chi3
  exact ⟨c, scalar_nonneg_of_psd Gpp c hc secondLawPar, hc⟩

/-- The group `Y`, its action on `E_∥ ⊕ E_⊥` and equivariance are not modelled.
The three block implications assume the conclusions of Schur's lemma for these maps
under character identities proved above. Thus each implication is equivalent to its
block conclusion. The two positive semidefiniteness hypotheses give nonnegative rates.

The Note at L808 writes "`Γ=Γ_∥ P_∥ ⊕ Γ_⊥ P_⊥,  Γ_∥,Γ_⊥≥0`".
Here the equality means the mixed blocks vanish and each diagonal block is scalar. -/
theorem two_rate [Nontrivial E_par] [Nontrivial E_perp]
    (Gpp : E_par →ₗ[ℝ] E_par) (Gpm : E_perp →ₗ[ℝ] E_par)
    (Gmp : E_par →ₗ[ℝ] E_perp) (Gmm : E_perp →ₗ[ℝ] E_perp)
    (mixedVanishOfInequivalent : charInner chi3 chi3' = 0 → Gpm = 0 ∧ Gmp = 0)
    (scalarOfRealTypePar : fsIndicator chi3 = 1 → ∃ c : ℝ, Gpp = c • LinearMap.id)
    (scalarOfRealTypePerp : fsIndicator chi3' = 1 → ∃ c : ℝ, Gmm = c • LinearMap.id)
    (secondLawPar : ∀ u : E_par, 0 ≤ ⟪Gpp u, u⟫_ℝ)
    (secondLawPerp : ∀ v : E_perp, 0 ≤ ⟪Gmm v, v⟫_ℝ) :
    (Gpm = 0 ∧ Gmp = 0) ∧
      (∃ Γ_par : ℝ, 0 ≤ Γ_par ∧ Gpp = Γ_par • LinearMap.id) ∧
      (∃ Γ_perp : ℝ, 0 ≤ Γ_perp ∧ Gmm = Γ_perp • LinearMap.id) :=
  ⟨mixed_block_vanishes Gpm Gmp mixedVanishOfInequivalent,
    par_block_scalar Gpp scalarOfRealTypePar secondLawPar,
    perp_block_scalar Gmm scalarOfRealTypePerp secondLawPerp⟩

end TwoRate

end ExistenceSystem.KL23

end
