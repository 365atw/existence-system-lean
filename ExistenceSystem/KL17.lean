module

public import Mathlib
public import ExistenceSystem.KL23

/-!
# KL17. The Isotropic One-Ratio Theorem

Under the three hypotheses of `isotropic_one_ratio`, an inflation preserves the
two summands and acts by a scalar on each.

* `preserves_splitting` applies the character orthogonality identity from KL23.
* `par_block_scalar` and `perp_block_scalar` apply the two indicator identities from KL23.
* `same_ratio_every_direction` evaluates a scalar endomorphism on an arbitrary vector.

Each block hypothesis assumes the conclusion of Schur's lemma for the given maps
once a proved character identity holds. The group, its action and equivariance are absent.
The module specifies neither an integral inflation matrix nor the values of the two ratios.

All mathematics: Kari A Light.
-/

@[expose] public section

namespace ExistenceSystem.KL17

open ExistenceSystem.IcosahedralRep
open ExistenceSystem.KL23
open ExistenceSystem.Quadratic
open scoped QuadraticAlgebra

section OneRatio

variable {E_par : Type*} [AddCommGroup E_par] [Module ℝ E_par]
variable {E_perp : Type*} [AddCommGroup E_perp] [Module ℝ E_perp]

/-- For these two maps, assume the vanishing implication of Schur's lemma
(Note L811). `inequivalent` supplies its premise `charInner chi3 chi3' = 0`. -/
theorem preserves_splitting
    (Mpm : E_perp →ₗ[ℝ] E_par) (Mmp : E_par →ₗ[ℝ] E_perp)
    (mixedVanishOfInequivalent : charInner chi3 chi3' = 0 → Mpm = 0 ∧ Mmp = 0) :
    Mpm = 0 ∧ Mmp = 0 :=
  mixedVanishOfInequivalent inequivalent

/-- Apply the scalar implication assumed for `Mpp` to `KL23.fsIndicator_chi3`
(Note L558, L819). -/
theorem par_block_scalar
    (Mpp : E_par →ₗ[ℝ] E_par)
    (scalarOfRealTypePar : fsIndicator chi3 = 1 → ∃ c : ℝ, Mpp = c • LinearMap.id) :
    ∃ c_par : ℝ, Mpp = c_par • LinearMap.id :=
  scalarOfRealTypePar fsIndicator_chi3

/-- Apply the scalar implication assumed for `Mmm` to `KL23.fsIndicator_chi3'`
(Note L558, L819). -/
theorem perp_block_scalar
    (Mmm : E_perp →ₗ[ℝ] E_perp)
    (scalarOfRealTypePerp : fsIndicator chi3' = 1 → ∃ c : ℝ, Mmm = c • LinearMap.id) :
    ∃ c_perp : ℝ, Mmm = c_perp • LinearMap.id :=
  scalarOfRealTypePerp fsIndicator_chi3'

/-- The group `Y`, its action on `E_∥ ⊕ E_⊥` and equivariance are not modelled.
Each of the three hypotheses about the blocks gives the corresponding conclusion
of Schur's lemma for these maps once a character identity holds. Since KL23 proves
each identity, each hypothesis is equivalent to its block conclusion.

"One theorem, two operators" (Note L819). Here the inflation has one scalar on each
summand. The theorem places no sign restriction on either scalar. -/
theorem isotropic_one_ratio
    (Mpp : E_par →ₗ[ℝ] E_par) (Mpm : E_perp →ₗ[ℝ] E_par)
    (Mmp : E_par →ₗ[ℝ] E_perp) (Mmm : E_perp →ₗ[ℝ] E_perp)
    (mixedVanishOfInequivalent : charInner chi3 chi3' = 0 → Mpm = 0 ∧ Mmp = 0)
    (scalarOfRealTypePar : fsIndicator chi3 = 1 → ∃ c : ℝ, Mpp = c • LinearMap.id)
    (scalarOfRealTypePerp : fsIndicator chi3' = 1 → ∃ c : ℝ, Mmm = c • LinearMap.id) :
    (Mpm = 0 ∧ Mmp = 0) ∧
      (∃ c_par : ℝ, Mpp = c_par • LinearMap.id) ∧
      (∃ c_perp : ℝ, Mmm = c_perp • LinearMap.id) :=
  ⟨preserves_splitting Mpm Mmp mixedVanishOfInequivalent,
    par_block_scalar Mpp scalarOfRealTypePar,
    perp_block_scalar Mmm scalarOfRealTypePerp⟩

/-- **"The same ratio in every direction, and no axis is privileged" (Note L558/L819).** The scalar
restriction `M|_{E_∥} = c·𝟙` says every vector `u ∈ E_∥` is scaled by the one ratio `c`: "every
direction" is "every vector of the subspace". -/
theorem same_ratio_every_direction (Mpp : E_par →ₗ[ℝ] E_par)
    (hscalar : ∃ c : ℝ, Mpp = c • LinearMap.id) :
    ∃ c_par : ℝ, ∀ u : E_par, Mpp u = c_par • u := by
  obtain ⟨c, hc⟩ := hscalar
  exact ⟨c, fun u => by rw [hc]; simp⟩

end OneRatio

end ExistenceSystem.KL17

end
