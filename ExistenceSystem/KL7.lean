module

public import Mathlib
public import ExistenceSystem.KL21
public import ExistenceSystem.KL22
public import ExistenceSystem.IcosahedralRep

/-!
# KL7. The Non-Collapse Theorem

An energy invariant under translation by a subspace is constant on each of its cosets.

* `constant_on_free` and `factorsThrough_quotient` use the invariance hypothesis `hInv`.
  For differentiable energies `mixed_hessian_block_vanishes` also gives zero mixed derivative.
* `par_perp_inner_zero` gives orthogonality. `no_identity_component` computes a character
  inner product. The inference about equivariant couplings requires Schur's lemma.
* `physical_iff_phason` identifies physical and phason invariance for a single monomial.
  `no_admissible_perturbation_selects` uses physical invariance to obtain trivial phason phase.

The abstract energy and the monomial calculation are separate. No sum of physical
terms defining the energy is constructed here.

All mathematics: Kari A Light.
-/

@[expose] public section

open Real

namespace ExistenceSystem.KL7

/-! ## §1. The under-determination geometry (Note L701, reason 2, l.708)

The hypothesis `hInv` states that the energy `J` on a real normed space is invariant
under translations by vectors in `Eperp`. Section 4 treats individual monomials. -/

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (Eperp : Submodule ℝ E) (J : E → ℝ)
  (hInv : ∀ x : E, ∀ w ∈ Eperp, J (x + w) = J x)

include hInv

/-- **Note L701 ("exactly zero bits"; L703, the §3 structure reproduced).** Over the free
directions, with every other variable held fixed, `J` is *constant*: `w₀ ↦ J (x + w₀)` takes one
value on `Eperp`. "Minimization does not select w; it **under-determines** w." As a selector it
carries exactly zero bits — the minimizer set is the whole subspace, not one point. -/
theorem constant_on_free (x : E) {w₀ w₁ : E} (h₀ : w₀ ∈ Eperp) (h₁ : w₁ ∈ Eperp) :
    J (x + w₀) = J (x + w₁) := by
  rw [hInv x w₀ h₀, hInv x w₁ h₁]

/-- **Note L701 ("Every uniform w *is* a global minimizer of J … arg min_w J = E_⊥").** Fixing every
other variable (the basepoint `x`), *every* `w₀ ∈ Eperp` minimizes `w ↦ J (x + w)` over `Eperp`: the
function is constant there (`constant_on_free`), so the whole free subspace is the arg-min. This is
the §3 indifference theorem with the two-element set `{+√r,−√r}` replaced by `E_⊥` (L703). -/
theorem isMinOn_free (x : E) {w₀ : E} (h₀ : w₀ ∈ Eperp) :
    IsMinOn (fun w => J (x + w)) (Eperp : Set E) w₀ := by
  rw [isMinOn_iff]
  intro w hw
  rw [constant_on_free Eperp J hInv x h₀ hw]

/-- **Note L708 ("∂²J/∂η∂w ≡ 0 … everywhere on configuration space").** First the first-order
engine: along any free direction `w ∈ Eperp` the directional derivative of `J` vanishes at *every*
point `x`. (`t ↦ J (x + t•w)` is constant by `hInv`, so its derivative, `fderiv ℝ J x w`, is 0.) -/
theorem fderiv_free_eq_zero (hdiff : Differentiable ℝ J) (x : E) {w : E} (hw : w ∈ Eperp) :
    fderiv ℝ J x w = 0 := by
  -- `γ t = x + t • w` has derivative `w` at `0`, and `J ∘ γ` is constant (= `J x`).
  have hγ : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
    simpa using h
  have hcomp : HasDerivAt (fun t : ℝ => J (x + t • w)) (fderiv ℝ J x w) 0 := by
    have hf : HasFDerivAt J (fderiv ℝ J x) ((fun t : ℝ => x + t • w) 0) := by
      simpa using (hdiff x).hasFDerivAt
    exact hf.comp_hasDerivAt (0 : ℝ) hγ
  have hconst : HasDerivAt (fun t : ℝ => J (x + t • w)) 0 0 := by
    have hfun : (fun t : ℝ => J (x + t • w)) = fun _ : ℝ => J x := by
      funext t
      exact hInv x (t • w) (Eperp.smul_mem t hw)
    rw [hfun]
    exact hasDerivAt_const 0 (J x)
  exact hcomp.unique hconst

/-- **Note L708 ("the mixed block is zero *as a function* and not *as a value at a point*").** For a
free direction `w ∈ Eperp`, the map `x ↦ ∂_w J (x)` is identically the zero function. This is the
"as a function" half: not "it is zero at the critical point" but "it is the zero map on all of
configuration space". -/
theorem free_deriv_is_zero_fun (hdiff : Differentiable ℝ J) {w : E} (hw : w ∈ Eperp) :
    (fun x => fderiv ℝ J x w) = (0 : E → ℝ) := by
  funext x
  exact fderiv_free_eq_zero Eperp J hInv hdiff x hw

/-- **Note L708 ("∂²J/∂η∂w ≡ 0 … everywhere, not merely at the critical point").** The mixed Hessian
block with one slot in the free subspace vanishes identically: the derivative of `x ↦ ∂_w J (x)` is
the zero map at *every* `x`. Because `x ↦ ∂_w J (x)` is already the zero function
(`free_deriv_is_zero_fun`), all of its derivatives vanish — the block is zero "as a function". -/
theorem mixed_hessian_block_vanishes (hdiff : Differentiable ℝ J) (x : E) {w : E} (hw : w ∈ Eperp) :
    fderiv ℝ (fun y => fderiv ℝ J y w) x = 0 := by
  rw [free_deriv_is_zero_fun Eperp J hInv hdiff hw]
  exact fderiv_const_apply 0

/-- **Note L697 / L708 ("there is no implicit-function-theorem route from η to w; w cannot be solved
for").** The map `x ↦ ∂_w J (x)` has zero derivative everywhere (`mixed_hessian_block_vanishes`), so
the continuous linear map whose surjectivity Mathlib's implicit-function theorem would require (its
`range = ⊤` hypothesis) is the zero map, and the zero map into `ℝ` is not surjective. There is no
block to invert: the determined variable cannot be used to solve for the free one. -/
theorem no_implicit_function_route (hdiff : Differentiable ℝ J) (x : E) {w : E} (hw : w ∈ Eperp) :
    ¬ Function.Surjective (fderiv ℝ (fun y => fderiv ℝ J y w) x) := by
  rw [mixed_hessian_block_vanishes Eperp J hInv hdiff x hw]
  intro hsurj
  obtain ⟨y, hy⟩ := hsurj 1
  simp at hy

/-- **Note L708 ("J factors as J(|n|,|m|,stiff relative phases,∇w), with uniform w simply absent
from its domain of dependence").** `J` factors through the quotient `E ⧸ E_⊥`: configurations that
differ only by a free (uniform phason) vector get the same energy. The free coordinate is absent
from `J`'s domain of dependence — "it cannot see the variable." -/
theorem factorsThrough_quotient : Function.FactorsThrough J (fun x => Eperp.mkQ x) := by
  intro a b hab
  have hmem : a - b ∈ Eperp := by
    have hab' : Eperp.mkQ a = Eperp.mkQ b := hab
    rwa [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hab'
  have hba : b + (a - b) = a := by abel
  rw [← hba]
  exact hInv b (a - b) hmem

end Geometry

/-! ## §2. Reason 1 — linear-algebraic (Note L707)

"E_∥ and E_⊥ are literal orthogonal complements in ℝ⁶: AAᵀ=I, P_∥P_⊥ᵀ=0 exactly." Stated at the
generality it lives at: a subspace `Epar` of a real inner-product space and its orthogonal
complement `Eparᗮ = E_⊥`. For the concrete star, see `Icosahedral.A_mul_transpose`. -/

section Reason1

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (Epar : Submodule ℝ F)

/-- **Note L707 ("P_∥P_⊥ᵀ=0 exactly").** A determined (parallel) vector and a free (perpendicular)
vector are orthogonal: the two subspaces do not couple. -/
theorem par_perp_inner_zero {v w : F} (hv : v ∈ Epar) (hw : w ∈ Eparᗮ) :
    (inner ℝ v w) = 0 :=
  Submodule.inner_right_of_mem_orthogonal hv hw

/-- **Note L707 ("literal orthogonal complements").** The determined and free subspaces meet only in
`0`: no nonzero vector is both parallel and perpendicular. -/
theorem par_inf_perp_eq_bot : Epar ⊓ Eparᗮ = ⊥ :=
  Submodule.inf_orthogonal_eq_bot Epar

end Reason1

/-! ## §3. Reason 3 — representation-theoretic (Note L709)

"Γ₃⊗Γ₃' has character (9,−1,−1,0,1), since φ(1−φ)=φ−φ²=−1. Its inner product with the trivial
character is (1/60)[9−12−12+0+15]=0: **no identity component** … So no invariant bilinear coupling
of a parallel vector to a perpendicular vector exists."

This uses `IcosahedralRep` (its `chi3`/`chi3'` are Γ₃/Γ₃' on A₅'s five classes, `charInner`
is the (1/60)∑|class|χψ inner product). The tensor character is the product `chi3·chi3'`. -/

section Reason3

open ExistenceSystem.IcosahedralRep ExistenceSystem.Quadratic
open scoped QuadraticAlgebra

/-- The tensor character of `Γ₃⊗Γ₃'`: on each class it is the product of the two characters. -/
noncomputable def tensorChar (c : IcosaClass) : K := chi3 c * chi3' c

/-- **Note L709 ("Γ₃⊗Γ₃' has character (9,−1,−1,0,1), since φ(1−φ)=φ−φ²=−1").** The five values of
the tensor character, class by class: `3·3=9`, `ω(1−ω)=−1` (her φ(1−φ)=−1, via
`omega_mul_one_sub`), `(1−ω)ω=−1`, `0·0=0`, `(−1)(−1)=1`. -/
theorem tensorChar_values :
    tensorChar .e = 9 ∧ tensorChar .c5 = -1 ∧ tensorChar .c5sq = -1 ∧
      tensorChar .c3 = 0 ∧ tensorChar .c2 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (3 : K) * 3 = 9; norm_num
  · exact omega_mul_one_sub
  · show ((1 : K) - ω) * ω = -1; rw [mul_comm]; exact omega_mul_one_sub
  · show (0 : K) * 0 = 0; ring
  · show (-1 : K) * -1 = 1; ring

/-- "Its inner product with the trivial character is (1/60)[9−12−12+0+15]=0"
(Note L709). The proof uses `IcosahedralRep.charInner_chi3_cross`. The interpretation
as a statement about invariant couplings uses Schur's lemma beyond this calculation. -/
theorem no_identity_component : charInner tensorChar (fun _ => 1) = 0 := by
  have h : charInner tensorChar (fun _ => (1 : K)) = charInner chi3 chi3' := by
    unfold charInner tensorChar
    simp [mul_one]
  rw [h, charInner_chi3_cross]

end Reason3

/-! ## §4. Reasons 2 and 4. Closure of reciprocal indices (Note L708, L710)

Reason 2: "By the Closure Transfer Lemma the phason phase factor cancels *identically* in every
invariant of J." Reason 4: "Any admissible term … hence (Lemma 1) ∑G=0, hence perpendicular-closed,
hence w-independent."

A monomial has trivial phase under every uniform phason shift precisely when its
reciprocal indices sum to zero in `ℤ⁶`. KL22 gives the same criterion for physical
translations. -/

section Reason2and4

open ExistenceSystem.Icosahedral ExistenceSystem.KL22 Matrix

/-- The phason phase factor a single amplitude `n_G` (with `G` the lattice vector of integer
coordinates `c`) acquires under the uniform phason shift `w`: `n_G ↦ n_G e^{iπ_⊥(G)·w}`. The
π_⊥-mirror of `KL22.ampPhase`. -/
noncomputable def phasonAmpPhase (c : Fin 6 → ℤ) (w : Fin 3 → ℝ) : ℂ :=
  Complex.exp (Complex.I * (↑(piPerp (fun i => (c i : ℝ)) ⬝ᵥ w) : ℂ))

/-- The phason phase factor a monomial `∏_m n_{G_m}` acquires under the phason shift `w`: the product
of its amplitudes' phason phase factors. The π_⊥-mirror of `KL22.monoPhase`. -/
noncomputable def phasonPhase {M : ℕ} (c : Fin M → (Fin 6 → ℤ)) (w : Fin 3 → ℝ) : ℂ :=
  ∏ m, phasonAmpPhase (c m) w

/-- π_⊥ of the summed integer coordinates is the sum of the π_⊥ images: additivity of `piPerp` over
a finite family (the π_⊥-mirror of `KL22.piParallel_sum`). -/
theorem piPerp_sum {M : ℕ} (c : Fin M → (Fin 6 → ℤ)) :
    piPerp (fun i => ((∑ m, c m) i : ℝ)) = ∑ m, piPerp (fun i => (c m i : ℝ)) := by
  funext k
  simp only [piPerp, Finset.sum_apply]
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_mul]

/-- **Note L708 ("the phason phase factor cancels identically").** The product of the single-amplitude
phason phase factors collapses to one phase, driven by the total reciprocal index `∑_m G_m`. The
π_⊥-mirror of `KL22.monoPhase_eq`. -/
theorem phasonPhase_eq {M : ℕ} (c : Fin M → (Fin 6 → ℤ)) (w : Fin 3 → ℝ) :
    phasonPhase c w
      = Complex.exp (Complex.I * (↑(piPerp (fun i => ((∑ m, c m) i : ℝ)) ⬝ᵥ w) : ℂ)) := by
  unfold phasonPhase phasonAmpPhase
  rw [← Complex.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_sum,
    piPerp_sum, sum_dotProduct]

/-- "perpendicular-closed, hence w-independent" (Note L710).
By `KL22.phase_trivial_iff`, the phase is trivial for every shift exactly when the
perpendicular projection of the index sum vanishes. By `KL21.no_integer_relation_perp`,
this is equivalent to vanishing of the index sum itself. -/
theorem phasonPhase_trivial_iff_closure {M : ℕ} (c : Fin M → (Fin 6 → ℤ)) :
    (∀ w : Fin 3 → ℝ, phasonPhase c w = 1) ↔ (∑ m, c m) = 0 := by
  constructor
  · intro h
    have hperp : piPerp (fun i => ((∑ m, c m) i : ℝ)) = 0 := by
      apply (phase_trivial_iff _).mp
      intro w
      rw [← phasonPhase_eq]
      exact h w
    exact ExistenceSystem.KL21.no_integer_relation_perp _ hperp
  · intro h w
    rw [phasonPhase_eq]
    have hz : piPerp (fun i => ((∑ m, c m) i : ℝ)) = 0 := by
      rw [h]; funext k; simp [piPerp]
    exact (phase_trivial_iff _).mpr hz w

/-- **KL7 reason 2 (Note L708), the Closure Transfer Lemma at the level of the phase factors.**
Physical-translation invariance (admissibility) and phason invariance are equivalent — both are the
single closure `∑_m G_m = 0`. This is `KL21`'s "the perpendicular closure is not an extra
hypothesis; it is dragged along by the physical one", read on the monomial's two phase factors:
`KL22.admissible_iff_closure` for the physical side, `phasonPhase_trivial_iff_closure` for the
phason side. -/
theorem physical_iff_phason {M : ℕ} (c : Fin M → (Fin 6 → ℤ)) :
    (∀ u : Fin 3 → ℝ, monoPhase c u = 1) ↔ (∀ w : Fin 3 → ℝ, phasonPhase c w = 1) := by
  rw [admissible_iff_closure, phasonPhase_trivial_iff_closure]

/-- **KL7 reason 4 (Note L710): "No perturbation can reintroduce it."** Any admissible term — one
invariant under *every* physical-space translation (`KL22.admissible_iff_closure`: `∑G=0`) — is
*w-independent*: its phason phase factor is trivial for every uniform phason shift `w`. So no
admissible perturbation of `J` can depend on the uniform phason, and none can make it selectable.
The free direction cannot be reintroduced without a physical-space closure that is not a lattice
closure — and (KL20/KL21) there is none. -/
theorem no_admissible_perturbation_selects {M : ℕ} (c : Fin M → (Fin 6 → ℤ))
    (hadm : ∀ u : Fin 3 → ℝ, monoPhase c u = 1) :
    ∀ w : Fin 3 → ℝ, phasonPhase c w = 1 :=
  (physical_iff_phason c).mp hadm

end Reason2and4

end ExistenceSystem.KL7

end
