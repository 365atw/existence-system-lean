module

public import ExistenceSystem.KL6
public import ExistenceSystem.KL7
public import ExistenceSystem.KL9
public import ExistenceSystem.KL10

/-!
# The protected direction and the proposed bridge

The first section packages four results of Kari A Light's system, keeping their
hypotheses. The second gives a proposed test for another construction. In
particular, the restoring slope belongs to the determined direction. KL6 says
that the uniform free direction is flat.

`ProposedBridge` names a question. Only the version with an additional
monotonicity hypothesis is proved here. No identification of constructions
or claim about the zeros of a specific function is assumed.
-/

@[expose] public section

noncomputable section

open InnerProductSpace
open scoped RealInnerProductSpace

namespace ExistenceSystem.ShadowProposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## Proved in the system -/

/-- The potential is invariant along the free subspace. Its mixed block vanishes
everywhere and the chosen nonzero free coordinate stays fixed along the path. -/
structure Protected (F : Submodule ℝ E) (v : E) (J : E → ℝ) (γ : ℝ → E) : Prop where
  free : v ∈ F
  nonzero : v ≠ 0
  invariant : ∀ x, ∀ w ∈ F, J (x + w) = J x
  mixed : ∀ x, ∀ w ∈ F, fderiv ℝ (fun y => fderiv ℝ J y w) x = 0
  conserved : ∀ s t, ⟪v, γ s⟫ = ⟪v, γ t⟫

/-- KL7 and KL10 apply to the same free direction. KL9 gives the field mean
under its rate and flux hypotheses. KL6 gives flatness term by term for every
closed family. No identification of the field model with the abstract flow,
or derivation of the full potential from a single term, is required. -/
theorem protected_direction [CompleteSpace E]
    {F : Submodule ℝ E} {v : E} (hv : v ∈ F) (hne : v ≠ 0)
    {J : E → ℝ} (hJ : ContDiff ℝ 1 J) (hInv : ∀ x, ∀ w ∈ F, J (x + w) = J x)
    {Γ : E →L[ℝ] E} {a : ℝ} (hsym : LinearMap.IsSymmetric (Γ : E →ₗ[ℝ] E))
    (heig : Γ v = a • v) {γ : ℝ → E}
    (hflow : ∀ t, HasDerivAt γ (-(Γ (gradient J (γ t)))) t)
    {mean flux : ℝ → ℝ} {μ : ℝ} (hrate : ∀ t, HasDerivAt mean (μ * flux t) t)
    (hflux : ∀ t, flux t = 0) :
    Protected F v J γ ∧
    (∀ s t, mean s = mean t) ∧
    (∀ {M : ℕ} (c : Fin M → Fin 6 → ℤ), (∑ m, c m) = 0 → ∀ A : ℂ,
      (∀ w, KL6.phasonTerm c A w = A) ∧
      (∀ w, fderiv ℝ (KL6.phasonTerm c A) w = 0) ∧
      (∀ k : ℕ, k ≠ 0 → iteratedFDeriv ℝ k (KL6.phasonTerm c A) = 0)) := by
  refine ⟨⟨hv, hne, hInv, ?_, ?_⟩, KL9.mean_conserved mean μ flux hrate hflux,
    fun c hc A => KL6.no_pinning c hc A⟩
  · exact fun x _ hw => KL7.mixed_hessian_block_vanishes F J hInv hJ.differentiable_one x hw
  · exact KL10.conserved_coord hJ (fun x s => hInv x _ (F.smul_mem s hv)) hsym heig hflow

/-! ## Proposed comparison with another construction -/

/-- At height `t`, start at the point representing the line and move by signed
distance parameter `r` in the determined direction `u`. Measure the derivative
of the same potential in that direction. Height and flow time are independent. -/
def response (J : E → ℝ) (base : ℝ → E) (u : E) (t r : ℝ) : ℝ :=
  fderiv ℝ J (base t + r • u) u

/-- Data to exhibit. The proposed free mean is the coordinate along `v`.
`Z` specifies which complex zeros are being tested. The last field requires an
actual link from those zeros to the response, without assuming their location. -/
structure Interface (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Z : ℂ → Prop) where
  determined : Submodule ℝ E
  free : Submodule ℝ E
  split : IsCompl determined free
  u : E
  v : E
  transverse : u ∈ determined
  transverse_ne : u ≠ 0
  J : E → ℝ
  regular : ContDiff ℝ 1 J
  path : ℝ → E
  protection : Protected free v J path
  base : ℝ → E
  balanced : ∀ t, response J base u t 0 = 0
  restoring : ∀ t, ∃ k : ℝ, 0 < k ∧ HasDerivAt (response J base u t) k 0
  zero_response : ∀ z, Z z → response J base u z.im (z.re - 1 / 2) = 0

/-- **PROPOSED bridge.** For any realization, must every specified zero lie
on the line? This is a proposition only. The slope at zero is local and does
not by itself rule out a second root, as illustrated by `r ↦ r * (1 - r)`. -/
def ProposedBridge (Z : ℂ → Prop) : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    Interface E Z → ∀ z, Z z → z.re = 1 / 2

/-- **Proved sufficient condition.** It suffices that the response never
decrease on the segment from the line to each candidate zero. Equal endpoint
values would make it constant there, contradicting the slope at the line. -/
theorem pinned_of_monotone {Z : ℂ → Prop} (S : Interface E Z)
    (hmono : ∀ z, Z z → MonotoneOn (response S.J S.base S.u z.im)
      (Set.uIcc 0 (z.re - 1 / 2))) :
    ∀ z, Z z → z.re = 1 / 2 := by
  intro z hz
  obtain ⟨k, hk, hd⟩ := S.restoring z.im
  apply sub_eq_zero.mp
  by_contra hne
  have hconst : HasDerivWithinAt (response S.J S.base S.u z.im) 0
      (Set.uIcc 0 (z.re - 1 / 2)) 0 := by
    refine (hasDerivWithinAt_const _ _ (0 : ℝ)).congr_of_mem ?_ Set.left_mem_uIcc
    intro r hr
    have h := (hmono z hz).mapsTo_uIcc hr
    rw [S.balanced, S.zero_response z hz] at h
    simpa using h
  have hu := (uniqueDiffOn_uIcc (Ne.symm hne)).uniqueDiffWithinAt Set.left_mem_uIcc
  exact hk.ne' ((hd.hasDerivWithinAt.derivWithin hu).symm.trans (hconst.derivWithin hu))

end ExistenceSystem.ShadowProposition

end

end
