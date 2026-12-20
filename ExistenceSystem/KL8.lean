module

public import Mathlib
public import ExistenceSystem.KL3
public import ExistenceSystem.KL6
public import ExistenceSystem.KL7
public import ExistenceSystem.KL22

/-!
# KL8. Symmetry protection

An invariant energy is minimized at every point along a free subspace, whereas a nonzero
linear bias separates the two equal-depth branches of the quartic potential.

* `normalFormLocus_volume_zero` gives the null locus `h = 0`, `r > 0` in the parameter plane.
  `normalForm_degenerate_card` counts the two minimizers and `bias_breaks_branches`
  compares their biased energies.
* `symmetry_protection_upgrade` assumes `hInv` for an abstract energy and `hadm` for
  a reciprocal monomial. It applies KL7 to the energy and KL6, KL7 and KL22 to the
  monomial, whose phase stays trivial and whose derivatives vanish at every positive order.

The theorem does not deduce `hInv` from `hadm` or assert physical realization.

All mathematics: Kari A Light.
-/

@[expose] public section

open Real MeasureTheory

namespace ExistenceSystem.KL8

/-! ## §1. The normal-form side (§3): "where it came from" (Note L758–L765, column 1)

The indifference §3 delivers: a locus `{h=0, r>0}` of measure zero in the `(r,h)` plane, a
two-point degenerate set `{+√r,-√r}`, fine-tuned and destroyed by any bias `h ≠ 0`. See `KL3` for the potential `V` and its minimizers. -/

/-- **Note L758, column 1.** "indifference locus $\{h=0,\ r>0\}$." The genuinely indifferent locus of
the symmetric normal form, as a subset of the `(r,h)` plane (first coordinate `r`, second `h`). -/
def normalFormLocus : Set (ℝ × ℝ) := {p | p.2 = 0 ∧ 0 < p.1}

/-- **Note L759, column 1.** "measure zero in the $(r,h)$ plane." The indifferent locus `{h=0, r>0}`
is Lebesgue-null in `ℝ²`: it lies in the line `{h=0} = ℝ × {0}`, whose plane measure is `∞ · 0 = 0`.
This is the *non-generic* side of her table — in the bare normal form the indifferent case is
fine-tuned. -/
theorem normalFormLocus_volume_zero : volume normalFormLocus = 0 := by
  have hsub : normalFormLocus ⊆ (Set.univ : Set ℝ) ×ˢ ({0} : Set ℝ) := by
    intro p hp
    simp only [Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and]
    exact hp.1
  refine measure_mono_null hsub ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- **Note L763, column 1.** "degenerate set 2 points, $\{+\sqrt r,-\sqrt r\}$." The §3 degenerate
set has exactly two elements, the two branches `±√r`. Reuses `KL3.minimizers_ncard`. -/
theorem normalForm_degenerate_card (r : ℝ) (hr : 0 < r) :
    {x : ℝ | ∀ y : ℝ, KL3.V r x ≤ KL3.V r y}.ncard = 2 :=
  KL3.minimizers_ncard r hr

/-- Note L760, column 1 (A16, borrowed): the biased potential `V_h(x) = V(x) − h·x`, the cusp
unfolding `V − h x`. Only the elementary equal-depth-is-broken fact below is used; the
universal-unfolding theory (Golubitsky–Schaeffer [41], Thom [42]) is not built. -/
noncomputable def Vbias (r h x : ℝ) : ℝ := KL3.V r x - h * x

/-- **Note L760, column 1.** "status: fine-tuned; destroyed by any bias $h\ne0$." For any nonzero
bias `h` (and `r > 0`) the two ordered branches `±√r` lose their equal depth: `V_h(√r) ≠ V_h(−√r)`.
The `ℤ₂` symmetry `x ↦ −x` that made the branches equal (`KL3.V_branches`) is broken by the
exogenous term, so the indifference of §3 does not survive a perturbation — the fine-tuned side of
the upgrade. -/
theorem bias_breaks_branches (r h : ℝ) (hr : 0 < r) (hh : h ≠ 0) :
    Vbias r h (Real.sqrt r) ≠ Vbias r h (-Real.sqrt r) := by
  obtain ⟨hb1, hb2⟩ := KL3.V_branches r hr
  have hsqrt : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have key : Vbias r h (Real.sqrt r) - Vbias r h (-Real.sqrt r) = -2 * (h * Real.sqrt r) := by
    simp only [Vbias, hb1, hb2]; ring
  intro heq
  rw [heq, sub_self] at key
  have hz : h * Real.sqrt r = 0 := by linarith
  rcases mul_eq_zero.1 hz with hh0 | hs
  · exact hh hh0
  · exact hsqrt.ne' hs

/-! ## §2. The icosahedral side (§4), geometric (Note L758–L760, column 2)

The hypothesis `hInv` states that an energy `J` on a real normed space is
invariant under translations by vectors in the subspace `Eperp`. -/

section Icosahedral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (Eperp : Submodule ℝ E) (J : E → ℝ)
  (hInv : ∀ x : E, ∀ w ∈ Eperp, J (x + w) = J x)

include hInv

/-- **Note L758, column 2.** "the entire phason 3-torus, all $w\in E_\perp$"; **L759:** "full
dimension." The indifferent locus is *all* of `E_⊥`: every free vector `w₀ ∈ E_⊥` is a global
minimizer of `w ↦ J (x + w)` over `E_⊥`, so the arg-min is the whole free subspace — not a
measure-zero finite set, as in §3, but the full free direction. This is `KL7.isMinOn_free`. -/
theorem icosahedral_indifferent_full (x : E) {w₀ : E} (hw₀ : w₀ ∈ Eperp) :
    IsMinOn (fun w => J (x + w)) (Eperp : Set E) w₀ :=
  KL7.isMinOn_free Eperp J hInv x hw₀

/-- "protected by a continuous (Goldstone) symmetry of $J$." (Note L760)
The equality is exactly `hInv` applied to `x` and `w`. -/
theorem symmetry_protected (x : E) {w : E} (hw : w ∈ Eperp) : J (x + w) = J x :=
  hInv x w hw

end Icosahedral

/-! ## §3. The icosahedral side (§4), perturbative (Note L761–L762, column 2)

On the concrete carrier of KL6/KL7/KL22: a term is a monomial `∏_m n_{G_m}` carried by a finite
family `c : Fin M → (Fin 6 → ℤ)` of reciprocal indices, admissible iff it is invariant under every
physical translation (`KL22.monoPhase c u = 1` for all `u`). -/

/-- **Note L761, column 2.** "stability under perturbation: total: no admissible term can break it
(§4.8(4))." No admissible perturbation can make the uniform phason selectable: an admissible term
(invariant under every physical translation) is *w-independent* — its phason phase factor is trivial
for every uniform phason shift. This is `KL7.no_admissible_perturbation_selects` (§4.8 reason 4). -/
theorem unbreakable {M : ℕ} (c : Fin M → (Fin 6 → ℤ))
    (hadm : ∀ u : Fin 3 → ℝ, KL22.monoPhase c u = 1) :
    ∀ w : Fin 3 → ℝ, KL7.phasonPhase c w = 1 :=
  KL7.no_admissible_perturbation_selects c hadm

/-- **Note L762, column 2.** "order of the statement: an identity at **every** order (Lemma 2)." For
an admissible term, with amplitude `A`, the uniform-phason energy `w₀ ↦ A · (phason factor)` is
*strictly constant* (equal to `A` for every shift) and every iterated `w`-derivative of order `k ≥ 1`
vanishes — the No-Pinning identity holds at every order, not merely for a truncation. Admissibility
closes the indices in ℤ⁶ (`KL22.admissible_iff_closure`); `KL6.no_pinning` then applies. -/
theorem identity_at_every_order {M : ℕ} (c : Fin M → (Fin 6 → ℤ))
    (hadm : ∀ u : Fin 3 → ℝ, KL22.monoPhase c u = 1) (A : ℂ) :
    (∀ w₀ : Fin 3 → ℝ, KL6.phasonTerm c A w₀ = A)
      ∧ (∀ k : ℕ, k ≠ 0 → iteratedFDeriv ℝ k (KL6.phasonTerm c A) = 0) := by
  have h0 : (∑ m, c m) = 0 := (KL22.admissible_iff_closure c).mp hadm
  exact ⟨fun w₀ => KL6.phasonTerm_const c h0 A w₀,
         fun k hk => KL6.no_pinning_iteratedFDeriv c h0 A hk⟩

/-! ## §4. KL8 — The symmetry-protection upgrade (Note L767, the icosahedral conjunction)

"the corresponding locus is of full dimension in $E_\perp$, protected by a symmetry, unbreakable by
any admissible perturbation … an identity at every order." The four mathematical rows of column 2 in
one statement; §3's side (`normalFormLocus_volume_zero`, `normalForm_degenerate_card`,
`bias_breaks_branches`) is set beside it. -/

/-- "The theorem of §3 is unchanged; what has changed is where it lives"
(Note L767). The hypothesis `hInv` makes every free vector a minimizer and is
repeated in the second conjunct. The separate hypothesis `hadm` implies closure
of the monomial's indices. Thus its phason phase is trivial, its shifted value is
constant, and every positive-order derivative with respect to the shift vanishes. -/
theorem symmetry_protection_upgrade
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Eperp : Submodule ℝ E) (J : E → ℝ)
    (hInv : ∀ x : E, ∀ w ∈ Eperp, J (x + w) = J x) (x : E)
    {M : ℕ} (c : Fin M → (Fin 6 → ℤ))
    (hadm : ∀ u : Fin 3 → ℝ, KL22.monoPhase c u = 1) (A : ℂ) :
    (∀ w₀ ∈ Eperp, IsMinOn (fun w => J (x + w)) (Eperp : Set E) w₀)
      ∧ (∀ w ∈ Eperp, J (x + w) = J x)
      ∧ (∀ w : Fin 3 → ℝ, KL7.phasonPhase c w = 1)
      ∧ (∀ w₀ : Fin 3 → ℝ, KL6.phasonTerm c A w₀ = A)
      ∧ (∀ k : ℕ, k ≠ 0 → iteratedFDeriv ℝ k (KL6.phasonTerm c A) = 0) := by
  have h0 : (∑ m, c m) = 0 := (KL22.admissible_iff_closure c).mp hadm
  exact ⟨fun w₀ hw₀ => KL7.isMinOn_free Eperp J hInv x hw₀,
         fun w hw => hInv x w hw,
         KL7.no_admissible_perturbation_selects c hadm,
         fun w₀ => KL6.phasonTerm_const c h0 A w₀,
         fun k hk => KL6.no_pinning_iteratedFDeriv c h0 A hk⟩

end ExistenceSystem.KL8

end
