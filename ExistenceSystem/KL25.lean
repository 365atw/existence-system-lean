module

public import Mathlib
public import ExistenceSystem.KL6
public import ExistenceSystem.KL24

/-!
# KL25. The Staircase Bounded-Barrier Theorem

Dividing a nonnegative shift `δ` into enough equal steps bounds the barrier of each step by `τδ`.

* `WallModel` assumes nonnegative area tending to infinity and nonnegative tension `τ`.
  `WallModel.wallEnergy` defines energy to be tension times strength times area.
* `staircase_bounded_barrier` assumes a positive number of sweeps at least as large as
  the area. Their strengths sum to `δ` and the barrier is `O(1)` in the sample size.
* `single_step_wall_grows` gives divergence for one sweep when `0 < τδ`.
* `intermediate_at_bulk_energy` and `intermediate_no_gradient` treat uniform shifts.

The barrier is for a single step in the schedule. The linear energy law is a model input.

All mathematics: Kari A Light.
-/

@[expose] public section

open Filter Asymptotics

namespace ExistenceSystem.KL25

/-! ## The wall-energy model (Note L741) -/

/-- The hypotheses for the staircase construction in §4.10. The area `area L`
of a wall spanning a sample of size `L` is nonnegative and grows without bound.
The tension coefficient is nonnegative. `WallModel.wallEnergy` specifies the dependence
on wall strength. No derivation from an elastic density is assumed. -/
structure WallModel where
  /-- The wall area in a sample of linear size `L`: the area a wall must span to cross the sample. -/
  area : ℕ → ℝ
  /-- A wall area is nonnegative. -/
  area_nonneg : ∀ L, 0 ≤ area L
  /-- Note L741, "**no wall … grows with the crystal**": the area a single wall must span grows
  without bound as the sample size `L → ∞`. This is what makes a *single* step's barrier diverge. -/
  area_atTop : Tendsto area atTop atTop
  /-- The wall tension coefficient `τ ≥ 0`: energy per unit area per unit wall strength. -/
  tension : ℝ
  /-- The tension coefficient is nonnegative. -/
  tension_nonneg : 0 ≤ tension

/-- Note L741, "**wall tension vanishes linearly**": a wall of strength `h` carries tension `τ·h` per
unit area — **linear** in `h`, so it vanishes linearly as `h → 0` — hence energy `τ·h·(area L)` across
a sample of linear size `L`, extensive in the wall area it spans. -/
noncomputable def WallModel.wallEnergy (m : WallModel) (h : ℝ) (L : ℕ) : ℝ :=
  m.tension * h * m.area L

/-! ## The staircase: `N` sweeps of a `δ/N` wall (Note L134, L741) -/

/-- Note L741: the shift `w ↦ w+δ` executed as `N` sweeps, each a wall of strength `δ/N`. -/
noncomputable def stepStrength (δ : ℝ) (N : ℕ) : ℝ := δ / N

/-- Note L134, "a staircase, not a single step": the `N` sweeps, each of strength `δ/N`, reconstitute
the full shift `δ`. -/
theorem stepStrength_nsmul (δ : ℝ) {N : ℕ} (hN : N ≠ 0) : (N : ℝ) * stepStrength δ N = δ := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  unfold stepStrength
  rw [mul_comm, div_mul_cancel₀ δ hN']

/-- **The staircase barrier** in a sample of linear size `L`: the maximum energy excess along the
`N`-sweep path. Note L741: "every intermediate is a perfect member of the family at bulk energy" — the
uniform states *between* sweeps have zero excess (KL6, `intermediate_at_bulk_energy`); the energy sees
the field only through its gradient (KL24, `energy_through_gradient`). So the maximum over the path is
the energy of **one** wall of strength `δ/N` crossing the sample. -/
noncomputable def WallModel.barrier (m : WallModel) (δ : ℝ) (N L : ℕ) : ℝ :=
  m.wallEnergy (stepStrength δ N) L

/-- The barrier in closed form: `τ · δ · (area L) / N`. -/
theorem barrier_eq (m : WallModel) (δ : ℝ) (N L : ℕ) :
    m.barrier δ N L = m.tension * δ * m.area L / N := by
  simp only [WallModel.barrier, WallModel.wallEnergy, stepStrength]
  ring

/-- The barrier is nonnegative (`τ, δ, area L ≥ 0`). -/
theorem barrier_nonneg (m : WallModel) {δ : ℝ} (hδ : 0 ≤ δ) (N L : ℕ) :
    0 ≤ m.barrier δ N L := by
  rw [barrier_eq]
  exact div_nonneg (mul_nonneg (mul_nonneg m.tension_nonneg hδ) (m.area_nonneg L))
    (Nat.cast_nonneg N)

/-! ## Choosing `N` with the sample size: a barrier of order one (Note L741) -/

/-- **Note L741, the heart: "choosing `N` with the sample size gives a barrier of order one".** When
the number of sweeps is chosen to keep up with the sample's wall area (`area L ≤ N`), the barrier is
bounded by `τ·δ` — a constant, independent of `L`. The `area L / N ≤ 1` cancellation is exactly the
staircase's point: `N` sweeps of `δ/N` each spread the fixed `τ·δ` over `N` walls. -/
theorem barrier_le_of_area_le (m : WallModel) {δ : ℝ} (hδ : 0 ≤ δ) {N L : ℕ}
    (hN : m.area L ≤ (N : ℝ)) : m.barrier δ N L ≤ m.tension * δ := by
  rw [barrier_eq, mul_div_assoc]
  refine mul_le_of_le_one_right (mul_nonneg m.tension_nonneg hδ) ?_
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · subst hN0
    have hle : m.area L ≤ 0 := by exact_mod_cast hN
    have : m.area L = 0 := le_antisymm hle (m.area_nonneg L)
    simp [this]
  · rw [div_le_one (by exact_mod_cast hNpos)]
    exact hN

/-- **Note L741: "a barrier of order one, independent of sample size".** With a sweep schedule
`N = N(L)` chosen to keep up with the sample's wall area (`area L ≤ N L`), the barrier is `≤ τ·δ` for
**every** sample size `L` at once — it does not grow with the crystal. -/
theorem staircase_barrier_bounded (m : WallModel) {δ : ℝ} (hδ : 0 ≤ δ)
    (N : ℕ → ℕ) (hN : ∀ L, m.area L ≤ (N L : ℝ)) :
    ∀ L, m.barrier δ (N L) L ≤ m.tension * δ :=
  fun L => barrier_le_of_area_le m hδ (hN L)

/-- **Note L741: "a barrier of order one".** The barrier, as a function of the sample size `L`, is
`O(1)` on `atTop` — bounded by a constant multiple of `1`. -/
theorem staircase_barrier_isBigO (m : WallModel) {δ : ℝ} (hδ : 0 ≤ δ)
    (N : ℕ → ℕ) (hN : ∀ L, m.area L ≤ (N L : ℝ)) :
    (fun L => m.barrier δ (N L) L) =O[atTop] fun _ => (1 : ℝ) := by
  refine isBigO_of_le' atTop (c := m.tension * δ) (fun L => ?_)
  rw [norm_one, mul_one, Real.norm_of_nonneg (barrier_nonneg m hδ (N L) L)]
  exact barrier_le_of_area_le m hδ (hN L)

/-! ## The contrast: a single step is a wall that grows with the crystal (Note L741) -/

/-- **Note L741, the contrast the staircase defeats: a single step is "a wall [that] grows with the
crystal".** Executing the whole shift in one sweep (`N = 1`) gives barrier `τ·δ·(area L)`, which — since
the wall area grows with the sample (`area_atTop`) and `τ·δ > 0` — **diverges** as `L → ∞`. The
staircase replaces this diverging single wall with `N` vanishing ones. -/
theorem single_step_wall_grows (m : WallModel) {δ : ℝ} (hτδ : 0 < m.tension * δ) :
    Tendsto (fun L => m.barrier δ 1 L) atTop atTop := by
  have hrw : (fun L => m.barrier δ 1 L) = fun L => m.tension * δ * m.area L := by
    funext L; rw [barrier_eq]; push_cast; ring
  rw [hrw]
  exact Tendsto.const_mul_atTop hτδ m.area_atTop

/-! ## Uniform intermediate states (Note L741)

KL6 gives invariance under constant shifts. KL24 gives the corresponding identity
for a finite sum of terms with zero index sum. -/

/-- **Note L741, "every intermediate is a perfect member of the family at bulk energy" (via KL6).**
Between sweeps the field is a uniform phason shift `w ↦ w + w₀`, `w₀ ∈ E_⊥`; by KL6 (the No-Pinning
Theorem) every admissible Landau term is then unchanged from its bulk value `A` — zero energy excess.
This is `KL6.phasonTerm_const`, imported. -/
theorem intermediate_at_bulk_energy {M : ℕ} (c : Fin M → (Fin 6 → ℤ))
    (h : (∑ k, c k) = 0) (A : ℂ) (w₀ : Fin 3 → ℝ) :
    KL6.phasonTerm c A w₀ = A :=
  KL6.phasonTerm_const c h A w₀

/-- **Note L745, the `q=0` scope (via KL6).** A uniform intermediate has **no gradient**, so the
elastic sector — and the mixed `K₃` phonon–phason coupling, which "vanishes identically for uniform
fields" (Note L745) — sees nothing. This is `KL6.uniform_shift_grad_zero`, imported: the gradient of a
constant field is the zero map. -/
theorem intermediate_no_gradient (w₀ : Fin 3 → ℝ) (r : Fin 3 → ℝ) :
    fderiv ℝ (fun _ : Fin 3 → ℝ => w₀) r = 0 :=
  KL6.uniform_shift_grad_zero w₀ r

/-- **The energy sees the field only through its gradient (via KL24).** By KL24 (the Gradient-Only
Divergence Lemma) the Landau part is pointwise `w`-independent; so a uniform intermediate carries no
Landau excess, and — having no gradient (`intermediate_no_gradient`) — no elastic excess either. This
is why the barrier is localized to the moving wall and the intermediates are at bulk energy. This is
`KL24.landau_pointwise_w_independent`, imported. -/
theorem energy_through_gradient {Nf : ℕ} (a : Fin Nf → ℂ)
    (c : Fin Nf → Σ M : ℕ, Fin M → (Fin 6 → ℤ)) (hadm : ∀ j, (∑ k, (c j).2 k) = 0) :
    KL24.landauScalar a c = fun _ => (∑ j, a j).re :=
  KL24.landau_pointwise_w_independent a c hadm

/-! ## KL25 — The Staircase Bounded-Barrier Theorem (Note L741) -/

/-- "choosing `N` with the sample size" (Note L741) means taking a positive
number of sweeps `N L` at least as large as `area L`. For `δ ≥ 0` in the given
`WallModel`, these sweeps add up to `δ` with "a barrier of order one, independent
of sample size". In contrast, a single sweep diverges when `0 < τδ`
(`single_step_wall_grows`). -/
theorem staircase_bounded_barrier (m : WallModel) {δ : ℝ} (hδ : 0 ≤ δ)
    (N : ℕ → ℕ) (hNpos : ∀ L, N L ≠ 0) (hN : ∀ L, m.area L ≤ (N L : ℝ)) :
    (∀ L, (N L : ℝ) * stepStrength δ (N L) = δ) ∧
      (∀ L, m.barrier δ (N L) L ≤ m.tension * δ) ∧
      ((fun L => m.barrier δ (N L) L) =O[atTop] fun _ => (1 : ℝ)) :=
  ⟨fun L => stepStrength_nsmul δ (hNpos L),
   staircase_barrier_bounded m hδ N hN,
   staircase_barrier_isBigO m hδ N hN⟩

end ExistenceSystem.KL25

end
