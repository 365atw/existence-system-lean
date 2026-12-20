module

public import Mathlib
public import ExistenceSystem.KL21
public import ExistenceSystem.KL22

/-!
# KL6. The No-Pinning Theorem

A monomial acquires phase 1 under every uniform phason shift exactly when its reciprocal
indices sum to zero in ℤ⁶.

* `monoPhasePerp_eq` writes the product phase using the sum of perpendicular projections.
* `phason_invariant_iff_closure` uses KL21 to pass from perpendicular closure to integer closure.
* `no_pinning` takes a closing tuple of indices and a fixed amplitude. It proves that
  the shifted term is constant and every positive-order derivative vanishes.
* `elastic_uniform_invariant` handles the gradient of a field after a constant shift.

These statements concern individual terms and gradients. They do not model fluctuations
of an entire physical system.

All mathematics: Kari A Light.
-/

@[expose] public section

open Real Matrix

namespace ExistenceSystem.KL6

open ExistenceSystem.Icosahedral ExistenceSystem.KL21 ExistenceSystem.KL22

/-! ## The phason shift as a unit-modulus phase on the amplitudes (Note L661, items 1–2) -/

/-- Note L661: "n_i ↦ n_i e^{iQ_i^⊥·w₀}." The phase factor a single amplitude `n_G`, with `G` the
lattice vector of integer coordinates `c`, acquires under a uniform phason shift `w ↦ w+w₀`,
`w₀ ∈ E_⊥`. The π_⊥ mirror of `KL22.ampPhase`. -/
noncomputable def ampPhasePerp (c : Fin 6 → ℤ) (w₀ : Fin 3 → ℝ) : ℂ :=
  Complex.exp (Complex.I * (↑(piPerp (fun i => (c i : ℝ)) ⬝ᵥ w₀) : ℂ))

/-- **Note L661, items 1–2.** "moduli are untouched by pure phase factors." The phason factor has
modulus one, so the quadratic terms a₁∑|n_i|², a₂∑|m_a|² and the quartics b₁…b₅ built from |n_i|²,
|m_a|² only are unchanged. -/
theorem ampPhasePerp_norm (c : Fin 6 → ℤ) (w₀ : Fin 3 → ℝ) : ‖ampPhasePerp c w₀‖ = 1 := by
  unfold ampPhasePerp
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Items 1–2, product form: an amplitude scaled by the phason factor keeps its modulus — the
quadratic/quartic data `|n_G|` is invariant under the shift. -/
theorem norm_mul_ampPhasePerp (c : Fin 6 → ℤ) (w₀ : Fin 3 → ℝ) (z : ℂ) :
    ‖ampPhasePerp c w₀ * z‖ = ‖z‖ := by
  rw [norm_mul, ampPhasePerp_norm, one_mul]

/-! ## The monomial acquires the product factor (Note L666) -/

/-- Note L666: a monomial `∏_m n_{G_m}`, carried by the finite family `c` of reciprocal indices,
acquires the product of its amplitudes' phason factors under the uniform shift. π_⊥ mirror of
`KL22.monoPhase`. -/
noncomputable def monoPhasePerp {M : ℕ} (c : Fin M → (Fin 6 → ℤ)) (w₀ : Fin 3 → ℝ) : ℂ :=
  ∏ m, ampPhasePerp (c m) w₀

/-- π_⊥ of the summed integer coordinates is the sum of the π_⊥ images: additivity of `piPerp` over
a finite family. π_⊥ mirror of `KL22.piParallel_sum`. -/
theorem piPerp_sum {M : ℕ} (c : Fin M → (Fin 6 → ℤ)) :
    piPerp (fun i => ((∑ m, c m) i : ℝ)) = ∑ m, piPerp (fun i => (c m i : ℝ)) := by
  funext k
  simp only [piPerp, Finset.sum_apply]
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_mul]

/-- **Note L665.** "acquires exp[i(Q_i^⊥+Q_j^⊥−S_a^⊥)·w₀]." The product of single-amplitude phason
factors collapses to one phase, driven by the total reciprocal index `∑_m G_m`. π_⊥ mirror of
`KL22.monoPhase_eq`. -/
theorem monoPhasePerp_eq {M : ℕ} (c : Fin M → (Fin 6 → ℤ)) (w₀ : Fin 3 → ℝ) :
    monoPhasePerp c w₀
      = Complex.exp (Complex.I * (↑(piPerp (fun i => ((∑ m, c m) i : ℝ)) ⬝ᵥ w₀) : ℂ)) := by
  unfold monoPhasePerp ampPhasePerp
  rw [← Complex.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_sum, piPerp_sum, sum_dotProduct]

/-! ## The arithmetic step: π_⊥(∑ G_m)=0 ⟺ ∑ G_m=0 in ℤ⁶ (Note L665, via KL21) -/

/-- **Note L665, "the same relation holds in E_⊥".** The perpendicular projection of the total
reciprocal index vanishes iff the integer closure holds: physical closure is dragged to perpendicular
closure (KL21, `no_integer_relation_perp`). π_⊥ mirror of `KL22.piParallel_zero_iff_closure`. -/
theorem piPerp_zero_iff_closure {M : ℕ} (c : Fin M → (Fin 6 → ℤ)) :
    piPerp (fun i => ((∑ m, c m) i : ℝ)) = 0 ↔ (∑ m, c m) = 0 := by
  constructor
  · intro h
    exact no_integer_relation_perp _ h
  · intro h
    funext k
    rw [h]
    simp [piPerp]

/-! ## Items 3–4: the admissible cubics are left strictly invariant (Note L665–666) -/

/-- **Note L665–666, items 3–4.** "Factor = e^{i0}=1. **Unchanged.**" A monomial term whose
reciprocal indices close exactly in ℤ⁶ (`∑_m G_m = 0`, KL22's admissibility criterion) is left
strictly invariant by *every* uniform phason shift: its acquired factor is 1. The 60 signed mixed
triads (T₁) and the 20-per-sub-shell pure triads (T₂) are admissible, hence unchanged. -/
theorem admissible_phason_invariant {M : ℕ} (c : Fin M → (Fin 6 → ℤ)) (h : (∑ m, c m) = 0)
    (w₀ : Fin 3 → ℝ) : monoPhasePerp c w₀ = 1 := by
  rw [monoPhasePerp_eq]
  exact (KL22.phase_trivial_iff _).mpr ((piPerp_zero_iff_closure c).mpr h) w₀

/-- **KL6, items 3–4 (the full equivalence).** A monomial term `∏_m n_{G_m}` is invariant under
*every* uniform phason shift `w ↦ w+w₀`, `w₀ ∈ E_⊥`, iff its reciprocal indices close exactly in ℤ⁶.
For parallel shifts see `KL22.admissible_iff_closure`. -/
theorem phason_invariant_iff_closure {M : ℕ} (c : Fin M → (Fin 6 → ℤ)) :
    (∀ w₀ : Fin 3 → ℝ, monoPhasePerp c w₀ = 1) ↔ (∑ m, c m) = 0 := by
  constructor
  · intro hw
    apply (piPerp_zero_iff_closure c).mp
    apply (KL22.phase_trivial_iff _).mp
    intro w₀
    rw [← monoPhasePerp_eq]
    exact hw w₀
  · intro h w₀
    exact admissible_phason_invariant c h w₀

/-! ## Item 5: the elastic sector sees only gradients, and a uniform shift has none (Note L667) -/

/-- **Note L667, item 5.** "For constant w₀, ∂_k w₀=0." The gradient of a uniform phason value is the
zero map: a constant field has no gradient, so every phason term of `f_el` and the K₃ phonon–phason
coupling — built from gradients of `w` only — vanish identically for a uniform shift. -/
theorem uniform_shift_grad_zero (w₀ : Fin 3 → ℝ) (r : Fin 3 → ℝ) :
    fderiv ℝ (fun _ : Fin 3 → ℝ => w₀) r = 0 :=
  fderiv_const_apply w₀

/-- **Note L667, item 5 (invariance form).** A uniform phason shift `w ↦ w+w₀` leaves every gradient
of the phason field untouched — `∇(w+w₀)=∇w` — so every elastic density built from those gradients,
and the K₃ coupling, is **unchanged**. Here `wfield : ℝ³ → ℝ³` is the phason field in position. -/
theorem elastic_uniform_invariant (wfield : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (w₀ : Fin 3 → ℝ)
    (r : Fin 3 → ℝ) :
    fderiv ℝ (fun x => wfield x + w₀) r = fderiv ℝ wfield r :=
  fderiv_add_const w₀

/-! ## The boxed derivative corollary: every derivative in w vanishes (Note L669–671) -/

/-- The uniform-shift energy of an admissible term: its base value `A` (the monomial `∏_m n_{G_m}` at
`w`) carried by the phason factor, as a function of the uniform shift `w₀ ∈ E_⊥`. This is `J`
restricted to the uniform (q=0) phason sector, written as a function of `w₀`. -/
noncomputable def phasonTerm {M : ℕ} (c : Fin M → (Fin 6 → ℤ)) (A : ℂ) (w₀ : Fin 3 → ℝ) : ℂ :=
  A * monoPhasePerp c w₀

/-- **Note L669, "J(w+w₀)=J(w)".** An admissible term is *strictly* constant in the uniform phason
shift: equal to its base value `A` for every `w₀`. -/
theorem phasonTerm_const {M : ℕ} (c : Fin M → (Fin 6 → ℤ)) (h : (∑ m, c m) = 0) (A : ℂ)
    (w₀ : Fin 3 → ℝ) : phasonTerm c A w₀ = A := by
  rw [phasonTerm, admissible_phason_invariant c h w₀, mul_one]

/-- **Note L669–671, boxed, k=1: ∂J/∂w|_uniform ≡ 0.** The Fréchet derivative of an admissible term
in the uniform phason shift vanishes everywhere. -/
theorem no_pinning_fderiv {M : ℕ} (c : Fin M → (Fin 6 → ℤ)) (h : (∑ m, c m) = 0) (A : ℂ)
    (w₀ : Fin 3 → ℝ) : fderiv ℝ (phasonTerm c A) w₀ = 0 := by
  have hconst : phasonTerm c A = fun _ => A := by
    funext x; exact phasonTerm_const c h A x
  rw [hconst]
  exact fderiv_const_apply A

/-- **Note L669–671, boxed, all k≥1: ∂^k J/∂w^k|_uniform ≡ 0.** Every iterated Fréchet derivative of
order `k ≥ 1` of an admissible term in the uniform phason shift vanishes identically — "at every
order". -/
theorem no_pinning_iteratedFDeriv {M : ℕ} (c : Fin M → (Fin 6 → ℤ)) (h : (∑ m, c m) = 0) (A : ℂ)
    {k : ℕ} (hk : k ≠ 0) : iteratedFDeriv ℝ k (phasonTerm c A) = 0 := by
  have hconst : phasonTerm c A = fun _ => A := by
    funext x; exact phasonTerm_const c h A x
  rw [hconst]
  exact iteratedFDeriv_const_of_ne hk A

/-! ## The one-line calculation: every summand carries the zero vector (Note L675, L677) -/

/-- **Note L675.** "π_⊥(∑_{G∈T} G) = … π_⊥(0) = 0." For an admissible closure the perpendicular
coefficient vector that the derivative brings down is exactly the zero vector. -/
theorem perp_coefficient_zero {M : ℕ} (c : Fin M → (Fin 6 → ℤ)) (h : (∑ m, c m) = 0) :
    piPerp (fun i => ((∑ m, c m) i : ℝ)) = 0 :=
  (piPerp_zero_iff_closure c).mpr h

/-- **Note L677.** "Every summand carries the **zero vector** as its coefficient — *before* any
evaluation of sin(·), *before* any stationarity condition, *before* any temperature is chosen."
Whatever real scalar amplitude/phase `2C η₁η₂η₃ sin Θ_T` multiplies the perpendicular coefficient of
an admissible summand, that summand is zero. -/
theorem summand_zero {M : ℕ} (c : Fin M → (Fin 6 → ℤ)) (h : (∑ m, c m) = 0) (coeff : ℝ) :
    coeff • piPerp (fun i => ((∑ m, c m) i : ℝ)) = 0 := by
  rw [perp_coefficient_zero c h, smul_zero]

/-! ## KL6 — The No-Pinning Theorem (Note L661–671, the boxed statement) -/

/-- The No-Pinning Theorem (Note L661–L671). For a term with amplitude `A` and
index sum zero, the perpendicular phase cancels by KL21. The term therefore has
constant value `A`. Its first derivative and all iterated derivatives of positive
order vanish. This is the termwise meaning of "every derivative in w vanishes
identically, at every order, amplitude and temperature". -/
theorem no_pinning {M : ℕ} (c : Fin M → (Fin 6 → ℤ)) (h : (∑ m, c m) = 0) (A : ℂ) :
    (∀ w₀, phasonTerm c A w₀ = A) ∧
      (∀ w₀, fderiv ℝ (phasonTerm c A) w₀ = 0) ∧
      (∀ k : ℕ, k ≠ 0 → iteratedFDeriv ℝ k (phasonTerm c A) = 0) :=
  ⟨fun w₀ => phasonTerm_const c h A w₀,
   fun w₀ => no_pinning_fderiv c h A w₀,
   fun _ hk => no_pinning_iteratedFDeriv c h A hk⟩

end ExistenceSystem.KL6

end
