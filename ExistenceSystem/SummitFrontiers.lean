module

public import ExistenceSystem.SummitStrip
public import Mathlib

/-!
# Three formulations of the strip condition

All mathematics: Kari A Light. Grades nothing; claims no RH; proves no RH.

* For any real sequence satisfying `LiCriterion`, nonnegativity from index 1
  is equivalent to `stripZeroFree`. The coefficients of ξ_K are not defined here.
* A symmetric operator with the specified eigenvalues suffices for `stripZeroFree`.
  The proof starts with an operator and a correspondence.
* Given finite sets of zeros through every height, counting the same number
  on the line as in the entire set at every height is equivalent to `stripZeroFree`.

Each proof uses `stripZeroFree_iff_zeroLine`.
-/

@[expose] public section

noncomputable section

open Complex

open scoped Classical

namespace ExistenceSystem.Summit

/-! ## The strip condition and nontrivial zeros

A zero in the open strip `1/2 < Re s < 1` is nontrivial and cannot lie on the
critical line. The converse uses reflection in `zeroLine_of_stripZeroFree`. -/

/-- The report's "local rule": every nontrivial zero of `ζ(s) L(s, χ_{−20})` lies on `Re = 1/2`.
Distinct from `dirichletZeroLine`, which is the zero line of the `L`-factor alone. -/
def ZeroLine : Prop := ∀ s : ℂ, NontrivialZero s → s.re = 1 / 2

/-- The strip clause is exactly "every nontrivial zero on the line". Fully proved. -/
theorem stripZeroFree_iff_zeroLine : stripZeroFree ↔ ZeroLine := by
  constructor
  · intro hfree s hs
    exact zeroLine_of_stripZeroFree hfree hs
  · intro h s hlo hhi hz
    have hs1 : s ≠ 1 := by
      rintro rfl
      rw [one_re] at hhi
      exact absurd hhi (lt_irrefl 1)
    have htriv : ¬ ∃ n : ℕ, s = -((n : ℂ) + 1) := by
      rintro ⟨n, rfl⟩
      simp only [neg_re, add_re, natCast_re, one_re] at hlo
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hre : s.re = 1 / 2 := h s ⟨hz, hs1, htriv⟩
    linarith

/-! ## Positivity of a sequence

The motivation is the Keiper–Li sequence for the completed ξ_K. The criterion
of Li (1997) and Bombieri–Lagarias (1999) is cited here and is not formalized.
Even with such a criterion, proving nonnegativity for every positive index
of the intended sequence remains a separate problem. -/

/-- Nonnegativity of a real sequence from index 1. The intended example is
the sequence of Keiper–Li coefficients of ξ_K, which is not defined here. -/
def LiPositive (lam : ℕ → ℝ) : Prop := ∀ n : ℕ, 1 ≤ n → 0 ≤ lam n

/-- A hypothesis on an arbitrary real sequence `lam`. It asserts the equivalence
between `LiPositive lam` and the two conditions on the factors of ζ_K.
No definition relates `lam` to ξ_K in this module. -/
def LiCriterion (lam : ℕ → ℝ) : Prop :=
  LiPositive lam ↔ RiemannHypothesis ∧ dirichletZeroLine

/-- For a sequence satisfying `LiCriterion`, compose its assumed equivalence
with `stripZeroFree_iff`. -/
theorem liPositive_iff_stripZeroFree {lam : ℕ → ℝ} (hBL : LiCriterion lam) :
    LiPositive lam ↔ stripZeroFree :=
  hBL.trans stripZeroFree_iff.symm

/-- Given `LiCriterion lam`, nonnegativity from index 1 forces the zero line. -/
theorem zeroLine_of_liPositive {lam : ℕ → ℝ} (hBL : LiCriterion lam) (h : LiPositive lam) :
    ZeroLine :=
  stripZeroFree_iff_zeroLine.1 ((liPositive_iff_stripZeroFree hBL).1 h)

/-! ## The Hilbert–Pólya correspondence

The operator and its eigenvectors are inputs. Symmetry gives real eigenvalues,
so the points `1/2 + γ·i` have real part `1/2`. -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Every nontrivial zero has the form `1/2 + γ·i` for some eigenvalue `γ`
of `T`. The eigenvalue is initially complex. The definition requires a
nonzero eigenvector for each zero. -/
def HilbertPolyaCorrespondence (T : E →ₗ[ℂ] E) : Prop :=
  ∀ s : ℂ, NontrivialZero s →
    ∃ (γ : ℂ) (v : E), v ≠ 0 ∧ T v = γ • v ∧ s = (1 / 2 : ℂ) + γ * Complex.I

/-- For a symmetric operator, `conj_eigenvalue_eq_self` makes every
eigenvalue in the correspondence real. -/
theorem zeroLine_of_hilbertPolya {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric)
    (hcorr : HilbertPolyaCorrespondence T) : ZeroLine := by
  intro s hs
  obtain ⟨γ, v, hv, hTv, hs_eq⟩ := hcorr s hs
  have hev : Module.End.HasEigenvalue T γ :=
    Module.End.hasEigenvalue_of_hasEigenvector
      (⟨Module.End.mem_eigenspace_iff.2 hTv, hv⟩ : Module.End.HasEigenvector T γ v)
  have him : γ.im = 0 := Complex.conj_eq_iff_im.1 (hT.conj_eigenvalue_eq_self hev)
  have hhalf : (1 / 2 : ℂ).re = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_re _
  rw [hs_eq, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, him, hhalf]
  ring

/-- A symmetric operator with this correspondence suffices for the strip condition. -/
theorem stripZeroFree_of_hilbertPolya {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric)
    (hcorr : HilbertPolyaCorrespondence T) : stripZeroFree :=
  stripZeroFree_iff_zeroLine.2 (zeroLine_of_hilbertPolya hT hcorr)

/-! ## Counting zeros by height

For each real `T`, count distinct nontrivial zeros with `|Im s| ≤ T`.
Filtering by `Re s = 1/2` removes at least one point if the set contains an
off-line zero. This argument uses no asymptotic formula or multiplicities. -/

/-- A finite set at each height together with its exact membership criterion.
The caller supplies these sets and the proof of finiteness implicit in them. -/
structure ZeroCount where
  /-- The nontrivial zeros of height `≤ T`, as a finite set. -/
  zeros : ℝ → Finset ℂ
  /-- `zeros T` is exactly the nontrivial zeros `s` with `|Im s| ≤ T`. -/
  mem_zeros : ∀ (T : ℝ) (s : ℂ), s ∈ zeros T ↔ (NontrivialZero s ∧ |s.im| ≤ T)

namespace ZeroCount

variable (zc : ZeroCount)

/-- The number of distinct nontrivial zeros with `|Im s| ≤ T`. -/
def N (T : ℝ) : ℕ := (zc.zeros T).card

/-- The number of these zeros with real part `1/2`. -/
def N₀ (T : ℝ) : ℕ := ((zc.zeros T).filter (fun s => s.re = 1 / 2)).card

/-- Open statement. Assumed where named as a hypothesis.

At every height the count on the line equals the total count. -/
def CountsAgree : Prop := ∀ T : ℝ, zc.N₀ T = zc.N T

/-- Filtering the set by real part can only decrease its cardinality. -/
theorem N₀_le_N (T : ℝ) : zc.N₀ T ≤ zc.N T :=
  Finset.card_filter_le _ _

end ZeroCount

/-- Equality at all heights is equivalent to the zero line. For the forward
direction, take the height `T = |Im s|` of the zero under consideration. -/
theorem countsAgree_iff_zeroLine (zc : ZeroCount) : zc.CountsAgree ↔ ZeroLine := by
  show (∀ T, zc.N₀ T = zc.N T) ↔ ZeroLine
  constructor
  · intro h s hs
    by_contra hne
    set T : ℝ := |s.im| with hT
    have hmem : s ∈ zc.zeros T := (zc.mem_zeros T s).2 ⟨hs, le_refl _⟩
    have hsub : (zc.zeros T).filter (fun w => w.re = 1 / 2) ⊂ zc.zeros T :=
      Finset.filter_ssubset.2 ⟨s, hmem, hne⟩
    have hlt : zc.N₀ T < zc.N T := Finset.card_lt_card hsub
    rw [h T] at hlt
    exact lt_irrefl _ hlt
  · intro h T
    apply congrArg Finset.card
    apply Finset.filter_true_of_mem
    intro s hsmem
    exact h s ((zc.mem_zeros T s).1 hsmem).1

/-- For the supplied finite sets, equality of counts at all heights is
equivalent to `stripZeroFree`. -/
theorem countsAgree_iff_stripZeroFree (zc : ZeroCount) : zc.CountsAgree ↔ stripZeroFree :=
  (countsAgree_iff_zeroLine zc).trans stripZeroFree_iff_zeroLine.symm

/-- Equality of counts is equivalent to the conjunction of the two conditions
on the factors of ζ_K. -/
theorem countsAgree_iff_RH (zc : ZeroCount) :
    zc.CountsAgree ↔ RiemannHypothesis ∧ dirichletZeroLine :=
  (countsAgree_iff_stripZeroFree zc).trans stripZeroFree_iff

end ExistenceSystem.Summit

end

end
