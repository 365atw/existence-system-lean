module

public import Mathlib

/-!
# KL19. Equal patch frequencies give equal energy densities

If members of a local-isomorphism class have identical patch frequencies at every range,
no finite-range interaction can rank one strictly below another.

* `energyDensity_eq_of_freq_eq` uses the finite sum defining `energyDensity`.
  `freq_eq_of_energyDensity_eq` recovers individual frequencies by testing all interactions.
* `no_better` assumes `LIClassEqualFreq` and applies the first implication at each range.

The finite patch types, frequencies and class relation are inputs. The equal-frequency
hypothesis is the premise attributed to [48, 49] in the Note. The model contains
no construction of a tiling or proof of that premise.

All mathematics: Kari A Light.
-/

@[expose] public section

namespace ExistenceSystem.KL19

open Finset

/- `Patch R` is the type of `R`-patches up to translation. **Finite local complexity** — the fact
that a configuration has only finitely many distinct `R`-patches up to translation — is carried as
`[∀ R, Fintype (Patch R)]`; it is what makes the energy density a *finite* sum (Note L716, the word
*finite*). -/
variable {Patch : ℕ → Type*} [∀ R, Fintype (Patch R)]

/-- The energy density a finite-range interaction of range `R` assigns to a configuration.

Note L716: "A finite-range interaction assigns energy **patch by patch**, so the energy **density**
of a configuration is a fixed function of its **finite**-patch frequencies." The interaction
`e : Patch R → ℝ` is its energy per `R`-patch (every many-body order of range `R` is such a
function); `freq : Patch R → ℝ` is the configuration's `R`-patch frequencies. Finite local
complexity (`Fintype (Patch R)`) makes this the finite sum `∑ p, freq p * e p`. -/
noncomputable def energyDensity {R : ℕ} (e freq : Patch R → ℝ) : ℝ :=
  ∑ p, freq p * e p

/-- Note L716, the heart: the energy density is "a fixed function of its finite-patch frequencies".
Configurations with equal finite-patch frequencies get equal energy density from every finite-range
interaction `e`. -/
theorem energyDensity_eq_of_freq_eq {R : ℕ} (e : Patch R → ℝ) {freq₁ freq₂ : Patch R → ℝ}
    (h : freq₁ = freq₂) : energyDensity e freq₁ = energyDensity e freq₂ := by
  rw [h]

/-- The sharp form of "a fixed function of its finite-patch frequencies": the finite-patch
frequencies are *exactly* what finite-range energy densities see. If two configurations are assigned
the same energy density by **every** finite-range interaction of range `R`, their `R`-patch
frequencies coincide. Hence the energy-density map does not merely factor through the frequencies —
the frequencies are a complete invariant for it. -/
theorem freq_eq_of_energyDensity_eq {R : ℕ} {freq₁ freq₂ : Patch R → ℝ}
    (h : ∀ e : Patch R → ℝ, energyDensity e freq₁ = energyDensity e freq₂) : freq₁ = freq₂ := by
  classical
  funext q
  -- Probe with the interaction `Pi.single q 1` (energy 1 on patch `q`, 0 elsewhere): its energy
  -- density on a configuration reads off that configuration's frequency of patch `q`.
  have key : ∀ f : Patch R → ℝ, energyDensity (Pi.single q (1 : ℝ)) f = f q := by
    intro f
    simp only [energyDensity]
    rw [Finset.sum_eq_single q]
    · rw [Pi.single_eq_same, mul_one]
    · intro p _ hpq; rw [Pi.single_eq_of_ne hpq, mul_zero]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  have hq := h (Pi.single q (1 : ℝ))
  rw [key freq₁, key freq₂] at hq
  exact hq

/-- Assumed equality of frequencies in one local-isomorphism class.
The Note at L714 says "every *finite* patch of one occurs in the other with identical
frequency". This is the premise attributed to Baake–Grimm [48] and
Baake–Hermisson–Pleasants [49]. The relation and frequencies are parameters. -/
def LIClassEqualFreq {W : Type*} (sameLIClass : W → W → Prop)
    (freq : W → ∀ R, Patch R → ℝ) : Prop :=
  ∀ ⦃w w' : W⦄, sameLIClass w w' → ∀ R, freq w R = freq w' R

/-- A finite-range interaction of range `R` **ranks** member `w` strictly below `w'` when it assigns
`w` the strictly smaller energy density. Note L716 / L122: "can rank the members of the family". -/
def Ranks {W : Type*} (freq : W → ∀ R, Patch R → ℝ) (R : ℕ) (e : Patch R → ℝ) (w w' : W) : Prop :=
  energyDensity e (freq w R) < energyDensity e (freq w' R)

/-- Note L716: "Equal finite-patch frequencies therefore force equal energy density." For two
members of one LI class (equal frequencies at every range, via the borrowed premise), every
finite-range interaction assigns them equal energy density. -/
theorem energyDensity_eq_of_liClass {W : Type*} {freq : W → ∀ R, Patch R → ℝ} {w w' : W}
    (hfreq : ∀ R, freq w R = freq w' R) (R : ℕ) (e : Patch R → ℝ) :
    energyDensity e (freq w R) = energyDensity e (freq w' R) :=
  energyDensity_eq_of_freq_eq e (hfreq R)

/-- Note L716 / L122: "**no finite-range Hamiltonian … can rank the members of the family … there
is no better energy to be written.**" No finite-range interaction ranks one LI-class member below
another, either way. -/
theorem not_ranks_of_liClass {W : Type*} {freq : W → ∀ R, Patch R → ℝ} {w w' : W}
    (hfreq : ∀ R, freq w R = freq w' R) (R : ℕ) (e : Patch R → ℝ) :
    ¬ Ranks freq R e w w' := by
  intro hr
  -- `Ranks …` is `energyDensity e (freq w R) < energyDensity e (freq w' R)` by definition.
  have hlt : energyDensity e (freq w R) < energyDensity e (freq w' R) := hr
  rw [energyDensity_eq_of_liClass hfreq R e] at hlt
  exact lt_irrefl _ hlt

/-- **The NO BETTER Theorem (KL19), Note L716 / L122.** Given the borrowed local-isomorphism premise
`hLI` ([48, 49], carried, never proved) and two members `w`, `w'` of one LI class (`hmem`), **no
finite-range Hamiltonian — at any range `R`, of any complexity `e` — can rank one below the
other**: each such interaction assigns them equal energy density, so neither is ranked below the
other.

"Equal finite-patch frequencies therefore force equal energy density: no finite-range Hamiltonian —
at any order, of any complexity, at any temperature — can rank the members of the family." The
premise `hLI` is the borrowed content of [48, 49]; the consequence below is hers. -/
theorem no_better {W : Type*} {sameLIClass : W → W → Prop} {freq : W → ∀ R, Patch R → ℝ}
    (hLI : LIClassEqualFreq sameLIClass freq) {w w' : W} (hmem : sameLIClass w w')
    (R : ℕ) (e : Patch R → ℝ) :
    energyDensity e (freq w R) = energyDensity e (freq w' R) ∧ ¬ Ranks freq R e w w' :=
  ⟨energyDensity_eq_of_liClass (hLI hmem) R e, not_ranks_of_liClass (hLI hmem) R e⟩

end ExistenceSystem.KL19

end
