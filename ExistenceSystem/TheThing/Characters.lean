module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-!
# The quadratic characters `χ_{−4}`, `χ₅` and `χ_{−20}`

`χ_neg20_eq_mul` gives `χ_{−20}(n) = χ_{−4}(n)χ₅(n)` for every integer.
For the identity `ζ_K(s) = ζ(s) L(s, χ_{−20})` on `Re s > 1`, see
`Summit.dedekindZeta_factorization` in `SummitHalfPlane`.

All mathematics: Kari A Light.
-/

@[expose] public section

noncomputable section

open Nat

namespace ExistenceSystem.TheThing

instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

instance : NeZero (Nat.lcm 4 5) := ⟨by decide⟩

/-- `χ₅` is the quadratic character modulo `5`, with `χ₅(n) = (n / 5)`. -/
def χ₅ : DirichletCharacter ℤ 5 := quadraticChar (ZMod 5)

lemma χ₅_eq_legendre (n : ℤ) : χ₅ n = legendreSym 5 n := rfl

/-- The level of `χ_{−4} · χ₅` is `lcm 4 5 = 20`. -/
theorem χ_neg20_level : Nat.lcm 4 5 = 20 := by decide

/-- `χ_{−20} = χ_{−4} · χ₅`. -/
noncomputable def χ_neg20 : DirichletCharacter ℤ (Nat.lcm 4 5) :=
  DirichletCharacter.mul ZMod.χ₄ χ₅

/-- `(−20 / n) = (−4 / n) · (5 / n)` at every integer, as values of these characters. -/
theorem χ_neg20_eq_mul (n : ℤ) : χ_neg20 n = ZMod.χ₄ n * χ₅ n := by
  by_cases h : IsCoprime n (Nat.lcm 4 5)
  · rw [χ_neg20, DirichletCharacter.mul, MulChar.mul_apply,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' ZMod.χ₄ (Nat.dvd_lcm_left 4 5) h,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₅ (Nat.dvd_lcm_right 4 5) h]
  · have hzero : χ_neg20 n = 0 := (DirichletCharacter.apply_eq_zero_iff χ_neg20 n).mpr h
    have h4or5 : ¬ IsCoprime n (4 : ℕ) ∨ ¬ IsCoprime n (5 : ℕ) := by
      by_contra hboth
      push_neg at hboth
      have hmul : IsCoprime n ((4 : ℤ) * 5) := (IsCoprime.mul_right_iff).mpr hboth
      have hlcm : (Nat.lcm 4 5 : ℤ) = (4 : ℤ) * 5 := by decide
      exact h (hlcm ▸ hmul)
    rw [hzero]
    rcases h4or5 with h4 | h5
    · rw [(DirichletCharacter.apply_eq_zero_iff ZMod.χ₄ n).mpr h4, zero_mul]
    · rw [(DirichletCharacter.apply_eq_zero_iff χ₅ n).mpr h5, mul_zero]

/-- On integers coprime to `20`, `χ_{−4}(n) · χ₅(n) · χ_{−20}(n) = 1`. -/
theorem three_char_eq_one {n : ℤ} (h : IsCoprime n (Nat.lcm 4 5)) :
    ZMod.χ₄ n * χ₅ n * χ_neg20 n = 1 := by
  have h4 : IsCoprime n (4 : ℕ) := IsCoprime.of_isCoprime_of_dvd_right h (by
    rw [χ_neg20_level]
    decide)
  have h5 : IsCoprime n (5 : ℕ) := IsCoprime.of_isCoprime_of_dvd_right h (by
    rw [χ_neg20_level]
    decide)
  have h4s : ZMod.χ₄ n * ZMod.χ₄ n = 1 := by
    have hne : ZMod.χ₄ n ≠ 0 := (DirichletCharacter.apply_ne_zero_iff ZMod.χ₄ n).mpr h4
    rcases ZMod.isQuadratic_χ₄ n with h0 | h1 | hm
    · exact absurd h0 hne
    · simp [h1]
    · simp [hm]
  have h5s : χ₅ n * χ₅ n = 1 := by
    have hne : χ₅ n ≠ 0 := (DirichletCharacter.apply_ne_zero_iff χ₅ n).mpr h5
    rw [χ₅_eq_legendre] at hne ⊢
    have hnz : (n : ZMod 5) ≠ 0 :=
      (legendreSym.eq_zero_iff 5 n).not.mp hne
    rcases legendreSym.eq_one_or_neg_one (p := 5) hnz with h1 | hm
    · simp [h1]
    · simp [hm]
  rw [χ_neg20_eq_mul]
  calc
    ZMod.χ₄ n * χ₅ n * (ZMod.χ₄ n * χ₅ n)
        = ZMod.χ₄ n * ZMod.χ₄ n * (χ₅ n * χ₅ n) := by ring
    _ = 1 := by rw [h4s, h5s, mul_one]

/-- The complex character attached to `χ_neg20`, for the Dirichlet L-function. -/
noncomputable def χ_neg20ℂ : DirichletCharacter ℂ (Nat.lcm 4 5) :=
  χ_neg20.ringHomComp (Int.castRingHom ℂ)

/-! ## Prime arguments -/

/-- `(5 / p) = −1` when `p ≡ 3 (mod 4)` and `p ≡ 2 (mod 5)`.
This is the inert case in `ℚ(√5)`. -/
theorem legendre_five_neg_one {p : ℕ} [Fact p.Prime] (h4 : p % 4 = 3) (h5 : p % 5 = 2) :
    legendreSym p 5 = -1 := by
  have hq : p ≠ 2 := by
    intro hp
    rw [hp] at h4
    exact absurd h4 (by decide : 2 % 4 ≠ 3)
  calc
    legendreSym p 5 = legendreSym 5 (p : ℤ) :=
      legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by decide) hq
    _ = legendreSym 5 ((p : ℤ) % 5) := legendreSym.mod 5 (p : ℤ)
    _ = legendreSym 5 2 := by
      have hmod : (p : ℤ) % 5 = (2 : ℤ) := by omega
      rw [hmod]
    _ = ZMod.χ₈ 5 := legendreSym.at_two (by decide : (5 : ℕ) ≠ 2)
    _ = -1 := rfl

/-- `χ_{−20}(p) = 1` for a prime congruent to 3 modulo 4 and 2 modulo 5.
The splitting law is `Summit.splitting_of_χ`. -/
theorem χ_neg20_split {p : ℕ} [Fact p.Prime] (h4 : p % 4 = 3) (h5 : p % 5 = 2) :
    χ_neg20 (p : ℤ) = 1 := by
  have hχ4 : ZMod.χ₄ (p : ℤ) = -1 := by
    have hmod : (p : ℤ) % 4 = 3 := by omega
    exact ZMod.χ₄_int_three_mod_four hmod
  have hχ5 : χ₅ (p : ℤ) = -1 := by
    rw [χ₅_eq_legendre]
    calc
      legendreSym 5 (p : ℤ) = legendreSym p 5 :=
        (legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by decide)
          (by intro hp; rw [hp] at h4; exact absurd h4 (by decide : 2 % 4 ≠ 3))).symm
      _ = -1 := legendre_five_neg_one h4 h5
  rw [χ_neg20_eq_mul, hχ4, hχ5]
  decide

end ExistenceSystem.TheThing
