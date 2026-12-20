module

public import ExistenceSystem.TheThing
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Prime splitting and the product ζ(s) L(s, χ_{−20})

All mathematics: Kari A Light.

`splitting_of_χ` classifies the primes of ℚ(√−5). The primes 2 and 5 ramify.
For the remaining primes, the values 1 and −1 of χ_{−20} distinguish split
from inert primes.

`SummitHalfPlane` uses that classification to prove `halfPlane_holds`, the
factorization of the Dedekind zeta series on `1 < Re s`. On ℂ ∖ {1}, the
product gives the unique continuation of the series (`continuation_unique`
in `SummitStrip`). This distinction matters because Mathlib defines
`dedekindZeta` by its series.

The summit is not proved. `rh_one_piece` is conditional on `Frontier`. The reduced
summit is `rh_one_piece_strip` in `SummitStrip`, conditional only on `stripZeroFree`.

Kari describes one candidate approach as “tangential extrapolation at the
entropy-static-face dimension.” The final section states `TangentialExtrapolation`.
No theorem uses it.
-/

@[expose] public section

noncomputable section

open scoped Real nonZeroDivisors

open Ideal NumberField

namespace ExistenceSystem.Summit

open ExistenceSystem.TheThing

/-! ## The character on odd primes -/

theorem χ_neg20_two : χ_neg20 (2 : ℤ) = 0 := by
  rw [DirichletCharacter.apply_eq_zero_iff, χ_neg20_level]
  intro ⟨a, b, hab⟩
  have hab' : a * 2 + b * 20 = 1 := by simpa using hab
  omega

theorem χ_neg20_five : χ_neg20 (5 : ℤ) = 0 := by
  rw [DirichletCharacter.apply_eq_zero_iff, χ_neg20_level]
  intro ⟨a, b, hab⟩
  have hab' : a * 5 + b * 20 = 1 := by simpa using hab
  omega

theorem χ_neg20_eq_legendre_negFive {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) :
    χ_neg20 (p : ℤ) = legendreSym p (-5) := by
  by_cases h5 : p = 5
  · have hχ5 : χ_neg20 (p : ℤ) = 0 := by
      rw [show (p : ℤ) = 5 by exact_mod_cast h5]
      exact χ_neg20_five
    rw [hχ5]
    subst h5
    have hz : ((-5 : ℤ) : ZMod 5) = 0 := by
      norm_num
      exact ZMod.natCast_self 5
    exact ((legendreSym.eq_zero_iff 5 (-5)).2 hz).symm
  · rw [χ_neg20_eq_mul, χ₅_eq_legendre, legendreSym.at_neg hodd]
    have hrec : legendreSym p 5 = legendreSym 5 (p : ℤ) :=
      legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by decide) hodd
    rw [hrec]
    congr 1

/-- On a prime, `χ_{−20}` is `0`, `1`, or `-1`. -/
theorem χ_neg20_trichotomy {p : ℕ} [Fact p.Prime] :
    χ_neg20 (p : ℤ) = 0 ∨ χ_neg20 (p : ℤ) = 1 ∨ χ_neg20 (p : ℤ) = -1 := by
  by_cases h0 : χ_neg20 (p : ℤ) = 0
  · exact Or.inl h0
  · right
    have hmul : χ_neg20 (p : ℤ) = ZMod.χ₄ (p : ℤ) * χ₅ (p : ℤ) := χ_neg20_eq_mul (p : ℤ)
    have h4ne : ZMod.χ₄ (p : ℤ) ≠ 0 := by
      intro h
      apply h0
      rw [hmul, h, zero_mul]
    have h5ne : χ₅ (p : ℤ) ≠ 0 := by
      intro h
      apply h0
      rw [hmul, h, mul_zero]
    have h4 : ZMod.χ₄ (p : ℤ) = 1 ∨ ZMod.χ₄ (p : ℤ) = -1 := by
      rcases ZMod.isQuadratic_χ₄ (p : ℤ) with h0' | h1 | hm
      · exact absurd h0' h4ne
      · exact Or.inl h1
      · exact Or.inr hm
    have h5 : χ₅ (p : ℤ) = 1 ∨ χ₅ (p : ℤ) = -1 := by
      rw [χ₅_eq_legendre] at h5ne ⊢
      have hnz : ((p : ℤ) : ZMod 5) ≠ 0 := fun hz =>
        h5ne ((legendreSym.eq_zero_iff 5 (p : ℤ)).2 hz)
      exact legendreSym.eq_one_or_neg_one (p := 5) hnz
    have hval : ZMod.χ₄ (p : ℤ) * χ₅ (p : ℤ) = 1 ∨ ZMod.χ₄ (p : ℤ) * χ₅ (p : ℤ) = -1 := by
      rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5
      · left; rw [h4, h5]; norm_num
      · right; rw [h4, h5]; norm_num
      · right; rw [h4, h5]; norm_num
      · left; rw [h4, h5]; norm_num
    rw [hmul]
    exact hval

lemma χ_neg20_int (n : ℤ) : χ_neg20ℂ n = (χ_neg20 n : ℂ) := by
  rw [χ_neg20ℂ, MulChar.ringHomComp_apply]
  simp

theorem χ_neg20ℂ_odd : DirichletCharacter.Odd χ_neg20ℂ := by
  rw [DirichletCharacter.Odd, χ_neg20ℂ, MulChar.ringHomComp_apply]
  have h4 : ZMod.χ₄ (-1 : ℤ) = -1 := ZMod.χ₄_int_three_mod_four (by decide)
  have h5 : χ₅ (-1 : ℤ) = 1 := by
    rw [χ₅_eq_legendre, legendreSym.at_neg_one (p := 5) (by decide)]
    exact ZMod.χ₄_nat_one_mod_four (by decide)
  have hmul : χ_neg20 (-1 : ℤ) = -1 := by
    rw [χ_neg20_eq_mul, h4, h5]
    decide
  have : χ_neg20 (-1 : ZMod (Nat.lcm 4 5)) = χ_neg20 (-1 : ℤ) := rfl
  rw [this, hmul]
  norm_num

theorem χ_neg20ℂ_ne_one : χ_neg20ℂ ≠ 1 := by
  intro h
  have hodd : (1 : DirichletCharacter ℂ (Nat.lcm 4 5)) (-1) = -1 := by
    simpa [DirichletCharacter.Odd, h] using χ_neg20ℂ_odd
  rw [MulChar.one_apply (isUnit_one.neg)] at hodd
  exact absurd hodd (by norm_num)

/-! ## Coordinates used by the splitting law -/

lemma pairO_int (n : ℤ) : pairO n 0 = n := by
  apply RingOfIntegers.ext
  rw [coe_pairO, map_zero, zero_mul, add_zero]
  exact (map_intCast (algebraMap (𝓞 K) K) n).symm

lemma pair_add (a b c d : ℤ) : pairO a b + pairO c d = pairO (a + c) (b + d) := by
  apply RingOfIntegers.ext
  rw [coe_pairO]
  simp only [map_add, coe_pairO]
  ring_nf

lemma pair_smul (n a b : ℤ) : (n : 𝓞 K) * pairO a b = pairO (n * a) (n * b) := by
  apply RingOfIntegers.ext
  rw [coe_pairO]
  simp only [map_mul, coe_pairO, map_intCast]
  have hn : (n : K) = algebraMap ℤ K n := (map_intCast (algebraMap ℤ K) n).symm
  rw [hn]
  ring_nf

lemma pair_nsmul (n : ℕ) (a b : ℤ) :
    (n : 𝓞 K) * pairO a b = pairO ((n : ℤ) * a) ((n : ℤ) * b) := by
  rw [show (n : 𝓞 K) = ((n : ℤ) : 𝓞 K) from (Int.cast_natCast n).symm]
  exact pair_smul (n : ℤ) a b

lemma δO_eq_pair : δO = pairO 0 1 := by
  apply RingOfIntegers.ext
  rw [coe_δO, coe_pairO, map_zero, map_one, one_mul, zero_add]

lemma eq_two_or_five_of_dvd_twenty {p : ℕ} (hp : Nat.Prime p) (h : p ∣ 20) : p = 2 ∨ p = 5 := by
  have h20 : p ∣ 2 * 10 := by simpa using h
  rcases hp.dvd_mul.mp h20 with h2 | h10
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2)
  · rcases hp.dvd_mul.mp (by simpa using h10 : p ∣ 2 * 5) with h2 | h5
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 h5)

/-! ## Ramified primes `2` and `5` -/

theorem two_ramifies :
    χ_neg20 (2 : ℤ) = 0 ∧ p₂.IsPrime ∧ Ideal.absNorm p₂ = 2 ∧ p₂ ^ 2 = Ideal.span {(2 : 𝓞 K)} := by
  refine ⟨χ_neg20_two, ?_, absNorm_p₂, p₂_sq⟩
  exact isPrime_of_irreducible_absNorm (by
    rw [absNorm_p₂]
    exact (Nat.irreducible_iff_nat_prime 2).mpr Nat.prime_two)

theorem five_ramifies :
    χ_neg20 (5 : ℤ) = 0 ∧ (Ideal.span {δO}).IsPrime ∧
      Ideal.absNorm (Ideal.span {δO}) = 5 ∧
      Ideal.span {δO} ^ 2 = Ideal.span {(5 : 𝓞 K)} := by
  refine ⟨χ_neg20_five, ?_, ?_, ?_⟩
  · exact isPrime_of_irreducible_absNorm (by
      rw [absNorm_span_singleton, δO_eq_pair, intNorm_pair]
      have : ((0 : ℤ) ^ 2 + 5 * (1 : ℤ) ^ 2).natAbs = 5 := by decide
      rw [this]
      exact (Nat.irreducible_iff_nat_prime 5).mpr Nat.prime_five)
  · rw [absNorm_span_singleton, δO_eq_pair, intNorm_pair]
    decide
  · rw [pow_two, span_singleton_mul_span_singleton]
    have hsq : δO * δO = -5 := by rw [← pow_two, δO_sq]
    rw [hsq]
    exact span_singleton_neg (x := (5 : 𝓞 K))

/-! ## No ideal of norm `p` when `χ(p) = -1` -/

private lemma ne_two_and_ne_five_of_χ_ne_zero {p : ℕ} (hχ : χ_neg20 (p : ℤ) ≠ 0) :
    p ≠ 2 ∧ p ≠ 5 := by
  constructor
  · intro h
    exact hχ (by simpa [h] using χ_neg20_two)
  · intro h
    exact hχ (by simpa [h] using χ_neg20_five)

/-- If `χ(p) = -1`, neither `p` nor `2p` is a norm. Reducing the norm equation modulo
`p` would give a square root of `−5`, unless both coordinates were multiples of `p`. -/
lemma not_norm_mul_prime {p : ℕ} [Fact p.Prime] (hχ : χ_neg20 (p : ℤ) = -1)
    {k : ℤ} (hk : k = 1 ∨ k = 2) {a b : ℤ} (h : a ^ 2 + 5 * b ^ 2 = k * (p : ℤ)) :
    False := by
  have hp : Nat.Prime p := Fact.out
  obtain ⟨hodd, hnot5⟩ := ne_two_and_ne_five_of_χ_ne_zero (p := p) (by rw [hχ]; decide)
  have hleg : legendreSym p (-5) = -1 := by
    rw [← χ_neg20_eq_legendre_negFive hodd, hχ]
  by_cases hb : (p : ℤ) ∣ b
  · have hpa : (p : ℤ) ∣ a := by
      have hsum : (p : ℤ) ∣ a ^ 2 + 5 * b ^ 2 := by
        rw [h]
        exact dvd_mul_left _ _
      have hb2 : (p : ℤ) ∣ b ^ 2 := dvd_pow hb two_ne_zero
      have h5b : (p : ℤ) ∣ 5 * b ^ 2 := dvd_mul_of_dvd_right hb2 _
      have hpa2 : (p : ℤ) ∣ a ^ 2 := (dvd_add_right h5b).mp (by simpa [add_comm] using hsum)
      have hnat : p ∣ a.natAbs ^ 2 := by
        obtain ⟨c, hc⟩ := hpa2
        have habs := congrArg Int.natAbs hc
        rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at habs
        exact ⟨c.natAbs, habs⟩
      have hdiv : p ∣ a.natAbs := hp.dvd_of_dvd_pow hnat
      rcases Int.natAbs_eq a with ha | ha
      · rw [ha]
        exact_mod_cast hdiv
      · rw [ha]
        exact dvd_neg.mpr (by exact_mod_cast hdiv)
    have hsq : (p : ℤ) ^ 2 ∣ a ^ 2 + 5 * b ^ 2 := by
      refine dvd_add ?_ ?_
      · exact pow_dvd_pow_of_dvd hpa 2
      · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hb 2) _
    rw [h] at hsq
    have hcancel : (p : ℤ) ∣ k := by
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      obtain ⟨t, ht⟩ := hsq
      have : k * p = p * (p * t) := by simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using ht
      have : k = p * t := mul_left_cancel₀ hp0 (by simpa [mul_comm, mul_assoc] using this)
      exact ⟨t, this⟩
    rcases hk with rfl | rfl
    · obtain ⟨t, ht⟩ := hcancel
      rcases Int.eq_one_or_neg_one_of_mul_eq_one ht.symm with hp1 | hp1
      · exact hp.ne_one (by exact_mod_cast hp1)
      · have : (0 : ℤ) < p := by exact_mod_cast hp.pos
        linarith
    · have hp2 : (p : ℤ) ∣ 2 := hcancel
      have : p ∣ 2 := by exact_mod_cast hp2
      exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
  · have hb0 : (b : ZMod p) ≠ 0 := by
      intro hz
      exact hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).1 hz)
    have hcong : (a : ZMod p) ^ 2 + (5 : ZMod p) * (b : ZMod p) ^ 2 = 0 := by
      have : ((a ^ 2 + 5 * b ^ 2 : ℤ) : ZMod p) = 0 := by
        rw [h, Int.cast_mul, Int.cast_natCast]
        simp
      simpa [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using this
    have ha2 : (a : ZMod p) ^ 2 = -((5 : ZMod p) * (b : ZMod p) ^ 2) :=
      eq_neg_of_add_eq_zero_left hcong
    have hsquare : ((-5 : ℤ) : ZMod p) = ((a : ZMod p) * (b : ZMod p)⁻¹) ^ 2 := by
      have hb2 : (b : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 hb0
      have hdiv : (a : ZMod p) ^ 2 * ((b : ZMod p) ^ 2)⁻¹ = -((5 : ZMod p)) := by
        rw [ha2, neg_mul, mul_assoc, mul_inv_cancel₀ hb2, mul_one]
      calc
        ((-5 : ℤ) : ZMod p) = -((5 : ZMod p)) := by simp
        _ = (a : ZMod p) ^ 2 * ((b : ZMod p) ^ 2)⁻¹ := by rw [← hdiv]
        _ = ((a : ZMod p) * (b : ZMod p)⁻¹) ^ 2 := by rw [mul_pow, inv_pow]
    have hnz5 : ((-5 : ℤ) : ZMod p) ≠ 0 := by
      intro hz
      have hdvd : (p : ℤ) ∣ -5 := (ZMod.intCast_zmod_eq_zero_iff_dvd (-5) p).1 hz
      have hdvd' : (p : ℤ) ∣ 5 := dvd_neg.mp hdvd
      have : p ∣ 5 := by exact_mod_cast hdvd'
      exact hnot5 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 this)
    have hone : legendreSym p (-5) = 1 :=
      (legendreSym.eq_one_iff (p := p) (a := -5) hnz5).2
        ⟨(a : ZMod p) * (b : ZMod p)⁻¹, by simpa [pow_two] using hsquare⟩
    exact absurd (hone.symm.trans hleg) (by decide : (1 : ℤ) ≠ -1)

lemma no_ideal_of_absNorm_eq_p {p : ℕ} [Fact p.Prime] (hχ : χ_neg20 (p : ℤ) = -1)
    (I : Ideal (𝓞 K)) : Ideal.absNorm I ≠ p := by
  intro hN
  have hp : Nat.Prime p := Fact.out
  have hmem : I ∈ (Ideal (𝓞 K))⁰ :=
    absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by
      rw [hN]
      exact hp.ne_zero)
  rcases class_eq_one_or_p₂ (ClassGroup.mk0 ⟨I, hmem⟩) with h1 | hp₂
  · have hprinc : I.IsPrincipal := (ClassGroup.mk0_eq_one_iff hmem).mp h1
    let α : 𝓞 K := Submodule.IsPrincipal.generator I
    have hspan : Ideal.span {α} = I := Submodule.IsPrincipal.span_singleton_generator I
    have hnat : (Algebra.norm ℤ α).natAbs = p := by
      rw [← hN, ← hspan, absNorm_span_singleton]
    have hnorm : Algebra.norm ℤ α = (p : ℤ) := by
      calc
        Algebra.norm ℤ α = |(Algebra.norm ℤ α)| := (abs_of_nonneg (norm_nonneg α)).symm
        _ = ((Algebra.norm ℤ α).natAbs : ℤ) := (Int.natCast_natAbs _).symm
        _ = p := by exact_mod_cast hnat
    have hnorm' : (intA α) ^ 2 + 5 * (intB α) ^ 2 = (1 : ℤ) * p := by
      rw [← intNorm_pair, ← coe_eq_pair, hnorm, one_mul]
    exact not_norm_mul_prime hχ (Or.inl rfl) hnorm'
  · have hImem : I * p₂ ∈ (Ideal (𝓞 K))⁰ :=
      absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by
        rw [map_mul, hN, absNorm_p₂]
        exact mul_ne_zero hp.ne_zero (by decide))
    have hclass : ClassGroup.mk0 ⟨I * p₂, hImem⟩ = 1 := by
      have heq : (⟨I, hmem⟩ * ⟨p₂, p₂_mem⟩ : (Ideal (𝓞 K))⁰) = ⟨I * p₂, hImem⟩ := by
        apply Subtype.ext
        rw [Submonoid.coe_mul]
      rw [← heq, map_mul, hp₂, ← pow_two, p₂_class_sq]
    have hprinc : (I * p₂).IsPrincipal := (ClassGroup.mk0_eq_one_iff hImem).mp hclass
    let α : 𝓞 K := Submodule.IsPrincipal.generator (I * p₂)
    have hspan : Ideal.span {α} = I * p₂ :=
      Submodule.IsPrincipal.span_singleton_generator (I * p₂)
    have hnat : (Algebra.norm ℤ α).natAbs = 2 * p := by
      have habs : Ideal.absNorm (I * p₂) = 2 * p := by
        rw [map_mul, hN, absNorm_p₂]
        ring
      rw [← habs, ← hspan, absNorm_span_singleton]
    have hnorm : Algebra.norm ℤ α = (2 * p : ℤ) := by
      calc
        Algebra.norm ℤ α = |(Algebra.norm ℤ α)| := (abs_of_nonneg (norm_nonneg α)).symm
        _ = ((Algebra.norm ℤ α).natAbs : ℤ) := (Int.natCast_natAbs _).symm
        _ = 2 * p := by exact_mod_cast hnat
    have hnorm' : (intA α) ^ 2 + 5 * (intB α) ^ 2 = (2 : ℤ) * p := by
      rw [← intNorm_pair, ← coe_eq_pair, hnorm]
    exact not_norm_mul_prime hχ (Or.inr rfl) hnorm'

/-- The norm of `(p)` is `p²`, so both proper factors of a factorization have norm `p`. -/
private lemma absNorm_eq_prime_of_mul_eq_span {p : ℕ} [Fact p.Prime] {A B : Ideal (𝓞 K)}
    (hmul : A * B = Ideal.span {(p : 𝓞 K)}) (hA : A ≠ ⊤) (hB : B ≠ ⊤) :
    Ideal.absNorm A = p ∧ Ideal.absNorm B = p := by
  have hp : Nat.Prime p := Fact.out
  apply (hp.mul_eq_prime_sq_iff (mt absNorm_eq_one_iff.mp hA) (mt absNorm_eq_one_iff.mp hB)).mp
  rw [← map_mul, hmul, absNorm_span_natCast, RingOfIntegers.rank, finrank_K]

/-- Without an ideal of norm `p`, the ideal `(p)` admits no proper factorization. -/
lemma span_prime_of_no_norm_p {p : ℕ} [Fact p.Prime]
    (hno : ∀ I : Ideal (𝓞 K), Ideal.absNorm I ≠ p) :
    (Ideal.span {(p : 𝓞 K)}).IsPrime := by
  have hp : Nat.Prime p := Fact.out
  have hirr : Irreducible (Ideal.span {(p : 𝓞 K)}) := by
    rw [irreducible_iff]
    refine ⟨?_, ?_⟩
    · rw [_root_.Ideal.isUnit_iff, ← absNorm_eq_one_iff, absNorm_span_natCast,
        RingOfIntegers.rank, finrank_K]
      exact (Nat.one_lt_pow (by decide : 2 ≠ 0) hp.one_lt).ne'
    · intro A B hAB
      rw [_root_.Ideal.isUnit_iff, _root_.Ideal.isUnit_iff]
      by_contra! h
      exact hno A (absNorm_eq_prime_of_mul_eq_span hAB.symm h.1 h.2).1
  exact isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr)

/-! ## Split primes -/

lemma exists_small_sqrt {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) (h5 : p ≠ 5)
    (hleg : legendreSym p (-5) = 1) :
    ∃ t : ℕ, t ≤ (p - 1) / 2 ∧ (t : ZMod p) ^ 2 = ((-5 : ℤ) : ZMod p) ∧ 0 < t := by
  have hp : Nat.Prime p := Fact.out
  have hnz : ((-5 : ℤ) : ZMod p) ≠ 0 := by
    intro hz
    have hdvd : (p : ℤ) ∣ -5 := (ZMod.intCast_zmod_eq_zero_iff_dvd (-5) p).1 hz
    have hdvd' : (p : ℤ) ∣ 5 := dvd_neg.mp hdvd
    have : p ∣ 5 := by exact_mod_cast hdvd'
    exact h5 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 this)
  obtain ⟨u, hu⟩ := (legendreSym.eq_one_iff (p := p) (a := -5) hnz).1 hleg
  have hu0 : u ≠ 0 := by
    intro h0
    apply hnz
    simpa [h0] using hu.symm
  have : NeZero u := ⟨hu0⟩
  have hval : (-u).val = p - u.val := ZMod.val_neg_of_ne_zero u
  have hsum : u.val + (-u).val = p := by
    rw [hval]
    have := ZMod.val_lt u
    omega
  have hle : u.val ≤ (p - 1) / 2 ∨ (-u).val ≤ (p - 1) / 2 := by
    by_contra h
    push Not at h
    have : p + 1 ≤ u.val + (-u).val := by
      have h1 : (p - 1) / 2 + 1 ≤ u.val := Nat.succ_le_of_lt h.1
      have h2 : (p - 1) / 2 + 1 ≤ (-u).val := Nat.succ_le_of_lt h.2
      have hadd := Nat.add_le_add h1 h2
      have hodd' : p % 2 = 1 := (hp.mod_two_eq_one_iff_ne_two).2 hodd
      omega
    omega
  rcases hle with hle | hle
  · refine ⟨u.val, hle, ?_, ?_⟩
    · rw [ZMod.natCast_zmod_val, pow_two]
      simpa [pow_two] using hu.symm
    · have : u.val ≠ 0 := by
        intro h0
        apply hu0
        exact (ZMod.val_eq_zero u).mp h0
      omega
  · refine ⟨(-u).val, hle, ?_, ?_⟩
    · calc
        ((-u).val : ZMod p) ^ 2 = (-u) ^ 2 := by rw [ZMod.natCast_zmod_val]
        _ = u ^ 2 := by rw [neg_sq]
        _ = ((-5 : ℤ) : ZMod p) := by simpa [pow_two] using hu.symm
    · have : (-u).val ≠ 0 := by
        intro h0
        apply hu0
        exact neg_eq_zero.mp ((ZMod.val_eq_zero (-u)).mp h0)
      omega

/-- Choosing the small positive root makes the cofactor `m = (t² + 5)/p`
strictly between `0` and `p`, hence coprime to `p`. -/
private lemma exists_sqrt_neg_five_cofactor {p : ℕ} [Fact p.Prime]
    (hodd : p ≠ 2) (h5 : p ≠ 5) (hleg : legendreSym p (-5) = 1) :
    ∃ t m : ℕ, t ^ 2 + 5 = p * m ∧ Nat.Coprime p m ∧ ¬ p ∣ t := by
  have hp : Nat.Prime p := Fact.out
  obtain ⟨t, hsmall, hsqrt, ht⟩ := exists_small_sqrt hodd h5 hleg
  have hdvd : p ∣ t ^ 2 + 5 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, hsqrt]
    simp
  obtain ⟨m, hm⟩ := hdvd
  have hm_pos : 0 < m := Nat.pos_of_mul_pos_left (by rw [← hm]; omega : 0 < p * m)
  have hm_lt : m < p := by
    have hbound : (2 * t + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) _
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    rw [← hm]
    nlinarith
  exact ⟨t, m, hm, hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm_pos hm_lt),
    Nat.not_dvd_of_pos_of_lt ht (by omega)⟩

/-- The ideal `(p, t + ε√−5)` for the two choices `ε = ±1`. -/
private def splitIdeal (p t : ℕ) (ε : ℤ) : Ideal (𝓞 K) :=
  Ideal.span {(p : 𝓞 K), pairO (t : ℤ) ε}

private lemma pairO_mul_conj_eq_natCast_mul {p t m : ℕ} (hm : t ^ 2 + 5 = p * m) :
    pairO (t : ℤ) 1 * pairO (t : ℤ) (-1) = (p : 𝓞 K) * (m : 𝓞 K) := by
  rw [mul_pair_conj, one_pow, mul_one, show (t : ℤ) ^ 2 + 5 = p * (m : ℤ) by exact_mod_cast hm]
  simp

/-- Each generator product lies in `(p)`. In the other direction, the product contains
`p²` and `pm`, so Bézout's identity puts `p` in the product. -/
private lemma splitIdeal_mul_eq_span {p t m : ℕ} (hm : t ^ 2 + 5 = p * m)
    (hcop : Nat.Coprime p m) :
    splitIdeal p t 1 * splitIdeal p t (-1) = Ideal.span {(p : 𝓞 K)} := by
  have hprod := pairO_mul_conj_eq_natCast_mul hm
  apply le_antisymm
  · unfold splitIdeal
    rw [span_pair_mul_span_pair, span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact mul_mem_right _ _ (mem_span_singleton_self _)
    · exact mul_mem_right _ _ (mem_span_singleton_self _)
    · exact mul_mem_left _ _ (mem_span_singleton_self _)
    · rw [hprod]
      exact mul_mem_right _ _ (mem_span_singleton_self _)
  · rw [span_singleton_le_iff_mem]
    obtain ⟨a, b, hab⟩ := hcop.cast (R := 𝓞 K)
    have hpm : (p : 𝓞 K) * (m : 𝓞 K) ∈ splitIdeal p t 1 * splitIdeal p t (-1) := by
      rw [← hprod]
      exact mul_mem_mul (subset_span (by simp)) (subset_span (by simp))
    have hpp : (p : 𝓞 K) * (p : 𝓞 K) ∈ splitIdeal p t 1 * splitIdeal p t (-1) :=
      mul_mem_mul (subset_span (by simp)) (subset_span (by simp))
    have hcomb : (p : 𝓞 K) = a * (p * p) + b * (p * m) := by
      calc
        (p : 𝓞 K) = (a * p + b * m) * p := by rw [hab, one_mul]
        _ = _ := by ring
    rw [hcomb]
    exact add_mem (mul_mem_left _ _ hpp) (mul_mem_left _ _ hpm)

/-- The coefficient of `√−5` in an element of `(p)` must be a multiple of `p`. -/
private lemma pairO_not_mem_span_natCast {p : ℕ} {a b : ℤ} (hb : ¬ (p : ℤ) ∣ b) :
    pairO a b ∉ Ideal.span {(p : 𝓞 K)} := by
  intro hmem
  obtain ⟨r, hr⟩ := mem_span_singleton.mp hmem
  rw [coe_eq_pair r, pair_nsmul] at hr
  have hB := congrArg intB hr
  rw [intB_pair, intB_pair] at hB
  exact hb ⟨intB r, hB⟩

/-- If one factor were the unit ideal, the other factor's generator `t + ε√−5`
would belong to `(p)`. -/
private lemma ne_top_of_mul_splitIdeal {p t : ℕ} {ε : ℤ} {I : Ideal (𝓞 K)}
    (hprod : I * splitIdeal p t ε = Ideal.span {(p : 𝓞 K)}) (hε : ¬ (p : ℤ) ∣ ε) :
    I ≠ ⊤ := by
  intro h
  rw [h, Ideal.top_mul] at hprod
  apply pairO_not_mem_span_natCast (a := t) hε
  rw [← hprod]
  exact subset_span (by simp)

/-- If the ideals coincided, their common ideal would contain `p` and `2t`,
hence also `1`. -/
private lemma splitIdeal_ne {p t : ℕ} [Fact p.Prime] (hodd : p ≠ 2) (ht : ¬ p ∣ t)
    (hproper : splitIdeal p t 1 ≠ ⊤) :
    splitIdeal p t 1 ≠ splitIdeal p t (-1) := by
  have hp : Nat.Prime p := Fact.out
  have hcop : Nat.Coprime p (2 * t) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    rcases hp.dvd_mul.mp hd with h2 | h
    · exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2)
    · exact ht h
  intro heq
  have hsum : ((2 * t : ℕ) : 𝓞 K) ∈ splitIdeal p t 1 := by
    have h₁ : pairO t 1 ∈ splitIdeal p t 1 := subset_span (by simp)
    have h₂ : pairO t (-1) ∈ splitIdeal p t 1 := by
      rw [heq]
      exact subset_span (by simp)
    have h := add_mem h₁ h₂
    rw [pair_add, add_neg_cancel, pairO_int] at h
    simpa [two_mul] using h
  have hp_mem : (p : 𝓞 K) ∈ splitIdeal p t 1 := subset_span (by simp)
  obtain ⟨a, b, hab⟩ := hcop.cast (R := 𝓞 K)
  apply hproper
  rw [eq_top_iff_one, ← hab]
  exact add_mem (mul_mem_left _ _ hp_mem) (mul_mem_left _ _ hsum)

/-- When `χ(p) = 1`, take `t` with `t² ≡ −5 (mod p)`. The two distinct primes
`(p, t + √−5)` and `(p, t − √−5)` have norm `p` and product `(p)`. -/
theorem split_of_χ_one {p : ℕ} [Fact p.Prime] (hχ : χ_neg20 (p : ℤ) = 1) :
    ∃ 𝔮 𝔮' : Ideal (𝓞 K), 𝔮.IsPrime ∧ 𝔮'.IsPrime ∧ 𝔮 ≠ 𝔮' ∧
      Ideal.absNorm 𝔮 = p ∧ Ideal.absNorm 𝔮' = p ∧ 𝔮 * 𝔮' = Ideal.span {(p : 𝓞 K)} := by
  have hp : Nat.Prime p := Fact.out
  obtain ⟨hodd, h5⟩ := ne_two_and_ne_five_of_χ_ne_zero (p := p) (by rw [hχ]; decide)
  obtain ⟨t, m, hm, hcop, ht⟩ := exists_sqrt_neg_five_cofactor hodd h5
    ((χ_neg20_eq_legendre_negFive hodd).symm.trans hχ)
  have hprod := splitIdeal_mul_eq_span hm hcop
  have hp1 : ¬ (p : ℤ) ∣ 1 := by exact_mod_cast hp.not_dvd_one
  have hleft := ne_top_of_mul_splitIdeal hprod (mt dvd_neg.mp hp1)
  have hright := ne_top_of_mul_splitIdeal ((mul_comm _ _).trans hprod) hp1
  obtain ⟨hN, hN'⟩ := absNorm_eq_prime_of_mul_eq_span hprod hleft hright
  have hirr := (Nat.irreducible_iff_nat_prime p).mpr hp
  exact ⟨_, _, isPrime_of_irreducible_absNorm (hN.symm ▸ hirr),
    isPrime_of_irreducible_absNorm (hN'.symm ▸ hirr), splitIdeal_ne hodd ht hleft, hN, hN', hprod⟩

theorem inert_of_χ_neg {p : ℕ} [Fact p.Prime] (hχ : χ_neg20 (p : ℤ) = -1) :
    (Ideal.span {(p : 𝓞 K)}).IsPrime ∧ ¬ ∃ I : Ideal (𝓞 K), Ideal.absNorm I = p := by
  refine ⟨?_, ?_⟩
  · exact span_prime_of_no_norm_p (no_ideal_of_absNorm_eq_p hχ)
  · intro ⟨I, hI⟩
    exact no_ideal_of_absNorm_eq_p hχ I hI

/-- Odd primes split, stay inert, or ramify with `χ_{−20}`. `2` and `5` are the ramified squares. -/
theorem splitting_of_χ {p : ℕ} [Fact p.Prime] :
    (χ_neg20 (p : ℤ) = 0 ∧ ∃ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime ∧ Ideal.absNorm 𝔭 = p ∧
      𝔭 ^ 2 = Ideal.span {(p : 𝓞 K)}) ∨
    (χ_neg20 (p : ℤ) = 1 ∧ ∃ 𝔮 𝔮' : Ideal (𝓞 K), 𝔮.IsPrime ∧ 𝔮'.IsPrime ∧ 𝔮 ≠ 𝔮' ∧
      Ideal.absNorm 𝔮 = p ∧ Ideal.absNorm 𝔮' = p ∧ 𝔮 * 𝔮' = Ideal.span {(p : 𝓞 K)}) ∨
    (χ_neg20 (p : ℤ) = -1 ∧ (Ideal.span {(p : 𝓞 K)}).IsPrime ∧
      ¬ ∃ I : Ideal (𝓞 K), Ideal.absNorm I = p) := by
  have hnot : ¬ IsCoprime (p : ℤ) (Nat.lcm 4 5) → p ∣ 20 := by
    intro h
    rw [χ_neg20_level] at h
    have hcop : ¬ Nat.Coprime p 20 := by
      intro hc
      exact h hc.isCoprime
    exact (Nat.Prime.dvd_iff_not_coprime (Fact.out : Nat.Prime p)).2 hcop
  rcases χ_neg20_trichotomy (p := p) with h0 | h1 | hm
  · left
    have hpdiv : p ∣ 20 := hnot ((DirichletCharacter.apply_eq_zero_iff χ_neg20 (p : ℤ)).1 h0)
    rcases eq_two_or_five_of_dvd_twenty (Fact.out) hpdiv with rfl | rfl
    · obtain ⟨hχ, hprime, hnorm, hsq⟩ := two_ramifies
      exact ⟨hχ, ⟨p₂, hprime, hnorm, hsq⟩⟩
    · obtain ⟨hχ, hprime, hnorm, hsq⟩ := five_ramifies
      exact ⟨hχ, ⟨Ideal.span {δO}, hprime, hnorm, hsq⟩⟩
  · right
    left
    exact ⟨h1, split_of_χ_one h1⟩
  · right
    right
    obtain ⟨hprime, hno⟩ := inert_of_χ_neg hm
    exact ⟨hm, hprime, hno⟩

/-! ## The product `ζ(s) L(s, χ_{−20})` -/

/-- The meromorphic product `ζ(s) L(s, χ_{−20})`. On `1 < Re s` this is `ζ_K`
only if `halfPlane` holds. -/
def zetaProduct (s : ℂ) : ℂ :=
  riemannZeta s * DirichletCharacter.LFunction χ_neg20ℂ s

/-- A zero of the product that is not the pole `s = 1` and not a negative integer.
Negative even integers are the trivial zeros of `ζ`; negative odd integers are the
trivial zeros of this odd `L`-function. `s = 0` is not in that list. -/
def NontrivialZero (s : ℂ) : Prop :=
  zetaProduct s = 0 ∧ s ≠ 1 ∧ ¬ ∃ n : ℕ, s = -((n : ℂ) + 1)

theorem zetaProduct_trivialZero {s : ℂ} (h : ∃ n : ℕ, s = -((n : ℂ) + 1)) :
    zetaProduct s = 0 := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨k, hk⟩ | ⟨k, hk⟩ := Nat.even_or_odd n
  · have hform : -((n : ℂ) + 1) = -(2 * (k : ℂ)) - 1 := by
      rw [hk]
      push_cast
      ring
    rw [hform, zetaProduct, χ_neg20ℂ_odd.LFunction_neg_two_mul_nat_sub_one k, mul_zero]
  · have hform : -((n : ℂ) + 1) = -2 * ((k : ℂ) + 1) := by
      rw [hk]
      push_cast
      ring
    rw [hform, zetaProduct, riemannZeta_neg_two_mul_nat_add_one k, zero_mul]

theorem zetaProduct_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : zetaProduct s ≠ 0 :=
  mul_ne_zero (riemannZeta_ne_zero_of_one_le_re hs)
    (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ_neg20ℂ (Or.inl χ_neg20ℂ_ne_one) hs)

/-- `ζ_K(s) = ζ(s) L(s, χ_{−20})` for `1 < Re s`.

Mathlib does not prove this. `halfPlane_holds` (`SummitHalfPlane`) does, from the
splitting law and the multiplicativity of the ideal count. The old `∀ s` gap in `TheThing`
is not this statement: off the half-plane the series definition is `0`. -/
def halfPlane : Prop :=
  ∀ s : ℂ, 1 < s.re → dedekindZeta K s = zetaProduct s

/-- Open statement. Assumed where named as a hypothesis.

Zeros of `L(s, χ_{−20})` outside the negative odd integers lie on `Re = 1/2`.
Those negative odds are `Odd.LFunction_neg_two_mul_nat_sub_one`. -/
def dirichletZeroLine : Prop :=
  ∀ s : ℂ, DirichletCharacter.LFunction χ_neg20ℂ s = 0 →
    ¬ (∃ n : ℕ, s = -((2 * (n : ℂ)) + 1)) → s.re = 1 / 2

/-! ## Summit key: alpha on the critical line, no terminating omega

The tangent below is the local direction of the zeta trajectory along `1/2 + it`.
Her phrase for the candidate is "tangential extrapolation at the entropy-static-face
dimension." The static face is not a value of this derivative: there is no last `t`.
-/

/-- The critical line, parameterized by the imaginary part. -/
def criticalPoint (t : ℝ) : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I

/-- Alpha. The free direction of this ride is its real part, constantly `1/2`.

KL10 `conserved_coord` is this shape for a gradient flow. It is not applied: this
path is not a solution of `ẋ = -Γ∇J`. -/
theorem alphaForced (t : ℝ) : (criticalPoint t).re = 1 / 2 := by
  simp [criticalPoint, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im]

/-- The real part is an exactly conserved coordinate of the ride: its derivative is `0`. -/
theorem hasDerivAt_re_criticalPoint (t : ℝ) :
    HasDerivAt (fun s : ℝ => (criticalPoint s).re) 0 t := by
  have hfun : (fun s : ℝ => (criticalPoint s).re) = fun _ => (1 / 2 : ℝ) := by
    funext s
    exact alphaForced s
  rw [hfun]
  exact hasDerivAt_const t (1 / 2)

theorem hasDerivAt_criticalPoint (t : ℝ) : HasDerivAt criticalPoint Complex.I t := by
  have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := (hasDerivAt_id t).ofReal_comp
  have hmul : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) (1 * Complex.I) t :=
    hof.mul_const Complex.I
  have h := (hasDerivAt_const t ((1 / 2 : ℂ))).add hmul
  unfold criticalPoint
  convert h using 1
  simp [zero_add, one_mul]

/-- Omega is never reached. The imaginary part of the ride has no last value. -/
theorem noTerminatingOmega : ¬ ∃ B : ℝ, ∀ t : ℝ, (criticalPoint t).im ≤ B := by
  intro ⟨B, hB⟩
  have h := hB (B + 1)
  simp [criticalPoint, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
    Complex.I_im] at h
  linarith

/-- The zeta trajectory along the critical line. -/
def criticalTrajectory (t : ℝ) : ℂ := zetaProduct (criticalPoint t)

lemma differentiableAt_zetaProduct {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ zetaProduct s :=
  (differentiableAt_riemannZeta hs).mul
    (DirichletCharacter.differentiableAt_LFunction χ_neg20ℂ s (Or.inr χ_neg20ℂ_ne_one))

lemma criticalPoint_ne_one (t : ℝ) : criticalPoint t ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  rw [alphaForced, Complex.one_re] at this
  exact (by norm_num : (1 / 2 : ℝ) ≠ 1) this

/-- The tangent of the zeta trajectory at each finite `t`. This is the closed part of the
summit key. The factor `I` is the velocity of the critical line. -/
theorem hasDerivAt_criticalTrajectory (t : ℝ) :
    HasDerivAt criticalTrajectory ((deriv zetaProduct (criticalPoint t)) * Complex.I) t := by
  have hζ : HasDerivAt zetaProduct (deriv zetaProduct (criticalPoint t)) (criticalPoint t) :=
    (differentiableAt_zetaProduct (criticalPoint_ne_one t)).hasDerivAt
  unfold criticalTrajectory
  simpa [Function.comp_def] using hζ.comp t (hasDerivAt_criticalPoint t)

theorem criticalTangent_eq (t : ℝ) :
    deriv criticalTrajectory t = deriv zetaProduct (criticalPoint t) * Complex.I :=
  (hasDerivAt_criticalTrajectory t).deriv

/-- The candidate implication has a proved antecedent (`alphaForced` and
`noTerminatingOmega`). Its remaining content is exactly the conclusion about the zeros. -/
def TangentialExtrapolation : Prop :=
  ((∀ t : ℝ, (criticalPoint t).re = 1 / 2) ∧ ¬ ∃ B : ℝ, ∀ t : ℝ, (criticalPoint t).im ≤ B) →
    ∀ s : ℂ, NontrivialZero s → s.re = 1 / 2

end ExistenceSystem.Summit

end

end
