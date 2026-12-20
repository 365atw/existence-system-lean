module

public import ExistenceSystem.TheThing.ClassGroup
public import ExistenceSystem.TheThing.Characters
public import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity

/-!
# Splitting primes in the nonprincipal class

Suppose `p` is prime and `α` has norm `2p` and two nonzero coordinates.
If `α` and its conjugate belong to `𝔭₂`, then `split_of_norm_two_p` gives
two distinct prime factors of `(p)`. For `p = 7, 67, 107` take `3 + δ`,
`3 + 5δ` and `13 + 3δ`, respectively.

All mathematics: Kari A Light.
-/

@[expose] public section

noncomputable section

open scoped NumberField nonZeroDivisors

open NumberField Ideal

namespace ExistenceSystem.TheThing

/-! ## Divisibility by the prime above 2 -/

lemma mem_p₂_of_eq (z r s : 𝓞 K) (h : z = r * 2 + s * (1 + δO)) : z ∈ p₂ := by
  rw [p₂, Ideal.mem_span_pair]
  exact ⟨r, s, h.symm⟩

lemma pair_lincomb (a b r s : ℤ) (h : a = 2 * r + s ∧ b = s) :
    pairO a b = (r : 𝓞 K) * 2 + (s : 𝓞 K) * (1 + δO) := by
  apply RingOfIntegers.ext
  have hrhs : ((r : 𝓞 K) * 2 + (s : 𝓞 K) * (1 + δO) : K) =
      algebraMap ℤ K (2 * r + s) + algebraMap ℤ K s * δ := by
    simp [map_add, map_mul, coe_δO, map_ofNat, map_intCast, map_one, add_mul, mul_add]
    ring
  rw [coe_pairO, h.1, h.2]
  exact hrhs.symm

/-- If `a ≡ b (mod 2)`, write `a + bδ = 2r + b(1 + δ)` to see it lies in `𝔭₂`. -/
lemma pairO_mem_p₂ (a b : ℤ) (h : 2 ∣ a - b) : pairO a b ∈ p₂ := by
  obtain ⟨r, hr⟩ := h
  exact mem_p₂_of_eq _ (r : 𝓞 K) (b : 𝓞 K) (pair_lincomb a b r b ⟨by omega, rfl⟩)

/-! ## Splitting a prime using an element of norm `2p` -/

lemma span_mem_of_norm {α : 𝓞 K} {p : ℕ} (hnorm : Algebra.norm ℤ α = (2 * p : ℤ))
    (hp : p ≠ 0) : Ideal.span {α} ∈ (Ideal (𝓞 K))⁰ :=
  Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by
    rw [Ideal.absNorm_span_singleton, hnorm, show ((2 : ℤ) * p).natAbs = 2 * p by
      rw [show (2 : ℤ) * (p : ℤ) = ((2 * p : ℕ) : ℤ) by simp [Nat.cast_mul], Int.natAbs_natCast]]
    exact mul_ne_zero (by decide) hp)

/-- Dividing `(α)` by `𝔭₂` gives a prime of norm `p` in the same class as `𝔭₂`. -/
private lemma complementary_prime {p : ℕ} (hp : Nat.Prime p) (α : 𝓞 K) (hmem : α ∈ p₂)
    (hnorm : Algebra.norm ℤ α = (2 * p : ℤ)) :
    ∃ Q : Ideal (𝓞 K), ∃ hQ : Q ∈ (Ideal (𝓞 K))⁰,
      p₂ * Q = Ideal.span {α} ∧ Ideal.absNorm Q = p ∧ Q.IsPrime ∧
      ClassGroup.mk0 ⟨Q, hQ⟩ = ClassGroup.mk0 ⟨p₂, p₂_mem⟩ := by
  obtain ⟨Q, hQmul⟩ := Ideal.dvd_span_singleton.mpr hmem
  have hnatAbs : ((2 : ℤ) * p).natAbs = 2 * p := by
    rw [show (2 : ℤ) * (p : ℤ) = ((2 * p : ℕ) : ℤ) by simp [Nat.cast_mul], Int.natAbs_natCast]
  have hNa : Ideal.absNorm (Ideal.span {α}) = 2 * p := by
    rw [Ideal.absNorm_span_singleton, hnorm, hnatAbs]
  have hNQ : Ideal.absNorm Q = p := by
    have hmul : Ideal.absNorm p₂ * Ideal.absNorm Q = 2 * p := by
      rw [← map_mul Ideal.absNorm, ← hQmul, hNa]
    rw [absNorm_p₂] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmul
  have hQ : Q ∈ (Ideal (𝓞 K))⁰ :=
    Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by rw [hNQ]; exact hp.ne_zero)
  have hprime := Ideal.isPrime_of_irreducible_absNorm
    (I := Q) (hNQ.symm ▸ (Nat.irreducible_iff_nat_prime p).mpr hp)
  exact ⟨Q, hQ, hQmul.symm, hNQ, hprime,
    class_eq_p₂_of_factor Q α hQ (span_mem_of_norm hnorm hp.ne_zero) hQmul.symm⟩

/-- If `N(α) = 2p` and both `α` and `ᾱ` lie in `𝔭₂`, division gives the prime ideals
`𝔮 = (α)/𝔭₂` and `𝔮′ = (ᾱ)/𝔭₂`. Cancel `𝔭₂² = (2)` to get `𝔮 𝔮′ = (p)`.
Both coordinates of `α` are nonzero, so `α` and `ᾱ` are nonassociate and the
two primes are distinct. Both have class `[𝔭₂]`. -/
theorem split_of_norm_two_p {p : ℕ} (hp : Nat.Prime p) (α : 𝓞 K) (hmem : α ∈ p₂)
    (hmem' : conjO α ∈ p₂) (hnorm : Algebra.norm ℤ α = (2 * p : ℤ))
    (ha : intA α ≠ 0) (hb : intB α ≠ 0) :
    ∃ Q Q' : Ideal (𝓞 K), ∃ (hQ : Q ∈ (Ideal (𝓞 K))⁰) (hQ' : Q' ∈ (Ideal (𝓞 K))⁰),
      p₂ * Q = Ideal.span {α} ∧
      p₂ * Q' = Ideal.span {conjO α} ∧
      Q * Q' = Ideal.span {(p : 𝓞 K)} ∧
      Q ≠ Q' ∧
      Q.IsPrime ∧
      Q'.IsPrime ∧
      Ideal.absNorm Q = p ∧
      Ideal.absNorm Q' = p ∧
      ClassGroup.mk0 ⟨Q, hQ⟩ = ClassGroup.mk0 ⟨p₂, p₂_mem⟩ ∧
      ClassGroup.mk0 ⟨Q', hQ'⟩ = ClassGroup.mk0 ⟨p₂, p₂_mem⟩ := by
  obtain ⟨Q, hQ, hQmul, hNQ, hprime, hclass⟩ := complementary_prime hp α hmem hnorm
  obtain ⟨Q', hQ', hQ'mul, hNQ', hprime', hclass'⟩ :=
    complementary_prime hp (conjO α) hmem' ((intNorm_conjO α).trans hnorm)
  have hfac : Q * Q' = Ideal.span {(p : 𝓞 K)} := by
    have hprod : Ideal.span {α} * Ideal.span {conjO α} =
        Ideal.span {(2 : 𝓞 K)} * Ideal.span {(p : 𝓞 K)} := by
      rw [Ideal.span_singleton_mul_span_singleton, mul_conjO, hnorm]
      have hcast : algebraMap ℤ (𝓞 K) ((2 : ℤ) * p) = (2 : 𝓞 K) * (p : 𝓞 K) := by
        simp [map_mul]
      rw [hcast, Ideal.span_singleton_mul_span_singleton]
    have hleft : p₂ * Q * (p₂ * Q') = p₂ ^ 2 * (Q * Q') := by
      rw [pow_two]
      ac_rfl
    have hright : p₂ ^ 2 * (Q * Q') = p₂ ^ 2 * Ideal.span {(p : 𝓞 K)} := by
      rw [← hleft, hQmul, hQ'mul, hprod, p₂_sq]
    exact mul_left_cancel₀ (pow_ne_zero 2 (nonZeroDivisors.ne_zero p₂_mem)) hright
  have hne : Q ≠ Q' := by
    intro heq
    apply not_associated_conjO ha hb
    exact Ideal.span_singleton_eq_span_singleton.mp (by rw [← hQmul, ← hQ'mul, heq])
  exact ⟨Q, Q', hQ, hQ', hQmul, hQ'mul, hfac, hne, hprime, hprime', hNQ, hNQ',
    hclass, hclass'⟩

/-! ## The primes 7, 67, and 107 -/

/-- The two residue conditions determine the character values. A representation
`2p = a² + 5b²` with nonzero `a ≡ b (mod 2)` gives both elements required by
`split_of_norm_two_p`. -/
private theorem home_of_norm_form (p : ℕ) [hp : Fact p.Prime] (a b : ℤ)
    (h4 : p % 4 = 3) (h5 : p % 5 = 2) (hnorm : a ^ 2 + 5 * b ^ 2 = 2 * p)
    (hpar : 2 ∣ a - b) (ha : a ≠ 0) (hb : b ≠ 0) :
    Prime (p : GaussianInt) ∧
    legendreSym p 5 = -1 ∧
    χ_neg20 (p : ℤ) = 1 ∧
    ∃ Q Q' : Ideal (𝓞 K), ∃ (hQ : Q ∈ (Ideal (𝓞 K))⁰) (hQ' : Q' ∈ (Ideal (𝓞 K))⁰),
      p₂ * Q = Ideal.span {pairO a b} ∧
      Q * Q' = Ideal.span {(p : 𝓞 K)} ∧
      Q ≠ Q' ∧
      ClassGroup.mk0 ⟨Q, hQ⟩ = ClassGroup.mk0 ⟨p₂, p₂_mem⟩ ∧
      ClassGroup.mk0 ⟨Q', hQ'⟩ = ClassGroup.mk0 ⟨p₂, p₂_mem⟩ := by
  have hmem' : conjO (pairO a b) ∈ p₂ := by
    rw [conjO_pair]
    exact pairO_mem_p₂ a (-b) (by omega)
  obtain ⟨Q, Q', hQ, hQ', hQmul, _, hfac, hne, _, _, _, _, hclass, hclass'⟩ :=
    split_of_norm_two_p hp.out (pairO a b) (pairO_mem_p₂ a b hpar) hmem'
      ((intNorm_pair a b).trans hnorm) (by rwa [intA_pair]) (by rwa [intB_pair])
  exact ⟨GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p h4,
    legendre_five_neg_one h4 h5, χ_neg20_split h4 h5, Q, Q', hQ, hQ',
    hQmul, hfac, hne, hclass, hclass'⟩

instance : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

instance : Fact (Nat.Prime 67) := ⟨by decide⟩

instance : Fact (Nat.Prime 107) := ⟨by decide⟩

/-- `7` is inert in `ℚ(i)` and in `ℚ(√5)`, and splits in `ℚ(√−5)`
into the class of `𝔭₂`. `N(3+δ) = 14 = 2·7`, and `3+δ = (1+δ) + 2`. -/
theorem seven_home :
    Prime (7 : GaussianInt) ∧
    legendreSym 7 5 = -1 ∧
    χ_neg20 (7 : ℤ) = 1 ∧
    ∃ Q Q' : Ideal (𝓞 K), ∃ (hQ : Q ∈ (Ideal (𝓞 K))⁰) (hQ' : Q' ∈ (Ideal (𝓞 K))⁰),
      p₂ * Q = Ideal.span {pairO 3 1} ∧
      Q * Q' = Ideal.span {(7 : 𝓞 K)} ∧
      Q ≠ Q' ∧
      ClassGroup.mk0 ⟨Q, hQ⟩ = ClassGroup.mk0 ⟨p₂, p₂_mem⟩ ∧
      ClassGroup.mk0 ⟨Q', hQ'⟩ = ClassGroup.mk0 ⟨p₂, p₂_mem⟩ := by
  apply home_of_norm_form 7 3 1 <;> decide

/-- `67` is inert in `ℚ(i)` and in `ℚ(√5)`, and splits in `ℚ(√−5)`
into the class of `𝔭₂`. `N(3+5δ) = 134 = 2·67`, and `3+5δ = 5(1+δ) − 2`. -/
theorem sixtySeven_home :
    Prime (67 : GaussianInt) ∧
    legendreSym 67 5 = -1 ∧
    χ_neg20 (67 : ℤ) = 1 ∧
    ∃ Q Q' : Ideal (𝓞 K), ∃ (hQ : Q ∈ (Ideal (𝓞 K))⁰) (hQ' : Q' ∈ (Ideal (𝓞 K))⁰),
      p₂ * Q = Ideal.span {pairO 3 5} ∧
      Q * Q' = Ideal.span {(67 : 𝓞 K)} ∧
      Q ≠ Q' ∧
      ClassGroup.mk0 ⟨Q, hQ⟩ = ClassGroup.mk0 ⟨p₂, p₂_mem⟩ ∧
      ClassGroup.mk0 ⟨Q', hQ'⟩ = ClassGroup.mk0 ⟨p₂, p₂_mem⟩ := by
  apply home_of_norm_form 67 3 5 <;> decide

/-- `107` is inert in `ℚ(i)` and in `ℚ(√5)`, and splits in `ℚ(√−5)`
into the class of `𝔭₂`. `N(13+3δ) = 214 = 2·107`, and `13+3δ = 3(1+δ) + 5·2`. -/
theorem oneHundredSeven_home :
    Prime (107 : GaussianInt) ∧
    legendreSym 107 5 = -1 ∧
    χ_neg20 (107 : ℤ) = 1 ∧
    ∃ Q Q' : Ideal (𝓞 K), ∃ (hQ : Q ∈ (Ideal (𝓞 K))⁰) (hQ' : Q' ∈ (Ideal (𝓞 K))⁰),
      p₂ * Q = Ideal.span {pairO 13 3} ∧
      Q * Q' = Ideal.span {(107 : 𝓞 K)} ∧
      Q ≠ Q' ∧
      ClassGroup.mk0 ⟨Q, hQ⟩ = ClassGroup.mk0 ⟨p₂, p₂_mem⟩ ∧
      ClassGroup.mk0 ⟨Q', hQ'⟩ = ClassGroup.mk0 ⟨p₂, p₂_mem⟩ := by
  apply home_of_norm_form 107 13 3 <;> decide

end ExistenceSystem.TheThing
