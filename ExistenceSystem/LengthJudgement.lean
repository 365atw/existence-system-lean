module

/-
THE LENGTH JUDGEMENT BY HALVES — the Portal half (RH Dance T4, step 22).

All mathematics: Kari A Light. Her 12 is hers; nothing in this module decides what it is. No
statement in this module is about the zeros of a zeta function.

The length judgement of a prime `p` is the sign `χ_{−20}(p)`: `+1` two short, `−1` one long,
`0` on C (working record `WORKING-2026-10-17-the-cusp-and-the-zeros.md`, step 21 A).

The record, step 20: "chi_-20 = chi_-4 * chi_5 (Portal x Note sign rules)". Step 21 A:
"chi_-20(p) = (-20/p) = (-1/p)(5/p) - the Frobenius across the reflection at C in
Gal(Q(sqrt-5)/Q)". Step 5: "In Q(sqrt-5), sqrt-5 = i*sqrt5". The record's own step 22
(2026-10-19): "the signed motion is Frob_p = identity (split) or the C-reflection (inert),
sign = chi_-20(p)".

The step this module takes (`rh-plan.md`, track T4): "the chi_-4 (Portal) half of the length
judgement and whether the mirrored 12 with the four ideals at the quadrants judges chi_-20(p)
completely."

The judgement itself is `Summit.splitting_of_χ`, keyed to the one sign `χ_neg20 p`; the seam
`χ_{−20} = χ_{−4} · χ₅` is `TheThing.χ_neg20_eq_mul`. Both are imported, neither is rebuilt.
The statements of this step are listed, one `Prop` each, in `checks/LengthJudgementSpec.lean`.

READING CHOICES (recorded once)

* "Judges completely" has no definition in the record. `Judges J` below says: two primes that
  the reading `J` cannot tell apart receive the same `χ_neg20`. It is a statement about a
  reading of a prime, not about her 12.
* `quadrant n` is the pair (Portal sign, Note sign) of an integer. The step's sentence puts the
  four ideals, the four perfect ideals of KL16, at the quadrants. This module does not identify
  its four sign quadrants with that placement.
-/

public import ExistenceSystem.SummitStrip
public import ExistenceSystem.KL16
public import ExistenceSystem.Icosahedral

@[expose] public section

noncomputable section

namespace ExistenceSystem.LengthJudgement

open ExistenceSystem.TheThing ExistenceSystem.Summit NumberField

/-! ## The two interfaces of the step -/

/-- The quadrant of an integer: its Portal sign `χ_{−4}` and its Note sign `χ₅`. -/
def quadrant (n : ℤ) : ℤ × ℤ := (ZMod.χ₄ n, χ₅ n)

/-- A reading `J` of a prime *judges* the length judgement completely when two primes that `J`
cannot tell apart always receive the same `χ_{−20}`. -/
def Judges {α : Type*} (J : ℕ → α) : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → J p = J q → χ_neg20 (p : ℤ) = χ_neg20 (q : ℤ)

/-! ## 1. The Portal half: the quarter-turn test

`i` multiplied by itself an odd number of times lands on `i` or on its mirror `−i`, and which
one is the Portal sign. This is exact, and it holds in every commutative ring that has a square
root of `−1`: `ℂ`, `ℤ[i]`, a residue ring. No carrier is chosen. -/

/-- **The quarter-turn test.** If `i² = −1` and `n` is odd then `i^n = χ_{−4}(n)·i`. -/
theorem portal_pow {R : Type*} [CommRing R] {i : R} (hi : i ^ 2 = -1) {n : ℕ} (hn : Odd n) :
    i ^ n = ((ZMod.χ₄ (n : ℤ) : ℤ) : R) * i := by
  have h4 : i ^ 4 = 1 := by
    calc i ^ 4 = (i ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hi]; ring
  have hmod : n % 4 = 1 ∨ n % 4 = 3 := by
    obtain ⟨k, rfl⟩ := hn
    omega
  rcases hmod with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
    have hχ : ZMod.χ₄ ((4 * k + 1 : ℕ) : ℤ) = 1 :=
      ZMod.χ₄_int_one_mod_four (by push_cast; omega)
    rw [hχ, pow_succ, pow_mul, h4]
    simp
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
    have hχ : ZMod.χ₄ ((4 * k + 3 : ℕ) : ℤ) = -1 :=
      ZMod.χ₄_int_three_mod_four (by push_cast; omega)
    have hpow : i ^ (4 * k + 3) = (i ^ 4) ^ k * (i ^ 2 * i) := by ring
    rw [hχ, hpow, h4, hi]
    simp

/-- The Portal sign read from the residue mod 4: `+1` at `4k+1`, `−1` at `4k+3`, `0` at the even
numbers. -/
theorem portal_sign (n : ℕ) :
    (ZMod.χ₄ (n : ℤ) = 1 ↔ n % 4 = 1) ∧ (ZMod.χ₄ (n : ℤ) = -1 ↔ n % 4 = 3) ∧
      (ZMod.χ₄ (n : ℤ) = 0 ↔ n % 2 = 0) := by
  have key : ZMod.χ₄ (n : ℤ) = if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1 := by
    rw [Int.cast_natCast]
    exact ZMod.χ₄_nat_eq_if_mod_four n
  rw [key]
  split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro h' <;>
    (first | omega | contradiction)

/-- **The Portal's own judgement, one long.** In the Portal's own ring `ℤ[i]` a prime `p` stays
prime exactly when its Portal sign is `−1`. (Mathlib's
`GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime`, keyed to the sign.) -/
theorem portal_one_long_iff {p : ℕ} [Fact p.Prime] :
    Prime (p : GaussianInt) ↔ ZMod.χ₄ (p : ℤ) = -1 := by
  rw [(portal_sign p).2.1]
  exact GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p

/-- A square is `0` or `1` mod 4. -/
private lemma sq_mod_four (m : ℕ) : m ^ 2 % 4 = 0 ∨ m ^ 2 % 4 = 1 := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left
    have h : (k + k) ^ 2 = 4 * (k * k) := by ring
    omega
  · right
    have h : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
    omega

/-- **The Portal's own judgement, two short.** A prime `p` is a sum of two squares,
`p = a² + b² = (a + bi)(a − bi)`, exactly when its Portal sign is not `−1`. (Fermat; the
existence half is Mathlib's `Nat.Prime.sq_add_sq`.) -/
theorem portal_two_short_iff {p : ℕ} [Fact p.Prime] :
    (∃ a b : ℕ, a ^ 2 + b ^ 2 = p) ↔ ZMod.χ₄ (p : ℤ) ≠ -1 := by
  rw [Ne, (portal_sign p).2.1]
  constructor
  · rintro ⟨a, b, hab⟩ h3
    have ha := sq_mod_four a
    have hb := sq_mod_four b
    omega
  · intro h
    exact Nat.Prime.sq_add_sq h

/-! ### The Note sign, read from the residue mod 5

Step 21 located `χ₅` in the field of the twelve-star. It is read here from `n mod 5`, beside the
Portal sign read from `n mod 4`, so that the two halves can be compared. -/

/-- The squares of `ZMod 5` are `0`, `1`, `4`. -/
private lemma isSquare_zmod_five : ∀ a : ZMod 5, IsSquare a ↔ a = 0 ∨ a = 1 ∨ a = 4 := by
  decide

/-- The Note sign on `ZMod 5`: `+1` at `±1`, `−1` at `±2`, `0` at `0`. -/
private lemma note_sign_zmod (a : ZMod 5) :
    (quadraticChar (ZMod 5) a = 1 ↔ a = 1 ∨ a = 4) ∧
      (quadraticChar (ZMod 5) a = -1 ↔ a = 2 ∨ a = 3) ∧
      (quadraticChar (ZMod 5) a = 0 ↔ a = 0) := by
  refine ⟨?_, ?_, quadraticChar_eq_zero_iff⟩
  · by_cases ha : a = 0
    · subst ha
      rw [quadraticChar_zero]
      decide
    · rw [quadraticChar_one_iff_isSquare ha, isSquare_zmod_five]
      revert a
      decide
  · rw [quadraticChar_neg_one_iff_not_isSquare, isSquare_zmod_five]
    revert a
    decide

/-- The Note sign read from the residue mod 5: `+1` at `5k±1`, `−1` at `5k±2`, `0` at `5k`. -/
theorem note_sign (n : ℕ) :
    (χ₅ (n : ℤ) = 1 ↔ n % 5 = 1 ∨ n % 5 = 4) ∧
      (χ₅ (n : ℤ) = -1 ↔ n % 5 = 2 ∨ n % 5 = 3) ∧ (χ₅ (n : ℤ) = 0 ↔ n % 5 = 0) := by
  have hres : ∀ r : ℕ, r < 5 → (((n : ℤ) : ZMod 5) = (r : ZMod 5) ↔ n % 5 = r) := by
    intro r hr
    rw [Int.cast_natCast, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr]
  have h0 := hres 0 (by norm_num)
  have h1 := hres 1 (by norm_num)
  have h2 := hres 2 (by norm_num)
  have h3 := hres 3 (by norm_num)
  have h4 := hres 4 (by norm_num)
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2 h3 h4
  obtain ⟨hp, hm, hz⟩ := note_sign_zmod ((n : ℤ) : ZMod 5)
  refine ⟨?_, ?_, ?_⟩
  · show quadraticChar (ZMod 5) ((n : ℤ) : ZMod 5) = 1 ↔ _
    rw [hp, h1, h4]
  · show quadraticChar (ZMod 5) ((n : ℤ) : ZMod 5) = -1 ↔ _
    rw [hm, h2, h3]
  · show quadraticChar (ZMod 5) ((n : ℤ) : ZMod 5) = 0 ↔ _
    rw [hz, h0]

/-! ## 2. The agreement law

`√−5 = i·√5`. A prime other than 2 and 5 has both signs equal to `±1`, and the judgement
`χ_{−20} = χ_{−4}·χ₅` is `+1` exactly when the two signs are equal. Two short is "the Portal and
the Note agree"; one long is "they disagree". -/

/-- A prime other than `2` has Portal sign `±1`. -/
private lemma portal_pm_one {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) :
    ZMod.χ₄ (p : ℤ) = 1 ∨ ZMod.χ₄ (p : ℤ) = -1 := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2
  obtain ⟨h1, h3, -⟩ := portal_sign p
  have h : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases h with h | h
  · exact Or.inl (h1.mpr h)
  · exact Or.inr (h3.mpr h)

/-- A prime other than `5` has Note sign `±1`. -/
private lemma note_pm_one {p : ℕ} [Fact p.Prime] (h5 : p ≠ 5) :
    χ₅ (p : ℤ) = 1 ∨ χ₅ (p : ℤ) = -1 := by
  have hp : p.Prime := Fact.out
  have h0 : p % 5 ≠ 0 := fun h =>
    h5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
  obtain ⟨h1, hm, -⟩ := note_sign p
  have h : (p % 5 = 1 ∨ p % 5 = 4) ∨ (p % 5 = 2 ∨ p % 5 = 3) := by omega
  rcases h with h | h
  · exact Or.inl (h1.mpr h)
  · exact Or.inr (hm.mpr h)

/-- **The agreement law.** For a prime `p ≠ 2, 5`: the judgement is `+1` (two short) exactly when
the Portal sign equals the Note sign, and `−1` (one long) exactly when they are opposite. -/
theorem agreement {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) (h5 : p ≠ 5) :
    (χ_neg20 (p : ℤ) = 1 ↔ ZMod.χ₄ (p : ℤ) = χ₅ (p : ℤ)) ∧
      (χ_neg20 (p : ℤ) = -1 ↔ ZMod.χ₄ (p : ℤ) = -χ₅ (p : ℤ)) := by
  rw [χ_neg20_eq_mul]
  rcases portal_pm_one h2 with h4 | h4 <;> rcases note_pm_one h5 with hn | hn <;>
    rw [h4, hn] <;> norm_num

/-- **On C.** The judgement is `0` exactly at `p = 2`, where the Portal half is `0`, and at
`p = 5`, where the Note half is `0`. -/
theorem on_C_iff {p : ℕ} [Fact p.Prime] : χ_neg20 (p : ℤ) = 0 ↔ p = 2 ∨ p = 5 := by
  constructor
  · intro h
    by_contra hne
    rw [not_or] at hne
    rw [χ_neg20_eq_mul] at h
    rcases portal_pm_one hne.1 with h4 | h4 <;> rcases note_pm_one hne.2 with hn | hn <;>
      rw [h4, hn] at h <;> norm_num at h
  · rintro (rfl | rfl)
    · exact_mod_cast χ_neg20_two
    · exact_mod_cast χ_neg20_five

/-- **Two short.** When the Portal and the Note agree on `p`, THE THING has two distinct prime
ideals of norm `p`, with product `(p)`. The ideals are `Summit.split_of_χ_one`'s. -/
theorem two_short_of_agree {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) (h5 : p ≠ 5)
    (h : ZMod.χ₄ (p : ℤ) = χ₅ (p : ℤ)) :
    ∃ 𝔮 𝔮' : Ideal (𝓞 K), 𝔮.IsPrime ∧ 𝔮'.IsPrime ∧ 𝔮 ≠ 𝔮' ∧
      Ideal.absNorm 𝔮 = p ∧ Ideal.absNorm 𝔮' = p ∧ 𝔮 * 𝔮' = Ideal.span {(p : 𝓞 K)} :=
  split_of_χ_one ((agreement h2 h5).1.mpr h)

/-- **One long.** When the Portal and the Note disagree on `p`, `(p)` stays prime in THE THING and
no ideal has norm `p`. The statement is `Summit.inert_of_χ_neg`'s. -/
theorem one_long_of_disagree {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) (h5 : p ≠ 5)
    (h : ZMod.χ₄ (p : ℤ) = -χ₅ (p : ℤ)) :
    (Ideal.span {(p : 𝓞 K)}).IsPrime ∧ ¬ ∃ I : Ideal (𝓞 K), Ideal.absNorm I = p :=
  inert_of_χ_neg ((agreement h2 h5).2.mpr h)

end ExistenceSystem.LengthJudgement

end
