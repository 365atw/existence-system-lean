module

/-
THE LENGTH JUDGEMENT BY HALVES — the Portal half and the four quadrants (RH Dance T4, step 22).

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
The statements of this step are listed, one `Prop` each, in `checks/LengthJudgementSpec.lean`;
each is proved here.

WHAT IS ENCODED

1. The Portal half. `portal_pow`: `i^n = χ_{−4}(n)·i` for odd `n`, exact, in any commutative
   ring with `i² = −1`. `portal_sign`, `note_sign`: the two signs read from `n mod 4` and
   `n mod 5`. `portal_one_long_iff`, `portal_two_short_iff`: the Portal's own length judgement,
   in `ℤ[i]` (Mathlib's `GaussianInt`, not a new carrier).
2. The agreement law. `agreement`: two short exactly when the two signs are equal, one long
   exactly when they are opposite. `on_C_iff`: on C exactly at 2 and 5. `two_short_of_agree`,
   `one_long_of_disagree`: the ideals themselves, from `Summit`.
3. The four quadrants. `quadrant_cases`, `quadrant_residues`: `(+,+) = {1, 9}`,
   `(−,−) = {3, 7}`, `(+,−) = {13, 17}`, `(−,+) = {11, 19}` mod 20.
4. Judging. `pair_judges`: the two signs together judge. `note_alone`, `portal_alone`: nothing
   read from `p mod 5`, and nothing read from `p mod 4`, judges. `judges_mod_twenty`.
5. The judge is the `p`-th power. `sqrt_pow_prime` is the engine; `note_pow`, `thing_pow`,
   `portal_note_pow` are its faces; `frobenius_is_mirror` is the record's step 22 sentence on
   all of THE THING's integers.
6. The twelve-star under the `p`-th power. `golden_pow`, `zphi_frobenius`, `twelve_star_pow`:
   the star returns as itself or as the mirrored star, and which is the Note sign alone.
7. The four perfect ideals as moduli. `perfect_ideal_level`, `judges_of_level`,
   `perfect_ideals_judge`, `perfect_ideals_integers`. KL16's `SplittingData` stays the borrowed
   named hypothesis it is there; it is used only to name the four ideals.
8. The class. `quadrant_of_principal`, `quadrant_of_nonprincipal`, `ideal_norm_form`,
   `quadrant_judges_class`, `principal_iff_quadrant`, `quadrant_reads_form`: the record's step
   21 B refinement, for every prime. Rests on `TheThing.class_eq_one_or_p₂`.

READING CHOICES (recorded once)

* "Judges completely" has no definition in the record. `Judges J` below says: two primes that
  the reading `J` cannot tell apart receive the same `χ_neg20`. It is a statement about a
  reading of a prime, not about her 12.
* `quadrant n` is the pair (Portal sign, Note sign) of an integer. The step's sentence puts the
  four ideals, the four perfect ideals of KL16, at the quadrants. This module does not identify
  its four sign quadrants with that placement.
* "The mirrored 12" is read as the twelve-star `Icosahedral.qRaw` with the mirror `σ` of `ℤ[φ]`
  (`star`), and "reading a prime through it" as the `p`-th power on its coordinates. "Reading a
  prime through an ideal" is its residue modulo the ideal. These are readings. The 12 she sees
  is hers.
* Her instruction "'side.' is not binary" (record, 2026-10-19) is held: nothing here identifies
  the two sides of C with the two values of a sign. The signs in this module are the
  judgement's, the Portal's and the Note's.

WHAT IS NOT ENCODED (no verdict)

* Her 12 as she sees it.
* Any placement of the four perfect ideals at the four sign quadrants. The quadrants come as two
  with equal signs and two with opposite signs; KL16's ideals come as two `σ`-orbits its Note
  calls Aligned and Crossed. No map between the two is built or claimed.
  `perfect_ideals_integers` shows the four ideals hold the same rational integers, so the
  residue of a rational prime does not tell them apart.
* A field holding both halves, `ℚ(i, √5)`, is not built. The power laws are stated in any
  commutative ring that contains the roots.
* The operator whose spectrum is the zeros (the record's open frontier, steps 21 C, 22, 23).
  Nothing here bears on it.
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

/-! ## 3. The four quadrants

A prime other than 2 and 5 has two signs, so it sits in one of four quadrants. The judgement is
the product of the two signs: the two quadrants with equal signs, `(+,+)` and `(−,−)`, are two
short; the two with opposite signs, `(+,−)` and `(−,+)`, are one long. The eight residue classes
mod 20 of step 21 are these four quadrants, two classes in each. -/

/-- The judgement is the product of the quadrant's two signs (`TheThing.χ_neg20_eq_mul`, read on
the quadrant). -/
theorem judgement_of_quadrant (n : ℤ) : χ_neg20 n = (quadrant n).1 * (quadrant n).2 :=
  χ_neg20_eq_mul n

/-- A prime other than 2 and 5 sits in exactly one of the four quadrants. -/
theorem quadrant_cases {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) (h5 : p ≠ 5) :
    quadrant p = (1, 1) ∨ quadrant p = (-1, 1) ∨ quadrant p = (-1, -1) ∨
      quadrant p = (1, -1) := by
  unfold quadrant
  rcases portal_pm_one h2 with h4 | h4 <;> rcases note_pm_one h5 with hn | hn <;>
    rw [h4, hn] <;> simp

/-- **Eight classes, four quadrants.** Each quadrant is exactly two residue classes mod 20:
`(+,+) = {1, 9}`, `(−,−) = {3, 7}`, `(+,−) = {13, 17}`, `(−,+) = {11, 19}`. -/
theorem quadrant_residues (n : ℕ) :
    (quadrant n = (1, 1) ↔ n % 20 = 1 ∨ n % 20 = 9) ∧
      (quadrant n = (-1, -1) ↔ n % 20 = 3 ∨ n % 20 = 7) ∧
      (quadrant n = (1, -1) ↔ n % 20 = 13 ∨ n % 20 = 17) ∧
      (quadrant n = (-1, 1) ↔ n % 20 = 11 ∨ n % 20 = 19) := by
  obtain ⟨p1, p3, -⟩ := portal_sign n
  obtain ⟨n1, nm, -⟩ := note_sign n
  simp only [quadrant, Prod.mk.injEq]
  rw [p1, p3, n1, nm]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> constructor <;> intro h <;> omega

/-! ## 4. Judging

"Does it judge `χ_{−20}(p)` completely?" is asked of a reading of the prime. Neither half judges
alone; the two together do. The witnesses are small: `3` and `13` look alike mod 5, `3` and `11`
look alike mod 4, and `3` is two short while `11` and `13` are one long. -/

/-- If something computed from a reading judges, the reading itself judges. Read the other way:
nothing computed from a reading that does not judge can judge. -/
theorem Judges.of_comp {α β : Type*} {J : ℕ → α} (g : α → β)
    (h : Judges (fun p => g (J p))) : Judges J :=
  fun p q hp hq hpq => h p q hp hq (congrArg g hpq)

/-- **The pair judges.** The two signs together, the quadrant, judge every prime, the two
ramified ones included. -/
theorem pair_judges : Judges (fun p : ℕ => quadrant p) := by
  intro p q _ _ h
  have h' : quadrant (p : ℤ) = quadrant (q : ℤ) := h
  rw [judgement_of_quadrant, judgement_of_quadrant, h']

/-- `3` is two short: it sits in the quadrant `(−,−)`. -/
private lemma judgement_three : χ_neg20 ((3 : ℕ) : ℤ) = 1 := by
  rw [judgement_of_quadrant, ((quadrant_residues 3).2.1).mpr (Or.inl rfl)]
  norm_num

/-- `11` is one long: it sits in the quadrant `(−,+)`. -/
private lemma judgement_eleven : χ_neg20 ((11 : ℕ) : ℤ) = -1 := by
  rw [judgement_of_quadrant, ((quadrant_residues 11).2.2.2).mpr (Or.inl rfl)]
  norm_num

/-- `13` is one long: it sits in the quadrant `(+,−)`. -/
private lemma judgement_thirteen : χ_neg20 ((13 : ℕ) : ℤ) = -1 := by
  rw [judgement_of_quadrant, ((quadrant_residues 13).2.2.1).mpr (Or.inl rfl)]
  norm_num

/-- The residue mod 5 does not judge: `3` and `13` agree mod 5 and are judged differently. -/
private lemma not_judges_mod_five : ¬ Judges (fun p : ℕ => (p : ZMod 5)) := by
  intro h
  have h3 := h 3 13 Nat.prime_three (by norm_num) (by decide)
  rw [judgement_three, judgement_thirteen] at h3
  norm_num at h3

/-- **The Note half does not judge alone.** Nothing read from `p mod 5` judges: `3` and `13`
agree mod 5 and are judged differently. The Note sign is read from `p mod 5` (`note_sign`), and
the Note sign fixes how the `p`-th power returns the twelve-star (`twelve_star_pow`). -/
theorem note_alone {α : Type*} (g : ZMod 5 → α) : ¬ Judges (fun p : ℕ => g (p : ZMod 5)) :=
  fun h => not_judges_mod_five (Judges.of_comp g h)

/-- The residue mod 4 does not judge: `3` and `11` agree mod 4 and are judged differently. -/
private lemma not_judges_mod_four : ¬ Judges (fun p : ℕ => (p : ZMod 4)) := by
  intro h
  have h3 := h 3 11 Nat.prime_three (by norm_num) (by decide)
  rw [judgement_three, judgement_eleven] at h3
  norm_num at h3

/-- **The Portal half does not judge alone.** Nothing read from `p mod 4` judges. -/
theorem portal_alone {α : Type*} (g : ZMod 4 → α) : ¬ Judges (fun p : ℕ => g (p : ZMod 4)) :=
  fun h => not_judges_mod_four (Judges.of_comp g h)

/-- The Note sign `χ₅(p)` alone does not judge. -/
theorem note_sign_alone : ¬ Judges (fun p : ℕ => χ₅ (p : ℤ)) := by
  intro h
  refine note_alone (fun a : ZMod 5 => χ₅ a) ?_
  intro p q hp hq hpq
  refine h p q hp hq ?_
  show χ₅ ((p : ℤ) : ZMod 5) = χ₅ ((q : ℤ) : ZMod 5)
  rw [Int.cast_natCast, Int.cast_natCast]
  exact hpq

/-- The Portal sign `χ_{−4}(p)` alone does not judge. -/
theorem portal_sign_alone : ¬ Judges (fun p : ℕ => ZMod.χ₄ (p : ℤ)) := by
  intro h
  refine portal_alone (fun a : ZMod 4 => ZMod.χ₄ a) ?_
  intro p q hp hq hpq
  refine h p q hp hq ?_
  show ZMod.χ₄ ((p : ℤ) : ZMod 4) = ZMod.χ₄ ((q : ℤ) : ZMod 4)
  rw [Int.cast_natCast, Int.cast_natCast]
  exact hpq

/-- The judgement depends only on the residue mod 20. -/
private lemma judgement_congr {m n : ℤ} (h : (20 : ℤ) ∣ m - n) : χ_neg20 m = χ_neg20 n := by
  have hc : (m : ZMod (Nat.lcm 4 5)) = (n : ZMod (Nat.lcm 4 5)) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, χ_neg20_level]
    have h' : (20 : ℤ) ∣ n - m := by
      have := dvd_neg.mpr h
      rwa [neg_sub] at this
    exact_mod_cast h'
  rw [hc]

/-- `p mod 20` judges: the level of the judgement is 20, the product of the Portal's level 4 and
the Note's level 5. -/
theorem judges_mod_twenty : Judges (fun p : ℕ => (p : ZMod 20)) := by
  intro p q _ _ h
  have h' : (p : ZMod 20) = (q : ZMod 20) := h
  apply judgement_congr
  have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub (q : ℤ) (p : ℤ) 20).mp
    (by rw [Int.cast_natCast, Int.cast_natCast]; exact h'.symm)
  exact_mod_cast hdvd

/-! ## 5. The judge is the `p`-th power

Who renders the judgement? Raise a square root to the `p`-th power and it comes back as itself
or as its mirror, up to a multiple of `p`. The sign it comes back with is the judgement. For the
quarter turn `i` this is exact (`portal_pow`); for `√5` and `√−5` it holds modulo `p`. The laws
are stated in any commutative ring that contains the root, so no new home is built for them. -/

/-- **The engine.** A square root `x` of an integer `a`, raised to an odd prime power `p`, returns
`(a/p)·x` up to a multiple of `p`: `x^p = (x²)^{(p−1)/2}·x` and Euler's criterion. -/
theorem sqrt_pow_prime {R : Type*} [CommRing R] {a : ℤ} {x : R} (hx : x ^ 2 = (a : R))
    {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) :
    ∃ y : R, x ^ p = ((legendreSym p a : ℤ) : R) * x + (p : R) * y := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2
  have hdvd : (p : ℤ) ∣ a ^ (p / 2) - legendreSym p a :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (legendreSym p a) (a ^ (p / 2)) p).mp
      (by push_cast; exact legendreSym.eq_pow p a)
  obtain ⟨c, hc⟩ := hdvd
  have hcast : (a : R) ^ (p / 2) = ((legendreSym p a : ℤ) : R) + (p : R) * (c : R) := by
    have h := congrArg (Int.cast : ℤ → R) (sub_eq_iff_eq_add'.mp hc)
    push_cast at h
    exact h
  have hpow : x ^ p = (x ^ 2) ^ (p / 2) * x := by
    rw [← pow_mul, ← pow_succ]
    congr 1
    omega
  refine ⟨(c : R) * x, ?_⟩
  rw [hpow, hx, hcast]
  ring

/-- **The Note half.** `s² = 5` gives `s^p = χ₅(p)·s` up to a multiple of `p`: the `p`-th power
returns `√5` or its mirror `−√5`, and the sign is the Note sign. The step from `(5/p)` to
`χ₅(p) = (p/5)` is quadratic reciprocity, free of sign because `5 ≡ 1 (mod 4)`. -/
theorem note_pow {R : Type*} [CommRing R] {s : R} (hs : s ^ 2 = 5) {p : ℕ} [Fact p.Prime]
    (h2 : p ≠ 2) : ∃ y : R, s ^ p = ((χ₅ (p : ℤ) : ℤ) : R) * s + (p : R) * y := by
  have hrec : legendreSym p 5 = χ₅ (p : ℤ) := by
    rw [χ₅_eq_legendre]
    exact legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by decide) h2
  rw [← hrec]
  exact sqrt_pow_prime (a := 5) (by rw [hs]; norm_num) h2

/-- **THE THING.** `d² = −5` gives `d^p = χ_{−20}(p)·d` up to a multiple of `p`: the `p`-th power
returns `√−5` or its mirror `−√−5`, and the sign is the length judgement itself. -/
theorem thing_pow {R : Type*} [CommRing R] {d : R} (hd : d ^ 2 = -5) {p : ℕ} [Fact p.Prime]
    (h2 : p ≠ 2) : ∃ y : R, d ^ p = ((χ_neg20 (p : ℤ) : ℤ) : R) * d + (p : R) * y := by
  rw [χ_neg20_eq_legendre_negFive h2]
  exact sqrt_pow_prime (a := -5) (by rw [hd]; norm_num) h2

/-- **The two halves together.** `√−5 = i·√5`. With `i² = −1` and `s² = 5` in one ring, the power
of `i·s` is the power of `i` (exact, the Portal sign) times the power of `s` (modulo `p`, the Note
sign): the judgement of the product is the product of the judgements. Proved from the two halves
alone, without the Legendre symbol of `−5`. -/
theorem portal_note_pow {R : Type*} [CommRing R] {i s : R} (hi : i ^ 2 = -1) (hs : s ^ 2 = 5)
    {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) :
    ∃ y : R, (i * s) ^ p =
      ((ZMod.χ₄ (p : ℤ) * χ₅ (p : ℤ) : ℤ) : R) * (i * s) + (p : R) * y := by
  have hp : p.Prime := Fact.out
  obtain ⟨y, hy⟩ := note_pow hs h2
  refine ⟨((ZMod.χ₄ (p : ℤ) : ℤ) : R) * i * y, ?_⟩
  rw [mul_pow, portal_pow hi (hp.odd_of_ne_two h2), hy]
  push_cast
  ring

/-- Fermat for integers: `n^p = n` up to a multiple of `p`. -/
private lemma int_pow_prime (p : ℕ) [Fact p.Prime] (n : ℤ) : ∃ c : ℤ, n ^ p = n + (p : ℤ) * c := by
  have hdvd : (p : ℤ) ∣ n ^ p - n :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub n (n ^ p) p).mp
      (by push_cast; exact (ZMod.pow_card _).symm)
  obtain ⟨c, hc⟩ := hdvd
  exact ⟨c, sub_eq_iff_eq_add'.mp hc⟩

/-- An integer of THE THING is `a + b·√−5`. -/
private lemma pair_eq (a b : ℤ) : pairO a b = (a : 𝓞 K) + (b : 𝓞 K) * δO := by
  have h : (a : 𝓞 K) + (b : 𝓞 K) * δO = pairO (a + b * 0) (0 + b * 1) := by
    rw [← pair_add, ← pair_smul, ← δO_eq_pair, pairO_int]
  rw [h]
  simp

/-- The `p`-th power of `a + b·√−5` is `a + χ_{−20}(p)·b·√−5` up to a multiple of `p`. -/
private lemma pair_pow_prime {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) (a b : ℤ) :
    ∃ y : 𝓞 K, pairO a b ^ p = pairO a (χ_neg20 (p : ℤ) * b) + (p : 𝓞 K) * y := by
  have hp : p.Prime := Fact.out
  obtain ⟨c₁, hc₁⟩ := int_pow_prime p a
  obtain ⟨c₂, hc₂⟩ := int_pow_prime p b
  obtain ⟨y₀, hy₀⟩ := thing_pow (R := 𝓞 K) δO_sq h2
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (a : 𝓞 K) ((b : 𝓞 K) * δO)
  have ha : (a : 𝓞 K) ^ p = (a : 𝓞 K) + (p : 𝓞 K) * (c₁ : 𝓞 K) := by
    exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 K) hc₁
  have hb : (b : 𝓞 K) ^ p = (b : 𝓞 K) + (p : 𝓞 K) * (c₂ : 𝓞 K) := by
    exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 K) hc₂
  refine ⟨(c₁ : 𝓞 K) + (b : 𝓞 K) * y₀ + (c₂ : 𝓞 K) * ((χ_neg20 (p : ℤ) : ℤ) : 𝓞 K) * δO
    + (p : 𝓞 K) * (c₂ : 𝓞 K) * y₀ + (a : 𝓞 K) * ((b : 𝓞 K) * δO) * r, ?_⟩
  rw [pair_eq, pair_eq, hr, mul_pow, ha, hb, hy₀]
  push_cast
  ring

/-- **The judge is the `p`-th power; the verdict is "itself or its mirror".** On all of THE
THING's ring of integers, for an odd prime `p`: when the judgement is `+1` (two short) the `p`-th
power is the identity up to multiples of `p`; when it is `−1` (one long) it is the mirror
`conjO : a + b√−5 ↦ a − b√−5`. -/
theorem frobenius_is_mirror {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) (x : 𝓞 K) :
    (χ_neg20 (p : ℤ) = 1 → ∃ y : 𝓞 K, x ^ p = x + (p : 𝓞 K) * y) ∧
      (χ_neg20 (p : ℤ) = -1 → ∃ y : 𝓞 K, x ^ p = conjO x + (p : 𝓞 K) * y) := by
  obtain ⟨y, hy⟩ := pair_pow_prime h2 (intA x) (intB x)
  rw [← coe_eq_pair x] at hy
  constructor
  · intro h
    refine ⟨y, ?_⟩
    rw [hy, h, one_mul, ← coe_eq_pair x]
  · intro h
    refine ⟨y, ?_⟩
    rw [hy, h, neg_one_mul]
    rfl

/-! ## 6. The twelve-star under the `p`-th power

The coordinates of the twelve-star are `0`, `±1` and the golden ratio (`Icosahedral.qRaw`). The
golden ratio is `(1 + √5)/2`, so its `p`-th power follows the Note half: it returns `φ` when the
Note sign is `+1` and the mirror `1 − φ = σ(φ)` when it is `−1`. So the `p`-th power sends the
star to itself or to the mirrored star, and which of the two is the Note sign alone. -/

/-- Halving modulo an odd prime: `2u = p·z` gives `u = p·y`. -/
private lemma eq_prime_mul_of_two_mul {R : Type*} [CommRing R] {p : ℕ} (hodd : p % 2 = 1)
    {u z : R} (h : 2 * u = (p : R) * z) : ∃ y : R, u = (p : R) * y := by
  obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
  have hp : (p : R) = 2 * (m : R) + 1 := by
    rw [hm]
    push_cast
    ring
  refine ⟨u - (m : R) * z, ?_⟩
  calc u = (p : R) * u - (m : R) * (2 * u) := by rw [hp]; ring
    _ = (p : R) * (u - (m : R) * z) := by rw [h]; ring

/-- **The golden ratio under the `p`-th power.** `w² = w + 1` gives `w^p = w` up to a multiple of
`p` when the Note sign is `+1`, and `w^p = 1 − w` (the mirror) when it is `−1`. Every prime is
covered: at `p = 2` the Note sign is `−1` and `w² = (1 − w) + 2w`; at `p = 5` it is `0`. -/
theorem golden_pow {R : Type*} [CommRing R] {w : R} (hw : w ^ 2 = w + 1) (p : ℕ)
    [Fact p.Prime] :
    (χ₅ (p : ℤ) = 1 → ∃ y : R, w ^ p = w + (p : R) * y) ∧
      (χ₅ (p : ℤ) = -1 → ∃ y : R, w ^ p = (1 - w) + (p : R) * y) := by
  have hp : p.Prime := Fact.out
  by_cases h2 : p = 2
  · subst h2
    constructor
    · intro h
      exfalso
      have hm : χ₅ ((2 : ℕ) : ℤ) = -1 := (note_sign 2).2.1.mpr (Or.inl rfl)
      rw [hm] at h
      norm_num at h
    · intro _
      refine ⟨w, ?_⟩
      rw [hw]
      push_cast
      ring
  · have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2
    have hs : (2 * w - 1) ^ 2 = 5 := by
      have h4 : (2 * w - 1) ^ 2 = 4 * w ^ 2 - 4 * w + 1 := by ring
      rw [h4, hw]
      ring
    obtain ⟨y, hy⟩ := note_pow hs h2
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (1 : R) (2 * w - 1)
    obtain ⟨c, hc⟩ := int_pow_prime p 2
    have h2p : (2 : R) ^ p = 2 + (p : R) * (c : R) := by
      exact_mod_cast congrArg (Int.cast : ℤ → R) hc
    have hkey : 2 * w ^ p = 1 + ((χ₅ (p : ℤ) : ℤ) : R) * (2 * w - 1)
        + (p : R) * (y + (2 * w - 1) * r - (c : R) * w ^ p) := by
      have h1 : (2 * w) ^ p = (1 + (2 * w - 1)) ^ p := by
        congr 1
        ring
      rw [mul_pow, hr, one_pow, hy, h2p] at h1
      linear_combination h1
    constructor
    · intro h
      rw [h] at hkey
      push_cast at hkey
      obtain ⟨y', hy'⟩ := eq_prime_mul_of_two_mul hodd (u := w ^ p - w)
        (z := y + (2 * w - 1) * r - (c : R) * w ^ p) (by linear_combination hkey)
      exact ⟨y', by linear_combination hy'⟩
    · intro h
      rw [h] at hkey
      push_cast at hkey
      obtain ⟨y', hy'⟩ := eq_prime_mul_of_two_mul hodd (u := w ^ p - (1 - w))
        (z := y + (2 * w - 1) * r - (c : R) * w ^ p) (by linear_combination hkey)
      exact ⟨y', by linear_combination hy'⟩

/-- The `p`-th power of `a + b·w` (integers `a`, `b`; `w² = w + 1`) is `a + b·w` or `a + b·(1 − w)`
up to a multiple of `p`, by the Note sign. -/
private lemma golden_pair_pow {R : Type*} [CommRing R] {w : R} (hw : w ^ 2 = w + 1) (p : ℕ)
    [Fact p.Prime] (a b : ℤ) :
    (χ₅ (p : ℤ) = 1 →
        ∃ y : R, ((a : R) + (b : R) * w) ^ p = ((a : R) + (b : R) * w) + (p : R) * y) ∧
      (χ₅ (p : ℤ) = -1 →
        ∃ y : R, ((a : R) + (b : R) * w) ^ p = ((a : R) + (b : R) * (1 - w)) + (p : R) * y) := by
  have hp : p.Prime := Fact.out
  obtain ⟨c₁, hc₁⟩ := int_pow_prime p a
  obtain ⟨c₂, hc₂⟩ := int_pow_prime p b
  have ha : (a : R) ^ p = (a : R) + (p : R) * (c₁ : R) := by
    exact_mod_cast congrArg (Int.cast : ℤ → R) hc₁
  have hb : (b : R) ^ p = (b : R) + (p : R) * (c₂ : R) := by
    exact_mod_cast congrArg (Int.cast : ℤ → R) hc₂
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (a : R) ((b : R) * w)
  obtain ⟨g1, g2⟩ := golden_pow hw p
  constructor
  · intro h
    obtain ⟨y, hy⟩ := g1 h
    refine ⟨(c₁ : R) + (b : R) * y + (c₂ : R) * w + (p : R) * (c₂ : R) * y
      + (a : R) * ((b : R) * w) * r, ?_⟩
    rw [hr, mul_pow, ha, hb, hy]
    ring
  · intro h
    obtain ⟨y, hy⟩ := g2 h
    refine ⟨(c₁ : R) + (b : R) * y + (c₂ : R) * (1 - w) + (p : R) * (c₂ : R) * y
      + (a : R) * ((b : R) * w) * r, ?_⟩
    rw [hr, mul_pow, ha, hb, hy]
    ring

open scoped QuadraticAlgebra in
/-- **The judge of the Note half, on all of `ℤ[φ]`.** For every prime `p` and every `x` in
`ℤ[φ]` (`Quadratic.Zphi`): when the Note sign is `+1` the `p`-th power is the identity up to
multiples of `p`; when it is `−1` it is the mirror `σ = star`. -/
theorem zphi_frobenius (p : ℕ) [Fact p.Prime] (x : Quadratic.Zphi) :
    (χ₅ (p : ℤ) = 1 → ∃ y : Quadratic.Zphi, x ^ p = x + (p : Quadratic.Zphi) * y) ∧
      (χ₅ (p : ℤ) = -1 →
        ∃ y : Quadratic.Zphi, x ^ p = star x + (p : Quadratic.Zphi) * y) := by
  obtain ⟨a, b⟩ := x
  have hω : (ω : Quadratic.Zphi) ^ 2 = ω + 1 := by
    rw [sq, Quadratic.omega_sq_zphi]
    ring
  have hx : (⟨a, b⟩ : Quadratic.Zphi) = (a : Quadratic.Zphi) + (b : Quadratic.Zphi) * ω := by
    ext <;> simp
  have hsx : star (⟨a, b⟩ : Quadratic.Zphi) =
      (a : Quadratic.Zphi) + (b : Quadratic.Zphi) * (1 - ω) := by
    ext <;> simp
  rw [hsx, hx]
  exact golden_pair_pow hω p a b

/-- **The twelve-star under the `p`-th power.** Every coordinate of the star (`Icosahedral.qRaw`,
the raw `ℤ[φ]` coordinates of `±Qᵢ`) returns, up to multiples of `p`, to itself when the Note
sign is `+1` and to its mirror `σ` when it is `−1`. The `p`-th power maps the star to the star or
to the mirrored star, and which of the two is `χ₅(p)`, the Note half alone. -/
theorem twelve_star_pow (p : ℕ) [Fact p.Prime] (i : Fin 6) (k : Fin 3) :
    (χ₅ (p : ℤ) = 1 → ∃ y : Quadratic.Zphi,
        Icosahedral.qRaw i k ^ p = Icosahedral.qRaw i k + (p : Quadratic.Zphi) * y) ∧
      (χ₅ (p : ℤ) = -1 → ∃ y : Quadratic.Zphi,
        Icosahedral.qRaw i k ^ p = star (Icosahedral.qRaw i k) + (p : Quadratic.Zphi) * y) :=
  zphi_frobenius p (Icosahedral.qRaw i k)

/-! ## 7. The four perfect ideals as moduli

KL16's four perfect ideals of `ℤ[φ]` share the factor `(2)⁴·(3)·(√5)` and have norm
`3,928,320 = 2⁸·3²·5·11·31`. A rational integer inside an ideal of that norm is a multiple of
`20`. So `p` read modulo any one of the four ideals already carries `p mod 20`, and judges. In
the proof the factor `2⁸` of the norm supplies the Portal's level `4` and the factor `5` supplies
the Note's level `5`; these are the norms of the shared factors `(2)⁴` and `(√5)`. -/

/-- An ideal of `ℤ[φ]` of norm `3,928,320` contains no rational integer other than multiples of
`81,840 = 2⁴·3·5·11·31`: `N(I)` divides `N((k)) = k²`, and `2⁸·3²·5·11·31` dividing `k²` forces
`16`, `3`, `5`, `11` and `31` to divide `k`. -/
private lemma integer_dvd_of_mem (I : Ideal (𝓞 KL16.K)) (hI : Ideal.absNorm I = 3928320) (k : ℤ)
    (hk : (k : 𝓞 KL16.K) ∈ I) : (81840 : ℤ) ∣ k := by
  have hmem : (((k.natAbs : ℕ) : ℤ) : 𝓞 KL16.K) ∈ I := by
    rcases Int.natAbs_eq k with h | h
    · rw [← h]
      exact hk
    · have h' : ((k.natAbs : ℕ) : ℤ) = -k := by omega
      rw [h', Int.cast_neg]
      exact I.neg_mem hk
  rw [Int.cast_natCast] at hmem
  have hle : Ideal.span {((k.natAbs : ℕ) : 𝓞 KL16.K)} ≤ I :=
    (Ideal.span_singleton_le_iff_mem I).mpr hmem
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [hI, Ideal.absNorm_span_natCast, RingOfIntegers.rank, KL16.finrank_K] at hdvd
  have h16 : 16 ∣ k.natAbs :=
    (Nat.pow_dvd_pow_iff two_ne_zero).mp (Dvd.dvd.trans (by norm_num) hdvd)
  have h3 : 3 ∣ k.natAbs :=
    Nat.prime_three.dvd_of_dvd_pow (Dvd.dvd.trans (by norm_num) hdvd)
  have h5 : 5 ∣ k.natAbs :=
    Nat.prime_five.dvd_of_dvd_pow (Dvd.dvd.trans (by norm_num) hdvd)
  have h11 : 11 ∣ k.natAbs :=
    (by norm_num : Nat.Prime 11).dvd_of_dvd_pow (Dvd.dvd.trans (by norm_num) hdvd)
  have h31 : 31 ∣ k.natAbs :=
    (by norm_num : Nat.Prime 31).dvd_of_dvd_pow (Dvd.dvd.trans (by norm_num) hdvd)
  have h48 : 16 * 3 ∣ k.natAbs := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h16 h3
  have h240 : 16 * 3 * 5 ∣ k.natAbs := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h48 h5
  have h2640 : 16 * 3 * 5 * 11 ∣ k.natAbs :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h240 h11
  have hall : 16 * 3 * 5 * 11 * 31 ∣ k.natAbs :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h2640 h31
  have hint : ((16 * 3 * 5 * 11 * 31 : ℕ) : ℤ) ∣ ((k.natAbs : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr hall
  have he : ((16 * 3 * 5 * 11 * 31 : ℕ) : ℤ) = 81840 := by norm_num
  rw [he] at hint
  exact Int.dvd_natAbs.mp hint

/-- **The level of a perfect ideal.** An ideal of `ℤ[φ]` of norm `3,928,320` contains no rational
integer other than multiples of `20`. No splitting data is used. -/
theorem perfect_ideal_level (I : Ideal (𝓞 KL16.K)) (hI : Ideal.absNorm I = 3928320) (k : ℤ)
    (hk : (k : 𝓞 KL16.K) ∈ I) : (20 : ℤ) ∣ k :=
  Dvd.dvd.trans (by norm_num) (integer_dvd_of_mem I hI k hk)

/-- **A modulus of level 20 judges.** If the only rational integers in an ideal `I` are the
multiples of `20`, then `p` read modulo `I` judges: two primes with the same residue differ by a
multiple of `20`. -/
theorem judges_of_level {S : Type*} [CommRing S] (I : Ideal S)
    (hI : ∀ k : ℤ, (k : S) ∈ I → (20 : ℤ) ∣ k) :
    Judges (fun p : ℕ => Ideal.Quotient.mk I (p : S)) := by
  intro p q _ _ h
  have h' : Ideal.Quotient.mk I (p : S) = Ideal.Quotient.mk I (q : S) := h
  rw [Ideal.Quotient.eq] at h'
  apply judgement_congr
  apply hI
  push_cast
  exact h'

/-- **Each of the four perfect ideals judges.** `p` read modulo any one of KL16's four perfect
ideals determines `χ_{−20}(p)`. The ideals are built from KL16's borrowed `SplittingData`; the
judging itself uses only their norm. Each ideal judges alone; the two choices that tell the four
ideals apart (which prime above 11, which above 31) play no part. -/
theorem perfect_ideals_judge (sd : KL16.SplittingData) :
    Judges (fun p : ℕ => Ideal.Quotient.mk (KL16.a₁ sd) (p : 𝓞 KL16.K)) ∧
      Judges (fun p : ℕ => Ideal.Quotient.mk (KL16.a₂ sd) (p : 𝓞 KL16.K)) ∧
      Judges (fun p : ℕ => Ideal.Quotient.mk (KL16.a₃ sd) (p : 𝓞 KL16.K)) ∧
      Judges (fun p : ℕ => Ideal.Quotient.mk (KL16.a₄ sd) (p : 𝓞 KL16.K)) :=
  ⟨judges_of_level _ (perfect_ideal_level _ (KL16.a₁_norm sd)),
    judges_of_level _ (perfect_ideal_level _ (KL16.a₂_norm sd)),
    judges_of_level _ (perfect_ideal_level _ (KL16.a₃_norm sd)),
    judges_of_level _ (perfect_ideal_level _ (KL16.a₄_norm sd))⟩

/-- `81,840` lies in `(2)⁴·(3)·(√5)·x·y` whenever `x` has norm `11` and `y` has norm `31`: an
ideal contains its own norm. -/
private lemma const_mem_base_mul (sd : KL16.SplittingData) {x y : Ideal (𝓞 KL16.K)}
    (hx : Ideal.absNorm x = 11) (hy : Ideal.absNorm y = 31) :
    (81840 : 𝓞 KL16.K) ∈ KL16.base sd * x * y := by
  have h5 : (5 : 𝓞 KL16.K) ∈ sd.p5 := by
    have h := Ideal.absNorm_mem sd.p5
    rw [sd.p5_norm] at h
    exact_mod_cast h
  have h11 : (11 : 𝓞 KL16.K) ∈ x := by
    have h := Ideal.absNorm_mem x
    rw [hx] at h
    exact_mod_cast h
  have h31 : (31 : 𝓞 KL16.K) ∈ y := by
    have h := Ideal.absNorm_mem y
    rw [hy] at h
    exact_mod_cast h
  have hbase : (2 ^ 4 * 3 * 5 : 𝓞 KL16.K) ∈ KL16.base sd :=
    Ideal.mul_mem_mul (Ideal.mul_mem_mul
      (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self 2) 4)
      (Ideal.mem_span_singleton_self 3)) h5
  have h := Ideal.mul_mem_mul (Ideal.mul_mem_mul hbase h11) h31
  have he : (81840 : 𝓞 KL16.K) = 2 ^ 4 * 3 * 5 * 11 * 31 := by norm_num
  rw [he]
  exact h

/-- **The four perfect ideals are one reader on rational integers.** Each of the four contains
exactly the multiples of `81,840 = 2⁴·3·5·11·31`. So `p` read modulo any of the four is the same
reading, `p mod 81,840`; what tells the four ideals apart does not show on rational primes read
this way. -/
theorem perfect_ideals_integers (sd : KL16.SplittingData) (k : ℤ) :
    ((k : 𝓞 KL16.K) ∈ KL16.a₁ sd ↔ (81840 : ℤ) ∣ k) ∧
      ((k : 𝓞 KL16.K) ∈ KL16.a₂ sd ↔ (81840 : ℤ) ∣ k) ∧
      ((k : 𝓞 KL16.K) ∈ KL16.a₃ sd ↔ (81840 : ℤ) ∣ k) ∧
      ((k : 𝓞 KL16.K) ∈ KL16.a₄ sd ↔ (81840 : ℤ) ∣ k) := by
  have key : ∀ {I : Ideal (𝓞 KL16.K)}, Ideal.absNorm I = 3928320 →
      (81840 : 𝓞 KL16.K) ∈ I → ((k : 𝓞 KL16.K) ∈ I ↔ (81840 : ℤ) ∣ k) := by
    intro I hI hmem
    constructor
    · exact integer_dvd_of_mem I hI k
    · rintro ⟨c, rfl⟩
      push_cast
      exact I.mul_mem_right _ hmem
  exact ⟨key (KL16.a₁_norm sd) (const_mem_base_mul sd sd.p11_norm sd.p31_norm),
    key (KL16.a₂_norm sd) (const_mem_base_mul sd sd.q11_norm sd.q31_norm),
    key (KL16.a₃_norm sd) (const_mem_base_mul sd sd.p11_norm sd.q31_norm),
    key (KL16.a₄_norm sd) (const_mem_base_mul sd sd.q11_norm sd.p31_norm)⟩

/-! ## 8. The quadrant also reads the class

The product of the two signs is the length judgement. The pair itself says more. THE THING has
class number 2, so a two-short prime has its two short ideals either both principal
(`p = x² + 5y²`) or both in the class of `𝔭₂` (`2p = x² + 5y²`). Which of the two is told by
which of the two equal-sign quadrants `p` sits in: `(+,+)` or `(−,−)`. -/

/-- A square of an integer is `0`, `1` or `4` modulo `8`. -/
private lemma int_sq_mod_eight (x : ℤ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have h : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨
      x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> simp [pow_two, Int.mul_emod, h]

/-- A square of an integer is `0`, `1` or `4` modulo `5`. -/
private lemma int_sq_mod_five (x : ℤ) : x ^ 2 % 5 = 0 ∨ x ^ 2 % 5 = 1 ∨ x ^ 2 % 5 = 4 := by
  have h : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  rcases h with h | h | h | h | h <;> simp [pow_two, Int.mul_emod, h]

/-- A prime other than `5` is not a multiple of `5`. -/
private lemma prime_mod_five_ne_zero {p : ℕ} [Fact p.Prime] (h5 : p ≠ 5) : p % 5 ≠ 0 := fun h =>
  h5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five Fact.out).mp (Nat.dvd_of_mod_eq_zero h)).symm

/-- **`p = x² + 5y²` puts `p` in the quadrant `(+,+)`.** Modulo 4 an odd `x² + y²` is `1`;
modulo 5 it is the nonzero square `x²`. -/
theorem quadrant_of_principal {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) (h5 : p ≠ 5) {x y : ℤ}
    (h : (p : ℤ) = x ^ 2 + 5 * y ^ 2) : quadrant p = (1, 1) := by
  have hp : p.Prime := Fact.out
  rw [(quadrant_residues p).1]
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2
  have h0 := prime_mod_five_ne_zero h5
  have hx8 := int_sq_mod_eight x
  have hy8 := int_sq_mod_eight y
  have hx5 := int_sq_mod_five x
  omega

/-- **`2p = x² + 5y²` puts `p` in the quadrant `(−,−)`.** Modulo 8, `x² + 5y²` is twice an odd
number only as `1 + 5 = 6`, so `p ≡ 3 (mod 4)`; modulo 5, `2p` is the nonzero square `x²`, so
`p ≡ 2` or `3`. -/
theorem quadrant_of_nonprincipal {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) (h5 : p ≠ 5) {x y : ℤ}
    (h : 2 * (p : ℤ) = x ^ 2 + 5 * y ^ 2) : quadrant p = (-1, -1) := by
  have hp : p.Prime := Fact.out
  rw [(quadrant_residues p).2.1]
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2
  have h0 := prime_mod_five_ne_zero h5
  have hx8 := int_sq_mod_eight x
  have hy8 := int_sq_mod_eight y
  have hx5 := int_sq_mod_five x
  omega

open scoped nonZeroDivisors in
/-- A principal ideal of THE THING has norm `a² + 5b²`. -/
private lemma norm_form_of_principal {I : Ideal (𝓞 K)} (h : I.IsPrincipal) :
    ∃ a b : ℤ, (Ideal.absNorm I : ℤ) = a ^ 2 + 5 * b ^ 2 := by
  obtain ⟨α, hα⟩ := Submodule.IsPrincipal.principal (S := I)
  refine ⟨intA α, intB α, ?_⟩
  have hn : Ideal.absNorm I = (Algebra.norm ℤ α).natAbs := by
    rw [hα, Ideal.absNorm_span_singleton]
  have hform := intNorm_pair (intA α) (intB α)
  rw [← coe_eq_pair α] at hform
  rw [hn, Int.natCast_natAbs, abs_of_nonneg (norm_nonneg α), hform]

open scoped nonZeroDivisors in
/-- Class number two: a nonzero ideal is principal, or becomes principal times `𝔭₂`. -/
private lemma principal_or_mul_p₂ {I : Ideal (𝓞 K)} (hI : I ∈ (Ideal (𝓞 K))⁰) :
    I.IsPrincipal ∨ (I * p₂).IsPrincipal := by
  rcases class_eq_one_or_p₂ (ClassGroup.mk0 ⟨I, hI⟩) with h | h
  · exact Or.inl ((ClassGroup.mk0_eq_one_iff hI).mp h)
  · right
    have hmem : I * p₂ ∈ (Ideal (𝓞 K))⁰ := mul_mem hI p₂_mem
    apply (ClassGroup.mk0_eq_one_iff hmem).mp
    have heq : (⟨I * p₂, hmem⟩ : (Ideal (𝓞 K))⁰) = ⟨I, hI⟩ * ⟨p₂, p₂_mem⟩ := rfl
    rw [heq, map_mul, h, ← pow_two, p₂_class_sq]

/-- **Class number two, read on norms.** For every nonzero ideal of THE THING, its norm `N` or
`2N` is of the form `a² + 5b²`: the ideal is principal, or it becomes principal after
multiplying by `𝔭₂`, the ideal of norm 2. Rests on `TheThing.class_eq_one_or_p₂`. -/
theorem ideal_norm_form (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    (∃ a b : ℤ, (Ideal.absNorm I : ℤ) = a ^ 2 + 5 * b ^ 2) ∨
      (∃ a b : ℤ, 2 * (Ideal.absNorm I : ℤ) = a ^ 2 + 5 * b ^ 2) := by
  have hmem := Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp
    (mt Ideal.absNorm_eq_zero_iff.mp hI)
  rcases principal_or_mul_p₂ hmem with h | h
  · exact Or.inl (norm_form_of_principal h)
  · right
    obtain ⟨a, b, hab⟩ := norm_form_of_principal h
    refine ⟨a, b, ?_⟩
    rw [← hab, map_mul, absNorm_p₂]
    push_cast
    ring

/-- A two-short prime is `x² + 5y²` or has its double of that form: apply `ideal_norm_form` to
one of its two short ideals. -/
private lemma form_of_two_short {p : ℕ} [Fact p.Prime] (hχ : χ_neg20 (p : ℤ) = 1) :
    (∃ x y : ℤ, (p : ℤ) = x ^ 2 + 5 * y ^ 2) ∨
      (∃ x y : ℤ, 2 * (p : ℤ) = x ^ 2 + 5 * y ^ 2) := by
  have hp : p.Prime := Fact.out
  obtain ⟨𝔮, -, -, -, -, hN, -, -⟩ := split_of_χ_one hχ
  have hne : 𝔮 ≠ ⊥ := by
    intro h
    rw [h, Ideal.absNorm_bot] at hN
    exact hp.ne_zero hN.symm
  have h := ideal_norm_form 𝔮 hne
  rwa [hN] at h

/-- **The quadrant judges the class.** For a prime `p ≠ 2, 5`: `p` sits in the quadrant `(+,+)`
exactly when `p = x² + 5y²` (its short ideals are principal), and in the quadrant `(−,−)` exactly
when `2p = x² + 5y²` (its short ideals are in the class of `𝔭₂`). The product of the two signs
reads the length; the pair reads the class as well. -/
theorem quadrant_judges_class {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) (h5 : p ≠ 5) :
    (quadrant p = (1, 1) ↔ ∃ x y : ℤ, (p : ℤ) = x ^ 2 + 5 * y ^ 2) ∧
      (quadrant p = (-1, -1) ↔ ∃ x y : ℤ, 2 * (p : ℤ) = x ^ 2 + 5 * y ^ 2) := by
  refine ⟨⟨fun hq => ?_, fun ⟨x, y, hxy⟩ => quadrant_of_principal h2 h5 hxy⟩,
    ⟨fun hq => ?_, fun ⟨x, y, hxy⟩ => quadrant_of_nonprincipal h2 h5 hxy⟩⟩
  · have hχ : χ_neg20 (p : ℤ) = 1 := by
      rw [judgement_of_quadrant, hq]
      norm_num
    rcases form_of_two_short hχ with h | ⟨x, y, hxy⟩
    · exact h
    · have hq' := quadrant_of_nonprincipal h2 h5 hxy
      rw [hq] at hq'
      exact absurd hq' (by decide)
  · have hχ : χ_neg20 (p : ℤ) = 1 := by
      rw [judgement_of_quadrant, hq]
      norm_num
    rcases form_of_two_short hχ with ⟨x, y, hxy⟩ | h
    · have hq' := quadrant_of_principal h2 h5 hxy
      rw [hq] at hq'
      exact absurd hq' (by decide)
    · exact h

/-- **The same, said on the ideal.** An ideal of norm `p` (`p ≠ 2, 5` prime) is principal exactly
when `p` sits in the quadrant `(+,+)`. In the quadrant `(−,−)` the two short ideals exist and
neither is principal. -/
theorem principal_iff_quadrant {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) (h5 : p ≠ 5)
    {𝔮 : Ideal (𝓞 K)} (hN : Ideal.absNorm 𝔮 = p) : 𝔮.IsPrincipal ↔ quadrant p = (1, 1) := by
  have hp : p.Prime := Fact.out
  constructor
  · intro h
    obtain ⟨a, b, hab⟩ := norm_form_of_principal h
    rw [hN] at hab
    exact quadrant_of_principal h2 h5 hab
  · intro hq
    have hmem := Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp
      (show Ideal.absNorm 𝔮 ≠ 0 by rw [hN]; exact hp.ne_zero)
    rcases principal_or_mul_p₂ hmem with h | h
    · exact h
    · obtain ⟨a, b, hab⟩ := norm_form_of_principal h
      rw [map_mul, absNorm_p₂, hN] at hab
      have hq' := quadrant_of_nonprincipal h2 h5 (x := a) (y := b)
        (by rw [← hab]; push_cast; ring)
      rw [hq] at hq'
      exact absurd hq' (by decide)

/-- A square of an integer has the parity of the integer. -/
private lemma int_sq_mod_two (x : ℤ) : x ^ 2 % 2 = x % 2 := by
  have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases h with h | h <;> simp [pow_two, Int.mul_emod, h]

/-- `2n = X² + 5Y²` is the same as `n = 2x² + 2xy + 3y²`: put `X = 2x + y`, `Y = y`. -/
private lemma double_form_iff (n : ℤ) :
    (∃ X Y : ℤ, 2 * n = X ^ 2 + 5 * Y ^ 2) ↔
      ∃ x y : ℤ, n = 2 * x ^ 2 + 2 * x * y + 3 * y ^ 2 := by
  constructor
  · rintro ⟨X, Y, h⟩
    have hX := int_sq_mod_two X
    have hY := int_sq_mod_two Y
    obtain ⟨x, hx⟩ : ∃ x, X = Y + 2 * x := ⟨(X - Y) / 2, by omega⟩
    subst hx
    refine ⟨x, Y, ?_⟩
    have h' : 2 * n = 2 * (2 * x ^ 2 + 2 * x * Y + 3 * Y ^ 2) := by
      rw [h]
      ring
    exact mul_left_cancel₀ two_ne_zero h'
  · rintro ⟨x, y, h⟩
    exact ⟨2 * x + y, y, by rw [h]; ring⟩

/-- **The two forms.** The working record's step 21 B, for every prime `p ≠ 2, 5`: `p` sits in
the quadrant `(+,+)` (`p ≡ 1, 9 mod 20`) exactly when `p = x² + 5y²`, and in the quadrant `(−,−)`
(`p ≡ 3, 7 mod 20`) exactly when `p = 2x² + 2xy + 3y²`. These are the two forms of discriminant
`−20`, one for each ideal class of THE THING. -/
theorem quadrant_reads_form {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) (h5 : p ≠ 5) :
    (quadrant p = (1, 1) ↔ ∃ x y : ℤ, (p : ℤ) = x ^ 2 + 5 * y ^ 2) ∧
      (quadrant p = (-1, -1) ↔
        ∃ x y : ℤ, (p : ℤ) = 2 * x ^ 2 + 2 * x * y + 3 * y ^ 2) := by
  obtain ⟨h1, h3⟩ := quadrant_judges_class h2 h5
  exact ⟨h1, h3.trans (double_form_iff (p : ℤ))⟩

end ExistenceSystem.LengthJudgement

end
