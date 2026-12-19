import ExistenceSystem.LengthJudgement

/-!
Spec for `ExistenceSystem.LengthJudgement` — the length judgement by halves
(RH Dance T4, step 22: the Portal half and the four quadrants). All mathematics: Kari A Light.

This file is the ledger of the step. Every statement of the step is written here once, as a
named `Prop` ending in `Statement`. A statement written here is STATED. A statement followed
by an `example` that closes it from the module is PROVED: the `example` does not elaborate
until the module proves the theorem it names, and that failure is the check each proof
starts from. A statement with no `example` is STATED and not proved. Every statement below
carries its `example`.

Run: `lake env lean checks/LengthJudgementSpec.lean`. Exit 0 means every `example` closes.

The statements are grouped as the module is: the Portal half, the agreement law, the four
quadrants, judging, the `p`-th power, the twelve-star, the four perfect ideals, the class.
-/

open ExistenceSystem ExistenceSystem.TheThing ExistenceSystem.Summit
open ExistenceSystem.LengthJudgement
open NumberField

universe u

namespace LengthJudgementSpec

/-! ## 1. The Portal half: the quarter-turn test -/

/-- An element with `i² = −1`, raised to an odd power `n`, returns as `χ_{−4}(n)·i`. -/
def PortalPowStatement : Prop :=
  ∀ (R : Type u) [CommRing R] (i : R), i ^ 2 = -1 → ∀ n : ℕ, Odd n →
    i ^ n = ((ZMod.χ₄ (n : ℤ) : ℤ) : R) * i

example : PortalPowStatement.{u} := fun _ _ _ hi _ hn => portal_pow hi hn

/-- The Portal sign read from `n mod 4`. -/
def PortalSignStatement : Prop :=
  ∀ n : ℕ, (ZMod.χ₄ (n : ℤ) = 1 ↔ n % 4 = 1) ∧ (ZMod.χ₄ (n : ℤ) = -1 ↔ n % 4 = 3) ∧
    (ZMod.χ₄ (n : ℤ) = 0 ↔ n % 2 = 0)

example : PortalSignStatement := portal_sign

/-- The Portal's own judgement in `ℤ[i]`, one long: `p` stays prime exactly when the sign is `−1`. -/
def PortalOneLongStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Prime (p : GaussianInt) ↔ ZMod.χ₄ (p : ℤ) = -1

example : PortalOneLongStatement := fun _ _ => portal_one_long_iff

/-- The Portal's own judgement in `ℤ[i]`, two short: `p = a² + b²` exactly when the sign is not `−1`. -/
def PortalTwoShortStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], (∃ a b : ℕ, a ^ 2 + b ^ 2 = p) ↔ ZMod.χ₄ (p : ℤ) ≠ -1

example : PortalTwoShortStatement := fun _ _ => portal_two_short_iff

/-- The Note sign read from `n mod 5`. -/
def NoteSignStatement : Prop :=
  ∀ n : ℕ, (χ₅ (n : ℤ) = 1 ↔ n % 5 = 1 ∨ n % 5 = 4) ∧
    (χ₅ (n : ℤ) = -1 ↔ n % 5 = 2 ∨ n % 5 = 3) ∧ (χ₅ (n : ℤ) = 0 ↔ n % 5 = 0)

example : NoteSignStatement := note_sign

/-! ## 2. The agreement law -/

/-- Two short exactly when the Portal and the Note agree; one long exactly when they disagree. -/
def AgreementStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p ≠ 5 →
    (χ_neg20 (p : ℤ) = 1 ↔ ZMod.χ₄ (p : ℤ) = χ₅ (p : ℤ)) ∧
    (χ_neg20 (p : ℤ) = -1 ↔ ZMod.χ₄ (p : ℤ) = -χ₅ (p : ℤ))

example : AgreementStatement := fun _ _ h2 h5 => agreement h2 h5

/-- On C exactly at the two primes where one half is `0`. -/
def OnCStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], χ_neg20 (p : ℤ) = 0 ↔ p = 2 ∨ p = 5

example : OnCStatement := fun _ _ => on_C_iff

/-- Agreement gives the two short ideals. -/
def TwoShortOfAgreeStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p ≠ 5 → ZMod.χ₄ (p : ℤ) = χ₅ (p : ℤ) →
    ∃ 𝔮 𝔮' : Ideal (𝓞 K), 𝔮.IsPrime ∧ 𝔮'.IsPrime ∧ 𝔮 ≠ 𝔮' ∧
      Ideal.absNorm 𝔮 = p ∧ Ideal.absNorm 𝔮' = p ∧ 𝔮 * 𝔮' = Ideal.span {(p : 𝓞 K)}

example : TwoShortOfAgreeStatement := fun _ _ h2 h5 h => two_short_of_agree h2 h5 h

/-- Disagreement gives the one long ideal. -/
def OneLongOfDisagreeStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p ≠ 5 → ZMod.χ₄ (p : ℤ) = -χ₅ (p : ℤ) →
    (Ideal.span {(p : 𝓞 K)}).IsPrime ∧ ¬ ∃ I : Ideal (𝓞 K), Ideal.absNorm I = p

example : OneLongOfDisagreeStatement := fun _ _ h2 h5 h => one_long_of_disagree h2 h5 h

/-! ## 3. The four quadrants -/

/-- The judgement is the product of the quadrant's two signs. -/
def JudgementOfQuadrantStatement : Prop :=
  ∀ n : ℤ, χ_neg20 n = (quadrant n).1 * (quadrant n).2

example : JudgementOfQuadrantStatement := judgement_of_quadrant

/-- A prime other than 2 and 5 sits in exactly one of the four quadrants. -/
def QuadrantCasesStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p ≠ 5 →
    quadrant p = (1, 1) ∨ quadrant p = (-1, 1) ∨ quadrant p = (-1, -1) ∨ quadrant p = (1, -1)

example : QuadrantCasesStatement := fun _ _ h2 h5 => quadrant_cases h2 h5

/-- Each quadrant is two residue classes mod 20: eight classes, four quadrants. -/
def QuadrantResiduesStatement : Prop :=
  ∀ n : ℕ, (quadrant n = (1, 1) ↔ n % 20 = 1 ∨ n % 20 = 9) ∧
    (quadrant n = (-1, -1) ↔ n % 20 = 3 ∨ n % 20 = 7) ∧
    (quadrant n = (1, -1) ↔ n % 20 = 13 ∨ n % 20 = 17) ∧
    (quadrant n = (-1, 1) ↔ n % 20 = 11 ∨ n % 20 = 19)

example : QuadrantResiduesStatement := quadrant_residues

/-! ## 4. Judging -/

/-- If something computed from a reading judges, the reading itself judges. Read the other way:
nothing computed from a reading that does not judge can judge. -/
def JudgesOfCompStatement : Prop :=
  ∀ (α β : Type u) (J : ℕ → α) (g : α → β), Judges (fun p => g (J p)) → Judges J

example : JudgesOfCompStatement.{u} := fun _ _ _ g h => Judges.of_comp g h

/-- The pair (Portal sign, Note sign) judges completely. -/
def PairJudgesStatement : Prop :=
  Judges (fun p : ℕ => quadrant p)

example : PairJudgesStatement := pair_judges

/-- Nothing read from `p mod 5` judges. -/
def NoteAloneStatement : Prop :=
  ∀ (α : Type u) (g : ZMod 5 → α), ¬ Judges (fun p : ℕ => g (p : ZMod 5))

example : NoteAloneStatement.{u} := fun _ g => note_alone g

/-- Nothing read from `p mod 4` judges. -/
def PortalAloneStatement : Prop :=
  ∀ (α : Type u) (g : ZMod 4 → α), ¬ Judges (fun p : ℕ => g (p : ZMod 4))

example : PortalAloneStatement.{u} := fun _ g => portal_alone g

/-- The Note sign alone does not judge. -/
def NoteSignAloneStatement : Prop :=
  ¬ Judges (fun p : ℕ => χ₅ (p : ℤ))

example : NoteSignAloneStatement := note_sign_alone

/-- The Portal sign alone does not judge. -/
def PortalSignAloneStatement : Prop :=
  ¬ Judges (fun p : ℕ => ZMod.χ₄ (p : ℤ))

example : PortalSignAloneStatement := portal_sign_alone

/-- `p mod 20` judges. -/
def ModTwentyJudgesStatement : Prop :=
  Judges (fun p : ℕ => (p : ZMod 20))

example : ModTwentyJudgesStatement := judges_mod_twenty

/-! ## 5. The judge is the `p`-th power -/

/-- The engine of the section: a square root of an integer `a`, raised to an odd prime power,
returns itself times the Legendre symbol `(a/p)`, up to a multiple of `p`. -/
def SqrtPowStatement : Prop :=
  ∀ (R : Type u) [CommRing R] (a : ℤ) (x : R), x ^ 2 = (a : R) →
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      ∃ y : R, x ^ p = ((legendreSym p a : ℤ) : R) * x + (p : R) * y

example : SqrtPowStatement.{u} := fun _ _ _ _ hx _ _ h2 => sqrt_pow_prime hx h2

/-- The Note half: `s² = 5` gives `s^p = χ₅(p)·s` up to a multiple of `p`. -/
def NotePowStatement : Prop :=
  ∀ (R : Type u) [CommRing R] (s : R), s ^ 2 = 5 → ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∃ y : R, s ^ p = ((χ₅ (p : ℤ) : ℤ) : R) * s + (p : R) * y

example : NotePowStatement.{u} := fun _ _ _ hs _ _ h2 => note_pow hs h2

/-- THE THING: `d² = −5` gives `d^p = χ_{−20}(p)·d` up to a multiple of `p`. -/
def ThingPowStatement : Prop :=
  ∀ (R : Type u) [CommRing R] (d : R), d ^ 2 = -5 → ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∃ y : R, d ^ p = ((χ_neg20 (p : ℤ) : ℤ) : R) * d + (p : R) * y

example : ThingPowStatement.{u} := fun _ _ _ hd _ _ h2 => thing_pow hd h2

/-- The two halves together: with `i² = −1` and `s² = 5`, the power of `i·s` carries the product
of the Portal sign and the Note sign. -/
def PortalNotePowStatement : Prop :=
  ∀ (R : Type u) [CommRing R] (i s : R), i ^ 2 = -1 → s ^ 2 = 5 →
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      ∃ y : R, (i * s) ^ p = ((ZMod.χ₄ (p : ℤ) * χ₅ (p : ℤ) : ℤ) : R) * (i * s) + (p : R) * y

example : PortalNotePowStatement.{u} := fun _ _ _ _ hi hs _ _ h2 => portal_note_pow hi hs h2

/-- In THE THING's ring of integers the `p`-th power is the identity up to multiples of `p`
when the judgement is two short, and the mirror `conjO` when it is one long. -/
def FrobeniusIsMirrorStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ x : 𝓞 K,
    (χ_neg20 (p : ℤ) = 1 → ∃ y : 𝓞 K, x ^ p = x + (p : 𝓞 K) * y) ∧
    (χ_neg20 (p : ℤ) = -1 → ∃ y : 𝓞 K, x ^ p = conjO x + (p : 𝓞 K) * y)

example : FrobeniusIsMirrorStatement := fun _ _ h2 x => frobenius_is_mirror h2 x

/-! ## 6. The twelve-star under the `p`-th power -/

/-- `w² = w + 1` gives `w^p = w` or `w^p = 1 − w` up to a multiple of `p`, by the Note sign. -/
def GoldenPowStatement : Prop :=
  ∀ (R : Type u) [CommRing R] (w : R), w ^ 2 = w + 1 → ∀ (p : ℕ) [Fact p.Prime],
    (χ₅ (p : ℤ) = 1 → ∃ y : R, w ^ p = w + (p : R) * y) ∧
    (χ₅ (p : ℤ) = -1 → ∃ y : R, w ^ p = (1 - w) + (p : R) * y)

example : GoldenPowStatement.{u} := fun _ _ _ hw p _ => golden_pow hw p

/-- On all of `ℤ[φ]` the `p`-th power is the identity up to multiples of `p` when the Note sign
is `+1`, and the mirror `σ = star` when it is `−1`. -/
def ZphiFrobeniusStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (x : Quadratic.Zphi),
    (χ₅ (p : ℤ) = 1 → ∃ y : Quadratic.Zphi, x ^ p = x + (p : Quadratic.Zphi) * y) ∧
    (χ₅ (p : ℤ) = -1 → ∃ y : Quadratic.Zphi, x ^ p = star x + (p : Quadratic.Zphi) * y)

example : ZphiFrobeniusStatement := fun p _ x => zphi_frobenius p x

/-- The coordinates of the twelve-star: the `p`-th power returns the star when the Note sign is
`+1` and the mirrored star when it is `−1`, up to multiples of `p`. -/
def TwelveStarPowStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (i : Fin 6) (k : Fin 3),
    (χ₅ (p : ℤ) = 1 → ∃ y : Quadratic.Zphi,
      Icosahedral.qRaw i k ^ p = Icosahedral.qRaw i k + (p : Quadratic.Zphi) * y) ∧
    (χ₅ (p : ℤ) = -1 → ∃ y : Quadratic.Zphi,
      Icosahedral.qRaw i k ^ p = star (Icosahedral.qRaw i k) + (p : Quadratic.Zphi) * y)

example : TwelveStarPowStatement := fun p _ i k => twelve_star_pow p i k

/-! ## 7. The four perfect ideals as moduli -/

/-- An ideal of `ℤ[φ]` of norm 3,928,320 contains only rational integers divisible by 20. -/
def PerfectIdealLevelStatement : Prop :=
  ∀ I : Ideal (𝓞 KL16.K), Ideal.absNorm I = 3928320 →
    ∀ k : ℤ, (k : 𝓞 KL16.K) ∈ I → (20 : ℤ) ∣ k

example : PerfectIdealLevelStatement := fun I hI k hk => perfect_ideal_level I hI k hk

/-- A modulus whose only rational integers are the multiples of 20 judges. -/
def JudgesOfLevelStatement : Prop :=
  ∀ (S : Type u) [CommRing S] (I : Ideal S), (∀ k : ℤ, (k : S) ∈ I → (20 : ℤ) ∣ k) →
    Judges (fun p : ℕ => Ideal.Quotient.mk I (p : S))

example : JudgesOfLevelStatement.{u} := fun _ _ I hI => judges_of_level I hI

/-- `p` modulo each of the four perfect ideals judges. -/
def PerfectIdealsJudgeStatement : Prop :=
  ∀ sd : KL16.SplittingData,
    Judges (fun p : ℕ => Ideal.Quotient.mk (KL16.a₁ sd) (p : 𝓞 KL16.K)) ∧
    Judges (fun p : ℕ => Ideal.Quotient.mk (KL16.a₂ sd) (p : 𝓞 KL16.K)) ∧
    Judges (fun p : ℕ => Ideal.Quotient.mk (KL16.a₃ sd) (p : 𝓞 KL16.K)) ∧
    Judges (fun p : ℕ => Ideal.Quotient.mk (KL16.a₄ sd) (p : 𝓞 KL16.K))

example : PerfectIdealsJudgeStatement := perfect_ideals_judge

/-- The rational integers in each of the four perfect ideals are exactly the multiples of
`81840 = 2⁴·3·5·11·31`, the same for all four: read on rational integers, the four ideals are one
reader. -/
def PerfectIdealsIntegersStatement : Prop :=
  ∀ (sd : KL16.SplittingData) (k : ℤ),
    ((k : 𝓞 KL16.K) ∈ KL16.a₁ sd ↔ (81840 : ℤ) ∣ k) ∧
    ((k : 𝓞 KL16.K) ∈ KL16.a₂ sd ↔ (81840 : ℤ) ∣ k) ∧
    ((k : 𝓞 KL16.K) ∈ KL16.a₃ sd ↔ (81840 : ℤ) ∣ k) ∧
    ((k : 𝓞 KL16.K) ∈ KL16.a₄ sd ↔ (81840 : ℤ) ∣ k)

example : PerfectIdealsIntegersStatement := perfect_ideals_integers

/-! ## 8. The quadrant also reads the class -/

/-- `p = x² + 5y²` puts `p` in the quadrant `(+,+)`. -/
def QuadrantOfPrincipalStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p ≠ 5 → ∀ x y : ℤ, (p : ℤ) = x ^ 2 + 5 * y ^ 2 →
    quadrant p = (1, 1)

example : QuadrantOfPrincipalStatement := fun _ _ h2 h5 _ _ h => quadrant_of_principal h2 h5 h

/-- `2p = x² + 5y²` puts `p` in the quadrant `(−,−)`. -/
def QuadrantOfNonprincipalStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p ≠ 5 → ∀ x y : ℤ, 2 * (p : ℤ) = x ^ 2 + 5 * y ^ 2 →
    quadrant p = (-1, -1)

example : QuadrantOfNonprincipalStatement :=
  fun _ _ h2 h5 _ _ h => quadrant_of_nonprincipal h2 h5 h

/-- Class number two, read on norms: for every nonzero ideal of THE THING, its norm `N` or `2N`
is of the form `a² + 5b²`. -/
def IdealNormFormStatement : Prop :=
  ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
    (∃ a b : ℤ, (Ideal.absNorm I : ℤ) = a ^ 2 + 5 * b ^ 2) ∨
    (∃ a b : ℤ, 2 * (Ideal.absNorm I : ℤ) = a ^ 2 + 5 * b ^ 2)

example : IdealNormFormStatement := fun I hI => ideal_norm_form I hI

/-- The quadrant judges the class: `(+,+)` is exactly `p = x² + 5y²`, and `(−,−)` is exactly
`2p = x² + 5y²`. -/
def QuadrantJudgesClassStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p ≠ 5 →
    (quadrant p = (1, 1) ↔ ∃ x y : ℤ, (p : ℤ) = x ^ 2 + 5 * y ^ 2) ∧
    (quadrant p = (-1, -1) ↔ ∃ x y : ℤ, 2 * (p : ℤ) = x ^ 2 + 5 * y ^ 2)

example : QuadrantJudgesClassStatement := fun _ _ h2 h5 => quadrant_judges_class h2 h5

/-- The same, said on the ideal: an ideal of norm `p` is principal exactly when `p` sits in the
quadrant `(+,+)`. -/
def PrincipalIffQuadrantStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p ≠ 5 → ∀ 𝔮 : Ideal (𝓞 K), Ideal.absNorm 𝔮 = p →
    (𝔮.IsPrincipal ↔ quadrant p = (1, 1))

example : PrincipalIffQuadrantStatement :=
  fun _ _ h2 h5 _ hN => principal_iff_quadrant h2 h5 hN

/-- The two forms of the working record (step 21 B): `(+,+)` is exactly `p = x² + 5y²`, and `(−,−)`
is exactly `p = 2x² + 2xy + 3y²`. -/
def QuadrantReadsFormStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p ≠ 5 →
    (quadrant p = (1, 1) ↔ ∃ x y : ℤ, (p : ℤ) = x ^ 2 + 5 * y ^ 2) ∧
    (quadrant p = (-1, -1) ↔ ∃ x y : ℤ, (p : ℤ) = 2 * x ^ 2 + 2 * x * y + 3 * y ^ 2)

example : QuadrantReadsFormStatement := fun _ _ h2 h5 => quadrant_reads_form h2 h5

end LengthJudgementSpec
