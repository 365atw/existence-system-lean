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

open ExistenceSystem.TheThing ExistenceSystem.Summit

/-! ## The two interfaces of the step -/

/-- The quadrant of an integer: its Portal sign `χ_{−4}` and its Note sign `χ₅`. -/
def quadrant (n : ℤ) : ℤ × ℤ := (ZMod.χ₄ n, χ₅ n)

/-- A reading `J` of a prime *judges* the length judgement completely when two primes that `J`
cannot tell apart always receive the same `χ_{−20}`. -/
def Judges {α : Type*} (J : ℕ → α) : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → J p = J q → χ_neg20 (p : ℤ) = χ_neg20 (q : ℤ)

end ExistenceSystem.LengthJudgement

end
