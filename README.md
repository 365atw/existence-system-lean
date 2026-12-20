# The One Piece

Lean 4 and Mathlib formalize the arithmetic of ℚ(√−5) and results from
*THE EXACT AND FREE SYSTEM — AN EXISTENCE SYNTHESIS*.

All mathematics: Kari A Light.

## Start here

1. [`TheThing.classNumber_eq_two`](ExistenceSystem/TheThing/ClassGroup.lean) gives the two ideal classes of ℚ(√−5).
2. [`Summit.splitting_of_χ`](ExistenceSystem/Summit.lean) tells how each rational prime factors using χ_{−20}.
3. [`Summit.dedekindZeta_factorization`](ExistenceSystem/SummitHalfPlane.lean) gives ζ_K(s) = ζ(s) L(s, χ_{−20}) for Re s > 1.
4. [`Summit.stripZeroFree_iff` and `Summit.rh_one_piece_strip`](ExistenceSystem/SummitStrip.lean) identify the two factor conditions and give the conclusion for a continuation under the strip hypothesis.
5. [`LengthJudgement.agreement` and `quadrant_reads_form`](ExistenceSystem/LengthJudgement.lean) connect the two signs to the forms x² + 5y² and 2x² + 2xy + 3y².

[Field arithmetic](#field-arithmetic) · [Summit](#summit) · [Length judgement](#length-judgement-by-halves) · [KL index](#kl-index) · [Sources](#sources-and-labels) · [Build](#build-and-check)

[The protected direction](docs/shadow-proposition.md) presents her collaboration proposal and a separate sufficient condition for pinning zeros to the line.

## KL index

<details>
<summary>Show the 26 Lean modules in the Note’s order and the premise associated with KL11</summary>

| Entry | Mathematical content |
| --- | --- |
| [KL1](ExistenceSystem/KL1.lean) | For n ≥ 2 the positive root of xⁿ = x + 1 is unique and decreases to 1 as n grows. |
| [KL2](ExistenceSystem/KL2.lean) | Every rational polynomial vanishing at φ is divisible by X² − X − 1. |
| [KL3](ExistenceSystem/KL3.lean) | For r > 0 the quartic potential has exactly two minima, at ±√r. |
| [KL4](ExistenceSystem/KL4.lean) | Irrationality rules out integer relations with 1 but does not guarantee a quadratic lift. |
| [KL5](ExistenceSystem/KL5.lean) | No three distinct signed star vectors sum to zero. The two second-shell lengths have ratio φ. |
| [KL6](ExistenceSystem/KL6.lean) | A monomial with index sum zero is constant under uniform perpendicular shifts. |
| [KL7](ExistenceSystem/KL7.lean) | For a differentiable energy, invariance along a subspace forces the mixed Hessian block to vanish. |
| [KL8](ExistenceSystem/KL8.lean) | All shifts along a symmetry subspace minimize the restricted energy. A linear bias separates the quartic wells. |
| [KL9](ExistenceSystem/KL9.lean) | Nonnegative mobility gives energy dissipation. With the mean derivative formula, equal endpoint stresses conserve the mean. |
| [KL10](ExistenceSystem/KL10.lean) | For symmetric mobility, a translation symmetry along an eigenvector gives a conserved coordinate. |
| KL11 | KL19 assumes equal patch frequencies within each local-isomorphism class. There is no separate KL11 module. |
| [KL12](ExistenceSystem/KL12.lean) | A positive residual is free and a zero residual is bound. |
| [KL13](ExistenceSystem/KL13.lean) | Multiplication by φ⁻³ preserves strict positivity at every finite iteration. |
| [KL14](ExistenceSystem/KL14.lean) | The residual map has a unique fixed point at zero and the iterates converge to it. |
| [KL15](ExistenceSystem/KL15.lean) | The two shifted conjugate terms mφ − δ and m(1 − φ) + δ sum to m. |
| [KL16](ExistenceSystem/KL16.lean) | Given prime splitting data, four perfect ideals of ℤ[φ] form two conjugate pairs. |
| [KL17](ExistenceSystem/KL17.lean) | The assumed block implications and character identities give one scalar per summand. |
| [KL18](ExistenceSystem/KL18.lean) | φⁿ + (1 − φ)ⁿ is the Lucas number Lₙ. The second summand tends to zero. |
| [KL19](ExistenceSystem/KL19.lean) | Equal patch frequencies give equal energy densities for every finite-range interaction. |
| [KL20](ExistenceSystem/KL20.lean) | The six star vectors are independent over ℤ. Physical projection is injective on the lattice. |
| [KL21](ExistenceSystem/KL21.lean) | A lattice sum vanishes exactly when either projection vanishes. |
| [KL22](ExistenceSystem/KL22.lean) | A monomial phase is trivial under all translations exactly when the index sum vanishes. |
| [KL23](ExistenceSystem/KL23.lean) | Both character indicators equal 1. The two-rate conclusion uses block and positivity hypotheses. |
| [KL24](ExistenceSystem/KL24.lean) | For gradient-only dependence the one-variable Euler–Lagrange expression is a negative derivative. |
| [KL25](ExistenceSystem/KL25.lean) | In the wall model, enough steps bound the barrier independently of system size. |
| [KL26](ExistenceSystem/KL26.lean) | The assumed second moments give a mean-square displacement proportional to time. |
| [KL27](ExistenceSystem/KL27.lean) | Conjugation on ℚ(√5) fixes ℚ and negates the trace-zero line. |

</details>

## Field arithmetic

[TheThing.lean](ExistenceSystem/TheThing.lean) imports six chapters. They share the namespace
`ExistenceSystem.TheThing`. Write δ = √−5 and K = ℚ(√−5).

- [Integers](ExistenceSystem/TheThing/Integers.lean) identifies the ring of integers with ℤ[δ].
  In the basis 1, δ the norm is a² + 5b². `discr_eq_neg_twenty` computes the discriminant −20.
- [Units](ExistenceSystem/TheThing/Units.lean) proves `isUnit_iff`. Only ±1 are units.
  The same norm form represents neither 2 nor 3.
- [Factorizations of 6](ExistenceSystem/TheThing/SixFactorizations.lean) gives
  `six_factorizations`, the element identity 6 = 2·3 = (1 + δ)(1 − δ).
  The irreducible element 2 is not prime (`not_uniqueFactorization_elements`).
- [Ideal classes](ExistenceSystem/TheThing/ClassGroup.lean) gives the ideal identities
  `span_six_eq_prime_factors` and `span_six_eq_conj_factors`.
  Here (2) = 𝔭₂² and (3) = 𝔭₃𝔭₃′. The class of 𝔭₂ = (2, 1 + δ) generates the class group
  (`p₂_order`, `class_eq_one_or_p₂`, `classNumber_eq_two`).
- [Characters](ExistenceSystem/TheThing/Characters.lean) proves `χ_neg20_eq_mul`,
  the identity χ_{−20} = χ_{−4} · χ₅ on integers.
- [Examples of splitting](ExistenceSystem/TheThing/Splitting.lean) applies a single norm argument to
  7, 67 and 107 (`seven_home`, `sixtySeven_home`, `oneHundredSeven_home`).
  In each case the two prime ideals belong to the class of 𝔭₂.

The module states what the field is. "What the Pit is made of," and whether Portal / Pit /
THE THING are the same, is her open question — not answered, not adjudicated. Report §7: those questions
"are untouched by the theorems in §1–§5." `Summit` does not answer them.

## Summit

The summit is not proved. The top result is `rh_one_piece_strip` (`SummitStrip`). It takes one
hypothesis, `stripZeroFree`, and does not discharge it.

[Summit.lean](ExistenceSystem/Summit.lean) starts with the splitting law.
The primes 2 and 5 ramify. At every other prime, χ_{−20}(p) = 1 gives splitting
and χ_{−20}(p) = −1 gives inertia. For a split prime, `split_of_χ_one` chooses
t² ≡ −5 (mod p) and constructs (p, t + δ) and (p, t − δ).

[SummitHalfPlane.lean](ExistenceSystem/SummitHalfPlane.lean) counts ideals of norm pᵏ.
There are k + 1 for a split prime, one for a ramified prime and, for an inert prime,
one when k is even and none when k is odd. Together with `idealCount_mul`, this
proves `halfPlane_holds`. Mathlib defines `dedekindZeta K` by its Dirichlet series.
The factorization theorem uses the half-plane of absolute convergence.

[SummitStrip.lean](ExistenceSystem/SummitStrip.lean) proves that the product is a
continuation (`zetaProduct_isContinuation`) and that any such continuation agrees with it
on ℂ ∖ {1} (`continuation_unique`). The functional equations reflect nontrivial zeros
by s ↦ 1 − s. Nonvanishing for Re s ≥ 1 leaves the strip 1/2 < Re s < 1.
`stripZeroFree_iff` gives the equivalence with `RiemannHypothesis ∧ dirichletZeroLine`.
The final section relates the earlier `Frontier` formulation to this condition.
Construct and unpack `Frontier` with just `riemann` and `dirichlet`. For `h : Frontier`,
`h.half` still works through the theorem `Frontier.half`.

Along 1/2 + it the real coordinate is constant (`alphaForced`), its derivative is zero
and the imaginary coordinate is unbounded (`noTerminatingOmega`).
`criticalTangent_eq_I_mul_transverse` compares the two derivatives of the product.
These facts supply the antecedent of `TangentialExtrapolation`. The splitting
and continuation arguments do not use that implication.

### Three ways to express a condition on zeros

[SummitFrontiers.lean](ExistenceSystem/SummitFrontiers.lean) uses
`stripZeroFree_iff_zeroLine` to relate the strip condition to the location of nontrivial zeros.

- **Sequences.** `LiPositive lam` means that the real sequence `lam` is nonnegative from
  index 1. `LiCriterion lam` assumes an equivalence with the two conditions on the factors.
  The Keiper–Li coefficients of ξ_K motivate the definition but are not defined here.
  The criterion of Li and Bombieri–Lagarias is cited. `liPositive_iff_stripZeroFree`
  requires the criterion as a hypothesis.
- **Operators.** `HilbertPolyaCorrespondence T` represents each nontrivial zero as
  1/2 + γi for an eigenvalue γ of T. Given symmetry, γ is real. This suffices for
  `stripZeroFree_of_hilbertPolya`. Constructing T and its eigenvectors is a separate task.
- **Counts.** `ZeroCount` supplies the finite set of distinct zeros through every height.
  `countsAgree_iff_stripZeroFree` says that equality of the count on the line and the total
  count at every height is equivalent to the strip condition.

## Length judgement by halves

[LengthJudgement.lean](ExistenceSystem/LengthJudgement.lean) compares the signs
χ_{−4} and χ₅. Their product is χ_{−20}. Here the twelve-star consists of the
six vectors `Icosahedral.qRaw` and their negatives. The module studies how much
information about a prime each reading supplies.

`quadrant n` is the pair (Portal sign, Note sign). `Judges J` says that two
primes indistinguishable by J have the same χ_{−20}. The module proves the
statements listed in [LengthJudgementSpec.lean](checks/LengthJudgementSpec.lean).

- The Portal half. `portal_pow`: `i^n = χ_{−4}(n)·i` for odd `n`, exact, in any commutative ring with
  `i² = −1`. `portal_sign`, `note_sign`: the two signs read from `n mod 4` and `n mod 5`.
  `portal_one_long_iff`, `portal_two_short_iff`: the Portal's own judgement in `ℤ[i]`
- The agreement law. `agreement`: two short exactly when the two signs are equal, one long exactly when
  they are opposite. `on_C_iff`: `χ_{−20}(p) = 0` exactly at `2` and `5`
- The four quadrants. `quadrant_residues`: `(+,+) = {1, 9}`, `(−,−) = {3, 7}`, `(+,−) = {13, 17}`,
  `(−,+) = {11, 19}` mod 20
- Judging. `pair_judges`: the pair judges. `note_alone`, `portal_alone`: nothing read from `p mod 5`
  judges (`3` and `13`), and nothing read from `p mod 4` judges (`3` and `11`). `judges_mod_twenty`
- The judge is the `p`-th power, `p` an odd prime. `sqrt_pow_prime`: a square root of an integer `a`
  returns as `(a/p)` times itself, up to a multiple of `p`. `note_pow`, `thing_pow`, `portal_note_pow`
  are its faces. `frobenius_is_mirror`: on `𝓞 K` the `p`-th power is the identity (two short) or the
  mirror `conjO` (one long), up to multiples of `p`
- The twelve-star. `golden_pow`, `zphi_frobenius`, `twelve_star_pow`: the `p`-th power returns each
  coordinate of `Icosahedral.qRaw` to itself or to its mirror `σ`, by the Note sign alone
- The four perfect ideals as moduli. `perfect_ideal_level`: an ideal of `ℤ[φ]` of norm `3,928,320` holds
  no rational integer but multiples of `20`. `perfect_ideals_judge`: `p` modulo each of KL16's four
  ideals judges. `perfect_ideals_integers`: all four hold exactly the multiples of `81,840`
- The class. `quadrant_judges_class`, `quadrant_reads_form`: `(+,+)` exactly when `p = x² + 5y²`, `(−,−)`
  exactly when `p = 2x² + 2xy + 3y²`. `principal_iff_quadrant`, `ideal_norm_form`

The module leaves open how her 12 relates to this reading and any assignment of
the four perfect ideals to the four sign quadrants. It does not construct ℚ(i, √5)
or an operator whose spectrum gives the zeros. The ideal statements use the
`SplittingData` hypothesis from KL16.

## Sources and labels

The Note is Kari A Light’s *THE EXACT AND FREE SYSTEM — AN EXISTENCE SYNTHESIS*.
For the manuscript, request `THE-NOTE-EDITED.md` from the author. This repository
does not distribute it. A reference such as “Note L909” uses the line numbers
of that edition. See [provenance](docs/provenance.md) for reading choices and dates.

| Label | Meaning in this guide |
| --- | --- |
| KL | Here KL labels Kari A Light’s numbered results. Each number identifies an entry in the Note, independent of proof order. |
| `A<n>` | A cited result or attribution in the Note, such as A7 for Schur’s lemma. |
| `U<n>` | A unit of mathematical material identified when planning the formalization. |
| `H<n>` | A record of a question about interpretation or scope. In the Note’s KL9, (H1) to (H9) instead number the assumptions of the evolution equation. |
| `I-<n>` | An entry in the source coverage list. |
| Ledger | The author’s dated record of statements and reading choices. |
| Map | The working notes relating parts of the manuscript to Lean declarations. |

The coverage list and map are working documents. The module headers and the
statements themselves specify the assumptions used here.

## [KL1](ExistenceSystem/KL1.lean) · One positive root in each dimension

For every integer `n ≥ 2`, `f(x) = x^n - x - 1` has exactly one positive real root, in `(1, 2)`.

- `existsUnique_pos_root`, `r_mem_Ioo`: exactly one positive root, and `rₙ ∈ (1, 2)` (Descartes' upper bound `Polynomial.roots_countP_pos_le_signVariations`; existence by `intermediate_value_Ioo`)
- `r_pow`, `r_succ_lt`, `one_lt_r`, `tendsto_r`: `rₙ^n = rₙ + 1`, `rₙ₊₁ < rₙ`, bounded below by 1, and `rₙ → 1`
- `planar_face`: `φ = r₂` (Mathlib's `Real.goldenRatio`)
- `spatial_face`, `rho_cube`, `rho_unique`: the plastic number `ρ = r₃`, the unique positive root of `x^3 = x + 1`

Only that mathematics is formalised; the prose on Note L86 after the mathematical sentence, and the picture in §1.2, are not encoded.

## [KL2](ExistenceSystem/KL2.lean) · The obstruction (§2.1)

§2.1: an exact algebraic characterisation of φ is a construction in which φ is an exact root.
In her field `ℚ(√5) = ExistenceSystem.Quadratic.K` (`QuadraticAlgebra ℚ 1 1`, the carrier KL27 uses),
that root is the generator `ω`.

- `minpoly_omega`, `minpoly_phi`: `minpoly ℚ ω = minpoly ℚ φ = X² - X - 1` (Note l.358; irreducible by inspection at `n = 2`, via `Quadratic.no_rational_root`)
- `carries_minpoly`: a polynomial over `ℚ` with `ω` as an exact root is divisible by `X² - X - 1`
- `agree`: any two such characterisations agree at φ (Note l.360)

Free selection is not encoded. This file closes the two-exact-functionals question only.

## [KL3](ExistenceSystem/KL3.lean) · The indifference theorem

For `r > 0`, the potential `V(x) = -(r/2)x² + ¼x⁴` has two wells of equal depth.

- `V_branches`: `V(√r) = V(-√r) = -r²/4`
- `critical_set`, `critical_set_ncard`: `V′` vanishes at exactly `0`, `√r`, `-√r`
- `minimizers_eq`, `minimizers_nontrivial`, `minimizers_ncard`: the minimizers of `V` over `ℝ` are exactly `√r` and `-√r`
- Supporting lemmas: `V_even` (`V(-x) = V(x)`), `hasDerivAt_V` / `deriv_V` (`V′(x) = -r x + x³`), `flow_eq_neg_deriv` (`r x - x³ = -V′(x)`)

Only the mathematics of the potential is formalised; the prose concepts ("least-action drive", "provably indifferent", "exogenous", the cusp step of §3.3) are not encoded.

## [KL4](ExistenceSystem/KL4.lean) · Irrationality and quadratic lifts

`neverCloses_iff_irrational` characterizes irrational x by the absence of a nonzero
integer pair (a, b) with a + bx = 0. The golden ratio satisfies this condition and
admits a quadratic lift. In `discriminator` a Liouville number satisfies the first
condition but cannot be a root of a monic integer quadratic.

## [KL5](ExistenceSystem/KL5.lean) · Two shells

`no_closed_triad` excludes a zero sum of three distinct vectors chosen from the six normalized
star vectors and their negatives. For distinct indices the sums and differences
give squared lengths 2 ± 2/√5. Their lengths have ratio φ (`shell_ratio`).

## [KL6](ExistenceSystem/KL6.lean) · No pinning by a uniform shift

`phason_invariant_iff_closure` says that a monomial is invariant under every uniform
perpendicular shift precisely when its six-dimensional indices sum to zero.
Under this condition `phasonTerm_const` makes the term constant and
`no_pinning_iteratedFDeriv` makes every positive-order derivative vanish.

## [KL7](ExistenceSystem/KL7.lean) · Non-collapse

`constant_on_free` and `factorsThrough_quotient` take a translation-invariant energy
and a free subspace. The energy is constant on each coset, so it descends to the quotient.
`mixed_hessian_block_vanishes` gives the mixed derivative calculation. A separate
monomial argument relates physical and perpendicular invariance.

## [KL8](ExistenceSystem/KL8.lean) · Symmetry protection

In the quartic example the locus h = 0, r > 0 has measure zero in the parameter
plane (`normalFormLocus_volume_zero`). A nonzero linear bias separates the energies at
±√r. In the invariant case `symmetry_protection_upgrade` uses KL7 for an abstract
energy and KL6 for a monomial. It takes the energy symmetry as a hypothesis.

## [KL9](ExistenceSystem/KL9.lean) · Steering under gradient flow

`lyapunov_rate` computes the derivative of the energy along a solution.
`trajectory_unique` compares solutions for a Lipschitz vector field.
Given the derivative formula for the mean, equal endpoint fluxes give conservation
(`mean_conserved_of_boundary`). Convergence in `relaxes_to_mean` requires the
exponential estimate in `SpectralGapDecay`. The module does not derive this estimate.

## [KL10](ExistenceSystem/KL10.lean) · Lemma 4, the conservation statement

Note L104: "Every continuous symmetry of a potential is an exactly conserved quantity of the gradient flow that potential generates." The statement is known (A14/A18 — Kunin et al. — reached independently); what is new is its use, not the statement.
- `inner_gradient_eq_zero`: invariance under `x ↦ x + s v` gives `v · ∇J ≡ 0` (Note L909)
- `hasDerivAt_coord`, `conserved_coord`: if `Γ` is constant and symmetric and `Γ v = Γᵥ v`, then along any solution of `ẋ = −Γ ∇J` the coordinate `v · x` has derivative `0` and is constant
- `conserved_along_neg_gradient`: the gradient flow `ẋ = −∇J` (`Γ = id`)

Her `C¹` is `ContDiff ℝ 1`, on a complete real inner-product space. The formal statement is the body's one-parameter translation (Note L909). The list form's "every continuous symmetry", read as a general group action, is not encoded: the Note defines no such action, and A19 marks that case as a different object. The flow is a hypothesis on a curve; existence of solutions is not claimed. The prose after L911 is not encoded.

## [KL12](ExistenceSystem/KL12.lean) · Free and bound

For a real residual r, `free r` means r > 0 and `bound r` means r = 0. These predicates
are complementary for r ≥ 0. By KL13 a positive initial residual stays free at every
finite iteration (`residual_free`). The predicates act on numbers directly.

## [KL13](ExistenceSystem/KL13.lean) · Positivity of the residual

The coil law `r_{k+1} = φ^{-3} r_k` is taken as given. For `r₀ > 0` and `φ^{-3} > 0`,
`residual_pos`: `r_k > 0` for every finite `k`. Her list-form clause "no configuration is bound at
any finite coil" names KL12's *configuration*, whose type the Note does not give; that type is not
encoded.

## [KL14](ExistenceSystem/KL14.lean) · Fixed point of the coil map

On `[0, r₀]` with `0 ≤ r₀`, by Banach (`ContractingWith` with constant `φ^{-3}`):

- `fixedPoint_eq_zero`: `0` is the unique fixed point of `r ↦ φ^{-3} r`
- `ascent_tendsto_zero`: the residual sequence (the ascent) converges to `0`

Her clause "the bound configuration exists, is unique, and is the limit of the ascent" uses that
same undefined *configuration* type; only the fixed point and the limit are encoded.

## [KL15](ExistenceSystem/KL15.lean) · The trace identity

`piSwap_eq_m`: the §7.3 trace reading `π_swap(m·φ) = A' + B' = m` for every `δ`. The identity does
not depend on the coil. The "only determinate reading" past the trace, the units criterion, the
word *total*, and `E = mc²` are not encoded.

## [KL16](ExistenceSystem/KL16.lean) · Perfect ideals in ℤ[φ]

For a nonzero ideal 𝔞, perfection means that the sum of the norms of its ideal
divisors is twice its norm. The following results assume `SplittingData` for the
primes 2, 3, 5, 7, 11, 31 and 127. The repository does not construct these data.

- `four_perfect_ideals` gives four perfect ideals of norm 3,928,320.
- `sigma_orbits` proves distinctness and identifies two conjugate pairs.
- `classical_perfect_numbers_do_not_lift` rules out the principal ideals generated
  by 6, 28, 496 and 8128.

The claim of exhaustiveness through norm 10¹⁰ in `KL16_four_perfect_ideals`
is exactly its additional hypothesis `ExhaustiveToBound`. The three results above
do not need a search up to that bound.

## [KL17](ExistenceSystem/KL17.lean) · One ratio on each summand

`isotropic_one_ratio` uses the character identities of KL23. The block hypotheses
already give vanishing mixed blocks and scalar diagonal blocks once these identities
hold. No group action or equivariance proof appears here. `same_ratio_every_direction`
expresses scalar multiplication on one summand as an equality for every vector.

## [KL18](ExistenceSystem/KL18.lean) · The Conjugate Landing Theorem

Her title (Note L120). Formalised over ℝ with Mathlib's `Real.goldenRatio` (`φ`) and `Real.goldenConj`
(`ψ = σ(φ) = 1 - φ`).

- `lucas`: the Lucas numbers `L₀ = 2`, `L₁ = 1`, `Lₙ₊₂ = Lₙ₊₁ + Lₙ`
- `goldenRatio_pow_add_goldenConj_pow`: `φⁿ + σ(φ)ⁿ = Lₙ` — "the fold of the two conjugate faces is an exact
  whole number" (L1061), with the coil form `fold_coil` (`L_{3k}`) and base case `fold_coil_zero` (`= 2 = L₀`)
- `conj_neg`, `conj_abs_lt_one`, `goldenConj_pow_tendsto_zero`: the Pisot mechanism — `σ(φ) < 0`, `|σ(φ)| < 1`,
  so `σ(φ)ⁿ → 0` ("the alternating powers vanish", L1062)
- `face_par_irrational`, `face_perp_irrational`: for `k ≥ 1` neither face `φ^{3k}`, `σ(φ)^{3k}` is a whole
  number (L1062)
- `norm_pair` (`= (-1)ᵏ`), `norm_pair_abs` (`= 1`): "the norm of the pair is exactly 1 at every coil" (L1064)
- `residual_pos` (KL13), `residual_tendsto_zero`: the residual is strictly positive at every finite coil and
  converges to `0` ("none is arrived at", L983/L997)
- `piswap_trace`: part (b), `π_swap(m·φ) = A' + B' = m` for every `δ` (L1066/L1040, KL15)

The faces here are the real powers φ^{3k} and ψ^{3k}. The signed norm is (−1)ᵏ
and the absolute norm is 1. The identities hold for every k. Selecting a
distinguished coil is outside the statement.

## [KL19](ExistenceSystem/KL19.lean) · The NO BETTER Theorem (§4.8)

A finite-range interaction assigns an energy e(p) to each patch p of radius R.
`energyDensity` sums e(p) weighted by the patch frequencies over a finite patch type.
Equal frequencies give equal energy densities. Conversely, testing the indicator of
one patch at a time recovers all the frequencies (`freq_eq_of_energyDensity_eq`).

`no_better` takes `LIClassEqualFreq` as a hypothesis. Members of one local-isomorphism
class must have identical finite-patch frequencies. Under that premise no finite-range
interaction can rank one member below another. The Note cites [48, 49] for the premise.

The theorem concerns a fixed configuration. Temperature, interactions of unbounded
range, the point sets, the acceptance window and the phason torus are outside the model.

## [KL20](ExistenceSystem/KL20.lean) · The Star Independence Lemma, §4.6 Lemma 1

Her statement (Note L124/L266/L647, verbatim): "π_∥ restricted to ℒ is injective; equivalently
E_⊥ ∩ ℒ = {0}. The twelve-vector star admits no integer relation. Engine: irrationality of φ."
The formalization of the proof at L649 uses the star vectors of `ExistenceSystem.Icosahedral` and the field
`ℚ(√5)` of `ExistenceSystem.Quadratic`.

- `no_integer_relation`: **KL20** — if the integer combination `∑ᵢ nᵢ Qᵢ` has vanishing parallel
  projection (`piParallel (n·) = 0`), then `n = 0`
- `sigma_transfer`: "applying σ termwise gives `∑ nᵢ Qᵢ^⊥ = 0`" — a vanishing `π_∥` forces a vanishing
  `π_⊥`, via the one use of φ irrational (`Quadratic.embedPhi_injective`, `LinearIndependent ℤ ![1, φ]`)
- `piParallel_coe_eq`, `piPerp_coe_eq`: `π_∥`/`π_⊥` of an integer vector is `ι_φ`/`ι_ψ` of one element of ℚ(√5)
- `rawT_mulVec_injective`, `rawT_par`, `rawT_perp`, `joint_vanishing`: `π_∥ ⊕ π_⊥` is injective because
  `det rawM = 40√5 ≠ 0` (§4.1, `Icosahedral.det_rawM`); if both projections of a real vector vanish it is `0`
- `perp_inter_lattice_eq_zero`: the equivalent geometric form `E_⊥ ∩ ℒ = {0}` on the actual lattice `ℒ = A(ℤ⁶)`
- `parProj_injOn_lattice`: the first clause — `π_∥` restricted to `ℒ` is injective (`Set.InjOn`)

**Projections.** `π_∥`/`π_⊥` are the
module's `piParallel`/`piPerp` on an integer coefficient vector (`∑ cᵢ qVecᵢ`); `parProj` is the
physical projection of an actual vector of `ℝ⁶ = E_∥ ⊕ E_⊥` (its first three coordinates). The
cut-and-project reading of injectivity (Baake–Moody–Richard–Sing [67], "Established, cited, never
claimed", Note L272) and the numerical census of Appendix A.2 are not encoded.

## [KL21](ExistenceSystem/KL21.lean) · Closure under projection

`closure_transfer` shows that a finite sum of lattice vectors vanishes exactly when
its physical projection vanishes, and equivalently when its perpendicular projection
vanishes. This gives a well-defined additive `starMap` from the projected lattice
to the perpendicular space.

## [KL22](ExistenceSystem/KL22.lean) · Admissibility

`phase_trivial_iff` tests a phase against all translations. If one component of the
wavevector is nonzero, a translation in that direction gives phase −1.
`admissible_iff_closure` then uses injectivity on the lattice to recover the
six-dimensional index sum.

## [KL23](ExistenceSystem/KL23.lean) · Two real rates

The two three-dimensional characters have inner product zero and both Frobenius–Schur
indicators equal 1 (`inequivalent`, `fsIndicator_chi3`, `fsIndicator_chi3'`).
For `two_rate`, the block hypotheses supply the conclusions of Schur’s lemma
conditional on these identities. The group action and equivariance are absent.
The two quadratic-form inequalities give nonnegative rates. Zero is allowed.

## [KL24](ExistenceSystem/KL24.lean) · The gradient-only divergence formula

Closure cancels the phase of a Landau term (`landau_term_phase_trivial`).
For a finite sum of such terms `gradient_only_divergence` gives the negative
derivative of the supplied stress in one variable. The separate formula
`displayed_piStress` uses the stated symmetry of the tensor T.

## [KL25](ExistenceSystem/KL25.lean) · A bounded staircase barrier

In `WallModel` the cost of one step is tension times step strength times area.
Divide a nonnegative shift δ into N equal steps, with N positive and at least the wall area.
Then `staircase_bounded_barrier` bounds the cost of each step by τδ independently
of sample size. This bound concerns one step, not the sum of all the costs.

## [KL26](ExistenceSystem/KL26.lean) · The reduced random walk

At a fixed time, `IsReducedMeanWalk` supplies three centered, pairwise independent
increments with specified variances. `total_walk_variance` gives the variance of their
sum as 6 Γ k_B T t / vol. For positive mobility, `omDensity_eq_zero_iff` identifies
the velocities where the Onsager–Machlup density vanishes. No Brownian process or
path measure is constructed here.

## [KL27](ExistenceSystem/KL27.lean) · The Exact and Free Theorem, §7.3

Her title (Note L138). Two parts.

**Part A — the two faces (over ℝ).** "The same two faces give a Lucas number when added and a Fibonacci number
when subtracted" (L138):

- `fold_eq_lucas`: `φ^{3k} + σ(φ)^{3k} = L_{3k}` (reuses KL18)
- `diff_eq_sqrt5_fib`: `φ^{3k} - σ(φ)^{3k} = √5·F_{3k}` (Binet; Mathlib `Real.coe_fib_eq`)

**Part B — one reflection, two eigenspaces (in her field `ℚ(√5) = QuadraticAlgebra ℚ 1 1`, `σ = star`).**
"`σ` is self-adjoint for the trace form and of order two, so it is an orthogonal reflection … eigenvalues `+1`
and `-1` and nothing else" (L138):

- `no_rational_root`: `r² ≠ 1 + r` for every rational `r`. The `Fact` that makes `QuadraticAlgebra ℚ 1 1`
  a field lives in `ExistenceSystem.Quadratic`; this theorem is that statement (her `ℚ(√5)`)
- `sigma_involutive` (`σ² = id`, order two), `traceForm_self_adjoint` (`Tr(σ(x)·y) = Tr(x·σ(y))`)
- `fold_fixed`, `fold_eq_algebraMap_trace`: the `+1` side is the fold `x + σ(x)`, which is the trace — a scalar
- `diff_antifixed`, `diff_trace_zero`: the `-1` side is `x - σ(x)`, on the trace-zero line (where §7.3 confines `δ`)
- `fixed_iff_scalar`, `antifixed_iff_trace_zero`: the `+1` eigenspace is exactly `ℚ`, the `-1` eigenspace
  exactly the trace-zero line
- `reflection_decomposition`: every element splits as its `+1` half (the fold) plus its `-1` half (the difference)
- `eigenvalue_eq_one_or_neg_one`: any `σ`-eigenvalue of a nonzero vector is `+1` or `-1` ("nothing else")

The two faces here are A = φ^{3k} and B = σ(φ)^{3k} over ℝ. The fold is L_{3k}
and the difference is √5 F_{3k}. The theorem describes the eigenspaces of
conjugation. It leaves the interpretation of “freedom” to the author.

## [Near-admissibility](ExistenceSystem/NearAdmissibility.lean) on a bounded interval

Kari A Light writes "A state is admissible to within ε on a window of length T
exactly when its twist is no bigger than about ε/T. The states that pass this test but fail exact
invariance are precisely the near-misses."

- `phase_near_trivial_iff`: for `T > 0` and `0 ≤ ε < 2`, `e^{iuL}` stays within `ε` of `1` on `[0, T]`
  iff `|L| ≤ 2·arcsin(ε/2)/T`. It is `KL22.phase_trivial_iff` with the same one-point evaluation, cut
  down to fit the window. For `ε ≥ 2` the test passes every `L`, so the range is needed.
- `NearMiss`: passes the test and `L ≠ 0`, the imperfect bifurcations of an exact closure.
- `nearMiss_near_closure`: for triple products `A, B ∈ [M³, 8M³]` of the plain short sum with
  `L = log(B/A)`, every near-miss has `1 ≤ |B − A| ≤ 8·M³·ε'/T`, and every pair with
  `1 ≤ |B − A| ≤ M³·ε'/T` is a near-miss. `near_band_at_critical`: at `τ = 14/5` the band `M³/T` is
  `X^{1/15}`.
- `phase_trivial_iff_window`: her hypothesis is the `ε = 0` test in every direction, on any one window.

This names the near-misses. It does not bound their count, does not prove SC or AC(β), does not lower
the ceiling, and makes no claim about the Riemann hypothesis. The sum itself is not built.

## Shared definitions

KL18 uses `Lucas` and KL27 uses `Quadratic`. The coil faces are real numbers.
The trace identity `trace(ωⁿ) = Lₙ` is not part of this development.

- `Lucas` (`ExistenceSystem/Lucas.lean`): `L₀ = 2`, `L₁ = 1`, `Lₙ₊₂ = Lₙ₊₁ + Lₙ`, and
  `φⁿ + ψⁿ = Lₙ` (Note L1061). KL18's `lucas` is this definition.
- `Quadratic` (`ExistenceSystem/Quadratic.lean`): ℤ[φ] and ℚ(√5), `σ = star`, trace, norm, and the two
  real embeddings `embedPhi`, `embedPsi` (`QuadraticAlgebra.lift` at φ and at ψ). Note L214.
- `Icosahedral` (`ExistenceSystem/Icosahedral.lean`): the six vectors, the normalised star, `Qᵢ^⊥`,
  the rows `Gᵢ`, `AAᵀ = I`, the lattice `ℒ = A(ℤ⁶)`, and `det = 40√5` (Note L482–L508).
- `IcosahedralRep` (`ExistenceSystem/IcosahedralRep.lean`): the five class sizes and the character values
  of `Γ₃` and `Γ₃'` on ℚ(√5), with `σ` swapping them and the inner products `1` and `0` (Note L510–L514).
  No matrices and no action on ℤ⁶.
- `Landau` (`ExistenceSystem/Landau.lean`): the uniform-sector density, one term of `J` as one summand of
  that density (Note L615), both cubic displays (L602 and L619, not proved equal), and the slaving
  identity with the `O(η⁶)` remainder kept (Note L625–L627).
- `EulerLagrange` (`ExistenceSystem/EulerLagrange.lean`): the first-order operator, the chain rule of the
  first variation, and `Π` at quadratic order (Note L829–L836). `T_kmpq = T_pqkm` is a hypothesis.
  Landau does not import this module.

Omitted, because the Note does not define them: a concrete `Y ≅ A₅` isomorphism and a ℤ⁶ action; the
entries of `T` and `M` and the domain `Ω`; a general carrier for "every term of `J`"; the higher-order
admissible class; the bridge `trace(ωⁿ) = Lₙ`; an equality between the factor-2 cubic at L602 and the
cosine at L619.

## Build and check

Use Lean and Mathlib `v4.35.0-rc4` as pinned in this repository.

```sh
lake exe cache get
lake build
lake env lean checks/PrintAxioms.lean
lake env lean checks/LengthJudgementSpec.lean
```

The axiom audit is separate from the build. Its allowed axioms are `propext`,
`Classical.choice` and `Quot.sound`. Some declarations use no axioms.
[Per-module logs](logs/README) describe how to reproduce the reports.
