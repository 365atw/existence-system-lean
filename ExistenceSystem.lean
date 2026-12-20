module

public import ExistenceSystem.Lucas
public import ExistenceSystem.Quadratic
public import ExistenceSystem.Icosahedral
public import ExistenceSystem.IcosahedralRep
public import ExistenceSystem.Landau
public import ExistenceSystem.EulerLagrange
public import ExistenceSystem.TheThing
public import ExistenceSystem.Summit
public import ExistenceSystem.SummitHalfPlane
public import ExistenceSystem.SummitStrip
public import ExistenceSystem.SummitFrontiers
public import ExistenceSystem.NearAdmissibility
public import ExistenceSystem.ShadowProposition
public import ExistenceSystem.LengthJudgement

public import ExistenceSystem.KL1
public import ExistenceSystem.KL2
public import ExistenceSystem.KL3
public import ExistenceSystem.KL4
public import ExistenceSystem.KL5
public import ExistenceSystem.KL6
public import ExistenceSystem.KL7
public import ExistenceSystem.KL8
public import ExistenceSystem.KL9
public import ExistenceSystem.KL10
public import ExistenceSystem.KL12
public import ExistenceSystem.KL13
public import ExistenceSystem.KL14
public import ExistenceSystem.KL15
public import ExistenceSystem.KL16
public import ExistenceSystem.KL17
public import ExistenceSystem.KL18
public import ExistenceSystem.KL19
public import ExistenceSystem.KL20
public import ExistenceSystem.KL21
public import ExistenceSystem.KL22
public import ExistenceSystem.KL23
public import ExistenceSystem.KL24
public import ExistenceSystem.KL25
public import ExistenceSystem.KL26
public import ExistenceSystem.KL27

/-!
# Arithmetic of ℚ(√−5) and the numbered results of Kari A Light

All mathematics: Kari A Light.

Start with `TheThing.classNumber_eq_two` and `Summit.splitting_of_χ`. The latter
determines the prime-power coefficients used in `Summit.dedekindZeta_factorization`
for `1 < Re s`. See `Summit.stripZeroFree_iff` and `Summit.rh_one_piece_strip` for
the role of the strip hypothesis. `LengthJudgement.agreement` and
`LengthJudgement.quadrant_reads_form` connect character signs to quadratic forms.

## KL index

The numbering follows Kari A Light’s Note. The 26 KL modules retain its labels.

* `KL1`  For n ≥ 2 the positive root of xⁿ = x + 1 is unique and decreases to 1 as n grows.
* `KL2`  Every rational polynomial vanishing at φ is divisible by X² − X − 1.
* `KL3`  For r > 0 the quartic potential has exactly two minima, at ±√r.
* `KL4`  Irrationality rules out integer relations with 1 but does not guarantee a quadratic lift.
* `KL5`  No three distinct signed star vectors sum to zero. The two second-shell lengths have ratio φ.
* `KL6`  A monomial with index sum zero is constant under uniform perpendicular shifts.
* `KL7`  For a differentiable energy, invariance along a subspace forces the mixed Hessian block to vanish.
* `KL8`  All shifts along a symmetry subspace minimize the restricted energy. A linear bias separates the quartic wells.
* `KL9`  Nonnegative mobility gives energy dissipation. With the mean derivative formula, equal endpoint stresses conserve the mean.
* `KL10`  For symmetric mobility, a translation symmetry along an eigenvector gives a conserved coordinate.
* `KL11`  KL19 assumes equal patch frequencies within each local-isomorphism class. There is no separate KL11 module.
* `KL12`  A positive residual is free and a zero residual is bound.
* `KL13`  Multiplication by φ⁻³ preserves strict positivity at every finite iteration.
* `KL14`  The residual map has a unique fixed point at zero and the iterates converge to it.
* `KL15`  The two shifted conjugate terms mφ − δ and m(1 − φ) + δ sum to m.
* `KL16`  Given prime splitting data, four perfect ideals of ℤ[φ] form two conjugate pairs.
* `KL17`  The assumed block implications and character identities give one scalar per summand.
* `KL18`  φⁿ + (1 − φ)ⁿ is the Lucas number Lₙ. The second summand tends to zero.
* `KL19`  Equal patch frequencies give equal energy densities for every finite-range interaction.
* `KL20`  The six star vectors are independent over ℤ. Physical projection is injective on the lattice.
* `KL21`  A lattice sum vanishes exactly when either projection vanishes.
* `KL22`  A monomial phase is trivial under all translations exactly when the index sum vanishes.
* `KL23`  Both character indicators equal 1. The two-rate conclusion uses block and positivity hypotheses.
* `KL24`  For gradient-only dependence the one-variable Euler–Lagrange expression is a negative derivative.
* `KL25`  In the wall model, enough steps bound the barrier independently of system size.
* `KL26`  The assumed second moments give a mean-square displacement proportional to time.
* `KL27`  Conjugation on ℚ(√5) fixes ℚ and negates the trace-zero line.
-/
