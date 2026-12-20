# Sources and formalization choices

All mathematics: Kari A Light.

## The KL modules

The Note is Kari A Light's *THE EXACT AND FREE SYSTEM — AN EXISTENCE SYNTHESIS*.
Line references use the 1,539-line edition of `THE-NOTE-EDITED.md` (194,868 bytes).
The numbered references belong to the Note. Dates below refer to the author's records
cited in the original module headers.

- **KL7 and KL8.** The free directions form a real subspace. The statements about
  minimizers concern that subspace. A compact phason torus would need an additional
  quotient construction.
- **KL10.** The Note credits Kunin et al. for the conservation law at L1144 and
  L1152. It records an independent derivation and distinguishes the application
  from the known result. The formal theorem uses the translation symmetry at L909.
- **KL12 to KL14.** Kari chose the scalar residual as the argument of `free` and
  `bound` and supplied the recurrence as the coil law. KL12 and KL14 use
  `KL13.residual`. The real sequence in KL18 has its own definition.
- **KL15.** The 2026-08-18 entry reserves the wording about “total”. The formal
  claim is the trace identity at L1040. It neither singles out the trace among all
  possible readings nor interprets the units.
- **KL16.** Kari chose the ring of integers of the field obtained by adjoining a
  root of `X² − X − 1` to ℚ. This representation provides the Dedekind domain
  structure used for ideal arithmetic. The definition of a perfect ideal follows
  Hausman and Shapiro [53], *Comm. Pure Appl. Math.* 29 (1976), 323–341.
- **KL18 and KL27.** The 2026-08-20 entries specify the pair
  `A = φ^(3k)`, `B = σ(φ)^(3k)`. Their product has sign `(−1)^k` and absolute
  value 1 (Note L1267). KL18 proves both readings of the norm.
- **KL19.** The 2026-08-20 attribution credits Baake and Grimm [48] and Baake,
  Hermisson and Pleasants [49] for the premise concerning one local-isomorphism
  class. The consequence for finite-range Hamiltonians is Kari's.
- **KL23.** The rates satisfy `Γ_∥, Γ_⊥ ≥ 0` as written at L808. The wording
  “one positive number” at L809 would require a stronger hypothesis.
- **KL25.** The 2026-08-10 entry distinguishes the uniform phason shift
  in §4.10 from the use of `δ` in §4.9 and the scalar `δ = t√5` in §7.
- **KL26.** In her 2026-08-20 entry Kari describes *unbiased* as “the walk will
  not choose” and *knowing* as “it loses nothing, carrying forward the value it
  was born with.” The 2026-08-21 entry mentions a comparison with the square-root
  error. The Lean results concern moments at a fixed time, relative entropy,
  a volume limit and the pointwise Onsager–Machlup density.

## The field and the critical trajectory

The field report `qsqrt5-rep-s1` supplied the arithmetic description of ℚ(√−5).
Its §7 reserves the author's questions about the names. The chapter on the field
keeps those questions separate from the theorems.

On 2026-10-23 Kari described “tangential extrapolation at the entropy-static-face
dimension” as a candidate approach. The comparison with the conserved coordinate
of KL10 motivates the critical trajectory. The proof of constancy for its real
coordinate computes that coordinate directly. The trajectory is not assumed to be a
solution of the KL10 gradient flow.

## The length judgement and near-admissibility

The 2026-10-17 working record on the cusp and the zeros relates the two sign rules
to the product χ_{−20}. Its 2026-10-19 entry reads “the signed motion is Frob_p =
identity (split) or the C-reflection (inert), sign = chi_-20(p)”. The instruction
“'side.' is not binary” distinguishes the two sides of C from the signs in the
formal statements. The four sign pairs are not identified with the four perfect ideals.

The quotation in `NearAdmissibility.lean` records Kari’s wording of 2026-11-06.
