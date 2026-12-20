module

public import ExistenceSystem.TheThing.Units
import Mathlib.Tactic.IntervalCases

/-!
# Two factorizations of 6 in `ℤ[√−5]`

The identity `6 = 2 · 3 = (1 + δ)(1 − δ)` gives two factorizations into
irreducibles. The four factors are pairwise nonassociate. The element 2 is
irreducible but fails to be prime, so unique factorization of elements fails.

All mathematics: Kari A Light.
-/

@[expose] public section

noncomputable section

open scoped NumberField nonZeroDivisors

open NumberField Ideal

namespace ExistenceSystem.TheThing

/-! ## The four factors and their norms -/

lemma pairO_two : (2 : 𝓞 K) = pairO 2 0 := by
  apply RingOfIntegers.ext
  rw [coe_pairO, map_ofNat, map_zero, zero_mul, add_zero]
  exact (map_ofNat (algebraMap (𝓞 K) K) 2).symm

lemma pairO_three : (3 : 𝓞 K) = pairO 3 0 := by
  apply RingOfIntegers.ext
  rw [coe_pairO, map_ofNat, map_zero, zero_mul, add_zero]
  exact (map_ofNat (algebraMap (𝓞 K) K) 3).symm

lemma one_add_δO_eq : 1 + δO = pairO 1 1 := by
  apply RingOfIntegers.ext
  rw [coe_pairO]
  simp [coe_δO, map_one, one_mul]

lemma one_sub_δO_eq : 1 - δO = pairO 1 (-1) := by
  apply RingOfIntegers.ext
  rw [coe_pairO, sub_eq_add_neg]
  simp [coe_δO, map_one, map_neg, one_mul]

lemma norm_two : Algebra.norm ℤ (2 : 𝓞 K) = 4 := by
  rw [pairO_two, intNorm_pair]
  norm_num

lemma norm_three : Algebra.norm ℤ (3 : 𝓞 K) = 9 := by
  rw [pairO_three, intNorm_pair]
  norm_num

lemma norm_one_add : Algebra.norm ℤ (1 + δO) = 6 := by
  rw [one_add_δO_eq, intNorm_pair]
  norm_num

lemma norm_one_sub : Algebra.norm ℤ (1 - δO) = 6 := by
  rw [one_sub_δO_eq, intNorm_pair]
  norm_num

/-- `(1+δ)(1−δ) = 6`. -/
lemma mul_conj_δO : (1 + δO) * (1 - δO) = 6 := by
  calc
    (1 + δO) * (1 - δO) = 1 - δO ^ 2 := by ring
    _ = 1 - (-5) := by rw [δO_sq]
    _ = 6 := by ring

/-- `(2+2δ) − (−4+2δ) − 4 = 2`. -/
lemma two_lincomb :
    2 * (1 + δO) - (1 + δO) * (1 + δO) - ((2 : 𝓞 K) * 2) = 2 := by
  have hsq : (1 + δO) * (1 + δO) = 2 * δO - 4 := by
    calc
      (1 + δO) * (1 + δO) = 1 + 2 * δO + δO ^ 2 := by ring
      _ = 1 + 2 * δO + (-5) := by rw [δO_sq]
      _ = 2 * δO - 4 := by ring
  rw [hsq]
  ring

/-- `9 − 6 = 3`. -/
lemma three_lincomb : (3 : 𝓞 K) * 3 - (1 + δO) * (1 - δO) = 3 := by
  rw [mul_conj_δO]
  ring

/-- The cofactor witnessing `3(1+δ) ∈ (1−δ)`. -/
lemma three_one_add_factor : (1 - δO) * (-2 + δO) = 3 * (1 + δO) := by
  calc
    (1 - δO) * (-2 + δO) = -2 + 3 * δO - δO ^ 2 := by ring
    _ = -2 + 3 * δO - (-5) := by rw [δO_sq]
    _ = 3 * (1 + δO) := by ring

/-! ## Two factorizations into irreducibles -/

/-- `6 = 2·3 = (1+δ)(1−δ)`. -/
theorem six_factorizations :
    (6 : 𝓞 K) = 2 * 3 ∧ (6 : 𝓞 K) = (1 + δO) * (1 - δO) := by
  constructor
  · ring
  · exact mul_conj_δO.symm

lemma not_isUnit_of_norm {x : 𝓞 K} {n : ℕ} (hx : Algebra.norm ℤ x = (n : ℤ)) (hn : 1 < n) :
    ¬ IsUnit x := by
  intro h
  have hNu : IsUnit (Algebra.norm ℤ x) := h.map (Algebra.norm ℤ)
  rcases Int.isUnit_iff.mp hNu with h1 | h1
  · rw [hx] at h1
    have : n = 1 := by exact_mod_cast h1
    omega
  · have hpos := norm_nonneg x
    rw [h1] at hpos
    omega


/-- An element of norm `n > 1` is irreducible if the norm form represents no divisor
`d` with `1 < d < n`. In a nontrivial factorization either factor would supply such a `d`. -/
lemma irreducible_of_norm {x : 𝓞 K} {n : ℕ} (hx : Algebra.norm ℤ x = (n : ℤ)) (hn : 1 < n)
    (hno : ∀ d : ℕ, d ∣ n → 1 < d → d < n → ∀ a b : ℤ, a ^ 2 + 5 * b ^ 2 ≠ (d : ℤ)) :
    Irreducible x := by
  refine ⟨not_isUnit_of_norm hx hn, ?_⟩
  intro a b hab
  have hmul : Algebra.norm ℤ a * Algebra.norm ℤ b = (n : ℤ) := by
    rw [← map_mul (Algebra.norm ℤ), ← hab, hx]
  have habs : (Algebra.norm ℤ a).natAbs * (Algebra.norm ℤ b).natAbs = n := by
    have hcast := congrArg Int.natAbs hmul
    simpa [Int.natAbs_mul, Int.natAbs_natCast] using hcast
  set da := (Algebra.norm ℤ a).natAbs
  set db := (Algebra.norm ℤ b).natAbs
  have hdiv : da ∣ n := ⟨db, habs.symm⟩
  have hda_pos : 0 < da := by
    rcases da.eq_zero_or_pos with h0 | hp
    · rw [h0, zero_mul] at habs
      omega
    · exact hp
  by_cases h1 : da = 1
  · left
    have hNa : Algebra.norm ℤ a = 1 := by
      calc
        Algebra.norm ℤ a = |(Algebra.norm ℤ a)| := (abs_of_nonneg (norm_nonneg a)).symm
        _ = ((Algebra.norm ℤ a).natAbs : ℤ) := (Int.natCast_natAbs _).symm
        _ = 1 := by exact_mod_cast h1
    exact isUnit_of_norm_eq_one hNa
  · by_cases hn_eq : da = n
    · right
      have hdb1 : db = 1 :=
        Nat.eq_of_mul_eq_mul_left hda_pos (habs.trans (by
          rw [mul_one]
          exact hn_eq.symm))
      have hNb : Algebra.norm ℤ b = 1 := by
        calc
          Algebra.norm ℤ b = |(Algebra.norm ℤ b)| := (abs_of_nonneg (norm_nonneg b)).symm
          _ = ((Algebra.norm ℤ b).natAbs : ℤ) := (Int.natCast_natAbs _).symm
          _ = 1 := by exact_mod_cast hdb1
      exact isUnit_of_norm_eq_one hNb
    · have hle : da ≤ n := Nat.le_of_dvd (by omega) hdiv
      have hltn : da < n := lt_of_le_of_ne hle hn_eq
      have hlt1 : 1 < da := by
        have htwo : 2 ≤ da := (Nat.two_le_iff da).mpr ⟨ne_of_gt hda_pos, h1⟩
        omega
      have hcoord : (intA a) ^ 2 + 5 * (intB a) ^ 2 = (da : ℤ) := by
        rw [← intNorm_pair, ← coe_eq_pair a]
        calc
          Algebra.norm ℤ a = |(Algebra.norm ℤ a)| := (abs_of_nonneg (norm_nonneg a)).symm
          _ = ((Algebra.norm ℤ a).natAbs : ℤ) := (Int.natCast_natAbs _).symm
          _ = (da : ℤ) := rfl
      exact absurd hcoord (hno da hdiv hlt1 hltn (intA a) (intB a))

/-- `2` is irreducible. `a² + 5b² = 2` has no integer solution. -/
theorem irreducible_two : Irreducible (2 : 𝓞 K) := by
  refine irreducible_of_norm norm_two (by decide) ?_
  intro d hd hlt1 hltn a b h
  interval_cases d
  · exact no_norm_two a b h
  · exact absurd hd (by decide : ¬ (3 : ℕ) ∣ 4)

/-- `3` is irreducible. `a² + 5b² = 3` has no integer solution. -/
theorem irreducible_three : Irreducible (3 : 𝓞 K) := by
  refine irreducible_of_norm norm_three (by decide) ?_
  intro d hd hlt1 hltn a b h
  interval_cases d
  · exact absurd hd (by decide : ¬ (2 : ℕ) ∣ 9)
  · exact no_norm_three a b h
  · exact absurd hd (by decide : ¬ (4 : ℕ) ∣ 9)
  · exact absurd hd (by decide : ¬ (5 : ℕ) ∣ 9)
  · exact absurd hd (by decide : ¬ (6 : ℕ) ∣ 9)
  · exact absurd hd (by decide : ¬ (7 : ℕ) ∣ 9)
  · exact absurd hd (by decide : ¬ (8 : ℕ) ∣ 9)

/-- `1+δ` is irreducible. A factor would have norm `2` or `3`. -/
theorem irreducible_one_add : Irreducible (1 + δO) := by
  refine irreducible_of_norm norm_one_add (by decide) ?_
  intro d hd hlt1 hltn a b h
  interval_cases d
  · exact no_norm_two a b h
  · exact no_norm_three a b h
  · exact absurd hd (by decide : ¬ (4 : ℕ) ∣ 6)
  · exact absurd hd (by decide : ¬ (5 : ℕ) ∣ 6)

/-- `1−δ` is irreducible. -/
theorem irreducible_one_sub : Irreducible (1 - δO) := by
  refine irreducible_of_norm norm_one_sub (by decide) ?_
  intro d hd hlt1 hltn a b h
  interval_cases d
  · exact no_norm_two a b h
  · exact no_norm_three a b h
  · exact absurd hd (by decide : ¬ (4 : ℕ) ∣ 6)
  · exact absurd hd (by decide : ¬ (5 : ℕ) ∣ 6)

lemma not_dvd_of_norm {p x : 𝓞 K} {np nx : ℕ}
    (hp : Algebra.norm ℤ p = (np : ℤ)) (hx : Algebra.norm ℤ x = (nx : ℤ))
    (hnd : ¬ np ∣ nx) : ¬ p ∣ x := by
  intro h
  obtain ⟨c, hc⟩ := h
  have hmul : Algebra.norm ℤ x = Algebra.norm ℤ p * Algebra.norm ℤ c := by
    rw [hc, map_mul]
  rw [hp, hx] at hmul
  have : (np : ℤ) ∣ (nx : ℤ) := ⟨Algebra.norm ℤ c, hmul⟩
  exact hnd (Int.natCast_dvd_natCast.mp this)

/-- The element 2 is not prime. It divides `(1+δ)(1−δ) = 6` but neither factor,
since 4 does not divide 6. -/
theorem two_not_prime : ¬ Prime (2 : 𝓞 K) := by
  intro hp
  have hdvd : (2 : 𝓞 K) ∣ (1 + δO) * (1 - δO) := by
    rw [mul_conj_δO]
    exact ⟨3, by ring⟩
  rcases hp.dvd_or_dvd hdvd with h | h
  · exact not_dvd_of_norm norm_two norm_one_add (by decide : ¬ (4 : ℕ) ∣ 6) h
  · exact not_dvd_of_norm norm_two norm_one_sub (by decide : ¬ (4 : ℕ) ∣ 6) h

/-- Unique factorization of elements fails. -/
theorem not_uniqueFactorization_elements : ¬ UniqueFactorizationMonoid (𝓞 K) := by
  intro h
  haveI := h
  exact two_not_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp irreducible_two)

/-- Unique factorization of ideals holds, because `𝒪_K` is a Dedekind domain. -/
theorem uniqueFactorization_ideals : UniqueFactorizationMonoid (Ideal (𝓞 K)) :=
  inferInstance

lemma not_associated_of_norm {x y : 𝓞 K} {m n : ℕ}
    (hx : Algebra.norm ℤ x = (m : ℤ)) (hy : Algebra.norm ℤ y = (n : ℤ)) (hne : m ≠ n) :
    ¬ Associated x y := by
  intro h
  obtain ⟨u, hu⟩ := h
  have hmul := congrArg (Algebra.norm ℤ) hu
  rw [map_mul, hx, hy] at hmul
  have huu : IsUnit (u : 𝓞 K) := u.isUnit
  have hNu : Algebra.norm ℤ (u : 𝓞 K) = 1 := by
    rcases Int.isUnit_iff.mp (huu.map (Algebra.norm ℤ)) with h1 | h1
    · exact h1
    · have hpos := norm_nonneg (u : 𝓞 K)
      rw [h1] at hpos
      omega
  rw [hNu, mul_one] at hmul
  exact hne (by exact_mod_cast hmul)

/-- The two irreducible factorizations of `6` are distinct up to units. -/
theorem factorizations_not_associated :
    ¬ Associated (2 : 𝓞 K) (3 : 𝓞 K) ∧
    ¬ Associated (2 : 𝓞 K) (1 + δO) ∧
    ¬ Associated (2 : 𝓞 K) (1 - δO) ∧
    ¬ Associated (3 : 𝓞 K) (1 + δO) ∧
    ¬ Associated (3 : 𝓞 K) (1 - δO) ∧
    ¬ Associated (1 + δO) (1 - δO) := by
  refine ⟨not_associated_of_norm norm_two norm_three (by decide),
    not_associated_of_norm norm_two norm_one_add (by decide),
    not_associated_of_norm norm_two norm_one_sub (by decide),
    not_associated_of_norm norm_three norm_one_add (by decide),
    not_associated_of_norm norm_three norm_one_sub (by decide), ?_⟩
  rw [one_add_δO_eq, one_sub_δO_eq, ← conjO_pair]
  exact not_associated_conjO (by simp [intA_pair]) (by simp [intB_pair])

end ExistenceSystem.TheThing
