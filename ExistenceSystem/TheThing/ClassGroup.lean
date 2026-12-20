module

public import ExistenceSystem.TheThing.SixFactorizations

/-!
# The ideal class group of `ℚ(√−5)`

The ideal `𝔭₂ = (2, 1 + δ)` has norm 2. No element has this norm, so
`𝔭₂` is nonprincipal. The Minkowski bound shows that its class is the
only nontrivial class. Both primes over 3 belong to it.

All mathematics: Kari A Light.
-/

@[expose] public section

noncomputable section

open scoped NumberField nonZeroDivisors

open NumberField Ideal

namespace ExistenceSystem.TheThing

/-! ## Ideal factorization

The factorizations `(2) = 𝔭₂²` and `(3) = 𝔭₃ 𝔭₃′` give
`(6) = 𝔭₂² 𝔭₃ 𝔭₃′ = (1+δ)(1−δ)` as an equality of ideals.
-/

/-- `𝔭₂ = (2, 1+δ)`. -/
noncomputable def p₂ : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), 1 + δO}

/-- `𝔭₃ = (3, 1+δ)`. -/
noncomputable def p₃ : Ideal (𝓞 K) := Ideal.span {(3 : 𝓞 K), 1 + δO}

/-- `𝔭₃′ = (3, 1−δ)`. -/
noncomputable def p₃' : Ideal (𝓞 K) := Ideal.span {(3 : 𝓞 K), 1 - δO}

/-- `𝔭₂² = (2)`. -/
theorem p₂_sq : p₂ ^ 2 = Ideal.span {(2 : 𝓞 K)} := by
  unfold p₂
  rw [pow_two, Ideal.span_pair_mul_span_pair]
  apply le_antisymm
  · rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Ideal.mem_span_singleton.mpr ⟨2, rfl⟩
    · exact Ideal.mem_span_singleton.mpr ⟨1 + δO, rfl⟩
    · exact Ideal.mem_span_singleton.mpr ⟨1 + δO, mul_comm (1 + δO) 2⟩
    · refine Ideal.mem_span_singleton.mpr ⟨δO - 2, ?_⟩
      calc
        (1 + δO) * (1 + δO) = 1 + 2 * δO + δO ^ 2 := by ring
        _ = 1 + 2 * δO + (-5) := by rw [δO_sq]
        _ = 2 * δO - 4 := by ring
        _ = (2 : 𝓞 K) * (δO - 2) := by ring
  · rw [Ideal.span_singleton_le_iff_mem]
    have h1 : (2 : 𝓞 K) * 2 ∈
        Ideal.span {(2 : 𝓞 K) * 2, 2 * (1 + δO), (1 + δO) * 2, (1 + δO) * (1 + δO)} :=
      Ideal.subset_span (Set.mem_insert _ _)
    have h2 : 2 * (1 + δO) ∈
        Ideal.span {(2 : 𝓞 K) * 2, 2 * (1 + δO), (1 + δO) * 2, (1 + δO) * (1 + δO)} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have h4 : (1 + δO) * (1 + δO) ∈
        Ideal.span {(2 : 𝓞 K) * 2, 2 * (1 + δO), (1 + δO) * 2, (1 + δO) * (1 + δO)} :=
      Ideal.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    have hmem := sub_mem (sub_mem h2 h4) h1
    rw [two_lincomb] at hmem
    exact hmem

/-- `(3) = 𝔭₃ 𝔭₃′`. -/
theorem p₃_mul_p₃' : p₃ * p₃' = Ideal.span {(3 : 𝓞 K)} := by
  unfold p₃ p₃'
  rw [Ideal.span_pair_mul_span_pair]
  apply le_antisymm
  · rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Ideal.mem_span_singleton.mpr ⟨3, rfl⟩
    · exact Ideal.mem_span_singleton.mpr ⟨1 - δO, rfl⟩
    · exact Ideal.mem_span_singleton.mpr ⟨1 + δO, mul_comm (1 + δO) 3⟩
    · refine Ideal.mem_span_singleton.mpr ⟨2, ?_⟩
      rw [mul_conj_δO]
      exact (by ring : (3 : 𝓞 K) * 2 = 6).symm
  · rw [Ideal.span_singleton_le_iff_mem]
    have h9 : (3 : 𝓞 K) * 3 ∈
        Ideal.span {(3 : 𝓞 K) * 3, 3 * (1 - δO), (1 + δO) * 3, (1 + δO) * (1 - δO)} :=
      Ideal.subset_span (Set.mem_insert _ _)
    have h6 : (1 + δO) * (1 - δO) ∈
        Ideal.span {(3 : 𝓞 K) * 3, 3 * (1 - δO), (1 + δO) * 3, (1 + δO) * (1 - δO)} :=
      Ideal.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    have hmem := sub_mem h9 h6
    rw [three_lincomb] at hmem
    exact hmem

lemma absNorm_span_two : Ideal.absNorm (Ideal.span {(2 : 𝓞 K)}) = 4 := by
  have h := Ideal.absNorm_span_natCast (S := 𝓞 K) 2
  rw [RingOfIntegers.rank, finrank_K] at h
  simpa using h

lemma absNorm_span_three : Ideal.absNorm (Ideal.span {(3 : 𝓞 K)}) = 9 := by
  have h := Ideal.absNorm_span_natCast (S := 𝓞 K) 3
  rw [RingOfIntegers.rank, finrank_K] at h
  simpa using h

lemma absNorm_one_add : Ideal.absNorm (Ideal.span {1 + δO}) = 6 := by
  rw [Ideal.absNorm_span_singleton, norm_one_add]
  decide

lemma absNorm_one_sub : Ideal.absNorm (Ideal.span {1 - δO}) = 6 := by
  rw [Ideal.absNorm_span_singleton, norm_one_sub]
  decide

lemma absNorm_p₂ : Ideal.absNorm p₂ = 2 := by
  have h := congrArg Ideal.absNorm p₂_sq
  rw [pow_two, map_mul Ideal.absNorm, absNorm_span_two] at h
  have hsq : Ideal.absNorm p₂ * Ideal.absNorm p₂ = 4 := h
  match h0 : Ideal.absNorm p₂ with
  | 0 =>
      rw [h0] at hsq
      exact absurd hsq (by decide : (0 : ℕ) ≠ 4)
  | 1 =>
      rw [h0] at hsq
      exact absurd hsq (by decide : (1 : ℕ) ≠ 4)
  | 2 => rfl
  | n + 3 =>
      have hlt : 9 ≤ Ideal.absNorm p₂ * Ideal.absNorm p₂ := by
        have h3 : 3 ≤ Ideal.absNorm p₂ := by omega
        nlinarith
      rw [hsq] at hlt
      omega

lemma absNorm_p₃_dvd_three : Ideal.absNorm p₃ ∣ 3 := by
  have h := Ideal.absNorm_span_insert (3 : 𝓞 K) ({1 + δO} : Set (𝓞 K))
  rw [absNorm_one_add] at h
  have h9 : (Algebra.norm ℤ (3 : 𝓞 K)).natAbs = 9 := by
    rw [norm_three]
    decide
  rw [h9] at h
  have hg : Nat.gcd 6 9 = 3 := by decide
  have hp : Ideal.span (insert (3 : 𝓞 K) ({1 + δO} : Set (𝓞 K))) = p₃ := rfl
  rw [hp] at h
  exact hg ▸ h

lemma absNorm_p₃'_dvd_three : Ideal.absNorm p₃' ∣ 3 := by
  have h := Ideal.absNorm_span_insert (3 : 𝓞 K) ({1 - δO} : Set (𝓞 K))
  rw [absNorm_one_sub] at h
  have h9 : (Algebra.norm ℤ (3 : 𝓞 K)).natAbs = 9 := by
    rw [norm_three]
    decide
  rw [h9] at h
  have hg : Nat.gcd 6 9 = 3 := by decide
  have hp : Ideal.span (insert (3 : 𝓞 K) ({1 - δO} : Set (𝓞 K))) = p₃' := rfl
  rw [hp] at h
  exact hg ▸ h

lemma absNorm_p₃ : Ideal.absNorm p₃ = 3 := by
  have hn := absNorm_p₃_dvd_three
  have hn' := absNorm_p₃'_dvd_three
  have hmul : Ideal.absNorm p₃ * Ideal.absNorm p₃' = 9 := by
    have h := congrArg Ideal.absNorm p₃_mul_p₃'
    rwa [map_mul Ideal.absNorm, absNorm_span_three] at h
  rcases (Nat.dvd_prime Nat.prime_three).mp hn with h | h
  · rw [h, one_mul] at hmul
    rw [hmul] at hn'
    exact absurd hn' (by decide : ¬ (9 : ℕ) ∣ 3)
  · exact h

lemma absNorm_p₃' : Ideal.absNorm p₃' = 3 := by
  have hmul : Ideal.absNorm p₃ * Ideal.absNorm p₃' = 9 := by
    have h := congrArg Ideal.absNorm p₃_mul_p₃'
    rwa [map_mul Ideal.absNorm, absNorm_span_three] at h
  rw [absNorm_p₃] at hmul
  omega


/-! ## The principal ideals generated by `1 ± δ` and by 6 -/

/-- Two nonzero ideals of the same norm are equal if one contains the other. -/
lemma eq_of_le_of_absNorm_eq {I J : Ideal (𝓞 K)} (hJI : J ≤ I)
    (hn : Ideal.absNorm I = Ideal.absNorm J) (hne : Ideal.absNorm I ≠ 0) : I = J := by
  have hfin : I.toAddSubgroup.FiniteIndex :=
    AddSubgroup.finiteIndex_iff.mpr (by
      rw [← Ideal.absNorm_eq_index]
      exact hne)
  have hle : J.toAddSubgroup ≤ I.toAddSubgroup := by
    intro x hx
    exact hJI hx
  have hdvd : J.toAddSubgroup.index ∣ I.toAddSubgroup.index := by
    rw [← Ideal.absNorm_eq_index, ← Ideal.absNorm_eq_index, hn]
  have heq : J.toAddSubgroup = I.toAddSubgroup :=
    AddSubgroup.eq_of_index_dvd_index (hK := hfin) hle hdvd
  exact (Submodule.toAddSubgroup_injective heq).symm

/-- `(1+δ) = 𝔭₂ 𝔭₃`. -/
theorem p₂_mul_p₃ : p₂ * p₃ = Ideal.span {1 + δO} := by
  have hle : p₂ * p₃ ≤ Ideal.span {1 + δO} := by
    unfold p₂ p₃
    rw [Ideal.span_pair_mul_span_pair, Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine Ideal.mem_span_singleton.mpr ⟨1 - δO, ?_⟩
      rw [mul_conj_δO]
      exact (by ring : (2 : 𝓞 K) * 3 = 6)
    · exact Ideal.mem_span_singleton.mpr ⟨2, mul_comm 2 (1 + δO)⟩
    · exact Ideal.mem_span_singleton.mpr ⟨3, rfl⟩
    · exact Ideal.mem_span_singleton.mpr ⟨1 + δO, rfl⟩
  have hn : Ideal.absNorm (Ideal.span {1 + δO}) = Ideal.absNorm (p₂ * p₃) := by
    rw [map_mul Ideal.absNorm, absNorm_p₂, absNorm_p₃, absNorm_one_add]
    norm_num
  have hne : Ideal.absNorm (Ideal.span {1 + δO}) ≠ 0 := by
    rw [absNorm_one_add]
    decide
  exact (eq_of_le_of_absNorm_eq hle hn hne).symm

/-- `(1−δ) = 𝔭₂ 𝔭₃′`. -/
theorem p₂_mul_p₃' : p₂ * p₃' = Ideal.span {1 - δO} := by
  have hle : p₂ * p₃' ≤ Ideal.span {1 - δO} := by
    unfold p₂ p₃'
    rw [Ideal.span_pair_mul_span_pair, Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine Ideal.mem_span_singleton.mpr ⟨1 + δO, ?_⟩
      rw [mul_comm (1 - δO) (1 + δO), mul_conj_δO]
      exact (by ring : (2 : 𝓞 K) * 3 = 6)
    · exact Ideal.mem_span_singleton.mpr ⟨2, mul_comm 2 (1 - δO)⟩
    · refine Ideal.mem_span_singleton.mpr ⟨-2 + δO, ?_⟩
      rw [three_one_add_factor]
      exact (mul_comm (3 : 𝓞 K) (1 + δO)).symm
    · exact Ideal.mem_span_singleton.mpr ⟨1 + δO, mul_comm (1 + δO) (1 - δO)⟩
  have hn : Ideal.absNorm (Ideal.span {1 - δO}) = Ideal.absNorm (p₂ * p₃') := by
    rw [map_mul Ideal.absNorm, absNorm_p₂, absNorm_p₃', absNorm_one_sub]
    norm_num
  have hne : Ideal.absNorm (Ideal.span {1 - δO}) ≠ 0 := by
    rw [absNorm_one_sub]
    decide
  exact (eq_of_le_of_absNorm_eq hle hn hne).symm

/-- `(6) = (2)(3)`. -/
theorem span_six_eq_two_mul_three :
    Ideal.span {(6 : 𝓞 K)} = Ideal.span {(2 : 𝓞 K)} * Ideal.span {(3 : 𝓞 K)} := by
  have h : (2 : 𝓞 K) * 3 = 6 := by ring
  rw [← h, Ideal.span_singleton_mul_span_singleton]

/-- `(6) = 𝔭₂² 𝔭₃ 𝔭₃′`. -/
theorem span_six_eq_prime_factors :
    Ideal.span {(6 : 𝓞 K)} = p₂ ^ 2 * p₃ * p₃' := by
  rw [span_six_eq_two_mul_three, ← p₂_sq, ← p₃_mul_p₃']
  exact (mul_assoc (p₂ ^ 2) p₃ p₃').symm

/-- `(6) = (1+δ)(1−δ)`. -/
theorem span_six_eq_conj_factors :
    Ideal.span {(6 : 𝓞 K)} = Ideal.span {1 + δO} * Ideal.span {1 - δO} := by
  rw [← p₂_mul_p₃, ← p₂_mul_p₃', span_six_eq_prime_factors, pow_two]
  ac_rfl

/-! ## Class number two -/

lemma p₂_mem : p₂ ∈ (Ideal (𝓞 K))⁰ :=
  Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by simp [absNorm_p₂])

lemma p₃_mem : p₃ ∈ (Ideal (𝓞 K))⁰ :=
  Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by simp [absNorm_p₃])

lemma p₃'_mem : p₃' ∈ (Ideal (𝓞 K))⁰ :=
  Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by simp [absNorm_p₃'])

lemma span_two_mem : Ideal.span {(2 : 𝓞 K)} ∈ (Ideal (𝓞 K))⁰ :=
  Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by simp [absNorm_span_two])

lemma span_one_add_mem : Ideal.span {1 + δO} ∈ (Ideal (𝓞 K))⁰ :=
  Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by
    rw [absNorm_one_add]
    decide)

lemma span_one_sub_mem : Ideal.span {1 - δO} ∈ (Ideal (𝓞 K))⁰ :=
  Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by
    rw [absNorm_one_sub]
    decide)

/-- A principal ideal of norm `2` would require `a² + 5b² = 2`. -/
theorem p₂_not_principal : ¬ p₂.IsPrincipal := by
  intro h
  obtain ⟨a, ha⟩ := Submodule.IsPrincipal.principal (S := p₂)
  have hn : Ideal.absNorm p₂ = (Algebra.norm ℤ a).natAbs := by
    rw [ha, Ideal.absNorm_span_singleton]
  rw [absNorm_p₂] at hn
  have h2 : Algebra.norm ℤ a = 2 := by
    calc
      Algebra.norm ℤ a = |(Algebra.norm ℤ a)| := (abs_of_nonneg (norm_nonneg a)).symm
      _ = ((Algebra.norm ℤ a).natAbs : ℤ) := (Int.natCast_natAbs _).symm
      _ = 2 := by exact_mod_cast hn.symm
  rw [coe_eq_pair a, intNorm_pair] at h2
  exact no_norm_two (intA a) (intB a) h2

lemma p₂_class_ne_one : ClassGroup.mk0 ⟨p₂, p₂_mem⟩ ≠ 1 := by
  intro h
  exact p₂_not_principal ((ClassGroup.mk0_eq_one_iff p₂_mem).mp h)

lemma p₂_class_sq : (ClassGroup.mk0 ⟨p₂, p₂_mem⟩) ^ 2 = 1 := by
  rw [pow_two, ← map_mul]
  have heq : (⟨p₂, p₂_mem⟩ * ⟨p₂, p₂_mem⟩ : (Ideal (𝓞 K))⁰) =
      ⟨Ideal.span {(2 : 𝓞 K)}, span_two_mem⟩ := by
    apply Subtype.ext
    rw [Submonoid.coe_mul, ← pow_two, p₂_sq]
  rw [heq]
  exact (ClassGroup.mk0_eq_one_iff span_two_mem).mpr inferInstance

/-- The class `[𝔭₂]` has order `2`. -/
theorem p₂_order : orderOf (ClassGroup.mk0 ⟨p₂, p₂_mem⟩) = 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime p₂_class_sq p₂_class_ne_one

/-- The only ideal of norm `2` is `𝔭₂`, because `(2) = 𝔭₂²`. -/
theorem eq_p₂_of_absNorm_eq_two {I : Ideal (𝓞 K)} (hI : Ideal.absNorm I = 2) : I = p₂ := by
  have hprime : I.IsPrime :=
    Ideal.isPrime_of_irreducible_absNorm (by
      rw [hI]
      exact (Nat.irreducible_iff_nat_prime 2).mpr Nat.prime_two)
  have hmem : (2 : 𝓞 K) ∈ I := by
    simpa [hI] using Ideal.absNorm_mem I
  have hle : p₂ ^ 2 ≤ I := by
    rw [p₂_sq, Ideal.span_singleton_le_iff_mem]
    exact hmem
  rw [pow_two] at hle
  have hp : p₂ ≤ I := (Ideal.IsPrime.mul_le hprime).mp hle |>.elim id id
  exact eq_of_le_of_absNorm_eq hp (by rw [hI, absNorm_p₂]) (by simp [hI])


/-- Every ideal class is principal or represented by `𝔭₂`. The Minkowski bound
gives a nonzero integral ideal of norm less than 3 in each class. The only
possibilities are the unit ideal and the unique ideal of norm 2. -/
theorem class_eq_one_or_p₂ (C : ClassGroup (𝓞 K)) :
    C = 1 ∨ C = ClassGroup.mk0 ⟨p₂, p₂_mem⟩ := by
  obtain ⟨I, hI, hN⟩ := NumberField.exists_ideal_in_class_of_norm_le (K := K) C
  have hlt : Ideal.absNorm (I : Ideal (𝓞 K)) < 3 := by
    have hle : (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ minkowskiBound := by
      rw [minkowskiBound]
      exact hN
    have : (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) < 3 :=
      lt_of_le_of_lt hle minkowskiBound_lt_three
    exact_mod_cast this
  match hval : Ideal.absNorm (I : Ideal (𝓞 K)) with
  | 0 =>
      exact absurd hval (Ideal.absNorm_ne_zero_of_nonZeroDivisors I)
  | 1 =>
      left
      have htop : (I : Ideal (𝓞 K)) = ⊤ := Ideal.absNorm_eq_one_iff.mp hval
      rw [← hI]
      exact (ClassGroup.mk0_eq_one_iff I.property).mpr (by
        rw [htop]
        exact top_isPrincipal)
  | 2 =>
      right
      have hEq : (I : Ideal (𝓞 K)) = p₂ := eq_p₂_of_absNorm_eq_two hval
      rw [← hI, show I = ⟨p₂, p₂_mem⟩ from Subtype.ext hEq]
  | n + 3 =>
      rw [hval] at hlt
      omega

/-- `Cl(𝒪_K) = { [(1)], [𝔭₂] }`. -/
theorem classGroup_card_eq_two : Nat.card (ClassGroup (𝓞 K)) = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨1, ClassGroup.mk0 ⟨p₂, p₂_mem⟩, p₂_class_ne_one.symm, ?_⟩
  ext C
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  exact class_eq_one_or_p₂ C

/-- The class number is `2`. -/
theorem classNumber_eq_two : NumberField.classNumber K = 2 := by
  rw [NumberField.classNumber, Fintype.card_eq_nat_card]
  exact classGroup_card_eq_two

/-- The class group is cyclic since its order, computed by `classGroup_card_eq_two`, is prime. -/
theorem classGroup_isCyclic : IsCyclic (ClassGroup (𝓞 K)) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact isCyclic_of_prime_card (p := 2) classGroup_card_eq_two

/-- `𝒪_K` is not a principal ideal domain. -/
theorem not_principalIdealRing : ¬ IsPrincipalIdealRing (𝓞 K) := by
  intro h
  have h1 := (NumberField.classNumber_eq_one_iff (K := K)).mpr h
  rw [classNumber_eq_two] at h1
  exact absurd h1 (by decide : (2 : ℕ) ≠ 1)

/-! ## The class of a complementary factor -/

/-- If `𝔭₂ · Q = (α)`, then `[Q] = [𝔭₂]` because `[𝔭₂]² = 1`. -/
lemma class_eq_p₂_of_factor (Q : Ideal (𝓞 K)) (α : 𝓞 K) (hQ : Q ∈ (Ideal (𝓞 K))⁰)
    (hα : Ideal.span {α} ∈ (Ideal (𝓞 K))⁰) (hmul : p₂ * Q = Ideal.span {α}) :
    ClassGroup.mk0 ⟨Q, hQ⟩ = ClassGroup.mk0 ⟨p₂, p₂_mem⟩ := by
  have hmul1 : ClassGroup.mk0 ⟨p₂, p₂_mem⟩ * ClassGroup.mk0 ⟨Q, hQ⟩ = 1 := by
    rw [← map_mul]
    have heq : (⟨p₂, p₂_mem⟩ * ⟨Q, hQ⟩ : (Ideal (𝓞 K))⁰) =
        ⟨Ideal.span {α}, hα⟩ := by
      apply Subtype.ext
      rw [Submonoid.coe_mul, hmul]
    rw [heq]
    exact (ClassGroup.mk0_eq_one_iff hα).mpr inferInstance
  have ha : ClassGroup.mk0 ⟨p₂, p₂_mem⟩ * ClassGroup.mk0 ⟨p₂, p₂_mem⟩ = 1 := by
    simpa [pow_two] using p₂_class_sq
  have : ClassGroup.mk0 ⟨p₂, p₂_mem⟩ * ClassGroup.mk0 ⟨Q, hQ⟩ =
      ClassGroup.mk0 ⟨p₂, p₂_mem⟩ * ClassGroup.mk0 ⟨p₂, p₂_mem⟩ := by
    rw [hmul1, ha]
  exact mul_left_cancel this

/-- `[𝔭₃] = [𝔭₂]`. -/
theorem p₃_class_eq_p₂ :
    ClassGroup.mk0 ⟨p₃, p₃_mem⟩ = ClassGroup.mk0 ⟨p₂, p₂_mem⟩ :=
  class_eq_p₂_of_factor p₃ (1 + δO) p₃_mem span_one_add_mem p₂_mul_p₃

/-- `[𝔭₃′] = [𝔭₂]`. -/
theorem p₃'_class_eq_p₂ :
    ClassGroup.mk0 ⟨p₃', p₃'_mem⟩ = ClassGroup.mk0 ⟨p₂, p₂_mem⟩ :=
  class_eq_p₂_of_factor p₃' (1 - δO) p₃'_mem span_one_sub_mem p₂_mul_p₃'

end ExistenceSystem.TheThing
