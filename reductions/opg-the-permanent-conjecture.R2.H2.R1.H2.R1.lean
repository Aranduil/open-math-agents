import OMAReductions.R_opg_the_permanent_conjecture_R2_H2_R1

-- Credit: @qixingyiguan

namespace OMA.R_opg_the_permanent_conjecture_R2_H2_R1_H2_R1
open MvPolynomial

/-- Larger characteristic, below or at the row count. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] [IsAlgClosed F], 3 < ringChar F →
    ∀ (E J : Type) [Fintype E] [Fintype J] (A : E → J → F),
      4 ≤ Fintype.card E → Fintype.card E ≤ Fintype.card J → ringChar F ≤ Fintype.card E →
      LinearIndependent F A →
      (∀ j : J, let n := Nat.card {i // A i j ≠ 0}; n = 0 ∨ 4 ≤ n) →
      (∏ i : E, ∑ j : J, A i j • (X j : MvPolynomial J F)) ∉
        Ideal.span (Set.range fun j : J => (X j : MvPolynomial J F) ^ 3)

/-- Characteristic larger than the degree of the product. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [IsAlgClosed F] (E J : Type) [Fintype E] [Fintype J] (A : E → J → F),
      4 ≤ Fintype.card E → Fintype.card E ≤ Fintype.card J → Fintype.card E < ringChar F →
      LinearIndependent F A →
      (∀ j : J, let n := Nat.card {i // A i j ≠ 0}; n = 0 ∨ 4 ≤ n) →
      (∏ i : E, ∑ j : J, A i j • (X j : MvPolynomial J F)) ∉
        Ideal.span (Set.range fun j : J => (X j : MvPolynomial J F) ^ 3)

private theorem squarefree_product (F E : Type) [Field F] [Fintype E] :
    (∏ i : E, (X i : MvPolynomial E F)) ∉
      Ideal.span (Set.range fun i : E => (X i : MvPolynomial E F) ^ 2) := by
  classical
  let S := Set.range (fun i : E => Finsupp.single i (2 : ℕ))
  have eq : Set.range (fun i : E => (X i : MvPolynomial E F) ^ 2) =
      (fun s => monomial s (1:F)) '' S := by
    ext p
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,⟨i,rfl⟩, (X_pow_eq_monomial).symm⟩
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,X_pow_eq_monomial⟩
  let w := Finsupp.indicator (Finset.univ : Finset E) (fun _ _ => (1:ℕ))
  have prodEq : (∏ i : E, (X i : MvPolynomial E F)) = monomial w (1:F) := by
    simpa only [pow_one] using (prod_X_pow (R := F) (fun _ : E => 1) Finset.univ)
  rw [eq,prodEq,mem_ideal_span_monomial_image]
  intro h
  obtain ⟨_,⟨i,rfl⟩,le⟩ := h w (by simp [support_monomial])
  have bad := le i
  simp [w,Finsupp.indicator_apply] at bad

theorem small_characteristic {F E J : Type} [Field F] [Fintype E] [Fintype J]
    (p : ℕ) [CharP F p] (prime : Nat.Prime p) (small : p ≤ 3)
    (A : E → J → F) (ind : LinearIndependent F A) :
    (∏ i : E, ∑ j : J, A i j • (X j : MvPolynomial J F)) ∉
      Ideal.span (Set.range fun j : J => (X j : MvPolynomial J F) ^ 3) := by
  classical
  let R := MvPolynomial E F
  let I : Ideal R := Ideal.span (Set.range fun i : E => (X i : R)^2)
  have inj := linearIndependent_iff_injective_fintypeLinearCombination.mp ind
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr inj)
  let T := (Fintype.linearCombination F (X : E → R)).comp g
  let b := fun j : J => (Pi.single j (1:F) : J → F)
  let φ : MvPolynomial J F →ₐ[F] R := aeval (fun j => T (b j))
  have sub (i : E) : φ (∑ j : J, A i j • (X j : MvPolynomial J F)) = X i := by
    have left : g (A i) = Pi.single i (1:F) := by
      have e := DFunLike.congr_fun hg (Pi.single i (1:F))
      simpa only [LinearMap.comp_apply,Fintype.linearCombination_apply_single,
        one_smul,LinearMap.id_apply] using e
    have decomp : ∑ j : J, A i j • b j = A i := by
      ext j
      simp [b,Finset.sum_apply,Pi.single_apply]
    simp only [φ,map_sum,map_smul,aeval_X]
    simp_rw [← map_smul T]
    rw [← map_sum,decomp]
    simp only [T,LinearMap.comp_apply,left,Fintype.linearCombination_apply_single,one_smul]
  have powers (j : J) : (T (b j))^p ∈ I := by
    letI : ExpChar (MvPolynomial E F) p := .prime prime
    change (∑ i : E, g (b j) i • (X i : MvPolynomial E F))^p ∈ I
    rw [sum_pow_char p]
    apply Ideal.sum_mem
    intro i _
    rw [Algebra.smul_def,mul_pow]
    exact I.mul_mem_left _ (I.pow_mem_of_pow_mem (Ideal.subset_span ⟨i,rfl⟩) prime.two_le)
  have carry : Ideal.span (Set.range fun j : J => (X j : MvPolynomial J F) ^ 3) ≤
      Ideal.comap φ.toRingHom I := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change φ ((X j : MvPolynomial J F)^3) ∈ I
    rw [map_pow]
    change (aeval (fun j => T (b j)) (X j : MvPolynomial J F))^3 ∈ I
    rw [aeval_X]
    exact I.pow_mem_of_pow_mem (powers j) small
  intro h
  have bad : φ (∏ i : E, ∑ j : J, A i j • (X j : MvPolynomial J F)) ∈ I := carry h
  rw [map_prod] at bad
  simp_rw [sub] at bad
  exact squarefree_product F E bad

theorem main : H1 → H2 → OMA.R_opg_the_permanent_conjecture_R2_H2_R1.H2 := by
  intro low high F _ _ nz E J _ _ A he hj ind col
  have prime : Nat.Prime (ringChar F) :=
    (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right
      (fun h => nz ((CharP.ringChar_zero_iff_CharZero F).mp h))
  rcases le_or_gt (ringChar F) 3 with small|big
  · exact small_characteristic (ringChar F) prime small A ind
  rcases le_or_gt (ringChar F) (Fintype.card E) with h|h
  · exact low F big E J A he hj h ind col
  · exact high F E J A he hj h ind col

end OMA.R_opg_the_permanent_conjecture_R2_H2_R1_H2_R1
