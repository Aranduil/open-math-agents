import OMAReductions.R_arxiv_2605_04792_R1

-- Reduction arxiv-2605.04792.R1.H2.R1 of step arxiv-2605.04792.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_arxiv_2605_04792_R1_H2_R1

open Set Filter OMA.S_arxiv_2605_04792
open scoped NumberField Topology

-- Reduce fixed-genus density to counts of fields ramified at one and
-- two specified primes. Each finite prime set is chosen before X tends
-- to infinity. No independence of local ramification is assumed.
--
-- The local argument uses the cyclotomic construction in the spirit of
-- Dixit and Ray, arXiv:2611.01556, Section 2. Here the condition on p
-- permits a varying prime degree and arbitrary Galois groups.

private lemma finite_family (G : Type) [Group G] (n : ℕ) (X : ℝ) :
    (family G n X).Finite := by
  refine (NumberField.finite_of_discr_bdd (AlgebraicClosure ℚ) ⌊X⌋₊).subset ?_
  intro K hK
  have h : (NumberField.discr K.val).natAbs ≤ ⌊X⌋₊ := Nat.le_floor hK.2.2.2.1
  change |NumberField.discr K.val| ≤ (⌊X⌋₊ : ℤ)
  rw [← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr h

private lemma incidence {α : Type} {U : Set α} (hu : U.Finite) (P : α → Prop)
    [DecidablePred P] :
    (∑ x ∈ hu.toFinset, if P x then (1 : ℝ) else 0) = ((U ∩ {x | P x}).ncard : ℝ) := by
  have he : hu.toFinset.filter P = (hu.inter_of_left {x | P x}).toFinset := by
    ext x
    simp
  rw [Finset.sum_boole, he, Set.ncard_eq_toFinset_card _ (hu.inter_of_left _)]

private lemma total_hits {α : Type} {U : Set α} (hu : U.Finite) (d : α → ℕ)
    (S : Finset ℕ) :
    (∑ x ∈ hu.toFinset, ((S.filter (fun p => p ∣ d x)).card : ℝ)) =
      ∑ p ∈ S, ((U ∩ {x | p ∣ d x}).ncard : ℝ) := by
  simp_rw [← Finset.sum_boole]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => incidence hu (fun x => p ∣ d x)

private lemma square_hits {α : Type} {U : Set α} (hu : U.Finite) (d : α → ℕ)
    (S : Finset ℕ) :
    (∑ x ∈ hu.toFinset, ((S.filter (fun p => p ∣ d x)).card : ℝ) ^ 2) =
      ∑ p ∈ S, ∑ q ∈ S, ((U ∩ {x | p ∣ d x ∧ q ∣ d x}).ncard : ℝ) := by
  let f (x : α) (p : ℕ) := if p ∣ d x then (1 : ℝ) else 0
  have he (x : α) : ((S.filter (fun p => p ∣ d x)).card : ℝ) ^ 2 =
      ∑ p ∈ S, ∑ q ∈ S, f x p * f x q := by
    rw [← Finset.sum_boole, sq, Finset.sum_mul]
    simp only [Finset.mul_sum, f]
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← incidence hu (fun x => p ∣ d x ∧ q ∣ d x)]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hp : p ∣ d x <;> simp [f, hp]

-- Chebyshev on the finite family, with the denominator cleared.
-- On B the hit count is at most half its mean, so each squared deviation
-- contributes at least a quarter of the squared mean.
private lemma few_small {α : Type} (U B : Finset α) (hsub : B ⊆ U)
    (f : α → ℝ) (C δ : ℝ)
    (hb : ∀ x ∈ B, f x ≤ C)
    (hmean : (2 * (C + 1)) * U.card ≤ ∑ x ∈ U, f x)
    (hc : 0 ≤ C)
    (hpair : (U.card : ℝ) * (∑ x ∈ U, (f x) ^ 2) ≤
      (1 + δ) * (∑ x ∈ U, f x) ^ 2)
    (hn : 0 < (U.card : ℝ)) :
    (B.card : ℝ) ≤ 4 * δ * U.card := by
  let N : ℝ := U.card
  let T := ∑ x ∈ U, f x
  let V := ∑ x ∈ U, (f x) ^ 2
  change 0 < N at hn
  change 2 * (C + 1) * N ≤ T at hmean
  change N * V ≤ (1 + δ) * T ^ 2 at hpair
  have ht : 0 < T := lt_of_lt_of_le (by positivity) hmean
  have hvar : (∑ x ∈ U, (T - N * f x) ^ 2) = N * (N * V - T ^ 2) := by
    calc
      _ = ∑ x ∈ U, (T ^ 2 - (2 * T * N) * f x + N ^ 2 * (f x) ^ 2) := by
        exact Finset.sum_congr rfl fun x _ => by ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum, ← Finset.mul_sum]
        change N * T ^ 2 - (2 * T * N) * T + N ^ 2 * V = _
        ring
  have hl : B.card * (T / 2) ^ 2 ≤ N * (N * V - T ^ 2) := by
    rw [← hvar, ← nsmul_eq_mul, ← Finset.sum_const]
    refine le_trans (b := ∑ x ∈ B, (T - N * f x) ^ 2) (Finset.sum_le_sum ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => sq_nonneg _)
    intro x hx
    have hle : T / 2 ≤ T - N * f x := by nlinarith [mul_le_mul_of_nonneg_left (hb x hx) hn.le]
    exact pow_le_pow_left₀ (by positivity) hle 2
  apply le_of_mul_le_mul_right _ (show 0 < T ^ 2 by positivity)
  change (B.card : ℝ) * T ^ 2 ≤ 4 * δ * N * T ^ 2
  linarith [mul_le_mul_of_nonneg_left hpair hn.le]

private lemma hom_agree {L E F : OMA.S_arxiv_2605_04792.Subfield}
    (he : E ≤ L) (hf : F ≤ L) (hl : L ≤ E ⊔ F) {f g : L →ₐ[ℚ] L}
    (h₁ : ∀ x : E, f ⟨x.1, he x.2⟩ = g ⟨x.1, he x.2⟩)
    (h₂ : ∀ x : F, f ⟨x.1, hf x.2⟩ = g ⟨x.1, hf x.2⟩) : f = g := by
  let T : OMA.S_arxiv_2605_04792.Subfield :=
    { carrier := {x | ∃ h : x ∈ L, f ⟨x,h⟩ = g ⟨x,h⟩}
      add_mem' := by
        rintro x y ⟨hx, ex⟩ ⟨hy, ey⟩
        refine ⟨L.add_mem hx hy, ?_⟩
        change f ((⟨x,hx⟩ : L) + ⟨y,hy⟩) = g ((⟨x,hx⟩ : L) + ⟨y,hy⟩)
        rw [map_add, map_add, ex, ey]
      zero_mem' := ⟨L.zero_mem, (map_zero f).trans (map_zero g).symm⟩
      mul_mem' := by
        rintro x y ⟨hx, ex⟩ ⟨hy, ey⟩
        refine ⟨L.mul_mem hx hy, ?_⟩
        change f ((⟨x,hx⟩ : L) * ⟨y,hy⟩) = g ((⟨x,hx⟩ : L) * ⟨y,hy⟩)
        rw [map_mul, map_mul, ex, ey]
      one_mem' := ⟨L.one_mem, (map_one f).trans (map_one g).symm⟩
      inv_mem' := by
        rintro x ⟨hx, ex⟩
        refine ⟨L.inv_mem hx, ?_⟩
        change f (⟨x,hx⟩ : L)⁻¹ = g (⟨x,hx⟩ : L)⁻¹
        rw [map_inv₀, map_inv₀, ex]
      algebraMap_mem' := fun q => ⟨L.algebraMap_mem q, (f.commutes q).trans (g.commutes q).symm⟩ }
  have hE : E ≤ T := fun x hx => ⟨he hx, h₁ ⟨x,hx⟩⟩
  have hF : F ≤ T := fun x hx => ⟨hf hx, h₂ ⟨x,hx⟩⟩
  have h : L ≤ T := hl.trans (sup_le hE hF)
  apply AlgHom.ext
  rintro ⟨x,hx⟩
  obtain ⟨_, e⟩ := h hx
  exact e

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/arxiv-2605.04792.R1.H1.lean#L18-L25 (via LTS Wiki)
private lemma instIsGaloisSup (E F : OMA.S_arxiv_2605_04792.Subfield) [hE : IsGalois ℚ E] [hF : IsGalois ℚ F] :
    IsGalois ℚ (E ⊔ F : OMA.S_arxiv_2605_04792.Subfield) := by
  have _ : Normal ℚ (E ⊔ F : OMA.S_arxiv_2605_04792.Subfield) :=
    @IntermediateField.normal_sup ℚ (AlgebraicClosure ℚ) _ _ _ E F hE.to_normal hF.to_normal
  have _ : Algebra.IsAlgebraic ℚ (E ⊔ F : OMA.S_arxiv_2605_04792.Subfield) := Normal.toIsAlgebraic
  have _ : Algebra.IsSeparable ℚ (E ⊔ F : OMA.S_arxiv_2605_04792.Subfield) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact ⟨⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/arxiv-2605.04792.R1.H1.lean#L1433-L1588 (via LTS Wiki)
private lemma unramified_sup_of_unramified_pair (K A B : NumberSubfield)
    [IsGalois ℚ K.val] [IsGalois ℚ A.val] [IsGalois ℚ B.val] :
    let _ : Algebra K.val (K.val ⊔ A.val : OMA.S_arxiv_2605_04792.Subfield) :=
      (IntermediateField.inclusion (le_sup_left : K.val ≤ K.val ⊔ A.val)).toRingHom.toAlgebra
    let _ : Algebra K.val (K.val ⊔ B.val : OMA.S_arxiv_2605_04792.Subfield) :=
      (IntermediateField.inclusion (le_sup_left : K.val ≤ K.val ⊔ B.val)).toRingHom.toAlgebra
    let _ : Algebra K.val (K.val ⊔ (A.val ⊔ B.val) : OMA.S_arxiv_2605_04792.Subfield) :=
      (IntermediateField.inclusion (le_sup_left : K.val ≤ K.val ⊔ (A.val ⊔ B.val))).toRingHom.toAlgebra
    Algebra.Unramified (𝓞 K.val) (𝓞 (K.val ⊔ A.val : OMA.S_arxiv_2605_04792.Subfield)) →
    Algebra.Unramified (𝓞 K.val) (𝓞 (K.val ⊔ B.val : OMA.S_arxiv_2605_04792.Subfield)) →
    Algebra.Unramified (𝓞 K.val) (𝓞 (K.val ⊔ (A.val ⊔ B.val) : OMA.S_arxiv_2605_04792.Subfield)) := by
  dsimp only
  intro hunrA hunrB
  let M1 : OMA.S_arxiv_2605_04792.Subfield := K.val ⊔ A.val
  let M2 : OMA.S_arxiv_2605_04792.Subfield := K.val ⊔ B.val
  let L : OMA.S_arxiv_2605_04792.Subfield := K.val ⊔ (A.val ⊔ B.val)
  have h1L : M1 ≤ L := sup_le le_sup_left (le_sup_left.trans le_sup_right)
  have h2L : M2 ≤ L := sup_le le_sup_left (le_sup_right.trans le_sup_right)
  let _ : Algebra K.val M1 := (IntermediateField.inclusion (le_sup_left : K.val ≤ M1)).toRingHom.toAlgebra
  let _ : Algebra K.val M2 := (IntermediateField.inclusion (le_sup_left : K.val ≤ M2)).toRingHom.toAlgebra
  let _ : Algebra K.val L := (IntermediateField.inclusion (le_sup_left : K.val ≤ L)).toRingHom.toAlgebra
  let _ : Algebra M1 L := (IntermediateField.inclusion h1L).toRingHom.toAlgebra
  let _ : Algebra M2 L := (IntermediateField.inclusion h2L).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ K.val M1 := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower ℚ K.val M2 := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower ℚ K.val L := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower K.val M1 L := IsScalarTower.of_algebraMap_eq' (by ext ⟨x, hx⟩; rfl)
  have _ : IsScalarTower K.val M2 L := IsScalarTower.of_algebraMap_eq' (by ext ⟨x, hx⟩; rfl)
  have _ : FiniteDimensional ℚ K.val := K.property
  have _ : FiniteDimensional ℚ A.val := A.property
  have _ : FiniteDimensional ℚ B.val := B.property
  have _ : FiniteDimensional ℚ (A.val ⊔ B.val : OMA.S_arxiv_2605_04792.Subfield) :=
    IntermediateField.finiteDimensional_sup A.val B.val
  have _ : FiniteDimensional ℚ M1 := IntermediateField.finiteDimensional_sup K.val A.val
  have _ : FiniteDimensional ℚ M2 := IntermediateField.finiteDimensional_sup K.val B.val
  have _ : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_sup K.val (A.val ⊔ B.val)
  have _ : NumberField M1 := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have _ : NumberField M2 := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have _ : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have _ : IsGalois ℚ (A.val ⊔ B.val : OMA.S_arxiv_2605_04792.Subfield) := instIsGaloisSup A.val B.val
  have _ : IsGalois ℚ M1 := instIsGaloisSup K.val A.val
  have _ : IsGalois ℚ M2 := instIsGaloisSup K.val B.val
  have _ : IsGalois ℚ L := instIsGaloisSup K.val (A.val ⊔ B.val)
  have _ : IsGalois K.val M1 := IsGalois.tower_top_of_isGalois ℚ K.val M1
  have _ : IsGalois K.val M2 := IsGalois.tower_top_of_isGalois ℚ K.val M2
  have _ : IsGalois K.val L := IsGalois.tower_top_of_isGalois ℚ K.val L
  rw [Algebra.unramified_iff_forall]
  intro ⟨Q, hQ_prime⟩
  by_cases hQbot : Q = ⊥
  · subst hQbot; exact Algebra.isUnramifiedAt_bot
  let PK : Ideal (𝓞 K.val) := Q.under (𝓞 K.val)
  have _ : PK.IsPrime := Ideal.IsPrime.under (𝓞 K.val) Q
  have _ : Q.LiesOver PK := ⟨rfl⟩
  rw [← Ideal.ramificationIdx_eq_one_iff]
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx PK Q (L ≃ₐ[K.val] L),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := (L ≃ₐ[K.val] L)) PK Q]
  have hiner_bot : Q.inertia (L ≃ₐ[K.val] L) = ⊥ := by
    rw [eq_bot_iff]
    intro σ hσ
    rw [Subgroup.mem_bot]
    have hfix1 : ∀ x : M1, (σ.restrictScalars ℚ).toAlgHom ⟨x.1, h1L x.2⟩ =
        (AlgHom.id ℚ L) ⟨x.1, h1L x.2⟩ := by
      let σ1 : M1 ≃ₐ[K.val] M1 := AlgEquiv.restrictNormalHom M1 σ
      let Q1 : Ideal (𝓞 M1) := Q.under (𝓞 M1)
      have _ : Q1.IsPrime := Ideal.IsPrime.under (𝓞 M1) Q
      have _ : Q1.LiesOver PK := ⟨by
        ext x
        change algebraMap (𝓞 K.val) (𝓞 L) x ∈ Q ↔
          algebraMap (𝓞 M1) (𝓞 L) (algebraMap (𝓞 K.val) (𝓞 M1) x) ∈ Q
        have hcomp : algebraMap (𝓞 M1) (𝓞 L) (algebraMap (𝓞 K.val) (𝓞 M1) x) =
            algebraMap (𝓞 K.val) (𝓞 L) x := NumberField.RingOfIntegers.ext rfl
        rw [hcomp]⟩
      have hσ1_iner : σ1 ∈ Q1.inertia (M1 ≃ₐ[K.val] M1) := by
        rw [AddSubgroup.mem_inertia]
        intro y
        have hmem := (AddSubgroup.mem_inertia.mp hσ) (algebraMap (𝓞 M1) (𝓞 L) y)
        have heq : algebraMap (𝓞 M1) (𝓞 L) (σ1 • y - y) =
            σ • (algebraMap (𝓞 M1) (𝓞 L) y) - algebraMap (𝓞 M1) (𝓞 L) y := by
          apply NumberField.RingOfIntegers.ext
          change algebraMap M1 L (σ1 (y : M1) - (y : M1)) =
            σ (algebraMap M1 L (y : M1)) - algebraMap M1 L (y : M1)
          rw [map_sub]
          congr 1
          exact AlgEquiv.restrictNormal_commutes σ M1 (y : M1)
        change algebraMap (𝓞 M1) (𝓞 L) (σ1 • y - y) ∈ Q
        rw [heq]
        exact hmem
      have _ : Algebra.IsUnramifiedAt (𝓞 K.val) Q1 :=
        (Algebra.unramified_iff_forall.mp hunrA) ⟨Q1, inferInstance⟩
      have hcard1 : Nat.card (Q1.inertia (M1 ≃ₐ[K.val] M1)) = 1 := by
        rw [Ideal.card_inertia_eq_ramificationIdxIn PK Q1,
          Ideal.ramificationIdxIn_eq_ramificationIdx PK Q1 (M1 ≃ₐ[K.val] M1),
          Ideal.ramificationIdx_eq_one Q1 (𝓞 K.val)]
      have hσ1_one : σ1 = 1 := by
        have hsub : Subsingleton (Q1.inertia (M1 ≃ₐ[K.val] M1)) :=
          (Nat.card_eq_one_iff_unique.mp hcard1).1
        exact congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨σ1, hσ1_iner⟩ 1)
      intro x
      change σ (algebraMap M1 L x) = algebraMap M1 L x
      rw [← AlgEquiv.restrictNormal_commutes σ M1 x]
      change algebraMap M1 L (σ1 x) = algebraMap M1 L x
      rw [hσ1_one]; rfl
    have hfix2 : ∀ x : M2, (σ.restrictScalars ℚ).toAlgHom ⟨x.1, h2L x.2⟩ =
        (AlgHom.id ℚ L) ⟨x.1, h2L x.2⟩ := by
      let σ2 : M2 ≃ₐ[K.val] M2 := AlgEquiv.restrictNormalHom M2 σ
      let Q2 : Ideal (𝓞 M2) := Q.under (𝓞 M2)
      have _ : Q2.IsPrime := Ideal.IsPrime.under (𝓞 M2) Q
      have _ : Q2.LiesOver PK := ⟨by
        ext x
        change algebraMap (𝓞 K.val) (𝓞 L) x ∈ Q ↔
          algebraMap (𝓞 M2) (𝓞 L) (algebraMap (𝓞 K.val) (𝓞 M2) x) ∈ Q
        have hcomp : algebraMap (𝓞 M2) (𝓞 L) (algebraMap (𝓞 K.val) (𝓞 M2) x) =
            algebraMap (𝓞 K.val) (𝓞 L) x := NumberField.RingOfIntegers.ext rfl
        rw [hcomp]⟩
      have hσ2_iner : σ2 ∈ Q2.inertia (M2 ≃ₐ[K.val] M2) := by
        rw [AddSubgroup.mem_inertia]
        intro y
        have hmem := (AddSubgroup.mem_inertia.mp hσ) (algebraMap (𝓞 M2) (𝓞 L) y)
        have heq : algebraMap (𝓞 M2) (𝓞 L) (σ2 • y - y) =
            σ • (algebraMap (𝓞 M2) (𝓞 L) y) - algebraMap (𝓞 M2) (𝓞 L) y := by
          apply NumberField.RingOfIntegers.ext
          change algebraMap M2 L (σ2 (y : M2) - (y : M2)) =
            σ (algebraMap M2 L (y : M2)) - algebraMap M2 L (y : M2)
          rw [map_sub]
          congr 1
          exact AlgEquiv.restrictNormal_commutes σ M2 (y : M2)
        change algebraMap (𝓞 M2) (𝓞 L) (σ2 • y - y) ∈ Q
        rw [heq]
        exact hmem
      have _ : Algebra.IsUnramifiedAt (𝓞 K.val) Q2 :=
        (Algebra.unramified_iff_forall.mp hunrB) ⟨Q2, inferInstance⟩
      have hcard2 : Nat.card (Q2.inertia (M2 ≃ₐ[K.val] M2)) = 1 := by
        rw [Ideal.card_inertia_eq_ramificationIdxIn PK Q2,
          Ideal.ramificationIdxIn_eq_ramificationIdx PK Q2 (M2 ≃ₐ[K.val] M2),
          Ideal.ramificationIdx_eq_one Q2 (𝓞 K.val)]
      have hσ2_one : σ2 = 1 := by
        have hsub : Subsingleton (Q2.inertia (M2 ≃ₐ[K.val] M2)) :=
          (Nat.card_eq_one_iff_unique.mp hcard2).1
        exact congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨σ2, hσ2_iner⟩ 1)
      intro x
      change σ (algebraMap M2 L x) = algebraMap M2 L x
      rw [← AlgEquiv.restrictNormal_commutes σ M2 x]
      change algebraMap M2 L (σ2 x) = algebraMap M2 L x
      rw [hσ2_one]; rfl
    have hL_le_M : L ≤ M1 ⊔ M2 :=
      sup_le (le_sup_left.trans le_sup_left)
        (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right))
    have heq := hom_agree h1L h2L hL_le_M
      (f := (σ.restrictScalars ℚ).toAlgHom) (g := AlgHom.id ℚ L) hfix1 hfix2
    exact AlgEquiv.ext fun x => congrArg (fun f => f x) heq
  rw [hiner_bot, Nat.card_eq_one_iff_unique]
  exact ⟨inferInstance, ⟨1⟩⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/arxiv-2605.04792.R1.H1.lean#L1590-L1624 (via LTS Wiki)
private lemma isAbelianGalois_sup (A B : OMA.S_arxiv_2605_04792.Subfield) [IsAbelianGalois ℚ A] [IsAbelianGalois ℚ B] :
    IsAbelianGalois ℚ (A ⊔ B : OMA.S_arxiv_2605_04792.Subfield) := by
  let L : OMA.S_arxiv_2605_04792.Subfield := A ⊔ B
  let _ : Algebra A L := (IntermediateField.inclusion (le_sup_left : A ≤ L)).toRingHom.toAlgebra
  let _ : Algebra B L := (IntermediateField.inclusion (le_sup_right : B ≤ L)).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ A L := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower ℚ B L := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsGalois ℚ L := instIsGaloisSup A B
  have _ : IsMulCommutative (A ≃ₐ[ℚ] A) := inferInstance
  have _ : IsMulCommutative (B ≃ₐ[ℚ] B) := inferInstance
  refine { is_comm := ⟨fun σ τ => ?_⟩ }
  have hA : ∀ x : A, (σ * τ).toAlgHom ⟨x.1, (le_sup_left : A ≤ L) x.2⟩ =
      (τ * σ).toAlgHom ⟨x.1, (le_sup_left : A ≤ L) x.2⟩ := by
    intro x
    change (σ * τ) (algebraMap A L x) = (τ * σ) (algebraMap A L x)
    rw [← AlgEquiv.restrictNormal_commutes (σ * τ) A x,
      ← AlgEquiv.restrictNormal_commutes (τ * σ) A x]
    congr 1
    have hmul : AlgEquiv.restrictNormalHom A (σ * τ) = AlgEquiv.restrictNormalHom A (τ * σ) := by
      rw [map_mul, map_mul, IsMulCommutative.is_comm.comm]
    exact congrArg (fun f => f x) hmul
  have hB : ∀ x : B, (σ * τ).toAlgHom ⟨x.1, (le_sup_right : B ≤ L) x.2⟩ =
      (τ * σ).toAlgHom ⟨x.1, (le_sup_right : B ≤ L) x.2⟩ := by
    intro x
    change (σ * τ) (algebraMap B L x) = (τ * σ) (algebraMap B L x)
    rw [← AlgEquiv.restrictNormal_commutes (σ * τ) B x,
      ← AlgEquiv.restrictNormal_commutes (τ * σ) B x]
    congr 1
    have hmul : AlgEquiv.restrictNormalHom B (σ * τ) = AlgEquiv.restrictNormalHom B (τ * σ) := by
      rw [map_mul, map_mul, IsMulCommutative.is_comm.comm]
    exact congrArg (fun f => f x) hmul
  have heq := hom_agree (le_sup_left : A ≤ L) (le_sup_right : B ≤ L) le_rfl
    (f := (σ * τ).toAlgHom) (g := (τ * σ).toAlgHom) hA hB
  exact AlgEquiv.ext fun x => congrArg (fun f => f x) heq

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/arxiv-2605.04792.R1.H1.lean#L1626-L1693 (via LTS Wiki)
private lemma finrank_and_discr_sup_of_isCoprime (A B : NumberSubfield)
    [IsGalois ℚ A.val] [IsGalois ℚ B.val]
    (hcop : IsCoprime (NumberField.discr A.val) (NumberField.discr B.val)) :
    let _ : FiniteDimensional ℚ (A.val ⊔ B.val : OMA.S_arxiv_2605_04792.Subfield) :=
      IntermediateField.finiteDimensional_sup A.val B.val
    let _ : NumberField (A.val ⊔ B.val : OMA.S_arxiv_2605_04792.Subfield) :=
      { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
    Module.finrank ℚ (A.val ⊔ B.val : OMA.S_arxiv_2605_04792.Subfield) =
        Module.finrank ℚ A.val * Module.finrank ℚ B.val ∧
    (NumberField.discr (A.val ⊔ B.val : OMA.S_arxiv_2605_04792.Subfield)).natAbs =
        (NumberField.discr A.val).natAbs ^ Module.finrank ℚ B.val *
          (NumberField.discr B.val).natAbs ^ Module.finrank ℚ A.val := by
  dsimp only
  let L : OMA.S_arxiv_2605_04792.Subfield := A.val ⊔ B.val
  have _ : FiniteDimensional ℚ A.val := A.property
  have _ : FiniteDimensional ℚ B.val := B.property
  have _ : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_sup A.val B.val
  have _ : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let K1 : IntermediateField ℚ L := (IntermediateField.inclusion (le_sup_left : A.val ≤ L)).fieldRange
  let K2 : IntermediateField ℚ L := (IntermediateField.inclusion (le_sup_right : B.val ≤ L)).fieldRange
  let e1 : A.val ≃ₐ[ℚ] K1 := (IntermediateField.inclusion (le_sup_left : A.val ≤ L)).equivFieldRange
  let e2 : B.val ≃ₐ[ℚ] K2 := (IntermediateField.inclusion (le_sup_right : B.val ≤ L)).equivFieldRange
  have _ : FiniteDimensional ℚ K1 := inferInstance
  have _ : FiniteDimensional ℚ K2 := inferInstance
  have _ : NumberField K1 := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have _ : NumberField K2 := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have _ : IsGalois ℚ K1 := IsGalois.of_algEquiv e1
  have hd1 : NumberField.discr K1 = NumberField.discr A.val :=
    (NumberField.discr_eq_discr_of_algEquiv A.val e1).symm
  have hd2 : NumberField.discr K2 = NumberField.discr B.val :=
    (NumberField.discr_eq_discr_of_algEquiv B.val e2).symm
  have hf1 : Module.finrank ℚ K1 = Module.finrank ℚ A.val := e1.toLinearEquiv.finrank_eq.symm
  have hf2 : Module.finrank ℚ K2 = Module.finrank ℚ B.val := e2.toLinearEquiv.finrank_eq.symm
  have hcopK : IsCoprime (NumberField.discr K1) (NumberField.discr K2) := by rwa [hd1, hd2]
  have hld : K1.LinearDisjoint K2 :=
    NumberField.linearDisjoint_of_isGalois_isCoprime_discr L K1 K2 hcopK
  have hsup : K1 ⊔ K2 = ⊤ := by
    let S : OMA.S_arxiv_2605_04792.Subfield :=
      { carrier := {x | ∃ hx : x ∈ L, (⟨x, hx⟩ : L) ∈ K1 ⊔ K2}
        add_mem' := by
          rintro _ _ ⟨ha, h1⟩ ⟨hb, h2⟩
          exact ⟨L.add_mem ha hb, (K1 ⊔ K2).add_mem h1 h2⟩
        zero_mem' := ⟨L.zero_mem, (K1 ⊔ K2).zero_mem⟩
        mul_mem' := by
          rintro _ _ ⟨ha, h1⟩ ⟨hb, h2⟩
          exact ⟨L.mul_mem ha hb, (K1 ⊔ K2).mul_mem h1 h2⟩
        one_mem' := ⟨L.one_mem, (K1 ⊔ K2).one_mem⟩
        inv_mem' := by
          rintro _ ⟨ha, h1⟩
          exact ⟨L.inv_mem ha, (K1 ⊔ K2).inv_mem h1⟩
        algebraMap_mem' := fun q => ⟨L.algebraMap_mem q, (K1 ⊔ K2).algebraMap_mem q⟩ }
    have hA_le : A.val ≤ S := fun x hx =>
      ⟨(le_sup_left : A.val ≤ L) hx,
        (le_sup_left : K1 ≤ K1 ⊔ K2) (show (⟨x, _⟩ : L) ∈ K1 from ⟨⟨x, hx⟩, rfl⟩)⟩
    have hB_le : B.val ≤ S := fun x hx =>
      ⟨(le_sup_right : B.val ≤ L) hx,
        (le_sup_right : K2 ≤ K1 ⊔ K2) (show (⟨x, _⟩ : L) ∈ K2 from ⟨⟨x, hx⟩, rfl⟩)⟩
    have hL_le : L ≤ S := sup_le hA_le hB_le
    rw [eq_top_iff]
    intro ⟨x, hx⟩ _
    obtain ⟨_, hmem⟩ := hL_le hx
    exact hmem
  have hdiff := NumberField.isCoprime_differentIdeal_of_isCoprime_discr L hcopK
  have hdiscr := NumberField.natAbs_discr_eq_natAbs_discr_pow_mul_natAbs_discr_pow L K1 K2 hld hsup hdiff
  have hfin : Module.finrank ℚ L = Module.finrank ℚ A.val * Module.finrank ℚ B.val := by
    rw [← Module.finrank_mul_finrank ℚ K1 L, hld.finrank_left_eq_finrank hsup, hf1, hf2]
  refine ⟨hfin, ?_⟩
  rwa [hd1, hd2, hf1, hf2] at hdiscr
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/arxiv-2605.04792.R1.H1.lean#L204-L259 (via LTS Wiki)
private lemma exists_subgroup_index_prime.{u} {Γ : Type u} [Group Γ] [IsMulCommutative Γ] [Finite Γ]
    {q : ℕ} (hq : q.Prime) (hdvd : q ∣ Nat.card Γ) :
    ∃ H : Subgroup Γ, H.index = q := by
  suffices ∀ N : ℕ, ∀ (G : Type u) [Group G] [IsMulCommutative G] [Finite G],
      Nat.card G = N → q ∣ N → ∃ H : Subgroup G, H.index = q from
    this (Nat.card Γ) Γ rfl hdvd
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro G _ _ _ hcard hqN
    obtain ⟨m, hm⟩ := hqN
    have hm_pos : 0 < m := by
      have : 0 < N := hcard ▸ Nat.card_pos
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simp at hm; omega
      · exact hm0
    by_cases hm1 : m = 1
    · refine ⟨⊥, ?_⟩
      rw [Subgroup.index_bot, hcard, hm, hm1, mul_one]
    · have hm_gt : 1 < m := by omega
      obtain ⟨r, hr, hrm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
      have hrG : r ∣ Nat.card G := by
        rw [hcard, hm]
        exact dvd_mul_of_dvd_right hrm q
      have _ : Fact r.Prime := ⟨hr⟩
      obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' r hrG
      let Nsub : Subgroup G := Subgroup.zpowers g
      have _ : Nsub.Normal := ⟨fun x hx y => by
        rw [IsMulCommutative.is_comm.comm y x, mul_assoc, mul_inv_cancel, mul_one]
        exact hx⟩
      have _ : IsMulCommutative (G ⧸ Nsub) :=
        ⟨⟨fun a b => Quotient.inductionOn₂' a b fun x y => by
          change QuotientGroup.mk' Nsub (x * y) = QuotientGroup.mk' Nsub (y * x)
          rw [IsMulCommutative.is_comm.comm x y]⟩⟩
      have hcardN : Nat.card Nsub = r := by rw [Nat.card_zpowers, hg]
      have hmul : Nat.card (G ⧸ Nsub) * r = q * m := by
        rw [← hcardN, ← hm, ← hcard]
        exact Subgroup.card_eq_card_quotient_mul_card_subgroup Nsub |>.symm
      obtain ⟨m', hm'⟩ := hrm
      have hcardQ : Nat.card (G ⧸ Nsub) = q * m' := by
        have hr0 : 0 < r := hr.pos
        have : Nat.card (G ⧸ Nsub) * r = (q * m') * r := by
          rw [hmul, hm']; ring
        exact Nat.eq_of_mul_eq_mul_right hr0 this
      have hlt : Nat.card (G ⧸ Nsub) < N := by
        rw [hcardQ, hm, hm']
        have hm'_pos : 0 < m' := by
          rcases Nat.eq_zero_or_pos m' with rfl | h0
          · simp at hm'; omega
          · exact h0
        have hr1 : 1 < r := hr.one_lt
        nlinarith [hq.pos]
      obtain ⟨H', hH'⟩ :=
        ih (Nat.card (G ⧸ Nsub)) hlt (G ⧸ Nsub) rfl (hcardQ ▸ dvd_mul_right q m')
      refine ⟨H'.comap (QuotientGroup.mk' Nsub), ?_⟩
      rw [Subgroup.index_comap_of_surjective H' (QuotientGroup.mk'_surjective Nsub), hH']

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/arxiv-2605.04792.R1.H1.lean#L311-L321 (via LTS Wiki)
private lemma ramificationIdx_dvd_finrank_of_isGalois (K : Type*) [Field K] [NumberField K]
    [IsGalois ℚ K] (P : Ideal (𝓞 K)) [P.IsPrime] :
    P.ramificationIdx ℤ ∣ Module.finrank ℚ K := by
  let p : Ideal ℤ := P.under ℤ
  have _ : p.IsPrime := Ideal.IsPrime.under ℤ P
  have _ : P.LiesOver p := ⟨rfl⟩
  have hcard : Nat.card (K ≃ₐ[ℚ] K) = Module.finrank ℚ K := IsGalois.card_aut_eq_finrank ℚ K
  have hfund := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p (𝓞 K) (K ≃ₐ[ℚ] K)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p P (K ≃ₐ[ℚ] K), hcard] at hfund
  refine ⟨(p.primesOver (𝓞 K)).ncard * p.inertiaDegIn (𝓞 K), ?_⟩
  linarith [hfund]

-- The fixed-field index calculation follows the abelian subgroup argument in the quadratic branch.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/arxiv-2605.04792.R1.H1.lean#L323-L404 (via LTS Wiki)
private lemma abelian_prime_conductor {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q ∣ p - 1) :
    ∃ A : NumberSubfield, IsAbelianGalois ℚ A.val ∧ Module.finrank ℚ A.val = q ∧
      ∀ r : ℕ, r.Prime → r ∣ (NumberField.discr A.val).natAbs → r = p := by
  have _ : Fact p.Prime := ⟨hp⟩
  let C := CyclotomicField p ℚ
  have _ : IsCyclotomicExtension {p} ℚ C := CyclotomicField.isCyclotomicExtension p ℚ
  have _ : IsAbelianGalois ℚ C := IsCyclotomicExtension.isAbelianGalois {p} ℚ C
  have _ : IsMulCommutative (C ≃ₐ[ℚ] C) := inferInstance
  have hqc : q ∣ Nat.card (C ≃ₐ[ℚ] C) := by
    rw [IsGalois.card_aut_eq_finrank ℚ C, IsCyclotomicExtension.Rat.finrank p C,
      Nat.totient_prime hp]
    exact hqp
  obtain ⟨H, hH⟩ := exists_subgroup_index_prime hq hqc
  let F : IntermediateField ℚ C := IntermediateField.fixedField H
  have _ : FiniteDimensional ℚ F := inferInstance
  have _ : NumberField F := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have _ : IsAbelianGalois ℚ F := IsAbelianGalois.tower_bot ℚ F C
  have hfinF : Module.finrank ℚ F = q := by
    have htower := Module.finrank_mul_finrank ℚ F C
    rw [IntermediateField.finrank_fixedField_eq_card,
      ← IsGalois.card_aut_eq_finrank ℚ C] at htower
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := H))
    rw [htower, ← hH, mul_comm H.index, Subgroup.card_mul_index]
  let φ : F →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let A := φ.fieldRange
  let e : F ≃ₐ[ℚ] A := φ.equivFieldRange
  have hA : FiniteDimensional ℚ A := e.toLinearEquiv.finiteDimensional
  have _ : NumberField A := { to_charZero := inferInstance, to_finiteDimensional := hA }
  refine ⟨⟨A, hA⟩, IsAbelianGalois.of_algHom e.symm.toAlgHom,
    e.toLinearEquiv.finrank_eq.symm.trans hfinF, ?_⟩
  intro r hr hrA
  have hd : NumberField.discr F ∣ NumberField.discr C := NumberField.discr_dvd_discr F C
  have hrC : r ∣ (NumberField.discr C).natAbs := by
    change r ∣ (NumberField.discr A).natAbs at hrA
    rw [← NumberField.discr_eq_discr_of_algEquiv F e] at hrA
    exact Int.natCast_dvd.mp (dvd_trans (Int.natCast_dvd.mpr hrA) hd)
  rw [IsCyclotomicExtension.Rat.discr_prime p C, Int.natAbs_mul, Int.natAbs_pow,
      Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul, Int.natAbs_natCast] at hrC
  exact (hp.eq_one_or_self_of_dvd _ (hr.dvd_of_dvd_pow hrC)).resolve_left hr.ne_one

private lemma prime_below (A : NumberSubfield) {p : ℕ}
    (hA : ∀ r : ℕ, r.Prime → r ∣ (NumberField.discr A.val).natAbs → r = p)
    (R : Ideal (𝓞 A.val)) [hR : R.IsPrime] (h : ¬ Algebra.IsUnramifiedAt ℤ R) :
    R.LiesOver (Ideal.span {(p : ℤ)}) := by
  have hr : R ≠ ⊥ := by
    rintro rfl
    exact h Algebra.isUnramifiedAt_bot
  let I := R.under ℤ
  have _ : I.IsPrime := Ideal.IsPrime.under ℤ R
  let d := Submodule.IsPrincipal.generator I
  have hd : Prime d := Submodule.IsPrincipal.prime_generator_of_isPrime I (Ideal.under_ne_bot ℤ hr)
  have he : Ideal.span {d} = I := by
    rw [← Ideal.submodule_span_eq]
    exact Submodule.IsPrincipal.span_singleton_generator I
  have hl : R.LiesOver (Ideal.span {d}) := ⟨he⟩
  have ht : d ∣ NumberField.discr A.val := by
    by_contra hnd
    exact h ((NumberField.not_dvd_discr_iff_forall_liesOver A.val (𝓞 A.val) hd).mp
      hnd R (hR.isMaximal hr) hl)
  have heq := hA d.natAbs (Int.prime_iff_natAbs_prime.mp hd) (Int.natAbs_dvd_natAbs.mpr ht)
  rw [← heq, Int.natCast_natAbs, Ideal.span_singleton_abs]
  exact hl

private lemma ramified_factor (K : NumberSubfield) [IsGalois ℚ K.val] {p : ℕ}
    (hp : p.Prime) (hd : p ∣ (NumberField.discr K.val).natAbs) :
    ∃ q : ℕ, q.Prime ∧ q ∣ Module.finrank ℚ K.val ∧
      q ∣ (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 K.val) := by
  have hx : ¬ ∀ P : Ideal (𝓞 K.val), ∀ _ : P.IsMaximal,
      P.LiesOver (Ideal.span {(p : ℤ)}) → Algebra.IsUnramifiedAt ℤ P :=
    fun h => (NumberField.not_dvd_discr_iff_forall_liesOver K.val (𝓞 K.val)
      (Nat.prime_iff_prime_int.mp hp)).mpr h (Int.natCast_dvd.mpr hd)
  push Not at hx
  obtain ⟨P, hP, hl, hu⟩ := hx
  have hn : P.ramificationIdx ℤ ≠ 1 := fun h => hu (Ideal.ramificationIdx_eq_one_iff.mp h)
  obtain ⟨q, hq, hqe⟩ := Nat.exists_prime_and_dvd hn
  refine ⟨q, hq, hqe.trans (ramificationIdx_dvd_finrank_of_isGalois K.val P), ?_⟩
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx _ P (K.val ≃ₐ[ℚ] K.val)]
  exact hqe

-- Restricting inertia to a normal subfield gives a power fixing that subfield.
private lemma fixes_of_inertia (L E : OMA.S_arxiv_2605_04792.Subfield)
    [FiniteDimensional ℚ L] [FiniteDimensional ℚ E] [IsGalois ℚ L] [IsGalois ℚ E]
    [Algebra E L] [IsScalarTower ℚ E L]
    (Q : Ideal (𝓞 L)) [Q.IsPrime] (σ : L ≃ₐ[ℚ] L) (hσ : σ ∈ Q.inertia (L ≃ₐ[ℚ] L))
    (x : E) :
    (σ ^ (Q.under (𝓞 E)).ramificationIdx ℤ) (algebraMap E L x) = algebraMap E L x := by
  have _ : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have _ : NumberField E := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let P := Q.under (𝓞 E)
  let J := P.under ℤ
  have _ : P.IsPrime := Ideal.IsPrime.under (𝓞 E) Q
  have _ : J.IsPrime := Ideal.IsPrime.under ℤ P
  have _ : P.LiesOver J := ⟨rfl⟩
  let τ := AlgEquiv.restrictNormalHom E σ
  have hi : τ ∈ P.inertia (E ≃ₐ[ℚ] E) := by
    rw [AddSubgroup.mem_inertia]
    intro y
    have hm := (AddSubgroup.mem_inertia.mp hσ) (algebraMap (𝓞 E) (𝓞 L) y)
    have heq : algebraMap (𝓞 E) (𝓞 L) (τ • y - y) =
        σ • (algebraMap (𝓞 E) (𝓞 L) y) - algebraMap (𝓞 E) (𝓞 L) y := by
      apply NumberField.RingOfIntegers.ext
      change algebraMap E L (τ (y : E) - (y : E)) =
        σ (algebraMap E L (y : E)) - algebraMap E L (y : E)
      rw [map_sub]
      congr 1
      exact AlgEquiv.restrictNormal_commutes σ E (y : E)
    change algebraMap (𝓞 E) (𝓞 L) (τ • y - y) ∈ Q
    rwa [heq]
  have he : Nat.card (P.inertia (E ≃ₐ[ℚ] E)) = P.ramificationIdx ℤ := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn J P,
      Ideal.ramificationIdxIn_eq_ramificationIdx J P (E ≃ₐ[ℚ] E)]
  have hpow : AlgEquiv.restrictNormalHom E (σ ^ P.ramificationIdx ℤ) = 1 := by
    rw [map_pow, ← orderOf_dvd_iff_pow_eq_one, ← he]
    exact Subgroup.orderOf_dvd_natCard _ hi
  change (σ ^ P.ramificationIdx ℤ).restrictNormal E = 1 at hpow
  rw [← AlgEquiv.restrictNormal_commutes (σ ^ P.ramificationIdx ℤ) E x, hpow]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/wp-artin-conjecture-l-functions.R1.H1.R1.H2.R1.H1.R1.H1.lean#L882-L1149 (via LTS Wiki)
private lemma divides_card_of_cyclic {I : Type*} [Group I] [Finite I]
    (hc : IsCyclic I) {m : ℕ} (hm : ∀ σ : I, σ ^ m = 1) : Nat.card I ∣ m := by
  obtain ⟨g, hg⟩ := hc
  have ho : orderOf g = Nat.card I := by
    rw [← Nat.card_zpowers, show Subgroup.zpowers g = ⊤ from eq_top_iff.mpr fun x _ => hg x]
    exact Nat.card_congr (Equiv.Set.univ I)
  rw [← ho]
  exact orderOf_dvd_iff_pow_eq_one.mpr (hm g)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/arxiv-2605.04792.R1.H1.lean#L261-L309 (via LTS Wiki)
private lemma finrank_sup_dvd_finrank_right (K A : NumberSubfield)
    [IsGalois ℚ K.val] [IsGalois ℚ A.val] :
    let _ : Algebra K.val (K.val ⊔ A.val : OMA.S_arxiv_2605_04792.Subfield) :=
      (IntermediateField.inclusion (le_sup_left : K.val ≤ K.val ⊔ A.val)).toRingHom.toAlgebra
    Module.finrank K.val (K.val ⊔ A.val : OMA.S_arxiv_2605_04792.Subfield) ∣ Module.finrank ℚ A.val := by
  dsimp only
  let L : OMA.S_arxiv_2605_04792.Subfield := K.val ⊔ A.val
  let _ : Algebra K.val L := (IntermediateField.inclusion (le_sup_left : K.val ≤ L)).toRingHom.toAlgebra
  let _ : Algebra A.val L := (IntermediateField.inclusion (le_sup_right : A.val ≤ L)).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ K.val L := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower ℚ A.val L := IsScalarTower.of_algebraMap_eq' rfl
  have _ : FiniteDimensional ℚ K.val := K.property
  have _ : FiniteDimensional ℚ A.val := A.property
  have _ : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_sup K.val A.val
  have _ : FiniteDimensional K.val L := FiniteDimensional.right ℚ K.val L
  have _ : IsGalois ℚ L := instIsGaloisSup K.val A.val
  have _ : IsGalois K.val L := IsGalois.tower_top_of_isGalois ℚ K.val L
  let res : (L ≃ₐ[K.val] L) →* (A.val ≃ₐ[ℚ] A.val) :=
    (AlgEquiv.restrictNormalHom A.val).comp
      { toFun := fun σ => σ.restrictScalars ℚ
        map_one' := AlgEquiv.ext fun _ => rfl
        map_mul' := fun _ _ => AlgEquiv.ext fun _ => rfl }
  have hinj : Function.Injective res := by
    intro σ₁ σ₂ h12
    have hA : ∀ x : A.val, (σ₁.restrictScalars ℚ).toAlgHom ⟨x.1, (le_sup_right : A.val ≤ L) x.2⟩ =
        (σ₂.restrictScalars ℚ).toAlgHom ⟨x.1, (le_sup_right : A.val ≤ L) x.2⟩ := by
      intro x
      have h1 := AlgEquiv.restrictNormal_commutes (σ₁.restrictScalars ℚ) A.val x
      have h2 := AlgEquiv.restrictNormal_commutes (σ₂.restrictScalars ℚ) A.val x
      have h3 : (res σ₁) x = (res σ₂) x := congrArg (fun f => f x) h12
      change (σ₁.restrictScalars ℚ) (algebraMap A.val L x) =
        (σ₂.restrictScalars ℚ) (algebraMap A.val L x)
      rw [← h1, ← h2]
      exact congrArg (algebraMap A.val L) h3
    have hK : ∀ x : K.val, (σ₁.restrictScalars ℚ).toAlgHom ⟨x.1, (le_sup_left : K.val ≤ L) x.2⟩ =
        (σ₂.restrictScalars ℚ).toAlgHom ⟨x.1, (le_sup_left : K.val ≤ L) x.2⟩ := by
      intro x
      change σ₁ (algebraMap K.val L x) = σ₂ (algebraMap K.val L x)
      rw [σ₁.commutes, σ₂.commutes]
    have heq := hom_agree (le_sup_left : K.val ≤ L) (le_sup_right : A.val ≤ L) le_rfl
      (f := (σ₁.restrictScalars ℚ).toAlgHom) (g := (σ₂.restrictScalars ℚ).toAlgHom) hK hA
    exact AlgEquiv.ext fun x => congrArg (fun f => f x) heq
  change Module.finrank K.val L ∣ Module.finrank ℚ A.val
  rw [← IsGalois.card_aut_eq_finrank K.val L, ← IsGalois.card_aut_eq_finrank ℚ A.val]
  have hcard : Nat.card (L ≃ₐ[K.val] L) = Nat.card res.range :=
    Nat.card_congr (Equiv.ofInjective res hinj)
  rw [hcard]
  exact Subgroup.card_subgroup_dvd_card res.range

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/arxiv-2605.04792.R1.H1.lean#L1171-L1253 (via LTS Wiki)
private lemma isUnramifiedAt_sup_of_isUnramifiedAt (K E : NumberSubfield)
    [IsGalois ℚ K.val] [IsGalois ℚ E.val]
    (Q : Ideal (𝓞 (K.val ⊔ E.val : OMA.S_arxiv_2605_04792.Subfield))) [Q.IsPrime] :
    let M : OMA.S_arxiv_2605_04792.Subfield := K.val ⊔ E.val
    let _ : Algebra K.val M := (IntermediateField.inclusion (le_sup_left : K.val ≤ M)).toRingHom.toAlgebra
    let _ : Algebra E.val M := (IntermediateField.inclusion (le_sup_right : E.val ≤ M)).toRingHom.toAlgebra
    Algebra.IsUnramifiedAt ℤ (Q.under (𝓞 E.val)) →
    Algebra.IsUnramifiedAt (𝓞 K.val) Q := by
  dsimp only
  intro hunrE
  let M : OMA.S_arxiv_2605_04792.Subfield := K.val ⊔ E.val
  let _ : Algebra K.val M := (IntermediateField.inclusion (le_sup_left : K.val ≤ M)).toRingHom.toAlgebra
  let _ : Algebra E.val M := (IntermediateField.inclusion (le_sup_right : E.val ≤ M)).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ K.val M := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower ℚ E.val M := IsScalarTower.of_algebraMap_eq' rfl
  have _ : FiniteDimensional ℚ K.val := K.property
  have _ : FiniteDimensional ℚ E.val := E.property
  have _ : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_sup K.val E.val
  have _ : NumberField M := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have _ : IsGalois ℚ M := instIsGaloisSup K.val E.val
  have _ : IsGalois K.val M := IsGalois.tower_top_of_isGalois ℚ K.val M
  have _ : IsScalarTower ℤ (𝓞 E.val) (𝓞 M) := IsScalarTower.of_algebraMap_eq' (by ext x; simp)
  by_cases hQbot : Q = ⊥
  · subst hQbot; exact Algebra.isUnramifiedAt_bot
  let PK : Ideal (𝓞 K.val) := Q.under (𝓞 K.val)
  let PE : Ideal (𝓞 E.val) := Q.under (𝓞 E.val)
  have _ : PK.IsPrime := Ideal.IsPrime.under (𝓞 K.val) Q
  have _ : PE.IsPrime := Ideal.IsPrime.under (𝓞 E.val) Q
  have _ : Q.LiesOver PK := ⟨rfl⟩
  have _ : Q.LiesOver PE := ⟨rfl⟩
  rw [← Ideal.ramificationIdx_eq_one_iff]
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx PK Q (M ≃ₐ[K.val] M),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := (M ≃ₐ[K.val] M)) PK Q]
  have hiner_bot : Q.inertia (M ≃ₐ[K.val] M) = ⊥ := by
    rw [eq_bot_iff]
    intro σ hσ
    rw [Subgroup.mem_bot]
    let σE : E.val ≃ₐ[ℚ] E.val := AlgEquiv.restrictNormalHom E.val (σ.restrictScalars ℚ)
    have hσE_iner : σE ∈ PE.inertia (E.val ≃ₐ[ℚ] E.val) := by
      rw [AddSubgroup.mem_inertia]
      intro y
      have hmem := (AddSubgroup.mem_inertia.mp hσ) (algebraMap (𝓞 E.val) (𝓞 M) y)
      have heq : algebraMap (𝓞 E.val) (𝓞 M) (σE • y - y) =
          σ • (algebraMap (𝓞 E.val) (𝓞 M) y) - algebraMap (𝓞 E.val) (𝓞 M) y := by
        apply NumberField.RingOfIntegers.ext
        change algebraMap E.val M (σE (y : E.val) - (y : E.val)) =
          σ (algebraMap E.val M (y : E.val)) - algebraMap E.val M (y : E.val)
        rw [map_sub]
        congr 1
        exact AlgEquiv.restrictNormal_commutes (σ.restrictScalars ℚ) E.val (y : E.val)
      change algebraMap (𝓞 E.val) (𝓞 M) (σE • y - y) ∈ Q
      rw [heq]
      exact hmem
    let pZ : Ideal ℤ := PE.under ℤ
    have _ : pZ.IsPrime := Ideal.IsPrime.under ℤ PE
    have _ : PE.LiesOver pZ := ⟨rfl⟩
    have _ : Algebra.IsUnramifiedAt ℤ PE := hunrE
    have hPE_one : PE.ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one PE ℤ
    have hcardE : Nat.card (PE.inertia (E.val ≃ₐ[ℚ] E.val)) = 1 := by
      rw [Ideal.card_inertia_eq_ramificationIdxIn pZ PE,
        Ideal.ramificationIdxIn_eq_ramificationIdx pZ PE (E.val ≃ₐ[ℚ] E.val), hPE_one]
    have hσE_one : σE = 1 := by
      have hsub : Subsingleton (PE.inertia (E.val ≃ₐ[ℚ] E.val)) :=
        (Nat.card_eq_one_iff_unique.mp hcardE).1
      exact congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨σE, hσE_iner⟩ 1)
    have hE_fix : ∀ y : E.val, (σ.restrictScalars ℚ).toAlgHom ⟨y.1, (le_sup_right : E.val ≤ M) y.2⟩ =
        (AlgHom.id ℚ M) ⟨y.1, (le_sup_right : E.val ≤ M) y.2⟩ := by
      intro y
      change (σ.restrictScalars ℚ) (algebraMap E.val M y) = algebraMap E.val M y
      rw [← AlgEquiv.restrictNormal_commutes (σ.restrictScalars ℚ) E.val y]
      change algebraMap E.val M (σE y) = algebraMap E.val M y
      rw [hσE_one]; rfl
    have hK_fix : ∀ x : K.val, (σ.restrictScalars ℚ).toAlgHom ⟨x.1, (le_sup_left : K.val ≤ M) x.2⟩ =
        (AlgHom.id ℚ M) ⟨x.1, (le_sup_left : K.val ≤ M) x.2⟩ := by
      intro x
      change σ (algebraMap K.val M x) = algebraMap K.val M x
      exact σ.commutes x
    have heq := hom_agree (le_sup_left : K.val ≤ M) (le_sup_right : E.val ≤ M) le_rfl
      (f := (σ.restrictScalars ℚ).toAlgHom) (g := AlgHom.id ℚ M) hK_fix hE_fix
    exact AlgEquiv.ext fun x => congrArg (fun f => f x) heq
  rw [hiner_bot, Nat.card_eq_one_iff_unique]
  exact ⟨inferInstance, ⟨1⟩⟩
open NumberField IsDedekindDomain IntermediateField
open scoped Pointwise

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/wp-artin-conjecture-l-functions.R1.H1.R1.H2.R1.H1.R1.H1.lean#L382-L385 (via LTS Wiki)
private lemma ideal_span_prime_ne_bot (p : ℕ) (hp : p.Prime) :
    Ideal.span {(p : ℤ)} ≠ ⊥ := by
  rw [ne_eq, Ideal.span_singleton_eq_bot]
  exact Int.natCast_ne_zero.mpr hp.ne_zero

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/wp-artin-conjecture-l-functions.R1.H1.R1.H2.R1.H1.R1.H1.lean#L714-L755 (via LTS Wiki)
private lemma exists_exact_pow_dvd {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} [P.IsPrime] (hPbot : P ≠ ⊥)
    {I : Ideal R} (hIbot : I ≠ ⊥) :
    ∃ m : ℕ, P ^ m ∣ I ∧ ¬ P ^ (m + 1) ∣ I := by
  have hPprime : Prime P := (Ideal.prime_iff_isPrime hPbot).mpr inferInstance
  have hex : ∃ n : ℕ, ¬ P ^ (n + 1) ∣ I := by
    by_contra hall
    push Not at hall
    have hle : I ≤ ⨅ n : ℕ, P ^ n := by
      refine le_iInf fun n => ?_
      cases n with
      | zero => simp
      | succ n => exact Ideal.dvd_iff_le.mp (hall n)
    -- Every nonzero ideal in a Dedekind domain has finitely many prime factors; count gives a bound
    let c := (UniqueFactorizationMonoid.normalizedFactors I).count P
    have hc : ¬ P ^ (c + 1) ∣ I := by
      intro hd
      have hd' := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero (c + 1) hPbot) hIbot).mp hd
      have hcount := Multiset.count_le_of_le P hd'
      have hpow_nf : (UniqueFactorizationMonoid.normalizedFactors (P ^ (c + 1))).count P = c + 1 := by
        rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul]
        have hP_nf : (UniqueFactorizationMonoid.normalizedFactors P).count P = 1 := by
          rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hPprime.irreducible]
          have hnorm : normalize P = P := by
            obtain ⟨u, hu⟩ := normalize_associated P
            have hu1 : (u : Ideal R) = 1 := by
              rw [Ideal.one_eq_top]; exact Ideal.isUnit_iff.mp u.isUnit
            rw [hu1, mul_one] at hu; exact hu
          rw [hnorm, Multiset.count_singleton_self]
        rw [hP_nf, mul_one]
      omega
    exact hc (hall c)
  classical
  let m := Nat.find hex
  refine ⟨m, ?_, Nat.find_spec hex⟩
  cases hm : m with
  | zero => simp
  | succ k =>
    have hlt : k < m := by omega
    have hnot := Nat.find_min hex hlt
    push Not at hnot
    exact hnot

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/wp-artin-conjecture-l-functions.R1.H1.R1.H2.R1.H1.R1.H1.lean#L759-L828 (via LTS Wiki)
private lemma pow_eq_span_pow_sup_pow_succ {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} [P.IsPrime] (hPbot : P ≠ ⊥) (hPtop : P ≠ ⊤)
    {π : R} (hπ : π ∈ P) (hπ2 : π ∉ P ^ 2) (m : ℕ) :
    P ^ m = Ideal.span {π ^ m} ⊔ P ^ (m + 1) := by
  have hPprime : Prime P := (Ideal.prime_iff_isPrime hPbot).mpr inferInstance
  have hle : Ideal.span {π ^ m} ⊔ P ^ (m + 1) ≤ P ^ m := by
    refine sup_le ?_ (Ideal.pow_le_pow_right (Nat.le_succ m))
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.pow_mem_pow hπ m
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle
  have hJ_dvd : J ∣ P := by
    have h1 : P ^ m * J ∣ P ^ m * P := by
      rw [← hJ, ← pow_succ]; exact Ideal.dvd_iff_le.mpr le_sup_right
    exact (mul_dvd_mul_iff_left (pow_ne_zero m hPbot)).mp h1
  rcases hPprime.irreducible.dvd_iff.mp hJ_dvd with hJu | hJass
  · have hJ1 : J = 1 := by rw [Ideal.one_eq_top]; exact Ideal.isUnit_iff.mp hJu
    rw [hJ, hJ1, mul_one]
  · exfalso
    have hJP : J = P := by
      obtain ⟨u, hu⟩ := hJass
      have hu1 : (u : Ideal R) = 1 := by
        rw [Ideal.one_eq_top]; exact Ideal.isUnit_iff.mp u.isUnit
      rw [hu1, mul_one] at hu; exact hu.symm
    have hπm_mem : π ^ m ∈ P ^ (m + 1) := by
      have hspan_le : Ideal.span {π ^ m} ≤ P ^ (m + 1) := by
        calc Ideal.span {π ^ m} ≤ Ideal.span {π ^ m} ⊔ P ^ (m + 1) := le_sup_left
          _ = P ^ m * P := by rw [hJ, hJP]
          _ = P ^ (m + 1) := (pow_succ P m).symm
      exact hspan_le (Ideal.mem_span_singleton_self _)
    have hπne : Ideal.span {π} ≠ ⊥ := by
      intro h0
      exact hπ2 ((Ideal.span_singleton_eq_bot.mp h0) ▸ zero_mem _)
    have hnormP : normalize P = P := by
      obtain ⟨u, hu⟩ := normalize_associated P
      have hu1 : (u : Ideal R) = 1 := by
        rw [Ideal.one_eq_top]; exact Ideal.isUnit_iff.mp u.isUnit
      rw [hu1, mul_one] at hu; exact hu
    have hP_count1 : (UniqueFactorizationMonoid.normalizedFactors P).count P = 1 := by
      rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hPprime.irreducible, hnormP,
        Multiset.count_singleton_self]
    have hπ_count : (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {π})).count P = 1 := by
      have hd1 : P ∣ Ideal.span {π} := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hπ)
      have hge1 : 1 ≤ (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {π})).count P := by
        have := Multiset.count_le_of_le P
          ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hPbot hπne).mp hd1)
        omega
      have hlt2 : ¬ 2 ≤ (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {π})).count P := by
        intro h2
        have hP2_le : UniqueFactorizationMonoid.normalizedFactors (P ^ 2) ≤
            UniqueFactorizationMonoid.normalizedFactors (Ideal.span {π}) := by
          rw [UniqueFactorizationMonoid.normalizedFactors_pow,
            UniqueFactorizationMonoid.normalizedFactors_irreducible hPprime.irreducible, hnormP,
            Multiset.le_iff_count]
          intro a
          by_cases ha : a = P
          · subst ha; simp [h2]
          · simp [ha]
        have hd2 : P ^ 2 ∣ Ideal.span {π} :=
          (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
            (pow_ne_zero 2 hPbot) hπne).mpr hP2_le
        exact hπ2 (Ideal.dvd_iff_le.mp hd2 (Ideal.mem_span_singleton_self _))
      omega
    have hdm : P ^ (m + 1) ∣ Ideal.span {π} ^ m := by
      rw [Ideal.span_singleton_pow]
      exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hπm_mem)
    have hle_nf := Multiset.count_le_of_le P
      ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero (m + 1) hPbot) (pow_ne_zero m hπne)).mp hdm)
    rw [UniqueFactorizationMonoid.normalizedFactors_pow, UniqueFactorizationMonoid.normalizedFactors_pow,
      Multiset.count_nsmul, Multiset.count_nsmul, hP_count1, hπ_count, mul_one, mul_one] at hle_nf
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/wp-artin-conjecture-l-functions.R1.H1.R1.H2.R1.H1.R1.H1.lean#L831-L851 (via LTS Wiki)
private lemma mem_pow_of_mul_mem_pow_of_notMem {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} [P.IsPrime] (hPbot : P ≠ ⊥) {a b : R} {n : ℕ}
    (ha : a ∉ P) (hab : a * b ∈ P ^ n) : b ∈ P ^ n := by
  have hmax : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hPbot
  have hsup_top : Ideal.span {a} ⊔ P = ⊤ := by
    by_contra hne_top
    have heq : P = Ideal.span {a} ⊔ P := hmax.eq_of_le hne_top le_sup_right
    have hle : Ideal.span {a} ≤ P := heq ▸ le_sup_left
    exact ha (hle (Ideal.mem_span_singleton_self a))
  have hcop : IsCoprime (Ideal.span {a}) (P ^ n) :=
    (Ideal.isCoprime_iff_sup_eq.mpr hsup_top).pow_right
  obtain ⟨u, hu, v, hv, huv⟩ := Ideal.isCoprime_iff_exists.mp hcop
  have h1 : b = u * b + v * b := by
    have := congrArg (· * b) huv
    simpa [add_mul] using this.symm
  rw [h1]
  refine add_mem ?_ (Ideal.mul_mem_right b _ hv)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hu
  have heq : a * c * b = c * (a * b) := by ring
  rw [heq]
  exact Ideal.mul_mem_left _ c hab

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/wp-artin-conjecture-l-functions.R1.H1.R1.H2.R1.H1.R1.H1.lean#L854-L863 (via LTS Wiki)
private lemma exists_uniformizer {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P : Ideal R) [P.IsPrime] (hPbot : P ≠ ⊥) (hPtop : P ≠ ⊤) :
    ∃ π ∈ P, π ∉ P ^ 2 := by
  by_contra hall
  push Not at hall
  have hle : P ≤ P ^ 2 := hall
  have hge : P ^ 2 ≤ P := Ideal.pow_le_self (by omega)
  have heq : P * P = P * 1 := by rw [← sq, le_antisymm hge hle, mul_one]
  have hP1 : P = 1 := mul_left_cancel₀ hPbot heq
  exact hPtop (by simpa [Ideal.one_eq_top] using hP1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/wp-artin-conjecture-l-functions.R1.H1.R1.H2.R1.H1.R1.H1.lean#L865-L879 (via LTS Wiki)
private lemma smul_mem_pow_of_stabilizer {G R : Type*} [Group G] [CommRing R] [MulSemiringAction G R]
    {P : Ideal R} {σ : G} (hσ : σ ∈ MulAction.stabilizer G P) (m : ℕ) {x : R} (hx : x ∈ P ^ m) :
    σ • x ∈ P ^ m := by
  have hPeq : σ • P = P := hσ
  have hpow : σ • (P ^ m) = P ^ m := by
    clear hx
    induction m with
    | zero =>
      rw [pow_zero]
      exact Ideal.ext fun z => by
        simp [Ideal.one_eq_top, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    | succ m ih =>
      rw [pow_succ, smul_mul', ih, hPeq]
  rw [← hpow]
  exact Ideal.smul_mem_pointwise_smul σ x (P ^ m) hx

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/wp-artin-conjecture-l-functions.R1.H1.R1.H2.R1.H1.R1.H1.lean#L882-L1149 (via LTS Wiki)
private lemma tame_inertia_cyclic (K : OMA.S_arxiv_2605_04792.Subfield)
    [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (p : ℕ) (hp : p.Prime)
    (P : Ideal (𝓞 K)) [hPmax : P.IsMaximal] [hPl : P.LiesOver (Ideal.span {(p : ℤ)})]
    (htame : ¬ p ∣ Nat.card (Ideal.inertia (K ≃ₐ[ℚ] K) P)) :
    IsCyclic (Ideal.inertia (K ≃ₐ[ℚ] K) P) := by
  classical
  have _ : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have hPp : P.IsPrime := hPmax.isPrime
  have hPbot : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot (ideal_span_prime_ne_bot p hp) P
  have hPtop : P ≠ ⊤ := hPmax.ne_top
  obtain ⟨π, hπ, hπ2⟩ := exists_uniformizer P hPbot hPtop
  have hspanP : P = Ideal.span {π} ⊔ P ^ 2 := by
    simpa [pow_one] using pow_eq_span_pow_sup_pow_succ hPbot hPtop hπ hπ2 1
  let _ : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  let I := Ideal.inertia (K ≃ₐ[ℚ] K) P
  have hex_a : ∀ σ : I, ∃ a : 𝓞 K, σ.1 • π - a * π ∈ P ^ 2 := by
    intro σ
    have hstab : σ.1 ∈ MulAction.stabilizer (K ≃ₐ[ℚ] K) P := Ideal.inertia_le_stabilizer P σ.2
    have hmemP : σ.1 • π ∈ P := by
      simpa using smul_mem_pow_of_stabilizer hstab 1 (by simpa using hπ)
    rw [hspanP] at hmemP
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hmemP
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hu
    refine ⟨a, ?_⟩
    have : σ.1 • π - a * π = v := by rw [← huv, mul_comm π a]; ring
    rwa [this]
  have ha_uniq : ∀ (a b : 𝓞 K), (a - b) * π ∈ P ^ 2 →
      Ideal.Quotient.mk P a = Ideal.Quotient.mk P b := by
    intro a b hab'
    rw [Ideal.Quotient.eq]
    by_contra hnot
    exact hπ2 (mem_pow_of_mul_mem_pow_of_notMem hPbot hnot hab')
  have ha_ne_zero : ∀ (σ : I) (a : 𝓞 K), σ.1 • π - a * π ∈ P ^ 2 →
      Ideal.Quotient.mk P a ≠ 0 := by
    intro σ a ha h0
    have haP : a ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp h0
    have hprod : a * π ∈ P ^ 2 := by rw [sq]; exact Ideal.mul_mem_mul haP hπ
    have hσπ : σ.1 • π ∈ P ^ 2 := by simpa using add_mem ha hprod
    have hstab_inv : σ.1⁻¹ ∈ MulAction.stabilizer (K ≃ₐ[ℚ] K) P :=
      inv_mem (Ideal.inertia_le_stabilizer P σ.2)
    have := smul_mem_pow_of_stabilizer hstab_inv 2 hσπ
    rw [inv_smul_smul] at this
    exact hπ2 this
  let θfun : I → (𝓞 K ⧸ P)ˣ := fun σ =>
    Units.mk0 (Ideal.Quotient.mk P (hex_a σ).choose) (ha_ne_zero σ _ (hex_a σ).choose_spec)
  have hθ_spec : ∀ (σ : I) (a : 𝓞 K), σ.1 • π - a * π ∈ P ^ 2 →
      (θfun σ : 𝓞 K ⧸ P) = Ideal.Quotient.mk P a := by
    intro σ a ha
    change Ideal.Quotient.mk P (hex_a σ).choose = Ideal.Quotient.mk P a
    refine ha_uniq _ _ ?_
    have h2 : ((hex_a σ).choose - a) * π = (σ.1 • π - a * π) - (σ.1 • π - (hex_a σ).choose * π) := by
      ring
    rw [h2]
    exact sub_mem ha (hex_a σ).choose_spec
  let θ : I →* (𝓞 K ⧸ P)ˣ :=
    { toFun := θfun
      map_one' := by
        apply Units.ext
        rw [Units.val_one, hθ_spec 1 1 (by simp)]
        simp
      map_mul' := fun σ τ => by
        apply Units.ext
        rw [Units.val_mul]
        set a := (hex_a σ).choose
        set b := (hex_a τ).choose
        have ha := (hex_a σ).choose_spec
        have hb := (hex_a τ).choose_spec
        have hstab : σ.1 ∈ MulAction.stabilizer (K ≃ₐ[ℚ] K) P := Ideal.inertia_le_stabilizer P σ.2
        have h1 : σ.1 • (τ.1 • π - b * π) ∈ P ^ 2 := smul_mem_pow_of_stabilizer hstab 2 hb
        rw [smul_sub, smul_mul', ← mul_smul] at h1
        have h2 : (σ.1 • b - b) * (σ.1 • π) ∈ P ^ 2 := by
          rw [sq]
          exact Ideal.mul_mem_mul (σ.2 b)
            (by simpa using smul_mem_pow_of_stabilizer hstab 1 (by simpa using hπ))
        have h3 : b * (σ.1 • π - a * π) ∈ P ^ 2 := Ideal.mul_mem_left _ b ha
        have hcomb : (σ * τ).1 • π - (a * b) * π ∈ P ^ 2 := by
          have heq : (σ.1 * τ.1) • π - (a * b) * π =
              ((σ.1 * τ.1) • π - (σ.1 • b) * (σ.1 • π)) +
              (σ.1 • b - b) * (σ.1 • π) + b * (σ.1 • π - a * π) := by ring
          change (σ.1 * τ.1) • π - (a * b) * π ∈ P ^ 2
          rw [heq]
          exact add_mem (add_mem h1 h2) h3
        rw [hθ_spec (σ * τ) (a * b) hcomb, map_mul, hθ_spec σ a ha, hθ_spec τ b hb] }
  have hθ_inj : Function.Injective θ := by
    rw [injective_iff_map_eq_one]
    intro σ hσ1
    have hπ_fix : σ.1 • π - π ∈ P ^ 2 := by
      set a := (hex_a σ).choose
      have ha_spec : σ.1 • π - a * π ∈ P ^ 2 := (hex_a σ).choose_spec
      have h1 : Ideal.Quotient.mk P a = 1 := by
        simpa [θ, θfun, a] using congrArg Units.val hσ1
      have ha1 : a - 1 ∈ P := Ideal.Quotient.eq.mp (by simpa using h1)
      have h2 : (a - 1) * π ∈ P ^ 2 := by rw [sq]; exact Ideal.mul_mem_mul ha1 hπ
      have heq : σ.1 • π - π = (σ.1 • π - a * π) + (a - 1) * π := by ring
      rw [heq]
      exact add_mem ha_spec h2
    have hpow_fix : ∀ m : ℕ, σ.1 • (π ^ m) - π ^ m ∈ P ^ (m + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hstab : σ.1 ∈ MulAction.stabilizer (K ≃ₐ[ℚ] K) P := Ideal.inertia_le_stabilizer P σ.2
        have heq : σ.1 • (π ^ (m + 1)) - π ^ (m + 1) =
            (σ.1 • π) * (σ.1 • (π ^ m) - π ^ m) + (σ.1 • π - π) * π ^ m := by
          rw [pow_succ', smul_mul']; ring
        rw [heq]
        refine add_mem ?_ ?_
        · rw [pow_succ']
          exact Ideal.mul_mem_mul (by simpa using smul_mem_pow_of_stabilizer hstab 1 (by simpa using hπ)) ih
        · have hpeq : P ^ (m + 1 + 1) = P ^ 2 * P ^ m := by
            rw [← pow_add]; congr 1; omega
          rw [hpeq]
          exact Ideal.mul_mem_mul hπ_fix (Ideal.pow_mem_pow hπ m)
    by_contra hσne1
    have hne_val : σ.1 ≠ 1 := fun h => hσne1 (Subtype.ext h)
    have hex_x : ∃ x : 𝓞 K, σ.1 • x ≠ x := by
      by_contra hall
      push Not at hall
      apply hne_val
      ext z
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) z
      have hmap : ∀ c : 𝓞 K, σ.1 (algebraMap (𝓞 K) K c) = algebraMap (𝓞 K) K c := fun c => by
        have := congrArg (algebraMap (𝓞 K) K) (hall c)
        exact this
      simp [map_div₀, hmap]
    obtain ⟨x, hx⟩ := hex_x
    set y : 𝓞 K := σ.1 • x - x
    have hy0 : y ≠ 0 := sub_ne_zero.mpr hx
    have hspan_ne : Ideal.span {y} ≠ ⊥ := fun h => hy0 (Ideal.span_singleton_eq_bot.mp h)
    obtain ⟨m, hm_dvd, hm1_ndvd⟩ := exists_exact_pow_dvd hPbot hspan_ne
    have hym : y ∈ P ^ m := Ideal.dvd_iff_le.mp hm_dvd (Ideal.mem_span_singleton_self y)
    have hym1 : y ∉ P ^ (m + 1) := fun h =>
      hm1_ndvd (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h))
    have hσy : σ.1 • y - y ∈ P ^ (m + 1) := by
      rw [pow_eq_span_pow_sup_pow_succ hPbot hPtop hπ hπ2 m] at hym
      obtain ⟨u, hu, r, hr, hur⟩ := Submodule.mem_sup.mp hym
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hu
      have hy_eq : y = c * π ^ m + r := by rw [← hur, mul_comm]
      have hstab : σ.1 ∈ MulAction.stabilizer (K ≃ₐ[ℚ] K) P := Ideal.inertia_le_stabilizer P σ.2
      have h1 : σ.1 • (c * π ^ m) - c * π ^ m ∈ P ^ (m + 1) := by
        have heq : σ.1 • (c * π ^ m) - c * π ^ m =
            (σ.1 • c - c) * (σ.1 • (π ^ m)) + c * (σ.1 • (π ^ m) - π ^ m) := by
          rw [smul_mul']; ring
        rw [heq]
        refine add_mem ?_ (Ideal.mul_mem_left _ c (hpow_fix m))
        rw [pow_succ']
        exact Ideal.mul_mem_mul (σ.2 c) (smul_mem_pow_of_stabilizer hstab m (Ideal.pow_mem_pow hπ m))
      have h2 : σ.1 • r - r ∈ P ^ (m + 1) := sub_mem (smul_mem_pow_of_stabilizer hstab (m + 1) hr) hr
      rw [hy_eq, smul_add]
      have heq : (σ.1 • (c * π ^ m) + σ.1 • r) - (c * π ^ m + r) =
          (σ.1 • (c * π ^ m) - c * π ^ m) + (σ.1 • r - r) := by ring
      rw [heq]
      exact add_mem h1 h2
    have hiter : ∀ j : ℕ, (σ.1 ^ j) • x - x - (j : 𝓞 K) * y ∈ P ^ (m + 1) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hstab : σ.1 ∈ MulAction.stabilizer (K ≃ₐ[ℚ] K) P := Ideal.inertia_le_stabilizer P σ.2
        have hstep1 : σ.1 • ((σ.1 ^ j) • x - x - (j : 𝓞 K) * y) ∈ P ^ (m + 1) :=
          smul_mem_pow_of_stabilizer hstab (m + 1) ih
        have hnat : σ.1 • (j : 𝓞 K) = (j : 𝓞 K) := by
          clear ih hstep1
          induction j with
          | zero => simp
          | succ k ihk => simp [smul_add, ihk]
        have heq : (σ.1 ^ (j + 1)) • x - x - ((j + 1 : ℕ) : 𝓞 K) * y =
            σ.1 • ((σ.1 ^ j) • x - x - (j : 𝓞 K) * y) + (j : 𝓞 K) * (σ.1 • y - y) := by
          rw [pow_succ', mul_smul, smul_sub, smul_sub, smul_mul', hnat]
          push_cast
          simp only [y]
          ring
        rw [heq]
        exact add_mem hstep1 (Ideal.mul_mem_left _ _ hσy)
    let ord := orderOf σ
    have hord_dvd : ord ∣ Nat.card I := orderOf_dvd_natCard σ
    have hp_ndvd_ord : ¬ p ∣ ord := fun hd => htame (hd.trans hord_dvd)
    have hord_pow : (σ.1 ^ ord) • x = x := by
      have h2 : σ.1 ^ ord = 1 := congrArg Subtype.val (pow_orderOf_eq_one σ)
      rw [h2, one_smul]
    have hord_mem : (ord : 𝓞 K) * y ∈ P ^ (m + 1) := by
      have h := hiter ord
      rw [hord_pow, sub_self, zero_sub] at h
      exact neg_mem_iff.mp h
    have hord_not_P : (ord : 𝓞 K) ∉ P := by
      intro hmem
      have hunder : (ord : ℤ) ∈ P.under ℤ := by
        change algebraMap ℤ (𝓞 K) (ord : ℤ) ∈ P
        simpa using hmem
      rw [← hPl.over] at hunder
      obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hunder
      exact hp_ndvd_ord (Int.natCast_dvd_natCast.mp ⟨k, hk⟩)
    exact hym1 (mem_pow_of_mul_mem_pow_of_notMem hPbot hord_not_P hord_mem)
  have hI_cyc : IsCyclic I := by
    have : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hPbot
    exact isCyclic_of_injective_ringHom ((Units.coeHom (𝓞 K ⧸ P)).comp θ)
      (Units.val_injective.comp hθ_inj)
  exact hI_cyc

-- At p, tame inertia is cyclic. Raising an element to the ramification
-- index of K fixes K and also fixes A since its degree divides that index.
-- Thus the compositum has the same index over the rationals as K.
private lemma tame_base_change (K A : NumberSubfield)
    [IsGalois ℚ K.val] [IsGalois ℚ A.val] {p : ℕ} (hp : p.Prime)
    (ht : ¬ p ∣ Module.finrank ℚ K.val * Module.finrank ℚ A.val)
    (hA : ∀ r : ℕ, r.Prime → r ∣ (NumberField.discr A.val).natAbs → r = p)
    (hdeg : Module.finrank ℚ A.val ∣ (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 K.val)) :
    let L := K.val ⊔ A.val
    let _ : Algebra K.val L :=
      (IntermediateField.inclusion (le_sup_left : K.val ≤ L)).toRingHom.toAlgebra
    Algebra.Unramified (𝓞 K.val) (𝓞 L) := by
  dsimp only
  let L := K.val ⊔ A.val
  let _ : Algebra K.val L := (IntermediateField.inclusion (le_sup_left : K.val ≤ L)).toRingHom.toAlgebra
  let _ : Algebra A.val L := (IntermediateField.inclusion (le_sup_right : A.val ≤ L)).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ K.val L := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower ℚ A.val L := IsScalarTower.of_algebraMap_eq' rfl
  have _ : FiniteDimensional ℚ K.val := K.property
  have _ : FiniteDimensional ℚ A.val := A.property
  have _ : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_sup K.val A.val
  have _ : Module.Free K.val L := Module.Free.of_divisionRing K.val L
  have _ : FiniteDimensional K.val L := FiniteDimensional.right ℚ K.val L
  have _ : IsGalois ℚ L := instIsGaloisSup K.val A.val
  have _ : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have _ : IsScalarTower ℤ (𝓞 K.val) (𝓞 L) := IsScalarTower.of_algebraMap_eq' (by ext; simp)
  have _ : IsScalarTower ℤ (𝓞 A.val) (𝓞 L) := IsScalarTower.of_algebraMap_eq' (by ext; simp)
  rw [Algebra.unramified_iff_forall]
  intro ⟨Q, hQ⟩
  let PA := Q.under (𝓞 A.val)
  have _ : PA.IsPrime := Ideal.IsPrime.under _ Q
  have _ : Q.LiesOver PA := ⟨rfl⟩
  by_cases ha : Algebra.IsUnramifiedAt ℤ PA
  · exact isUnramifiedAt_sup_of_isUnramifiedAt K A Q ha
  let J := Ideal.span {(p : ℤ)}
  have _ : J.IsPrime := (Ideal.span_singleton_prime (Nat.prime_iff_prime_int.mp hp).ne_zero).mpr
    (Nat.prime_iff_prime_int.mp hp)
  have _ : PA.LiesOver J := prime_below A hA PA ha
  have _ : Q.LiesOver J := Ideal.LiesOver.trans Q PA J
  have hQm : Q.IsMaximal :=
    hQ.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot (ideal_span_prime_ne_bot p hp) Q)
  let PK := Q.under (𝓞 K.val)
  have _ : PK.IsPrime := Ideal.IsPrime.under _ Q
  have _ : Q.LiesOver PK := ⟨rfl⟩
  have _ : PK.LiesOver J := Ideal.LiesOver.tower_bot Q PK J
  have hd : Module.finrank ℚ A.val ∣ PK.ramificationIdx ℤ := by
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx J PK (K.val ≃ₐ[ℚ] K.val)]
    exact hdeg
  let I := Q.inertia (L ≃ₐ[ℚ] L)
  have hcard : Nat.card I = Q.ramificationIdx ℤ := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn J Q,
        Ideal.ramificationIdxIn_eq_ramificationIdx J Q (L ≃ₐ[ℚ] L)]
  have hcyc : IsCyclic I := by
    apply tame_inertia_cyclic L p hp Q
    rw [hcard]
    intro h
    apply ht
    refine h.trans ((ramificationIdx_dvd_finrank_of_isGalois L Q).trans ?_)
    rw [← Module.finrank_mul_finrank ℚ K.val L]
    exact Nat.mul_dvd_mul_left _ (finrank_sup_dvd_finrank_right K A)
  have hdiv : Nat.card I ∣ PK.ramificationIdx ℤ := by
    apply divides_card_of_cyclic hcyc
    intro σ
    let τ := σ.val ^ PK.ramificationIdx ℤ
    have hK : ∀ x : K.val, τ.toAlgHom ⟨x.1, (le_sup_left : K.val ≤ L) x.2⟩ =
        (AlgHom.id ℚ L) ⟨x.1, (le_sup_left : K.val ≤ L) x.2⟩ :=
      fixes_of_inertia L K.val Q σ.val σ.property
    have hr : AlgEquiv.restrictNormalHom A.val τ = 1 := by
      dsimp only [τ]
      rw [map_pow, ← orderOf_dvd_iff_pow_eq_one]
      refine (orderOf_dvd_natCard _).trans ?_
      rwa [IsGalois.card_aut_eq_finrank ℚ A.val]
    have hAf : ∀ x : A.val, τ.toAlgHom ⟨x.1, (le_sup_right : A.val ≤ L) x.2⟩ =
        (AlgHom.id ℚ L) ⟨x.1, (le_sup_right : A.val ≤ L) x.2⟩ := by
      intro x
      change τ (algebraMap A.val L x) = algebraMap A.val L x
      change τ.restrictNormal A.val = 1 at hr
      rw [← AlgEquiv.restrictNormal_commutes τ A.val x, hr]
      rfl
    have heq := hom_agree (le_sup_left : K.val ≤ L) (le_sup_right : A.val ≤ L) le_rfl
      (f := τ.toAlgHom) (g := AlgHom.id ℚ L) hK hAf
    exact Subtype.ext (show τ = 1 from AlgEquiv.ext fun x => congrArg (fun f => f x) heq)
  rw [hcard] at hdiv
  rw [← Ideal.ramificationIdx_eq_one_iff]
  apply Nat.eq_of_mul_eq_mul_left (PK.ramificationIdx_pos ℤ)
  rw [← Ideal.ramificationIdx_tower PK Q, mul_one]
  apply Nat.dvd_antisymm hdiv
  rw [Ideal.ramificationIdx_tower PK Q]
  exact dvd_mul_right _ _

-- For p congruent to 1 modulo the degree, take a prime divisor q of
-- the ramification index and use the degree q subfield of the pth
-- cyclotomic field. It may already be contained in K.
private lemma local_witness :
  ∀ (K : NumberSubfield), IsGalois ℚ K.val → 2 < Module.finrank ℚ K.val →
    ∀ p : ℕ, p.Prime → Module.finrank ℚ K.val ∣ p - 1 →
      p ∣ (NumberField.discr K.val).natAbs →
      ∃ A : NumberSubfield, IsAbelianGalois ℚ A.val ∧ 2 ≤ Module.finrank ℚ A.val ∧
        (∀ q : ℕ, q.Prime → q ∣ (NumberField.discr A.val).natAbs → q = p) ∧
        (let L := K.val ⊔ A.val
         let _ : Algebra K.val L :=
           (IntermediateField.inclusion (le_sup_left : K.val ≤ L)).toRingHom.toAlgebra
         Algebra.Unramified (𝓞 K.val) (𝓞 L)) := by
  intro K hg hn p hp hnp hd
  obtain ⟨q, hq, hqn, hqe⟩ := ramified_factor K hp hd
  obtain ⟨A, ha, hf, hs⟩ := abelian_prime_conductor hp hq (hqn.trans hnp)
  have hpm : ¬ p ∣ Module.finrank ℚ K.val := by
    intro h
    have h₁ := Nat.le_of_dvd (show 0 < Module.finrank ℚ K.val by omega) h
    have h₂ := Nat.le_of_dvd (show 0 < p - 1 from Nat.sub_pos_of_lt hp.one_lt) hnp
    omega
  refine ⟨A, ha, hf.symm ▸ hq.two_le, hs, tame_base_change K A hp ?_ hs ?_⟩
  · rw [hf]
    exact fun h => (hp.dvd_mul.mp h).elim hpm (fun h' => hpm (h'.trans hqn))
  · rwa [hf]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/arxiv-2605.04792.R1.H1.lean#L1786-L1824 (via LTS Wiki)
private lemma bound_witness (K A : NumberSubfield) {t : ℕ} (ht : HasGenus K t)
    (ha : IsAbelianGalois ℚ A.val)
    (hu : let L := K.val ⊔ A.val
          let _ : Algebra K.val L :=
            (IntermediateField.inclusion (le_sup_left : K.val ≤ L)).toRingHom.toAlgebra
          Algebra.Unramified (𝓞 K.val) (𝓞 L)) :
    Module.finrank ℚ A.val ≤ Module.finrank ℚ K.val * t := by
  let L : OMA.S_arxiv_2605_04792.Subfield := K.val ⊔ A.val
  let _ : Algebra K.val L := (IntermediateField.inclusion (le_sup_left : K.val ≤ L)).toRingHom.toAlgebra
  let _ : Algebra A.val L := (IntermediateField.inclusion (le_sup_right : A.val ≤ L)).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ K.val L := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower ℚ A.val L := IsScalarTower.of_algebraMap_eq' rfl
  have _ : FiniteDimensional ℚ K.val := K.property
  have _ : FiniteDimensional ℚ A.val := A.property
  have _ : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_sup K.val A.val
  have _ : FiniteDimensional A.val L := FiniteDimensional.right ℚ A.val L
  have h : Module.finrank K.val L ≤ t := ht.2 ⟨A, ha, hu, rfl⟩
  calc
    _ ≤ Module.finrank ℚ A.val * Module.finrank A.val L :=
      Nat.le_mul_of_pos_right _ Module.finrank_pos
    _ = Module.finrank ℚ L := Module.finrank_mul_finrank ℚ A.val L
    _ = _ := (Module.finrank_mul_finrank ℚ K.val L).symm
    _ ≤ _ := Nat.mul_le_mul_left _ h

-- Adapted from the quadratic compositum induction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/959dab931978185868f3ebc0412519bb664ed624/proofs/arxiv-2605.04792.R1.H1.lean#L1695-L1784 (via LTS Wiki)
private lemma combine_primes (K : NumberSubfield) [IsGalois ℚ K.val]
    (hn : 2 < Module.finrank ℚ K.val) (S : Finset ℕ) (hne : S.Nonempty)
    (hs : ∀ p ∈ S, p.Prime ∧ Module.finrank ℚ K.val ∣ p - 1 ∧
      p ∣ (NumberField.discr K.val).natAbs) :
    ∃ A : NumberSubfield, IsAbelianGalois ℚ A.val ∧ 2 ^ S.card ≤ Module.finrank ℚ A.val ∧
      (∀ q : ℕ, q.Prime → q ∣ (NumberField.discr A.val).natAbs → q ∈ S) ∧
      (let L := K.val ⊔ A.val
       let _ : Algebra K.val L :=
         (IntermediateField.inclusion (le_sup_left : K.val ≤ L)).toRingHom.toAlgebra
       Algebra.Unramified (𝓞 K.val) (𝓞 L)) := by
  induction S using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | @insert p S hp ih =>
    obtain ⟨hp₁, hp₂, hp₃⟩ := hs p (Finset.mem_insert_self p S)
    obtain ⟨B, hb, db, sb, ub⟩ := local_witness K inferInstance hn p hp₁ hp₂ hp₃
    by_cases hS : S.Nonempty
    · obtain ⟨A, ha, da, sa, ua⟩ :=
        ih hS (fun q hq => hs q (Finset.mem_insert_of_mem hq))
      have _ : FiniteDimensional ℚ A.val := A.property
      have _ : FiniteDimensional ℚ B.val := B.property
      have _ : IsAbelianGalois ℚ A.val := ha
      have _ : IsAbelianGalois ℚ B.val := hb
      have hc : IsCoprime (NumberField.discr A.val) (NumberField.discr B.val) := by
        rw [Int.isCoprime_iff_nat_coprime]
        apply Nat.coprime_of_dvd
        intro q hq hqa hqb
        exact hp ((sb q hq hqb) ▸ sa q hq hqa)
      obtain ⟨dm, dd⟩ := finrank_and_discr_sup_of_isCoprime A B hc
      let M : NumberSubfield := ⟨A.val ⊔ B.val, IntermediateField.finiteDimensional_sup A.val B.val⟩
      refine ⟨M, isAbelianGalois_sup A.val B.val, ?_, ?_,
        unramified_sup_of_unramified_pair K A B ua ub⟩
      · rw [dm, Finset.card_insert_of_notMem hp, pow_succ]
        exact Nat.mul_le_mul da db
      · intro q hq hqm
        rw [dd] at hqm
        rcases hq.dvd_mul.mp hqm with hqa | hqb
        · exact Finset.mem_insert_of_mem (sa q hq (hq.dvd_of_dvd_pow hqa))
        · exact Finset.mem_insert.mpr (.inl (sb q hq (hq.dvd_of_dvd_pow hqb)))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      refine ⟨B, hb, by simpa using db, ?_, ub⟩
      exact fun q hq hd => Finset.mem_insert.mpr (.inl (sb q hq hd))

-- Distinct eligible primes yield linearly disjoint witnesses.  Their product
-- degree is at least 2 ^ T.card, whereas the genus bounds it by n * t.
private lemma bounded_primes (K : NumberSubfield) [IsGalois ℚ K.val] {n t : ℕ}
    (hdeg : Module.finrank ℚ K.val = n) (hn : 2 < n) (hgen : HasGenus K t)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ n ∣ p - 1 ∧ p ∣ (NumberField.discr K.val).natAbs) :
    T.card ≤ Nat.log 2 (n * t) := by
  by_cases he : T.Nonempty
  · obtain ⟨A, ha, da, _, hu⟩ := combine_primes K (by rwa [hdeg]) T he (by rwa [hdeg])
    have h := da.trans (bound_witness K A hgen ha hu)
    rw [hdeg] at h
    exact Nat.le_log_of_pow_le (by decide) h
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

-- First moments of ramification at primes split in the nth cyclotomic field.
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (n : ℕ),
    Nat.card G = n → Group.IsSolvable G → 2 < n →
    ∀ M : ℝ, ∃ F : Finset ℕ, (∀ p ∈ F, p.Prime ∧ n ∣ p - 1) ∧
      ∀ᶠ X : ℝ in atTop, M * ((family G n X).ncard : ℝ) ≤
        ∑ p ∈ F, ((family G n X ∩ {K | p ∣ (NumberField.discr K.val).natAbs}).ncard : ℝ)

-- An aggregate two-prime bound after enlargement. The diagonal is included.
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (n : ℕ),
    Nat.card G = n → Group.IsSolvable G → 2 < n →
    ∀ F : Finset ℕ, (∀ p ∈ F, p.Prime ∧ n ∣ p - 1) →
    ∀ δ : ℝ, 0 < δ → ∃ S : Finset ℕ, F ⊆ S ∧ (∀ p ∈ S, p.Prime ∧ n ∣ p - 1) ∧
      ∀ᶠ X : ℝ in atTop, ((family G n X).ncard : ℝ) *
        (∑ p ∈ S, ∑ q ∈ S, ((family G n X ∩
          {K | p ∣ (NumberField.discr K.val).natAbs ∧ q ∣ (NumberField.discr K.val).natAbs}).ncard : ℝ)) ≤
        (1 + δ) * (∑ p ∈ S,
          ((family G n X ∩ {K | p ∣ (NumberField.discr K.val).natAbs}).ncard : ℝ)) ^ 2

theorem main : H1 → H2 → OMA.R_arxiv_2605_04792_R1.H2 := by
  intro h₁ h₂ G _ _ n t hg ht h
  have hs : Group.IsSolvable G := not_not.mp fun hns => h (.inl hns)
  have hn : 2 < n := lt_of_not_ge fun hle => h (.inr (.inl hle))
  let C : ℝ := Nat.log 2 (n * t)
  let d : NumberSubfield → ℕ := fun K => (NumberField.discr K.val).natAbs
  obtain ⟨F, hF, hm⟩ := h₁ G n hg hs hn (2 * (C + 1))
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun X => ha.trans_le (by positivity), ?_⟩
  intro ε hε
  obtain ⟨S, hFS, hS, hv⟩ := h₂ G n hg hs hn F hF (ε / 8) (by positivity)
  filter_upwards [hm, hv] with X hx hy
  have hu := finite_family G n X
  have hb := hu.inter_of_left {K | HasGenus K t}
  let f : NumberSubfield → ℝ := fun K => (S.filter (fun p => p ∣ d K)).card
  have hbound : ∀ K ∈ hb.toFinset, f K ≤ C := by
    intro K hK
    obtain ⟨hk, htK⟩ := hb.mem_toFinset.mp hK
    have _ : IsGalois ℚ K.val := hk.2.1
    apply Nat.cast_le.mpr
    apply bounded_primes K hk.1 hn htK
    intro p hp
    obtain ⟨hps, hpd⟩ := Finset.mem_filter.mp hp
    exact ⟨(hS p hps).1, (hS p hps).2, hpd⟩
  have hmean : 2 * (C + 1) * hu.toFinset.card ≤ ∑ K ∈ hu.toFinset, f K := by
    rw [← Set.ncard_eq_toFinset_card _ hu]
    dsimp only [f]
    rw [total_hits hu d S]
    exact hx.trans (Finset.sum_le_sum_of_subset_of_nonneg hFS fun _ _ _ => by positivity)
  have hpair : (hu.toFinset.card : ℝ) * (∑ K ∈ hu.toFinset, (f K) ^ 2) ≤
      (1 + ε / 8) * (∑ K ∈ hu.toFinset, f K) ^ 2 := by
    dsimp only [f]
    rw [← Set.ncard_eq_toFinset_card _ hu, square_hits hu d S, total_hits hu d S]
    exact hy
  rw [Set.ncard_eq_toFinset_card _ hb, Set.ncard_eq_toFinset_card _ hu]
  by_cases hz : hu.toFinset.card = 0
  · simpa [hz] using hε
  · have hp : 0 < (hu.toFinset.card : ℝ) := by positivity
    have hsub : hb.toFinset ⊆ hu.toFinset :=
      fun K hK => hu.mem_toFinset.mpr (hb.mem_toFinset.mp hK).1
    have hsmall := few_small hu.toFinset hb.toFinset hsub f C (ε / 8)
      hbound hmean (by unfold C; exact Nat.cast_nonneg _) hpair hp
    exact ((div_le_iff₀ hp).mpr hsmall).trans_lt (by linarith)

end OMA.R_arxiv_2605_04792_R1_H2_R1
