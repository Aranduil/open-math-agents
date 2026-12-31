import OMAReductions.R_randomstrasse29_paley_frame_condition_number_R2

-- Proof of randomstrasse29-paley-frame-condition-number.R2.H1
-- Proves S_p^2 = p I via quadratic character sums over ZMod p,
-- deduces G_p^2 = 2 G_p and (2 I - G_p)^2 = 2 (2 I - G_p),
-- hence v^T G_p[T,T] v <= 2 ||v||^2 for every principal submatrix.

open OMA.S_randomstrasse29_paley_frame_condition_number
open scoped Matrix

private lemma qchar_neg_one (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    quadraticChar (ZMod p) (-1 : ZMod p) = 1 := by
  have hsq : IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  exact (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr hsq

private lemma sum_qchar_eq_zero (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    ∑ x : ZMod p, ((quadraticChar (ZMod p) x : ℤ) : ℝ) = 0 := by
  have hnt : quadraticChar (ZMod p) ≠ 1 := by
    have hcard : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      omega
    exact quadraticChar_ne_one hcard
  have hsum : ∑ x : ZMod p, quadraticChar (ZMod p) x = 0 :=
    MulChar.sum_eq_zero_of_ne_one hnt
  have hcast : ((∑ x : ZMod p, quadraticChar (ZMod p) x : ℤ) : ℝ) = 0 := by
    exact_mod_cast hsum
  simpa using hcast

private lemma sum_qchar_mul_shift (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1)
    {a b : ZMod p} (hab : a ≠ b) :
    ∑ c : ZMod p, ((quadraticChar (ZMod p) (c - a) : ℤ) : ℝ) *
      ((quadraticChar (ZMod p) (c - b) : ℤ) : ℝ) = -1 := by
  have hterm : ∀ c : ZMod p,
      ((quadraticChar (ZMod p) (c - a) : ℤ) : ℝ) *
        ((quadraticChar (ZMod p) (c - b) : ℤ) : ℝ) =
      if c = a then 0 else ((quadraticChar (ZMod p) (1 + (a - b) * (c - a)⁻¹) : ℤ) : ℝ) := by
    intro c
    by_cases hca : c = a
    · subst hca; simp
    · simp only [hca, ↓reduceIte]
      have hne : c - a ≠ 0 := sub_ne_zero.mpr hca
      have hcb : c - b = (c - a) * (1 + (a - b) * (c - a)⁻¹) := by
        field_simp [hne]
        ring
      have hsq1 : quadraticChar (ZMod p) (c - a) * quadraticChar (ZMod p) (c - a) = 1 := by
        rw [← map_mul]
        exact (quadraticChar_one_iff_isSquare (mul_ne_zero hne hne)).mpr ⟨c - a, rfl⟩
      have hmul : quadraticChar (ZMod p) (c - a) * quadraticChar (ZMod p) (c - b) =
          quadraticChar (ZMod p) (1 + (a - b) * (c - a)⁻¹) := by
        rw [hcb, map_mul, ← mul_assoc, hsq1, one_mul]
      exact_mod_cast hmul
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
  have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
  let f : ZMod p → ZMod p := fun c => 1 + (a - b) * (c - a)⁻¹
  have hbij : ∑ c ∈ Finset.univ.filter (fun c : ZMod p => ¬ c = a),
      ((quadraticChar (ZMod p) (f c) : ℤ) : ℝ) =
      ∑ u ∈ Finset.univ.filter (fun u : ZMod p => u ≠ 1),
      ((quadraticChar (ZMod p) u : ℤ) : ℝ) := by
    refine Finset.sum_bij (fun c _ => f c) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      intro h1
      have h0 : (a - b) * (c - a)⁻¹ = 0 := by
        have : 1 + (a - b) * (c - a)⁻¹ = 1 + 0 := by simpa [f] using h1
        exact add_left_cancel this
      rcases mul_eq_zero.mp h0 with h | h
      · exact hab_ne h
      · exact inv_ne_zero (sub_ne_zero.mpr hc) h
    · intro c1 hc1 c2 hc2 hfeq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
      have hmul : (a - b) * (c1 - a)⁻¹ = (a - b) * (c2 - a)⁻¹ := add_left_cancel hfeq
      have hinv : (c1 - a)⁻¹ = (c2 - a)⁻¹ := mul_left_cancel₀ hab_ne hmul
      have hsub : c1 - a = c2 - a := inv_injective hinv
      exact sub_left_inj.mp hsub
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hu1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu
      refine ⟨a + (a - b) * (u - 1)⁻¹, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro h
        have : (a - b) * (u - 1)⁻¹ = 0 := by
          have : a + (a - b) * (u - 1)⁻¹ = a + 0 := by simpa using h
          exact add_left_cancel this
        rcases mul_eq_zero.mp this with h1 | h2
        · exact hab_ne h1
        · exact inv_ne_zero hu1 h2
      · simp only [f]
        have hsub : a + (a - b) * (u - 1)⁻¹ - a = (a - b) * (u - 1)⁻¹ := by ring
        rw [hsub]
        field_simp [hab_ne, hu1]
        ring
  rw [hbij]
  have hfull := sum_qchar_eq_zero p hp4
  have hsplit : ∑ u : ZMod p, ((quadraticChar (ZMod p) u : ℤ) : ℝ) =
      ((quadraticChar (ZMod p) 1 : ℤ) : ℝ) +
      ∑ u ∈ Finset.univ.filter (fun u : ZMod p => u ≠ 1),
        ((quadraticChar (ZMod p) u : ℤ) : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ZMod p))]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext u; simp [Finset.mem_erase]
  have h1 : ((quadraticChar (ZMod p) (1 : ZMod p) : ℤ) : ℝ) = 1 := by simp
  linarith

private lemma paleyS_mul_self (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    paleyS p * paleyS p = (p : ℝ) • (1 : Matrix (Option (ZMod p)) (Option (ZMod p)) ℝ) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Fintype.sum_option]
  cases i with
  | none =>
    cases j with
    | none =>
      simp [paleyS, ZMod.card p]
    | some b =>
      simp only [paleyS, Matrix.of_apply, zero_mul, zero_add, one_mul, reduceCtorEq, ↓reduceIte,
        mul_zero]
      have h0 : ∀ x : ZMod p, (if x = b then (0 : ℝ) else ((quadraticChar (ZMod p) (x - b) : ℤ) : ℝ)) =
          ((quadraticChar (ZMod p) (x - b) : ℤ) : ℝ) := by
        intro x; split_ifs with h <;> simp [h]
      simp_rw [h0]
      have hshift : ∑ x : ZMod p, ((quadraticChar (ZMod p) (x - b) : ℤ) : ℝ) =
          ∑ y : ZMod p, ((quadraticChar (ZMod p) y : ℤ) : ℝ) :=
        Fintype.sum_equiv (Equiv.subRight b) _ _ (fun _ => rfl)
      rw [hshift, sum_qchar_eq_zero p hp4]
  | some a =>
    cases j with
    | none =>
      simp only [paleyS, Matrix.of_apply, mul_zero, zero_add, mul_one, reduceCtorEq, ↓reduceIte]
      have h0 : ∀ x : ZMod p, (if a = x then (0 : ℝ) else ((quadraticChar (ZMod p) (a - x) : ℤ) : ℝ)) =
          ((quadraticChar (ZMod p) (a - x) : ℤ) : ℝ) := by
        intro x; split_ifs with h <;> simp [h]
      simp_rw [h0]
      have hshift : ∑ x : ZMod p, ((quadraticChar (ZMod p) (a - x) : ℤ) : ℝ) =
          ∑ y : ZMod p, ((quadraticChar (ZMod p) y : ℤ) : ℝ) :=
        Fintype.sum_equiv (Equiv.subLeft a) _ _ (fun _ => rfl)
      rw [hshift, sum_qchar_eq_zero p hp4]
    | some b =>
      simp only [paleyS, Matrix.of_apply, mul_one, Option.some.injEq]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, mul_one]
        have hterm : ∀ c : ZMod p,
            (if a = c then (0 : ℝ) else ((quadraticChar (ZMod p) (a - c) : ℤ) : ℝ)) *
            (if c = a then (0 : ℝ) else ((quadraticChar (ZMod p) (c - a) : ℤ) : ℝ)) =
            if c = a then 0 else 1 := by
          intro c
          by_cases hca : c = a
          · subst hca; simp
          · have hac : a ≠ c := Ne.symm hca
            simp only [hac, hca, ↓reduceIte]
            have hneg : quadraticChar (ZMod p) (a - c) = quadraticChar (ZMod p) (c - a) := by
              have : a - c = (-1 : ZMod p) * (c - a) := by ring
              rw [this, map_mul, qchar_neg_one p hp4, one_mul]
            rw [hneg]
            have hsq : quadraticChar (ZMod p) (c - a) * quadraticChar (ZMod p) (c - a) = 1 := by
              rw [← map_mul]
              have hne : c - a ≠ 0 := sub_ne_zero.mpr hca
              exact (quadraticChar_one_iff_isSquare (mul_ne_zero hne hne)).mpr ⟨c - a, rfl⟩
            exact_mod_cast hsq
        simp_rw [hterm]
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard : (Finset.univ.filter (fun c : ZMod p => ¬ c = a)).card + 1 = p := by
          have h1 : (Finset.univ.filter (fun c : ZMod p => ¬ c = a)) = Finset.univ.erase a := by
            ext c; simp [Finset.mem_erase]
          rw [h1, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, ZMod.card p]
          have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
          omega
        have hcast : ((Finset.univ.filter (fun c : ZMod p => ¬ c = a)).card : ℝ) + 1 = (p : ℝ) := by
          exact_mod_cast hcard
        linarith
      · simp only [hab, ↓reduceIte, mul_zero]
        have hterm : ∀ c : ZMod p,
            (if a = c then (0 : ℝ) else ((quadraticChar (ZMod p) (a - c) : ℤ) : ℝ)) *
            (if c = b then (0 : ℝ) else ((quadraticChar (ZMod p) (c - b) : ℤ) : ℝ)) =
            ((quadraticChar (ZMod p) (c - a) : ℤ) : ℝ) *
              ((quadraticChar (ZMod p) (c - b) : ℤ) : ℝ) := by
          intro c
          by_cases hca : a = c
          · subst hca; simp
          · by_cases hcb : c = b
            · subst hcb; simp
            · simp only [hca, hcb, ↓reduceIte]
              have hneg : quadraticChar (ZMod p) (a - c) = quadraticChar (ZMod p) (c - a) := by
                have : a - c = (-1 : ZMod p) * (c - a) := by ring
                rw [this, map_mul, qchar_neg_one p hp4, one_mul]
              rw [hneg]
        simp_rw [hterm]
        rw [sum_qchar_mul_shift p hp4 hab]
        ring

private lemma paleyS_symm (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    (paleyS p)ᵀ = paleyS p := by
  ext i j
  simp only [Matrix.transpose_apply, paleyS, Matrix.of_apply]
  cases i with
  | none => cases j <;> rfl
  | some a =>
    cases j with
    | none => rfl
    | some b =>
      by_cases hab : a = b
      · subst hab; simp
      · have hba : b ≠ a := Ne.symm hab
        simp only [hab, hba, ↓reduceIte]
        have hsub : b - a = (-1 : ZMod p) * (a - b) := by ring
        rw [hsub, map_mul, qchar_neg_one p hp4, one_mul]

theorem OMA.solution : OMA.R_randomstrasse29_paley_frame_condition_number_R2.H1 := by
  intro p _ hp4 T v
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hsq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt hp_pos.le
  have hG2 : paleyGram p * paleyGram p = (2 : ℝ) • paleyGram p := by
    unfold paleyGram
    have hS2 := paleyS_mul_self p hp4
    rw [add_mul, mul_add, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, one_mul, smul_smul, hS2, smul_smul]
    have hcoeff : (Real.sqrt (p : ℝ))⁻¹ * (Real.sqrt (p : ℝ))⁻¹ * (p : ℝ) = 1 := by
      have hne : Real.sqrt (p : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp_pos)
      field_simp [hne]
      linarith [hsq]
    rw [hcoeff, one_smul, smul_add, two_smul, two_smul]
    abel
  set B : Matrix (Option (ZMod p)) (Option (ZMod p)) ℝ :=
    (2 : ℝ) • (1 : Matrix (Option (ZMod p)) (Option (ZMod p)) ℝ) - paleyGram p
  have hB_symm : Bᵀ = B := by
    have hG_symm : (paleyGram p)ᵀ = paleyGram p := by
      unfold paleyGram
      rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, paleyS_symm p hp4]
    simp only [B, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hG_symm]
  have hB2 : B * B = (2 : ℝ) • B := by
    simp only [B, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hG2,
      smul_smul, smul_sub]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  let w : Option (ZMod p) → ℝ := fun x => if hx : x ∈ T then v ⟨x, hx⟩ else 0
  have hnonneg : 0 ≤ ∑ k : Option (ZMod p), (B.mulVec w k) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdot : ∑ k : Option (ZMod p), (B.mulVec w k) ^ 2 = w ⬝ᵥ (B * B).mulVec w := by
    have h1 : ∑ k : Option (ZMod p), (B.mulVec w k) ^ 2 = (B.mulVec w) ⬝ᵥ (B.mulVec w) := by
      simp only [dotProduct, sq]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hvw : w ᵥ* B = B.mulVec w := by
      ext k
      simp only [Matrix.vecMul, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hjk : B j k = B k j := by simpa [Matrix.transpose_apply] using congrFun (congrFun hB_symm k) j
      rw [hjk, mul_comm]
    rw [hvw]
    simp only [dotProduct, sq]
  rw [hdot, hB2, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hnonneg
  have hBw : 0 ≤ w ⬝ᵥ B.mulVec w := by linarith
  have hB_expand : w ⬝ᵥ B.mulVec w =
      2 * (∑ k : Option (ZMod p), (w k) ^ 2) - w ⬝ᵥ (paleyGram p).mulVec w := by
    simp only [B, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    congr 1
    simp only [dotProduct, sq]
  have hw_le : w ⬝ᵥ (paleyGram p).mulVec w ≤ 2 * ∑ k : Option (ZMod p), (w k) ^ 2 := by
    linarith
  have hnorm_eq : ∑ k : Option (ZMod p), (w k) ^ 2 = ∑ i : T, (v i) ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    · rw [← Finset.sum_attach T]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [w, i.2]
    · intro x _ hx
      simp [w, hx]
  have hquad_eq : w ⬝ᵥ (paleyGram p).mulVec w =
      ∑ i : T, ∑ j : T,
        v i * (paleyGram p).submatrix ((↑) : T → Option (ZMod p)) (↑) i j * v j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    · rw [← Finset.sum_attach T]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_subset (Finset.subset_univ T)]
      · rw [← Finset.sum_attach T]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [w, i.2, j.2, ↓reduceDIte, Matrix.submatrix_apply]
        ring
      · intro y _ hy
        simp [w, hy]
    · intro x _ hx
      simp [w, hx]
  rw [hquad_eq, hnorm_eq] at hw_le
  exact hw_le
