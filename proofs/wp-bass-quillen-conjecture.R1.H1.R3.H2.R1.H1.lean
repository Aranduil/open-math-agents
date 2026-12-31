import OMAReductions.R_wp_bass_quillen_conjecture_R1_H1_R3_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Adapts the Vaserstein / Quillen-Suslin unimodular row completion proof from
-- wp-bass-quillen-conjecture.R1.H1.R1.H1.R1.H1 (originally credited to @benfavre).

namespace OMA.P_wp_bass_quillen_conjecture_R1_H1_R3_H2_R1_H1

open Polynomial MvPolynomial Matrix Finset
open scoped TensorProduct BigOperators

/-! Section 1: Zero-dimensional regular local ring is a field -/

private lemma isField_of_dim_zero_regularLocal (R : Type) [CommRing R] [IsRegularLocalRing R]
    (hzero : ringKrullDim R = 0) : IsField R := by
  have hspan : (IsLocalRing.maximalIdeal R).spanFinrank = 0 := by
    have h := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
    rw [hzero] at h
    exact WithBot.coe_injective (WithTop.coe_injective h)
  have hbot : IsLocalRing.maximalIdeal R = ⊥ := by
    have hfg : (IsLocalRing.maximalIdeal R).FG := IsNoetherian.noetherian _
    exact (Submodule.spanFinrank_eq_zero_iff_eq_bot hfg).mp hspan
  exact IsLocalRing.isField_iff_maximalIdeal_eq.mpr hbot

/-! Section 3: Unimodular row completion implies stably free is free -/

private def IsUnimodular {R : Type*} [CommRing R] {r : ℕ} (v : Fin r → R) : Prop :=
  ∃ w : Fin r → R, ∑ i : Fin r, v i * w i = 1

private def HasInvMatrix {R : Type*} [CommRing R] {r : ℕ} (M : Matrix (Fin r) (Fin r) R) : Prop :=
  ∃ N : Matrix (Fin r) (Fin r) R, M * N = 1 ∧ N * M = 1

private def IsCompletable {R : Type*} [CommRing R] {r : ℕ} (v : Fin r → R) : Prop :=
  ∃ M : Matrix (Fin r) (Fin r) R, HasInvMatrix M ∧
    Matrix.vecMul v M = fun i => if i.val = 0 then 1 else 0

private lemma hasInvMatrix_one {R : Type*} [CommRing R] (r : ℕ) :
    HasInvMatrix (1 : Matrix (Fin r) (Fin r) R) :=
  ⟨1, one_mul 1, one_mul 1⟩

private lemma hasInvMatrix_mul {R : Type*} [CommRing R] {r : ℕ}
    {M₁ M₂ : Matrix (Fin r) (Fin r) R} (h₁ : HasInvMatrix M₁) (h₂ : HasInvMatrix M₂) :
    HasInvMatrix (M₁ * M₂) := by
  obtain ⟨N₁, h1a, h1b⟩ := h₁
  obtain ⟨N₂, h2a, h2b⟩ := h₂
  refine ⟨N₂ * N₁, ?_, ?_⟩
  · calc (M₁ * M₂) * (N₂ * N₁) = M₁ * (M₂ * N₂) * N₁ := by simp [Matrix.mul_assoc]
      _ = M₁ * 1 * N₁ := by rw [h2a]
      _ = 1 := by simp [h1a]
  · calc (N₂ * N₁) * (M₁ * M₂) = N₂ * (N₁ * M₁) * M₂ := by simp [Matrix.mul_assoc]
      _ = N₂ * 1 * M₂ := by rw [h1b]
      _ = 1 := by simp [h2b]

private lemma hasInvMatrix_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {r : ℕ}
    {M : Matrix (Fin r) (Fin r) R} (h : HasInvMatrix M) :
    HasInvMatrix (M.map φ) := by
  obtain ⟨N, h1, h2⟩ := h
  refine ⟨N.map φ, ?_, ?_⟩
  · rw [← Matrix.map_mul, h1, Matrix.map_one φ (map_zero φ) (map_one φ)]
  · rw [← Matrix.map_mul, h2, Matrix.map_one φ (map_zero φ) (map_one φ)]

private lemma isUnimodular_vecMul {R : Type*} [CommRing R] {r : ℕ} {v : Fin r → R}
    {M : Matrix (Fin r) (Fin r) R} (hv : IsUnimodular v) (hM : HasInvMatrix M) :
    IsUnimodular (Matrix.vecMul v M) := by
  obtain ⟨w, hw⟩ := hv
  obtain ⟨N, hMN, _⟩ := hM
  refine ⟨Matrix.mulVec N w, ?_⟩
  calc ∑ i, (Matrix.vecMul v M) i * (Matrix.mulVec N w) i
      = dotProduct (Matrix.vecMul v M) (Matrix.mulVec N w) := rfl
    _ = dotProduct v (Matrix.mulVec (M * N) w) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
    _ = dotProduct v w := by rw [hMN, Matrix.one_mulVec]
    _ = 1 := hw

private lemma isCompletable_of_vecMul {R : Type*} [CommRing R] {r : ℕ} {v : Fin r → R}
    {M : Matrix (Fin r) (Fin r) R} (hM : HasInvMatrix M) (hc : IsCompletable (Matrix.vecMul v M)) :
    IsCompletable v := by
  obtain ⟨M₂, hM₂, hv₂⟩ := hc
  refine ⟨M * M₂, hasInvMatrix_mul hM hM₂, ?_⟩
  rw [← Matrix.vecMul_vecMul, hv₂]

private lemma vecMul_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {r : ℕ}
    (v : Fin r → R) (M : Matrix (Fin r) (Fin r) R) :
    Matrix.vecMul (fun i => φ (v i)) (M.map φ) = fun j => φ (Matrix.vecMul v M j) := by
  ext j
  simp [Matrix.vecMul, dotProduct, map_sum, map_mul]

/-! Section 4: Unimodular Row Theorem over k[x_1, ..., x_n] (Vaserstein / Quillen-Suslin) -/

-- 4a. Nagata automorphism (adapted from Mathlib's NoetherNormalization.lean)
private noncomputable def nagataHom {k : Type} [Field k] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) k) (c : k) :
    MvPolynomial (Fin (n + 1)) k →ₐ[k] MvPolynomial (Fin (n + 1)) k :=
  MvPolynomial.aeval fun i =>
    if i = 0 then MvPolynomial.X 0
    else MvPolynomial.X i + c • (MvPolynomial.X 0) ^ ((2 + f.totalDegree) ^ i.val)

private lemma nagataHom_comp_neg {k : Type} [Field k] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) k) (c : k) :
    (nagataHom f c).comp (nagataHom f (-c)) = AlgHom.id k _ := by
  unfold nagataHom
  rw [MvPolynomial.comp_aeval, ← MvPolynomial.aeval_X_left]
  ext i v
  cases i using Fin.cases <;> simp

private noncomputable def nagataEquiv {k : Type} [Field k] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) k) :
    MvPolynomial (Fin (n + 1)) k ≃ₐ[k] MvPolynomial (Fin (n + 1)) k :=
  AlgEquiv.ofAlgHom (nagataHom f 1) (nagataHom f (-1))
    (nagataHom_comp_neg f 1) (by simpa using nagataHom_comp_neg f (-1))

private lemma nagata_leadingCoeff_isUnit {k : Type} [Field k] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) k) (hf : f ≠ 0) :
    IsUnit (MvPolynomial.finSuccEquiv k n (nagataEquiv f f)).leadingCoeff := by
  let up := 2 + f.totalDegree
  let r : Fin (n + 1) → ℕ := fun i => up ^ i.val
  have hsum_ne : ∀ (v w : Fin (n + 1) →₀ ℕ),
      (∀ i, v i < up) → (∀ i, w i < up) → v ≠ w →
      ∑ x : Fin (n + 1), r x * v x ≠ ∑ x : Fin (n + 1), r x * w x := by
    intro v w vlt wlt ne h
    refine ne <| Finsupp.ext <| congrFun <| List.ofFn_inj.mp ?_
    apply Nat.ofDigits_inj_of_len_eq (Nat.lt_add_right f.totalDegree one_lt_two)
      (by simp) (fun l hl => by
        rw [List.mem_ofFn] at hl; obtain ⟨i, rfl⟩ := hl; exact vlt i)
      (fun l hl => by
        rw [List.mem_ofFn] at hl; obtain ⟨i, rfl⟩ := hl; exact wlt i)
    simp only [Nat.ofDigits_eq_sum_mapIdx, List.mapIdx_eq_ofFn, List.get_ofFn, List.length_ofFn,
      Fin.val_cast, List.sum_ofFn]
    have h1 : (∑ i : Fin (n + 1), v i * up ^ i.val) = ∑ i : Fin (n + 1), w i * up ^ i.val := by
      simpa only [r, mul_comm] using h
    convert h1 using 2 <;> simp [up]
  have hdeg0 : ∀ (v : Fin (n + 1) →₀ ℕ) (a : k), a ≠ 0 →
      (nagataEquiv f (MvPolynomial.monomial v a)).degreeOf 0 = ∑ i : Fin (n + 1), r i * v i := by
    intro v a ha
    rw [← MvPolynomial.natDegree_finSuccEquiv, MvPolynomial.monomial_eq,
      Finsupp.prod_pow v fun x => MvPolynomial.X x]
    simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, map_mul, map_prod, map_pow,
      nagataEquiv, AlgEquiv.ofAlgHom_apply, nagataHom, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      if_pos, Fin.succ_ne_zero, ite_false, one_smul, map_add,
      MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ, MvPolynomial.algebraMap_eq]
    have h (i : Fin n) :
        (Polynomial.C (MvPolynomial.X (R := k) i) + Polynomial.X ^ r i.succ) ^ v i.succ ≠ 0 := by
      apply pow_ne_zero
      apply Polynomial.leadingCoeff_ne_zero.mp
      rw [add_comm, Polynomial.leadingCoeff_X_pow_add_C (by dsimp [r, up]; positivity)]
      exact one_ne_zero
    rw [Polynomial.natDegree_mul (by simp [ha])
        (mul_ne_zero (by simp) (Finset.prod_ne_zero_iff.mpr fun i _ => h i)),
      Polynomial.natDegree_mul (by simp) (Finset.prod_ne_zero_iff.mpr fun i _ => h i),
      Polynomial.natDegree_prod _ _ (fun i _ => h i),
      MvPolynomial.natDegree_finSuccEquiv, MvPolynomial.degreeOf_C]
    have hr0 : r 0 = 1 := pow_zero up
    simp only [Polynomial.natDegree_pow, zero_add, Polynomial.natDegree_X, mul_one, hr0, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_comm (Polynomial.C _), Polynomial.natDegree_X_pow_add_C, mul_comm]
  have hdeg_ne : ∀ v w, v ∈ f.support → w ∈ f.support → v ≠ w →
      (nagataEquiv f (MvPolynomial.monomial v (MvPolynomial.coeff v f))).degreeOf 0 ≠
      (nagataEquiv f (MvPolynomial.monomial w (MvPolynomial.coeff w f))).degreeOf 0 := by
    intro v w hv hw ne
    rw [hdeg0 v _ (MvPolynomial.mem_support_iff.mp hv), hdeg0 w _ (MvPolynomial.mem_support_iff.mp hw)]
    refine hsum_ne v w (fun i => ?_) (fun i => ?_) ne
    · exact lt_of_le_of_lt ((MvPolynomial.monomial_le_degreeOf i hv).trans (MvPolynomial.degreeOf_le_totalDegree f i))
        (by dsimp [up]; omega)
    · exact lt_of_le_of_lt ((MvPolynomial.monomial_le_degreeOf i hw).trans (MvPolynomial.degreeOf_le_totalDegree f i))
        (by dsimp [up]; omega)
  have hlc_mon : ∀ v : Fin (n + 1) →₀ ℕ,
      (MvPolynomial.finSuccEquiv k n (nagataEquiv f (MvPolynomial.monomial v (MvPolynomial.coeff v f)))).leadingCoeff =
      MvPolynomial.C (MvPolynomial.coeff v f) := by
    intro v
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [map_mul, map_prod, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_prod]
    have hC0 : (MvPolynomial.finSuccEquiv k n (nagataEquiv f (MvPolynomial.C (MvPolynomial.coeff v f)))).leadingCoeff =
        MvPolynomial.C (MvPolynomial.coeff v f) := by
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, AlgEquiv.commutes,
        Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, Polynomial.leadingCoeff_C]
    rw [hC0]
    have h1 : ∀ j : Fin (n + 1),
        (MvPolynomial.finSuccEquiv k n (nagataEquiv f (MvPolynomial.X j))).leadingCoeff = 1 := by
      intro j
      by_cases hj : j = 0
      · subst hj; simp [nagataEquiv, nagataHom, MvPolynomial.finSuccEquiv_X_zero]
      · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hj
        simp [nagataEquiv, nagataHom, Fin.succ_ne_zero, MvPolynomial.finSuccEquiv_X_succ,
          MvPolynomial.finSuccEquiv_X_zero, add_comm]
    simp only [map_pow, Polynomial.leadingCoeff_pow, h1, one_pow, Finset.prod_const_one, mul_one]
  obtain ⟨v, vin, vs⟩ := Finset.exists_max_image f.support
    (fun v => (nagataEquiv f (MvPolynomial.monomial v (MvPolynomial.coeff v f))).degreeOf 0)
    (MvPolynomial.support_nonempty.mpr hf)
  set h := fun w => MvPolynomial.monomial w (MvPolynomial.coeff w f)
  simp only [← MvPolynomial.natDegree_finSuccEquiv] at vs
  replace vs : ∀ x ∈ f.support \ {v},
      (MvPolynomial.finSuccEquiv k n (nagataEquiv f (h x))).degree <
      (MvPolynomial.finSuccEquiv k n (nagataEquiv f (h v))).degree := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hx
    apply Polynomial.degree_lt_degree <| lt_of_le_of_ne (vs x h1) ?_
    simpa only [MvPolynomial.natDegree_finSuccEquiv] using
      hdeg_ne x v h1 vin (Finset.notMem_singleton.mp h2)
  have hlc : (MvPolynomial.finSuccEquiv k n (nagataEquiv f (h v + ∑ x ∈ f.support \ {v}, h x))).leadingCoeff =
      (MvPolynomial.finSuccEquiv k n (nagataEquiv f (h v))).leadingCoeff := by
    simp only [map_add, map_sum]
    rw [add_comm]
    apply Polynomial.leadingCoeff_add_of_degree_lt <| lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    have h2 : h v ≠ 0 := by simpa [h] using MvPolynomial.mem_support_iff.mp vin
    have h3 : MvPolynomial.finSuccEquiv k n (nagataEquiv f (h v)) ≠ 0 := fun eq => h2 <| by
      have := (MvPolynomial.finSuccEquiv k n).injective (by simpa using eq)
      exact (nagataEquiv f).injective (by simpa using this)
    exact (Finset.sup_lt_iff (Ne.bot_lt (fun x => h3 (Polynomial.degree_eq_bot.mp x)))).mpr vs
  have hfeq : f = h v + ∑ x ∈ f.support \ {v}, h x := by
    conv_lhs => rw [← f.support_sum_monomial_coeff]
    exact Finset.sum_eq_add_sum_sdiff_singleton_of_mem vin h
  have hfeq' : nagataEquiv f f = nagataEquiv f (h v + ∑ x ∈ f.support \ {v}, h x) :=
    congrArg (nagataEquiv f) hfeq
  rw [hfeq', hlc, hlc_mon v]
  exact (Ne.isUnit (MvPolynomial.mem_support_iff.mp vin)).map MvPolynomial.C

-- 4b. Elementary matrix operations and Suslin's Local Unimodular Row Lemma
private def addColMatrix {R : Type*} [CommRing R] {r : ℕ} (i j : Fin r) (_hij : i ≠ j) (c : R) :
    Matrix (Fin r) (Fin r) R :=
  Matrix.of fun a b => (if a = b then 1 else 0) + (if a = i ∧ b = j then c else 0)

private lemma hasInvMatrix_addCol {R : Type*} [CommRing R] {r : ℕ} (i j : Fin r) (hij : i ≠ j) (c : R) :
    HasInvMatrix (addColMatrix i j hij c) := by
  have hmul : ∀ c₁ c₂ : R, addColMatrix i j hij c₁ * addColMatrix i j hij c₂ =
      addColMatrix i j hij (c₁ + c₂) := by
    intro c₁ c₂
    ext a b
    simp only [Matrix.mul_apply, addColMatrix, Matrix.of_apply]
    by_cases ha : a = i
    · subst a
      rw [Finset.sum_eq_add i j hij]
      · by_cases hb : b = j
        · subst b; simp [hij, hij.symm]; ring
        · simp [hij, hij.symm, hb, Ne.symm hb]
      · rintro x _ ⟨hxi, hxj⟩; simp [hxi, Ne.symm hxi, hxj, Ne.symm hxj]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single a]
      · simp [ha]
      · intro x _ hxa; simp [ha, Ne.symm hxa]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hzero : addColMatrix i j hij (0 : R) = 1 := by
    ext a b; simp [addColMatrix, Matrix.one_apply]
  refine ⟨addColMatrix i j hij (-c), ?_, ?_⟩
  · rw [hmul, add_neg_cancel, hzero]
  · rw [hmul, neg_add_cancel, hzero]

private lemma vecMul_addCol {R : Type*} [CommRing R] {r : ℕ} (v : Fin r → R)
    (i j : Fin r) (hij : i ≠ j) (c : R) (k : Fin r) :
    Matrix.vecMul v (addColMatrix i j hij c) k =
      if k = j then v j + v i * c else v k := by
  simp only [Matrix.vecMul, dotProduct, addColMatrix, Matrix.of_apply, mul_add, Finset.sum_add_distrib]
  have h1 : ∑ x : Fin r, v x * (if x = k then (1 : R) else 0) = v k := by
    simp [mul_ite]
  have h2 : ∑ x : Fin r, v x * (if x = i ∧ k = j then c else 0) = if k = j then v i * c else 0 := by
    by_cases hkj : k = j
    · subst k; simp
    · simp [hkj]
  rw [h1, h2]
  split_ifs with h <;> simp [h]

private def swapColMatrix {R : Type*} [CommRing R] {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j => if σ i = j then 1 else 0

private lemma hasInvMatrix_swapCol {R : Type*} [CommRing R] {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    HasInvMatrix (swapColMatrix (R := R) σ) := by
  refine ⟨swapColMatrix σ.symm, ?_, ?_⟩
  · ext a b
    simp only [Matrix.mul_apply, swapColMatrix, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one,
      mul_zero, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (σ a)]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  · ext a b
    simp only [Matrix.mul_apply, swapColMatrix, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one,
      mul_zero, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (σ.symm a)]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma vecMul_swapCol {R : Type*} [CommRing R] {r : ℕ} (v : Fin r → R)
    (σ : Equiv.Perm (Fin r)) (k : Fin r) :
    Matrix.vecMul v (swapColMatrix σ) k = v (σ.symm k) := by
  simp only [Matrix.vecMul, dotProduct, swapColMatrix, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (σ.symm k)]
  · simp
  · intro x _ hx; rw [if_neg]; intro h; exact hx (by rw [← h, σ.symm_apply_apply])
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma scaleCol_hasInv {R : Type*} [CommRing R] {r : ℕ} (i : Fin r) (u : Rˣ) :
    HasInvMatrix (Matrix.diagonal (fun j : Fin r => if j = i then (u : R) else 1)) := by
  refine ⟨Matrix.diagonal (fun j : Fin r => if j = i then ((u⁻¹ : Rˣ) : R) else 1), ?_, ?_⟩
  · rw [Matrix.diagonal_mul_diagonal]
    have h : (fun j : Fin r => (if j = i then (u : R) else 1) * (if j = i then ((u⁻¹ : Rˣ) : R) else 1)) =
        fun _ => (1 : R) := by
      funext j; split_ifs <;> simp
    rw [h, Matrix.diagonal_one]
  · rw [Matrix.diagonal_mul_diagonal]
    have h : (fun j : Fin r => (if j = i then ((u⁻¹ : Rˣ) : R) else 1) * (if j = i then (u : R) else 1)) =
        fun _ => (1 : R) := by
      funext j; split_ifs <;> simp
    rw [h, Matrix.diagonal_one]

private lemma vecMul_scaleCol {R : Type*} [CommRing R] {r : ℕ} (v : Fin r → R) (i : Fin r) (u : R) (k : Fin r) :
    Matrix.vecMul v (Matrix.diagonal (fun j : Fin r => if j = i then u else 1)) k =
      if k = i then v i * u else v k := by
  simp only [Matrix.vecMul_diagonal]
  split_ifs with h <;> simp [h]

-- Eliminate cols 1..r-1 modulo 1 at col 0
private lemma isCompletable_of_unit_head {R : Type*} [CommRing R] {r : ℕ} (v : Fin (r + 1) → R)
    (hu : IsUnit (v 0)) : IsCompletable v := by
  obtain ⟨u, hu'⟩ := hu
  let D : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
    Matrix.diagonal (fun j => if j = 0 then ((u⁻¹ : Rˣ) : R) else 1)
  have hD : HasInvMatrix D := scaleCol_hasInv 0 u⁻¹
  have hvD : Matrix.vecMul v D 0 = 1 := by
    rw [vecMul_scaleCol, if_pos rfl, ← hu']; simp
  -- Eliminate j ≠ 0 using col 0
  let E : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
    Matrix.of fun a b => if a = b then 1 else if a = 0 then -(Matrix.vecMul v D b) else 0
  have hE : HasInvMatrix E := by
    refine ⟨Matrix.of fun a b => if a = b then 1 else if a = 0 then Matrix.vecMul v D b else 0, ?_, ?_⟩
    · ext a b
      simp only [Matrix.mul_apply, E, Matrix.of_apply, Matrix.one_apply]
      by_cases ha : a = 0
      · subst ha
        by_cases hb : 0 = b
        · subst hb
          rw [Finset.sum_eq_single (0 : Fin (r + 1))]
          · simp
          · intro x _ hx; simp [hx, Ne.symm hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_add (0 : Fin (r + 1)) b hb]
          · simp [hb]
          · rintro x _ ⟨hx0, hxb⟩; simp [hx0, Ne.symm hx0, hxb]
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single a]
        · simp [ha]
        · intro x _ hxa; simp [Ne.symm hxa, ha]
        · intro h; exact absurd (Finset.mem_univ _) h
    · ext a b
      simp only [Matrix.mul_apply, E, Matrix.of_apply, Matrix.one_apply]
      by_cases ha : a = 0
      · subst ha
        by_cases hb : 0 = b
        · subst hb
          rw [Finset.sum_eq_single (0 : Fin (r + 1))]
          · simp
          · intro x _ hx; simp [hx, Ne.symm hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_add (0 : Fin (r + 1)) b hb]
          · simp [hb]
          · rintro x _ ⟨hx0, hxb⟩; simp [hx0, Ne.symm hx0, hxb]
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single a]
        · simp [ha]
        · intro x _ hxa; simp [Ne.symm hxa, ha]
        · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨D * E, hasInvMatrix_mul hD hE, ?_⟩
  rw [← Matrix.vecMul_vecMul]
  ext k
  simp only [Matrix.vecMul, dotProduct, E, Matrix.of_apply]
  by_cases hk : k = 0
  · subst hk
    rw [Finset.sum_eq_single (0 : Fin (r + 1))]
    · simp only [ite_true, mul_one]; exact hvD
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_add (0 : Fin (r + 1)) k (Ne.symm hk)]
    · simp only [Ne.symm hk, ite_false, ite_true, mul_one, mul_neg]
      have h0 : ∑ x : Fin (r + 1), v x * D x 0 = 1 := hvD
      have hk' : k.val ≠ 0 := fun h => hk (Fin.ext h)
      rw [if_neg hk', h0]; ring
    · rintro x _ ⟨hx0, hxk⟩; simp [hx0, hxk]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h

-- Pair Euclidean reduction lifted from k[X] to R[X]
private lemma pair_euclid_lift {R : Type} [CommRing R] [IsLocalRing R]
    (a b : Polynomial R) :
    ∃ M : Matrix (Fin 2) (Fin 2) (Polynomial R), HasInvMatrix M ∧
      Polynomial.map (IsLocalRing.residue R) (Matrix.vecMul ![a, b] M 1) = 0 := by
  classical
  let π := Polynomial.mapRingHom (IsLocalRing.residue R)
  have hπ_surj : Function.Surjective π :=
    Polynomial.map_surjective _ (Ideal.Quotient.mk_surjective)
  -- Strong induction on natDegree of π b (plus 1 when π b ≠ 0, 0 when π b = 0)
  let measure : Polynomial R → ℕ := fun p => if π p = 0 then 0 else (π p).natDegree + 1
  suffices h : ∀ m : ℕ, ∀ a b : Polynomial R, measure b ≤ m →
      ∃ M : Matrix (Fin 2) (Fin 2) (Polynomial R), HasInvMatrix M ∧ π (Matrix.vecMul ![a, b] M 1) = 0 by
    exact h (measure b) a b le_rfl
  intro m
  induction m with
  | zero =>
    intro a b hm
    have hb0 : π b = 0 := by
      by_contra hne
      simp [measure, hne] at hm
    exact ⟨1, hasInvMatrix_one 2, by simpa using hb0⟩
  | succ m ih =>
    intro a b hm
    by_cases hb0 : π b = 0
    · exact ⟨1, hasInvMatrix_one 2, by simpa using hb0⟩
    · by_cases ha0 : π a = 0
      · -- Swap columns 0 and 1!
        let S := swapColMatrix (R := Polynomial R) (Equiv.swap (0 : Fin 2) 1)
        exact ⟨S, hasInvMatrix_swapCol _, by
          rw [vecMul_swapCol]; simpa using ha0⟩
      · -- Divide π a by π b in k[X]
        let qk := π a / π b
        obtain ⟨q, hq⟩ := hπ_surj qk
        -- Step 1: col 0 := col 0 - q * col 1, then swap cols 0 and 1
        let E1 := addColMatrix (1 : Fin 2) (0 : Fin 2) (by decide) (-q)
        let S := swapColMatrix (R := Polynomial R) (Equiv.swap (0 : Fin 2) 1)
        let a' := b
        let b' := a - q * b
        have hstep : Matrix.vecMul ![a, b] (E1 * S) = ![a', b'] := by
          rw [← Matrix.vecMul_vecMul]
          ext i; fin_cases i
          · simp [S, E1, vecMul_swapCol, vecMul_addCol, a']
          · simp [S, E1, vecMul_swapCol, vecMul_addCol, b']; ring
        have hπb' : π b' = π a % π b := by
          simp only [b', map_sub, map_mul, hq, qk]
          rw [mul_comm (π a / π b)]
          exact (EuclideanDomain.mod_eq_sub_mul_div (π a) (π b)).symm
        have hmeas : measure b' ≤ m := by
          by_cases h0 : π b' = 0
          · simp [measure, h0]
          · have hlt : (π b').natDegree < (π b).natDegree := by
              rw [hπb']
              exact Polynomial.natDegree_mod_lt (π a) (by
                intro hd
                have hunit : IsUnit (π b) := by
                  rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hb0, hd]
                  rfl
                have hmod0 : π a % π b = 0 := EuclideanDomain.mod_eq_zero.mpr (hunit.dvd)
                exact h0 (hπb'.trans hmod0))
            have hmb : (π b).natDegree + 1 ≤ m + 1 := by simpa [measure, hb0] using hm
            simp only [measure, h0, ite_false]
            omega
        obtain ⟨M2, hM2, hzero⟩ := ih a' b' hmeas
        refine ⟨(E1 * S) * M2, hasInvMatrix_mul (hasInvMatrix_mul (hasInvMatrix_addCol _ _ _ _) (hasInvMatrix_swapCol _)) hM2, ?_⟩
        rw [← Matrix.vecMul_vecMul, hstep]
        exact hzero

-- Lift a 2x2 matrix acting on indices i ≠ j into Fin r
private def embed2 {R : Type*} [CommRing R] {r : ℕ} (i j : Fin r) (_hij : i ≠ j)
    (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun a b =>
    if a = i then (if b = i then M 0 0 else if b = j then M 0 1 else 0)
    else if a = j then (if b = i then M 1 0 else if b = j then M 1 1 else 0)
    else if a = b then 1 else 0

private lemma embed2_mul {R : Type*} [CommRing R] {r : ℕ} (i j : Fin r) (hij : i ≠ j)
    (M N : Matrix (Fin 2) (Fin 2) R) :
    embed2 i j hij M * embed2 i j hij N = embed2 i j hij (M * N) := by
  ext a b
  simp only [Matrix.mul_apply, embed2, Matrix.of_apply, Fin.sum_univ_two]
  by_cases ha : a = i
  · subst a
    rw [Finset.sum_eq_add i j hij]
    · by_cases hb : b = i
      · subst b; simp [hij, hij.symm]
      · by_cases hbj : b = j
        · subst b; simp [hij, hij.symm]
        · simp [hij, hij.symm, hb, hbj]
    · rintro x _ ⟨hxi, hxj⟩; simp [hxi, hxj]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases haj : a = j
    · subst a
      rw [Finset.sum_eq_add i j hij]
      · by_cases hb : b = i
        · subst b; simp [hij.symm]
        · by_cases hbj : b = j
          · subst b; simp [hij.symm]
          · simp [hij.symm, hb, hbj]
      · rintro x _ ⟨hxi, hxj⟩; simp [hxi, hxj]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single a]
      · by_cases hb : b = i
        · subst b; simp [ha, haj]
        · by_cases hbj : b = j
          · subst b; simp [ha, haj]
          · simp [ha, haj]
      · intro x _ hxa; simp [ha, haj, Ne.symm hxa]
      · intro h; exact absurd (Finset.mem_univ _) h

private lemma embed2_one {R : Type*} [CommRing R] {r : ℕ} (i j : Fin r) (hij : i ≠ j) :
    embed2 i j hij (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext a b
  simp only [embed2, Matrix.of_apply, Matrix.one_apply]
  by_cases ha : a = i
  · subst a; by_cases hb : b = i <;> by_cases hbj : b = j <;> simp_all [hij.symm, Ne.symm]
  · by_cases haj : a = j
    · subst a; by_cases hb : b = i <;> by_cases hbj : b = j <;> simp_all [hij.symm, Ne.symm]
    · simp [ha, haj]

private lemma hasInvMatrix_embed2 {R : Type*} [CommRing R] {r : ℕ} (i j : Fin r) (hij : i ≠ j)
    {M : Matrix (Fin 2) (Fin 2) R} (hM : HasInvMatrix M) :
    HasInvMatrix (embed2 i j hij M) := by
  obtain ⟨N, h1, h2⟩ := hM
  exact ⟨embed2 i j hij N, by rw [embed2_mul, h1, embed2_one], by rw [embed2_mul, h2, embed2_one]⟩

private lemma vecMul_embed2 {R : Type*} [CommRing R] {r : ℕ} (v : Fin r → R)
    (i j : Fin r) (hij : i ≠ j) (M : Matrix (Fin 2) (Fin 2) R) (k : Fin r) :
    Matrix.vecMul v (embed2 i j hij M) k =
      if k = i then Matrix.vecMul ![v i, v j] M 0
      else if k = j then Matrix.vecMul ![v i, v j] M 1
      else v k := by
  simp only [Matrix.vecMul, dotProduct, embed2, Matrix.of_apply, Fin.sum_univ_two]
  by_cases hki : k = i
  · subst k
    rw [Finset.sum_eq_add i j hij]
    · simp [hij.symm]
    · rintro x _ ⟨hxi, hxj⟩; simp [hxi, hxj]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases hkj : k = j
    · subst k
      rw [Finset.sum_eq_add i j hij]
      · simp [hij.symm]
      · rintro x _ ⟨hxi, hxj⟩; simp [hxi, hxj]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single k]
      · simp [hki, hkj]
      · intro x _ hxk
        by_cases hxi : x = i
        · subst x; simp [hki, hkj]
        · by_cases hxj : x = j
          · subst x; simp [hki, hkj]
          · simp [hxi, hxj, hxk]
      · intro h; exact absurd (Finset.mem_univ _) h

-- Suslin's Local Unimodular Row Lemma
private lemma local_unimodular_monic {R : Type} [CommRing R] [IsLocalRing R]
    {r : ℕ} (v : Fin r → Polynomial R) (hv : IsUnimodular v)
    (hr : 0 < r) (hmon : (v ⟨0, hr⟩).Monic) :
    IsCompletable v := by
  classical
  cases r with
  | zero => omega
  | succ r' =>
    cases r' with
    | zero =>
      obtain ⟨w, hw⟩ := hv
      have hu : IsUnit (v 0) := isUnit_iff_exists_inv.mpr ⟨w 0, by simpa using hw⟩
      exact isCompletable_of_unit_head v hu
    | succ r'' =>
      let π := Polynomial.mapRingHom (IsLocalRing.residue R)
      -- Eliminate cols 2, ..., r''+1 modulo maximalIdeal using col 1 (leaving col 0 untouched!)
      have helim : ∀ k : ℕ, k ≤ r'' →
          ∃ M : Matrix (Fin (r'' + 2)) (Fin (r'' + 2)) (Polynomial R), HasInvMatrix M ∧
            Matrix.vecMul v M 0 = v 0 ∧
            ∀ j : Fin (r'' + 2), 2 ≤ j.val → j.val < k + 2 → π (Matrix.vecMul v M j) = 0 := by
        intro k
        induction k with
        | zero =>
          intro _
          exact ⟨1, hasInvMatrix_one _, by simp, fun j hj1 hj2 => by omega⟩
        | succ k ih =>
          intro hk
          obtain ⟨M1, hM1, h0, hzeros⟩ := ih (by omega)
          let v1 := Matrix.vecMul v M1
          let j0 : Fin (r'' + 2) := ⟨k + 2, by omega⟩
          have h1j0 : (1 : Fin (r'' + 2)) ≠ j0 := by intro h; have := congrArg Fin.val h; simp [j0] at this
          obtain ⟨P, hP, hP0⟩ := pair_euclid_lift (v1 1) (v1 j0)
          let M2 := embed2 (1 : Fin (r'' + 2)) j0 h1j0 P
          refine ⟨M1 * M2, hasInvMatrix_mul hM1 (hasInvMatrix_embed2 _ _ _ hP), ?_, ?_⟩
          · rw [← Matrix.vecMul_vecMul]
            change Matrix.vecMul v1 M2 0 = v 0
            rw [vecMul_embed2, if_neg Fin.zero_ne_one, if_neg (by intro h; have := congrArg Fin.val h; simp [j0] at this)]
            exact h0
          · intro j hj1 hj2
            rw [← Matrix.vecMul_vecMul]
            change π (Matrix.vecMul v1 M2 j) = 0
            rw [vecMul_embed2]
            have hj_ne1 : j ≠ 1 := by intro h; subst h; simp at hj1
            rw [if_neg hj_ne1]
            by_cases hjj0 : j = j0
            · subst hjj0; rw [if_pos rfl]; exact hP0
            · rw [if_neg hjj0]
              have hjlt : j.val < k + 2 := by
                have : j.val ≠ k + 2 := fun h => hjj0 (Fin.ext h)
                omega
              exact hzeros j hj1 hjlt
      obtain ⟨M, hM, hM0, hMzeros⟩ := helim r'' le_rfl
      apply isCompletable_of_vecMul hM
      let w := Matrix.vecMul v M
      have hw_uni : IsUnimodular w := isUnimodular_vecMul hv hM
      have hw0_mon : (w 0).Monic := by
        change (Matrix.vecMul v M 0).Monic
        rw [hM0]; exact hmon
      -- Show 1 ∈ Ideal.span {w 0, w 1} using Nakayama on B = R[X] / (w 0, w 1)
      have h1_mem : (1 : Polynomial R) ∈ Ideal.span ({w 0, w 1} : Set (Polynomial R)) := by
        let I := Ideal.span ({w 0, w 1} : Set (Polynomial R))
        let B := Polynomial R ⧸ I
        -- B is f.g. as an R-module because w 0 is monic
        have hsmul_B : ∀ (c : R) (y : B), Ideal.Quotient.mk I (Polynomial.C c) * y = c • y := by
          intro c y
          obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
          rw [← map_mul, ← Polynomial.smul_eq_C_mul]
          rfl
        have hB_fg : Module.Finite R B := by
          rw [Module.finite_def]
          let S : Finset B := (Finset.range (w 0).natDegree).image
            (fun i => Ideal.Quotient.mk I (Polynomial.X ^ i))
          refine ⟨S, ?_⟩
          rw [eq_top_iff]
          rintro x _
          obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
          let q := p %ₘ (w 0)
          have hmod_eq : Ideal.Quotient.mk I p = Ideal.Quotient.mk I q := by
            rw [Ideal.Quotient.eq]
            have hdiv := Polynomial.modByMonic_add_div p (w 0)
            have hsub : p - q = w 0 * (p /ₘ w 0) := by
              calc p - q = (q + w 0 * (p /ₘ w 0)) - q := by rw [hdiv]
                _ = w 0 * (p /ₘ w 0) := by ring
            rw [hsub]
            exact Ideal.mul_mem_right _ I (Ideal.subset_span (by simp))
          rw [hmod_eq]
          by_cases hq0 : q = 0
          · rw [hq0, map_zero]; exact zero_mem _
          · have hdeg : q.natDegree < (w 0).natDegree := by
              by_cases hw0_deg : (w 0).natDegree = 0
              · have h1 : w 0 = 1 := Polynomial.eq_one_of_monic_natDegree_zero hw0_mon hw0_deg
                simp [q, h1] at hq0
              · exact Polynomial.natDegree_modByMonic_lt p hw0_mon
                  (fun h1 => hw0_deg (by rw [h1, Polynomial.natDegree_one]))
            rw [Polynomial.as_sum_range_C_mul_X_pow q, map_sum]
            refine Submodule.sum_mem _ fun i hi => ?_
            have hi' : i < (w 0).natDegree := lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.lt_iff_add_one_le.mp hdeg)
            rw [map_mul, hsmul_B]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi', rfl⟩))
        -- Show 1 ∈ (maximalIdeal R) • ⊤ in B
        obtain ⟨u, hu⟩ := hw_uni
        have hπ_sum : π (w 0) * π (u 0) + π (w 1) * π (u 1) = 1 := by
          have h1 := congrArg π hu
          rw [map_sum, map_one] at h1
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h1
          have hrest : ∑ x : Fin r'', π (w x.succ.succ * u x.succ.succ) = 0 := by
            refine Finset.sum_eq_zero fun x _ => ?_
            rw [map_mul, hMzeros x.succ.succ (by simp) (by omega), zero_mul]
          rw [hrest, add_zero, map_mul, map_mul] at h1
          exact h1
        let m : Polynomial R := 1 - (w 0 * u 0 + w 1 * u 1)
        have hm_zero : π m = 0 := by
          simp only [m, map_sub, map_one, map_add, map_mul, hπ_sum, sub_self]
        have hm_coeff : ∀ i : ℕ, m.coeff i ∈ IsLocalRing.maximalIdeal R := by
          intro i
          have hci : IsLocalRing.residue R (m.coeff i) = 0 := by
            have := congrArg (fun p => p.coeff i) hm_zero
            simpa [π] using this
          exact Ideal.Quotient.eq_zero_iff_mem.mp hci
        have hm_in_smul : Ideal.Quotient.mk I m ∈ (IsLocalRing.maximalIdeal R) • (⊤ : Submodule R B) := by
          rw [Polynomial.as_sum_range_C_mul_X_pow m, map_sum]
          refine Submodule.sum_mem _ fun i _ => ?_
          rw [map_mul, hsmul_B]
          exact Submodule.smul_mem_smul (hm_coeff i) trivial
        have h1_eq_m : Ideal.Quotient.mk I (1 : Polynomial R) = Ideal.Quotient.mk I m := by
          rw [Ideal.Quotient.eq]
          have hsub : (1 : Polynomial R) - m = w 0 * u 0 + w 1 * u 1 := by dsimp [m]; ring
          rw [hsub]
          exact add_mem (Ideal.mul_mem_right _ I (Ideal.subset_span (by simp)))
            (Ideal.mul_mem_right _ I (Ideal.subset_span (by simp)))
        have htop_le : (⊤ : Submodule R B) ≤ (IsLocalRing.maximalIdeal R) • (⊤ : Submodule R B) := by
          rintro x _
          obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
          have h1 : Ideal.Quotient.mk I p = Ideal.Quotient.mk I (1 : Polynomial R) * Ideal.Quotient.mk I p := by
            rw [map_one, one_mul]
          rw [h1, h1_eq_m]
          -- Multiply hm_in_smul on the right by mk I p
          have hmul_mem : ∀ y ∈ (IsLocalRing.maximalIdeal R) • (⊤ : Submodule R B),
              y * Ideal.Quotient.mk I p ∈ (IsLocalRing.maximalIdeal R) • (⊤ : Submodule R B) := by
            intro y hy
            refine Submodule.smul_induction_on hy ?_ ?_
            · intro a ha b _
              rw [← hsmul_B, mul_assoc, hsmul_B]
              exact Submodule.smul_mem_smul ha trivial
            · intro y₁ y₂ h₁ h₂
              rw [add_mul]
              exact add_mem h₁ h₂
          exact hmul_mem _ hm_in_smul
        obtain ⟨c, hc1, hc0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
          (IsLocalRing.maximalIdeal R) (⊤ : Submodule R B) Module.Finite.fg_top htop_le
        have hc_unit : IsUnit c := by
          rw [← IsLocalRing.notMem_maximalIdeal]
          intro hcm
          have h1m : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
            have := sub_mem hcm hc1
            simpa using this
          exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
        have hB0 : (1 : B) = 0 := by
          have h := hc0 1 trivial
          obtain ⟨u, rfl⟩ := hc_unit
          have h' := congrArg (fun x : B => ((u⁻¹ : Rˣ) : R) • x) h
          simpa [smul_smul] using h'
        exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hB0)
      rw [Ideal.mem_span_pair] at h1_mem
      obtain ⟨a, b, hab⟩ := h1_mem
      -- Apply SL_2 matrix ![![a, -(w 1)], ![b, w 0]] to cols 0 and 1!
      let P2 : Matrix (Fin 2) (Fin 2) (Polynomial R) := ![![a, -(w 1)], ![b, w 0]]
      let Q2 : Matrix (Fin 2) (Fin 2) (Polynomial R) := ![![w 0, w 1], ![-b, a]]
      have hP2 : HasInvMatrix P2 := by
        refine ⟨Q2, ?_, ?_⟩
        · apply Matrix.ext; intro i j
          rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
          fin_cases i <;> fin_cases j <;> simp [P2, Q2]
          · linear_combination hab
          · ring
          · ring
          · linear_combination hab
        · apply Matrix.ext; intro i j
          rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
          fin_cases i <;> fin_cases j <;> simp [P2, Q2]
          · linear_combination hab
          · ring
          · ring
          · linear_combination hab
      let M2 := embed2 (0 : Fin (r'' + 2)) (1 : Fin (r'' + 2)) Fin.zero_ne_one P2
      apply isCompletable_of_vecMul (hasInvMatrix_embed2 (0 : Fin (r'' + 2)) (1 : Fin (r'' + 2)) Fin.zero_ne_one hP2)
      apply isCompletable_of_unit_head
      rw [vecMul_embed2, if_pos rfl]
      have h0 : Matrix.vecMul ![w 0, w 1] P2 0 = 1 := by
        simp only [Matrix.vecMul, dotProduct, P2, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons]
        linear_combination hab
      rw [h0]
      exact isUnit_one

-- 4c. Vaserstein-Quillen Patching over an integral domain A
private noncomputable def shiftPoly {A : Type*} [CommRing A] (a : A) :
    Polynomial A →+* Polynomial (Polynomial A) :=
  Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C)
    (Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C a) * Polynomial.X)

private lemma shiftPoly_zero {A : Type*} [CommRing A] (p : Polynomial A) :
    shiftPoly (0 : A) p = Polynomial.C p := by
  have h : shiftPoly (0 : A) = Polynomial.C := by
    apply Polynomial.ringHom_ext
    · intro c; simp [shiftPoly]
    · simp [shiftPoly]
  exact RingHom.congr_fun h p

private noncomputable def evalXY {A : Type*} [CommRing A] (pX pY : Polynomial (Polynomial A)) :
    Polynomial (Polynomial A) →+* Polynomial (Polynomial A) :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C) pX) pY

private lemma evalXY_shift {A : Type*} [CommRing A] (a b : A) (p : Polynomial A) :
    evalXY (Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C a) * Polynomial.X) Polynomial.X (shiftPoly b p) =
      shiftPoly (a + b) p := by
  have h : (evalXY (Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C a) * Polynomial.X) Polynomial.X).comp
      (shiftPoly b) = shiftPoly (a + b) := by
    apply Polynomial.ringHom_ext
    · intro c; simp [evalXY, shiftPoly]
    · simp [evalXY, shiftPoly, add_mul, add_assoc]
  exact RingHom.congr_fun h p

private lemma evalXY_scaleY {A : Type*} [CommRing A] (b a : A) (p : Polynomial A) :
    evalXY (Polynomial.C Polynomial.X) (Polynomial.C (Polynomial.C b) * Polynomial.X) (shiftPoly a p) =
      shiftPoly (b * a) p := by
  have h : (evalXY (Polynomial.C Polynomial.X) (Polynomial.C (Polynomial.C b) * Polynomial.X)).comp
      (shiftPoly a) = shiftPoly (b * a) := by
    apply Polynomial.ringHom_ext
    · intro c; simp [evalXY, shiftPoly]
    · simp [evalXY, shiftPoly]; ring
  exact RingHom.congr_fun h p

private lemma evalXY_C_scaleY {A : Type*} [CommRing A] (b : A) (p : Polynomial A) :
    evalXY (Polynomial.C Polynomial.X) (Polynomial.C (Polynomial.C b) * Polynomial.X) (Polynomial.C p) =
      Polynomial.C p := by
  have h : (evalXY (Polynomial.C Polynomial.X) (Polynomial.C (Polynomial.C b) * Polynomial.X)).comp
      Polynomial.C = Polynomial.C := by
    apply Polynomial.ringHom_ext
    · intro c; simp [evalXY]
    · simp [evalXY]
  exact RingHom.congr_fun h p

private lemma evalXY_C_shiftX {A : Type*} [CommRing A] (a : A) (p : Polynomial A) :
    evalXY (Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C a) * Polynomial.X) Polynomial.X (Polynomial.C p) =
      shiftPoly a p := by
  have h : (evalXY (Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C a) * Polynomial.X) Polynomial.X).comp
      Polynomial.C = shiftPoly a := by
    apply Polynomial.ringHom_ext
    · intro c; simp [evalXY, shiftPoly]
    · simp [evalXY, shiftPoly]
  exact RingHom.congr_fun h p

private lemma lift_poly_matrix {A B : Type} [CommRing A] [CommRing B] (ι : A →+* B)
    {r : ℕ} (D : ℕ) (s : A) (Mloc : Matrix (Fin r) (Fin r) (Polynomial (Polynomial B)))
    (hD : ∀ i j, (Mloc i j).natDegree ≤ D)
    (h0 : ∀ i j, (Mloc i j).coeff 0 = (1 : Matrix (Fin r) (Fin r) (Polynomial B)) i j)
    (hcl : ∀ i j (k : Fin (D + 1)), ∃ q : Polynomial A,
      Polynomial.mapRingHom ι q = Polynomial.C (ι s) * (Mloc i j).coeff k.val) :
    ∃ M : Matrix (Fin r) (Fin r) (Polynomial (Polynomial A)),
      M.map (Polynomial.mapRingHom (Polynomial.mapRingHom ι)) =
        Mloc.map (evalXY (Polynomial.C Polynomial.X) (Polynomial.C (Polynomial.C (ι s)) * Polynomial.X)) := by
  let ιX : Polynomial A →+* Polynomial B := Polynomial.mapRingHom ι
  choose qMat hqMat using hcl
  refine ⟨Matrix.of fun i j =>
    (if i = j then 1 else 0) +
    ∑ k ∈ (Finset.univ : Finset (Fin (D + 1))).filter (fun k => 1 ≤ k.val),
      Polynomial.C (Polynomial.C (s ^ (k.val - 1)) * qMat i j k) * Polynomial.X ^ k.val, ?_⟩
  apply Matrix.ext; intro i j
  apply Polynomial.ext; intro k
  simp only [Matrix.map_apply, Matrix.of_apply]
  change (Polynomial.map ιX _).coeff k = _
  rw [Polynomial.coeff_map, Polynomial.coeff_add]
  have heval_coeff : ∀ (P : Polynomial (Polynomial B)) (n : ℕ),
      (evalXY (Polynomial.C Polynomial.X) (Polynomial.C (Polynomial.C (ι s)) * Polynomial.X) P).coeff n =
      Polynomial.C (ι s ^ n) * P.coeff n := by
    intro P n
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
    rw [map_sum, Polynomial.finsetSum_coeff]
    have hterm : ∀ m, (evalXY (Polynomial.C Polynomial.X) (Polynomial.C (Polynomial.C (ι s)) * Polynomial.X)
        (Polynomial.C (P.coeff m) * Polynomial.X ^ m)).coeff n =
        if m = n then Polynomial.C (ι s ^ n) * P.coeff n else 0 := by
      intro m
      rw [map_mul, evalXY_C_scaleY, map_pow]
      have hX : evalXY (Polynomial.C Polynomial.X) (Polynomial.C (Polynomial.C (ι s)) * Polynomial.X) Polynomial.X =
          Polynomial.C (Polynomial.C (ι s)) * Polynomial.X := by simp [evalXY]
      rw [hX, mul_pow, ← map_pow, ← map_pow, ← mul_assoc, ← Polynomial.C_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases h : m = n
      · subst h; rw [if_pos rfl, if_pos rfl, mul_one, mul_comm]
      · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
    simp_rw [hterm]
    by_cases hn : n < P.natDegree + 1
    · rw [Finset.sum_eq_single n]
      · simp
      · intro m _ hmn; simp [hmn]
      · intro h; exact absurd (Finset.mem_range.mpr hn) h
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      · intro m hm; have := Finset.mem_range.mp hm; simp [show m ≠ n by omega]
  rw [heval_coeff]
  cases k with
  | zero =>
    simp only [pow_zero, map_one, one_mul, h0 i j, Matrix.one_apply, Polynomial.finsetSum_coeff]
    have hsum0 : ∑ x ∈ Finset.univ.filter (fun x : Fin (D + 1) => 1 ≤ x.val),
        (Polynomial.C (Polynomial.C (s ^ (x.val - 1)) * qMat i j x) * Polynomial.X ^ x.val).coeff 0 = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx1 : 1 ≤ x.val := (Finset.mem_filter.mp hx).2
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
    rw [hsum0, add_zero]
    split_ifs <;> simp
  | succ k' =>
    have hfirst : ((if i = j then (1 : Polynomial (Polynomial A)) else 0)).coeff (k' + 1) = 0 := by
      split_ifs <;> simp [Polynomial.coeff_one]
    rw [hfirst, zero_add, Polynomial.finsetSum_coeff]
    by_cases hk : k' + 1 ≤ D
    · let kf : Fin (D + 1) := ⟨k' + 1, by omega⟩
      rw [Finset.sum_eq_single kf]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
        have hksub : kf.val - 1 = k' := by simp [kf]
        rw [hksub, map_mul, show ιX (Polynomial.C (s ^ k')) = Polynomial.C (ι s ^ k') by
          simp [ιX, map_pow]]
        rw [hqMat i j kf, ← mul_assoc, ← map_mul, pow_succ]
      · intro x _ hxk
        have hne : k' + 1 ≠ x.val := fun h => hxk (Fin.ext h.symm)
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne, mul_zero]
      · intro h; exfalso; apply h; simp [kf]
    · rw [Finset.sum_eq_zero]
      · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hD i j) (by omega)), mul_zero]
      · intro x _
        have hne : k' + 1 ≠ x.val := by omega
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne, mul_zero]

private lemma exists_matrix_natDegree_bound {R : Type} [Semiring R] {r : ℕ}
    (M N : Matrix (Fin r) (Fin r) (Polynomial R)) :
    ∃ D : ℕ, (∀ i j, (M i j).natDegree ≤ D) ∧ (∀ i j, (N i j).natDegree ≤ D) := by
  refine ⟨(∑ i : Fin r, ∑ j : Fin r, (M i j).natDegree) +
          (∑ i : Fin r, ∑ j : Fin r, (N i j).natDegree), ?_, ?_⟩
  · intro i j
    have h1 : (M i j).natDegree ≤ ∑ j' : Fin r, (M i j').natDegree :=
      Finset.single_le_sum (f := fun j' => (M i j').natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : (∑ j' : Fin r, (M i j').natDegree) ≤ ∑ i' : Fin r, ∑ j' : Fin r, (M i' j').natDegree :=
      Finset.single_le_sum (f := fun i' => ∑ j' : Fin r, (M i' j').natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  · intro i j
    have h1 : (N i j).natDegree ≤ ∑ j' : Fin r, (N i j').natDegree :=
      Finset.single_le_sum (f := fun j' => (N i j').natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : (∑ j' : Fin r, (N i j').natDegree) ≤ ∑ i' : Fin r, ∑ j' : Fin r, (N i' j').natDegree :=
      Finset.single_le_sum (f := fun i' => ∑ j' : Fin r, (N i' j').natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

set_option maxHeartbeats 800000 in
private lemma vaserstein_patching {A : Type} [CommRing A] [IsDomain A] {r : ℕ}
    (v : Fin r → Polynomial A)
    (hloc : ∀ (m : Ideal A) [m.IsMaximal],
      IsCompletable (fun i => Polynomial.map (algebraMap A (Localization.AtPrime m)) (v i))) :
    ∃ M : Matrix (Fin r) (Fin r) (Polynomial A), HasInvMatrix M ∧
      Matrix.vecMul v M = fun i => Polynomial.C ((v i).eval 0) := by
  -- Define the Vaserstein-Quillen ideal I ⊆ A
  let P (a : A) : Prop :=
    ∃ M : Matrix (Fin r) (Fin r) (Polynomial (Polynomial A)), HasInvMatrix M ∧
      Matrix.vecMul (fun i => shiftPoly a (v i)) M = fun i => Polynomial.C (v i)
  let I : Ideal A :=
    { carrier := { a : A | P a }
      zero_mem' := ⟨1, hasInvMatrix_one r, by ext i; simp [shiftPoly_zero]⟩
      add_mem' := by
        rintro a b ⟨M₁, hM₁, hv₁⟩ ⟨M₂, hM₂, hv₂⟩
        let φ := evalXY (Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C a) * Polynomial.X) Polynomial.X
        have hv₂' := congrArg (fun u i => φ (u i)) hv₂
        rw [← vecMul_map φ] at hv₂'
        have hsh : (fun i => φ (shiftPoly b (v i))) = fun i => shiftPoly (a + b) (v i) :=
          funext fun i => evalXY_shift a b (v i)
        have hC : (fun i => φ (Polynomial.C (v i))) = fun i => shiftPoly a (v i) :=
          funext fun i => evalXY_C_shiftX a (v i)
        rw [hsh, hC] at hv₂'
        refine ⟨M₂.map φ * M₁, hasInvMatrix_mul (hasInvMatrix_map φ hM₂) hM₁, ?_⟩
        rw [← Matrix.vecMul_vecMul, hv₂', hv₁]
      smul_mem' := by
        rintro b a ⟨M, hM, hv⟩
        let φ := evalXY (Polynomial.C Polynomial.X) (Polynomial.C (Polynomial.C b) * Polynomial.X)
        have hv' := congrArg (fun u i => φ (u i)) hv
        rw [← vecMul_map φ] at hv'
        have hsh : (fun i => φ (shiftPoly a (v i))) = fun i => shiftPoly (b * a) (v i) :=
          funext fun i => evalXY_scaleY b a (v i)
        have hC : (fun i => φ (Polynomial.C (v i))) = fun i => Polynomial.C (v i) :=
          funext fun i => evalXY_C_scaleY b (v i)
        rw [hsh, hC] at hv'
        exact ⟨M.map φ, hasInvMatrix_map φ hM, hv'⟩ }
  -- Show I = ⊤ by showing I ⊄ m for every maximal ideal m
  have hI_top : I = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hne
    let Am := Localization.AtPrime m
    let ι : A →+* Am := algebraMap A Am
    let ιX : Polynomial A →+* Polynomial Am := Polynomial.mapRingHom ι
    let ιXY : Polynomial (Polynomial A) →+* Polynomial (Polynomial Am) := Polynomial.mapRingHom ιX
    have hι_inj : Function.Injective ι :=
      IsLocalization.injective Am m.primeCompl_le_nonZeroDivisors
    have hιX_inj : Function.Injective ιX := Polynomial.map_injective ι hι_inj
    have hιXY_inj : Function.Injective ιXY := Polynomial.map_injective ιX hιX_inj
    obtain ⟨α, ⟨β, hαβ, hβα⟩, hvα⟩ := hloc m
    -- Form ψ(X, Y) = α(X + Y) * β(X) and ψ⁻¹(X, Y) = α(X) * β(X + Y) in Matrix (Fin r) (Fin r) Am[X][Y]
    let ψ : Matrix (Fin r) (Fin r) (Polynomial (Polynomial Am)) :=
      α.map (shiftPoly (1 : Am)) * β.map Polynomial.C
    let ψinv : Matrix (Fin r) (Fin r) (Polynomial (Polynomial Am)) :=
      α.map Polynomial.C * β.map (shiftPoly (1 : Am))
    have hψ_mul : ψ * ψinv = 1 := by
      calc ψ * ψinv
          = α.map (shiftPoly (1 : Am)) * (β.map Polynomial.C * α.map Polynomial.C) * β.map (shiftPoly (1 : Am)) := by
            simp [ψ, ψinv, Matrix.mul_assoc]
        _ = α.map (shiftPoly (1 : Am)) * 1 * β.map (shiftPoly (1 : Am)) := by
            rw [← Matrix.map_mul, hβα, Matrix.map_one _ (map_zero _) (map_one _)]
        _ = 1 := by
            rw [Matrix.mul_one, ← Matrix.map_mul, hαβ, Matrix.map_one _ (map_zero _) (map_one _)]
    have hψinv_mul : ψinv * ψ = 1 := by
      calc ψinv * ψ
          = α.map Polynomial.C * (β.map (shiftPoly (1 : Am)) * α.map (shiftPoly (1 : Am))) * β.map Polynomial.C := by
            simp [ψ, ψinv, Matrix.mul_assoc]
        _ = α.map Polynomial.C * 1 * β.map Polynomial.C := by
            rw [← Matrix.map_mul, hβα, Matrix.map_one _ (map_zero _) (map_one _)]
        _ = 1 := by
            rw [Matrix.mul_one, ← Matrix.map_mul, hαβ, Matrix.map_one _ (map_zero _) (map_one _)]
    have hψ_act : Matrix.vecMul (fun i => shiftPoly (1 : Am) (ιX (v i))) ψ =
        fun i => Polynomial.C (ιX (v i)) := by
      dsimp only [ψ]
      rw [← Matrix.vecMul_vecMul]
      have hvα' : Matrix.vecMul (fun i => ιX (v i)) α = fun i => if i.val = 0 then 1 else 0 := hvα
      have h1 : Matrix.vecMul (fun i => shiftPoly (1 : Am) (ιX (v i))) (α.map (shiftPoly (1 : Am))) =
          fun i => if i.val = 0 then (1 : Polynomial (Polynomial Am)) else 0 := by
        rw [vecMul_map (shiftPoly (1 : Am)), hvα']
        funext i; split_ifs with h <;> simp [h]
      rw [h1]
      have h2 : Matrix.vecMul (fun i : Fin r => if i.val = 0 then (1 : Polynomial Am) else 0) β =
          fun i => ιX (v i) := by
        rw [← hvα', Matrix.vecMul_vecMul, hαβ, Matrix.vecMul_one]
      have h3 := congrArg (fun u i => Polynomial.C (u i)) h2
      rw [← vecMul_map Polynomial.C] at h3
      have h4 : (fun i : Fin r => Polynomial.C (if i.val = 0 then (1 : Polynomial Am) else 0)) =
          fun i : Fin r => if i.val = 0 then (1 : Polynomial (Polynomial Am)) else 0 := by
        funext i; split_ifs with h <;> simp [h]
      rw [h4] at h3
      exact h3
    -- Constant term in Y of ψ and ψinv is 1!
    have hcoeff0_shift : ∀ p : Polynomial Am, (shiftPoly (1 : Am) p).coeff 0 = p := by
      intro p
      have h : (Polynomial.evalRingHom (0 : Polynomial Am)).comp (shiftPoly (1 : Am)) = RingHom.id _ := by
        apply Polynomial.ringHom_ext
        · intro c; simp [shiftPoly]
        · simp [shiftPoly]
      rw [Polynomial.coeff_zero_eq_eval_zero]
      exact RingHom.congr_fun h p
    have hψ0 : ∀ i j, (ψ i j).coeff 0 = (1 : Matrix (Fin r) (Fin r) (Polynomial Am)) i j := by
      intro i j
      have h : (ψ.map (Polynomial.evalRingHom (0 : Polynomial Am))) = 1 := by
        rw [Matrix.map_mul, Matrix.map_map, Matrix.map_map]
        have heq1 : (⇑(Polynomial.evalRingHom (0 : Polynomial Am)) ∘ ⇑(shiftPoly (1 : Am))) = id := by
          funext p
          have h1 : (Polynomial.evalRingHom (0 : Polynomial Am)).comp (shiftPoly (1 : Am)) = RingHom.id _ := by
            apply Polynomial.ringHom_ext <;> simp [shiftPoly]
          exact RingHom.congr_fun h1 p
        have heq2 : (⇑(Polynomial.evalRingHom (0 : Polynomial Am)) ∘ ⇑(Polynomial.C : Polynomial Am →+* Polynomial (Polynomial Am))) = id := by
          funext p; simp
        rw [heq1, heq2]
        simpa using hαβ
      have hij := congrFun (congrFun h i) j
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simpa using hij
    have hψinv0 : ∀ i j, (ψinv i j).coeff 0 = (1 : Matrix (Fin r) (Fin r) (Polynomial Am)) i j := by
      intro i j
      have h : (ψinv.map (Polynomial.evalRingHom (0 : Polynomial Am))) = 1 := by
        rw [Matrix.map_mul, Matrix.map_map, Matrix.map_map]
        have heq1 : (⇑(Polynomial.evalRingHom (0 : Polynomial Am)) ∘ ⇑(shiftPoly (1 : Am))) = id := by
          funext p
          have h1 : (Polynomial.evalRingHom (0 : Polynomial Am)).comp (shiftPoly (1 : Am)) = RingHom.id _ := by
            apply Polynomial.ringHom_ext <;> simp [shiftPoly]
          exact RingHom.congr_fun h1 p
        have heq2 : (⇑(Polynomial.evalRingHom (0 : Polynomial Am)) ∘ ⇑(Polynomial.C : Polynomial Am →+* Polynomial (Polynomial Am))) = id := by
          funext p; simp
        rw [heq1, heq2]
        simpa using hαβ
      have hij := congrFun (congrFun h i) j
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simpa using hij
    -- Clear denominators of all Y^k (k ≥ 1) coefficients of ψ and ψinv using a single s ∈ m.primeCompl!
    have hclear_poly : ∀ p : Polynomial Am, ∃ s : m.primeCompl, ∃ p' : Polynomial A,
        ιX p' = Polynomial.C (ι s.1) * p := by
      intro p
      have hcoeff : ∀ k : ℕ, ∃ s : m.primeCompl, ∃ a : A, ι a = ι s.1 * p.coeff k := by
        intro k
        obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj m.primeCompl (p.coeff k)
        exact ⟨s, a, by rw [mul_comm, hs]⟩
      choose sc ac hac using hcoeff
      let S : m.primeCompl := ∏ k ∈ Finset.range (p.natDegree + 1), sc k
      refine ⟨S, ∑ k ∈ Finset.range (p.natDegree + 1),
        Polynomial.C ((∏ j ∈ (Finset.range (p.natDegree + 1)).erase k, (sc j).1) * ac k) * Polynomial.X ^ k, ?_⟩
      ext k
      change (Polynomial.map ι _).coeff k = (Polynomial.C (ι S.1) * p).coeff k
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
      by_cases hk : k < p.natDegree + 1
      · rw [Finset.sum_eq_single k]
        · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one, map_mul, map_prod, hac k]
          have hS : ι S.1 = (∏ j ∈ (Finset.range (p.natDegree + 1)).erase k, ι (sc j).1) * ι (sc k).1 := by
            have : S.1 = (∏ j ∈ Finset.range (p.natDegree + 1), (sc j).1) := by
              simp [S, Submonoid.coe_finsetProd]
            rw [this, map_prod, Finset.prod_erase_mul _ _ (Finset.mem_range.mpr hk)]
          rw [hS, mul_assoc]
        · intro j _ hjk
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hjk.symm, mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr hk) h
      · rw [Finset.sum_eq_zero]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, map_zero]
        · intro j hj
          have hjne : j ≠ k := by have := Finset.mem_range.mp hj; omega
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hjne.symm, mul_zero]
    -- Collect common denominator s ∈ m.primeCompl over all entries and Y-degrees of ψ and ψinv
    obtain ⟨D, hψ_deg, hψinv_deg⟩ := exists_matrix_natDegree_bound ψ ψinv
    have hclear_pair : ∀ (idx : Fin r × Fin r × Fin (D + 1)),
        ∃ s : m.primeCompl, (∃ q : Polynomial A, ιX q = Polynomial.C (ι s.1) * (ψ idx.1 idx.2.1).coeff idx.2.2.val) ∧
                            (∃ q' : Polynomial A, ιX q' = Polynomial.C (ι s.1) * (ψinv idx.1 idx.2.1).coeff idx.2.2.val) := by
      intro ⟨i, j, k⟩
      obtain ⟨s1, q1, hq1⟩ := hclear_poly ((ψ i j).coeff k.val)
      obtain ⟨s2, q2, hq2⟩ := hclear_poly ((ψinv i j).coeff k.val)
      refine ⟨s1 * s2, ⟨Polynomial.C s2.1 * q1, ?_⟩, ⟨Polynomial.C s1.1 * q2, ?_⟩⟩
      · rw [map_mul, show ιX (Polynomial.C s2.1) = Polynomial.C (ι s2.1) by simp [ιX], hq1]
        change Polynomial.C (ι s2.1) * (Polynomial.C (ι s1.1) * (ψ i j).coeff k.val) =
          Polynomial.C (ι (s1.1 * s2.1)) * (ψ i j).coeff k.val
        rw [map_mul, map_mul]; ring
      · rw [map_mul, show ιX (Polynomial.C s1.1) = Polynomial.C (ι s1.1) by simp [ιX], hq2]
        change Polynomial.C (ι s1.1) * (Polynomial.C (ι s2.1) * (ψinv i j).coeff k.val) =
          Polynomial.C (ι (s1.1 * s2.1)) * (ψinv i j).coeff k.val
        rw [map_mul, map_mul]; ring
    choose sPair hqPair hqPair' using hclear_pair
    let s : m.primeCompl := ∏ idx : Fin r × Fin r × Fin (D + 1), sPair idx
    have hs_div : ∀ idx : Fin r × Fin r × Fin (D + 1), ∃ t : A, s.1 = t * (sPair idx).1 := by
      intro idx
      refine ⟨∏ j ∈ Finset.univ.erase idx, (sPair j).1, ?_⟩
      have : s.1 = ∏ j : Fin r × Fin r × Fin (D + 1), (sPair j).1 := by
        simp [s]
      rw [this, Finset.prod_erase_mul _ _ (Finset.mem_univ idx)]
    have hψ_cl : ∀ i j (k : Fin (D + 1)), ∃ q : Polynomial A, ιX q = Polynomial.C (ι s.1) * (ψ i j).coeff k.val := by
      intro i j k
      obtain ⟨t, ht⟩ := hs_div (i, j, k)
      obtain ⟨q, hq⟩ := hqPair (i, j, k)
      refine ⟨Polynomial.C t * q, ?_⟩
      rw [map_mul, show ιX (Polynomial.C t) = Polynomial.C (ι t) by simp [ιX], hq, ht, map_mul, map_mul, mul_assoc]
    have hψinv_cl : ∀ i j (k : Fin (D + 1)), ∃ q : Polynomial A, ιX q = Polynomial.C (ι s.1) * (ψinv i j).coeff k.val := by
      intro i j k
      obtain ⟨t, ht⟩ := hs_div (i, j, k)
      obtain ⟨q, hq⟩ := hqPair' (i, j, k)
      refine ⟨Polynomial.C t * q, ?_⟩
      rw [map_mul, show ιX (Polynomial.C t) = Polynomial.C (ι t) by simp [ιX], hq, ht, map_mul, map_mul, mul_assoc]
    obtain ⟨M, hM⟩ := lift_poly_matrix ι D s.1 ψ hψ_deg hψ0 hψ_cl
    obtain ⟨N, hN⟩ := lift_poly_matrix ι D s.1 ψinv hψinv_deg hψinv0 hψinv_cl
    let φs := evalXY (Polynomial.C Polynomial.X) (Polynomial.C (Polynomial.C (ι s.1)) * Polynomial.X)
    have hMN : M * N = 1 := by
      apply Matrix.ext; intro i j
      apply hιXY_inj
      have h1 : (M * N).map ιXY = 1 := by
        rw [Matrix.map_mul, hM, hN, ← Matrix.map_mul, hψ_mul, Matrix.map_one _ (map_zero _) (map_one _)]
      simpa [Matrix.one_apply] using congrFun (congrFun h1 i) j
    have hNM : N * M = 1 := by
      apply Matrix.ext; intro i j
      apply hιXY_inj
      have h1 : (N * M).map ιXY = 1 := by
        rw [Matrix.map_mul, hN, hM, ← Matrix.map_mul, hψinv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
      simpa [Matrix.one_apply] using congrFun (congrFun h1 i) j
    have hact : Matrix.vecMul (fun i => shiftPoly s.1 (v i)) M = fun i => Polynomial.C (v i) := by
      funext j
      apply hιXY_inj
      have hshift_comm : ∀ p : Polynomial A, ιXY (shiftPoly s.1 p) = shiftPoly (ι s.1) (ιX p) := by
        intro p
        have h : ιXY.comp (shiftPoly s.1) = (shiftPoly (ι s.1)).comp ιX := by
          apply Polynomial.ringHom_ext
          · intro c; simp [ιXY, ιX, shiftPoly]
          · simp [ιXY, ιX, shiftPoly]
        exact RingHom.congr_fun h p
      have h1 : Matrix.vecMul (fun i => ιXY (shiftPoly s.1 (v i))) (M.map ιXY) j =
          ιXY (Matrix.vecMul (fun i => shiftPoly s.1 (v i)) M j) := by
        simp [Matrix.vecMul, dotProduct, map_sum, map_mul]
      rw [← h1, hM]
      have h2 := congrArg (fun u i => φs (u i)) hψ_act
      rw [← vecMul_map φs] at h2
      have h3 : (fun i => φs (shiftPoly (1 : Am) (ιX (v i)))) = fun i => shiftPoly (ι s.1) (ιX (v i)) := by
        funext i; simpa [φs] using evalXY_scaleY (ι s.1) (1 : Am) (ιX (v i))
      have h4 : (fun i => φs (Polynomial.C (ιX (v i)))) = fun i => Polynomial.C (ιX (v i)) := by
        funext i; exact evalXY_C_scaleY (ι s.1) (ιX (v i))
      rw [h3, h4] at h2
      have h5 : (fun i => ιXY (shiftPoly s.1 (v i))) = fun i => shiftPoly (ι s.1) (ιX (v i)) :=
        funext fun i => hshift_comm (v i)
      rw [h5, congrFun h2 j]
      simp [ιXY]
    have hsI : s.1 ∈ I := ⟨M, ⟨N, hMN, hNM⟩, hact⟩
    exact s.2 (hIm hsI)
  -- Since 1 ∈ I, evaluate (X ↦ 0, Y ↦ X) to get M ∈ GL_r(A[X]) with v(X) * M = v(0)!
  have h1I : (1 : A) ∈ I := by rw [hI_top]; trivial
  obtain ⟨M, hM, hvM⟩ := h1I
  let ev0 : Polynomial (Polynomial A) →+* Polynomial A :=
    Polynomial.eval₂RingHom (Polynomial.C.comp (Polynomial.evalRingHom 0)) Polynomial.X
  have hev0_shift : ∀ p : Polynomial A, ev0 (shiftPoly 1 p) = p := by
    intro p
    have h : ev0.comp (shiftPoly 1) = RingHom.id _ := by
      apply Polynomial.ringHom_ext
      · intro c; simp [ev0, shiftPoly]
      · simp [ev0, shiftPoly]
    exact RingHom.congr_fun h p
  have hev0_C : ∀ p : Polynomial A, ev0 (Polynomial.C p) = Polynomial.C (p.eval 0) := by
    intro p; simp [ev0]
  refine ⟨M.map ev0, hasInvMatrix_map ev0 hM, ?_⟩
  have h1 := congrArg (fun u i => ev0 (u i)) hvM
  rw [← vecMul_map ev0] at h1
  simpa only [hev0_shift, hev0_C] using h1

-- 4d. Main induction on n: every unimodular row over MvPolynomial (Fin n) K is completable!
private lemma unimodular_completable_mvPoly (K : Type) [Field K] :
    ∀ (n r : ℕ) (v : Fin r → MvPolynomial (Fin n) K), IsUnimodular v → IsCompletable v
  | 0, r, v, hv => by
    cases r with
    | zero =>
      obtain ⟨w, hw⟩ := hv
      simp at hw
    | succ r' =>
      let e0 : MvPolynomial (Fin 0) K ≃+* K := MvPolynomial.isEmptyRingEquiv K (Fin 0)
      obtain ⟨w, hw⟩ := hv
      have hne0 : ∃ i : Fin (r' + 1), v i ≠ 0 := by
        by_contra! hall
        simp [hall] at hw
      obtain ⟨i₀, hi₀⟩ := hne0
      let S := swapColMatrix (R := MvPolynomial (Fin 0) K) (Equiv.swap i₀ 0)
      apply isCompletable_of_vecMul (hasInvMatrix_swapCol (Equiv.swap i₀ 0))
      apply isCompletable_of_unit_head
      rw [vecMul_swapCol, Equiv.symm_swap, Equiv.swap_apply_right]
      have hneK : e0 (v i₀) ≠ 0 := fun h => hi₀ (e0.injective (by simpa using h))
      exact isUnit_iff_exists_inv.mpr ⟨e0.symm (e0 (v i₀))⁻¹, by
        apply e0.injective; simp [hneK]⟩
  | n + 1, r, v, hv => by
    cases r with
    | zero =>
      obtain ⟨w, hw⟩ := hv
      simp at hw
    | succ r' =>
      have ⟨w, hw⟩ := hv
      have hne0 : ∃ i : Fin (r' + 1), v i ≠ 0 := by
        by_contra! hall
        simp [hall] at hw
      obtain ⟨i₀, hi₀⟩ := hne0
      -- Swap nonzero entry to index 0
      let S := swapColMatrix (R := MvPolynomial (Fin (n + 1)) K) (Equiv.swap i₀ 0)
      apply isCompletable_of_vecMul (hasInvMatrix_swapCol (Equiv.swap i₀ 0))
      let v1 := Matrix.vecMul v S
      have hv1_uni : IsUnimodular v1 := isUnimodular_vecMul hv (hasInvMatrix_swapCol (Equiv.swap i₀ 0))
      have hv1_0 : v1 0 ≠ 0 := by
        dsimp only [v1]; rw [vecMul_swapCol, Equiv.symm_swap, Equiv.swap_apply_right]; exact hi₀
      -- Apply Nagata automorphism Φ + finSuccEquiv to get A[X] with leadingCoeff of entry 0 a unit!
      let Φ := nagataEquiv (v1 0)
      let e : MvPolynomial (Fin (n + 1)) K ≃+* Polynomial (MvPolynomial (Fin n) K) :=
        (Φ.trans (MvPolynomial.finSuccEquiv K n)).toRingEquiv
      let v2 : Fin (r' + 1) → Polynomial (MvPolynomial (Fin n) K) := fun i => e (v1 i)
      have hv2_uni : IsUnimodular v2 := by
        obtain ⟨u, hu⟩ := hv1_uni
        refine ⟨fun i => e (u i), ?_⟩
        simpa [v2, map_sum, map_mul] using congrArg e hu
      have hlc_unit : IsUnit (v2 0).leadingCoeff := nagata_leadingCoeff_isUnit (v1 0) hv1_0
      obtain ⟨uLC, huLC⟩ := hlc_unit
      -- Scale col 0 by C uLC⁻¹ so entry 0 is MONIC!
      let uLCinv : (MvPolynomial (Fin n) K)ˣ := uLC⁻¹
      let D : Matrix (Fin (r' + 1)) (Fin (r' + 1)) (Polynomial (MvPolynomial (Fin n) K)) :=
        Matrix.diagonal (fun j : Fin (r' + 1) => if j = 0 then Polynomial.C (uLCinv : MvPolynomial (Fin n) K) else 1)
      have hD : HasInvMatrix D :=
        scaleCol_hasInv 0 ((Units.map (Polynomial.C : MvPolynomial (Fin n) K →+* Polynomial _).toMonoidHom) uLCinv)
      let v3 := Matrix.vecMul v2 D
      have hv3_uni : IsUnimodular v3 := isUnimodular_vecMul hv2_uni hD
      have hv3_mon : (v3 0).Monic := by
        have h0 : v3 0 = v2 0 * Polynomial.C (uLCinv : MvPolynomial (Fin n) K) := by
          dsimp only [v3, D]; rw [vecMul_scaleCol, if_pos rfl]
        rw [h0, Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, ← huLC]
        exact uLC.mul_inv
      -- At every maximal ideal m of A = MvPolynomial (Fin n) K, v3 is completable over A_m[X]!
      have hloc : ∀ (m : Ideal (MvPolynomial (Fin n) K)) [m.IsMaximal],
          IsCompletable (fun i => Polynomial.map (algebraMap _ (Localization.AtPrime m)) (v3 i)) := by
        intro m _
        let ι := algebraMap (MvPolynomial (Fin n) K) (Localization.AtPrime m)
        apply local_unimodular_monic _ _ (Nat.succ_pos r')
        · exact hv3_mon.map ι
        · obtain ⟨u, hu⟩ := hv3_uni
          refine ⟨fun i => Polynomial.map ι (u i), ?_⟩
          have := congrArg (Polynomial.mapRingHom ι) hu
          simpa [map_sum, map_mul] using this
      -- Apply Vaserstein-Quillen Patching to reduce v3(X) to v3(0) ∈ A^{r'+1}!
      obtain ⟨Mpatch, hMpatch, hvpatch⟩ := vaserstein_patching v3 hloc
      -- v3(0) is unimodular over A = MvPolynomial (Fin n) K -> completable by IH!
      let v0 : Fin (r' + 1) → MvPolynomial (Fin n) K := fun i => (v3 i).eval 0
      have hv0_uni : IsUnimodular v0 := by
        obtain ⟨u, hu⟩ := hv3_uni
        refine ⟨fun i => (u i).eval 0, ?_⟩
        have := congrArg (Polynomial.evalRingHom 0) hu
        simpa [v0, map_sum, map_mul] using this
      obtain ⟨M0, hM0, hv0M⟩ := unimodular_completable_mvPoly K n (r' + 1) v0 hv0_uni
      -- Combine D * Mpatch * M0.map C over A[X], then pull back via e.symm!
      have hv2_comp : IsCompletable v2 := by
        refine ⟨D * (Mpatch * M0.map Polynomial.C),
          hasInvMatrix_mul hD (hasInvMatrix_mul hMpatch (hasInvMatrix_map Polynomial.C hM0)), ?_⟩
        rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
        change Matrix.vecMul (Matrix.vecMul v3 Mpatch) (M0.map Polynomial.C) = _
        rw [hvpatch, vecMul_map Polynomial.C, hv0M]
        funext i; dsimp only; split_ifs <;> simp
      have hback : ∀ (R S : Type) [CommRing R] [CommRing S] (g : R ≃+* S) {m : ℕ}
          (u : Fin m → R), IsCompletable (fun i => g (u i)) → IsCompletable u := by
        intro R S _ _ g m u ⟨M, hM, hMu⟩
        refine ⟨M.map g.symm.toRingHom, hasInvMatrix_map g.symm.toRingHom hM, ?_⟩
        have h1 : Matrix.vecMul (fun i => g.symm.toRingHom (g (u i))) (M.map g.symm.toRingHom) =
            fun i => g.symm.toRingHom (if i.val = 0 then 1 else 0) := by
          rw [vecMul_map g.symm.toRingHom, hMu]
        have h2 : (fun i => g.symm.toRingHom (g (u i))) = u :=
          funext fun i => g.symm_apply_apply (u i)
        rw [h2] at h1
        rw [h1]
        funext i; split_ifs <;> simp
      exact hback _ _ e v1 hv2_comp


/-! Section 5: Bridge from unimodular row completion to clearing the first slot -/

private lemma exists_aut_kill_of_completable {A : Type} [CommRing A]
    {k : ℕ} (hk : 2 ≤ k) (f : A × (Fin k → A) →ₗ[A] A)
    (hsurj : Function.Surjective f)
    (hcomp : ∀ v : Fin (k + 1) → A, IsUnimodular v → IsCompletable v) :
    ∃ e : (A × (Fin k → A)) ≃ₗ[A] (A × (Fin k → A)), f (e (1, 0)) = 0 := by
  let split : (Fin (k + 1) → A) ≃ₗ[A] (A × (Fin k → A)) :=
    { toFun := fun x => (x 0, fun i => x i.succ)
      invFun := fun p => Fin.cases p.1 p.2
      left_inv := fun x => by
        funext j
        refine Fin.cases ?_ ?_ j
        · rfl
        · intro i; rfl
      right_inv := fun ⟨a, w⟩ => Prod.ext rfl (funext fun _ => rfl)
      map_add' := fun _ _ => Prod.ext rfl (funext fun _ => rfl)
      map_smul' := fun _ _ => Prod.ext rfl (funext fun _ => rfl) }
  let g : (Fin (k + 1) → A) →ₗ[A] A := f.comp split.toLinearMap
  let v : Fin (k + 1) → A := fun i => g (Pi.single i 1)
  have hg_eq : ∀ x : Fin (k + 1) → A, g x = ∑ i : Fin (k + 1), v i * x i := by
    intro x
    have hx : x = ∑ i : Fin (k + 1), x i • Pi.single i (1 : A) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hv_uni : IsUnimodular v := by
    obtain ⟨p, hp⟩ := hsurj 1
    refine ⟨split.symm p, ?_⟩
    rw [← hg_eq (split.symm p)]
    change f (split (split.symm p)) = 1
    rw [split.apply_symm_apply, hp]
  obtain ⟨M, ⟨N, hMN, hNM⟩, hM⟩ := hcomp v hv_uni
  let eM : (Fin (k + 1) → A) ≃ₗ[A] (Fin (k + 1) → A) :=
    { toFun := M.mulVec
      invFun := N.mulVec
      left_inv := fun x => by rw [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]
      right_inv := fun x => by rw [Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]
      map_add' := fun x y => by
        funext i
        simp only [Matrix.mulVec, dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        funext i
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
  have hg_eM : ∀ y : Fin (k + 1) → A, g (eM y) = y 0 := by
    intro y
    rw [hg_eq]
    change dotProduct v (M.mulVec y) = y 0
    rw [Matrix.dotProduct_mulVec, hM]
    change ∑ j : Fin (k + 1), (if j.val = 0 then (1 : A) else 0) * y j = y 0
    rw [Finset.sum_eq_single (0 : Fin (k + 1))]
    · simp
    · intro j _ hj
      have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [hj0]
    · intro h; exact (h (Finset.mem_univ _)).elim
  let i1 : Fin (k + 1) := ⟨1, by omega⟩
  let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap (0 : Fin (k + 1)) i1
  let eSwap : (Fin (k + 1) → A) ≃ₗ[A] (Fin (k + 1) → A) :=
    { toFun := fun x j => x (σ j)
      invFun := fun x j => x (σ j)
      left_inv := fun x => funext fun j => by simp [σ]
      right_inv := fun x => funext fun j => by simp [σ]
      map_add' := fun _ _ => funext fun _ => rfl
      map_smul' := fun _ _ => funext fun _ => rfl }
  let e : (A × (Fin k → A)) ≃ₗ[A] (A × (Fin k → A)) :=
    (split.symm.trans (eSwap.trans eM)).trans split
  refine ⟨e, ?_⟩
  change g (eM (eSwap (split.symm (1, 0)))) = 0
  rw [hg_eM]
  change (split.symm (1, 0)) (σ 0) = 0
  have hσ0 : σ 0 = i1 := Equiv.swap_apply_left _ _
  rw [hσ0]
  have hi1 : i1 = Fin.succ (⟨0, by omega⟩ : Fin k) := Fin.ext rfl
  rw [hi1]
  rfl

end OMA.P_wp_bass_quillen_conjecture_R1_H1_R3_H2_R1_H1

theorem OMA.solution : OMA.R_wp_bass_quillen_conjecture_R1_H1_R3_H2_R1.H1 := by
  intro R _ _ hdim0 n _ A k hk f hsurj _ _
  let _ : Field R :=
    (OMA.P_wp_bass_quillen_conjecture_R1_H1_R3_H2_R1_H1.isField_of_dim_zero_regularLocal R hdim0).toField
  exact OMA.P_wp_bass_quillen_conjecture_R1_H1_R3_H2_R1_H1.exists_aut_kill_of_completable
    hk f hsurj
    (OMA.P_wp_bass_quillen_conjecture_R1_H1_R3_H2_R1_H1.unimodular_completable_mvPoly R n (k + 1))
