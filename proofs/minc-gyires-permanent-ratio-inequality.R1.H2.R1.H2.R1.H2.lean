import OMAReductions.R_minc_gyires_permanent_ratio_inequality_R1_H2_R1_H2_R1

/-!
# Proof of `minc-gyires-permanent-ratio-inequality.R1.H2.R1.H2.R1.H2`

We prove both conclusions for any global minimizer `A` of `per(X)^2 / per(X * Xᵀ)` over
doubly stochastic matrices:

1. **Strict polarized test (`A a ≠ A b → per(A) * per(Y * Aᵀ) < per(A * Aᵀ) * per(Y)`):**
   By Hall's marriage theorem, every doubly stochastic matrix has strictly positive permanent.
   Expressing `n! * per(U * Vᵀ)` as the inner product of the symmetric tensor vectors
   `Phi U, Phi V : (Fin n → Fin n) → ℝ` yields Cauchy-Schwarz `per(Y * Aᵀ)^2 ≤ per(Y * Yᵀ) * per(A * Aᵀ)`.
   Testing `Phi Y = c • Phi A` against the rank-one vectors `v_k(t) = 1 + t * δ_{k, k₀}` at
   `t = 0` and `t = 1` forces `c = 1` and `(A a k₀ - A b k₀)^2 = 0`, contradicting `A a ≠ A b`.
   Strict Cauchy-Schwarz combined with global optimality at `Y` gives the strict inequality.

2. **Equal-support rows are equal (`(∀ k, A i k = 0 ↔ A j k = 0) → A i = A j`):**
   If two unequal rows `a ≠ b` have the same support, then the row-blended matrices
   `A_t = (1 - t) A + t (swap a b) A` remain doubly stochastic for all sufficiently small `|t|`.
   Expanding the permanent in rows `a, b` gives `per(A_t) = per(A) + 4 t (1 - t) (per(Y) - per(A))`
   and `per(A_t * Aᵀ) = per(A * Aᵀ) + 4 t (1 - t) (per(Y * Aᵀ) - per(A * Aᵀ))`, so the
   derivative of `F(t) = per(A * Aᵀ) * per(A_t)^2 - per(A)^2 * per(A_t * A_tᵀ)` at `t = 0` is
   `8 * per(A) * (per(A * Aᵀ) * per(Y) - per(A) * per(Y * Aᵀ))`. Interior local minimality forces
   this derivative to vanish, contradicting the strict polarized inequality.
-/

namespace OMA.Proof_minc_gyires_H2

open Finset Matrix

private abbrev IsDS {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ X i j) ∧ (∀ i, ∑ j, X i j = 1) ∧ (∀ j, ∑ i, X i j = 1)

private def blend {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (1 - t) * M i j + t * M (Equiv.swap a b i) j

private lemma blend_half {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :
    blend M a b (1 / 2) = Matrix.of fun i j => (M i j + M (Equiv.swap a b i) j) / 2 := by
  ext i j
  simp [blend]
  ring

private lemma blend_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :
    blend M a b 0 = M := by
  ext i j
  simp [blend]

private lemma blend_mul_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) (t : ℝ) :
    blend A a b t * Aᵀ = blend (A * Aᵀ) a b t := by
  ext i j
  simp only [blend, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
  have h1 : ∑ k : Fin n, ((1 - t) * A i k + t * A (Equiv.swap a b i) k) * A j k =
      ∑ k : Fin n, ((1 - t) * (A i k * A j k) + t * (A (Equiv.swap a b i) k * A j k)) := by
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma ds_entry_le_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsDS A) (i j : Fin n) :
    A i j ≤ 1 := by
  have hle : A i j ≤ ∑ k : Fin n, A i k :=
    Finset.single_le_sum (fun k _ => hA.1 i k) (Finset.mem_univ j)
  linarith [hA.2.1 i]

private lemma ds_diag_pos {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (h : IsDS X) :
    0 < (X * Xᵀ).permanent := by
  have nn : ∀ i j, 0 ≤ (X * Xᵀ) i j := fun i j => by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (h.1 i k) (h.1 j k)
  have diag : ∀ i, 0 < (X * Xᵀ) i i := fun i => by
    obtain ⟨k, hk⟩ : ∃ k, X i k ≠ 0 := by
      by_contra h0
      push Not at h0
      have hsum := h.2.1 i
      simp [h0] at hsum
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq]
    exact Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨k, Finset.mem_univ _, sq_pos_of_ne_zero hk⟩
  unfold Matrix.permanent
  exact Finset.sum_pos' (fun σ _ => Finset.prod_nonneg fun i _ => nn _ _)
    ⟨1, Finset.mem_univ _, Finset.prod_pos fun i _ => diag i⟩

private lemma ds_perm_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsDS A) :
    0 < A.permanent := by
  classical
  let nbr (i : Fin n) : Finset (Fin n) := Finset.univ.filter fun j => 0 < A i j
  have hHall : ∀ S : Finset (Fin n), S.card ≤ (S.biUnion nbr).card := by
    intro S
    let V := S.biUnion nbr
    have hzero : ∀ i ∈ S, ∀ j ∉ V, A i j = 0 := by
      intro i hi j hj
      have hnot : ¬ 0 < A i j := by
        intro hpos
        exact hj (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩⟩)
      linarith [hA.1 i j]
    have hreal : (S.card : ℝ) ≤ (V.card : ℝ) := by
      calc (S.card : ℝ)
          = ∑ _i ∈ S, (1 : ℝ) := by simp
        _ = ∑ i ∈ S, ∑ j : Fin n, A i j := by
            apply Finset.sum_congr rfl
            intro i _
            exact (hA.2.1 i).symm
        _ = ∑ i ∈ S, ∑ j ∈ V, A i j := by
            apply Finset.sum_congr rfl
            intro i hi
            symm
            apply Finset.sum_subset (Finset.subset_univ V)
            intro j _ hjV
            exact hzero i hi j hjV
        _ = ∑ j ∈ V, ∑ i ∈ S, A i j := Finset.sum_comm
        _ ≤ ∑ j ∈ V, ∑ i : Fin n, A i j := by
            apply Finset.sum_le_sum
            intro j _
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
              (fun i _ _ => hA.1 i j)
        _ = ∑ _j ∈ V, (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro j _
            exact hA.2.2 j
        _ = (V.card : ℝ) := by simp
    exact_mod_cast hreal
  obtain ⟨f, hfinj, hfmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective nbr).mp hHall
  have hfbij : Function.Bijective f := (Finite.injective_iff_bijective).mp hfinj
  let σ : Equiv.Perm (Fin n) := (Equiv.ofBijective f hfbij).symm
  have hσpos : ∀ i : Fin n, 0 < A (σ i) i := by
    intro i
    have h1 := (Finset.mem_filter.mp (hfmem (σ i))).2
    have h2 : f (σ i) = i := Equiv.ofBijective_apply_symm_apply f hfbij i
    rwa [h2] at h1
  unfold Matrix.permanent
  exact Finset.sum_pos' (fun τ _ => Finset.prod_nonneg fun i _ => hA.1 (τ i) i)
    ⟨σ, Finset.mem_univ σ, Finset.prod_pos fun i _ => hσpos i⟩

private def Phi {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → Fin n) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, M (σ i) (f i)

private lemma factorial_mul_perm_mul_transpose {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℝ) :
    (Nat.factorial n : ℝ) * (U * Vᵀ).permanent =
      ∑ f : Fin n → Fin n, Phi U f * Phi V f := by
  have hrhs : ∑ f : Fin n → Fin n, Phi U f * Phi V f =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        ∑ f : Fin n → Fin n, ∏ i : Fin n, (U (τ i) (f i) * V (σ i) (f i)) := by
    trans ∑ f : Fin n → Fin n, ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        ∏ i : Fin n, (U (τ i) (f i) * V (σ i) (f i))
    · apply Finset.sum_congr rfl
      intro f _
      unfold Phi
      rw [Finset.sum_mul]
      trans ∑ τ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
          ∏ i : Fin n, (U (τ i) (f i) * V (σ i) (f i))
      · apply Finset.sum_congr rfl
        intro τ _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro σ _
        rw [Finset.prod_mul_distrib]
      · exact Finset.sum_comm
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro σ _
      exact Finset.sum_comm
  rw [hrhs]
  have hinner : ∀ σ τ : Equiv.Perm (Fin n),
      ∑ f : Fin n → Fin n, ∏ i : Fin n, (U (τ i) (f i) * V (σ i) (f i)) =
        ∏ j : Fin n, (U * Vᵀ) ((τ * σ⁻¹) j) j := by
    intro σ τ
    rw [← Fintype.prod_sum (fun i k => U (τ i) k * V (σ i) k)]
    rw [← Equiv.prod_comp σ (fun j => (U * Vᵀ) ((τ * σ⁻¹) j) j)]
    apply Finset.prod_congr rfl
    intro i _
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  have hsum : ∀ σ : Equiv.Perm (Fin n),
      ∑ τ : Equiv.Perm (Fin n),
        ∑ f : Fin n → Fin n, ∏ i : Fin n, (U (τ i) (f i) * V (σ i) (f i)) =
          (U * Vᵀ).permanent := by
    intro σ
    trans ∑ τ : Equiv.Perm (Fin n), ∏ j : Fin n, (U * Vᵀ) ((τ * σ⁻¹) j) j
    · exact Finset.sum_congr rfl fun τ _ => hinner σ τ
    · unfold Matrix.permanent
      exact Equiv.sum_comp (Equiv.mulRight σ⁻¹) (fun ρ => ∏ j : Fin n, (U * Vᵀ) (ρ j) j)
  trans ∑ _σ : Equiv.Perm (Fin n), (U * Vᵀ).permanent
  · simp [Fintype.card_perm, Fintype.card_fin]
  · exact Finset.sum_congr rfl fun σ _ => (hsum σ).symm

private lemma sum_prod_mul_Phi {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    ∑ f : Fin n → Fin n, (∏ i : Fin n, v (f i)) * Phi M f =
      (Nat.factorial n : ℝ) * ∏ i : Fin n, ∑ k : Fin n, M i k * v k := by
  have h1 : ∑ f : Fin n → Fin n, (∏ i : Fin n, v (f i)) * Phi M f =
      ∑ σ : Equiv.Perm (Fin n), ∑ f : Fin n → Fin n, ∏ i : Fin n, (M (σ i) (f i) * v (f i)) := by
    trans ∑ f : Fin n → Fin n, ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (M (σ i) (f i) * v (f i))
    · apply Finset.sum_congr rfl
      intro f _
      unfold Phi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      ring
    · exact Finset.sum_comm
  rw [h1]
  have hinner : ∀ σ : Equiv.Perm (Fin n),
      ∑ f : Fin n → Fin n, ∏ i : Fin n, (M (σ i) (f i) * v (f i)) =
        ∏ i : Fin n, ∑ k : Fin n, M i k * v k := by
    intro σ
    rw [← Fintype.prod_sum (fun i k => M (σ i) k * v k)]
    exact Equiv.prod_comp σ (fun j => ∑ k : Fin n, M j k * v k)
  trans ∑ _σ : Equiv.Perm (Fin n), ∏ i : Fin n, ∑ k : Fin n, M i k * v k
  · exact Finset.sum_congr rfl fun σ _ => hinner σ
  · simp [Fintype.card_perm, Fintype.card_fin]

private lemma sum_mul_sq_lt_of_not_prop {α : Type*} [Fintype α] (u v : α → ℝ)
    (hv : ∃ x, v x ≠ 0) (hnp : ∀ c : ℝ, u ≠ fun x => c * v x) :
    (∑ x, u x * v x) ^ 2 < (∑ x, (u x) ^ 2) * (∑ x, (v x) ^ 2) := by
  obtain ⟨x0, hx0⟩ := hv
  have hB : 0 < ∑ x, (v x) ^ 2 :=
    Finset.sum_pos' (fun x _ => sq_nonneg _) ⟨x0, Finset.mem_univ _, sq_pos_of_ne_zero hx0⟩
  let c : ℝ := (∑ x, u x * v x) / (∑ x, (v x) ^ 2)
  have hne : ∃ x, u x - c * v x ≠ 0 := by
    by_contra h
    push Not at h
    apply hnp c
    funext x
    linarith [h x]
  obtain ⟨x1, hx1⟩ := hne
  have hpos : 0 < ∑ x, (u x - c * v x) ^ 2 :=
    Finset.sum_pos' (fun x _ => sq_nonneg _) ⟨x1, Finset.mem_univ _, sq_pos_of_ne_zero hx1⟩
  have hexp : ∑ x, (u x - c * v x) ^ 2 =
      (∑ x, (u x) ^ 2) - 2 * c * (∑ x, u x * v x) + c ^ 2 * (∑ x, (v x) ^ 2) := by
    have hpt : ∀ x, (u x - c * v x) ^ 2 = (u x) ^ 2 - 2 * c * (u x * v x) + c ^ 2 * (v x) ^ 2 := by
      intro x; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexp] at hpos
  have hcB : c * (∑ x, (v x) ^ 2) = ∑ x, u x * v x := div_mul_cancel₀ _ hB.ne'
  have hmul : 0 < ((∑ x, (u x) ^ 2) - 2 * c * (∑ x, u x * v x) +
      c ^ 2 * (∑ x, (v x) ^ 2)) * (∑ x, (v x) ^ 2) := mul_pos hpos hB
  nlinarith [hcB]

private lemma phi_not_prop {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsDS A)
    {a b : Fin n} (hne : A a ≠ A b) :
    let Y := blend A a b (1 / 2)
    ∀ c : ℝ, Phi Y ≠ fun f => c * Phi A f := by
  intro Y c hEq
  have hab : a ≠ b := fun h => hne (by rw [h])
  have hk_ex : ∃ k0 : Fin n, A a k0 ≠ A b k0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨k0, hk0⟩ := hk_ex
  have hfac : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hpoly : ∀ t : ℝ, ∏ i : Fin n, (1 + t * Y i k0) = c * ∏ i : Fin n, (1 + t * A i k0) := by
    intro t
    let v : Fin n → ℝ := fun k => 1 + if k = k0 then t else 0
    have hYsum : ∀ i : Fin n, ∑ k : Fin n, Y i k * v k = 1 + t * Y i k0 := by
      intro i
      have hYrow : ∑ k : Fin n, Y i k = 1 := by
        simp only [Y, blend, Matrix.of_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hA.2.1]
        ring
      have hpt : ∀ k : Fin n, Y i k * v k = Y i k + (if k = k0 then t * Y i k else 0) := by
        intro k
        dsimp [v]
        split_ifs <;> ring
      simp_rw [hpt, Finset.sum_add_distrib, hYrow]
      simp
    have hAsum : ∀ i : Fin n, ∑ k : Fin n, A i k * v k = 1 + t * A i k0 := by
      intro i
      have hpt : ∀ k : Fin n, A i k * v k = A i k + (if k = k0 then t * A i k else 0) := by
        intro k
        dsimp [v]
        split_ifs <;> ring
      simp_rw [hpt, Finset.sum_add_distrib, hA.2.1 i]
      simp
    have hLHS := sum_prod_mul_Phi Y v
    have hRHS := sum_prod_mul_Phi A v
    have hsumEq : ∑ f : Fin n → Fin n, (∏ i : Fin n, v (f i)) * Phi Y f =
        c * ∑ f : Fin n → Fin n, (∏ i : Fin n, v (f i)) * Phi A f := by
      rw [hEq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      ring
    rw [hLHS, hRHS] at hsumEq
    simp_rw [hYsum, hAsum] at hsumEq
    nlinarith [hfac]
  have hc1 : c = 1 := by
    have h0 := hpoly 0
    simp at h0
    linarith
  have h1 := hpoly 1
  rw [hc1, one_mul] at h1
  simp only [one_mul] at h1
  let S : Finset (Fin n) := {a, b}
  have hsplitY : ∏ i : Fin n, (1 + Y i k0) =
      (∏ i ∈ S, (1 + Y i k0)) * (∏ i ∈ Sᶜ, (1 + Y i k0)) :=
    (Finset.prod_mul_prod_compl S (fun i => 1 + Y i k0)).symm
  have hsplitA : ∏ i : Fin n, (1 + A i k0) =
      (∏ i ∈ S, (1 + A i k0)) * (∏ i ∈ Sᶜ, (1 + A i k0)) :=
    (Finset.prod_mul_prod_compl S (fun i => 1 + A i k0)).symm
  rw [hsplitY, hsplitA] at h1
  have hcompl_eq : ∏ i ∈ Sᶜ, (1 + Y i k0) = ∏ i ∈ Sᶜ, (1 + A i k0) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hnotS : i ∉ S := Finset.mem_compl.mp hi
    have hia : i ≠ a := fun h => hnotS (by simp [S, h])
    have hib : i ≠ b := fun h => hnotS (by simp [S, h])
    have hsw : Equiv.swap a b i = i := Equiv.swap_apply_of_ne_of_ne hia hib
    simp only [Y, blend, Matrix.of_apply, hsw]
    ring
  have hcompl_pos : 0 < ∏ i ∈ Sᶜ, (1 + A i k0) :=
    Finset.prod_pos fun i _ => by linarith [hA.1 i k0]
  rw [hcompl_eq] at h1
  have hpair : ∏ i ∈ S, (1 + Y i k0) = ∏ i ∈ S, (1 + A i k0) :=
    mul_right_cancel₀ hcompl_pos.ne' h1
  rw [Finset.prod_pair hab, Finset.prod_pair hab] at hpair
  have hYa : Y a k0 = (A a k0 + A b k0) / 2 := by
    simp only [Y, blend, Matrix.of_apply, Equiv.swap_apply_left]
    ring
  have hYb : Y b k0 = (A a k0 + A b k0) / 2 := by
    simp only [Y, blend, Matrix.of_apply, Equiv.swap_apply_right]
    ring
  rw [hYa, hYb] at hpair
  have hsq : (A a k0 - A b k0) ^ 2 = 0 := by nlinarith
  exact hk0 (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))

private lemma perm_blend_rows {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {a b : Fin n} (hab : a ≠ b)
    (t : ℝ) :
    (blend M a b t).permanent =
      M.permanent + 4 * t * (1 - t) * ((blend M a b (1 / 2)).permanent - M.permanent) := by
  let S := Equiv.swap a b
  let C : ℝ := ∑ σ : Equiv.Perm (Fin n),
    (∏ i ∈ ((Finset.univ : Finset (Fin n)).erase (σ⁻¹ a)).erase (σ⁻¹ b), M (σ i) i) *
      (M a (σ⁻¹ a) * M a (σ⁻¹ b) + M b (σ⁻¹ a) * M b (σ⁻¹ b))
  have hgen : ∀ s : ℝ, (blend M a b s).permanent =
      ((1 - s) ^ 2 + s ^ 2) * M.permanent + s * (1 - s) * C := by
    intro s
    have hterm : ∀ σ : Equiv.Perm (Fin n),
        ∏ i : Fin n, blend M a b s (σ i) i =
          (1 - s) ^ 2 * (∏ i : Fin n, M (σ i) i) +
          s ^ 2 * (∏ i : Fin n, M (S (σ i)) i) +
          s * (1 - s) *
            ((∏ i ∈ ((Finset.univ : Finset (Fin n)).erase (σ⁻¹ a)).erase (σ⁻¹ b), M (σ i) i) *
              (M a (σ⁻¹ a) * M a (σ⁻¹ b) + M b (σ⁻¹ a) * M b (σ⁻¹ b))) := by
      intro σ
      let u : Fin n := σ⁻¹ a
      let v : Fin n := σ⁻¹ b
      have huv : u ≠ v := fun h => hab (by simpa [u, v] using congrArg σ h)
      have hv_mem : v ∈ (Finset.univ : Finset (Fin n)).erase u :=
        Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
      let rest : Finset (Fin n) := ((Finset.univ : Finset (Fin n)).erase u).erase v
      have hsplit : ∀ f : Fin n → ℝ,
          ∏ i : Fin n, f i = f u * (f v * ∏ i ∈ rest, f i) := by
        intro f
        rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ u)]
        rw [← Finset.mul_prod_erase (Finset.univ.erase u) f hv_mem]
      have hrest_blend : ∏ i ∈ rest, blend M a b s (σ i) i = ∏ i ∈ rest, M (σ i) i := by
        apply Finset.prod_congr rfl
        intro i hi
        have hiv : i ≠ v := (Finset.mem_erase.mp hi).1
        have hiu : i ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hσa : σ i ≠ a := fun h => hiu (by simp [u, ← h])
        have hσb : σ i ≠ b := fun h => hiv (by simp [v, ← h])
        have hsw : S (σ i) = σ i := Equiv.swap_apply_of_ne_of_ne hσa hσb
        simp only [blend, Matrix.of_apply, show Equiv.swap a b (σ i) = σ i from hsw]
        ring
      have hrest_swap : ∏ i ∈ rest, M (S (σ i)) i = ∏ i ∈ rest, M (σ i) i := by
        apply Finset.prod_congr rfl
        intro i hi
        have hiv : i ≠ v := (Finset.mem_erase.mp hi).1
        have hiu : i ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hσa : σ i ≠ a := fun h => hiu (by simp [u, ← h])
        have hσb : σ i ≠ b := fun h => hiv (by simp [v, ← h])
        rw [Equiv.swap_apply_of_ne_of_ne hσa hσb]
      rw [hsplit (fun i => blend M a b s (σ i) i), hsplit (fun i => M (σ i) i),
          hsplit (fun i => M (S (σ i)) i), hrest_blend, hrest_swap]
      have hσu : σ u = a := σ.apply_symm_apply a
      have hσv : σ v = b := σ.apply_symm_apply b
      have hSu : S (σ u) = b := by rw [hσu]; exact Equiv.swap_apply_left a b
      have hSv : S (σ v) = a := by rw [hσv]; exact Equiv.swap_apply_right a b
      have hbu : blend M a b s (σ u) u = (1 - s) * M a u + s * M b u := by
        simp only [blend, Matrix.of_apply, hσu, Equiv.swap_apply_left]
      have hbv : blend M a b s (σ v) v = (1 - s) * M b v + s * M a v := by
        simp only [blend, Matrix.of_apply, hσv, Equiv.swap_apply_right]
      rw [hbu, hbv, hSu, hSv, hσu, hσv]
      ring
    unfold Matrix.permanent
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hswap_perm : ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, M (S (σ i)) i =
        ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, M (σ i) i :=
      Equiv.sum_comp (Equiv.mulLeft S) (fun ρ => ∏ i : Fin n, M (ρ i) i)
    rw [hswap_perm]
    dsimp [C]
    ring
  have hhalf := hgen (1 / 2)
  have ht := hgen t
  have hC : C = 4 * (blend M a b (1 / 2)).permanent - 2 * M.permanent := by linarith
  rw [hC] at ht
  linarith

private lemma hasDerivAt_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (x : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) x := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const x (0 : ℝ)
  | @insert a s has ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hadd : HasDerivAt (fun t => f a t + ∑ i ∈ s, f i t) (f' a + ∑ i ∈ s, f' i) x :=
      hfa.add hfs
    have hfun : (fun t => ∑ i ∈ insert a s, f i t) = (fun t => f a t + ∑ i ∈ s, f i t) := by
      funext t
      exact Finset.sum_insert has
    rw [hfun, Finset.sum_insert has]
    exact hadd

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (x : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t => ∏ i ∈ s, f i t)
      (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j x) x := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const x (1 : ℝ)
  | @insert a s has ih =>
    have hfa : HasDerivAt (f a) (f' a) x := hf a (Finset.mem_insert_self a s)
    have hfs : HasDerivAt (fun t => ∏ i ∈ s, f i t)
        (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j x) x :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hmul : HasDerivAt (fun t => f a t * ∏ i ∈ s, f i t)
        (f' a * (∏ i ∈ s, f i x) + f a x * ∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j x) x :=
      hfa.mul hfs
    have hfun : (fun t => ∏ i ∈ insert a s, f i t) = (fun t => f a t * ∏ i ∈ s, f i t) := by
      funext t
      exact Finset.prod_insert has
    have hderiv_eq : f' a * (∏ i ∈ s, f i x) +
        f a x * ∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j x =
        ∑ i ∈ insert a s, f' i * ∏ j ∈ (insert a s).erase i, f j x := by
      rw [Finset.sum_insert has, Finset.erase_insert has]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hia : a ≠ i := fun h => has (h ▸ hi)
      have her : (insert a s).erase i = insert a (s.erase i) := Finset.erase_insert_of_ne hia
      have ha_not : a ∉ s.erase i := fun h => has (Finset.mem_of_mem_erase h)
      rw [her, Finset.prod_insert ha_not]
      ring
    rw [hfun, ← hderiv_eq]
    exact hmul

private lemma hasDerivAt_perm_gram {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {a b : Fin n}
    (hab : a ≠ b) :
    let Y := blend A a b (1 / 2)
    HasDerivAt (fun t => (blend A a b t * (blend A a b t)ᵀ).permanent)
      (8 * ((Y * Aᵀ).permanent - (A * Aᵀ).permanent)) 0 := by
  intro Y
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => A (Equiv.swap a b i) j - A i j
  have hAt : ∀ t i j, blend A a b t i j = A i j + t * D i j := by
    intro t i j
    simp only [blend, D, Matrix.of_apply]
    ring
  let G0 : Matrix (Fin n) (Fin n) ℝ := A * Aᵀ
  let G1 : Matrix (Fin n) (Fin n) ℝ := D * Aᵀ + A * Dᵀ
  let G2 : Matrix (Fin n) (Fin n) ℝ := D * Dᵀ
  have hGram : ∀ t i j, (blend A a b t * (blend A a b t)ᵀ) i j =
      G0 i j + t * G1 i j + t ^ 2 * G2 i j := by
    intro t i j
    simp only [G0, G1, G2, Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, hAt]
    have hpt : ∀ k : Fin n, (A i k + t * D i k) * (A j k + t * D j k) =
        A i k * A j k + t * (D i k * A j k + A i k * D j k) + t ^ 2 * (D i k * D j k) := by
      intro k; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_add_distrib]
  have hEntryDeriv : ∀ i j : Fin n,
      HasDerivAt (fun t => (blend A a b t * (blend A a b t)ᵀ) i j) (G1 i j) 0 := by
    intro i j
    have hfun : (fun t => (blend A a b t * (blend A a b t)ᵀ) i j) =
        (fun t => G0 i j + t * G1 i j + t ^ 2 * G2 i j) := funext fun t => hGram t i j
    rw [hfun]
    have h1 : HasDerivAt (fun t : ℝ => G0 i j + t * G1 i j) (0 + (1 * G1 i j)) 0 :=
      (hasDerivAt_const 0 (G0 i j)).add ((hasDerivAt_id (0 : ℝ)).mul_const (G1 i j))
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * G2 i j) (((2 : ℕ) * (0 : ℝ) ^ 1) * G2 i j) 0 :=
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (G2 i j))
    have h3 : HasDerivAt (fun t : ℝ => G0 i j + t * G1 i j + t ^ 2 * G2 i j)
        ((0 + 1 * G1 i j) + ((2 : ℕ) * (0 : ℝ) ^ 1) * G2 i j) 0 := h1.add h2
    have hval : (0 + 1 * G1 i j) + ((2 : ℕ) * (0 : ℝ) ^ 1) * G2 i j = G1 i j := by ring
    rwa [hval] at h3
  have hGram0 : ∀ i j, (blend A a b 0 * (blend A a b 0)ᵀ) i j = G0 i j := by
    intro i j
    rw [blend_zero]
  have hFull : HasDerivAt (fun t => (blend A a b t * (blend A a b t)ᵀ).permanent)
      (∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n,
        G1 (σ j) j * ∏ i ∈ Finset.univ.erase j, G0 (σ i) i) 0 := by
    unfold Matrix.permanent
    apply hasDerivAt_finset_sum
    intro σ _
    have hp := hasDerivAt_finset_prod Finset.univ
      (fun i t => (blend A a b t * (blend A a b t)ᵀ) (σ i) i)
      (fun i => G1 (σ i) i) 0
      (fun i _ => hEntryDeriv (σ i) i)
    have hval : (∑ j : Fin n, G1 (σ j) j *
        ∏ i ∈ Finset.univ.erase j, (blend A a b 0 * (blend A a b 0)ᵀ) (σ i) i) =
        ∑ j : Fin n, G1 (σ j) j * ∏ i ∈ Finset.univ.erase j, G0 (σ i) i := by
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      exact hGram0 (σ i) i
    rwa [hval] at hp
  -- Compare with the derivative of per(blend A a b t * Aᵀ) at t = 0
  have hHalfEntry : ∀ t i j, (blend A a b t * Aᵀ) i j = G0 i j + t * (D * Aᵀ) i j := by
    intro t i j
    simp only [G0, Matrix.mul_apply, Matrix.transpose_apply, hAt]
    have hpt : ∀ k : Fin n, (A i k + t * D i k) * A j k = A i k * A j k + t * (D i k * A j k) := by
      intro k; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hHalfDeriv1 : HasDerivAt (fun t => (blend A a b t * Aᵀ).permanent)
      (∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n,
        (D * Aᵀ) (σ j) j * ∏ i ∈ Finset.univ.erase j, G0 (σ i) i) 0 := by
    unfold Matrix.permanent
    apply hasDerivAt_finset_sum
    intro σ _
    have hp := hasDerivAt_finset_prod Finset.univ
      (fun i t => (blend A a b t * Aᵀ) (σ i) i)
      (fun i => (D * Aᵀ) (σ i) i) 0
      (fun i _ => by
        have hfun : (fun t => (blend A a b t * Aᵀ) (σ i) i) =
            (fun t => G0 (σ i) i + t * (D * Aᵀ) (σ i) i) := funext fun t => hHalfEntry t (σ i) i
        rw [hfun]
        have h0 : HasDerivAt (fun t : ℝ => G0 (σ i) i + t * (D * Aᵀ) (σ i) i)
            (0 + 1 * (D * Aᵀ) (σ i) i) 0 :=
          (hasDerivAt_const (0 : ℝ) (G0 (σ i) i)).add
            ((hasDerivAt_id (0 : ℝ)).mul_const ((D * Aᵀ) (σ i) i))
        simpa using h0)
    have hval : (∑ j : Fin n, (D * Aᵀ) (σ j) j *
        ∏ i ∈ Finset.univ.erase j, (blend A a b 0 * Aᵀ) (σ i) i) =
        ∑ j : Fin n, (D * Aᵀ) (σ j) j * ∏ i ∈ Finset.univ.erase j, G0 (σ i) i := by
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [blend_zero]
    rwa [hval] at hp
  have hHalfDeriv2 : HasDerivAt (fun t => (blend A a b t * Aᵀ).permanent)
      (4 * ((Y * Aᵀ).permanent - (A * Aᵀ).permanent)) 0 := by
    have hfun : (fun t => (blend A a b t * Aᵀ).permanent) =
        (fun t => (A * Aᵀ).permanent + (4 * t - 4 * t ^ 2) * ((Y * Aᵀ).permanent - (A * Aᵀ).permanent)) := by
      funext t
      rw [blend_mul_transpose, perm_blend_rows (A * Aᵀ) hab t, ← blend_mul_transpose]
      ring
    rw [hfun]
    have h1 : HasDerivAt (fun t : ℝ => 4 * t) (4 * 1) 0 := (hasDerivAt_id (0 : ℝ)).const_mul 4
    have h2 : HasDerivAt (fun t : ℝ => 4 * t ^ 2) (4 * ((2 : ℕ) * (0 : ℝ) ^ 1)) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).const_mul 4
    have hpoly : HasDerivAt (fun t : ℝ => 4 * t - 4 * t ^ 2)
        (4 * 1 - 4 * ((2 : ℕ) * (0 : ℝ) ^ 1)) 0 := h1.sub h2
    have hfull : HasDerivAt
        (fun t : ℝ => (A * Aᵀ).permanent + (4 * t - 4 * t ^ 2) * ((Y * Aᵀ).permanent - (A * Aᵀ).permanent))
        (0 + (4 * 1 - 4 * ((2 : ℕ) * (0 : ℝ) ^ 1)) * ((Y * Aᵀ).permanent - (A * Aᵀ).permanent)) 0 :=
      (hasDerivAt_const (0 : ℝ) (A * Aᵀ).permanent).add
        (hpoly.mul_const ((Y * Aᵀ).permanent - (A * Aᵀ).permanent))
    have hval : 0 + (4 * 1 - 4 * ((2 : ℕ) * (0 : ℝ) ^ 1)) * ((Y * Aᵀ).permanent - (A * Aᵀ).permanent) =
        4 * ((Y * Aᵀ).permanent - (A * Aᵀ).permanent) := by ring
    rwa [hval] at hfull
  have hd1_eq : (∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n,
      (D * Aᵀ) (σ j) j * ∏ i ∈ Finset.univ.erase j, G0 (σ i) i) =
      4 * ((Y * Aᵀ).permanent - (A * Aᵀ).permanent) :=
    hHalfDeriv1.unique hHalfDeriv2
  have hsym : (∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n,
      (A * Dᵀ) (σ j) j * ∏ i ∈ Finset.univ.erase j, G0 (σ i) i) =
      (∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n,
        (D * Aᵀ) (σ j) j * ∏ i ∈ Finset.univ.erase j, G0 (σ i) i) := by
    have hG0sym : ∀ u v, G0 u v = G0 v u := fun u v => by
      simp only [G0, Matrix.mul_apply, Matrix.transpose_apply]
      apply Finset.sum_congr rfl
      intro k _
      ring
    have hADsym : ∀ u v, (A * Dᵀ) u v = (D * Aᵀ) v u := fun u v => by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))
      (fun σ => ∑ j : Fin n, (D * Aᵀ) (σ j) j * ∏ i ∈ Finset.univ.erase j, G0 (σ i) i)]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [Equiv.inv_apply]
    rw [← Equiv.sum_comp σ
      (fun j => (D * Aᵀ) (σ⁻¹ j) j * ∏ i ∈ Finset.univ.erase j, G0 (σ⁻¹ i) i)]
    apply Finset.sum_congr rfl
    intro j _
    rw [show σ⁻¹ (σ j) = j from σ.symm_apply_apply j, hADsym (σ j) j]
    congr 1
    refine Finset.prod_nbij (fun i => σ i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi ⊢
      exact fun h => hi (σ.injective h)
    · intro i1 _ i2 _ h
      exact σ.injective h
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hk
      refine ⟨σ⁻¹ k, ?_, σ.apply_symm_apply k⟩
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
      intro h
      have h1 : σ (σ⁻¹ k) = σ j := congrArg σ h
      rw [show σ (σ⁻¹ k) = k from σ.apply_symm_apply k] at h1
      exact hk h1
    · intro i _
      rw [show σ⁻¹ (σ i) = i from σ.symm_apply_apply i, hG0sym (σ i) i]
  have hG1_split : (∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n,
      G1 (σ j) j * ∏ i ∈ Finset.univ.erase j, G0 (σ i) i) =
      8 * ((Y * Aᵀ).permanent - (A * Aᵀ).permanent) := by
    have hsplit : (∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n,
        G1 (σ j) j * ∏ i ∈ Finset.univ.erase j, G0 (σ i) i) =
        (∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n,
          (D * Aᵀ) (σ j) j * ∏ i ∈ Finset.univ.erase j, G0 (σ i) i) +
        (∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n,
          (A * Dᵀ) (σ j) j * ∏ i ∈ Finset.univ.erase j, G0 (σ i) i) := by
      simp_rw [G1, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hsplit, hsym, hd1_eq]
    ring
  rwa [hG1_split] at hFull

theorem prove_H2 :
    OMA.R_minc_gyires_permanent_ratio_inequality_R1_H2_R1_H2_R1.H2 := by
  intro n A hA hopt
  have hAperm_pos : 0 < A.permanent := ds_perm_pos hA
  have hAA_pos : 0 < (A * Aᵀ).permanent := ds_diag_pos hA
  have hstrict : ∀ a b : Fin n, A a ≠ A b →
      let Y := Matrix.of fun i j => (A i j + A (Equiv.swap a b i) j) / 2
      A.permanent * (Y * Aᵀ).permanent < (A * Aᵀ).permanent * Y.permanent := by
    intro a b hne Y
    have hYeq : Y = blend A a b (1 / 2) := (blend_half A a b).symm
    have hYds : IsDS Y := by
      refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
      · simp only [Y, Matrix.of_apply]
        linarith [hA.1 i j, hA.1 (Equiv.swap a b i) j]
      · simp only [Y, Matrix.of_apply, ← Finset.sum_div, Finset.sum_add_distrib, hA.2.1]
        norm_num
      · simp only [Y, Matrix.of_apply, ← Finset.sum_div, Finset.sum_add_distrib]
        rw [Equiv.sum_comp (Equiv.swap a b) (fun i => A i j), hA.2.2 j]
        norm_num
    have hYperm_pos : 0 < Y.permanent := ds_perm_pos hYds
    have hoptY := hopt Y hYds
    have hv_nz : ∃ f : Fin n → Fin n, Phi A f ≠ 0 := by
      by_contra h0
      push Not at h0
      have hsum := factorial_mul_perm_mul_transpose A A
      have hzero : ∑ f : Fin n → Fin n, Phi A f * Phi A f = 0 := by
        apply Finset.sum_eq_zero
        intro f _
        simp [h0 f]
      rw [hzero] at hsum
      have hfac : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
      nlinarith
    have hnp : ∀ c : ℝ, Phi Y ≠ fun f => c * Phi A f := by
      rw [hYeq]
      exact phi_not_prop hA hne
    have hcs := sum_mul_sq_lt_of_not_prop (Phi Y) (Phi A) hv_nz hnp
    have hcs1 : ∑ f : Fin n → Fin n, Phi Y f * Phi A f =
        (Nat.factorial n : ℝ) * (Y * Aᵀ).permanent :=
      (factorial_mul_perm_mul_transpose Y A).symm
    have hcs2 : ∑ f : Fin n → Fin n, (Phi Y f) ^ 2 =
        (Nat.factorial n : ℝ) * (Y * Yᵀ).permanent := by
      simpa [sq] using (factorial_mul_perm_mul_transpose Y Y).symm
    have hcs3 : ∑ f : Fin n → Fin n, (Phi A f) ^ 2 =
        (Nat.factorial n : ℝ) * (A * Aᵀ).permanent := by
      simpa [sq] using (factorial_mul_perm_mul_transpose A A).symm
    rw [hcs1, hcs2, hcs3] at hcs
    have hfac : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hcs_perm : (Y * Aᵀ).permanent ^ 2 < (Y * Yᵀ).permanent * (A * Aᵀ).permanent := by
      nlinarith [sq_pos_of_pos hfac]
    have hYA_nn : 0 ≤ (Y * Aᵀ).permanent := by
      unfold Matrix.permanent
      apply Finset.sum_nonneg
      intro σ _
      apply Finset.prod_nonneg
      intro i _
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (hYds.1 _ k) (hA.1 _ k)
    have hsq_lt : (A.permanent * (Y * Aᵀ).permanent) ^ 2 <
        ((A * Aᵀ).permanent * Y.permanent) ^ 2 := by
      have h1 : A.permanent ^ 2 * (Y * Aᵀ).permanent ^ 2 <
          A.permanent ^ 2 * (Y * Yᵀ).permanent * (A * Aᵀ).permanent := by
        have hpos2 : 0 < A.permanent ^ 2 := sq_pos_of_pos hAperm_pos
        nlinarith
      have h2 : A.permanent ^ 2 * (Y * Yᵀ).permanent * (A * Aᵀ).permanent ≤
          Y.permanent ^ 2 * (A * Aᵀ).permanent ^ 2 := by
        nlinarith
      nlinarith
    nlinarith [mul_nonneg hAperm_pos.le hYA_nn, mul_pos hAA_pos hYperm_pos]
  refine ⟨?_, hstrict⟩
  intro a b hsupp
  by_contra hne
  have hab : a ≠ b := fun h => hne (by rw [h])
  let Y := blend A a b (1 / 2)
  have hYlt : A.permanent * (Y * Aᵀ).permanent < (A * Aᵀ).permanent * Y.permanent := by
    have h := hstrict a b hne
    rwa [← blend_half A a b] at h
  -- Show blend A a b t is doubly stochastic on (-ε, ε) for some ε > 0
  classical
  let posCols : Finset (Fin n) := Finset.univ.filter fun j => 0 < A a j
  have hpos_ne : posCols.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall0 : ∀ j : Fin n, A a j = 0 := by
      intro j
      have hnot : ¬ 0 < A a j := by
        intro hp
        have hm : j ∈ posCols := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩
        rw [hemp] at hm
        exact Finset.notMem_empty j hm
      linarith [hA.1 a j]
    have hsum := hA.2.1 a
    simp [hall0] at hsum
  let δ : ℝ := posCols.inf' hpos_ne fun j => min (A a j) (A b j)
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro j hj
    have ha_pos : 0 < A a j := (Finset.mem_filter.mp hj).2
    have hb_pos : 0 < A b j := by
      have hb_ne : A b j ≠ 0 := fun h => ha_pos.ne' ((hsupp j).mpr h)
      exact lt_of_le_of_ne (hA.1 b j) hb_ne.symm
    exact lt_min ha_pos hb_pos
  let ε : ℝ := min (δ / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
  have hAt_ds : ∀ t : ℝ, -ε < t → t < ε → IsDS (blend A a b t) := by
    intro t htlo hthi
    have hδ_le : ∀ j ∈ posCols, δ ≤ A a j ∧ δ ≤ A b j := by
      intro j hj
      have hinf : δ ≤ min (A a j) (A b j) := Finset.inf'_le _ hj
      exact ⟨hinf.trans (min_le_left _ _), hinf.trans (min_le_right _ _)⟩
    refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
    · simp only [blend, Matrix.of_apply]
      by_cases hia : i = a
      · subst hia
        rw [Equiv.swap_apply_left]
        by_cases hj : 0 < A i j
        · have hjmem : j ∈ posCols := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
          have ⟨h1, _⟩ := hδ_le j hjmem
          have h2 : A b j ≤ 1 := ds_entry_le_one hA b j
          have h3 : A i j ≤ 1 := ds_entry_le_one hA i j
          have h4 : 0 ≤ A b j := hA.1 b j
          have hε1 : ε ≤ δ / 2 := min_le_left _ _
          have hε2 : ε ≤ 1 / 2 := min_le_right _ _
          by_cases ht0 : 0 ≤ t
          · nlinarith
          · nlinarith
        · have ha0 : A i j = 0 := by linarith [hA.1 i j]
          have hb0 : A b j = 0 := (hsupp j).mp ha0
          rw [ha0, hb0]; ring_nf; linarith
      · by_cases hib : i = b
        · subst hib
          rw [Equiv.swap_apply_right]
          by_cases hj : 0 < A a j
          · have hjmem : j ∈ posCols := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
            have ⟨_, h1⟩ := hδ_le j hjmem
            have h2 : A a j ≤ 1 := ds_entry_le_one hA a j
            have h3 : A i j ≤ 1 := ds_entry_le_one hA i j
            have h4 : 0 ≤ A a j := hA.1 a j
            have hε1 : ε ≤ δ / 2 := min_le_left _ _
            have hε2 : ε ≤ 1 / 2 := min_le_right _ _
            by_cases ht0 : 0 ≤ t
            · nlinarith
            · nlinarith
          · have ha0 : A a j = 0 := by linarith [hA.1 a j]
            have hb0 : A i j = 0 := (hsupp j).mp ha0
            rw [ha0, hb0]; ring_nf; linarith
        · rw [Equiv.swap_apply_of_ne_of_ne hia hib]
          have : (1 - t) * A i j + t * A i j = A i j := by ring
          rw [this]
          exact hA.1 i j
    · simp only [blend, Matrix.of_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hA.2.1]
      ring
    · simp only [blend, Matrix.of_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Equiv.sum_comp (Equiv.swap a b) (fun i => A i j), hA.2.2 j]
      ring
  let F : ℝ → ℝ := fun t =>
    (A * Aᵀ).permanent * (blend A a b t).permanent ^ 2 -
      A.permanent ^ 2 * (blend A a b t * (blend A a b t)ᵀ).permanent
  have hF0 : F 0 = 0 := by
    simp only [F, blend_zero]
    ring
  have hFmin : IsLocalMin F 0 := by
    rw [IsLocalMin, IsMinFilter, Filter.eventually_iff_exists_mem]
    refine ⟨Set.Ioo (-ε) ε, Ioo_mem_nhds (by linarith) hε_pos, fun t ht => ?_⟩
    rw [hF0]
    have hle := hopt (blend A a b t) (hAt_ds t ht.1 ht.2)
    dsimp [F]
    linarith
  have hDerivA : HasDerivAt (fun t => (blend A a b t).permanent)
      (4 * (Y.permanent - A.permanent)) 0 := by
    have hfun : (fun t => (blend A a b t).permanent) =
        (fun t => A.permanent + (4 * t - 4 * t ^ 2) * (Y.permanent - A.permanent)) := by
      funext t
      rw [perm_blend_rows A hab t]
      ring
    rw [hfun]
    have h1 : HasDerivAt (fun t : ℝ => 4 * t) (4 * 1) 0 := (hasDerivAt_id (0 : ℝ)).const_mul 4
    have h2 : HasDerivAt (fun t : ℝ => 4 * t ^ 2) (4 * ((2 : ℕ) * (0 : ℝ) ^ 1)) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).const_mul 4
    have hpoly : HasDerivAt (fun t : ℝ => 4 * t - 4 * t ^ 2)
        (4 * 1 - 4 * ((2 : ℕ) * (0 : ℝ) ^ 1)) 0 := h1.sub h2
    have hfull : HasDerivAt
        (fun t : ℝ => A.permanent + (4 * t - 4 * t ^ 2) * (Y.permanent - A.permanent))
        (0 + (4 * 1 - 4 * ((2 : ℕ) * (0 : ℝ) ^ 1)) * (Y.permanent - A.permanent)) 0 :=
      (hasDerivAt_const (0 : ℝ) A.permanent).add (hpoly.mul_const (Y.permanent - A.permanent))
    have hval : 0 + (4 * 1 - 4 * ((2 : ℕ) * (0 : ℝ) ^ 1)) * (Y.permanent - A.permanent) =
        4 * (Y.permanent - A.permanent) := by ring
    rwa [hval] at hfull
  have hDerivA2 : HasDerivAt (fun t => (blend A a b t).permanent ^ 2)
      (2 * A.permanent * (4 * (Y.permanent - A.permanent))) 0 := by
    have hsq : HasDerivAt (fun t => (blend A a b t).permanent ^ 2)
        ((2 : ℕ) * (blend A a b 0).permanent ^ (2 - 1) * (4 * (Y.permanent - A.permanent))) 0 :=
      hDerivA.pow 2
    rw [blend_zero] at hsq
    have hval : ((2 : ℕ) : ℝ) * A.permanent ^ (2 - 1) * (4 * (Y.permanent - A.permanent)) =
        2 * A.permanent * (4 * (Y.permanent - A.permanent)) := by ring
    rwa [hval] at hsq
  have hDerivGram := hasDerivAt_perm_gram A hab
  have hDerivF : HasDerivAt F
      (8 * A.permanent * ((A * Aᵀ).permanent * Y.permanent - A.permanent * (Y * Aᵀ).permanent)) 0 := by
    have h1 : HasDerivAt (fun t => (A * Aᵀ).permanent * (blend A a b t).permanent ^ 2)
        ((A * Aᵀ).permanent * (2 * A.permanent * (4 * (Y.permanent - A.permanent)))) 0 :=
      hDerivA2.const_mul (A * Aᵀ).permanent
    have h2 : HasDerivAt (fun t => A.permanent ^ 2 * (blend A a b t * (blend A a b t)ᵀ).permanent)
        (A.permanent ^ 2 * (8 * ((Y * Aᵀ).permanent - (A * Aᵀ).permanent))) 0 :=
      hDerivGram.const_mul (A.permanent ^ 2)
    have hsub : HasDerivAt F
        ((A * Aᵀ).permanent * (2 * A.permanent * (4 * (Y.permanent - A.permanent))) -
          A.permanent ^ 2 * (8 * ((Y * Aᵀ).permanent - (A * Aᵀ).permanent))) 0 := h1.sub h2
    have hval : (A * Aᵀ).permanent * (2 * A.permanent * (4 * (Y.permanent - A.permanent))) -
        A.permanent ^ 2 * (8 * ((Y * Aᵀ).permanent - (A * Aᵀ).permanent)) =
        8 * A.permanent * ((A * Aᵀ).permanent * Y.permanent - A.permanent * (Y * Aᵀ).permanent) := by
      ring
    rwa [hval] at hsub
  have hzero := hFmin.hasDerivAt_eq_zero hDerivF
  nlinarith

end OMA.Proof_minc_gyires_H2

theorem OMA.solution :
    OMA.R_minc_gyires_permanent_ratio_inequality_R1_H2_R1_H2_R1.H2 :=
  OMA.Proof_minc_gyires_H2.prove_H2
