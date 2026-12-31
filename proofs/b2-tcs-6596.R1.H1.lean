import OMAReductions.R_b2_tcs_6596_R1

namespace OMA.P_b2_tcs_6596_R1_H1

open Finset
open scoped BigOperators

private lemma one_sub_inv_pow_le_half {q : ℕ} (hq : 2 ≤ q) :
    (((q : ℝ) - 1) / (q : ℝ)) ^ q ≤ (1 : ℝ) / 2 := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by positivity
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hbern : 1 + (q : ℝ) * (1 / ((q : ℝ) - 1)) ≤ (1 + 1 / ((q : ℝ) - 1)) ^ q := by
    have hnn : (0 : ℝ) ≤ 1 / ((q : ℝ) - 1) := by positivity
    have h := one_add_mul_le_pow (a := (1 : ℝ) / ((q : ℝ) - 1)) (by linarith) q
    linarith
  have h1 : 1 + 1 / ((q : ℝ) - 1) = (q : ℝ) / ((q : ℝ) - 1) := by
    field_simp
    ring
  have h2 : (2 : ℝ) ≤ ((q : ℝ) / ((q : ℝ) - 1)) ^ q := by
    rw [← h1]
    have hge1 : (1 : ℝ) ≤ (q : ℝ) * (1 / ((q : ℝ) - 1)) := by
      rw [mul_one_div, one_le_div hq1]
      linarith
    linarith
  have hinv : (((q : ℝ) - 1) / (q : ℝ)) ^ q * ((q : ℝ) / ((q : ℝ) - 1)) ^ q = 1 := by
    rw [← mul_pow]
    have : ((q : ℝ) - 1) / (q : ℝ) * ((q : ℝ) / ((q : ℝ) - 1)) = 1 := by field_simp
    rw [this, one_pow]
  have hpos : (0 : ℝ) < ((q : ℝ) / ((q : ℝ) - 1)) ^ q := by positivity
  nlinarith

private lemma ratio_pow_le_eight {q : ℕ} (hq : 2 ≤ q) :
    ((q : ℝ) / ((q : ℝ) - 1)) ^ q ≤ 8 := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by positivity
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  set r : ℕ := q / 2
  have hr_le : 2 * r ≤ q := Nat.mul_div_le q 2
  have hq_le : q ≤ 2 * r + 1 := by omega
  have hbase_eq : ((q : ℝ) - 1) / (q : ℝ) = 1 + (-(1 / (q : ℝ))) := by
    field_simp
    ring
  have hx_ge : (-2 : ℝ) ≤ -(1 / (q : ℝ)) := by
    have : (1 : ℝ) / (q : ℝ) ≤ 1 := by
      rw [div_le_one hq0]
      linarith
    linarith
  have hbern : 1 + (r : ℝ) * (-(1 / (q : ℝ))) ≤ (1 + (-(1 / (q : ℝ)))) ^ r := by
    have h := one_add_mul_le_pow (a := -(1 / (q : ℝ))) hx_ge r
    linarith
  have hhalf_r : (1 : ℝ) / 2 ≤ (((q : ℝ) - 1) / (q : ℝ)) ^ r := by
    rw [hbase_eq]
    have hr_real : (2 : ℝ) * (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hr_le
    have hdiv : (r : ℝ) / (q : ℝ) ≤ (1 : ℝ) / 2 := by
      rw [div_le_div_iff₀ hq0 (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hmul : (r : ℝ) * (-(1 / (q : ℝ))) = -((r : ℝ) / (q : ℝ)) := by ring
    linarith
  have hhalf_1 : (1 : ℝ) / 2 ≤ ((q : ℝ) - 1) / (q : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hq0]
    linarith
  have hle1 : ((q : ℝ) - 1) / (q : ℝ) ≤ 1 := by
    rw [div_le_one hq0]
    linarith
  have hnonneg : (0 : ℝ) ≤ ((q : ℝ) - 1) / (q : ℝ) := by positivity
  have hpow_ge : (1 : ℝ) / 8 ≤ (((q : ℝ) - 1) / (q : ℝ)) ^ (2 * r + 1) := by
    have h2r : (1 : ℝ) / 4 ≤ (((q : ℝ) - 1) / (q : ℝ)) ^ (2 * r) := by
      rw [pow_mul', sq]
      nlinarith
    rw [pow_succ]
    nlinarith
  have hmono : (((q : ℝ) - 1) / (q : ℝ)) ^ (2 * r + 1) ≤ (((q : ℝ) - 1) / (q : ℝ)) ^ q :=
    pow_le_pow_of_le_one hnonneg hle1 hq_le
  have hge8 : (1 : ℝ) / 8 ≤ (((q : ℝ) - 1) / (q : ℝ)) ^ q := le_trans hpow_ge hmono
  have hinv : (((q : ℝ) - 1) / (q : ℝ)) ^ q * ((q : ℝ) / ((q : ℝ) - 1)) ^ q = 1 := by
    rw [← mul_pow]
    have : ((q : ℝ) - 1) / (q : ℝ) * ((q : ℝ) / ((q : ℝ) - 1)) = 1 := by field_simp
    rw [this, one_pow]
  have hpos : (0 : ℝ) < ((q : ℝ) / ((q : ℝ) - 1)) ^ q := by positivity
  nlinarith

private lemma expect_pi_prod {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    (g : ι → α → ℝ) :
    (𝔼 x : ι → α, ∏ i : ι, g i (x i)) = ∏ i : ι, (𝔼 a : α, g i a) := by
  rw [Fintype.expect_eq_sum_div_card]
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Nat.cast_pow]
  congr 1
  exact (Fintype.prod_sum g).symm

private lemma expect_pi_prod_subset {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    [Nonempty α] (S : Finset ι) (g : ι → α → ℝ) :
    (𝔼 x : ι → α, ∏ i ∈ S, g i (x i)) = ∏ i ∈ S, (𝔼 a : α, g i a) := by
  have h := expect_pi_prod (fun i a => if i ∈ S then g i a else (1 : ℝ))
  have hl : (𝔼 x : ι → α, ∏ i : ι, (if i ∈ S then g i (x i) else (1 : ℝ))) =
      𝔼 x : ι → α, ∏ i ∈ S, g i (x i) := by
    apply expect_congr rfl
    intro x _
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  have hr : (∏ i : ι, (𝔼 a : α, if i ∈ S then g i a else (1 : ℝ))) =
      ∏ i ∈ S, (𝔼 a : α, g i a) := by
    have hstep : ∀ i : ι, (𝔼 a : α, if i ∈ S then g i a else (1 : ℝ)) =
        if i ∈ S then (𝔼 a : α, g i a) else 1 := by
      intro i
      by_cases hi : i ∈ S
      · simp [hi]
      · simp [hi]
    simp_rw [hstep, Finset.prod_ite_mem, Finset.univ_inter]
  rw [← hl, h, hr]

private lemma expect_sq_ge_sq_expect {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) :
    (𝔼 a : α, f a) ^ 2 ≤ 𝔼 a : α, (f a) ^ 2 := by
  set c := 𝔼 a : α, f a
  have h0 : (0 : ℝ) ≤ 𝔼 a : α, (f a - c) ^ 2 :=
    expect_nonneg fun _ _ => sq_nonneg _
  have hexp : (𝔼 a : α, (f a - c) ^ 2) = (𝔼 a : α, (f a) ^ 2) - c ^ 2 := by
    have h1 : ∀ a : α, (f a - c) ^ 2 = (f a) ^ 2 - 2 * c * f a + c ^ 2 := fun a => by ring
    simp_rw [h1]
    rw [expect_add_distrib, expect_sub_distrib, Fintype.expect_const]
    simp_rw [← mul_expect]
    change (𝔼 a : α, (f a) ^ 2) - 2 * c * c + c ^ 2 = (𝔼 a : α, (f a) ^ 2) - c ^ 2
    ring
  linarith

private lemma expect_sq_le_of_markov {α : Type} [Fintype α] [Nonempty α]
    (M : α → α → ℝ) (hnn : ∀ a b, 0 ≤ M a b)
    (hrow : ∀ a, (𝔼 b : α, M a b) = 1) (hcol : ∀ b, (𝔼 a : α, M a b) = 1)
    (f : α → ℝ) :
    (𝔼 a : α, (𝔼 b : α, M a b * f b) ^ 2) ≤ 𝔼 b : α, (f b) ^ 2 := by
  have hpt : ∀ a : α, (𝔼 b : α, M a b * f b) ^ 2 ≤ 𝔼 b : α, M a b * (f b) ^ 2 := by
    intro a
    set c := 𝔼 b : α, M a b * f b
    have h0 : (0 : ℝ) ≤ 𝔼 b : α, M a b * (f b - c) ^ 2 :=
      expect_nonneg fun b _ => mul_nonneg (hnn a b) (sq_nonneg _)
    have hexp : (𝔼 b : α, M a b * (f b - c) ^ 2) =
        (𝔼 b : α, M a b * (f b) ^ 2) - c ^ 2 := by
      have h1 : ∀ b : α, M a b * (f b - c) ^ 2 =
          M a b * (f b) ^ 2 - 2 * c * (M a b * f b) + c ^ 2 * M a b := fun b => by ring
      simp_rw [h1]
      rw [expect_add_distrib, expect_sub_distrib]
      simp_rw [← mul_expect, hrow a]
      change (𝔼 b : α, M a b * (f b) ^ 2) - 2 * c * c + c ^ 2 * 1 =
        (𝔼 b : α, M a b * (f b) ^ 2) - c ^ 2
      ring
    linarith
  calc (𝔼 a : α, (𝔼 b : α, M a b * f b) ^ 2)
      ≤ 𝔼 a : α, 𝔼 b : α, M a b * (f b) ^ 2 := expect_le_expect fun a _ => hpt a
    _ = 𝔼 b : α, 𝔼 a : α, M a b * (f b) ^ 2 := expect_comm ..
    _ = 𝔼 b : α, (f b) ^ 2 := by
        apply expect_congr rfl
        intro b _
        rw [← expect_mul, hcol b, one_mul]

private noncomputable def K₁ (q : ℕ) (a b : Fin q) : ℝ :=
  if a ≠ b then (q : ℝ) / ((q : ℝ) - 1) else 0

private noncomputable def K_B (q m : ℕ) (a b : Fin m → Fin q) : ℝ :=
  ∏ j : Fin m, K₁ q (a j) (b j)

private noncomputable def G₁ (q m : ℕ) (a b : Fin m → Fin q) : ℝ :=
  K_B q m a b - 1

private lemma K_B_eq (q m : ℕ) (a b : Fin m → Fin q) :
    K_B q m a b = if ∀ j, a j ≠ b j then ((q : ℝ) / ((q : ℝ) - 1)) ^ m else 0 := by
  unfold K_B K₁
  by_cases h : ∀ j, a j ≠ b j
  · rw [if_pos h]
    have h1 : ∀ j : Fin m, (if a j ≠ b j then (q : ℝ) / ((q : ℝ) - 1) else 0) =
        (q : ℝ) / ((q : ℝ) - 1) := fun j => if_pos (h j)
    simp_rw [h1]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [if_neg h]
    push Not at h
    obtain ⟨j, hj⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private lemma K₁_nonneg {q : ℕ} (hq : 2 ≤ q) (a b : Fin q) : 0 ≤ K₁ q a b := by
  unfold K₁
  split
  · have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    positivity
  · rfl

private lemma K₁_symm (q : ℕ) (a b : Fin q) : K₁ q a b = K₁ q b a := by
  unfold K₁
  by_cases h : a = b
  · simp [h]
  · simp [h, Ne.symm h]

private lemma expect_K₁_right {q : ℕ} (hq : 2 ≤ q) (a : Fin q) :
    (𝔼 b : Fin q, K₁ q a b) = 1 := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hq1 : (q : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  have hsum : (∑ b : Fin q, K₁ q a b) = (q : ℝ) := by
    unfold K₁
    have h1 : (∑ b : Fin q, if a ≠ b then (q : ℝ) / ((q : ℝ) - 1) else 0) =
        ∑ b ∈ (univ : Finset (Fin q)).erase a, ((q : ℝ) / ((q : ℝ) - 1)) := by
      rw [← Finset.sum_filter]
      congr 1
      ext b
      simp [ne_comm]
    rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    rw [hcast]
    field_simp
  rw [hsum, div_self hq0]

private lemma expect_K₁_left {q : ℕ} (hq : 2 ≤ q) (b : Fin q) :
    (𝔼 a : Fin q, K₁ q a b) = 1 := by
  simp_rw [K₁_symm]
  exact expect_K₁_right hq b

private lemma expect_K₁_mul {q : ℕ} (hq : 2 ≤ q) (f : Fin q → ℝ) (a : Fin q) :
    (𝔼 b : Fin q, K₁ q a b * f b) =
      (𝔼 b : Fin q, f b) - (1 / ((q : ℝ) - 1)) * (f a - 𝔼 b : Fin q, f b) := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hq1 : (q : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  have hsum : (∑ b : Fin q, K₁ q a b * f b) =
      ((q : ℝ) / ((q : ℝ) - 1)) * ((∑ b : Fin q, f b) - f a) := by
    have h1 : (∑ b : Fin q, K₁ q a b * f b) =
        ∑ b ∈ (univ : Finset (Fin q)).erase a, ((q : ℝ) / ((q : ℝ) - 1)) * f b := by
      have hite : ∀ b : Fin q, K₁ q a b * f b =
          if a ≠ b then ((q : ℝ) / ((q : ℝ) - 1)) * f b else 0 := by
        intro b
        unfold K₁
        split <;> simp
      simp_rw [hite, ← Finset.sum_filter]
      congr 1
      ext b
      simp [ne_comm]
    rw [h1, ← Finset.mul_sum]
    have herase : (∑ b ∈ (univ : Finset (Fin q)).erase a, f b) = (∑ b : Fin q, f b) - f a := by
      have := Finset.add_sum_erase (univ : Finset (Fin q)) f (Finset.mem_univ a)
      linarith
    rw [herase]
  rw [hsum]
  field_simp
  ring

private lemma K_B_nonneg {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (a b : Fin m → Fin q) :
    0 ≤ K_B q m a b :=
  Finset.prod_nonneg fun j _ => K₁_nonneg hq (a j) (b j)

private lemma expect_K_B_right {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (a : Fin m → Fin q) :
    (𝔼 b : Fin m → Fin q, K_B q m a b) = 1 := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  unfold K_B
  rw [expect_pi_prod (fun j c => K₁ q (a j) c)]
  simp_rw [expect_K₁_right hq]
  simp

private lemma expect_K_B_left {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (b : Fin m → Fin q) :
    (𝔼 a : Fin m → Fin q, K_B q m a b) = 1 := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  unfold K_B
  rw [expect_pi_prod (fun j c => K₁ q c (b j))]
  simp_rw [expect_K₁_left hq]
  simp

private lemma expect_G₁_right {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (a : Fin m → Fin q) :
    (𝔼 b : Fin m → Fin q, G₁ q m a b) = 0 := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  unfold G₁
  rw [expect_sub_distrib, expect_K_B_right hq, Fintype.expect_const, sub_self]

private lemma expect_G₁_left {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (b : Fin m → Fin q) :
    (𝔼 a : Fin m → Fin q, G₁ q m a b) = 0 := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  unfold G₁
  rw [expect_sub_distrib, expect_K_B_left hq, Fintype.expect_const, sub_self]

private lemma expect_G₁_sq {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (a : Fin m → Fin q) :
    (𝔼 b : Fin m → Fin q, (G₁ q m a b) ^ 2) = ((q : ℝ) / ((q : ℝ) - 1)) ^ m - 1 := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have hsq : ∀ b : Fin m → Fin q,
      (G₁ q m a b) ^ 2 = (((q : ℝ) / ((q : ℝ) - 1)) ^ m - 2) * K_B q m a b + 1 := by
    intro b
    unfold G₁
    rw [K_B_eq]
    split <;> ring
  simp_rw [hsq]
  rw [expect_add_distrib, ← mul_expect, expect_K_B_right hq, Fintype.expect_const]
  ring

private def finConsEquiv (α : Type) (m : ℕ) : α × (Fin m → α) ≃ (Fin (m + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv p := by
    ext
    · rfl
    · simp [Fin.tail]
  right_inv f := Fin.cons_self_tail f

private lemma expect_finSucc {α : Type} [Fintype α] (m : ℕ) (f : (Fin (m + 1) → α) → ℝ) :
    (𝔼 a : Fin (m + 1) → α, f a) = 𝔼 x : α, 𝔼 a' : Fin m → α, f (Fin.cons x a') := by
  have eq := Fintype.expect_equiv (finConsEquiv α m).symm f (fun p => f (Fin.cons p.1 p.2))
    (fun a => by simp [finConsEquiv, Fin.cons_self_tail])
  rw [eq, ← univ_product_univ, expect_product]

private lemma block_spectral_gap {q : ℕ} (hq : 2 ≤ q) :
    ∀ (m : ℕ) (f : (Fin m → Fin q) → ℝ),
      (𝔼 a : Fin m → Fin q, (𝔼 b : Fin m → Fin q, G₁ q m a b * f b) ^ 2) ≤
        (1 / ((q : ℝ) - 1)) ^ 2 * (𝔼 a : Fin m → Fin q, (f a - 𝔼 c : Fin m → Fin q, f c) ^ 2) := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  intro m
  induction m with
  | zero =>
    intro f
    have h0 : ∀ a b : Fin 0 → Fin q, G₁ q 0 a b = 0 := by
      intro a b
      simp [G₁, K_B]
    simp_rw [h0, zero_mul, Fintype.expect_const]
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num]
    exact mul_nonneg (sq_nonneg _) (expect_nonneg fun _ _ => sq_nonneg _)
  | succ m ih =>
    intro f
    set F : Fin q → (Fin m → Fin q) → ℝ := fun x a' => f (Fin.cons x a')
    set g : (Fin m → Fin q) → ℝ := fun a' => 𝔼 x : Fin q, F x a'
    set r : Fin q → (Fin m → Fin q) → ℝ := fun x a' => F x a' - g a'
    set μ : ℝ := 𝔼 c : Fin (m + 1) → Fin q, f c
    have hμ : μ = 𝔼 a' : Fin m → Fin q, g a' := by
      change (𝔼 c : Fin (m + 1) → Fin q, f c) = 𝔼 a' : Fin m → Fin q, 𝔼 x : Fin q, F x a'
      rw [expect_finSucc, expect_comm]
    have hr_mean : ∀ a' : Fin m → Fin q, (𝔼 x : Fin q, r x a') = 0 := by
      intro a'
      change (𝔼 x : Fin q, (F x a' - g a')) = 0
      rw [expect_sub_distrib, Fintype.expect_const, sub_self]
    have hK_step : ∀ x y : Fin q, ∀ a' b' : Fin m → Fin q,
        K_B q (m + 1) (Fin.cons x a') (Fin.cons y b') = K₁ q x y * K_B q m a' b' := by
      intro x y a' b'
      unfold K_B
      rw [Fin.prod_univ_succ]
      simp
    set A : (Fin m → Fin q) → ℝ := fun a' => 𝔼 b' : Fin m → Fin q, G₁ q m a' b' * g b'
    set B : Fin q → (Fin m → Fin q) → ℝ := fun x a' => 𝔼 b' : Fin m → Fin q, K_B q m a' b' * r x b'
    have hB_mean : ∀ a' : Fin m → Fin q, (𝔼 x : Fin q, B x a') = 0 := by
      intro a'
      change (𝔼 x : Fin q, 𝔼 b' : Fin m → Fin q, K_B q m a' b' * r x b') = 0
      rw [expect_comm]
      have h0 : ∀ b' : Fin m → Fin q, (𝔼 x : Fin q, K_B q m a' b' * r x b') = 0 := by
        intro b'
        rw [← mul_expect, hr_mean b', mul_zero]
      simp_rw [h0, Fintype.expect_const]
    have hstep_eval : ∀ x : Fin q, ∀ a' : Fin m → Fin q,
        (𝔼 b : Fin (m + 1) → Fin q, G₁ q (m + 1) (Fin.cons x a') b * f b) =
          A a' - (1 / ((q : ℝ) - 1)) * B x a' := by
      intro x a'
      have hG : ∀ b : Fin (m + 1) → Fin q,
          G₁ q (m + 1) (Fin.cons x a') b * f b =
            K_B q (m + 1) (Fin.cons x a') b * f b - f b := by
        intro b
        unfold G₁
        ring
      simp_rw [hG]
      rw [expect_sub_distrib, expect_finSucc]
      have hK_eval : (𝔼 y : Fin q, 𝔼 b' : Fin m → Fin q,
          K_B q (m + 1) (Fin.cons x a') (Fin.cons y b') * F y b') =
            (𝔼 b' : Fin m → Fin q, K_B q m a' b' * g b') -
              (1 / ((q : ℝ) - 1)) * B x a' := by
        simp_rw [hK_step]
        rw [expect_comm]
        have hinner : ∀ b' : Fin m → Fin q,
            (𝔼 y : Fin q, K₁ q x y * K_B q m a' b' * F y b') =
              K_B q m a' b' * g b' - (1 / ((q : ℝ) - 1)) * (K_B q m a' b' * r x b') := by
          intro b'
          have hmul : ∀ y : Fin q, K₁ q x y * K_B q m a' b' * F y b' =
              K_B q m a' b' * (K₁ q x y * F y b') := fun y => by ring
          simp_rw [hmul]
          rw [← mul_expect, expect_K₁_mul hq (fun y => F y b') x]
          change K_B q m a' b' * (g b' - (1 / ((q : ℝ) - 1)) * r x b') = _
          ring
        simp_rw [hinner]
        rw [expect_sub_distrib, ← mul_expect]
      change (𝔼 y : Fin q, 𝔼 b' : Fin m → Fin q,
        K_B q (m + 1) (Fin.cons x a') (Fin.cons y b') * F y b') - μ = _
      rw [hK_eval, hμ]
      have hA_eq : A a' = (𝔼 b' : Fin m → Fin q, K_B q m a' b' * g b') -
          (𝔼 b' : Fin m → Fin q, g b') := by
        unfold A G₁
        have hsub : ∀ b' : Fin m → Fin q, (K_B q m a' b' - 1) * g b' =
            K_B q m a' b' * g b' - g b' := fun _ => by ring
        simp_rw [hsub]
        rw [expect_sub_distrib]
      rw [hA_eq]
      ring
    have hlhs : (𝔼 a : Fin (m + 1) → Fin q, (𝔼 b : Fin (m + 1) → Fin q, G₁ q (m + 1) a b * f b) ^ 2) =
        (𝔼 a' : Fin m → Fin q, (A a') ^ 2) +
          (1 / ((q : ℝ) - 1)) ^ 2 * (𝔼 x : Fin q, 𝔼 a' : Fin m → Fin q, (B x a') ^ 2) := by
      rw [expect_finSucc]
      simp_rw [hstep_eval]
      rw [expect_comm]
      have hsq : ∀ a' : Fin m → Fin q,
          (𝔼 x : Fin q, (A a' - (1 / ((q : ℝ) - 1)) * B x a') ^ 2) =
            (A a') ^ 2 + (1 / ((q : ℝ) - 1)) ^ 2 * (𝔼 x : Fin q, (B x a') ^ 2) := by
        intro a'
        have hex : ∀ x : Fin q, (A a' - (1 / ((q : ℝ) - 1)) * B x a') ^ 2 =
            (A a') ^ 2 - (2 * A a' * (1 / ((q : ℝ) - 1))) * B x a' +
              (1 / ((q : ℝ) - 1)) ^ 2 * (B x a') ^ 2 := fun _ => by ring
        simp_rw [hex]
        rw [expect_add_distrib, expect_sub_distrib, Fintype.expect_const, ← mul_expect,
          ← mul_expect, hB_mean a']
        ring
      simp_rw [hsq]
      rw [expect_add_distrib, ← mul_expect]
      congr 2
      exact expect_comm ..
    have hA_le : (𝔼 a' : Fin m → Fin q, (A a') ^ 2) ≤
        (1 / ((q : ℝ) - 1)) ^ 2 * (𝔼 a' : Fin m → Fin q, (g a' - μ) ^ 2) := by
      rw [hμ]
      exact ih g
    have hB_le : (𝔼 x : Fin q, 𝔼 a' : Fin m → Fin q, (B x a') ^ 2) ≤
        𝔼 x : Fin q, 𝔼 a' : Fin m → Fin q, (r x a') ^ 2 := by
      apply expect_le_expect
      intro x _
      exact expect_sq_le_of_markov (K_B q m) (K_B_nonneg hq m)
        (expect_K_B_right hq m) (expect_K_B_left hq m) (r x)
    have hrhs : (𝔼 a : Fin (m + 1) → Fin q, (f a - μ) ^ 2) =
        (𝔼 a' : Fin m → Fin q, (g a' - μ) ^ 2) +
          (𝔼 x : Fin q, 𝔼 a' : Fin m → Fin q, (r x a') ^ 2) := by
      rw [expect_finSucc, expect_comm]
      have hsq : ∀ a' : Fin m → Fin q,
          (𝔼 x : Fin q, (F x a' - μ) ^ 2) = (g a' - μ) ^ 2 + 𝔼 x : Fin q, (r x a') ^ 2 := by
        intro a'
        have hex : ∀ x : Fin q, (F x a' - μ) ^ 2 =
            (g a' - μ) ^ 2 + (2 * (g a' - μ)) * r x a' + (r x a') ^ 2 := by
          intro x
          dsimp only [r]
          ring
        simp_rw [hex]
        rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const, ← mul_expect, hr_mean a']
        ring
      change (𝔼 a' : Fin m → Fin q, 𝔼 x : Fin q, (F x a' - μ) ^ 2) = _
      simp_rw [hsq]
      rw [expect_add_distrib]
      congr 1
      exact expect_comm ..
    rw [hlhs, hrhs]
    have hsq_nn : (0 : ℝ) ≤ (1 / ((q : ℝ) - 1)) ^ 2 := sq_nonneg _
    nlinarith

private lemma block_spectral_gap_l2 {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (f : (Fin m → Fin q) → ℝ) :
    (𝔼 a : Fin m → Fin q, (𝔼 b : Fin m → Fin q, G₁ q m a b * f b) ^ 2) ≤
      (1 / ((q : ℝ) - 1)) ^ 2 * (𝔼 a : Fin m → Fin q, (f a) ^ 2) := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  refine le_trans (block_spectral_gap hq m f) ?_
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  set c := 𝔼 a : Fin m → Fin q, f a
  have hexp : (𝔼 a : Fin m → Fin q, (f a - c) ^ 2) =
      (𝔼 a : Fin m → Fin q, (f a) ^ 2) - c ^ 2 := by
    have h1 : ∀ a, (f a - c) ^ 2 = (f a) ^ 2 - 2 * c * f a + c ^ 2 := fun _ => by ring
    simp_rw [h1]
    rw [expect_add_distrib, expect_sub_distrib, Fintype.expect_const]
    simp_rw [← mul_expect]
    change (𝔼 a : Fin m → Fin q, (f a) ^ 2) - 2 * c * c + c ^ 2 = _
    ring
  rw [hexp]
  nlinarith [sq_nonneg c]

private def piSplitEquiv {ι α : Type} [DecidableEq ι] (i₀ : ι) :
    (ι → α) ≃ α × ({i : ι // i ≠ i₀} → α) where
  toFun f := (f i₀, fun j => f j.1)
  invFun p i := if h : i = i₀ then p.1 else p.2 ⟨i, h⟩
  left_inv f := by
    funext i
    by_cases h : i = i₀
    · simp [h]
    · simp [h]
  right_inv p := by
    apply Prod.ext
    · simp
    · funext j
      simp [j.2]

private lemma expect_piSplit {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    (i₀ : ι) (f : (ι → α) → ℝ) :
    (𝔼 x : ι → α, f x) =
      𝔼 a : α, 𝔼 x' : ({i : ι // i ≠ i₀} → α), f ((piSplitEquiv i₀).symm (a, x')) := by
  have eq := Fintype.expect_equiv (piSplitEquiv (α := α) i₀) f
    (fun p => f ((piSplitEquiv i₀).symm p)) (fun x => by simp)
  rw [eq, ← univ_product_univ, expect_product]

private lemma tensor_spectral_gap {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    ∀ (k : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset ι), S.card = k →
      ∀ (v : (ι → Fin m → Fin q) → ℝ),
        (𝔼 x : ι → Fin m → Fin q,
          (𝔼 y : ι → Fin m → Fin q, (∏ i ∈ S, G₁ q m (x i) (y i)) * v y) ^ 2) ≤
          (1 / ((q : ℝ) - 1)) ^ (2 * k) * (𝔼 y : ι → Fin m → Fin q, (v y) ^ 2) := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  intro k
  induction k with
  | zero =>
    intro ι _ _ S hS v
    have hSe : S = ∅ := Finset.card_eq_zero.mp hS
    subst hSe
    simp only [Finset.prod_empty, one_mul, mul_zero, pow_zero, one_mul, Fintype.expect_const]
    exact expect_sq_ge_sq_expect v
  | succ k ih =>
    intro ι _ _ S hS v
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i₀, hi₀⟩ := hne
    let S' : Finset {i : ι // i ≠ i₀} := (S.erase i₀).attach.map
      ⟨fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩, fun a b h => by
        ext
        exact Subtype.mk.inj h⟩
    have hS'_card : S'.card = k := by
      simp [S', Finset.card_erase_of_mem hi₀, hS]
    have hprod_split : ∀ (a b : Fin m → Fin q) (x' y' : {i : ι // i ≠ i₀} → Fin m → Fin q),
        (∏ i ∈ S, G₁ q m ((piSplitEquiv i₀).symm (a, x') i) ((piSplitEquiv i₀).symm (b, y') i)) =
          G₁ q m a b * ∏ j ∈ S', G₁ q m (x' j) (y' j) := by
      intro a b x' y'
      rw [← Finset.mul_prod_erase S _ hi₀]
      congr 1
      · simp [piSplitEquiv]
      · rw [Finset.prod_map]
        rw [← Finset.prod_attach (S.erase i₀)]
        apply Finset.prod_congr rfl
        intro j _
        have hne' : j.1 ≠ i₀ := (Finset.mem_erase.mp j.2).1
        simp [piSplitEquiv, hne']
        rfl
    let H : ({i : ι // i ≠ i₀} → Fin m → Fin q) → (Fin m → Fin q) → ℝ :=
      fun x' b => 𝔼 y' : ({i : ι // i ≠ i₀} → Fin m → Fin q),
        (∏ j ∈ S', G₁ q m (x' j) (y' j)) * v ((piSplitEquiv i₀).symm (b, y'))
    have hstep : (𝔼 x : ι → Fin m → Fin q,
        (𝔼 y : ι → Fin m → Fin q, (∏ i ∈ S, G₁ q m (x i) (y i)) * v y) ^ 2) =
        𝔼 x' : ({i : ι // i ≠ i₀} → Fin m → Fin q),
          𝔼 a : Fin m → Fin q, (𝔼 b : Fin m → Fin q, G₁ q m a b * H x' b) ^ 2 := by
      rw [expect_piSplit i₀, expect_comm]
      apply expect_congr rfl
      intro x' _
      apply expect_congr rfl
      intro a _
      congr 1
      rw [expect_piSplit i₀]
      apply expect_congr rfl
      intro b _
      simp_rw [hprod_split, mul_assoc]
      rw [← mul_expect]
    rw [hstep]
    have h1 : (𝔼 x' : ({i : ι // i ≠ i₀} → Fin m → Fin q),
        𝔼 a : Fin m → Fin q, (𝔼 b : Fin m → Fin q, G₁ q m a b * H x' b) ^ 2) ≤
        (1 / ((q : ℝ) - 1)) ^ 2 *
          𝔼 b : Fin m → Fin q, 𝔼 x' : ({i : ι // i ≠ i₀} → Fin m → Fin q), (H x' b) ^ 2 := by
      have hcomm : (𝔼 b : Fin m → Fin q, 𝔼 x' : ({i : ι // i ≠ i₀} → Fin m → Fin q), (H x' b) ^ 2) =
          𝔼 x' : ({i : ι // i ≠ i₀} → Fin m → Fin q), 𝔼 b : Fin m → Fin q, (H x' b) ^ 2 :=
        expect_comm ..
      rw [hcomm, mul_expect]
      refine expect_le_expect fun x' _ => ?_
      exact block_spectral_gap_l2 hq m (H x')
    have h2 : (𝔼 b : Fin m → Fin q, 𝔼 x' : ({i : ι // i ≠ i₀} → Fin m → Fin q), (H x' b) ^ 2) ≤
        (1 / ((q : ℝ) - 1)) ^ (2 * k) * (𝔼 y : ι → Fin m → Fin q, (v y) ^ 2) := by
      rw [expect_piSplit i₀ (fun y => (v y) ^ 2), mul_expect]
      refine expect_le_expect fun b _ => ?_
      exact ih S' hS'_card (fun y' => v ((piSplitEquiv i₀).symm (b, y')))
    calc (𝔼 x' : ({i : ι // i ≠ i₀} → Fin m → Fin q),
            𝔼 a : Fin m → Fin q, (𝔼 b : Fin m → Fin q, G₁ q m a b * H x' b) ^ 2)
        ≤ (1 / ((q : ℝ) - 1)) ^ 2 *
            (𝔼 b : Fin m → Fin q, 𝔼 x' : ({i : ι // i ≠ i₀} → Fin m → Fin q), (H x' b) ^ 2) := h1
      _ ≤ (1 / ((q : ℝ) - 1)) ^ 2 *
            ((1 / ((q : ℝ) - 1)) ^ (2 * k) * (𝔼 y : ι → Fin m → Fin q, (v y) ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = (1 / ((q : ℝ) - 1)) ^ (2 * (k + 1)) * (𝔼 y : ι → Fin m → Fin q, (v y) ^ 2) := by
          rw [← mul_assoc, ← pow_add, show 2 + 2 * k = 2 * (k + 1) by omega]

private lemma bilinear_bound {q m t : ℕ} (hq : 2 ≤ q) (S : Finset (Fin t))
    (u v : (Fin t → Fin m → Fin q) → ℝ) (hu : ∀ x, |u x| ≤ 1) (hv : ∀ y, |v y| ≤ 1) :
    (𝔼 x : Fin t → Fin m → Fin q, 𝔼 y : Fin t → Fin m → Fin q,
      (∏ i ∈ S, G₁ q m (x i) (y i)) * (u x * v y)) ≤ (1 / ((q : ℝ) - 1)) ^ S.card := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have hq2r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  set f : (Fin t → Fin m → Fin q) → ℝ :=
    fun x => 𝔼 y : Fin t → Fin m → Fin q, (∏ i ∈ S, G₁ q m (x i) (y i)) * v y
  have hbilin : (𝔼 x : Fin t → Fin m → Fin q, 𝔼 y : Fin t → Fin m → Fin q,
      (∏ i ∈ S, G₁ q m (x i) (y i)) * (u x * v y)) =
      𝔼 x : Fin t → Fin m → Fin q, u x * f x := by
    apply expect_congr rfl
    intro x _
    have hre : ∀ y : Fin t → Fin m → Fin q,
        (∏ i ∈ S, G₁ q m (x i) (y i)) * (u x * v y) =
          u x * ((∏ i ∈ S, G₁ q m (x i) (y i)) * v y) := fun _ => by ring
    simp_rw [hre]
    rw [← mul_expect]
  have hu2 : (𝔼 x : Fin t → Fin m → Fin q, (u x) ^ 2) ≤ 1 := by
    refine expect_le univ_nonempty fun x _ => ?_
    have h1 := hu x
    rw [abs_le] at h1
    nlinarith
  have hv2 : (𝔼 y : Fin t → Fin m → Fin q, (v y) ^ 2) ≤ 1 := by
    refine expect_le univ_nonempty fun y _ => ?_
    have h1 := hv y
    rw [abs_le] at h1
    nlinarith
  set ρ : ℝ := (1 / ((q : ℝ) - 1)) ^ S.card
  have hρ_pos : 0 < ρ := by positivity
  have hf2 : (𝔼 x : Fin t → Fin m → Fin q, (f x) ^ 2) ≤ ρ ^ 2 := by
    have hgap := tensor_spectral_gap hq m S.card S rfl v
    have hpow : (1 / ((q : ℝ) - 1)) ^ (2 * S.card) = ρ ^ 2 := by
      dsimp only [ρ]
      rw [mul_comm, pow_mul]
    rw [hpow] at hgap
    exact le_trans hgap (by nlinarith [sq_nonneg ρ])
  rw [hbilin]
  have hpt : ∀ x : Fin t → Fin m → Fin q,
      2 * ρ * (u x * f x) ≤ ρ ^ 2 * (u x) ^ 2 + (f x) ^ 2 := fun x => by
    nlinarith [sq_nonneg (ρ * u x - f x)]
  have hE : 2 * ρ * (𝔼 x : Fin t → Fin m → Fin q, u x * f x) ≤
      ρ ^ 2 * (𝔼 x : Fin t → Fin m → Fin q, (u x) ^ 2) +
        (𝔼 x : Fin t → Fin m → Fin q, (f x) ^ 2) := by
    rw [mul_expect, mul_expect, ← expect_add_distrib]
    exact expect_le_expect fun x _ => hpt x
  nlinarith

end OMA.P_b2_tcs_6596_R1_H1

open Finset
open scoped BigOperators
open OMA.P_b2_tcs_6596_R1_H1

theorem OMA.solution : OMA.R_b2_tcs_6596_R1.H1 := by
  intro h hh b
  refine ⟨2 ^ (64 * (6 + b * h)) + 1, ?_⟩
  intro q hqQ hq2 t ht
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have hq0 : (0 : ℝ) < (q : ℝ) := by positivity
  have hq2r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  set n : ℕ := 2 ^ (h * t)
  set m : ℕ := 4 * h * q
  set D : ℝ := 32 * (2 : ℝ) ^ t
  let G : (Fin t → Fin m → Fin q) → (Fin t → Fin m → Fin q) → Fin t → ℝ :=
    fun x y i => (if ∀ j, x i j ≠ y i j then ((q : ℝ) / ((q : ℝ) - 1)) ^ m else 0) - 1
  let W : Finset (Fin t) → (Fin t → Fin m → Fin q) → (Fin t → Fin m → Fin q) → ℝ :=
    fun S x y => ∏ i ∈ S, G x y i
  have hG_eq : ∀ x y i, G x y i = G₁ q m (x i) (y i) := by
    intro x y i
    dsimp only [G, G₁]
    rw [K_B_eq]
  have hW_eq : ∀ S x y, W S x y = ∏ i ∈ S, G₁ q m (x i) (y i) := by
    intro S x y
    dsimp only [W]
    apply Finset.prod_congr rfl
    intro i _
    exact hG_eq x y i
  -- Part 1: (n:ℝ)^2 * Pr[∀ i j, x i j ≠ y i j] ≤ 1/12
  have hpart1 : (n : ℝ) ^ 2 *
      (𝔼 x : Fin t → Fin m → Fin q, 𝔼 y : Fin t → Fin m → Fin q,
        if ∀ i j, x i j ≠ y i j then (1 : ℝ) else 0) ≤ 1 / 12 := by
    have hind : ∀ x y : Fin t → Fin m → Fin q,
        (if ∀ i j, x i j ≠ y i j then (1 : ℝ) else 0) =
          ∏ i : Fin t, ∏ j : Fin m, (if x i j ≠ y i j then (1 : ℝ) else 0) := by
      intro x y
      by_cases hne : ∀ i j, x i j ≠ y i j
      · simp [hne]
      · rw [if_neg hne]
        push Not at hne
        obtain ⟨i, j, hij⟩ := hne
        exact (Finset.prod_eq_zero (Finset.mem_univ i)
          (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hij]))).symm
    have h1cell : ∀ a : Fin q,
        (𝔼 c : Fin q, if a ≠ c then (1 : ℝ) else 0) = ((q : ℝ) - 1) / (q : ℝ) := by
      intro a
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
      have hs : (∑ c : Fin q, if a ≠ c then (1 : ℝ) else 0) = ((q - 1 : ℕ) : ℝ) := by
        have h1 : (∑ c : Fin q, if a ≠ c then (1 : ℝ) else 0) =
            ∑ _c ∈ (univ : Finset (Fin q)).erase a, (1 : ℝ) := by
          rw [← Finset.sum_filter]
          congr 1
          ext c
          simp [ne_comm]
        rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [hs, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    have hprob : (𝔼 x : Fin t → Fin m → Fin q, 𝔼 y : Fin t → Fin m → Fin q,
        if ∀ i j, x i j ≠ y i j then (1 : ℝ) else 0) =
        (((q : ℝ) - 1) / (q : ℝ)) ^ (m * t) := by
      simp_rw [hind]
      have hinner : ∀ x : Fin t → Fin m → Fin q,
          (𝔼 y : Fin t → Fin m → Fin q,
            ∏ i : Fin t, ∏ j : Fin m, if x i j ≠ y i j then (1 : ℝ) else 0) =
            (((q : ℝ) - 1) / (q : ℝ)) ^ (m * t) := by
        intro x
        rw [expect_pi_prod (fun (i : Fin t) (yi : Fin m → Fin q) =>
          ∏ j : Fin m, if x i j ≠ yi j then (1 : ℝ) else 0)]
        have hblk : ∀ i : Fin t,
            (𝔼 yi : Fin m → Fin q, ∏ j : Fin m, if x i j ≠ yi j then (1 : ℝ) else 0) =
              (((q : ℝ) - 1) / (q : ℝ)) ^ m := by
          intro i
          rw [expect_pi_prod (fun (j : Fin m) (c : Fin q) => if x i j ≠ c then (1 : ℝ) else 0)]
          simp_rw [h1cell]
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        simp_rw [hblk]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
      simp_rw [hinner, Fintype.expect_const]
    rw [hprob]
    have hle : (((q : ℝ) - 1) / (q : ℝ)) ^ (m * t) ≤ ((1 : ℝ) / 2) ^ (4 * h * t) := by
      have hexp : m * t = q * (4 * h * t) := by dsimp only [m]; ring
      rw [hexp, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (one_sub_inv_pow_le_half hq2) _
    have hn_cast : (n : ℝ) ^ 2 = (2 : ℝ) ^ (2 * h * t) := by
      dsimp only [n]
      push_cast
      rw [← pow_mul]
      congr 1
      ring
    rw [hn_cast]
    calc (2 : ℝ) ^ (2 * h * t) * (((q : ℝ) - 1) / (q : ℝ)) ^ (m * t)
        ≤ (2 : ℝ) ^ (2 * h * t) * ((1 : ℝ) / 2) ^ (4 * h * t) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ((1 : ℝ) / 2) ^ (2 * h * t) := by
          rw [show 4 * h * t = 2 * h * t + 2 * h * t by ring, pow_add, ← mul_assoc, ← mul_pow]
          norm_num
      _ ≤ ((1 : ℝ) / 2) ^ 16 := by
          apply pow_le_pow_of_le_one (by positivity) (by norm_num)
          nlinarith
      _ ≤ 1 / 12 := by norm_num
  -- Part 2: 𝔼 x, 𝔼 y, P x y = 1
  have hpart2 : (𝔼 x : Fin t → Fin m → Fin q, 𝔼 y : Fin t → Fin m → Fin q,
      ∏ i : Fin t, (1 + G x y i)) = 1 := by
    have hinner : ∀ x : Fin t → Fin m → Fin q,
        (𝔼 y : Fin t → Fin m → Fin q, ∏ i : Fin t, (1 + G x y i)) = 1 := by
      intro x
      have h1G : ∀ y i, 1 + G x y i = K_B q m (x i) (y i) := by
        intro y i
        rw [hG_eq]
        unfold G₁
        ring
      simp_rw [h1G]
      rw [expect_pi_prod]
      simp_rw [expect_K_B_right hq2 m]
      simp
    simp_rw [hinner, Fintype.expect_const]
  refine ⟨hpart1, hpart2, ?_⟩
  intro S hSne
  constructor
  · -- Part 3: Small S (64 * S.card ≤ t)
    intro hsmall
    have hmy : ∀ x : Fin t → Fin m → Fin q, (𝔼 y, W S x y) = 0 := by
      intro x
      simp_rw [hW_eq]
      rw [expect_pi_prod_subset S (fun i b => G₁ q m (x i) b)]
      obtain ⟨i₀, hi₀⟩ := hSne
      exact Finset.prod_eq_zero hi₀ (expect_G₁_right hq2 m (x i₀))
    have hmx : ∀ y : Fin t → Fin m → Fin q, (𝔼 x, W S x y) = 0 := by
      intro y
      simp_rw [hW_eq]
      rw [expect_pi_prod_subset S (fun i a => G₁ q m a (y i))]
      obtain ⟨i₀, hi₀⟩ := hSne
      exact Finset.prod_eq_zero hi₀ (expect_G₁_left hq2 m (y i₀))
    refine ⟨hmy, hmx, ?_⟩
    have hvar : (𝔼 x : Fin t → Fin m → Fin q, 𝔼 y : Fin t → Fin m → Fin q, (W S x y) ^ 2) =
        (((q : ℝ) / ((q : ℝ) - 1)) ^ m - 1) ^ S.card := by
      have hinner : ∀ x : Fin t → Fin m → Fin q,
          (𝔼 y : Fin t → Fin m → Fin q, (W S x y) ^ 2) =
            (((q : ℝ) / ((q : ℝ) - 1)) ^ m - 1) ^ S.card := by
        intro x
        simp_rw [hW_eq, ← Finset.prod_pow]
        rw [expect_pi_prod_subset S (fun i b => (G₁ q m (x i) b) ^ 2)]
        simp_rw [expect_G₁_sq hq2 m]
        rw [Finset.prod_const]
      simp_rw [hinner, Fintype.expect_const]
    rw [hvar]
    have hbase : ((q : ℝ) / ((q : ℝ) - 1)) ^ m - 1 ≤ (2 : ℝ) ^ (12 * h) := by
      have hle8 : ((q : ℝ) / ((q : ℝ) - 1)) ^ m ≤ (2 : ℝ) ^ (12 * h) := by
        have hm_eq : m = q * (4 * h) := by dsimp only [m]; ring
        rw [hm_eq, pow_mul]
        calc (((q : ℝ) / ((q : ℝ) - 1)) ^ q) ^ (4 * h)
            ≤ (8 : ℝ) ^ (4 * h) := pow_le_pow_left₀ (by positivity) (ratio_pow_le_eight hq2) _
          _ = (2 : ℝ) ^ (12 * h) := by
              rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]
              congr 1
              ring
      linarith
    have hbase_nn : (0 : ℝ) ≤ ((q : ℝ) / ((q : ℝ) - 1)) ^ m - 1 := by
      have : (1 : ℝ) ≤ (q : ℝ) / ((q : ℝ) - 1) := by
        rw [one_le_div hq1]
        linarith
      have : (1 : ℝ) ≤ ((q : ℝ) / ((q : ℝ) - 1)) ^ m := one_le_pow₀ this
      linarith
    have hvar_le : (((q : ℝ) / ((q : ℝ) - 1)) ^ m - 1) ^ S.card ≤ (2 : ℝ) ^ (12 * h * S.card) := by
      calc (((q : ℝ) / ((q : ℝ) - 1)) ^ m - 1) ^ S.card
          ≤ ((2 : ℝ) ^ (12 * h)) ^ S.card := pow_le_pow_left₀ hbase_nn hbase _
        _ = (2 : ℝ) ^ (12 * h * S.card) := by rw [← pow_mul]
    have hD2 : D ^ 2 = (2 : ℝ) ^ (10 + 2 * t) := by
      dsimp only [D]
      rw [mul_pow, show (32 : ℝ) ^ 2 = (2 : ℝ) ^ 10 by norm_num, ← pow_mul, ← pow_add]
      congr 1
      ring
    have hn2 : (n : ℝ) ^ 2 = (2 : ℝ) ^ (2 * h * t) := by
      dsimp only [n]
      push_cast
      rw [← pow_mul]
      congr 1
      ring
    have hexp_le : 10 + 2 * t + 12 * h * S.card ≤ 2 * h * t := by
      have hSc : 1 ≤ S.card := Finset.card_pos.mpr hSne
      have ht64 : 64 ≤ t := by omega
      have hmul : 64 * (10 + 2 * t + 12 * h * S.card) ≤ 64 * (2 * h * t) := by
        nlinarith
      omega
    rw [hD2, hn2]
    calc (2 : ℝ) ^ (10 + 2 * t) * (((q : ℝ) / ((q : ℝ) - 1)) ^ m - 1) ^ S.card
        ≤ (2 : ℝ) ^ (10 + 2 * t) * (2 : ℝ) ^ (12 * h * S.card) :=
          mul_le_mul_of_nonneg_left hvar_le (by positivity)
      _ = (2 : ℝ) ^ (10 + 2 * t + 12 * h * S.card) := by rw [← pow_add]
      _ ≤ (2 : ℝ) ^ (2 * h * t) := pow_le_pow_right₀ (by norm_num) hexp_le
  · -- Part 4: Large S (t < 64 * S.card)
    intro hlarge u v hu hv
    have hcs : (𝔼 x : Fin t → Fin m → Fin q, 𝔼 y : Fin t → Fin m → Fin q,
        W S x y * (u x * v y)) ≤ (1 / ((q : ℝ) - 1)) ^ S.card := by
      simp_rw [hW_eq]
      exact bilinear_bound hq2 S u v hu hv
    have hDn : D * (n : ℝ) ^ b ≤ ((q : ℝ) - 1) ^ S.card := by
      have hDn_eq : D * (n : ℝ) ^ b = (2 : ℝ) ^ (5 + t + h * t * b) := by
        dsimp only [D, n]
        push_cast
        rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
      rw [hDn_eq]
      have hq_ge : (2 : ℝ) ^ (64 * (6 + b * h)) ≤ (q : ℝ) - 1 := by
        have hnat : 2 ^ (64 * (6 + b * h)) ≤ q - 1 := by omega
        have hcast : ((2 ^ (64 * (6 + b * h)) : ℕ) : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at hcast
        exact hcast
      have hexp : 5 + t + h * t * b ≤ 64 * (6 + b * h) * S.card := by
        have ht1 : 1 ≤ t := ht
        have h6 : 5 + t + h * t * b ≤ (6 + b * h) * t := by nlinarith
        have h64 : (6 + b * h) * t ≤ (6 + b * h) * (64 * S.card) :=
          Nat.mul_le_mul_left (6 + b * h) (le_of_lt hlarge)
        calc 5 + t + h * t * b
            ≤ (6 + b * h) * t := h6
          _ ≤ (6 + b * h) * (64 * S.card) := h64
          _ = 64 * (6 + b * h) * S.card := by ring
      calc (2 : ℝ) ^ (5 + t + h * t * b)
          ≤ (2 : ℝ) ^ (64 * (6 + b * h) * S.card) := pow_le_pow_right₀ (by norm_num) hexp
        _ = ((2 : ℝ) ^ (64 * (6 + b * h))) ^ S.card := by rw [pow_mul]
        _ ≤ ((q : ℝ) - 1) ^ S.card := pow_le_pow_left₀ (by positivity) hq_ge _
    have hmul_le : D * (n : ℝ) ^ b *
        (𝔼 x : Fin t → Fin m → Fin q, 𝔼 y : Fin t → Fin m → Fin q, W S x y * (u x * v y)) ≤
        D * (n : ℝ) ^ b * (1 / ((q : ℝ) - 1)) ^ S.card :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    have hprod_le : D * (n : ℝ) ^ b * (1 / ((q : ℝ) - 1)) ^ S.card ≤ 1 := by
      rw [one_div, inv_pow]
      have hpos : (0 : ℝ) < ((q : ℝ) - 1) ^ S.card := by positivity
      calc D * (n : ℝ) ^ b * (((q : ℝ) - 1) ^ S.card)⁻¹
          ≤ ((q : ℝ) - 1) ^ S.card * (((q : ℝ) - 1) ^ S.card)⁻¹ :=
            mul_le_mul_of_nonneg_right hDn (by positivity)
        _ = 1 := mul_inv_cancel₀ (ne_of_gt hpos)
    exact le_trans hmul_le hprod_le
