import OMAReductions.R_Superperfect_twoFivePerfect_R1_H2_R2

/-!
# A large power-of-two case of Ljunggren's square theorem

A scaled truncation of the central binomial series is integral. Its
square and the next square bound the geometric sum strictly.
-/

section

open Finset

private def b (i : ℕ) : ℚ := (i.centralBinom : ℚ) / 4 ^ i

/-- The normalized central binomial coefficients are signed binomial coefficients of `-1/2`,
so by Chu-Vandermonde they convolve to the constant sequence one. -/
private theorem b_convolution (n : ℕ) :
    ∑ p ∈ antidiagonal n, b p.1 * b p.2 = 1 := by
  have e (i : ℕ) : b i = (-1) ^ i * Ring.choose (-2⁻¹ : ℚ) i := by
    induction i with
    | zero => simp [b]
    | succ i ih =>
      have h := Ring.choose_smul_choose (-2⁻¹ : ℚ) i.le_succ
      simp at h
      have hi := congrArg ((↑) : ℕ → ℚ) (Nat.succ_mul_centralBinom_succ i)
      push_cast at hi
      unfold b at ih ⊢
      apply mul_left_cancel₀ i.cast_add_one_ne_zero
      linear_combination hi / 4 ^ i / 4 + (i + 2⁻¹) * ih + (-1) ^ i * h
  have h := Ring.add_choose_eq n (Commute.all (-2⁻¹ : ℚ) (-2⁻¹))
  rw [show (-2⁻¹ : ℚ) + -2⁻¹ = -1 by norm_num, Ring.choose_neg', Ring.multichoose_one,
    Units.smul_def, zsmul_one, Int.cast_negOnePow_natCast] at h
  rw [sum_congr rfl (g := fun p => (-1) ^ n * (Ring.choose (-2⁻¹ : ℚ) p.1 * Ring.choose (-2⁻¹) p.2))
    fun p hp => by rw [e, e, ← mem_antidiagonal.mp hp, pow_add, mul_mul_mul_comm],
    ← mul_sum, ← h, ← mul_pow]
  norm_num

theorem OMA.solution : OMA.R_Superperfect_twoFivePerfect_R1_H2_R2.H1 := by
  intro g r y hg hp ⟨m, hm⟩ hrg h
  have := hp.two_le
  have := Nat.le_of_dvd hg.pos hrg
  subst hm
  let x : ℚ := 2 ^ g
  have hx : 2 ≤ x := le_self_pow₀ one_le_two (by omega)
  have hb (i) : 0 ≤ b i := by unfold b; positivity
  let c (j : ℕ) : ℚ := ∑ p ∈ range m ×ˢ range m with m - p.1 + (m - p.2) = j, b p.1 * b p.2
  have hc (j) : 0 ≤ c j ∧ c j ≤ 1 := by
    refine ⟨sum_nonneg fun p _ => mul_nonneg (hb _) (hb _),
      (sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
        fun p _ _ => mul_nonneg (hb _) (hb _)).trans_eq (b_convolution (2 * m - j))⟩
    simp at hp ⊢
    omega
  let a : ℕ := ∑ i ∈ range m, i.centralBinom * 2 ^ (g * (m - i) - 2 * i)
  have ha : (a : ℚ) = ∑ i ∈ range m, b i * x ^ (m - i) := by
    rw [Nat.cast_sum]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    have hle : 2 * i ≤ g * (m - i) :=
      (show 2 * i ≤ g by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
    simp only [b, x, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    rw [pow_sub₀ _ two_ne_zero hle, pow_mul 2 2]
    ring
  have ha2 : ∑ j ∈ range (2 * m + 1), c j * x ^ j = a ^ 2 := by
    rw [ha, sq, sum_mul_sum, ← sum_product']
    refine .trans (sum_congr rfl fun j _ => ?_)
      (sum_fiberwise_of_maps_to (g := fun p => m - p.1 + (m - p.2)) (fun p _ => by simp; omega) _)
    refine (sum_mul ..).trans (sum_congr rfl fun p hp => ?_)
    rw [← (mem_filter.mp hp).2, pow_add, mul_mul_mul_comm]
  have hlo : ∑ j ∈ range (2 * m + 1), c j * x ^ j < ∑ j ∈ range (2 * m + 1), x ^ j := by
    refine sum_lt_sum (fun j _ => mul_le_of_le_one_left (by positivity) (hc j).2)
      ⟨0, by simp, ?_⟩
    have : c 0 = 0 := sum_eq_zero fun p hp => by
      simp at hp
      omega
    simp [this]
  have hhi : ∑ j ∈ range (2 * m + 1), (x ^ j - c j * x ^ j) ≤ ∑ j ∈ range (m + 1), x ^ j := by
    rw [← sum_subset (range_mono (by omega : m + 1 ≤ 2 * m + 1))]
    · exact sum_le_sum fun j _ => sub_le_self _ (mul_nonneg (hc j).1 (by positivity))
    · intro j hj hj'
      simp at hj hj'
      have : c j = 1 := by
        rw [← b_convolution (2 * m - j)]
        refine sum_congr ?_ fun _ _ => rfl
        ext p
        simp
        omega
      rw [this, one_mul, sub_self]
  have hgeo : ∑ j ∈ range (m + 1), x ^ j < 2 * x ^ m := by
    have := geom_sum_mul x (m + 1)
    rw [pow_succ] at this
    nlinarith [pow_pos (two_pos.trans_le hx) m]
  have hax : x ^ m ≤ a := by
    rw [ha]
    simpa [b] using single_le_sum (f := fun i => b i * x ^ (m - i))
      (fun i _ => mul_nonneg (hb i) (by positivity)) (mem_range.2 (show 0 < m by omega))
  have hS : ∑ j ∈ range (2 * m + 1), x ^ j = y ^ 2 := by
    dsimp [x]
    exact_mod_cast h
  rw [sum_sub_distrib, ha2] at hhi
  rw [ha2] at hlo
  exact Nat.not_exists_sq' (show a ^ 2 < y ^ 2 by qify; linarith)
    (show y ^ 2 < (a + 1) ^ 2 by qify; linarith) ⟨y, rfl⟩

end
