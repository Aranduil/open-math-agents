import OMAStatements.S_mo_121037_c2

namespace OMA.P_mo_121037_c2

open scoped Pointwise
open OMA.S_mo_121037_c2 Filter

theorem ev_mul_le (K a b : ℝ) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, K * (n : ℝ) ^ a < (n : ℝ) ^ b := by
  filter_upwards [((tendsto_rpow_atTop (sub_pos.2 hab)).comp
    tendsto_natCast_atTop_atTop).eventually_gt_atTop K, eventually_gt_atTop 0] with n h1 h2
  have h0 : (0 : ℝ) < n := Nat.cast_pos.2 h2
  rwa [Function.comp_apply, Real.rpow_sub h0, lt_div_iff₀ (Real.rpow_pos_of_pos h0 a)] at h1

theorem dig (m x y k l : ℤ) (h1 : k - l < m) (h2 : l - k < m) (h : m * x + k = m * y + l) :
    x = y ∧ k = l := by
  obtain rfl : k = l := sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd ⟨y - x, by linear_combination h⟩
    (abs_sub_lt_iff.2 ⟨h1, h2⟩))
  exact ⟨mul_left_cancel₀ (show m ≠ 0 by omega) (add_right_cancel h), rfl⟩

theorem both (G : Finset ℤ → Finset ℤ) (h : ℕ) (hh : 0 < h) (α γ β : ℝ) (h0 : 0 ≤ α)
    (hαγ : α < γ) (hγ : γ ≤ 1) (hmono : Monotone G)
    (h1 : ∀ A : Finset ℤ, (G A).card * A.card ≤ A.card ^ h)
    (h2 : ∀ n : ℕ, G (Finset.Icc 1 (n : ℤ)) ⊆ Finset.Icc 1 (2 * n))
    (h3 : ∀ (m : ℕ) (B : Finset ℤ), (∀ i < h, ∀ a ∈ Finset.Icc (1 : ℤ) m, (m : ℤ) ^ i * a ∈ B) →
      ∃ s : Finset ℤ, m ^ h ≤ s.card * m ∧ ∀ x ∈ s, (m : ℤ) * x ∈ G B) :
    PowerBound (fun A => G A - A) α γ β ↔ min 1 ((h : ℝ) * γ) ≤ β := by
  refine ⟨fun ⟨C, hC⟩ => ?_, fun hβ => ⟨3, fun n hn A hA _ hc => ?_⟩⟩
  · by_contra! hcon
    have hhpos : (0 : ℝ) < h := Nat.cast_pos.2 hh
    obtain ⟨φ, ht1, ht2⟩ := exists_between
      (max_lt (lt_min one_pos (mul_pos hhpos (h0.trans_lt hαγ))) hcon)
    obtain ⟨hφ0, hφβ⟩ := max_lt_iff.1 ht1
    obtain ⟨hφ1, hφγ⟩ := lt_min_iff.1 ht2
    set θ := φ / h
    obtain ⟨n, e1, e2, e3, hn⟩ := ((ev_mul_le (C * 2 ^ h) β φ hφβ).and
      ((ev_mul_le h θ γ ((div_lt_iff₀' hhpos).2 hφγ)).and
      ((ev_mul_le 2 α γ hαγ).and (eventually_ge_atTop 1)))).exists
    have hn1 : (1 : ℝ) ≤ n := mod_cast hn
    have hpow : ((n : ℝ) ^ θ) ^ h = (n : ℝ) ^ φ := by
      rw [← Real.rpow_mul_natCast n.cast_nonneg, div_mul_cancel₀ φ hhpos.ne']
    set m := ⌊(n : ℝ) ^ θ⌋₊
    have hm1 : 1 ≤ m := Nat.le_floor (by simpa using Real.one_le_rpow hn1 (div_pos hφ0 hhpos).le)
    have hm' : (1 : ℤ) ≤ m := mod_cast hm1
    have hmle : (m : ℝ) ≤ (n : ℝ) ^ θ := Nat.floor_le (by positivity)
    have hmgt : (n : ℝ) ^ θ < m + 1 := Nat.lt_floor_add_one _
    have hmn : (m : ℤ) ^ h ≤ n := by
      exact_mod_cast (((pow_le_pow_left₀ (by positivity) hmle h).trans_eq hpow).trans
        (Real.rpow_le_rpow_of_exponent_le hn1 hφ1.le)).trans_eq (Real.rpow_one _)
    set B := (Finset.range h ×ˢ Finset.Icc (1 : ℤ) m).image (fun p => (m : ℤ) ^ p.1 * p.2)
    have hB : ∀ i < h, ∀ a ∈ Finset.Icc (1 : ℤ) m, (m : ℤ) ^ i * a ∈ B := fun i hi a ha =>
      Finset.mem_image.2 ⟨(i, a), Finset.mk_mem_product (Finset.mem_range.2 hi) ha, rfl⟩
    have hBn : B ⊆ Finset.Icc 1 (n : ℤ) := Finset.image_subset_iff.2 fun p hp => by
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp ⊢
      refine ⟨one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm') hp.2.1, le_trans ?_ hmn⟩
      refine le_trans ?_ (pow_le_pow_right₀ hm' hp.1)
      rw [pow_succ]; gcongr; exact hp.2.2
    have hBγ : (B.card : ℝ) ≤ (n : ℝ) ^ γ := by
      have : (B.card : ℝ) ≤ h * m := mod_cast (Finset.card_image_le.trans (by simp) : B.card ≤ h * m)
      have : (h : ℝ) * m ≤ h * (n : ℝ) ^ θ := by gcongr
      linarith
    obtain ⟨A, hA1, hA2, hA3⟩ := Finset.exists_subsuperset_card_eq hBn (Nat.le_floor hBγ)
      (show ⌊(n : ℝ) ^ γ⌋₊ ≤ _ by
        simpa using Nat.floor_le_of_le (Real.rpow_le_self_of_one_le hn1 hγ))
    have key := hC n hn A hA2
      (by rw [hA3]; linarith [Nat.lt_floor_add_one ((n : ℝ) ^ γ), Real.one_le_rpow hn1 h0])
      (by rw [hA3]; exact Nat.floor_le (by positivity))
    obtain ⟨s, hs, hsB⟩ := h3 m B hB
    have hc : s.card * m ≤ (G B - B).card := by
      refine le_trans (by simp) (Finset.card_le_card_of_injOn (s := s ×ˢ Finset.Icc (1 : ℤ) m)
        (fun p => m * p.1 - p.2) (fun p hp => Finset.sub_mem_sub (hsB _ (Finset.mem_product.1 hp).1)
          (by simpa using hB 0 hh _ (Finset.mem_product.1 hp).2)) ?_)
      rintro ⟨a, b⟩ hp ⟨c, d⟩ hq e
      simp at hp hq
      obtain ⟨h4, h5⟩ := dig m a c (-b) (-d) (by omega) (by omega) e
      rw [h4, neg_inj.1 h5]
    have h5 : (m : ℝ) ^ h ≤ C * (n : ℝ) ^ β := le_trans (mod_cast (hs.trans (hc.trans
      (Finset.card_le_card (Finset.sub_subset_sub (hmono hA1) hA1))))) key
    have h6 : (n : ℝ) ^ φ ≤ (2 * m) ^ h := by
      have : (1 : ℝ) ≤ m := mod_cast hm1
      rw [← hpow]; gcongr; linarith
    rw [mul_pow] at h6
    linarith [h6.trans (mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 2 ^ h))]
  · have hn1 : (1 : ℝ) ≤ n := mod_cast hn
    rcases min_le_iff.1 hβ with hb | hb <;> have h6 := Real.rpow_le_rpow_of_exponent_le hn1 hb
    · have hr : G A - A ⊆ Finset.Icc (1 - (n : ℤ)) (2 * n) := Finset.sub_subset_iff.2 fun x hx a ha => by
        have := h2 n (hmono hA hx)
        have := hA ha
        simp at *; omega
      have : (G A - A).card ≤ 3 * n := (Finset.card_le_card hr).trans (by rw [Int.card_Icc]; omega)
      have : ((G A - A).card : ℝ) ≤ 3 * n := mod_cast this
      rw [Real.rpow_one] at h6
      linarith
    · have h4 : (A.card : ℝ) ^ h ≤ (n : ℝ) ^ ((h : ℝ) * γ) := by
        rw [mul_comm, Real.rpow_mul_natCast n.cast_nonneg]; gcongr
      have : ((G A - A).card : ℝ) ≤ (A.card : ℝ) ^ h := mod_cast Finset.card_sub_le.trans (h1 A)
      have : (0 : ℝ) ≤ (n : ℝ) ^ β := by positivity
      linarith

end OMA.P_mo_121037_c2

open Pointwise OMA.P_mo_121037_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_121037_c2.main := by
  intro α γ β h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast both (fun A => A) 2 two_pos α γ β h0 h1 h2 monotone_id (fun A => (sq _).ge)
      (fun n => Finset.Icc_subset_Icc_right (by omega)) fun m B hB =>
      ⟨Finset.Icc 1 (m : ℤ), by simp [sq], fun x hx => by simpa using hB 1 one_lt_two x hx⟩
  · refine mod_cast both (fun A => A + A) 3 three_pos α γ β h0 h1 h2
      (fun A B h => Finset.add_subset_add h h)
      (fun A => (Nat.mul_le_mul_right _ Finset.card_add_le).trans_eq (by ring))
      (fun n => Finset.add_subset_iff.2 fun a ha b hb => by simp at *; omega) fun m B hB => ?_
    refine ⟨Finset.image₂ (fun a b => (m : ℤ) * a + b) (Finset.Icc 1 (m : ℤ))
      (Finset.Icc 1 (m : ℤ)), ?_, Finset.forall_mem_image₂.2 fun a ha b hb =>
      Finset.mem_add.2 ⟨_, hB 2 (by norm_num) a ha, _, hB 1 (by norm_num) b hb, by ring⟩⟩
    rw [Finset.card_image₂_iff.2 fun p hp q hq e => ?_]
    · simp [pow_succ]
    · simp [Prod.le_def] at hp hq
      exact Prod.ext_iff.2 (dig m p.1 q.1 p.2 q.2 (by omega) (by omega) e)
  · exact_mod_cast both (fun A => A.image (fun a => 2 * a)) 2 two_pos α γ β h0 h1 h2
      (fun A B h => Finset.image_subset_image h)
      (fun A => (Nat.mul_le_mul_right _ Finset.card_image_le).trans (sq _).ge)
      (fun n => Finset.image_subset_iff.2 fun a ha => by simp at *; omega) fun m B hB =>
      ⟨(Finset.Icc 1 (m : ℤ)).image (fun a => 2 * a),
        by rw [Finset.card_image_of_injective _ (mul_right_injective₀ two_ne_zero)]; simp [sq],
        Finset.forall_mem_image.2 fun a ha => Finset.mem_image.2 ⟨_, hB 1 one_lt_two a ha, by ring⟩⟩
