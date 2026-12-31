import OMAReductions.R_OeisA108866_conjecture_R3

namespace OMA.P_OeisA108866_conjecture_R3_H2

private lemma sum_choose_odd (n : ℕ) (hn : 0 < n) :
    ∑ j ∈ (Finset.Icc 1 n).filter Odd, (Nat.choose n j : ℚ) = (2 : ℚ) ^ (n - 1) := by
  have h1 : ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) = (2 : ℚ) ^ n := by
    have := Nat.sum_range_choose n
    exact_mod_cast this
  have h2 : ∑ j ∈ Finset.range (n + 1), (-1 : ℚ) ^ j * (Nat.choose n j : ℚ) = 0 := by
    have h := add_pow (-1 : ℚ) (1 : ℚ) n
    rw [neg_add_cancel, zero_pow hn.ne'] at h
    simpa [mul_comm] using h.symm
  have hsub : ∑ j ∈ Finset.range (n + 1), (1 - (-1 : ℚ) ^ j) * (Nat.choose n j : ℚ) = (2 : ℚ) ^ n := by
    simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, h1, h2, sub_zero]
  have hfilt : ∑ j ∈ Finset.range (n + 1), (1 - (-1 : ℚ) ^ j) * (Nat.choose n j : ℚ) =
      2 * ∑ j ∈ (Finset.Icc 1 n).filter Odd, (Nat.choose n j : ℚ) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    have hsub_set : (Finset.range (n + 1)).filter (fun j => j ≠ 0) = Finset.Icc 1 n := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [← hsub_set, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : Odd j
    · have hj0 : j ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hj
      rw [hj.neg_one_pow, if_pos hj, if_pos hj0]
      ring
    · rw [(Nat.not_odd_iff_even.mp hj).neg_one_pow, if_neg hj]
      simp
  rw [hfilt] at hsub
  have hpow : (2 : ℚ) ^ n = 2 * (2 : ℚ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  linarith

private lemma sum_choose_even_ge_two (p : ℕ) (hp : Odd p) :
    ∑ j ∈ (Finset.Icc 1 (p - 1)).filter Odd, (Nat.choose p (j + 1) : ℚ) =
      (2 : ℚ) ^ (p - 1) - 1 := by
  have hp1 : 1 ≤ p := hp.pos
  have h1 : ∑ j ∈ Finset.range (p + 1), (Nat.choose p j : ℚ) = (2 : ℚ) ^ p := by
    exact_mod_cast Nat.sum_range_choose p
  have h2 : ∑ j ∈ Finset.range (p + 1), (-1 : ℚ) ^ j * (Nat.choose p j : ℚ) = 0 := by
    have h := add_pow (-1 : ℚ) (1 : ℚ) p
    rw [neg_add_cancel, zero_pow hp.pos.ne'] at h
    simpa [mul_comm] using h.symm
  have hadd : ∑ j ∈ Finset.range (p + 1), (1 + (-1 : ℚ) ^ j) * (Nat.choose p j : ℚ) = (2 : ℚ) ^ p := by
    simp_rw [add_mul, one_mul, Finset.sum_add_distrib, h1, h2, add_zero]
  have heven : ∑ j ∈ (Finset.range (p + 1)).filter Even, (Nat.choose p j : ℚ) =
      (2 : ℚ) ^ (p - 1) := by
    have hfilt : ∑ j ∈ Finset.range (p + 1), (1 + (-1 : ℚ) ^ j) * (Nat.choose p j : ℚ) =
        2 * ∑ j ∈ (Finset.range (p + 1)).filter Even, (Nat.choose p j : ℚ) := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : Even j
      · rw [hj.neg_one_pow, if_pos hj]
        ring
      · rw [(Nat.not_even_iff_odd.mp hj).neg_one_pow, if_neg hj]
        simp
    rw [hfilt] at hadd
    have hpow : (2 : ℚ) ^ p = 2 * (2 : ℚ) ^ (p - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hp1, pow_succ']
    linarith
  have hbij : ∑ j ∈ (Finset.Icc 1 (p - 1)).filter Odd, (Nat.choose p (j + 1) : ℚ) =
      ∑ r ∈ ((Finset.range (p + 1)).filter Even).erase 0, (Nat.choose p r : ℚ) := by
    refine Finset.sum_nbij (fun j => j + 1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_erase, Finset.mem_range] at hj ⊢
      refine ⟨by omega, by omega, ?_⟩
      exact hj.2.add_odd odd_one
    · intro a _ b _ hab
      dsimp only at hab
      omega
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hr
      refine ⟨r - 1, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      have hrp : r ≠ p := by
        rintro rfl
        exact (Nat.not_even_iff_odd.mpr hp) hr.2.2
      rcases hr.2.2 with ⟨k, hk⟩
      exact ⟨⟨by omega, by omega⟩, ⟨k - 1, by omega⟩⟩
  rw [hbij]
  have h0 : (0 : ℕ) ∈ (Finset.range (p + 1)).filter Even := by
    simp [Even.zero]
  have hsum := Finset.add_sum_erase ((Finset.range (p + 1)).filter Even)
    (fun r => (Nat.choose p r : ℚ)) h0
  simp only [Nat.choose_zero_right, Nat.cast_one] at hsum
  linarith

private lemma sum_two_pow_div_eq (m : ℕ) :
    ∑ i ∈ Finset.range m, (2 : ℚ) ^ (i + 1) / ((i + 1) : ℚ) =
      ∑ j ∈ (Finset.Icc 1 m).filter Odd, (2 : ℚ) / (j : ℚ) * (Nat.choose m j : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hsplit : ∑ j ∈ (Finset.Icc 1 (m + 1)).filter Odd,
        (2 : ℚ) / (j : ℚ) * (Nat.choose (m + 1) j : ℚ) =
        ∑ j ∈ (Finset.Icc 1 (m + 1)).filter Odd,
          (2 : ℚ) / (j : ℚ) * (Nat.choose m j : ℚ) +
        ∑ j ∈ (Finset.Icc 1 (m + 1)).filter Odd,
          (2 : ℚ) / (j : ℚ) * (Nat.choose m (j - 1) : ℚ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_cancel]
      ring
    rw [hsplit]
    have hfirst : ∑ j ∈ (Finset.Icc 1 (m + 1)).filter Odd,
        (2 : ℚ) / (j : ℚ) * (Nat.choose m j : ℚ) =
        ∑ j ∈ (Finset.Icc 1 m).filter Odd,
          (2 : ℚ) / (j : ℚ) * (Nat.choose m j : ℚ) := by
      refine (Finset.sum_subset ?_ ?_).symm
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
        exact ⟨⟨hj.1.1, by omega⟩, hj.2⟩
      · intro j hj hj'
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj hj'
        have hjm : m < j := by
          by_contra h
          exact hj' ⟨⟨hj.1.1, by omega⟩, hj.2⟩
        rw [Nat.choose_eq_zero_of_lt hjm]
        simp
    have hsecond : ∑ j ∈ (Finset.Icc 1 (m + 1)).filter Odd,
        (2 : ℚ) / (j : ℚ) * (Nat.choose m (j - 1) : ℚ) =
        (2 : ℚ) ^ (m + 1) / ((m + 1) : ℚ) := by
      have hterm : ∀ j ∈ (Finset.Icc 1 (m + 1)).filter Odd,
          (2 : ℚ) / (j : ℚ) * (Nat.choose m (j - 1) : ℚ) =
          (2 : ℚ) / ((m + 1) : ℚ) * (Nat.choose (m + 1) j : ℚ) := by
        intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        have habs : ((m + 1 : ℕ) : ℚ) * (Nat.choose m k : ℚ) =
            (Nat.choose (m + 1) (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) := by
          exact_mod_cast Nat.add_one_mul_choose_eq m k
        have hne1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hne2 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        simp only [Nat.add_sub_cancel]
        field_simp
        push_cast at habs ⊢
        linarith
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
          sum_choose_odd (m + 1) (Nat.succ_pos m)]
      simp only [Nat.add_sub_cancel]
      rw [pow_succ']
      ring
    rw [hfirst, hsecond]

private lemma ratExpression_eq_sum_odd {p : ℕ} (hp : Odd p) :
    OeisA108866.ratExpression p =
      ∑ j ∈ (Finset.Icc 1 (p - 1)).filter Odd,
        2 * (Nat.choose (p - 1) j : ℚ) * (1 / (j : ℚ) + 1 / ((j + 1 : ℕ) : ℚ)) := by
  have hp_pos : 0 < p := hp.pos
  unfold OeisA108866.ratExpression
  rw [if_pos hp_pos]
  have hrange : ∑ i ∈ Finset.range p, (2 : ℚ) ^ (i + 1) / ((i + 1) : ℚ) =
      (∑ i ∈ Finset.range (p - 1), (2 : ℚ) ^ (i + 1) / ((i + 1) : ℚ)) +
        (2 : ℚ) ^ p / (p : ℚ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hp_pos, Finset.sum_range_succ]
    have hpcast : ((p - 1 : ℕ) : ℚ) + 1 = (p : ℚ) := by
      exact_mod_cast Nat.sub_add_cancel hp_pos
    rw [Nat.sub_add_cancel hp_pos, hpcast]
  rw [hrange, sum_two_pow_div_eq (p - 1)]
  have hpart2 : (-2 : ℚ) / (p : ℚ) + (2 : ℚ) ^ p / (p : ℚ) =
      ∑ j ∈ (Finset.Icc 1 (p - 1)).filter Odd,
        (2 : ℚ) / ((j + 1 : ℕ) : ℚ) * (Nat.choose (p - 1) j : ℚ) := by
    have hterm : ∀ j ∈ (Finset.Icc 1 (p - 1)).filter Odd,
        (2 : ℚ) / ((j + 1 : ℕ) : ℚ) * (Nat.choose (p - 1) j : ℚ) =
        (2 : ℚ) / (p : ℚ) * (Nat.choose p (j + 1) : ℚ) := by
      intro j _
      have habs : (p : ℚ) * (Nat.choose (p - 1) j : ℚ) =
          (Nat.choose p (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) := by
        have h := Nat.add_one_mul_choose_eq (p - 1) j
        rw [Nat.sub_add_cancel hp_pos] at h
        exact_mod_cast h
      have hne1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hne2 : (p : ℚ) ≠ 0 := by positivity
      field_simp
      linarith
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_choose_even_ge_two p hp]
    have hpow : (2 : ℚ) ^ p = 2 * (2 : ℚ) ^ (p - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hp_pos, pow_succ']
    rw [hpow]
    ring
  calc (-2 : ℚ) / (p : ℚ) +
        ((∑ j ∈ (Finset.Icc 1 (p - 1)).filter Odd,
          (2 : ℚ) / (j : ℚ) * (Nat.choose (p - 1) j : ℚ)) + (2 : ℚ) ^ p / (p : ℚ))
      = (∑ j ∈ (Finset.Icc 1 (p - 1)).filter Odd,
          (2 : ℚ) / (j : ℚ) * (Nat.choose (p - 1) j : ℚ)) +
        ((-2 : ℚ) / (p : ℚ) + (2 : ℚ) ^ p / (p : ℚ)) := by ring
    _ = (∑ j ∈ (Finset.Icc 1 (p - 1)).filter Odd,
          (2 : ℚ) / (j : ℚ) * (Nat.choose (p - 1) j : ℚ)) +
        (∑ j ∈ (Finset.Icc 1 (p - 1)).filter Odd,
          (2 : ℚ) / ((j + 1 : ℕ) : ℚ) * (Nat.choose (p - 1) j : ℚ)) := by rw [hpart2]
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring

private lemma isUnit_zmod_sq {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    IsUnit (k : ZMod (p ^ 2)) := by
  rw [ZMod.isUnit_iff_coprime]
  exact ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk1 hkp)).symm).pow_right 2

private lemma mul_inv_zmod_sq {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    (k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹ = 1 :=
  ZMod.mul_inv_of_unit _ (isUnit_zmod_sq hp hk1 hkp)

private lemma mul_eq_zero_of_castHom_eq_zero {p : ℕ} (hp : p.Prime) {z : ZMod (p ^ 2)}
    (hz : ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p) z = 0) :
    (p : ZMod (p ^ 2)) * z = 0 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hval : (z.val : ZMod p) = 0 := by
    have h := congrArg (ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p))
      (ZMod.natCast_zmod_val z)
    rw [map_natCast] at h
    rw [h, hz]
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff z.val p).mp hval
  rw [← ZMod.natCast_zmod_val z, hk]
  push_cast
  calc (p : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)))
      = ((p ^ 2 : ℕ) : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) := by push_cast; ring
    _ = 0 := by rw [ZMod.natCast_self, zero_mul]

private lemma castHom_inv_zmod_sq {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p) ((k : ZMod (p ^ 2))⁻¹) =
      (k : ZMod p)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have hmul := congrArg (ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p))
    (mul_inv_zmod_sq hp hk1 hkp)
  rw [map_mul, map_natCast, map_one] at hmul
  have hk0 : (k : ZMod p) ≠ 0 := by
    intro h
    exact Nat.not_dvd_of_pos_of_lt hk1 hkp ((ZMod.natCast_eq_zero_iff k p).mp h)
  exact (eq_inv_of_mul_eq_one_right hmul)

private def Hsq (p j : ℕ) : ZMod (p ^ 2) :=
  ∑ m ∈ Finset.Icc 1 j, (m : ZMod (p ^ 2))⁻¹

private def Hp (p j : ℕ) : ZMod p :=
  ∑ m ∈ Finset.Icc 1 j, (m : ZMod p)⁻¹

private lemma castHom_Hsq {p j : ℕ} (hp : p.Prime) (hj : j < p) :
    ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p) (Hsq p j) = Hp p j := by
  unfold Hsq Hp
  rw [map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_Icc] at hm
  exact castHom_inv_zmod_sq hp hm.1 (by omega)

private lemma choose_pred_zmod_sq {p j : ℕ} (hp : p.Prime) (hj : j < p) :
    (Nat.choose (p - 1) j : ZMod (p ^ 2)) =
      (-1 : ZMod (p ^ 2)) ^ j * (1 - (p : ZMod (p ^ 2)) * Hsq p j) := by
  induction j with
  | zero =>
    simp [Hsq]
  | succ j ih =>
    have hj_lt : j < p := by omega
    have hmul_nat : (j + 1) * Nat.choose (p - 1) (j + 1) =
        (p - 1 - j) * Nat.choose (p - 1) j := by
      have h := Nat.choose_succ_right_eq (p - 1) j
      linarith
    have hcast : ((j + 1 : ℕ) : ZMod (p ^ 2)) * (Nat.choose (p - 1) (j + 1) : ZMod (p ^ 2)) =
        ((p : ZMod (p ^ 2)) - ((j + 1 : ℕ) : ZMod (p ^ 2))) *
          (Nat.choose (p - 1) j : ZMod (p ^ 2)) := by
      have hsub : ((p - 1 - j : ℕ) : ZMod (p ^ 2)) =
          (p : ZMod (p ^ 2)) - ((j + 1 : ℕ) : ZMod (p ^ 2)) := by
        have h : (p - 1 - j) + (j + 1) = p := by omega
        have h' : ((p - 1 - j : ℕ) : ZMod (p ^ 2)) + ((j + 1 : ℕ) : ZMod (p ^ 2)) =
            (p : ZMod (p ^ 2)) := by rw [← Nat.cast_add, h]
        exact eq_sub_of_add_eq h'
      rw [← hsub, ← Nat.cast_mul, ← Nat.cast_mul, hmul_nat]
    have hinv := mul_inv_zmod_sq hp (by omega : 1 ≤ j + 1) hj
    have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
      have : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self (p ^ 2)
      simpa [sq] using this
    have hH : Hsq p (j + 1) = Hsq p j + ((j + 1 : ℕ) : ZMod (p ^ 2))⁻¹ := by
      unfold Hsq
      have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp), add_comm]
    have hstep := congrArg (fun x => ((j + 1 : ℕ) : ZMod (p ^ 2))⁻¹ * x) hcast
    rw [← mul_assoc, mul_comm (((j + 1 : ℕ) : ZMod (p ^ 2))⁻¹), hinv, one_mul] at hstep
    rw [hstep, ih hj_lt, hH]
    have hsub_mul : ((j + 1 : ℕ) : ZMod (p ^ 2))⁻¹ *
        ((p : ZMod (p ^ 2)) - ((j + 1 : ℕ) : ZMod (p ^ 2))) =
        (p : ZMod (p ^ 2)) * ((j + 1 : ℕ) : ZMod (p ^ 2))⁻¹ - 1 := by
      linear_combination -hinv
    rw [← mul_assoc, hsub_mul, pow_succ (-1 : ZMod (p ^ 2)) j]
    linear_combination -((-1 : ZMod (p ^ 2)) ^ j * ((j + 1 : ℕ) : ZMod (p ^ 2))⁻¹ * Hsq p j * hp2)

private lemma sum_inv_sq_zmod_p {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ∑ m ∈ Finset.Icc 1 (p - 1), ((m : ZMod p)⁻¹) ^ 2 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hall : ∑ m ∈ Finset.Icc 1 (p - 1), ((m : ZMod p)⁻¹) ^ 2 =
      ∑ x : ZMod p, (x⁻¹) ^ 2 := by
    have h0 : ∑ x : ZMod p, (x⁻¹) ^ 2 = ∑ x ∈ Finset.univ.erase (0 : ZMod p), (x⁻¹) ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ (fun x : ZMod p => (x⁻¹) ^ 2) (Finset.mem_univ 0)]
      simp
    rw [h0]
    refine Finset.sum_nbij (fun m => (m : ZMod p)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro m hm
      rw [Finset.mem_Icc] at hm
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro h
      exact Nat.not_dvd_of_pos_of_lt hm.1 (by omega) ((ZMod.natCast_eq_zero_iff m p).mp h)
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
      have ha' : a % p = a := Nat.mod_eq_of_lt (by omega)
      have hb' : b % p = b := Nat.mod_eq_of_lt (by omega)
      have hval := congrArg ZMod.val hab
      rw [ZMod.val_natCast, ZMod.val_natCast, ha', hb'] at hval
      exact hval
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hx
      refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
      simp only [Finset.mem_coe, Finset.mem_Icc]
      have hx0 : x.val ≠ 0 := by
        intro h
        apply hx
        rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero]
      have hlt : x.val < p := x.val_lt
      omega
  rw [hall]
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hreindex : ∑ x : ZMod p, (x⁻¹) ^ 2 = ∑ x : ZMod p, ((2 * x)⁻¹) ^ 2 := by
    exact (Equiv.sum_comp (Equiv.mulLeft₀ (2 : ZMod p) h2) (fun x : ZMod p => (x⁻¹) ^ 2)).symm
  have hscale : ∑ x : ZMod p, ((2 * x)⁻¹) ^ 2 = ((2 : ZMod p)⁻¹) ^ 2 * ∑ x : ZMod p, (x⁻¹) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_inv, mul_pow]
  rw [hscale] at hreindex
  have h4 : (4 : ZMod p) * (∑ x : ZMod p, (x⁻¹) ^ 2) = ∑ x : ZMod p, (x⁻¹) ^ 2 := by
    have hmul := congrArg (fun y => (2 : ZMod p) ^ 2 * y) hreindex
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ h2, one_pow, one_mul] at hmul
    have h22 : (2 : ZMod p) ^ 2 = 4 := by ring
    rw [h22] at hmul
    exact hmul
  have h3mul : (3 : ZMod p) * (∑ x : ZMod p, (x⁻¹) ^ 2) = 0 := by
    linear_combination h4
  exact (mul_eq_zero.mp h3mul).resolve_left h3

private lemma Hsq_pred_eq_zero {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Hsq p (p - 1) = 0 := by
  have h2unit : IsUnit (2 : ZMod (p ^ 2)) := by
    simpa using isUnit_zmod_sq hp (k := 2) (by omega) (by omega)
  have h2mul : (2 : ZMod (p ^ 2)) * Hsq p (p - 1) =
      ∑ m ∈ Finset.Icc 1 (p - 1),
        ((m : ZMod (p ^ 2))⁻¹ + ((p - m : ℕ) : ZMod (p ^ 2))⁻¹) := by
    unfold Hsq
    rw [two_mul]
    have hrev : ∑ m ∈ Finset.Icc 1 (p - 1), (m : ZMod (p ^ 2))⁻¹ =
        ∑ m ∈ Finset.Icc 1 (p - 1), ((p - m : ℕ) : ZMod (p ^ 2))⁻¹ := by
      refine Finset.sum_nbij (fun m => p - m) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
        dsimp only at hab
        omega
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_Icc] at hm
        exact ⟨p - m, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        have hmm : p - (p - m) = m := by omega
        rw [hmm]
    conv_lhs => arg 2; rw [hrev]
    rw [← Finset.sum_add_distrib]
  have hpair : ∀ m ∈ Finset.Icc 1 (p - 1),
      (m : ZMod (p ^ 2))⁻¹ + ((p - m : ℕ) : ZMod (p ^ 2))⁻¹ =
      -(p : ZMod (p ^ 2)) * ((m : ZMod (p ^ 2))⁻¹) ^ 2 := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm_inv := mul_inv_zmod_sq hp hm.1 (by omega)
    have hpm_inv := mul_inv_zmod_sq hp (by omega : 1 ≤ p - m) (by omega : p - m < p)
    have hpm_cast : ((p - m : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) - (m : ZMod (p ^ 2)) := by
      have h : (p - m) + m = p := by omega
      have h' : ((p - m : ℕ) : ZMod (p ^ 2)) + (m : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) := by
        rw [← Nat.cast_add, h]
      exact eq_sub_of_add_eq h'
    have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
      have : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self (p ^ 2)
      simpa [sq] using this
    have h1 : (m : ZMod (p ^ 2)) * ((p - m : ℕ) : ZMod (p ^ 2)) *
        ((m : ZMod (p ^ 2))⁻¹ + ((p - m : ℕ) : ZMod (p ^ 2))⁻¹) = (p : ZMod (p ^ 2)) := by
      calc (m : ZMod (p ^ 2)) * ((p - m : ℕ) : ZMod (p ^ 2)) *
            ((m : ZMod (p ^ 2))⁻¹ + ((p - m : ℕ) : ZMod (p ^ 2))⁻¹)
          = ((p - m : ℕ) : ZMod (p ^ 2)) * ((m : ZMod (p ^ 2)) * (m : ZMod (p ^ 2))⁻¹) +
            (m : ZMod (p ^ 2)) * (((p - m : ℕ) : ZMod (p ^ 2)) * ((p - m : ℕ) : ZMod (p ^ 2))⁻¹) := by ring
        _ = ((p - m : ℕ) : ZMod (p ^ 2)) + (m : ZMod (p ^ 2)) := by rw [hm_inv, hpm_inv, mul_one, mul_one]
        _ = (p : ZMod (p ^ 2)) := by rw [hpm_cast]; ring
    have h2 : (m : ZMod (p ^ 2)) * ((p - m : ℕ) : ZMod (p ^ 2)) *
        (-(p : ZMod (p ^ 2)) * ((m : ZMod (p ^ 2))⁻¹) ^ 2) = (p : ZMod (p ^ 2)) := by
      rw [hpm_cast]
      calc (m : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) - (m : ZMod (p ^ 2))) *
            (-(p : ZMod (p ^ 2)) * ((m : ZMod (p ^ 2))⁻¹) ^ 2)
          = -((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * ((m : ZMod (p ^ 2)) * ((m : ZMod (p ^ 2))⁻¹) ^ 2) +
            (p : ZMod (p ^ 2)) * (((m : ZMod (p ^ 2)) * (m : ZMod (p ^ 2))⁻¹) ^ 2) := by ring
        _ = (p : ZMod (p ^ 2)) := by rw [hp2, hm_inv]; ring
    have h3 : (m : ZMod (p ^ 2)) * ((p - m : ℕ) : ZMod (p ^ 2)) *
        ((m : ZMod (p ^ 2))⁻¹ + ((p - m : ℕ) : ZMod (p ^ 2))⁻¹) =
        (m : ZMod (p ^ 2)) * ((p - m : ℕ) : ZMod (p ^ 2)) *
        (-(p : ZMod (p ^ 2)) * ((m : ZMod (p ^ 2))⁻¹) ^ 2) := by rw [h1, h2]
    have hl : (m : ZMod (p ^ 2))⁻¹ * ((p - m : ℕ) : ZMod (p ^ 2))⁻¹ *
        ((m : ZMod (p ^ 2)) * ((p - m : ℕ) : ZMod (p ^ 2))) = 1 := by
      calc (m : ZMod (p ^ 2))⁻¹ * ((p - m : ℕ) : ZMod (p ^ 2))⁻¹ *
            ((m : ZMod (p ^ 2)) * ((p - m : ℕ) : ZMod (p ^ 2)))
          = ((m : ZMod (p ^ 2)) * (m : ZMod (p ^ 2))⁻¹) *
            (((p - m : ℕ) : ZMod (p ^ 2)) * ((p - m : ℕ) : ZMod (p ^ 2))⁻¹) := by ring
        _ = 1 := by rw [hm_inv, hpm_inv, mul_one]
    linear_combination ((m : ZMod (p ^ 2))⁻¹ * ((p - m : ℕ) : ZMod (p ^ 2))⁻¹) * h3 -
      ((m : ZMod (p ^ 2))⁻¹ + ((p - m : ℕ) : ZMod (p ^ 2))⁻¹ -
        (-(p : ZMod (p ^ 2)) * ((m : ZMod (p ^ 2))⁻¹) ^ 2)) * hl
  rw [Finset.sum_congr rfl hpair, ← Finset.mul_sum] at h2mul
  have hS0 : (p : ZMod (p ^ 2)) * ∑ m ∈ Finset.Icc 1 (p - 1), ((m : ZMod (p ^ 2))⁻¹) ^ 2 = 0 := by
    apply mul_eq_zero_of_castHom_eq_zero hp
    rw [map_sum]
    have hcongr : ∑ m ∈ Finset.Icc 1 (p - 1),
        ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p)
          (((m : ZMod (p ^ 2))⁻¹) ^ 2) =
        ∑ m ∈ Finset.Icc 1 (p - 1), ((m : ZMod p)⁻¹) ^ 2 := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      rw [map_pow, castHom_inv_zmod_sq hp hm.1 (by omega)]
    rw [hcongr]
    exact sum_inv_sq_zmod_p hp hp3
  rw [neg_mul, hS0, neg_zero] at h2mul
  have h := congrArg (fun x => (2 : ZMod (p ^ 2))⁻¹ * x) h2mul
  rw [← mul_assoc, mul_comm ((2 : ZMod (p ^ 2))⁻¹), ZMod.mul_inv_of_unit _ h2unit, one_mul,
      mul_zero] at h
  exact h

private lemma Hp_pred_eq_zero {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Hp p (p - 1) = 0 := by
  have h := congrArg (ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p))
    (Hsq_pred_eq_zero hp hp3)
  rw [castHom_Hsq hp (by omega), map_zero] at h
  exact h

private lemma Hp_symm {p j : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hj : j ≤ p - 1) :
    Hp p (p - 1 - j) = Hp p j := by
  have : Fact p.Prime := ⟨hp⟩
  have hsplit : Hp p (p - 1) = Hp p (p - 1 - j) +
      ∑ m ∈ Finset.Icc (p - j) (p - 1), (m : ZMod p)⁻¹ := by
    unfold Hp
    rw [← Finset.sum_union]
    · congr 1
      ext m
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    · rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_Icc] at hm1 hm2
      omega
  have htail : ∑ m ∈ Finset.Icc (p - j) (p - 1), (m : ZMod p)⁻¹ = -Hp p j := by
    unfold Hp
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij (fun m => p - m) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      dsimp only at hab
      omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk
      exact ⟨p - k, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      have hcast : ((p - m : ℕ) : ZMod p) = -(m : ZMod p) := by
        have h : (p - m) + m = p := by omega
        have h' : ((p - m : ℕ) : ZMod p) + (m : ZMod p) = 0 := by
          have := congrArg (fun n : ℕ => (n : ZMod p)) h
          simpa using this
        exact eq_neg_of_add_eq_zero_left h'
      rw [hcast, inv_neg, neg_neg]
  rw [Hp_pred_eq_zero hp hp3, htail] at hsplit
  linear_combination -hsplit

private lemma T_zmod_p_eq_zero {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ∑ j ∈ (Finset.Icc 1 (p - 1)).filter Odd,
      Hp p j * ((j : ZMod p)⁻¹ + ((j + 1 : ℕ) : ZMod p)⁻¹) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hsymm : ∑ j ∈ (Finset.Icc 1 (p - 1)).filter Odd,
      Hp p j * ((j : ZMod p)⁻¹ + ((j + 1 : ℕ) : ZMod p)⁻¹) =
      -(∑ j ∈ (Finset.Icc 1 (p - 1)).filter Odd,
        Hp p j * ((j : ZMod p)⁻¹ + ((j + 1 : ℕ) : ZMod p)⁻¹)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij (fun j => p - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      have hjp : j ≤ p - 2 := by
        by_contra h
        have hjeq : j = p - 1 := by omega
        rw [hjeq] at hj
        rcases hp_odd with ⟨k, rfl⟩
        rcases hj.2 with ⟨m, hm⟩
        omega
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rcases hp_odd with ⟨k, rfl⟩
      rcases hj.2 with ⟨m, hm⟩
      exact ⟨k - 1 - m, by omega⟩
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
      dsimp only at hab
      omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hj
      have hjp : j ≤ p - 2 := by
        by_contra h
        have hjeq : j = p - 1 := by omega
        rw [hjeq] at hj
        rcases hp_odd with ⟨k, rfl⟩
        rcases hj.2 with ⟨m, hm⟩
        omega
      refine ⟨p - 1 - j, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rcases hp_odd with ⟨k, rfl⟩
      rcases hj.2 with ⟨m, hm⟩
      exact ⟨k - 1 - m, by omega⟩
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj
      have hjp : j ≤ p - 2 := by
        by_contra h
        have hjeq : j = p - 1 := by omega
        rw [hjeq] at hj
        rcases hp_odd with ⟨k, rfl⟩
        rcases hj.2 with ⟨m, hm⟩
        omega
      rw [Hp_symm hp hp3 hj.1.2]
      have hc1 : ((p - 1 - j : ℕ) : ZMod p) = -((j + 1 : ℕ) : ZMod p) := by
        have h : (p - 1 - j) + (j + 1) = p := by omega
        have h' : ((p - 1 - j : ℕ) : ZMod p) + ((j + 1 : ℕ) : ZMod p) = 0 := by
          have := congrArg (fun n : ℕ => (n : ZMod p)) h
          simpa using this
        exact eq_neg_of_add_eq_zero_left h'
      have hc2 : ((p - 1 - j + 1 : ℕ) : ZMod p) = -(j : ZMod p) := by
        have h : (p - 1 - j + 1) + j = p := by omega
        have h' : ((p - 1 - j + 1 : ℕ) : ZMod p) + (j : ZMod p) = 0 := by
          have := congrArg (fun n : ℕ => (n : ZMod p)) h
          simpa using this
        exact eq_neg_of_add_eq_zero_left h'
      rw [hc1, hc2, inv_neg, inv_neg]
      ring
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have h2mul : (2 : ZMod p) * (∑ j ∈ (Finset.Icc 1 (p - 1)).filter Odd,
      Hp p j * ((j : ZMod p)⁻¹ + ((j + 1 : ℕ) : ZMod p)⁻¹)) = 0 := by
    linear_combination hsymm
  exact (mul_eq_zero.mp h2mul).resolve_left h2

private lemma main_zmod_sq_eq_zero {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ∑ j ∈ (Finset.Icc 1 (p - 1)).filter Odd,
      (2 : ZMod (p ^ 2)) * (Nat.choose (p - 1) j : ZMod (p ^ 2)) *
        ((j : ZMod (p ^ 2))⁻¹ + ((j + 1 : ℕ) : ZMod (p ^ 2))⁻¹) = 0 := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hrew : ∑ j ∈ (Finset.Icc 1 (p - 1)).filter Odd,
      (2 : ZMod (p ^ 2)) * (Nat.choose (p - 1) j : ZMod (p ^ 2)) *
        ((j : ZMod (p ^ 2))⁻¹ + ((j + 1 : ℕ) : ZMod (p ^ 2))⁻¹) =
      (-2 : ZMod (p ^ 2)) * ∑ j ∈ (Finset.Icc 1 (p - 1)).filter Odd,
        ((j : ZMod (p ^ 2))⁻¹ + ((j + 1 : ℕ) : ZMod (p ^ 2))⁻¹) +
      (2 : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * ∑ j ∈ (Finset.Icc 1 (p - 1)).filter Odd,
        Hsq p j * ((j : ZMod (p ^ 2))⁻¹ + ((j + 1 : ℕ) : ZMod (p ^ 2))⁻¹)) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    rw [choose_pred_zmod_sq hp (by omega), hj.2.neg_one_pow]
    ring
  rw [hrew]
  have hfirst : ∑ j ∈ (Finset.Icc 1 (p - 1)).filter Odd,
      ((j : ZMod (p ^ 2))⁻¹ + ((j + 1 : ℕ) : ZMod (p ^ 2))⁻¹) = Hsq p (p - 1) := by
    unfold Hsq
    rw [Finset.sum_add_distrib]
    have hsplit : Finset.Icc 1 (p - 1) =
        (Finset.Icc 1 (p - 1)).filter Odd ∪ (Finset.Icc 1 (p - 1)).filter Even := by
      ext m
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro hm
        rcases Nat.even_or_odd m with h | h
        · exact Or.inr ⟨hm, h⟩
        · exact Or.inl ⟨hm, h⟩
      · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
    have hdisj : Disjoint ((Finset.Icc 1 (p - 1)).filter Odd)
        ((Finset.Icc 1 (p - 1)).filter Even) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      exact (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hm1).2) (Finset.mem_filter.mp hm2).2
    conv_rhs => rw [hsplit, Finset.sum_union hdisj]
    congr 1
    refine Finset.sum_nbij (fun j => j + 1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      have hjp : j ≤ p - 2 := by
        by_contra h
        have hjeq : j = p - 1 := by omega
        rw [hjeq] at hj
        rcases hp_odd with ⟨k, rfl⟩
        rcases hj.2 with ⟨m, hm⟩
        omega
      exact ⟨⟨by omega, by omega⟩, hj.2.add_odd odd_one⟩
    · intro a _ b _ hab; dsimp only at hab; omega
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
      refine ⟨m - 1, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      rcases hm.2 with ⟨k, hk⟩
      exact ⟨⟨by omega, by omega⟩, ⟨k - 1, by omega⟩⟩
  have hsecond : (p : ZMod (p ^ 2)) * ∑ j ∈ (Finset.Icc 1 (p - 1)).filter Odd,
      Hsq p j * ((j : ZMod (p ^ 2))⁻¹ + ((j + 1 : ℕ) : ZMod (p ^ 2))⁻¹) = 0 := by
    apply mul_eq_zero_of_castHom_eq_zero hp
    rw [map_sum]
    have hcongr : ∑ j ∈ (Finset.Icc 1 (p - 1)).filter Odd,
        ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p)
          (Hsq p j * ((j : ZMod (p ^ 2))⁻¹ + ((j + 1 : ℕ) : ZMod (p ^ 2))⁻¹)) =
        ∑ j ∈ (Finset.Icc 1 (p - 1)).filter Odd,
          Hp p j * ((j : ZMod p)⁻¹ + ((j + 1 : ℕ) : ZMod p)⁻¹) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj
      have hjp : j ≤ p - 2 := by
        by_contra h
        have hjeq : j = p - 1 := by omega
        rw [hjeq] at hj
        rcases hp_odd with ⟨k, rfl⟩
        rcases hj.2 with ⟨m, hm⟩
        omega
      rw [map_mul, map_add, castHom_Hsq hp (by omega),
          castHom_inv_zmod_sq hp hj.1.1 (by omega),
          castHom_inv_zmod_sq hp (by omega) (by omega)]
    rw [hcongr]
    exact T_zmod_p_eq_zero hp hp3
  rw [hfirst, Hsq_pred_eq_zero hp hp3, hsecond]
  ring

end OMA.P_OeisA108866_conjecture_R3_H2

theorem OMA.solution : OMA.R_OeisA108866_conjecture_R3.H2 := by
  open OMA.P_OeisA108866_conjecture_R3_H2 in
  intro p hp3 hp
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  let D : ℕ := (p - 1).factorial
  let M : ℕ := ∑ j ∈ (Finset.Icc 1 (p - 1)).filter Odd,
    2 * Nat.choose (p - 1) j * (D / j + D / (j + 1))
  have hM_rat : (D : ℚ) * OeisA108866.ratExpression p = (M : ℚ) := by
    rw [ratExpression_eq_sum_odd hp_odd, Finset.mul_sum]
    dsimp only [M]
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    have hjp : j ≤ p - 2 := by
      by_contra h
      have hjeq : j = p - 1 := by omega
      rw [hjeq] at hj
      rcases hp_odd with ⟨k, rfl⟩
      rcases hj.2 with ⟨m, hm⟩
      omega
    have hdvd1 : j ∣ D := Nat.dvd_factorial hj.1.1 hj.1.2
    have hdvd2 : (j + 1) ∣ D := Nat.dvd_factorial (by omega) (by omega)
    have hq1 : ((D / j : ℕ) : ℚ) = (D : ℚ) / (j : ℚ) := by
      rw [Nat.cast_div hdvd1 (Nat.cast_ne_zero.mpr (by omega))]
    have hq2 : ((D / (j + 1) : ℕ) : ℚ) = (D : ℚ) / ((j + 1 : ℕ) : ℚ) := by
      rw [Nat.cast_div hdvd2 (Nat.cast_ne_zero.mpr (by omega))]
    rw [hq1, hq2]
    push_cast
    ring
  have hM_zmod : (M : ZMod (p ^ 2)) = 0 := by
    have hM_eq : (M : ZMod (p ^ 2)) = (D : ZMod (p ^ 2)) *
        ∑ j ∈ (Finset.Icc 1 (p - 1)).filter Odd,
          (2 : ZMod (p ^ 2)) * (Nat.choose (p - 1) j : ZMod (p ^ 2)) *
            ((j : ZMod (p ^ 2))⁻¹ + ((j + 1 : ℕ) : ZMod (p ^ 2))⁻¹) := by
      rw [Finset.mul_sum]
      dsimp only [M]
      simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj
      have hjp : j ≤ p - 2 := by
        by_contra h
        have hjeq : j = p - 1 := by omega
        rw [hjeq] at hj
        rcases hp_odd with ⟨k, rfl⟩
        rcases hj.2 with ⟨m, hm⟩
        omega
      have hdiv_cast : ∀ k : ℕ, 1 ≤ k → k < p →
          ((D / k : ℕ) : ZMod (p ^ 2)) = (D : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹ := by
        intro k hk1 hkp
        have hdvd : k ∣ D := Nat.dvd_factorial hk1 (by omega)
        have hmul : ((D / k : ℕ) : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) = (D : ZMod (p ^ 2)) := by
          rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd]
        have h := congrArg (fun x => x * (k : ZMod (p ^ 2))⁻¹) hmul
        rw [mul_assoc, mul_inv_zmod_sq hp hk1 hkp, mul_one] at h
        exact h
      rw [hdiv_cast j hj.1.1 (by omega), hdiv_cast (j + 1) (by omega) (by omega)]
      push_cast
      ring
    rw [hM_eq, main_zmod_sq_eq_zero hp hp3, mul_zero]
  have hdvd_M : ((p ^ 2 : ℕ) : ℤ) ∣ (M : ℤ) := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff M (p ^ 2)).mp hM_zmod
  have hmul_int : (D : ℤ) * (OeisA108866.ratExpression p).num =
      (M : ℤ) * ((OeisA108866.ratExpression p).den : ℤ) := by
    have hq := hM_rat
    rw [← Rat.num_div_den (OeisA108866.ratExpression p)] at hq
    have hden0 : ((OeisA108866.ratExpression p).den : ℚ) ≠ 0 := by
      exact_mod_cast (OeisA108866.ratExpression p).den_nz
    have hq' : (D : ℚ) * ((OeisA108866.ratExpression p).num : ℚ) =
        (M : ℚ) * ((OeisA108866.ratExpression p).den : ℚ) := by
      have := congrArg (fun x => x * ((OeisA108866.ratExpression p).den : ℚ)) hq
      rwa [mul_div_assoc', div_mul_cancel₀ _ hden0] at this
    exact_mod_cast hq'
  have hcop : IsCoprime ((p ^ 2 : ℕ) : ℤ) (D : ℤ) := by
    have hc : Nat.Coprime (p ^ 2) D := by
      refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left 2
      rw [hp.dvd_factorial]
      omega
    exact_mod_cast hc.isCoprime
  have hdvd_num : ((p ^ 2 : ℕ) : ℤ) ∣ (OeisA108866.ratExpression p).num := by
    have h : ((p ^ 2 : ℕ) : ℤ) ∣ (D : ℤ) * (OeisA108866.ratExpression p).num := by
      rw [hmul_int]
      exact dvd_mul_of_dvd_left hdvd_M _
    exact hcop.dvd_of_dvd_mul_left h
  rw [Int.modEq_zero_iff_dvd]
  exact_mod_cast hdvd_num
