import OMAReductions.R_oeis_a336744_c2_R1

/-!
# Finiteness of `Cycles b` in A336744 (`R1.H2`)

Let `B = max (6 * b ^ 2) (b ^ 6)`. For every base `b >= 2`:
* If `m >= B`, then `Ssq b m < m` (since `m` has `k >= 7` digits and `k * (b - 1) ^ 2 < b ^ (k - 1) <= m`).
* If `m < B`, then `Ssq b m < B` (either `m < b ^ 6`, giving `<= 6` digits and `Ssq b m <= 6 * (b - 1) ^ 2 < B`,
  or `b ^ 6 <= m < 6 * b ^ 2`, giving `Ssq b m < m < B`).
Hence the maximum `M` of any periodic orbit satisfies `M < B` (considering its predecessor in the
orbit), so `Cycles b` is finite.
-/

open OMA.S_oeis_a336744_c2

private lemma Ssq_le_len_mul (b m : ℕ) (hb : 2 ≤ b) :
    Ssq b m ≤ (Nat.digits b m).length * (b - 1) ^ 2 := by
  unfold Ssq
  have hbound : ∀ d ∈ Nat.digits b m, d ^ 2 ≤ (b - 1) ^ 2 := by
    intro d hd
    have hlt : d < b := Nat.digits_lt_base (by omega) hd
    exact Nat.pow_le_pow_left (by omega) 2
  calc ((Nat.digits b m).map (· ^ 2)).sum
      ≤ ((Nat.digits b m).map (fun _ => (b - 1) ^ 2)).sum := by
        refine List.sum_le_sum fun d hd => hbound d hd
    _ = (Nat.digits b m).length * (b - 1) ^ 2 := by
        simp [List.map_const', List.sum_replicate]

private lemma Ssq_lt_self_of_pow6 (b m : ℕ) (hb : 2 ≤ b) (hm6 : b ^ 6 ≤ m) :
    Ssq b m < m := by
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm6
  set k := (Nat.digits b m).length
  have hk_eq : k = Nat.log b m + 1 := Nat.length_digits b m (by omega) (by omega)
  have hlog6 : 6 ≤ Nat.log b m := Nat.le_log_of_pow_le (by omega) hm6
  have hk7 : 7 ≤ k := by omega
  have hpow_le : b ^ (k - 1) ≤ m := by
    rw [hk_eq, Nat.add_sub_cancel]
    exact Nat.pow_log_le_self b (by omega)
  have hSsq_le : Ssq b m ≤ k * (b - 1) ^ 2 := Ssq_le_len_mul b m hb
  have hind : ∀ j : ℕ, 7 ≤ j → j * b ^ 2 < b ^ (j - 1) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      change 7 * b ^ 2 < b ^ 6
      have hb4 : 16 ≤ b ^ 4 := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ b ^ 4 := Nat.pow_le_pow_left hb 4
      have hmul : b ^ 6 = b ^ 4 * b ^ 2 := by ring
      rw [hmul]
      nlinarith
    | succ j hj ih =>
      have h1 : (j + 1) * b ^ 2 ≤ 2 * (j * b ^ 2) := by nlinarith
      have h2 : 2 * b ^ (j - 1) ≤ b * b ^ (j - 1) := Nat.mul_le_mul_right _ hb
      have h3 : b * b ^ (j - 1) = b ^ j := by
        rw [← pow_succ']
        congr 1
        omega
      change (j + 1) * b ^ 2 < b ^ j
      nlinarith
  have h1 : (b - 1) ^ 2 < b ^ 2 := Nat.pow_lt_pow_left (by omega) (by omega)
  have h2 : k * (b - 1) ^ 2 < k * b ^ 2 := Nat.mul_lt_mul_of_pos_left h1 (by omega)
  have h3 : k * b ^ 2 < b ^ (k - 1) := hind k hk7
  omega

private lemma Ssq_lt_B_of_lt_B (b m : ℕ) (hb : 2 ≤ b) (hm : m < max (6 * b ^ 2) (b ^ 6)) :
    Ssq b m < max (6 * b ^ 2) (b ^ 6) := by
  by_cases hm0 : m = 0
  · subst hm0; simp [Ssq]; exact Or.inl (by positivity)
  by_cases h6 : b ^ 6 ≤ m
  · exact lt_trans (Ssq_lt_self_of_pow6 b m hb h6) hm
  · have hlt6 : m < b ^ 6 := by omega
    have hlog : Nat.log b m < 6 := Nat.log_lt_of_lt_pow (by omega) hlt6
    have hk_eq : (Nat.digits b m).length = Nat.log b m + 1 := Nat.length_digits b m (by omega) (by omega)
    have hSsq_le : Ssq b m ≤ (Nat.digits b m).length * (b - 1) ^ 2 := Ssq_le_len_mul b m hb
    have h1 : (b - 1) ^ 2 < b ^ 2 := Nat.pow_lt_pow_left (by omega) (by omega)
    have h2 : (Nat.digits b m).length * (b - 1) ^ 2 ≤ 6 * (b - 1) ^ 2 :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : 6 * (b - 1) ^ 2 < 6 * b ^ 2 := by nlinarith
    have h4 : 6 * b ^ 2 ≤ max (6 * b ^ 2) (b ^ 6) := le_max_left _ _
    omega

theorem OMA.solution : OMA.R_oeis_a336744_c2_R1.H2 := by
  intro b hb
  let B : ℕ := max (6 * b ^ 2) (b ^ 6)
  have hper_lt : ∀ m : ℕ, PerPt b m → m < B := by
    intro m ⟨_, t, ht1, hiter⟩
    by_contra hge
    have hgeB : B ≤ m := Nat.le_of_not_lt hge
    let S : Finset ℕ := (Finset.range t).image (fun j => (Ssq b)^[j] m)
    have h0mem : m ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr ht1, rfl⟩
    have hne : S.Nonempty := ⟨m, h0mem⟩
    obtain ⟨M, hM_mem, hM_max⟩ := S.exists_max_image id hne
    have hM_ge : B ≤ M := le_trans hgeB (hM_max m h0mem)
    obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hM_mem
    have hpred : ∃ x ∈ S, Ssq b x = M := by
      by_cases hj0 : j = 0
      · refine ⟨(Ssq b)^[t - 1] m,
          Finset.mem_image.mpr ⟨t - 1, Finset.mem_range.mpr (by omega), rfl⟩, ?_⟩
        rw [← Function.iterate_succ_apply' (Ssq b) (t - 1) m, show (t - 1).succ = t by omega, hiter]
        subst hj0; simpa using hj_eq
      · refine ⟨(Ssq b)^[j - 1] m,
          Finset.mem_image.mpr ⟨j - 1, Finset.mem_range.mpr (by
            have := Finset.mem_range.mp hj; omega), rfl⟩, ?_⟩
        rw [← Function.iterate_succ_apply' (Ssq b) (j - 1) m, show (j - 1).succ = j by omega]
        exact hj_eq
    obtain ⟨x, hxS, hxEq⟩ := hpred
    have hx_le : x ≤ M := hM_max x hxS
    by_cases hxB : x < B
    · have : M < B := by rw [← hxEq]; exact Ssq_lt_B_of_lt_B b x hb hxB
      omega
    · have hx6 : b ^ 6 ≤ x := le_trans (le_max_right (6 * b ^ 2) (b ^ 6)) (Nat.le_of_not_lt hxB)
      have : M < x := by rw [← hxEq]; exact Ssq_lt_self_of_pow6 b x hb hx6
      omega
  refine ((Finset.range B).image (fun m => Orb b m)).finite_toSet.subset ?_
  rintro O ⟨m, hper, rfl⟩
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range]
  exact ⟨m, hper_lt m hper, rfl⟩
