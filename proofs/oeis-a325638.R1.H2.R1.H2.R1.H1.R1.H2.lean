import OMAReductions.R_oeis_a325638_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a325638

private lemma le_xor_of_lt_pow {a y d : ℕ} (ha : a < 2 ^ d) (hy : 2 ^ d ≤ y) :
    2 ^ d ≤ a ^^^ y := by
  have hy0 : y ≠ 0 := by
    have : 0 < 2 ^ d := Nat.two_pow_pos d
    omega
  set k := Nat.log 2 y
  have hdk : d ≤ k := Nat.le_log_of_pow_le (by decide) hy
  have hky : 2 ^ k ≤ y := Nat.pow_log_le_self 2 hy0
  have hylt : y < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) y
  have h2k : 0 < 2 ^ k := Nat.two_pow_pos k
  have hybit : y.testBit k = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : y / 2 ^ k = 1 := by
      have h1 : 1 ≤ y / 2 ^ k := (Nat.le_div_iff_mul_le h2k).2 (by omega)
      have h2 : y / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul h2k).2 (by rw [pow_succ] at hylt; omega)
      omega
    simp [hdiv]
  have hab : a < 2 ^ k := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hdk)
  have habit : a.testBit k = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hab]
    rfl
  have hxbit : (a ^^^ y).testBit k = true := by
    rw [Nat.testBit_xor, habit, hybit]
    rfl
  have hge : 2 ^ k ≤ a ^^^ y := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at hxbit
    have hmod : (a ^^^ y) / 2 ^ k % 2 = 1 := of_decide_eq_true hxbit
    have hpos : 1 ≤ (a ^^^ y) / 2 ^ k :=
      Nat.pos_of_ne_zero fun h0 => by rw [h0] at hmod; norm_num at hmod
    have := (Nat.le_div_iff_mul_le h2k).1 hpos
    omega
  exact le_trans (Nat.pow_le_pow_right (by decide) hdk) hge

private lemma cl_zero (f a : ℕ) : cl f a 0 = 0 := by
  induction f generalizing a with
  | zero => rfl
  | succ f ih => simp [cl, ih]

private lemma cl_lower :
    ∀ f a b d : ℕ, 2 ^ d ≤ a → a < 2 ^ (d + 1) → 0 < b → b ≤ f →
      2 ^ d ≤ cl f a b ∧ (2 ≤ b → 2 ^ (d + 1) ≤ cl f a b)
  | 0, _, _, _, _, _, hb, hbf => by omega
  | f + 1, a, b, d, hlo, hhi, hb, hbf => by
    unfold cl
    by_cases hb1 : b = 1
    · subst hb1
      simp only [Nat.reduceMod, ↓reduceIte, Nat.reduceDiv, cl_zero, Nat.xor_zero]
      exact ⟨hlo, by omega⟩
    · have hb2 : 2 ≤ b := by omega
      have hdiv_pos : 0 < b / 2 := by omega
      have hdiv_le : b / 2 ≤ f := by omega
      have h2a_lo : 2 ^ (d + 1) ≤ 2 * a := by rw [pow_succ]; omega
      have h2a_hi : 2 * a < 2 ^ (d + 2) := by rw [pow_succ]; omega
      have ih := (cl_lower f (2 * a) (b / 2) (d + 1) h2a_lo h2a_hi hdiv_pos hdiv_le).1
      have hx_lt : (if b % 2 = 1 then a else 0) < 2 ^ (d + 1) := by
        split_ifs
        · exact hhi
        · exact Nat.two_pow_pos (d + 1)
      have hge := le_xor_of_lt_pow hx_lt ih
      refine ⟨le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ d)) hge, fun _ => hge⟩

private lemma lt_clmul {a k : ℕ} (ha : 0 < a) (hk : 2 ≤ k) : a < clmul a k := by
  set d := Nat.log 2 a
  have hlo : 2 ^ d ≤ a := Nat.pow_log_le_self 2 (by omega)
  have hhi : a < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by decide) a
  have h := (cl_lower k a k d hlo hhi (by omega) le_rfl).2 hk
  exact lt_of_lt_of_le hhi h

private def sigmaUpper (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 =>
    sigmaUpper m d +
      if (d + 1) * (d + 1) ≤ m ∧ (d + 1) ∣ m then (d + 1) + m / (d + 1) else 0

private lemma sigmaUpper_eq (m k : ℕ) :
    sigmaUpper m k = ∑ d ∈ (Finset.Icc 1 k).filter (fun d => d * d ≤ m ∧ d ∣ m), (d + m / d) := by
  induction k with
  | zero => simp [sigmaUpper]
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    rw [sigmaUpper, ih, hIcc, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.sum_insert]
      · omega
      · intro hm
        exact hnot (Finset.mem_of_mem_filter _ hm)
    · omega

private lemma sigma_le_sigmaUpper {m : ℕ} (hm : 0 < m) (hle : m ≤ 323) :
    sigma m ≤ sigmaUpper m 17 := by
  rw [sigma, sigmaUpper_eq]
  set S := (Finset.Icc 1 17).filter (fun d => d * d ≤ m ∧ d ∣ m)
  have hsub : Nat.divisors m ⊆ S ∪ S.image (fun d => m / d) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    rcases hd with ⟨hdvd, _⟩
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd hm
    have hdm : d ≤ m := Nat.le_of_dvd hm hdvd
    rw [Finset.mem_union]
    by_cases hsq : d * d ≤ m
    · left
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hd1, ?_⟩, hsq, hdvd⟩
      nlinarith
    · right
      rw [Finset.mem_image]
      refine ⟨m / d, ?_, Nat.div_div_self hdvd (by omega)⟩
      have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdvd
      have hq_pos : 1 ≤ m / d := by nlinarith
      have hq_sq : (m / d) * (m / d) ≤ m := by nlinarith
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hq_pos, ?_⟩, hq_sq, Nat.div_dvd_of_dvd hdvd⟩
      nlinarith
  have hunion : ∑ d ∈ S ∪ S.image (fun d => m / d), d ≤
      (∑ d ∈ S, d) + ∑ d ∈ S.image (fun d => m / d), d := by
    have h := Finset.sum_union_inter (s₁ := S) (s₂ := S.image (fun d => m / d)) (f := fun d => d)
    omega
  have himg : ∀ T : Finset ℕ, ∑ d ∈ T.image (fun d => m / d), d ≤ ∑ d ∈ T, m / d := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.image_insert, Finset.sum_insert has]
      by_cases hm_in : m / a ∈ s.image (fun d => m / d)
      · rw [Finset.insert_eq_of_mem hm_in]
        exact le_trans ih (Nat.le_add_left _ _)
      · rw [Finset.sum_insert hm_in]
        exact Nat.add_le_add_left ih _
  calc
    ∑ d ∈ Nat.divisors m, d
        ≤ ∑ d ∈ S ∪ S.image (fun d => m / d), d :=
          Finset.sum_le_sum_of_subset hsub
    _ ≤ (∑ d ∈ S, d) + ∑ d ∈ S.image (fun d => m / d), d := hunion
    _ ≤ (∑ d ∈ S, d) + ∑ d ∈ S, m / d :=
          Nat.add_le_add_left (himg S) _
    _ = ∑ d ∈ S, (d + m / d) := (Finset.sum_add_distrib).symm

private lemma sigma_le_chunk1 :
    ∀ k : Fin 38, let m := 151 + 2 * k.1; sigmaUpper m 17 ≤ 2 * m := by
  decide

private lemma sigma_le_chunk2 :
    ∀ k : Fin 37, let m := 227 + 2 * k.1; sigmaUpper m 17 ≤ 2 * m := by
  decide

theorem OMA.solution : OMA.R_oeis_a325638_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro m k hlo hhi hm hodd _ hk heq
  have hmod : m % 2 = 1 := by
    rcases hodd with ⟨t, rfl⟩
    omega
  have hsig : sigma m ≤ 2 * m := by
    refine le_trans (sigma_le_sigmaUpper hm (by omega)) ?_
    by_cases hsplit : m ≤ 225
    · have h := sigma_le_chunk1 ⟨(m - 151) / 2, by omega⟩
      dsimp only at h
      have hmeq : 151 + 2 * ((m - 151) / 2) = m := by omega
      rwa [hmeq] at h
    · have h := sigma_le_chunk2 ⟨(m - 227) / 2, by omega⟩
      dsimp only at h
      have hmeq : 227 + 2 * ((m - 227) / 2) = m := by omega
      rwa [hmeq] at h
  have hcl : 2 * m < clmul (2 * m) k := lt_clmul (by omega) hk
  omega
