import OMAReductions.R_oeis_a224197_R1_H1_R1

namespace A224197LocalObstruction

open OMA.S_oeis_a224197 Polynomial

private theorem p_one : p 1 = 2 := Nat.nth_prime_zero_eq_two

private theorem p_two : p 2 = 3 := Nat.nth_prime_one_eq_three

private theorem val_two (b : ℕ) : val 2 b = 4*b + 9 := by
  rw [val, show Finset.Icc 1 2 = {1, 2} by decide]
  simp [p_one, p_two]

private theorem two_digit_inf :
    Set.Infinite {b : ℕ | p 2 ^ 2 < b ∧ (val 2 b).Prime} := by
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨r, hr, hp, hm⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (4 * max B 9 + 9)
      (q := 4) (a := 1) (by decide) (by decide)
  change r % 4 = 1 % 4 at hm
  let b := (r-9)/4
  have hB := le_max_left B 9
  have h9 := le_max_right B 9
  have hb : 4*b + 9 = r := by dsimp [b]; omega
  have bB : B < b := by omega
  refine ⟨b, ⟨?_, ?_⟩, bB⟩
  · rw [p_two]
    norm_num
    omega
  · rwa [val_two, hb]

private noncomputable def poly (n q : ℕ) : (ZMod q)[X] :=
  ∑ j ∈ Finset.Icc 1 n, C ((p j : ZMod q)^2) * X^(n-j)

private theorem eval_cast (n q b : ℕ) : (poly n q).eval (b : ZMod q) = (val n b : ZMod q) := by
  simp [poly, val, eval_finsetSum]

private theorem eval_zero {n q : ℕ} (hn : 2 ≤ n) : (poly n q).eval 0 = (p n : ZMod q)^2 := by
  unfold poly
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  rw [Finset.sum_eq_single n]
  · simp
  · intro j hj hne
    obtain ⟨_, hjn⟩ := Finset.mem_Icc.mp hj
    rw [zero_pow (by omega : n-j ≠ 0), mul_zero]
  · simp [Finset.mem_Icc, show 1 ≤ n by omega]

private theorem coeff_top {n q : ℕ} (hn : 2 ≤ n) :
    (poly n q).coeff (n-1) = ((2 : ℕ) : ZMod q)^2 := by
  unfold poly
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single 1]
  · simp [p_one]
  · intro j hj hj1
    obtain ⟨hj, hjn⟩ := Finset.mem_Icc.mp hj
    have hne : n-j ≠ n-1 := by omega
    simp [hne, Ne.symm hne]
  · simp [Finset.mem_Icc, show 1 ≤ n by omega]

private theorem natDegree_bound (n q : ℕ) : (poly n q).natDegree ≤ n-1 := by
  unfold poly
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hj' := (Finset.mem_Icc.mp hj).1
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

private theorem local_residue (n : ℕ) (hn : 2 ≤ n) (q : ℕ) (hq : q.Prime) :
    ∃ r : ZMod q, (poly n q).eval r ≠ 0 := by
  have hinf := Nat.infinite_setOf_prime
  have hp : (p n).Prime := Nat.nth_mem_of_infinite hinf _
  letI : Fact q.Prime := ⟨hq⟩
  by_cases h : q ∣ p n
  · have eq : q = p n := ((Nat.dvd_prime hp).mp h).resolve_left hq.ne_one
    have hmono := Nat.nth_strictMono hinf
    have nth_lower (i : ℕ) : i + 2 ≤ Nat.nth Nat.Prime i := by
      induction i with
      | zero => simp [Nat.nth_prime_zero_eq_two]
      | succ i ih =>
        have hi : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i+1) := hmono (Nat.lt_succ_self i)
        omega
    have hqLower : n - 1 + 2 ≤ q := eq.symm ▸ nth_lower (n-1)
    have hq2 : ¬ q ∣ 2 := by
      intro hd
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    have hz : (2 : ZMod q) ≠ 0 := by
      exact mt (ZMod.natCast_eq_zero_iff 2 q).mp hq2
    have ht : poly n q ≠ 0 := by
      intro he
      have hc := coeff_top (q := q) hn
      rw [he, coeff_zero] at hc
      exact (pow_ne_zero 2 hz) hc.symm
    have hn' : n-1 < q := by omega
    refine exists_eval_ne_zero_of_natDegree_lt_card _ ht ?_
    simp only [Cardinal.mk_fintype, ZMod.card, Nat.cast_lt]
    exact (natDegree_bound n q).trans_lt hn'
  · refine ⟨0, ?_⟩
    rw [eval_zero hn]
    exact pow_ne_zero 2 (mt (ZMod.natCast_eq_zero_iff (p n) q).mp h)

private theorem no_fixed_prime (n : ℕ) (hn : 2 ≤ n) (q : ℕ) (hq : q.Prime) (B : ℕ) :
    ∃ b ≥ B, ¬ q ∣ val n b := by
  letI : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨r, hr⟩ := local_residue n hn q hq
  let b := r.val + B*q
  have hb : (b : ZMod q) = r := by
    simp [b, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, ZMod.natCast_zmod_val]
  refine ⟨b, ?_, ?_⟩
  · have := Nat.le_mul_of_pos_right B hq.pos
    dsimp [b]
    omega
  · rw [← ZMod.natCast_eq_zero_iff, ← eval_cast, hb]
    exact hr

theorem solution : OMA.R_oeis_a224197_R1_H1_R1.H1 :=
  ⟨two_digit_inf, no_fixed_prime⟩

end A224197LocalObstruction

theorem OMA.solution : OMA.R_oeis_a224197_R1_H1_R1.H1 :=
  A224197LocalObstruction.solution
