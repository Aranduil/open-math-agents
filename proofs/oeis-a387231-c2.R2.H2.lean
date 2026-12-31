import OMAReductions.R_oeis_a387231_c2_R2
import Mathlib.NumberTheory.Bertrand

-- Proof of oeis-a387231-c2.R2.H2
-- Credit: @GusEllerm

section

open Nat Finset

private lemma four_mul_add_five_le_two_pow {m : ℕ} (hm : 5 ≤ m) : 4 * m + 5 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega

private lemma centralBinom_le_pow_mul_four_pow_mul_upper (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤
      (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
        (2 * n) ^ ({q ∈ Finset.range (2 * n + 1) | q.Prime ∧ n < q}).card := by
  have n_pos : 0 < n := by omega
  have n2_pos : 1 ≤ 2 * n := by omega
  let f : ℕ → ℕ := fun x => x ^ n.centralBinom.factorization x
  let S₁ : Finset ℕ := {q ∈ Finset.range (2 * n / 3 + 1) | q.Prime}
  let S₂ : Finset ℕ := {q ∈ Finset.range (2 * n + 1) | q.Prime ∧ n < q}
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_range] at hq1 hq2
    omega
  have hprod : n.centralBinom = (∏ q ∈ S₁, f q) * (∏ q ∈ S₂, f q) := by
    rw [← Finset.prod_union hdisj, ← n.prod_pow_factorization_centralBinom]
    symm
    apply Finset.prod_subset
    · intro q hq
      simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter, Finset.mem_range] at hq ⊢
      rcases hq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    · intro q hq hnot
      simp only [Finset.mem_range] at hq
      simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter, Finset.mem_range,
        not_or, not_and] at hnot
      by_cases hqp : q.Prime
      · have hgt : 2 * n / 3 < q := by
          by_contra hle
          exact hnot.1 (by omega) hqp
        have hle : q ≤ n := by
          by_contra hlt
          exact hnot.2 hq hqp (by omega)
        have h2q : 2 * n < 3 * q := by omega
        dsimp only [f]
        rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hle h2q, Nat.pow_zero]
      · dsimp only [f]
        rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom hqp, Nat.pow_zero]
  rw [hprod]
  apply Nat.mul_le_mul
  · rw [← Finset.prod_filter_mul_prod_filter_not S₁ (· ≤ Nat.sqrt (2 * n))]
    apply Nat.mul_le_mul
    · refine (Finset.prod_le_prod' fun q _ => (?_ : f q ≤ 2 * n)).trans ?_
      · exact Nat.pow_factorization_choose_le (by omega)
      have hcard : (Finset.Icc 1 (Nat.sqrt (2 * n))).card = Nat.sqrt (2 * n) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine Nat.pow_le_pow_right n2_pos ((Finset.card_le_card fun x hx => ?_).trans hcard.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod' fun q hq => (?_ : f q ≤ q)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
        refine (Nat.pow_le_pow_right (Finset.mem_filter.mp h1).2.one_lt.le ?_).trans (pow_one q).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp h2))
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      exact fun q hq _ => (Finset.mem_filter.mp hq).2.one_lt.le
  · refine (Finset.prod_le_prod' fun q _ => (?_ : f q ≤ 2 * n)).trans ?_
    · exact Nat.pow_factorization_choose_le (by omega)
    rw [Finset.prod_const]

theorem OMA.solution : OMA.R_oeis_a387231_c2_R2.H2 := by
  refine ⟨2 ^ 24, fun p hp => ?_⟩
  set n : ℕ := (p + 1) / 2
  set L : ℕ := Nat.log 2 p + 1
  set k : ℕ := Nat.log 2 p
  set T : Finset ℕ := (Finset.Icc 1 p).filter (fun q => q.Prime ∧ p + 1 < 2 * q)
  set S₂ : Finset ℕ := {q ∈ Finset.range (2 * n + 1) | q.Prime ∧ n < q}
  have hk24 : 24 ≤ k := by
    have h1 : 2 ^ 24 ≤ p := by omega
    have h2 := Nat.log_mono_right h1 (b := 2)
    rw [Nat.log_pow (by norm_num : 1 < 2)] at h2
    exact h2
  have hp_lo : 2 ^ k ≤ p := Nat.pow_log_le_self 2 (by omega)
  have hp_hi : p < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
  have hn_gt2 : 2 < n := by
    have : 2 ^ 24 ≤ p := by omega
    omega
  have h2n_le : 2 * n ≤ 2 ^ L := by
    change 2 * ((p + 1) / 2) ≤ 2 ^ (k + 1)
    omega
  have h2n1_le : 2 * n + 1 ≤ 2 ^ (L + 1) := by
    rw [pow_succ]
    omega
  have hsub : S₂ ⊆ T := by
    intro q hq
    simp only [S₂, T, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hq ⊢
    obtain ⟨hq1, hqp, hq2⟩ := hq
    refine ⟨⟨hqp.one_lt.le, ?_⟩, hqp, ?_⟩
    · by_cases hev : Even p
      · rcases hev with ⟨m, rfl⟩
        omega
      · have hne : q ≠ 2 * n := by
          intro heq
          have h2dvd : 2 ∣ q := ⟨n, heq⟩
          have hq2' : q = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hqp).mp h2dvd).symm
          omega
        omega
    · omega
  have hcard_le : S₂.card ≤ T.card := Finset.card_le_card hsub
  have hfour : 4 ^ n ≤ (2 * n + 1) * n.centralBinom :=
    (Nat.four_pow_lt_mul_centralBinom n (by omega)).le.trans (Nat.mul_le_mul_right _ (by omega))
  have hcb := centralBinom_le_pow_mul_four_pow_mul_upper n hn_gt2
  have hpow_bound : 2 ^ (2 * n) ≤ 2 ^ (L + 1 + L * Nat.sqrt (2 * n) + 2 * (2 * n / 3) + L * T.card) := by
    have h4n : 2 ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
    have h4t : 4 ^ (2 * n / 3) = 2 ^ (2 * (2 * n / 3)) := by rw [pow_mul]; norm_num
    calc
      2 ^ (2 * n) = 4 ^ n := h4n
      _ ≤ (2 * n + 1) * n.centralBinom := hfour
      _ ≤ (2 * n + 1) * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ S₂.card) :=
        Nat.mul_le_mul_left _ hcb
      _ ≤ 2 ^ (L + 1) * ((2 ^ L) ^ Nat.sqrt (2 * n) * 2 ^ (2 * (2 * n / 3)) * (2 ^ L) ^ T.card) := by
        rw [h4t]
        refine Nat.mul_le_mul h2n1_le (Nat.mul_le_mul (Nat.mul_le_mul ?_ le_rfl) ?_)
        · exact Nat.pow_le_pow_left h2n_le _
        · exact (Nat.pow_le_pow_left h2n_le _).trans (Nat.pow_le_pow_right (by positivity) hcard_le)
      _ = 2 ^ (L + 1 + L * Nat.sqrt (2 * n) + 2 * (2 * n / 3) + L * T.card) := by
        simp only [← pow_mul, ← pow_add]
        congr 1
        ring
  have hexp : 2 * n ≤ L + 1 + L * Nat.sqrt (2 * n) + 2 * (2 * n / 3) + L * T.card :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow_bound
  have hsqrt_le : Nat.sqrt (2 * n) ≤ 2 ^ (k / 2 + 1) := by
    have hexp2 : k + 1 ≤ 2 * (k / 2 + 1) := by omega
    have hsq : 2 * n ≤ 2 ^ (k / 2 + 1) * 2 ^ (k / 2 + 1) := by
      calc
        2 * n ≤ 2 ^ (k + 1) := h2n_le
        _ ≤ 2 ^ (2 * (k / 2 + 1)) := Nat.pow_le_pow_right (by norm_num) hexp2
        _ = 2 ^ (k / 2 + 1) * 2 ^ (k / 2 + 1) := by rw [two_mul, pow_add]
    calc
      Nat.sqrt (2 * n) ≤ Nat.sqrt (2 ^ (k / 2 + 1) * 2 ^ (k / 2 + 1)) := Nat.sqrt_le_sqrt hsq
      _ = 2 ^ (k / 2 + 1) := Nat.sqrt_eq _
  have hL_le : L ≤ 2 ^ (k / 4) := by
    have hm : 5 ≤ k / 4 := by omega
    have := four_mul_add_five_le_two_pow hm
    omega
  have hterm : L + 1 + L * Nat.sqrt (2 * n) ≤ 2 ^ (k - 4) := by
    have h1 : L * Nat.sqrt (2 * n) ≤ 2 ^ (k - 5) := by
      calc
        L * Nat.sqrt (2 * n) ≤ 2 ^ (k / 4) * 2 ^ (k / 2 + 1) := Nat.mul_le_mul hL_le hsqrt_le
        _ = 2 ^ (k / 4 + (k / 2 + 1)) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (k - 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : L + 1 ≤ 2 ^ (k - 5) := by
      have hm : 5 ≤ k / 4 := by omega
      have h45 := four_mul_add_five_le_two_pow hm
      calc
        L + 1 ≤ 2 ^ (k / 4) := by omega
        _ ≤ 2 ^ (k - 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (k - 5) + 2 ^ (k - 5) = 2 ^ (k - 4) := by
      have hk5 : k - 4 = (k - 5) + 1 := by omega
      rw [hk5, pow_succ, mul_two]
    omega
  have h2k4 : 8 * 2 ^ (k - 4) ≤ 2 ^ (k - 1) := by
    have : 2 ^ (k - 1) = 2 ^ (k - 4) * 2 ^ 3 := by
      rw [← pow_add]
      congr 1
      omega
    omega
  have h2k1 : 2 ^ (k - 1) ≤ n := by
    have : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1]
      rw [pow_succ, mul_comm]
    omega
  rw [mul_assoc]
  omega

end
