import OMAReductions.R_wp_agrawal_s_conjecture_R1_H4_R2_H3_R1

/- Finite check for n ≤ 300. Here m = p ^ k, and d is a small divisor of n that certifies that n is composite
(we take d = n.minFac). The conditions are nested so that the kernel prunes most cases early. -/
set_option synthInstance.maxSize 999 in
private lemma chk : ∀ n < 301, ∀ p < 13, 1 < p ∧ Odd p ∧ p ^ (n - 1) ≡ 1 [MOD n] → ∀ d < 18, 1 < d ∧ d ∣ n →
    ∀ m < 150, p ∣ m ∧ m ∣ n + 1 ∧ (m * p + 1) * d ≤ n → m * p ∣ n ^ 2 - 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_wp_agrawal_s_conjecture_R1_H4_R2_H3_R1.H1 :=
  by
  intro n p k hn h1 hnp hp _ hc _ hm _ _ hf _ _ ho hd
  have hk : k ≠ 0 := by omega
  have h2 := (Nat.minFac_prime h1.ne').one_lt
  have hs := Nat.minFac_sq_le_self (by omega) hnp
  rw [pow_succ] at hm ⊢
  have hb : p ^ k * p < 150 := by nlinarith
  have hpk : p ≤ p ^ k := Nat.le_self_pow hk p
  exact chk n (by omega) p (by nlinarith) ⟨hp.one_lt, ho, hf⟩ _ (by nlinarith) ⟨h2, n.minFac_dvd⟩
    _ (by nlinarith [hp.pos]) ⟨dvd_pow_self p hk, hd, hm⟩
