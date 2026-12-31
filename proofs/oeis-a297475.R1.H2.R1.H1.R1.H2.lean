import OMAReductions.R_oeis_a297475_R1_H2_R1_H1_R1

-- Step oeis-a297475.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a297475.R1.H2.R1.H1.R1
-- Credit: @huurou

open OMA.S_oeis_a297475

private lemma contra_prime {k : ℕ} (hk : InSeq k) (h5 : 5 ∣ sInf (S k))
    (p : ℕ) (hp : Nat.Prime p) (hpk : p - 1 = k) (hp2 : p % 2 = 1) (hp5 : p % 5 ≠ 0) : False := by
  have hmem : p ∈ S k := ⟨hp.pos, by rw [Nat.totient_prime hp, hpk]⟩
  have heq : p = sInf (S k) := (Rush.endpoints hk).2.2.2 p hmem (Nat.odd_iff.mpr hp2)
  rw [← heq, Nat.dvd_iff_mod_eq_zero] at h5
  exact hp5 h5

private lemma contra_mul_prime {k : ℕ} (hk : InSeq k) (h5 : 5 ∣ sInf (S k))
    (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q)
    (hpk : (p - 1) * (q - 1) = k) (hpq2 : (p * q) % 2 = 1) (hpq5 : (p * q) % 5 ≠ 0) : False := by
  have hcop : Nat.Coprime p q :=
    hp.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
  have hmem : p * q ∈ S k :=
    ⟨Nat.mul_pos hp.pos hq.pos, by
      rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq, hpk]⟩
  have heq : p * q = sInf (S k) := (Rush.endpoints hk).2.2.2 (p * q) hmem (Nat.odd_iff.mpr hpq2)
  rw [← heq, Nat.dvd_iff_mod_eq_zero] at h5
  exact hpq5 h5

theorem OMA.solution : OMA.R_oeis_a297475_R1_H2_R1_H1_R1.H2 := by
  intro k hk1 hk2 hk _ h4 h35 h5 _
  exfalso
  have hcases :
      k = 156 ∨ k = 160 ∨ k = 168 ∨ k = 180 ∨ k = 192 ∨ k = 200 ∨
      k = 204 ∨ k = 216 ∨ k = 220 ∨ k = 228 ∨ k = 240 ∨ k = 252 ∨
      k = 260 ∨ k = 264 ∨ k = 276 ∨ k = 280 ∨ k = 288 ∨ k = 300 := by
    obtain ⟨m, hm⟩ := h4
    rcases h35 with ⟨a, ha⟩ | ⟨a, ha⟩ <;> omega
  rcases hcases with
    rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact contra_prime hk h5 157 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact contra_mul_prime hk h5 11 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact contra_mul_prime hk h5 7 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact contra_prime hk h5 181 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact contra_prime hk h5 193 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact contra_mul_prime hk h5 3 101 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact contra_mul_prime hk h5 3 103 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact contra_mul_prime hk h5 13 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact contra_mul_prime hk h5 11 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact contra_prime hk h5 229 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact contra_prime hk h5 241 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact contra_mul_prime hk h5 7 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact contra_mul_prime hk h5 3 131 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact contra_mul_prime hk h5 13 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact contra_prime hk h5 277 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact contra_prime hk h5 281 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact contra_mul_prime hk h5 17 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact contra_mul_prime hk h5 11 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
