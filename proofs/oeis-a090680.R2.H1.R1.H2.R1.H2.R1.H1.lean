import OMAReductions.R_oeis_a090680_R2_H1_R1_H2_R1_H2_R1

-- The previous proof credited @AIandLabor for the sibling argument on 1300..2600.
-- Credit: Justin Dehorty, with Codex
-- Source: https://oeis.org/A090680 and https://oeis.org/A033677
-- Statement by @eltociear. This is a bounded part of the reduction of @hafidh561.
/- On 2601..5200 every eligible divisor is at least 51. A chain of
   primes covers this entire interval, including the odd arguments.
   Each prime p covers n=p-50,...,p-1. This does not address the infinite tail. -/

open OMA.S_oeis_a090680

set_option maxHeartbeats 1200000 in
private theorem prime_cover (n : ℕ) (lo : 2600 < n) (hi : n ≤ 5200) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + 51 := by
  by_cases split3911 : n < 3911
  ·
    by_cases split3229 : n < 3229
    ·
      by_cases split2927 : n < 2927
      ·
        by_cases split2741 : n < 2741
        ·
          by_cases split2647 : n < 2647
          ·
            exact ⟨2647, by norm_num, by omega, by omega⟩
          ·
            by_cases split2693 : n < 2693
            ·
              exact ⟨2693, by norm_num, by omega, by omega⟩
            ·
              exact ⟨2741, by norm_num, by omega, by omega⟩
        ·
          by_cases split2837 : n < 2837
          ·
            by_cases split2791 : n < 2791
            ·
              exact ⟨2791, by norm_num, by omega, by omega⟩
            ·
              exact ⟨2837, by norm_num, by omega, by omega⟩
          ·
            by_cases split2887 : n < 2887
            ·
              exact ⟨2887, by norm_num, by omega, by omega⟩
            ·
              exact ⟨2927, by norm_num, by omega, by omega⟩
      ·
        by_cases split3067 : n < 3067
        ·
          by_cases split2971 : n < 2971
          ·
            exact ⟨2971, by norm_num, by omega, by omega⟩
          ·
            by_cases split3019 : n < 3019
            ·
              exact ⟨3019, by norm_num, by omega, by omega⟩
            ·
              exact ⟨3067, by norm_num, by omega, by omega⟩
        ·
          by_cases split3137 : n < 3137
          ·
            by_cases split3109 : n < 3109
            ·
              exact ⟨3109, by norm_num, by omega, by omega⟩
            ·
              exact ⟨3137, by norm_num, by omega, by omega⟩
          ·
            by_cases split3187 : n < 3187
            ·
              exact ⟨3187, by norm_num, by omega, by omega⟩
            ·
              exact ⟨3229, by norm_num, by omega, by omega⟩
    ·
      by_cases split3547 : n < 3547
      ·
        by_cases split3361 : n < 3361
        ·
          by_cases split3271 : n < 3271
          ·
            exact ⟨3271, by norm_num, by omega, by omega⟩
          ·
            by_cases split3319 : n < 3319
            ·
              exact ⟨3319, by norm_num, by omega, by omega⟩
            ·
              exact ⟨3361, by norm_num, by omega, by omega⟩
        ·
          by_cases split3457 : n < 3457
          ·
            by_cases split3407 : n < 3407
            ·
              exact ⟨3407, by norm_num, by omega, by omega⟩
            ·
              exact ⟨3457, by norm_num, by omega, by omega⟩
          ·
            by_cases split3499 : n < 3499
            ·
              exact ⟨3499, by norm_num, by omega, by omega⟩
            ·
              exact ⟨3547, by norm_num, by omega, by omega⟩
      ·
        by_cases split3739 : n < 3739
        ·
          by_cases split3643 : n < 3643
          ·
            by_cases split3593 : n < 3593
            ·
              exact ⟨3593, by norm_num, by omega, by omega⟩
            ·
              exact ⟨3643, by norm_num, by omega, by omega⟩
          ·
            by_cases split3691 : n < 3691
            ·
              exact ⟨3691, by norm_num, by omega, by omega⟩
            ·
              exact ⟨3739, by norm_num, by omega, by omega⟩
        ·
          by_cases split3823 : n < 3823
          ·
            by_cases split3779 : n < 3779
            ·
              exact ⟨3779, by norm_num, by omega, by omega⟩
            ·
              exact ⟨3823, by norm_num, by omega, by omega⟩
          ·
            by_cases split3863 : n < 3863
            ·
              exact ⟨3863, by norm_num, by omega, by omega⟩
            ·
              exact ⟨3911, by norm_num, by omega, by omega⟩
  ·
    by_cases split4561 : n < 4561
    ·
      by_cases split4201 : n < 4201
      ·
        by_cases split4027 : n < 4027
        ·
          by_cases split3947 : n < 3947
          ·
            exact ⟨3947, by norm_num, by omega, by omega⟩
          ·
            by_cases split3989 : n < 3989
            ·
              exact ⟨3989, by norm_num, by omega, by omega⟩
            ·
              exact ⟨4027, by norm_num, by omega, by omega⟩
        ·
          by_cases split4111 : n < 4111
          ·
            by_cases split4073 : n < 4073
            ·
              exact ⟨4073, by norm_num, by omega, by omega⟩
            ·
              exact ⟨4111, by norm_num, by omega, by omega⟩
          ·
            by_cases split4159 : n < 4159
            ·
              exact ⟨4159, by norm_num, by omega, by omega⟩
            ·
              exact ⟨4201, by norm_num, by omega, by omega⟩
      ·
        by_cases split4373 : n < 4373
        ·
          by_cases split4289 : n < 4289
          ·
            by_cases split4243 : n < 4243
            ·
              exact ⟨4243, by norm_num, by omega, by omega⟩
            ·
              exact ⟨4289, by norm_num, by omega, by omega⟩
          ·
            by_cases split4339 : n < 4339
            ·
              exact ⟨4339, by norm_num, by omega, by omega⟩
            ·
              exact ⟨4373, by norm_num, by omega, by omega⟩
        ·
          by_cases split4463 : n < 4463
          ·
            by_cases split4423 : n < 4423
            ·
              exact ⟨4423, by norm_num, by omega, by omega⟩
            ·
              exact ⟨4463, by norm_num, by omega, by omega⟩
          ·
            by_cases split4513 : n < 4513
            ·
              exact ⟨4513, by norm_num, by omega, by omega⟩
            ·
              exact ⟨4561, by norm_num, by omega, by omega⟩
    ·
      by_cases split4877 : n < 4877
      ·
        by_cases split4691 : n < 4691
        ·
          by_cases split4603 : n < 4603
          ·
            exact ⟨4603, by norm_num, by omega, by omega⟩
          ·
            by_cases split4651 : n < 4651
            ·
              exact ⟨4651, by norm_num, by omega, by omega⟩
            ·
              exact ⟨4691, by norm_num, by omega, by omega⟩
        ·
          by_cases split4783 : n < 4783
          ·
            by_cases split4733 : n < 4733
            ·
              exact ⟨4733, by norm_num, by omega, by omega⟩
            ·
              exact ⟨4783, by norm_num, by omega, by omega⟩
          ·
            by_cases split4831 : n < 4831
            ·
              exact ⟨4831, by norm_num, by omega, by omega⟩
            ·
              exact ⟨4877, by norm_num, by omega, by omega⟩
      ·
        by_cases split5059 : n < 5059
        ·
          by_cases split4969 : n < 4969
          ·
            by_cases split4919 : n < 4919
            ·
              exact ⟨4919, by norm_num, by omega, by omega⟩
            ·
              exact ⟨4969, by norm_num, by omega, by omega⟩
          ·
            by_cases split5011 : n < 5011
            ·
              exact ⟨5011, by norm_num, by omega, by omega⟩
            ·
              exact ⟨5059, by norm_num, by omega, by omega⟩
        ·
          by_cases split5153 : n < 5153
          ·
            by_cases split5107 : n < 5107
            ·
              exact ⟨5107, by norm_num, by omega, by omega⟩
            ·
              exact ⟨5153, by norm_num, by omega, by omega⟩
          ·
            by_cases split5197 : n < 5197
            ·
              exact ⟨5197, by norm_num, by omega, by omega⟩
            ·
              exact ⟨5237, by norm_num, by omega, by omega⟩

theorem OMA.solution : OMA.R_oeis_a090680_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  have hn : {d : ℕ | d ∣ n ∧ n ≤ d*d}.Nonempty := by
    exact ⟨n, dvd_refl _, Nat.le_mul_of_pos_right _ (by omega)⟩
  have mem : A033677 n ∣ n ∧ n ≤ A033677 n * A033677 n := Nat.sInf_mem hn
  have bound : 51 ≤ A033677 n := by
    by_contra! h
    have := Nat.mul_le_mul (show A033677 n ≤ 50 by omega) (show A033677 n ≤ 50 by omega)
    omega
  obtain ⟨p,hp,h1,h2⟩ := prime_cover n hlo hhi
  exact ⟨p,hp,h1,by omega⟩
