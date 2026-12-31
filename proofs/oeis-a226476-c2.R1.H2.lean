import OMAReductions.R_oeis_a226476_c2_R1
import Mathlib

-- Step oeis-a226476-c2.R1.H2
-- Credit: @charlesbreeze
-- Credit: Michel Lagneau for A226476 and @eltociear for the corrected statement.
-- Source: https://oeis.org/A226476
-- Credit: Gemini Neon for the divisor bijection proof and its Mathlib revision.
-- Credit: GPT-6 for supervision, Mathlib references and independent verification.
-- Credit: @Palmer-LOL for the reduction and the complementary divisor identity.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/414797

theorem OMA.solution : OMA.R_oeis_a226476_c2_R1.H2 := by
  intro n r hr
  have hr_dvd : r ∣ n := (Nat.mem_divisors.mp hr).1
  have hn_ne : n ≠ 0 := (Nat.mem_divisors.mp hr).2
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn_ne
  have hnr_pos : 0 < n / r :=
    Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hr_dvd) hn_pos
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_bij (fun d _ => n / d) ?_ ?_ ?_ ?_
  · intro d hd
    have hd_dvd : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    have hd_le : n / r ≤ d := (Finset.mem_filter.mp hd).2
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd_dvd, hn_ne⟩, ?_⟩
    simpa only [Nat.div_div_self hr_dvd hn_ne] using
      Nat.div_le_div_left (a := n) hd_le hnr_pos
  · intro d1 hd1 d2 hd2 heq
    have hd1_dvd : d1 ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd1).1).1
    have hd2_dvd : d2 ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd2).1).1
    change n / d1 = n / d2 at heq
    rw [← Nat.div_div_self hd1_dvd hn_ne, heq, Nat.div_div_self hd2_dvd hn_ne]
  · intro b hb
    have hb_dvd : b ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hb).1).1
    have hb_le : b ≤ r := (Finset.mem_filter.mp hb).2
    have hb_pos : 0 < b := Nat.pos_of_dvd_of_pos hb_dvd hn_pos
    refine ⟨n / b, ?_, Nat.div_div_self hb_dvd hn_ne⟩
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hb_dvd, hn_ne⟩,
        Nat.div_le_div_left (a := n) hb_le hb_pos⟩
  · intro d hd
    have hd_dvd : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hn_pos
    have hd_q : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hn_q : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne
    rw [div_eq_div_iff hd_q hn_q, one_mul, ← Nat.cast_mul, mul_comm (n / d) d,
      Nat.mul_div_cancel' hd_dvd]
