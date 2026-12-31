import OMAReductions.R_oeis_a006667_R1_H1_R1_H1_R1

-- Step oeis-a006667.R1.H1.R1.H1.R1.H1: the two power bounds confine j to a window lo(n) <= j < lo(n)+4,
-- where 2^(lo+4) < n*6^n <= 2^(lo+5); the kernel checks T^[j] n != 5 on each window.

namespace A006667W
open OMA.S_oeis_a006667

def lo (n : ℕ) : ℕ := ((List.range 2000).find? (fun j => decide (n * 6 ^ n ≤ 2 ^ (j + 5)))).getD 0

def ok (n : ℕ) : Bool :=
  decide (2 ^ (lo n + 4) < n * 6 ^ n) && decide (n * 6 ^ n ≤ 2 ^ (lo n + 5)) && (List.range 4).all (fun i => (T^[lo n + i]) n != 5)

set_option maxRecDepth 100000 in
theorem tab : ∀ n : Fin 299, ok (n.val + 2) = true := by decide +kernel

theorem window (n j : ℕ) (hn2 : 2 ≤ n) (hn : n ≤ 300) (h1 : n * 6 ^ n ≤ 2 ^ (j + 5))
    (h2 : (2 ^ (j + 5)) ^ 4 ≤ (n * 6 ^ n) ^ 4 * (n + 1)) : (T^[j]) n ≠ 5 := by
  have ht := tab ⟨n - 2, by omega⟩
  simp only [Nat.sub_add_cancel hn2] at ht
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    bne_iff_ne, ne_eq] at ht
  obtain ⟨⟨ha, hA⟩, hb⟩ := ht
  have hlo : lo n ≤ j := by
    by_contra hc
    have : 2 ^ (j + 5) ≤ 2 ^ (lo n + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact absurd (lt_of_le_of_lt (h1.trans this) ha) (lt_irrefl _)
  have hhi : j < lo n + 4 := by
    by_contra hc
    have hj : 2 ^ (lo n + 9) ≤ 2 ^ (j + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e : 2 ^ (lo n + 9) = 2 ^ (lo n + 5) * 16 := by rw [pow_add 2 (lo n + 5) 4]; norm_num
    have h4 : (n * 6 ^ n * 16) ^ 4 ≤ (n * 6 ^ n) ^ 4 * (n + 1) := by
      calc (n * 6 ^ n * 16) ^ 4 ≤ (2 ^ (lo n + 5) * 16) ^ 4 := by
            exact Nat.pow_le_pow_left (Nat.mul_le_mul_right 16 hA) 4
        _ = (2 ^ (lo n + 9)) ^ 4 := by rw [e]
        _ ≤ (2 ^ (j + 5)) ^ 4 := Nat.pow_le_pow_left hj 4
        _ ≤ _ := h2
    have hpos : 0 < (n * 6 ^ n) ^ 4 := by positivity
    rw [mul_pow, show (16 : ℕ) ^ 4 = 65536 by norm_num] at h4
    have h5 : (n * 6 ^ n) ^ 4 * (n + 1) < (n * 6 ^ n) ^ 4 * 65536 :=
      Nat.mul_lt_mul_of_pos_left (by omega) hpos
    exact absurd (lt_of_le_of_lt h4 h5) (lt_irrefl _)
  have := hb (j - lo n) (by omega)
  rwa [Nat.add_sub_cancel' hlo] at this

end A006667W

open OMA.S_oeis_a006667 in
theorem OMA.solution : OMA.R_oeis_a006667_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a006667_R1_H1_R1_H1_R1.H1
  intro n j hn hn2 h1 h2
  exact A006667W.window n j hn2 (by omega) h1 h2
