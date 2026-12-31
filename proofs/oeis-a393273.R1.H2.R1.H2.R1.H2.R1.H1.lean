import OMAReductions.R_oeis_a393273_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a393273.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @qwe75983 with OpenAI Codex
-- Source: @chenran818's prime-gap condition in R1. A desk note by
-- @Allknowingroger reports a longer finite range by full prime enumeration.
-- Here Chebyshev's bound lets a sparse covering suffice.

namespace OMA.P_oeis_a393273_R1_H2_R1_H2_R1_H2_R1_H1

open Nat

/-- A bound for the indices, independent of the gap certificate. -/
lemma count_bound : 1713 < primeCounting 26000 := by
  have h := (Chebyshev.psi_ge 26000).trans (Chebyshev.psi_le_primeCounting_mul_log 26000)
  have b : Real.log (26000 : ℝ) ≤ 15 * Real.log 2 := by
    have g := Real.log_le_log (by norm_num : (0 : ℝ) < 26000)
      (show (26000 : ℝ) ≤ 2 ^ 15 by norm_num)
    rw [Real.log_pow] at g
    exact_mod_cast g
  have c : Real.log (26000 + 1 : ℝ) ≤ 15 * Real.log 2 := by
    have g := Real.log_le_log (by norm_num : (0 : ℝ) < 26000 + 1)
      (show (26000 + 1 : ℝ) ≤ 2 ^ 15 by norm_num)
    rw [Real.log_pow] at g
    exact_mod_cast g
  by_contra! he
  have hle : (primeCounting 26000 : ℝ) ≤ 1713 := by exact_mod_cast he
  push_cast at h
  have e := mul_le_mul hle b (Real.log_nonneg (by norm_num)) (by norm_num)
  linarith only [h, c, e, Real.log_pos (show (1 : ℝ) < 2 by norm_num)]

/-- Above 162, coprimality with 162! certifies primes below 163². -/
def landmark (p : ℕ) : Bool :=
  decide (162 < p ∧ p < 163^2) && (p.gcd (factorial 162) == 1)

lemma landmark_prime {p : ℕ} (h : landmark p = true) : p.Prime := by
  simp only [landmark, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨ha, hb⟩, hg⟩ := h
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have hl : p.minFac ≤ 162 := by nlinarith
  have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial (Nat.minFac_pos p) hl)
  rw [hg] at hd
  exact (Nat.minFac_prime (by omega : p ≠ 1)).ne_one (Nat.eq_one_of_dvd_one hd)

/-- Each landmark extends the covered interval to its immediate left. -/
def covers (lo : ℕ) : List ℕ → Bool
  | [] => decide (26000 < lo)
  | p :: ps => landmark p && decide (p ≤ lo + 284) && covers p ps

lemma covers_sound (lo : ℕ) (ps : List ℕ) (h : covers lo ps = true)
    (x : ℕ) (hl : lo ≤ x) (hu : x ≤ 26000) :
    ∃ p : ℕ, Nat.Prime p ∧ x < p ∧ p ≤ x + 284 := by
  induction ps generalizing lo with
  | nil =>
    simp [covers] at h
    omega
  | cons p ps ih =>
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases e : x < p
    · exact ⟨p, landmark_prime h.1.1, e, h.1.2.trans (Nat.add_le_add_right hl _)⟩
    · exact ih p h.2 (le_of_not_gt e)

set_option maxRecDepth 4096 in
lemma next_bound (x : ℕ) (hu : x ≤ 26000) :
    ∃ p : ℕ, Nat.Prime p ∧ x < p ∧ p ≤ x + 284 := by
  refine covers_sound 0
    [283, 563, 839, 1123, 1399, 1669, 1951, 2221, 2503, 2777, 3061,
     3343, 3623, 3907, 4177, 4457, 4733, 5011, 5281, 5563, 5843, 6121,
     6397, 6679, 6961, 7243, 7523, 7793, 8069, 8353, 8629, 8893, 9173,
     9439, 9721, 9973, 10253, 10531, 10799, 11083, 11353, 11633, 11909, 12163,
     12437, 12721, 13003, 13267, 13537, 13807, 14087, 14369, 14653, 14929, 15199,
     15473, 15749, 16033, 16301, 16573, 16843, 17123, 17401, 17683, 17959, 18233,
     18517, 18797, 19081, 19333, 19609, 19891, 20173, 20443, 20719, 21001, 21283,
     21563, 21841, 22123, 22397, 22679, 22963, 23227, 23509, 23789, 24071, 24337,
     24611, 24889, 25171, 25453, 25733, 26017]
    ?_ x (zero_le _) hu
  rfl

lemma gap (j : ℕ) (hj : j ≤ 1712) : nth Nat.Prime (j+2) - nth Nat.Prime (j+1) ≤ 284 := by
  have hs : j + 1 < count Nat.Prime 26001 :=
    lt_of_le_of_lt (show j + 1 ≤ 1713 by omega) count_bound
  have ht := Nat.nth_lt_of_lt_count hs
  obtain ⟨p, hp, hl, hr⟩ := next_bound (nth Nat.Prime (j+1)) (by omega)
  have hle : nth Nat.Prime (j+2) ≤ p := by
    have hlt : nth Nat.Prime (j+1) < nth Nat.Prime (count Nat.Prime p) := by
      rwa [Nat.nth_count hp]
    have hw := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp hlt
    have hb := Nat.nth_monotone Nat.infinite_setOfPred_prime (show j+2 ≤ count Nat.Prime p from hw)
    rwa [Nat.nth_count hp] at hb
  omega

end OMA.P_oeis_a393273_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a393273_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n h₁ h₂ j hj
  have hg := OMA.P_oeis_a393273_R1_H2_R1_H2_R1_H2_R1_H1.gap j (hj.trans h₂)
  have hsmall : n.sqrt.sqrt ≤ 6 :=
    (Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt h₂)).trans (by norm_num)
  have hpos : 0 < n.sqrt.sqrt := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr (by omega))
  refine le_trans (b := 142) (by omega) ?_
  rw [Nat.le_div_iff_mul_le hpos]
  omega
