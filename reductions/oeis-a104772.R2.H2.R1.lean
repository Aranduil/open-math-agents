import OMAReductions.R_oeis_a104772_R2
import Mathlib

/-!
Threshold split of `oeis-a104772.R2.H2` at `k = 4000`.

`H1` is the finite range `4 ≤ k ≤ 4000`, proved below as `H1_holds`: for every qualifying `k` an
explicit displacement makes both `k - d` and `k + d` prime, which gives the bound through
`displacement_iff`; every other `k` contradicts a hypothesis. `H2` is the open range `k > 4000`.
-/

namespace OMA.R_oeis_a104772_R2_H2_R1

open OMA.S_oeis_a104772 ArithmeticFunction

private theorem blk_4 (k : ℕ) (hlo : 4 ≤ k) (hhi : k ≤ 53) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (14 : ℕ)^2 - 9*1^2 = 14^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 14 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (26 : ℕ)^2 - 9*1^2 = 26^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 26 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (34 : ℕ)^2 - 9*1^2 = 34^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 34 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (40 : ℕ)^2 - 9*1^2 = 40^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 40 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (44 : ℕ)^2 - 9*1^2 = 44^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 44 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (49 : ℕ)^2 - 9*4^2 = 49^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 49 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp

private theorem blk_54 (k : ℕ) (hlo : 54 ≤ k) (hhi : k ≤ 103) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (62 : ℕ)^2 - 9*3^2 = 62^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 62 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (64 : ℕ)^2 - 9*1^2 = 64^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 64 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (68 : ℕ)^2 - 9*5^2 = 68^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 68 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (74 : ℕ)^2 - 9*5^2 = 74^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 74 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (82 : ℕ)^2 - 9*5^2 = 82^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 82 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (86 : ℕ)^2 - 9*1^2 = 86^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 86 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (94 : ℕ)^2 - 9*5^2 = 94^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 94 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (95 : ℕ)^2 - 9*2^2 = 95^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 95 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp

private theorem blk_104 (k : ℕ) (hlo : 104 ≤ k) (hhi : k ≤ 153) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (104 : ℕ)^2 - 9*1^2 = 104^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 104 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (106 : ℕ)^2 - 9*1^2 = 106^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 106 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (110 : ℕ)^2 - 9*1^2 = 110^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 110 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (112 : ℕ)^2 - 9*5^2 = 112^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 112 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (119 : ℕ)^2 - 9*4^2 = 119^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 119 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (124 : ℕ)^2 - 9*5^2 = 124^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 124 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (125 : ℕ)^2 - 9*4^2 = 125^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 125 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (128 : ℕ)^2 - 9*7^2 = 128^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 128 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (134 : ℕ)^2 - 9*1^2 = 134^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 134 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (145 : ℕ)^2 - 9*2^2 = 145^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 145 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (146 : ℕ)^2 - 9*11^2 = 146^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 146 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (152 : ℕ)^2 - 9*5^2 = 152^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 152 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3

private theorem blk_154 (k : ℕ) (hlo : 154 ≤ k) (hhi : k ≤ 203) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (154 : ℕ)^2 - 9*1^2 = 154^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 154 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (161 : ℕ)^2 - 9*4^2 = 161^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 161 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (164 : ℕ)^2 - 9*5^2 = 164^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 164 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (166 : ℕ)^2 - 9*5^2 = 166^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 166 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (169 : ℕ)^2 - 9*4^2 = 169^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 169 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (172 : ℕ)^2 - 9*3^2 = 172^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 172 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (182 : ℕ)^2 - 9*3^2 = 182^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 182 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (184 : ℕ)^2 - 9*9^2 = 184^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 184 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (187 : ℕ)^2 - 9*2^2 = 187^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 187 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (190 : ℕ)^2 - 9*3^2 = 190^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 190 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (194 : ℕ)^2 - 9*1^2 = 194^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 194 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (203 : ℕ)^2 - 9*8^2 = 203^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 203 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_204 (k : ℕ) (hlo : 204 ≤ k) (hhi : k ≤ 253) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (205 : ℕ)^2 - 9*2^2 = 205^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 205 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (208 : ℕ)^2 - 9*5^2 = 208^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 208 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (209 : ℕ)^2 - 9*6^2 = 209^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 209 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (214 : ℕ)^2 - 9*5^2 = 214^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 214 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (215 : ℕ)^2 - 9*6^2 = 215^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 215 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (220 : ℕ)^2 - 9*3^2 = 220^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 220 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (224 : ℕ)^2 - 9*9^2 = 224^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 224 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (236 : ℕ)^2 - 9*1^2 = 236^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 236 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (238 : ℕ)^2 - 9*13^2 = 238^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 238 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (242 : ℕ)^2 - 9*3^2 = 242^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 242 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (244 : ℕ)^2 - 9*11^2 = 244^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 244 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (248 : ℕ)^2 - 9*3^2 = 248^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 248 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (250 : ℕ)^2 - 9*7^2 = 250^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 250 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq

private theorem blk_254 (k : ℕ) (hlo : 254 ≤ k) (hhi : k ≤ 303) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (254 : ℕ)^2 - 9*1^2 = 254^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 254 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (259 : ℕ)^2 - 9*6^2 = 259^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 259 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (260 : ℕ)^2 - 9*1^2 = 260^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 260 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (265 : ℕ)^2 - 9*14^2 = 265^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 265 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (266 : ℕ)^2 - 9*1^2 = 266^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 266 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (268 : ℕ)^2 - 9*13^2 = 268^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 268 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (274 : ℕ)^2 - 9*1^2 = 274^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 274 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (278 : ℕ)^2 - 9*5^2 = 278^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 278 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (284 : ℕ)^2 - 9*9^2 = 284^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 284 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (289 : ℕ)^2 - 9*6^2 = 289^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 289 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (292 : ℕ)^2 - 9*5^2 = 292^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 292 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (296 : ℕ)^2 - 9*5^2 = 296^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 296 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (299 : ℕ)^2 - 9*6^2 = 299^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 299 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3

private theorem blk_304 (k : ℕ) (hlo : 304 ≤ k) (hhi : k ≤ 353) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (304 : ℕ)^2 - 9*9^2 = 304^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 304 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (314 : ℕ)^2 - 9*1^2 = 314^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 314 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (316 : ℕ)^2 - 9*11^2 = 316^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 316 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (319 : ℕ)^2 - 9*4^2 = 319^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 319 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (320 : ℕ)^2 - 9*9^2 = 320^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 320 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (326 : ℕ)^2 - 9*11^2 = 326^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 326 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (329 : ℕ)^2 - 9*6^2 = 329^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 329 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (334 : ℕ)^2 - 9*1^2 = 334^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 334 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (335 : ℕ)^2 - 9*6^2 = 335^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 335 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨16, by norm_num, by norm_num,
      by rw [show (341 : ℕ)^2 - 9*16^2 = 341^2 - (48)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 341 48 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨25, by norm_num, by norm_num,
      by rw [show (344 : ℕ)^2 - 9*25^2 = 344^2 - (75)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 344 75 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (346 : ℕ)^2 - 9*11^2 = 346^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 346 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (350 : ℕ)^2 - 9*1^2 = 350^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 350 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp

private theorem blk_354 (k : ℕ) (hlo : 354 ≤ k) (hhi : k ≤ 403) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact absurd (by norm_num) h3
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (355 : ℕ)^2 - 9*6^2 = 355^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 355 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (358 : ℕ)^2 - 9*3^2 = 358^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 358 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨23, by norm_num, by norm_num,
      by rw [show (362 : ℕ)^2 - 9*23^2 = 362^2 - (69)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 362 69 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (364 : ℕ)^2 - 9*5^2 = 364^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 364 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (370 : ℕ)^2 - 9*1^2 = 370^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 370 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (374 : ℕ)^2 - 9*5^2 = 374^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 374 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (376 : ℕ)^2 - 9*1^2 = 376^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 376 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (385 : ℕ)^2 - 9*4^2 = 385^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 385 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (391 : ℕ)^2 - 9*6^2 = 391^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 391 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (392 : ℕ)^2 - 9*3^2 = 392^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 392 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (394 : ℕ)^2 - 9*5^2 = 394^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 394 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (398 : ℕ)^2 - 9*15^2 = 398^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 398 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (403 : ℕ)^2 - 9*2^2 = 403^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 403 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_404 (k : ℕ) (hlo : 404 ≤ k) (hhi : k ≤ 453) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (404 : ℕ)^2 - 9*5^2 = 404^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 404 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (410 : ℕ)^2 - 9*3^2 = 410^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 410 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (418 : ℕ)^2 - 9*7^2 = 418^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 418 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (422 : ℕ)^2 - 9*7^2 = 422^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 422 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (424 : ℕ)^2 - 9*5^2 = 424^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 424 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (425 : ℕ)^2 - 9*2^2 = 425^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 425 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (427 : ℕ)^2 - 9*2^2 = 427^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 427 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (434 : ℕ)^2 - 9*5^2 = 434^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 434 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (436 : ℕ)^2 - 9*1^2 = 436^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 436 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (437 : ℕ)^2 - 9*2^2 = 437^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 437 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (446 : ℕ)^2 - 9*1^2 = 446^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 446 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (448 : ℕ)^2 - 9*3^2 = 448^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 448 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (451 : ℕ)^2 - 9*4^2 = 451^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 451 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (452 : ℕ)^2 - 9*3^2 = 452^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 452 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3

private theorem blk_454 (k : ℕ) (hlo : 454 ≤ k) (hhi : k ≤ 503) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (454 : ℕ)^2 - 9*11^2 = 454^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 454 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (458 : ℕ)^2 - 9*3^2 = 458^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 458 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (460 : ℕ)^2 - 9*1^2 = 460^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 460 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (464 : ℕ)^2 - 9*1^2 = 464^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 464 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (469 : ℕ)^2 - 9*10^2 = 469^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 469 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (473 : ℕ)^2 - 9*2^2 = 473^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 473 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (476 : ℕ)^2 - 9*5^2 = 476^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 476 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (481 : ℕ)^2 - 9*6^2 = 481^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 481 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (482 : ℕ)^2 - 9*7^2 = 482^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 482 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨21, by norm_num, by norm_num,
      by rw [show (484 : ℕ)^2 - 9*21^2 = 484^2 - (63)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 484 63 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (488 : ℕ)^2 - 9*7^2 = 488^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 488 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (494 : ℕ)^2 - 9*5^2 = 494^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 494 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨25, by norm_num, by norm_num,
      by rw [show (496 : ℕ)^2 - 9*25^2 = 496^2 - (75)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 496 75 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (502 : ℕ)^2 - 9*13^2 = 502^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 502 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp

private theorem blk_504 (k : ℕ) (hlo : 504 ≤ k) (hhi : k ≤ 553) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact absurd (by norm_num) h3
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (505 : ℕ)^2 - 9*6^2 = 505^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 505 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (514 : ℕ)^2 - 9*9^2 = 514^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 514 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (515 : ℕ)^2 - 9*2^2 = 515^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 515 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (520 : ℕ)^2 - 9*7^2 = 520^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 520 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (524 : ℕ)^2 - 9*11^2 = 524^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 524 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (529 : ℕ)^2 - 9*14^2 = 529^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 529 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (530 : ℕ)^2 - 9*9^2 = 530^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 530 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (535 : ℕ)^2 - 9*4^2 = 535^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 535 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (538 : ℕ)^2 - 9*13^2 = 538^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 538 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (539 : ℕ)^2 - 9*6^2 = 539^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 539 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (542 : ℕ)^2 - 9*7^2 = 542^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 542 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (544 : ℕ)^2 - 9*1^2 = 544^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 544 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (551 : ℕ)^2 - 9*14^2 = 551^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 551 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq

private theorem blk_554 (k : ℕ) (hlo : 554 ≤ k) (hhi : k ≤ 603) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (554 : ℕ)^2 - 9*11^2 = 554^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 554 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (559 : ℕ)^2 - 9*4^2 = 559^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 559 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (562 : ℕ)^2 - 9*5^2 = 562^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 562 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (565 : ℕ)^2 - 9*14^2 = 565^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 565 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (568 : ℕ)^2 - 9*15^2 = 568^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 568 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (572 : ℕ)^2 - 9*5^2 = 572^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 572 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (574 : ℕ)^2 - 9*1^2 = 574^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 574 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (575 : ℕ)^2 - 9*4^2 = 575^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 575 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (580 : ℕ)^2 - 9*11^2 = 580^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 580 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (581 : ℕ)^2 - 9*4^2 = 581^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 581 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (584 : ℕ)^2 - 9*5^2 = 584^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 584 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (586 : ℕ)^2 - 9*5^2 = 586^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 586 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (589 : ℕ)^2 - 9*4^2 = 589^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 589 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (590 : ℕ)^2 - 9*1^2 = 590^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 590 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (596 : ℕ)^2 - 9*1^2 = 596^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 596 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3

private theorem blk_604 (k : ℕ) (hlo : 604 ≤ k) (hhi : k ≤ 653) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (604 : ℕ)^2 - 9*1^2 = 604^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 604 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (605 : ℕ)^2 - 9*4^2 = 605^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 605 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (611 : ℕ)^2 - 9*14^2 = 611^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 611 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (614 : ℕ)^2 - 9*9^2 = 614^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 614 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (622 : ℕ)^2 - 9*3^2 = 622^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 622 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (623 : ℕ)^2 - 9*8^2 = 623^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 623 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (625 : ℕ)^2 - 9*2^2 = 625^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 625 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (628 : ℕ)^2 - 9*5^2 = 628^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 628 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (629 : ℕ)^2 - 9*4^2 = 629^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 629 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (632 : ℕ)^2 - 9*5^2 = 632^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 632 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (634 : ℕ)^2 - 9*9^2 = 634^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 634 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (635 : ℕ)^2 - 9*6^2 = 635^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 635 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (637 : ℕ)^2 - 9*2^2 = 637^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 637 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (638 : ℕ)^2 - 9*7^2 = 638^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 638 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (644 : ℕ)^2 - 9*1^2 = 644^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 644 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (649 : ℕ)^2 - 9*14^2 = 649^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 649 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp

private theorem blk_654 (k : ℕ) (hlo : 654 ≤ k) (hhi : k ≤ 703) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (656 : ℕ)^2 - 9*1^2 = 656^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 656 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (658 : ℕ)^2 - 9*5^2 = 658^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 658 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (664 : ℕ)^2 - 9*15^2 = 664^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 664 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (667 : ℕ)^2 - 9*2^2 = 667^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 667 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (668 : ℕ)^2 - 9*3^2 = 668^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 668 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (670 : ℕ)^2 - 9*13^2 = 670^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 670 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (671 : ℕ)^2 - 9*4^2 = 671^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 671 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (674 : ℕ)^2 - 9*9^2 = 674^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 674 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (676 : ℕ)^2 - 9*5^2 = 676^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 676 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨16, by norm_num, by norm_num,
      by rw [show (679 : ℕ)^2 - 9*16^2 = 679^2 - (48)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 679 48 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (680 : ℕ)^2 - 9*1^2 = 680^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 680 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (686 : ℕ)^2 - 9*11^2 = 686^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 686 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (689 : ℕ)^2 - 9*4^2 = 689^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 689 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (694 : ℕ)^2 - 9*11^2 = 694^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 694 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨16, by norm_num, by norm_num,
      by rw [show (695 : ℕ)^2 - 9*16^2 = 695^2 - (48)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 695 48 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨12, by norm_num, by norm_num,
      by rw [show (697 : ℕ)^2 - 9*12^2 = 697^2 - (36)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 697 36 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (698 : ℕ)^2 - 9*7^2 = 698^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 698 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (700 : ℕ)^2 - 9*3^2 = 700^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 700 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (703 : ℕ)^2 - 9*10^2 = 703^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 703 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_704 (k : ℕ) (hlo : 704 ≤ k) (hhi : k ≤ 753) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨19, by norm_num, by norm_num,
      by rw [show (704 : ℕ)^2 - 9*19^2 = 704^2 - (57)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 704 57 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨18, by norm_num, by norm_num,
      by rw [show (707 : ℕ)^2 - 9*18^2 = 707^2 - (54)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 707 54 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (710 : ℕ)^2 - 9*3^2 = 710^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 710 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (712 : ℕ)^2 - 9*7^2 = 712^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 712 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (722 : ℕ)^2 - 9*7^2 = 722^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 722 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (724 : ℕ)^2 - 9*5^2 = 724^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 724 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (730 : ℕ)^2 - 9*1^2 = 730^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 730 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨25, by norm_num, by norm_num,
      by rw [show (734 : ℕ)^2 - 9*25^2 = 734^2 - (75)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 734 75 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (736 : ℕ)^2 - 9*1^2 = 736^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 736 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (740 : ℕ)^2 - 9*7^2 = 740^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 740 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨16, by norm_num, by norm_num,
      by rw [show (749 : ℕ)^2 - 9*16^2 = 749^2 - (48)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 749 48 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (752 : ℕ)^2 - 9*3^2 = 752^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 752 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3

private theorem blk_754 (k : ℕ) (hlo : 754 ≤ k) (hhi : k ≤ 803) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (754 : ℕ)^2 - 9*1^2 = 754^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 754 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨18, by norm_num, by norm_num,
      by rw [show (755 : ℕ)^2 - 9*18^2 = 755^2 - (54)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 755 54 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (758 : ℕ)^2 - 9*5^2 = 758^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 758 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (760 : ℕ)^2 - 9*3^2 = 760^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 760 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (764 : ℕ)^2 - 9*15^2 = 764^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 764 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨19, by norm_num, by norm_num,
      by rw [show (766 : ℕ)^2 - 9*19^2 = 766^2 - (57)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 766 57 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (770 : ℕ)^2 - 9*9^2 = 770^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 770 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (772 : ℕ)^2 - 9*5^2 = 772^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 772 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨12, by norm_num, by norm_num,
      by rw [show (775 : ℕ)^2 - 9*12^2 = 775^2 - (36)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 775 36 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (779 : ℕ)^2 - 9*6^2 = 779^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 779 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (782 : ℕ)^2 - 9*13^2 = 782^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 782 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (784 : ℕ)^2 - 9*9^2 = 784^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 784 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨23, by norm_num, by norm_num,
      by rw [show (788 : ℕ)^2 - 9*23^2 = 788^2 - (69)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 788 69 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (790 : ℕ)^2 - 9*7^2 = 790^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 790 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (794 : ℕ)^2 - 9*11^2 = 794^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 794 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (796 : ℕ)^2 - 9*9^2 = 796^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 796 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (799 : ℕ)^2 - 9*4^2 = 799^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 799 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (803 : ℕ)^2 - 9*2^2 = 803^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 803 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_804 (k : ℕ) (hlo : 804 ≤ k) (hhi : k ≤ 853) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (814 : ℕ)^2 - 9*15^2 = 814^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 814 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (817 : ℕ)^2 - 9*2^2 = 817^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 817 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (818 : ℕ)^2 - 9*3^2 = 818^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 818 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (824 : ℕ)^2 - 9*1^2 = 824^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 824 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (826 : ℕ)^2 - 9*1^2 = 826^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 826 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (832 : ℕ)^2 - 9*7^2 = 832^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 832 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (838 : ℕ)^2 - 9*5^2 = 838^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 838 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (841 : ℕ)^2 - 9*4^2 = 841^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 841 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (842 : ℕ)^2 - 9*5^2 = 842^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 842 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (844 : ℕ)^2 - 9*5^2 = 844^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 844 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (845 : ℕ)^2 - 9*6^2 = 845^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 845 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨12, by norm_num, by norm_num,
      by rw [show (847 : ℕ)^2 - 9*12^2 = 847^2 - (36)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 847 36 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp

private theorem blk_854 (k : ℕ) (hlo : 854 ≤ k) (hhi : k ≤ 903) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (854 : ℕ)^2 - 9*9^2 = 854^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 854 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (860 : ℕ)^2 - 9*1^2 = 860^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 860 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (865 : ℕ)^2 - 9*4^2 = 865^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 865 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (866 : ℕ)^2 - 9*15^2 = 866^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 866 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (869 : ℕ)^2 - 9*4^2 = 869^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 869 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (871 : ℕ)^2 - 9*4^2 = 871^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 871 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (874 : ℕ)^2 - 9*15^2 = 874^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 874 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (880 : ℕ)^2 - 9*1^2 = 880^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 880 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (884 : ℕ)^2 - 9*1^2 = 884^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 884 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (886 : ℕ)^2 - 9*11^2 = 886^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 886 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (889 : ℕ)^2 - 9*10^2 = 889^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 889 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (892 : ℕ)^2 - 9*5^2 = 892^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 892 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (898 : ℕ)^2 - 9*7^2 = 898^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 898 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (899 : ℕ)^2 - 9*4^2 = 899^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 899 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (901 : ℕ)^2 - 9*6^2 = 901^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 901 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3

private theorem blk_904 (k : ℕ) (hlo : 904 ≤ k) (hhi : k ≤ 953) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨31, by norm_num, by norm_num,
      by rw [show (904 : ℕ)^2 - 9*31^2 = 904^2 - (93)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 904 93 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (905 : ℕ)^2 - 9*8^2 = 905^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 905 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (908 : ℕ)^2 - 9*7^2 = 908^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 908 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (910 : ℕ)^2 - 9*9^2 = 910^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 910 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (914 : ℕ)^2 - 9*9^2 = 914^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 914 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨31, by norm_num, by norm_num,
      by rw [show (916 : ℕ)^2 - 9*31^2 = 916^2 - (93)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 916 93 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (920 : ℕ)^2 - 9*3^2 = 920^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 920 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (922 : ℕ)^2 - 9*5^2 = 922^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 922 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨20, by norm_num, by norm_num,
      by rw [show (923 : ℕ)^2 - 9*20^2 = 923^2 - (60)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 923 60 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (926 : ℕ)^2 - 9*5^2 = 926^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 926 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (928 : ℕ)^2 - 9*3^2 = 928^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 928 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨26, by norm_num, by norm_num,
      by rw [show (931 : ℕ)^2 - 9*26^2 = 931^2 - (78)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 931 78 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨19, by norm_num, by norm_num,
      by rw [show (934 : ℕ)^2 - 9*19^2 = 934^2 - (57)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 934 57 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (943 : ℕ)^2 - 9*8^2 = 943^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 943 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (944 : ℕ)^2 - 9*1^2 = 944^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 944 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (949 : ℕ)^2 - 9*14^2 = 949^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 949 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (950 : ℕ)^2 - 9*1^2 = 950^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 950 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp

private theorem blk_954 (k : ℕ) (hlo : 954 ≤ k) (hhi : k ≤ 1003) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (956 : ℕ)^2 - 9*5^2 = 956^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 956 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (959 : ℕ)^2 - 9*4^2 = 959^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 959 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨26, by norm_num, by norm_num,
      by rw [show (961 : ℕ)^2 - 9*26^2 = 961^2 - (78)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 961 78 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (962 : ℕ)^2 - 9*3^2 = 962^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 962 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (964 : ℕ)^2 - 9*9^2 = 964^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 964 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (965 : ℕ)^2 - 9*4^2 = 965^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 965 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨17, by norm_num, by norm_num,
      by rw [show (970 : ℕ)^2 - 9*17^2 = 970^2 - (51)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 970 51 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨12, by norm_num, by norm_num,
      by rw [show (973 : ℕ)^2 - 9*12^2 = 973^2 - (36)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 973 36 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (974 : ℕ)^2 - 9*1^2 = 974^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 974 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (979 : ℕ)^2 - 9*4^2 = 979^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 979 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (980 : ℕ)^2 - 9*1^2 = 980^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 980 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (982 : ℕ)^2 - 9*5^2 = 982^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 982 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨16, by norm_num, by norm_num,
      by rw [show (985 : ℕ)^2 - 9*16^2 = 985^2 - (48)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 985 48 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (986 : ℕ)^2 - 9*11^2 = 986^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 986 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (989 : ℕ)^2 - 9*14^2 = 989^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 989 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (992 : ℕ)^2 - 9*7^2 = 992^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 992 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (994 : ℕ)^2 - 9*1^2 = 994^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 994 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq

private theorem blk_1004 (k : ℕ) (hlo : 1004 ≤ k) (hhi : k ≤ 1053) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (1004 : ℕ)^2 - 9*9^2 = 1004^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1004 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1006 : ℕ)^2 - 9*5^2 = 1006^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1006 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (1012 : ℕ)^2 - 9*7^2 = 1012^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1012 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (1018 : ℕ)^2 - 9*7^2 = 1018^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1018 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (1022 : ℕ)^2 - 9*3^2 = 1022^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1022 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1024 : ℕ)^2 - 9*5^2 = 1024^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1024 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (1025 : ℕ)^2 - 9*2^2 = 1025^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1025 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (1027 : ℕ)^2 - 9*2^2 = 1027^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1027 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (1030 : ℕ)^2 - 9*3^2 = 1030^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1030 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1034 : ℕ)^2 - 9*5^2 = 1034^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1034 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (1037 : ℕ)^2 - 9*8^2 = 1037^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1037 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (1040 : ℕ)^2 - 9*3^2 = 1040^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1040 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1048 : ℕ)^2 - 9*5^2 = 1048^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1048 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (1052 : ℕ)^2 - 9*13^2 = 1052^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1052 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3

private theorem blk_1054 (k : ℕ) (hlo : 1054 ≤ k) (hhi : k ≤ 1103) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1054 : ℕ)^2 - 9*5^2 = 1054^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1054 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (1055 : ℕ)^2 - 9*2^2 = 1055^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1055 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (1060 : ℕ)^2 - 9*3^2 = 1060^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1060 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (1064 : ℕ)^2 - 9*11^2 = 1064^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1064 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (1075 : ℕ)^2 - 9*4^2 = 1075^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1075 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1076 : ℕ)^2 - 9*5^2 = 1076^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1076 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (1079 : ℕ)^2 - 9*6^2 = 1079^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1079 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (1081 : ℕ)^2 - 9*4^2 = 1081^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1081 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (1084 : ℕ)^2 - 9*11^2 = 1084^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1084 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (1085 : ℕ)^2 - 9*8^2 = 1085^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1085 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨25, by norm_num, by norm_num,
      by rw [show (1088 : ℕ)^2 - 9*25^2 = 1088^2 - (75)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1088 75 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1090 : ℕ)^2 - 9*1^2 = 1090^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1090 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1094 : ℕ)^2 - 9*1^2 = 1094^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1094 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (1096 : ℕ)^2 - 9*9^2 = 1096^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1096 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (1099 : ℕ)^2 - 9*10^2 = 1099^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1099 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1100 : ℕ)^2 - 9*1^2 = 1100^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1100 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1102 : ℕ)^2 - 9*5^2 = 1102^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1102 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp

private theorem blk_1104 (k : ℕ) (hlo : 1104 ≤ k) (hhi : k ≤ 1153) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1106 : ℕ)^2 - 9*1^2 = 1106^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1106 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (1111 : ℕ)^2 - 9*6^2 = 1111^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1111 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨39, by norm_num, by norm_num,
      by rw [show (1114 : ℕ)^2 - 9*39^2 = 1114^2 - (117)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1114 117 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨22, by norm_num, by norm_num,
      by rw [show (1115 : ℕ)^2 - 9*22^2 = 1115^2 - (66)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1115 66 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨23, by norm_num, by norm_num,
      by rw [show (1118 : ℕ)^2 - 9*23^2 = 1118^2 - (69)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1118 69 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (1124 : ℕ)^2 - 9*9^2 = 1124^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1124 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1126 : ℕ)^2 - 9*1^2 = 1126^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1126 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (1130 : ℕ)^2 - 9*7^2 = 1130^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1130 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (1132 : ℕ)^2 - 9*13^2 = 1132^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1132 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (1133 : ℕ)^2 - 9*10^2 = 1133^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1133 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (1139 : ℕ)^2 - 9*14^2 = 1139^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1139 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (1141 : ℕ)^2 - 9*4^2 = 1141^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1141 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (1144 : ℕ)^2 - 9*9^2 = 1144^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1144 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (1147 : ℕ)^2 - 9*8^2 = 1147^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1147 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp

private theorem blk_1154 (k : ℕ) (hlo : 1154 ≤ k) (hhi : k ≤ 1203) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨21, by norm_num, by norm_num,
      by rw [show (1154 : ℕ)^2 - 9*21^2 = 1154^2 - (63)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1154 63 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (1159 : ℕ)^2 - 9*14^2 = 1159^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1159 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨19, by norm_num, by norm_num,
      by rw [show (1160 : ℕ)^2 - 9*19^2 = 1160^2 - (57)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1160 57 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (1162 : ℕ)^2 - 9*3^2 = 1162^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1162 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨12, by norm_num, by norm_num,
      by rw [show (1165 : ℕ)^2 - 9*12^2 = 1165^2 - (36)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1165 36 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1166 : ℕ)^2 - 9*5^2 = 1166^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1166 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (1169 : ℕ)^2 - 9*6^2 = 1169^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1169 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨19, by norm_num, by norm_num,
      by rw [show (1174 : ℕ)^2 - 9*19^2 = 1174^2 - (57)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1174 57 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1178 : ℕ)^2 - 9*5^2 = 1178^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1178 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (1183 : ℕ)^2 - 9*10^2 = 1183^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1183 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1184 : ℕ)^2 - 9*1^2 = 1184^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1184 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1186 : ℕ)^2 - 9*5^2 = 1186^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1186 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨20, by norm_num, by norm_num,
      by rw [show (1189 : ℕ)^2 - 9*20^2 = 1189^2 - (60)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1189 60 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (1195 : ℕ)^2 - 9*14^2 = 1195^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1195 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (1199 : ℕ)^2 - 9*6^2 = 1199^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1199 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1202 : ℕ)^2 - 9*5^2 = 1202^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1202 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3

private theorem blk_1204 (k : ℕ) (hlo : 1204 ≤ k) (hhi : k ≤ 1253) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (1204 : ℕ)^2 - 9*11^2 = 1204^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1204 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (1205 : ℕ)^2 - 9*4^2 = 1205^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1205 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1208 : ℕ)^2 - 9*5^2 = 1208^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1208 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (1211 : ℕ)^2 - 9*6^2 = 1211^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1211 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨21, by norm_num, by norm_num,
      by rw [show (1214 : ℕ)^2 - 9*21^2 = 1214^2 - (63)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1214 63 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1216 : ℕ)^2 - 9*5^2 = 1216^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1216 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (1219 : ℕ)^2 - 9*6^2 = 1219^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1219 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1226 : ℕ)^2 - 9*1^2 = 1226^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1226 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨25, by norm_num, by norm_num,
      by rw [show (1228 : ℕ)^2 - 9*25^2 = 1228^2 - (75)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1228 75 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (1232 : ℕ)^2 - 9*15^2 = 1232^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1232 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1234 : ℕ)^2 - 9*1^2 = 1234^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1234 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (1241 : ℕ)^2 - 9*6^2 = 1241^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1241 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (1243 : ℕ)^2 - 9*2^2 = 1243^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1243 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1244 : ℕ)^2 - 9*5^2 = 1244^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1244 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (1246 : ℕ)^2 - 9*11^2 = 1246^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1246 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (1247 : ℕ)^2 - 9*10^2 = 1247^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1247 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (1250 : ℕ)^2 - 9*9^2 = 1250^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1250 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (1252 : ℕ)^2 - 9*13^2 = 1252^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1252 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq

private theorem blk_1254 (k : ℕ) (hlo : 1254 ≤ k) (hhi : k ≤ 1303) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact absurd (by norm_num) h3
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (1255 : ℕ)^2 - 9*8^2 = 1255^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1255 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (1256 : ℕ)^2 - 9*9^2 = 1256^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1256 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (1258 : ℕ)^2 - 9*7^2 = 1258^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1258 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (1261 : ℕ)^2 - 9*10^2 = 1261^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1261 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1264 : ℕ)^2 - 9*5^2 = 1264^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1264 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨12, by norm_num, by norm_num,
      by rw [show (1265 : ℕ)^2 - 9*12^2 = 1265^2 - (36)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1265 36 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (1268 : ℕ)^2 - 9*3^2 = 1268^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1268 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (1270 : ℕ)^2 - 9*7^2 = 1270^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1270 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1274 : ℕ)^2 - 9*5^2 = 1274^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1274 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (1282 : ℕ)^2 - 9*15^2 = 1282^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1282 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (1285 : ℕ)^2 - 9*2^2 = 1285^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1285 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1286 : ℕ)^2 - 9*1^2 = 1286^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1286 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (1288 : ℕ)^2 - 9*3^2 = 1288^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1288 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (1292 : ℕ)^2 - 9*3^2 = 1292^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1292 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1294 : ℕ)^2 - 9*1^2 = 1294^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1294 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (1295 : ℕ)^2 - 9*2^2 = 1295^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1295 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1300 : ℕ)^2 - 9*1^2 = 1300^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1300 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp

private theorem blk_1304 (k : ℕ) (hlo : 1304 ≤ k) (hhi : k ≤ 1353) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1304 : ℕ)^2 - 9*1^2 = 1304^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1304 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (1309 : ℕ)^2 - 9*4^2 = 1309^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1309 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (1313 : ℕ)^2 - 9*2^2 = 1313^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1313 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (1315 : ℕ)^2 - 9*4^2 = 1315^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1315 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨19, by norm_num, by norm_num,
      by rw [show (1316 : ℕ)^2 - 9*19^2 = 1316^2 - (57)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1316 57 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (1322 : ℕ)^2 - 9*13^2 = 1322^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1322 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1324 : ℕ)^2 - 9*1^2 = 1324^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1324 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (1328 : ℕ)^2 - 9*13^2 = 1328^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1328 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (1334 : ℕ)^2 - 9*9^2 = 1334^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1334 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (1336 : ℕ)^2 - 9*15^2 = 1336^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1336 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (1339 : ℕ)^2 - 9*14^2 = 1339^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1339 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (1342 : ℕ)^2 - 9*13^2 = 1342^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1342 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨20, by norm_num, by norm_num,
      by rw [show (1349 : ℕ)^2 - 9*20^2 = 1349^2 - (60)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1349 60 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨25, by norm_num, by norm_num,
      by rw [show (1352 : ℕ)^2 - 9*25^2 = 1352^2 - (75)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1352 75 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3

private theorem blk_1354 (k : ℕ) (hlo : 1354 ≤ k) (hhi : k ≤ 1403) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (1354 : ℕ)^2 - 9*9^2 = 1354^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1354 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (1360 : ℕ)^2 - 9*13^2 = 1360^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1360 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨12, by norm_num, by norm_num,
      by rw [show (1363 : ℕ)^2 - 9*12^2 = 1363^2 - (36)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1363 36 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1364 : ℕ)^2 - 9*1^2 = 1364^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1364 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨26, by norm_num, by norm_num,
      by rw [show (1369 : ℕ)^2 - 9*26^2 = 1369^2 - (78)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1369 78 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1370 : ℕ)^2 - 9*1^2 = 1370^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1370 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨16, by norm_num, by norm_num,
      by rw [show (1375 : ℕ)^2 - 9*16^2 = 1375^2 - (48)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1375 48 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨20, by norm_num, by norm_num,
      by rw [show (1379 : ℕ)^2 - 9*20^2 = 1379^2 - (60)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1379 60 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨33, by norm_num, by norm_num,
      by rw [show (1382 : ℕ)^2 - 9*33^2 = 1382^2 - (99)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1382 99 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨21, by norm_num, by norm_num,
      by rw [show (1384 : ℕ)^2 - 9*21^2 = 1384^2 - (63)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1384 63 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨20, by norm_num, by norm_num,
      by rw [show (1387 : ℕ)^2 - 9*20^2 = 1387^2 - (60)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1387 60 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (1388 : ℕ)^2 - 9*7^2 = 1388^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1388 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (1391 : ℕ)^2 - 9*6^2 = 1391^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1391 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨22, by norm_num, by norm_num,
      by rw [show (1393 : ℕ)^2 - 9*22^2 = 1393^2 - (66)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1393 66 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (1394 : ℕ)^2 - 9*11^2 = 1394^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1394 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq

private theorem blk_1404 (k : ℕ) (hlo : 1404 ≤ k) (hhi : k ≤ 1453) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact absurd (by norm_num) h3
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (1405 : ℕ)^2 - 9*8^2 = 1405^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1405 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (1406 : ℕ)^2 - 9*11^2 = 1406^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1406 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨27, by norm_num, by norm_num,
      by rw [show (1408 : ℕ)^2 - 9*27^2 = 1408^2 - (81)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1408 81 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (1412 : ℕ)^2 - 9*13^2 = 1412^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1412 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1414 : ℕ)^2 - 9*5^2 = 1414^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1414 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨32, by norm_num, by norm_num,
      by rw [show (1415 : ℕ)^2 - 9*32^2 = 1415^2 - (96)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1415 96 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨12, by norm_num, by norm_num,
      by rw [show (1417 : ℕ)^2 - 9*12^2 = 1417^2 - (36)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1417 36 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (1421 : ℕ)^2 - 9*4^2 = 1421^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1421 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1424 : ℕ)^2 - 9*5^2 = 1424^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1424 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1426 : ℕ)^2 - 9*1^2 = 1426^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1426 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (1435 : ℕ)^2 - 9*4^2 = 1435^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1435 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1436 : ℕ)^2 - 9*1^2 = 1436^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1436 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (1438 : ℕ)^2 - 9*3^2 = 1438^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1438 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (1442 : ℕ)^2 - 9*3^2 = 1442^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1442 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1444 : ℕ)^2 - 9*5^2 = 1444^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1444 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (1448 : ℕ)^2 - 9*13^2 = 1448^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1448 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp

private theorem blk_1454 (k : ℕ) (hlo : 1454 ≤ k) (hhi : k ≤ 1503) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (1454 : ℕ)^2 - 9*9^2 = 1454^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1454 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (1457 : ℕ)^2 - 9*8^2 = 1457^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1457 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (1462 : ℕ)^2 - 9*3^2 = 1462^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1462 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (1463 : ℕ)^2 - 9*8^2 = 1463^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1463 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1466 : ℕ)^2 - 9*5^2 = 1466^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1466 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1468 : ℕ)^2 - 9*5^2 = 1468^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1468 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (1469 : ℕ)^2 - 9*6^2 = 1469^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1469 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (1472 : ℕ)^2 - 9*7^2 = 1472^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1472 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1474 : ℕ)^2 - 9*5^2 = 1474^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1474 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (1475 : ℕ)^2 - 9*8^2 = 1475^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1475 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (1477 : ℕ)^2 - 9*2^2 = 1477^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1477 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1484 : ℕ)^2 - 9*1^2 = 1484^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1484 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1490 : ℕ)^2 - 9*1^2 = 1490^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1490 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (1492 : ℕ)^2 - 9*13^2 = 1492^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1492 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨12, by norm_num, by norm_num,
      by rw [show (1495 : ℕ)^2 - 9*12^2 = 1495^2 - (36)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1495 36 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1496 : ℕ)^2 - 9*1^2 = 1496^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1496 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (1498 : ℕ)^2 - 9*15^2 = 1498^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1498 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3

private theorem blk_1504 (k : ℕ) (hlo : 1504 ≤ k) (hhi : k ≤ 1553) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (1504 : ℕ)^2 - 9*15^2 = 1504^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1504 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (1505 : ℕ)^2 - 9*2^2 = 1505^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1505 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1508 : ℕ)^2 - 9*5^2 = 1508^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1508 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (1510 : ℕ)^2 - 9*7^2 = 1510^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1510 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨29, by norm_num, by norm_num,
      by rw [show (1514 : ℕ)^2 - 9*29^2 = 1514^2 - (87)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1514 87 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (1516 : ℕ)^2 - 9*9^2 = 1516^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1516 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (1517 : ℕ)^2 - 9*2^2 = 1517^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1517 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (1519 : ℕ)^2 - 9*10^2 = 1519^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1519 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (1525 : ℕ)^2 - 9*14^2 = 1525^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1525 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (1528 : ℕ)^2 - 9*13^2 = 1528^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1528 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (1529 : ℕ)^2 - 9*10^2 = 1529^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1529 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (1534 : ℕ)^2 - 9*15^2 = 1534^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1534 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (1537 : ℕ)^2 - 9*2^2 = 1537^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1537 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1538 : ℕ)^2 - 9*5^2 = 1538^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1538 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (1540 : ℕ)^2 - 9*3^2 = 1540^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1540 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨19, by norm_num, by norm_num,
      by rw [show (1544 : ℕ)^2 - 9*19^2 = 1544^2 - (57)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1544 57 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (1547 : ℕ)^2 - 9*8^2 = 1547^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1547 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨17, by norm_num, by norm_num,
      by rw [show (1550 : ℕ)^2 - 9*17^2 = 1550^2 - (51)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1550 51 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨23, by norm_num, by norm_num,
      by rw [show (1552 : ℕ)^2 - 9*23^2 = 1552^2 - (69)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1552 69 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp

private theorem blk_1554 (k : ℕ) (hlo : 1554 ≤ k) (hhi : k ≤ 1603) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (1555 : ℕ)^2 - 9*4^2 = 1555^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1555 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (1558 : ℕ)^2 - 9*3^2 = 1558^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1558 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1564 : ℕ)^2 - 9*5^2 = 1564^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1564 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (1565 : ℕ)^2 - 9*2^2 = 1565^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1565 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1568 : ℕ)^2 - 9*5^2 = 1568^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1568 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (1573 : ℕ)^2 - 9*2^2 = 1573^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1573 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨21, by norm_num, by norm_num,
      by rw [show (1574 : ℕ)^2 - 9*21^2 = 1574^2 - (63)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1574 63 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (1576 : ℕ)^2 - 9*11^2 = 1576^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1576 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (1577 : ℕ)^2 - 9*2^2 = 1577^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1577 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (1580 : ℕ)^2 - 9*7^2 = 1580^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1580 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1582 : ℕ)^2 - 9*5^2 = 1582^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1582 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (1588 : ℕ)^2 - 9*3^2 = 1588^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1588 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (1589 : ℕ)^2 - 9*6^2 = 1589^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1589 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨34, by norm_num, by norm_num,
      by rw [show (1591 : ℕ)^2 - 9*34^2 = 1591^2 - (102)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1591 102 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1594 : ℕ)^2 - 9*5^2 = 1594^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1594 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1598 : ℕ)^2 - 9*5^2 = 1598^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1598 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (1600 : ℕ)^2 - 9*7^2 = 1600^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1600 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq

private theorem blk_1604 (k : ℕ) (hlo : 1604 ≤ k) (hhi : k ≤ 1653) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1604 : ℕ)^2 - 9*1^2 = 1604^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1604 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (1615 : ℕ)^2 - 9*2^2 = 1615^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1615 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (1618 : ℕ)^2 - 9*3^2 = 1618^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1618 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1622 : ℕ)^2 - 9*5^2 = 1622^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1622 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1624 : ℕ)^2 - 9*1^2 = 1624^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1624 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (1625 : ℕ)^2 - 9*4^2 = 1625^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1625 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (1633 : ℕ)^2 - 9*8^2 = 1633^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1633 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (1634 : ℕ)^2 - 9*11^2 = 1634^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1634 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (1636 : ℕ)^2 - 9*9^2 = 1636^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1636 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (1639 : ℕ)^2 - 9*6^2 = 1639^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1639 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (1640 : ℕ)^2 - 9*9^2 = 1640^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1640 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1642 : ℕ)^2 - 9*5^2 = 1642^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1642 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (1643 : ℕ)^2 - 9*8^2 = 1643^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1643 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (1645 : ℕ)^2 - 9*6^2 = 1645^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1645 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨21, by norm_num, by norm_num,
      by rw [show (1646 : ℕ)^2 - 9*21^2 = 1646^2 - (63)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1646 63 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (1648 : ℕ)^2 - 9*7^2 = 1648^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1648 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨16, by norm_num, by norm_num,
      by rw [show (1649 : ℕ)^2 - 9*16^2 = 1649^2 - (48)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1649 48 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3

private theorem blk_1654 (k : ℕ) (hlo : 1654 ≤ k) (hhi : k ≤ 1703) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (1654 : ℕ)^2 - 9*15^2 = 1654^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1654 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1660 : ℕ)^2 - 9*1^2 = 1660^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1660 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (1664 : ℕ)^2 - 9*15^2 = 1664^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1664 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨17, by norm_num, by norm_num,
      by rw [show (1670 : ℕ)^2 - 9*17^2 = 1670^2 - (51)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1670 51 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨17, by norm_num, by norm_num,
      by rw [show (1672 : ℕ)^2 - 9*17^2 = 1672^2 - (51)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1672 51 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨19, by norm_num, by norm_num,
      by rw [show (1676 : ℕ)^2 - 9*19^2 = 1676^2 - (57)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1676 57 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1678 : ℕ)^2 - 9*5^2 = 1678^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1678 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (1679 : ℕ)^2 - 9*14^2 = 1679^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1679 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1684 : ℕ)^2 - 9*5^2 = 1684^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1684 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨16, by norm_num, by norm_num,
      by rw [show (1685 : ℕ)^2 - 9*16^2 = 1685^2 - (48)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1685 48 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (1690 : ℕ)^2 - 9*11^2 = 1690^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1690 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨40, by norm_num, by norm_num,
      by rw [show (1691 : ℕ)^2 - 9*40^2 = 1691^2 - (120)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1691 120 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (1694 : ℕ)^2 - 9*9^2 = 1694^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1694 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (1700 : ℕ)^2 - 9*11^2 = 1700^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1700 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (1702 : ℕ)^2 - 9*13^2 = 1702^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1702 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (1703 : ℕ)^2 - 9*2^2 = 1703^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1703 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_1704 (k : ℕ) (hlo : 1704 ≤ k) (hhi : k ≤ 1753) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨35, by norm_num, by norm_num,
      by rw [show (1706 : ℕ)^2 - 9*35^2 = 1706^2 - (105)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1706 105 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (1711 : ℕ)^2 - 9*4^2 = 1711^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1711 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨25, by norm_num, by norm_num,
      by rw [show (1712 : ℕ)^2 - 9*25^2 = 1712^2 - (75)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1712 75 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (1714 : ℕ)^2 - 9*15^2 = 1714^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1714 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (1715 : ℕ)^2 - 9*2^2 = 1715^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1715 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (1717 : ℕ)^2 - 9*8^2 = 1717^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1717 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (1720 : ℕ)^2 - 9*7^2 = 1720^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1720 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨29, by norm_num, by norm_num,
      by rw [show (1724 : ℕ)^2 - 9*29^2 = 1724^2 - (87)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1724 87 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (1727 : ℕ)^2 - 9*2^2 = 1727^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1727 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (1729 : ℕ)^2 - 9*10^2 = 1729^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1729 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1738 : ℕ)^2 - 9*5^2 = 1738^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1738 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨24, by norm_num, by norm_num,
      by rw [show (1739 : ℕ)^2 - 9*24^2 = 1739^2 - (72)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1739 72 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (1742 : ℕ)^2 - 9*15^2 = 1742^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1742 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1744 : ℕ)^2 - 9*1^2 = 1744^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1744 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨26, by norm_num, by norm_num,
      by rw [show (1745 : ℕ)^2 - 9*26^2 = 1745^2 - (78)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1745 78 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (1748 : ℕ)^2 - 9*13^2 = 1748^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1748 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1750 : ℕ)^2 - 9*1^2 = 1750^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1750 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp

private theorem blk_1754 (k : ℕ) (hlo : 1754 ≤ k) (hhi : k ≤ 1803) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (1754 : ℕ)^2 - 9*11^2 = 1754^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1754 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1756 : ℕ)^2 - 9*1^2 = 1756^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1756 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1762 : ℕ)^2 - 9*5^2 = 1762^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1762 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨42, by norm_num, by norm_num,
      by rw [show (1763 : ℕ)^2 - 9*42^2 = 1763^2 - (126)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1763 126 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨34, by norm_num, by norm_num,
      by rw [show (1769 : ℕ)^2 - 9*34^2 = 1769^2 - (102)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1769 102 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1774 : ℕ)^2 - 9*5^2 = 1774^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1774 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (1778 : ℕ)^2 - 9*15^2 = 1778^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1778 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨21, by norm_num, by norm_num,
      by rw [show (1784 : ℕ)^2 - 9*21^2 = 1784^2 - (63)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1784 63 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1786 : ℕ)^2 - 9*1^2 = 1786^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1786 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨19, by norm_num, by norm_num,
      by rw [show (1790 : ℕ)^2 - 9*19^2 = 1790^2 - (57)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1790 57 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (1795 : ℕ)^2 - 9*2^2 = 1795^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1795 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨25, by norm_num, by norm_num,
      by rw [show (1796 : ℕ)^2 - 9*25^2 = 1796^2 - (75)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1796 75 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (1799 : ℕ)^2 - 9*4^2 = 1799^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1799 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨23, by norm_num, by norm_num,
      by rw [show (1802 : ℕ)^2 - 9*23^2 = 1802^2 - (69)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1802 69 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3

private theorem blk_1804 (k : ℕ) (hlo : 1804 ≤ k) (hhi : k ≤ 1853) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (1804 : ℕ)^2 - 9*9^2 = 1804^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1804 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (1807 : ℕ)^2 - 9*8^2 = 1807^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1807 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨31, by norm_num, by norm_num,
      by rw [show (1814 : ℕ)^2 - 9*31^2 = 1814^2 - (93)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1814 93 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1816 : ℕ)^2 - 9*5^2 = 1816^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1816 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (1819 : ℕ)^2 - 9*14^2 = 1819^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1819 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (1822 : ℕ)^2 - 9*13^2 = 1822^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1822 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨12, by norm_num, by norm_num,
      by rw [show (1825 : ℕ)^2 - 9*12^2 = 1825^2 - (36)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1825 36 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨35, by norm_num, by norm_num,
      by rw [show (1826 : ℕ)^2 - 9*35^2 = 1826^2 - (105)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1826 105 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (1828 : ℕ)^2 - 9*13^2 = 1828^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1828 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (1829 : ℕ)^2 - 9*6^2 = 1829^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1829 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (1832 : ℕ)^2 - 9*15^2 = 1832^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1832 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (1834 : ℕ)^2 - 9*11^2 = 1834^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1834 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (1835 : ℕ)^2 - 9*4^2 = 1835^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1835 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (1841 : ℕ)^2 - 9*10^2 = 1841^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1841 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨30, by norm_num, by norm_num,
      by rw [show (1843 : ℕ)^2 - 9*30^2 = 1843^2 - (90)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1843 90 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (1844 : ℕ)^2 - 9*11^2 = 1844^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1844 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1846 : ℕ)^2 - 9*5^2 = 1846^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1846 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (1849 : ℕ)^2 - 9*6^2 = 1849^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1849 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨40, by norm_num, by norm_num,
      by rw [show (1853 : ℕ)^2 - 9*40^2 = 1853^2 - (120)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1853 120 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_1854 (k : ℕ) (hlo : 1854 ≤ k) (hhi : k ≤ 1903) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact absurd (by norm_num) h3
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (1855 : ℕ)^2 - 9*8^2 = 1855^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1855 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨25, by norm_num, by norm_num,
      by rw [show (1858 : ℕ)^2 - 9*25^2 = 1858^2 - (75)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1858 75 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (1859 : ℕ)^2 - 9*4^2 = 1859^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1859 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1862 : ℕ)^2 - 9*5^2 = 1862^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1862 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1864 : ℕ)^2 - 9*1^2 = 1864^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1864 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1870 : ℕ)^2 - 9*1^2 = 1870^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1870 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1874 : ℕ)^2 - 9*1^2 = 1874^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1874 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1876 : ℕ)^2 - 9*1^2 = 1876^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1876 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (1880 : ℕ)^2 - 9*3^2 = 1880^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1880 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (1883 : ℕ)^2 - 9*2^2 = 1883^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1883 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨33, by norm_num, by norm_num,
      by rw [show (1888 : ℕ)^2 - 9*33^2 = 1888^2 - (99)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1888 99 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1892 : ℕ)^2 - 9*5^2 = 1892^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1892 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨31, by norm_num, by norm_num,
      by rw [show (1894 : ℕ)^2 - 9*31^2 = 1894^2 - (93)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1894 93 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (1895 : ℕ)^2 - 9*2^2 = 1895^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1895 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨12, by norm_num, by norm_num,
      by rw [show (1897 : ℕ)^2 - 9*12^2 = 1897^2 - (36)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1897 36 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq

private theorem blk_1904 (k : ℕ) (hlo : 1904 ≤ k) (hhi : k ≤ 1953) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1904 : ℕ)^2 - 9*1^2 = 1904^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1904 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (1906 : ℕ)^2 - 9*9^2 = 1906^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1906 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (1909 : ℕ)^2 - 9*14^2 = 1909^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1909 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1910 : ℕ)^2 - 9*1^2 = 1910^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1910 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨12, by norm_num, by norm_num,
      by rw [show (1915 : ℕ)^2 - 9*12^2 = 1915^2 - (36)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1915 36 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1916 : ℕ)^2 - 9*5^2 = 1916^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1916 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (1919 : ℕ)^2 - 9*4^2 = 1919^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1919 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨30, by norm_num, by norm_num,
      by rw [show (1921 : ℕ)^2 - 9*30^2 = 1921^2 - (90)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1921 90 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (1922 : ℕ)^2 - 9*3^2 = 1922^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1922 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨21, by norm_num, by norm_num,
      by rw [show (1924 : ℕ)^2 - 9*21^2 = 1924^2 - (63)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1924 63 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨19, by norm_num, by norm_num,
      by rw [show (1930 : ℕ)^2 - 9*19^2 = 1930^2 - (57)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1930 57 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (1934 : ℕ)^2 - 9*15^2 = 1934^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1934 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨19, by norm_num, by norm_num,
      by rw [show (1936 : ℕ)^2 - 9*19^2 = 1936^2 - (57)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1936 57 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨12, by norm_num, by norm_num,
      by rw [show (1937 : ℕ)^2 - 9*12^2 = 1937^2 - (36)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1937 36 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨20, by norm_num, by norm_num,
      by rw [show (1939 : ℕ)^2 - 9*20^2 = 1939^2 - (60)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1939 60 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (1943 : ℕ)^2 - 9*10^2 = 1943^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1943 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨22, by norm_num, by norm_num,
      by rw [show (1945 : ℕ)^2 - 9*22^2 = 1945^2 - (66)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1945 66 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨23, by norm_num, by norm_num,
      by rw [show (1948 : ℕ)^2 - 9*23^2 = 1948^2 - (69)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1948 69 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (1952 : ℕ)^2 - 9*7^2 = 1952^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1952 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3

private theorem blk_1954 (k : ℕ) (hlo : 1954 ≤ k) (hhi : k ≤ 2003) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨25, by norm_num, by norm_num,
      by rw [show (1954 : ℕ)^2 - 9*25^2 = 1954^2 - (75)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1954 75 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (1958 : ℕ)^2 - 9*15^2 = 1958^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1958 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (1964 : ℕ)^2 - 9*5^2 = 1964^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1964 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (1969 : ℕ)^2 - 9*6^2 = 1969^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1969 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨19, by norm_num, by norm_num,
      by rw [show (1970 : ℕ)^2 - 9*19^2 = 1970^2 - (57)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1970 57 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (1972 : ℕ)^2 - 9*7^2 = 1972^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1972 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1976 : ℕ)^2 - 9*1^2 = 1976^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1976 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨35, by norm_num, by norm_num,
      by rw [show (1978 : ℕ)^2 - 9*35^2 = 1978^2 - (105)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1978 105 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (1981 : ℕ)^2 - 9*10^2 = 1981^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1981 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨27, by norm_num, by norm_num,
      by rw [show (1982 : ℕ)^2 - 9*27^2 = 1982^2 - (81)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1982 81 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (1984 : ℕ)^2 - 9*11^2 = 1984^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1984 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (1988 : ℕ)^2 - 9*3^2 = 1988^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1988 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (1990 : ℕ)^2 - 9*1^2 = 1990^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1990 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (1991 : ℕ)^2 - 9*4^2 = 1991^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1991 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (1994 : ℕ)^2 - 9*15^2 = 1994^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 1994 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2000 : ℕ)^2 - 9*1^2 = 2000^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2000 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp

private theorem blk_2004 (k : ℕ) (hlo : 2004 ≤ k) (hhi : k ≤ 2053) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (2006 : ℕ)^2 - 9*11^2 = 2006^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2006 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (2009 : ℕ)^2 - 9*10^2 = 2009^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2009 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2014 : ℕ)^2 - 9*1^2 = 2014^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2014 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (2018 : ℕ)^2 - 9*7^2 = 2018^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2018 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (2020 : ℕ)^2 - 9*3^2 = 2020^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2020 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (2021 : ℕ)^2 - 9*6^2 = 2021^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2021 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (2023 : ℕ)^2 - 9*2^2 = 2023^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2023 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (2024 : ℕ)^2 - 9*15^2 = 2024^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2024 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (2032 : ℕ)^2 - 9*7^2 = 2032^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2032 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (2033 : ℕ)^2 - 9*2^2 = 2033^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2033 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (2035 : ℕ)^2 - 9*6^2 = 2035^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2035 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (2036 : ℕ)^2 - 9*11^2 = 2036^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2036 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (2042 : ℕ)^2 - 9*13^2 = 2042^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2042 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (2044 : ℕ)^2 - 9*15^2 = 2044^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2044 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (2045 : ℕ)^2 - 9*6^2 = 2045^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2045 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (2050 : ℕ)^2 - 9*11^2 = 2050^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2050 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp

private theorem blk_2054 (k : ℕ) (hlo : 2054 ≤ k) (hhi : k ≤ 2103) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (2054 : ℕ)^2 - 9*5^2 = 2054^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2054 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (2056 : ℕ)^2 - 9*9^2 = 2056^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2056 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (2059 : ℕ)^2 - 9*10^2 = 2059^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2059 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (2060 : ℕ)^2 - 9*7^2 = 2060^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2060 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨17, by norm_num, by norm_num,
      by rw [show (2062 : ℕ)^2 - 9*17^2 = 2062^2 - (51)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2062 51 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (2072 : ℕ)^2 - 9*3^2 = 2072^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2072 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨19, by norm_num, by norm_num,
      by rw [show (2074 : ℕ)^2 - 9*19^2 = 2074^2 - (57)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2074 57 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (2075 : ℕ)^2 - 9*2^2 = 2075^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2075 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨20, by norm_num, by norm_num,
      by rw [show (2077 : ℕ)^2 - 9*20^2 = 2077^2 - (60)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2077 60 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2084 : ℕ)^2 - 9*1^2 = 2084^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2084 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2086 : ℕ)^2 - 9*1^2 = 2086^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2086 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (2092 : ℕ)^2 - 9*13^2 = 2092^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2092 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (2093 : ℕ)^2 - 9*2^2 = 2093^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2093 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (2095 : ℕ)^2 - 9*14^2 = 2095^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2095 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (2096 : ℕ)^2 - 9*5^2 = 2096^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2096 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (2098 : ℕ)^2 - 9*5^2 = 2098^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2098 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (2101 : ℕ)^2 - 9*4^2 = 2101^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2101 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3

private theorem blk_2104 (k : ℕ) (hlo : 2104 ≤ k) (hhi : k ≤ 2153) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨25, by norm_num, by norm_num,
      by rw [show (2104 : ℕ)^2 - 9*25^2 = 2104^2 - (75)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2104 75 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (2105 : ℕ)^2 - 9*2^2 = 2105^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2105 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (2108 : ℕ)^2 - 9*7^2 = 2108^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2108 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (2114 : ℕ)^2 - 9*5^2 = 2114^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2114 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨34, by norm_num, by norm_num,
      by rw [show (2119 : ℕ)^2 - 9*34^2 = 2119^2 - (102)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2119 102 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (2120 : ℕ)^2 - 9*3^2 = 2120^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2120 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (2125 : ℕ)^2 - 9*4^2 = 2125^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2125 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (2126 : ℕ)^2 - 9*5^2 = 2126^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2126 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2134 : ℕ)^2 - 9*1^2 = 2134^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2134 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (2135 : ℕ)^2 - 9*2^2 = 2135^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2135 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2140 : ℕ)^2 - 9*1^2 = 2140^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2140 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨21, by norm_num, by norm_num,
      by rw [show (2144 : ℕ)^2 - 9*21^2 = 2144^2 - (63)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2144 63 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (2147 : ℕ)^2 - 9*2^2 = 2147^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2147 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (2149 : ℕ)^2 - 9*4^2 = 2149^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2149 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (2152 : ℕ)^2 - 9*3^2 = 2152^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2152 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp

private theorem blk_2154 (k : ℕ) (hlo : 2154 ≤ k) (hhi : k ≤ 2203) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact absurd (by norm_num) h3
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (2155 : ℕ)^2 - 9*8^2 = 2155^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2155 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨19, by norm_num, by norm_num,
      by rw [show (2156 : ℕ)^2 - 9*19^2 = 2156^2 - (57)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2156 57 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (2158 : ℕ)^2 - 9*7^2 = 2158^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2158 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨16, by norm_num, by norm_num,
      by rw [show (2159 : ℕ)^2 - 9*16^2 = 2159^2 - (48)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2159 48 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨17, by norm_num, by norm_num,
      by rw [show (2162 : ℕ)^2 - 9*17^2 = 2162^2 - (51)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2162 51 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨25, by norm_num, by norm_num,
      by rw [show (2164 : ℕ)^2 - 9*25^2 = 2164^2 - (75)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2164 75 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨12, by norm_num, by norm_num,
      by rw [show (2167 : ℕ)^2 - 9*12^2 = 2167^2 - (36)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2167 36 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (2168 : ℕ)^2 - 9*13^2 = 2168^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2168 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (2173 : ℕ)^2 - 9*10^2 = 2173^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2173 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (2174 : ℕ)^2 - 9*11^2 = 2174^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2174 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨12, by norm_num, by norm_num,
      by rw [show (2177 : ℕ)^2 - 9*12^2 = 2177^2 - (36)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2177 36 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (2182 : ℕ)^2 - 9*7^2 = 2182^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2182 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨18, by norm_num, by norm_num,
      by rw [show (2185 : ℕ)^2 - 9*18^2 = 2185^2 - (54)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2185 54 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨19, by norm_num, by norm_num,
      by rw [show (2186 : ℕ)^2 - 9*19^2 = 2186^2 - (57)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2186 57 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨16, by norm_num, by norm_num,
      by rw [show (2189 : ℕ)^2 - 9*16^2 = 2189^2 - (48)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2189 48 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (2191 : ℕ)^2 - 9*4^2 = 2191^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2191 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨17, by norm_num, by norm_num,
      by rw [show (2192 : ℕ)^2 - 9*17^2 = 2192^2 - (51)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2192 51 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨19, by norm_num, by norm_num,
      by rw [show (2194 : ℕ)^2 - 9*19^2 = 2194^2 - (57)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2194 57 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (2195 : ℕ)^2 - 9*14^2 = 2195^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2195 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (2198 : ℕ)^2 - 9*15^2 = 2198^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2198 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨24, by norm_num, by norm_num,
      by rw [show (2201 : ℕ)^2 - 9*24^2 = 2201^2 - (72)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2201 72 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp

private theorem blk_2204 (k : ℕ) (hlo : 2204 ≤ k) (hhi : k ≤ 2253) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨21, by norm_num, by norm_num,
      by rw [show (2204 : ℕ)^2 - 9*21^2 = 2204^2 - (63)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2204 63 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (2209 : ℕ)^2 - 9*10^2 = 2209^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2209 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2210 : ℕ)^2 - 9*1^2 = 2210^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2210 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨12, by norm_num, by norm_num,
      by rw [show (2215 : ℕ)^2 - 9*12^2 = 2215^2 - (36)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2215 36 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨39, by norm_num, by norm_num,
      by rw [show (2216 : ℕ)^2 - 9*39^2 = 2216^2 - (117)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2216 117 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨25, by norm_num, by norm_num,
      by rw [show (2218 : ℕ)^2 - 9*25^2 = 2218^2 - (75)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2218 75 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨26, by norm_num, by norm_num,
      by rw [show (2219 : ℕ)^2 - 9*26^2 = 2219^2 - (78)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2219 78 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (2224 : ℕ)^2 - 9*15^2 = 2224^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2224 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (2228 : ℕ)^2 - 9*5^2 = 2228^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2228 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨26, by norm_num, by norm_num,
      by rw [show (2231 : ℕ)^2 - 9*26^2 = 2231^2 - (78)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2231 78 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨35, by norm_num, by norm_num,
      by rw [show (2234 : ℕ)^2 - 9*35^2 = 2234^2 - (105)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2234 105 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (2236 : ℕ)^2 - 9*5^2 = 2236^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2236 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2240 : ℕ)^2 - 9*1^2 = 2240^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2240 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (2245 : ℕ)^2 - 9*2^2 = 2245^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2245 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨31, by norm_num, by norm_num,
      by rw [show (2246 : ℕ)^2 - 9*31^2 = 2246^2 - (93)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2246 93 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨36, by norm_num, by norm_num,
      by rw [show (2249 : ℕ)^2 - 9*36^2 = 2249^2 - (108)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2249 108 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (2252 : ℕ)^2 - 9*5^2 = 2252^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2252 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3

private theorem blk_2254 (k : ℕ) (hlo : 2254 ≤ k) (hhi : k ≤ 2303) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (2254 : ℕ)^2 - 9*5^2 = 2254^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2254 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨12, by norm_num, by norm_num,
      by rw [show (2257 : ℕ)^2 - 9*12^2 = 2257^2 - (36)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2257 36 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨45, by norm_num, by norm_num,
      by rw [show (2264 : ℕ)^2 - 9*45^2 = 2264^2 - (135)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2264 135 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (2266 : ℕ)^2 - 9*5^2 = 2266^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2266 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2270 : ℕ)^2 - 9*1^2 = 2270^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2270 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (2272 : ℕ)^2 - 9*7^2 = 2272^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2272 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (2278 : ℕ)^2 - 9*3^2 = 2278^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2278 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨24, by norm_num, by norm_num,
      by rw [show (2279 : ℕ)^2 - 9*24^2 = 2279^2 - (72)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2279 72 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2284 : ℕ)^2 - 9*1^2 = 2284^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2284 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (2288 : ℕ)^2 - 9*7^2 = 2288^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2288 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2290 : ℕ)^2 - 9*1^2 = 2290^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2290 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (2291 : ℕ)^2 - 9*6^2 = 2291^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2291 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨19, by norm_num, by norm_num,
      by rw [show (2294 : ℕ)^2 - 9*19^2 = 2294^2 - (57)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2294 57 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (2296 : ℕ)^2 - 9*5^2 = 2296^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2296 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (2299 : ℕ)^2 - 9*4^2 = 2299^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2299 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (2302 : ℕ)^2 - 9*3^2 = 2302^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2302 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq

private theorem blk_2304 (k : ℕ) (hlo : 2304 ≤ k) (hhi : k ≤ 2353) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact absurd (by norm_num) h3
  · exact ⟨12, by norm_num, by norm_num,
      by rw [show (2305 : ℕ)^2 - 9*12^2 = 2305^2 - (36)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2305 36 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (2306 : ℕ)^2 - 9*11^2 = 2306^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2306 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (2308 : ℕ)^2 - 9*13^2 = 2308^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2308 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (2314 : ℕ)^2 - 9*9^2 = 2314^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2314 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (2315 : ℕ)^2 - 9*6^2 = 2315^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2315 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (2317 : ℕ)^2 - 9*8^2 = 2317^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2317 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (2318 : ℕ)^2 - 9*7^2 = 2318^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2318 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (2324 : ℕ)^2 - 9*5^2 = 2324^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2324 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (2329 : ℕ)^2 - 9*6^2 = 2329^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2329 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (2332 : ℕ)^2 - 9*13^2 = 2332^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2332 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (2335 : ℕ)^2 - 9*14^2 = 2335^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2335 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2336 : ℕ)^2 - 9*1^2 = 2336^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2336 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (2342 : ℕ)^2 - 9*3^2 = 2342^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2342 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2344 : ℕ)^2 - 9*1^2 = 2344^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2344 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (2345 : ℕ)^2 - 9*2^2 = 2345^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2345 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (2348 : ℕ)^2 - 9*3^2 = 2348^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2348 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (2350 : ℕ)^2 - 9*13^2 = 2350^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2350 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq

private theorem blk_2354 (k : ℕ) (hlo : 2354 ≤ k) (hhi : k ≤ 2403) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2354 : ℕ)^2 - 9*1^2 = 2354^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2354 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (2356 : ℕ)^2 - 9*5^2 = 2356^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2356 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (2359 : ℕ)^2 - 9*4^2 = 2359^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2359 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (2360 : ℕ)^2 - 9*7^2 = 2360^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2360 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (2365 : ℕ)^2 - 9*6^2 = 2365^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2365 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (2369 : ℕ)^2 - 9*4^2 = 2369^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2369 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (2372 : ℕ)^2 - 9*7^2 = 2372^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2372 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2374 : ℕ)^2 - 9*1^2 = 2374^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2374 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (2375 : ℕ)^2 - 9*6^2 = 2375^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2375 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (2378 : ℕ)^2 - 9*7^2 = 2378^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2378 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2380 : ℕ)^2 - 9*1^2 = 2380^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2380 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (2384 : ℕ)^2 - 9*9^2 = 2384^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2384 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2386 : ℕ)^2 - 9*1^2 = 2386^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2386 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (2387 : ℕ)^2 - 9*2^2 = 2387^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2387 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (2390 : ℕ)^2 - 9*3^2 = 2390^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2390 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (2392 : ℕ)^2 - 9*15^2 = 2392^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2392 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3

private theorem blk_2404 (k : ℕ) (hlo : 2404 ≤ k) (hhi : k ≤ 2453) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (2404 : ℕ)^2 - 9*11^2 = 2404^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2404 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (2405 : ℕ)^2 - 9*2^2 = 2405^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2405 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (2407 : ℕ)^2 - 9*10^2 = 2407^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2407 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (2413 : ℕ)^2 - 9*8^2 = 2413^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2413 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2414 : ℕ)^2 - 9*1^2 = 2414^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2414 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨35, by norm_num, by norm_num,
      by rw [show (2416 : ℕ)^2 - 9*35^2 = 2416^2 - (105)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2416 105 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨16, by norm_num, by norm_num,
      by rw [show (2419 : ℕ)^2 - 9*16^2 = 2419^2 - (48)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2419 48 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2420 : ℕ)^2 - 9*1^2 = 2420^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2420 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (2422 : ℕ)^2 - 9*15^2 = 2422^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2422 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (2425 : ℕ)^2 - 9*14^2 = 2425^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2425 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (2426 : ℕ)^2 - 9*5^2 = 2426^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2426 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (2428 : ℕ)^2 - 9*13^2 = 2428^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2428 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (2429 : ℕ)^2 - 9*4^2 = 2429^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2429 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (2431 : ℕ)^2 - 9*14^2 = 2431^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2431 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨29, by norm_num, by norm_num,
      by rw [show (2434 : ℕ)^2 - 9*29^2 = 2434^2 - (87)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2434 87 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (2435 : ℕ)^2 - 9*4^2 = 2435^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2435 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (2438 : ℕ)^2 - 9*7^2 = 2438^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2438 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨20, by norm_num, by norm_num,
      by rw [show (2443 : ℕ)^2 - 9*20^2 = 2443^2 - (60)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2443 60 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2444 : ℕ)^2 - 9*1^2 = 2444^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2444 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨24, by norm_num, by norm_num,
      by rw [show (2449 : ℕ)^2 - 9*24^2 = 2449^2 - (72)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2449 72 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (2450 : ℕ)^2 - 9*3^2 = 2450^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2450 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (2452 : ℕ)^2 - 9*5^2 = 2452^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2452 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq

private theorem blk_2454 (k : ℕ) (hlo : 2454 ≤ k) (hhi : k ≤ 2503) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact absurd (by norm_num) h3
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (2455 : ℕ)^2 - 9*6^2 = 2455^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2455 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨27, by norm_num, by norm_num,
      by rw [show (2458 : ℕ)^2 - 9*27^2 = 2458^2 - (81)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2458 81 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (2462 : ℕ)^2 - 9*5^2 = 2462^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2462 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨25, by norm_num, by norm_num,
      by rw [show (2464 : ℕ)^2 - 9*25^2 = 2464^2 - (75)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2464 75 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨22, by norm_num, by norm_num,
      by rw [show (2465 : ℕ)^2 - 9*22^2 = 2465^2 - (66)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2465 66 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨20, by norm_num, by norm_num,
      by rw [show (2471 : ℕ)^2 - 9*20^2 = 2471^2 - (60)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2471 60 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨19, by norm_num, by norm_num,
      by rw [show (2474 : ℕ)^2 - 9*19^2 = 2474^2 - (57)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2474 57 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨61, by norm_num, by norm_num,
      by rw [show (2476 : ℕ)^2 - 9*61^2 = 2476^2 - (183)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2476 183 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (2479 : ℕ)^2 - 9*14^2 = 2479^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2479 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨37, by norm_num, by norm_num,
      by rw [show (2482 : ℕ)^2 - 9*37^2 = 2482^2 - (111)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2482 111 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨20, by norm_num, by norm_num,
      by rw [show (2483 : ℕ)^2 - 9*20^2 = 2483^2 - (60)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2483 60 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (2489 : ℕ)^2 - 9*14^2 = 2489^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2489 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨34, by norm_num, by norm_num,
      by rw [show (2491 : ℕ)^2 - 9*34^2 = 2491^2 - (102)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2491 102 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨17, by norm_num, by norm_num,
      by rw [show (2492 : ℕ)^2 - 9*17^2 = 2492^2 - (51)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2492 51 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (2494 : ℕ)^2 - 9*9^2 = 2494^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2494 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (2497 : ℕ)^2 - 9*8^2 = 2497^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2497 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨39, by norm_num, by norm_num,
      by rw [show (2500 : ℕ)^2 - 9*39^2 = 2500^2 - (117)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2500 117 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp

private theorem blk_2504 (k : ℕ) (hlo : 2504 ≤ k) (hhi : k ≤ 2553) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (2504 : ℕ)^2 - 9*9^2 = 2504^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2504 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (2509 : ℕ)^2 - 9*14^2 = 2509^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2509 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (2510 : ℕ)^2 - 9*11^2 = 2510^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2510 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (2515 : ℕ)^2 - 9*14^2 = 2515^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2515 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨25, by norm_num, by norm_num,
      by rw [show (2516 : ℕ)^2 - 9*25^2 = 2516^2 - (75)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2516 75 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨43, by norm_num, by norm_num,
      by rw [show (2518 : ℕ)^2 - 9*43^2 = 2518^2 - (129)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2518 129 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨20, by norm_num, by norm_num,
      by rw [show (2519 : ℕ)^2 - 9*20^2 = 2519^2 - (60)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2519 60 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨33, by norm_num, by norm_num,
      by rw [show (2522 : ℕ)^2 - 9*33^2 = 2522^2 - (99)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2522 99 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨45, by norm_num, by norm_num,
      by rw [show (2524 : ℕ)^2 - 9*45^2 = 2524^2 - (135)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2524 135 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨22, by norm_num, by norm_num,
      by rw [show (2525 : ℕ)^2 - 9*22^2 = 2525^2 - (66)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2525 66 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨17, by norm_num, by norm_num,
      by rw [show (2528 : ℕ)^2 - 9*17^2 = 2528^2 - (51)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2528 51 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (2530 : ℕ)^2 - 9*3^2 = 2530^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2530 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨20, by norm_num, by norm_num,
      by rw [show (2533 : ℕ)^2 - 9*20^2 = 2533^2 - (60)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2533 60 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨19, by norm_num, by norm_num,
      by rw [show (2534 : ℕ)^2 - 9*19^2 = 2534^2 - (57)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2534 57 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (2536 : ℕ)^2 - 9*5^2 = 2536^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2536 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (2537 : ℕ)^2 - 9*2^2 = 2537^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2537 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2546 : ℕ)^2 - 9*1^2 = 2546^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2546 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (2548 : ℕ)^2 - 9*3^2 = 2548^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2548 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3

private theorem blk_2554 (k : ℕ) (hlo : 2554 ≤ k) (hhi : k ≤ 2603) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2554 : ℕ)^2 - 9*1^2 = 2554^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2554 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨19, by norm_num, by norm_num,
      by rw [show (2560 : ℕ)^2 - 9*19^2 = 2560^2 - (57)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2560 57 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨32, by norm_num, by norm_num,
      by rw [show (2563 : ℕ)^2 - 9*32^2 = 2563^2 - (96)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2563 96 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (2564 : ℕ)^2 - 9*5^2 = 2564^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2564 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (2566 : ℕ)^2 - 9*9^2 = 2566^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2566 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (2567 : ℕ)^2 - 9*8^2 = 2567^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2567 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨16, by norm_num, by norm_num,
      by rw [show (2569 : ℕ)^2 - 9*16^2 = 2569^2 - (48)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2569 48 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (2570 : ℕ)^2 - 9*7^2 = 2570^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2570 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (2572 : ℕ)^2 - 9*7^2 = 2572^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2572 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨38, by norm_num, by norm_num,
      by rw [show (2573 : ℕ)^2 - 9*38^2 = 2573^2 - (114)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2573 114 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (2576 : ℕ)^2 - 9*11^2 = 2576^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2576 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨26, by norm_num, by norm_num,
      by rw [show (2581 : ℕ)^2 - 9*26^2 = 2581^2 - (78)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2581 78 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (2582 : ℕ)^2 - 9*13^2 = 2582^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2582 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (2584 : ℕ)^2 - 9*11^2 = 2584^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2584 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (2588 : ℕ)^2 - 9*15^2 = 2588^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2588 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨23, by norm_num, by norm_num,
      by rw [show (2590 : ℕ)^2 - 9*23^2 = 2590^2 - (69)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2590 69 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (2594 : ℕ)^2 - 9*5^2 = 2594^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2594 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨22, by norm_num, by norm_num,
      by rw [show (2597 : ℕ)^2 - 9*22^2 = 2597^2 - (66)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2597 66 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨16, by norm_num, by norm_num,
      by rw [show (2599 : ℕ)^2 - 9*16^2 = 2599^2 - (48)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2599 48 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (2602 : ℕ)^2 - 9*15^2 = 2602^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2602 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨18, by norm_num, by norm_num,
      by rw [show (2603 : ℕ)^2 - 9*18^2 = 2603^2 - (54)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2603 54 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_2604 (k : ℕ) (hlo : 2604 ≤ k) (hhi : k ≤ 2653) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (2605 : ℕ)^2 - 9*4^2 = 2605^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2605 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨17, by norm_num, by norm_num,
      by rw [show (2608 : ℕ)^2 - 9*17^2 = 2608^2 - (51)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2608 51 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨20, by norm_num, by norm_num,
      by rw [show (2611 : ℕ)^2 - 9*20^2 = 2611^2 - (60)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2611 60 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (2612 : ℕ)^2 - 9*7^2 = 2612^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2612 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨19, by norm_num, by norm_num,
      by rw [show (2614 : ℕ)^2 - 9*19^2 = 2614^2 - (57)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2614 57 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨22, by norm_num, by norm_num,
      by rw [show (2623 : ℕ)^2 - 9*22^2 = 2623^2 - (66)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2623 66 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (2624 : ℕ)^2 - 9*11^2 = 2624^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2624 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (2626 : ℕ)^2 - 9*11^2 = 2626^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2626 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (2627 : ℕ)^2 - 9*2^2 = 2627^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2627 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨26, by norm_num, by norm_num,
      by rw [show (2629 : ℕ)^2 - 9*26^2 = 2629^2 - (78)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2629 78 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨27, by norm_num, by norm_num,
      by rw [show (2630 : ℕ)^2 - 9*27^2 = 2630^2 - (81)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2630 81 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (2635 : ℕ)^2 - 9*14^2 = 2635^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2635 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (2636 : ℕ)^2 - 9*9^2 = 2636^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2636 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (2639 : ℕ)^2 - 9*6^2 = 2639^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2639 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (2644 : ℕ)^2 - 9*9^2 = 2644^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2644 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (2645 : ℕ)^2 - 9*4^2 = 2645^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2645 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (2648 : ℕ)^2 - 9*5^2 = 2648^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2648 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (2651 : ℕ)^2 - 9*14^2 = 2651^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2651 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq

private theorem blk_2654 (k : ℕ) (hlo : 2654 ≤ k) (hhi : k ≤ 2703) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (2654 : ℕ)^2 - 9*11^2 = 2654^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2654 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2660 : ℕ)^2 - 9*1^2 = 2660^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2660 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (2662 : ℕ)^2 - 9*5^2 = 2662^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2662 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (2665 : ℕ)^2 - 9*2^2 = 2665^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2665 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (2666 : ℕ)^2 - 9*11^2 = 2666^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2666 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨20, by norm_num, by norm_num,
      by rw [show (2669 : ℕ)^2 - 9*20^2 = 2669^2 - (60)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2669 60 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (2672 : ℕ)^2 - 9*5^2 = 2672^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2672 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2674 : ℕ)^2 - 9*1^2 = 2674^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2674 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (2678 : ℕ)^2 - 9*5^2 = 2678^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2678 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2680 : ℕ)^2 - 9*1^2 = 2680^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2680 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (2681 : ℕ)^2 - 9*6^2 = 2681^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2681 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (2684 : ℕ)^2 - 9*9^2 = 2684^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2684 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2686 : ℕ)^2 - 9*1^2 = 2686^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2686 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2690 : ℕ)^2 - 9*1^2 = 2690^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2690 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2696 : ℕ)^2 - 9*1^2 = 2696^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2696 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (2702 : ℕ)^2 - 9*3^2 = 2702^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2702 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3

private theorem blk_2704 (k : ℕ) (hlo : 2704 ≤ k) (hhi : k ≤ 2753) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (2704 : ℕ)^2 - 9*5^2 = 2704^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2704 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (2714 : ℕ)^2 - 9*5^2 = 2714^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2714 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2716 : ℕ)^2 - 9*1^2 = 2716^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2716 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (2725 : ℕ)^2 - 9*2^2 = 2725^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2725 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (2728 : ℕ)^2 - 9*7^2 = 2728^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2728 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (2732 : ℕ)^2 - 9*7^2 = 2732^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2732 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (2734 : ℕ)^2 - 9*5^2 = 2734^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2734 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (2735 : ℕ)^2 - 9*2^2 = 2735^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2735 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (2738 : ℕ)^2 - 9*13^2 = 2738^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2738 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (2744 : ℕ)^2 - 9*11^2 = 2744^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2744 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨19, by norm_num, by norm_num,
      by rw [show (2746 : ℕ)^2 - 9*19^2 = 2746^2 - (57)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2746 57 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (2747 : ℕ)^2 - 9*2^2 = 2747^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2747 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (2750 : ℕ)^2 - 9*13^2 = 2750^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2750 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp

private theorem blk_2754 (k : ℕ) (hlo : 2754 ≤ k) (hhi : k ≤ 2803) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (2756 : ℕ)^2 - 9*15^2 = 2756^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2756 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (2758 : ℕ)^2 - 9*3^2 = 2758^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2758 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (2759 : ℕ)^2 - 9*6^2 = 2759^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2759 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (2764 : ℕ)^2 - 9*11^2 = 2764^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2764 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨23, by norm_num, by norm_num,
      by rw [show (2768 : ℕ)^2 - 9*23^2 = 2768^2 - (69)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2768 69 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (2770 : ℕ)^2 - 9*7^2 = 2770^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2770 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (2771 : ℕ)^2 - 9*6^2 = 2771^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2771 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (2773 : ℕ)^2 - 9*8^2 = 2773^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2773 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (2774 : ℕ)^2 - 9*15^2 = 2774^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2774 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (2776 : ℕ)^2 - 9*9^2 = 2776^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2776 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (2779 : ℕ)^2 - 9*4^2 = 2779^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2779 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (2782 : ℕ)^2 - 9*5^2 = 2782^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2782 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (2785 : ℕ)^2 - 9*6^2 = 2785^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2785 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2794 : ℕ)^2 - 9*1^2 = 2794^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2794 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (2795 : ℕ)^2 - 9*2^2 = 2795^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2795 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (2798 : ℕ)^2 - 9*7^2 = 2798^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2798 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2800 : ℕ)^2 - 9*1^2 = 2800^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2800 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp

private theorem blk_2804 (k : ℕ) (hlo : 2804 ≤ k) (hhi : k ≤ 2853) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (2804 : ℕ)^2 - 9*5^2 = 2804^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2804 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨49, by norm_num, by norm_num,
      by rw [show (2806 : ℕ)^2 - 9*49^2 = 2806^2 - (147)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2806 147 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (2807 : ℕ)^2 - 9*10^2 = 2807^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2807 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (2809 : ℕ)^2 - 9*14^2 = 2809^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2809 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (2810 : ℕ)^2 - 9*3^2 = 2810^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2810 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (2812 : ℕ)^2 - 9*7^2 = 2812^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2812 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (2815 : ℕ)^2 - 9*6^2 = 2815^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2815 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (2816 : ℕ)^2 - 9*9^2 = 2816^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2816 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (2818 : ℕ)^2 - 9*5^2 = 2818^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2818 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (2824 : ℕ)^2 - 9*9^2 = 2824^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2824 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (2834 : ℕ)^2 - 9*15^2 = 2834^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2834 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨16, by norm_num, by norm_num,
      by rw [show (2839 : ℕ)^2 - 9*16^2 = 2839^2 - (48)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2839 48 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2840 : ℕ)^2 - 9*1^2 = 2840^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2840 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (2842 : ℕ)^2 - 9*3^2 = 2842^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2842 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (2845 : ℕ)^2 - 9*4^2 = 2845^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2845 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (2849 : ℕ)^2 - 9*4^2 = 2849^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2849 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3

private theorem blk_2854 (k : ℕ) (hlo : 2854 ≤ k) (hhi : k ≤ 2903) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2854 : ℕ)^2 - 9*1^2 = 2854^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2854 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨18, by norm_num, by norm_num,
      by rw [show (2855 : ℕ)^2 - 9*18^2 = 2855^2 - (54)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2855 54 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (2858 : ℕ)^2 - 9*7^2 = 2858^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2858 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨52, by norm_num, by norm_num,
      by rw [show (2863 : ℕ)^2 - 9*52^2 = 2863^2 - (156)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2863 156 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (2864 : ℕ)^2 - 9*15^2 = 2864^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2864 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨45, by norm_num, by norm_num,
      by rw [show (2866 : ℕ)^2 - 9*45^2 = 2866^2 - (135)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2866 135 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (2867 : ℕ)^2 - 9*10^2 = 2867^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2867 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (2869 : ℕ)^2 - 9*6^2 = 2869^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2869 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (2875 : ℕ)^2 - 9*14^2 = 2875^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2875 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨25, by norm_num, by norm_num,
      by rw [show (2878 : ℕ)^2 - 9*25^2 = 2878^2 - (75)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2878 75 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨30, by norm_num, by norm_num,
      by rw [show (2881 : ℕ)^2 - 9*30^2 = 2881^2 - (90)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2881 90 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (2882 : ℕ)^2 - 9*7^2 = 2882^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2882 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (2884 : ℕ)^2 - 9*11^2 = 2884^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2884 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (2885 : ℕ)^2 - 9*8^2 = 2885^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2885 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (2888 : ℕ)^2 - 9*3^2 = 2888^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2888 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨53, by norm_num, by norm_num,
      by rw [show (2890 : ℕ)^2 - 9*53^2 = 2890^2 - (159)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2890 159 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (2894 : ℕ)^2 - 9*5^2 = 2894^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2894 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨35, by norm_num, by norm_num,
      by rw [show (2896 : ℕ)^2 - 9*35^2 = 2896^2 - (105)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2896 105 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨34, by norm_num, by norm_num,
      by rw [show (2899 : ℕ)^2 - 9*34^2 = 2899^2 - (102)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2899 102 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2900 : ℕ)^2 - 9*1^2 = 2900^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2900 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp

private theorem blk_2904 (k : ℕ) (hlo : 2904 ≤ k) (hhi : k ≤ 2953) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2906 : ℕ)^2 - 9*1^2 = 2906^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2906 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨20, by norm_num, by norm_num,
      by rw [show (2911 : ℕ)^2 - 9*20^2 = 2911^2 - (60)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2911 60 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨19, by norm_num, by norm_num,
      by rw [show (2914 : ℕ)^2 - 9*19^2 = 2914^2 - (57)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2914 57 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (2918 : ℕ)^2 - 9*3^2 = 2918^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2918 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (2920 : ℕ)^2 - 9*11^2 = 2920^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2920 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (2924 : ℕ)^2 - 9*5^2 = 2924^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2924 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (2929 : ℕ)^2 - 9*14^2 = 2929^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2929 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (2933 : ℕ)^2 - 9*2^2 = 2933^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2933 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨27, by norm_num, by norm_num,
      by rw [show (2938 : ℕ)^2 - 9*27^2 = 2938^2 - (81)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2938 81 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (2944 : ℕ)^2 - 9*9^2 = 2944^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2944 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (2945 : ℕ)^2 - 9*6^2 = 2945^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2945 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨30, by norm_num, by norm_num,
      by rw [show (2947 : ℕ)^2 - 9*30^2 = 2947^2 - (90)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2947 90 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (2948 : ℕ)^2 - 9*3^2 = 2948^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2948 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (2951 : ℕ)^2 - 9*4^2 = 2951^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2951 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp

private theorem blk_2954 (k : ℕ) (hlo : 2954 ≤ k) (hhi : k ≤ 3003) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (2954 : ℕ)^2 - 9*5^2 = 2954^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2954 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨35, by norm_num, by norm_num,
      by rw [show (2956 : ℕ)^2 - 9*35^2 = 2956^2 - (105)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2956 105 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (2959 : ℕ)^2 - 9*14^2 = 2959^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2959 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2960 : ℕ)^2 - 9*1^2 = 2960^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2960 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (2962 : ℕ)^2 - 9*3^2 = 2962^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2962 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (2966 : ℕ)^2 - 9*1^2 = 2966^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2966 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨17, by norm_num, by norm_num,
      by rw [show (2968 : ℕ)^2 - 9*17^2 = 2968^2 - (51)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2968 51 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨23, by norm_num, by norm_num,
      by rw [show (2972 : ℕ)^2 - 9*23^2 = 2972^2 - (69)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2972 69 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨29, by norm_num, by norm_num,
      by rw [show (2974 : ℕ)^2 - 9*29^2 = 2974^2 - (87)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2974 87 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨12, by norm_num, by norm_num,
      by rw [show (2975 : ℕ)^2 - 9*12^2 = 2975^2 - (36)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2975 36 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (2977 : ℕ)^2 - 9*8^2 = 2977^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2977 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨43, by norm_num, by norm_num,
      by rw [show (2980 : ℕ)^2 - 9*43^2 = 2980^2 - (129)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2980 129 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (2981 : ℕ)^2 - 9*6^2 = 2981^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2981 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨22, by norm_num, by norm_num,
      by rw [show (2983 : ℕ)^2 - 9*22^2 = 2983^2 - (66)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2983 66 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (2984 : ℕ)^2 - 9*5^2 = 2984^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2984 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (2986 : ℕ)^2 - 9*5^2 = 2986^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2986 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (2987 : ℕ)^2 - 9*8^2 = 2987^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2987 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨24, by norm_num, by norm_num,
      by rw [show (2989 : ℕ)^2 - 9*24^2 = 2989^2 - (72)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2989 72 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (2990 : ℕ)^2 - 9*7^2 = 2990^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2990 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (2993 : ℕ)^2 - 9*10^2 = 2993^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2993 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (2996 : ℕ)^2 - 9*9^2 = 2996^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2996 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨27, by norm_num, by norm_num,
      by rw [show (2998 : ℕ)^2 - 9*27^2 = 2998^2 - (81)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 2998 81 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (3002 : ℕ)^2 - 9*13^2 = 3002^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3002 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3

private theorem blk_3004 (k : ℕ) (hlo : 3004 ≤ k) (hhi : k ≤ 3053) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (3004 : ℕ)^2 - 9*11^2 = 3004^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3004 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨27, by norm_num, by norm_num,
      by rw [show (3008 : ℕ)^2 - 9*27^2 = 3008^2 - (81)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3008 81 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (3010 : ℕ)^2 - 9*3^2 = 3010^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3010 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨32, by norm_num, by norm_num,
      by rw [show (3013 : ℕ)^2 - 9*32^2 = 3013^2 - (96)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3013 96 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨25, by norm_num, by norm_num,
      by rw [show (3014 : ℕ)^2 - 9*25^2 = 3014^2 - (75)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3014 75 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (3017 : ℕ)^2 - 9*2^2 = 3017^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3017 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨55, by norm_num, by norm_num,
      by rw [show (3022 : ℕ)^2 - 9*55^2 = 3022^2 - (165)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3022 165 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (3026 : ℕ)^2 - 9*5^2 = 3026^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3026 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨20, by norm_num, by norm_num,
      by rw [show (3029 : ℕ)^2 - 9*20^2 = 3029^2 - (60)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3029 60 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (3031 : ℕ)^2 - 9*10^2 = 3031^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3031 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (3032 : ℕ)^2 - 9*3^2 = 3032^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3032 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (3034 : ℕ)^2 - 9*5^2 = 3034^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3034 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (3040 : ℕ)^2 - 9*7^2 = 3040^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3040 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (3043 : ℕ)^2 - 9*2^2 = 3043^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3043 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (3044 : ℕ)^2 - 9*15^2 = 3044^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3044 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (3050 : ℕ)^2 - 9*13^2 = 3050^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3050 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (3053 : ℕ)^2 - 9*10^2 = 3053^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3053 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_3054 (k : ℕ) (hlo : 3054 ≤ k) (hhi : k ≤ 3103) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (3055 : ℕ)^2 - 9*2^2 = 3055^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3055 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (3056 : ℕ)^2 - 9*11^2 = 3056^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3056 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨20, by norm_num, by norm_num,
      by rw [show (3059 : ℕ)^2 - 9*20^2 = 3059^2 - (60)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3059 60 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (3064 : ℕ)^2 - 9*1^2 = 3064^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3064 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (3065 : ℕ)^2 - 9*8^2 = 3065^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3065 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (3070 : ℕ)^2 - 9*3^2 = 3070^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3070 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨16, by norm_num, by norm_num,
      by rw [show (3071 : ℕ)^2 - 9*16^2 = 3071^2 - (48)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3071 48 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨21, by norm_num, by norm_num,
      by rw [show (3074 : ℕ)^2 - 9*21^2 = 3074^2 - (63)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3074 63 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨35, by norm_num, by norm_num,
      by rw [show (3076 : ℕ)^2 - 9*35^2 = 3076^2 - (105)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3076 105 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (3080 : ℕ)^2 - 9*13^2 = 3080^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3080 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨27, by norm_num, by norm_num,
      by rw [show (3082 : ℕ)^2 - 9*27^2 = 3082^2 - (81)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3082 81 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (3085 : ℕ)^2 - 9*8^2 = 3085^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3085 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (3086 : ℕ)^2 - 9*1^2 = 3086^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3086 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (3091 : ℕ)^2 - 9*10^2 = 3091^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3091 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨43, by norm_num, by norm_num,
      by rw [show (3092 : ℕ)^2 - 9*43^2 = 3092^2 - (129)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3092 129 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (3094 : ℕ)^2 - 9*5^2 = 3094^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3094 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨24, by norm_num, by norm_num,
      by rw [show (3095 : ℕ)^2 - 9*24^2 = 3095^2 - (72)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3095 72 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨70, by norm_num, by norm_num,
      by rw [show (3097 : ℕ)^2 - 9*70^2 = 3097^2 - (210)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3097 210 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨53, by norm_num, by norm_num,
      by rw [show (3098 : ℕ)^2 - 9*53^2 = 3098^2 - (159)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3098 159 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq

private theorem blk_3104 (k : ℕ) (hlo : 3104 ≤ k) (hhi : k ≤ 3153) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (3104 : ℕ)^2 - 9*5^2 = 3104^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3104 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨19, by norm_num, by norm_num,
      by rw [show (3106 : ℕ)^2 - 9*19^2 = 3106^2 - (57)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3106 57 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (3113 : ℕ)^2 - 9*8^2 = 3113^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3113 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (3115 : ℕ)^2 - 9*2^2 = 3115^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3115 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨17, by norm_num, by norm_num,
      by rw [show (3118 : ℕ)^2 - 9*17^2 = 3118^2 - (51)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3118 51 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨27, by norm_num, by norm_num,
      by rw [show (3122 : ℕ)^2 - 9*27^2 = 3122^2 - (81)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3122 81 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (3124 : ℕ)^2 - 9*15^2 = 3124^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3124 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨20, by norm_num, by norm_num,
      by rw [show (3127 : ℕ)^2 - 9*20^2 = 3127^2 - (60)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3127 60 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (3128 : ℕ)^2 - 9*3^2 = 3128^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3128 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨30, by norm_num, by norm_num,
      by rw [show (3131 : ℕ)^2 - 9*30^2 = 3131^2 - (90)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3131 90 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨41, by norm_num, by norm_num,
      by rw [show (3134 : ℕ)^2 - 9*41^2 = 3134^2 - (123)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3134 123 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (3139 : ℕ)^2 - 9*10^2 = 3139^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3139 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (3142 : ℕ)^2 - 9*7^2 = 3142^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3142 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (3143 : ℕ)^2 - 9*8^2 = 3143^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3143 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨19, by norm_num, by norm_num,
      by rw [show (3146 : ℕ)^2 - 9*19^2 = 3146^2 - (57)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3146 57 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (3148 : ℕ)^2 - 9*13^2 = 3148^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3148 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨20, by norm_num, by norm_num,
      by rw [show (3149 : ℕ)^2 - 9*20^2 = 3149^2 - (60)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3149 60 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3

private theorem blk_3154 (k : ℕ) (hlo : 3154 ≤ k) (hhi : k ≤ 3203) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (3154 : ℕ)^2 - 9*11^2 = 3154^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3154 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨12, by norm_num, by norm_num,
      by rw [show (3155 : ℕ)^2 - 9*12^2 = 3155^2 - (36)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3155 36 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨63, by norm_num, by norm_num,
      by rw [show (3158 : ℕ)^2 - 9*63^2 = 3158^2 - (189)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3158 189 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (3161 : ℕ)^2 - 9*14^2 = 3161^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3161 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (3164 : ℕ)^2 - 9*9^2 = 3164^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3164 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (3172 : ℕ)^2 - 9*3^2 = 3172^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3172 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (3175 : ℕ)^2 - 9*2^2 = 3175^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3175 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨51, by norm_num, by norm_num,
      by rw [show (3176 : ℕ)^2 - 9*51^2 = 3176^2 - (153)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3176 153 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (3179 : ℕ)^2 - 9*4^2 = 3179^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3179 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (3184 : ℕ)^2 - 9*1^2 = 3184^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3184 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (3190 : ℕ)^2 - 9*9^2 = 3190^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3190 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (3193 : ℕ)^2 - 9*8^2 = 3193^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3193 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (3194 : ℕ)^2 - 9*9^2 = 3194^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3194 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (3197 : ℕ)^2 - 9*2^2 = 3197^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3197 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (3199 : ℕ)^2 - 9*6^2 = 3199^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3199 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (3202 : ℕ)^2 - 9*5^2 = 3202^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3202 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp

private theorem blk_3204 (k : ℕ) (hlo : 3204 ≤ k) (hhi : k ≤ 3253) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact absurd (by norm_num) h3
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (3205 : ℕ)^2 - 9*8^2 = 3205^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3205 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (3206 : ℕ)^2 - 9*1^2 = 3206^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3206 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (3208 : ℕ)^2 - 9*7^2 = 3208^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3208 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (3211 : ℕ)^2 - 9*14^2 = 3211^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3211 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (3214 : ℕ)^2 - 9*15^2 = 3214^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3214 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨27, by norm_num, by norm_num,
      by rw [show (3218 : ℕ)^2 - 9*27^2 = 3218^2 - (81)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3218 81 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (3220 : ℕ)^2 - 9*11^2 = 3220^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3220 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (3223 : ℕ)^2 - 9*2^2 = 3223^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3223 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (3224 : ℕ)^2 - 9*11^2 = 3224^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3224 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (3230 : ℕ)^2 - 9*7^2 = 3230^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3230 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨23, by norm_num, by norm_num,
      by rw [show (3232 : ℕ)^2 - 9*23^2 = 3232^2 - (69)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3232 69 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (3233 : ℕ)^2 - 9*8^2 = 3233^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3233 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (3235 : ℕ)^2 - 9*6^2 = 3235^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3235 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (3239 : ℕ)^2 - 9*6^2 = 3239^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3239 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (3241 : ℕ)^2 - 9*4^2 = 3241^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3241 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (3244 : ℕ)^2 - 9*5^2 = 3244^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3244 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨18, by norm_num, by norm_num,
      by rw [show (3245 : ℕ)^2 - 9*18^2 = 3245^2 - (54)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3245 54 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨27, by norm_num, by norm_num,
      by rw [show (3248 : ℕ)^2 - 9*27^2 = 3248^2 - (81)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3248 81 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (3250 : ℕ)^2 - 9*7^2 = 3250^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3250 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp

private theorem blk_3254 (k : ℕ) (hlo : 3254 ≤ k) (hhi : k ≤ 3303) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (3254 : ℕ)^2 - 9*1^2 = 3254^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3254 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (3256 : ℕ)^2 - 9*1^2 = 3256^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3256 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (3260 : ℕ)^2 - 9*13^2 = 3260^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3260 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨20, by norm_num, by norm_num,
      by rw [show (3263 : ℕ)^2 - 9*20^2 = 3263^2 - (60)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3263 60 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (3265 : ℕ)^2 - 9*2^2 = 3265^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3265 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (3268 : ℕ)^2 - 9*13^2 = 3268^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3268 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨20, by norm_num, by norm_num,
      by rw [show (3269 : ℕ)^2 - 9*20^2 = 3269^2 - (60)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3269 60 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨17, by norm_num, by norm_num,
      by rw [show (3272 : ℕ)^2 - 9*17^2 = 3272^2 - (51)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3272 51 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (3274 : ℕ)^2 - 9*15^2 = 3274^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3274 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (3280 : ℕ)^2 - 9*7^2 = 3280^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3280 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨26, by norm_num, by norm_num,
      by rw [show (3281 : ℕ)^2 - 9*26^2 = 3281^2 - (78)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3281 78 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨21, by norm_num, by norm_num,
      by rw [show (3284 : ℕ)^2 - 9*21^2 = 3284^2 - (63)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3284 63 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (3289 : ℕ)^2 - 9*6^2 = 3289^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3289 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨12, by norm_num, by norm_num,
      by rw [show (3293 : ℕ)^2 - 9*12^2 = 3293^2 - (36)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3293 36 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (3295 : ℕ)^2 - 9*8^2 = 3295^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3295 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨25, by norm_num, by norm_num,
      by rw [show (3296 : ℕ)^2 - 9*25^2 = 3296^2 - (75)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3296 75 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (3298 : ℕ)^2 - 9*15^2 = 3298^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3298 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (3302 : ℕ)^2 - 9*15^2 = 3302^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3302 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3

private theorem blk_3304 (k : ℕ) (hlo : 3304 ≤ k) (hhi : k ≤ 3353) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (3304 : ℕ)^2 - 9*1^2 = 3304^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3304 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨17, by norm_num, by norm_num,
      by rw [show (3308 : ℕ)^2 - 9*17^2 = 3308^2 - (51)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3308 51 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (3310 : ℕ)^2 - 9*1^2 = 3310^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3310 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (3314 : ℕ)^2 - 9*5^2 = 3314^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3314 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (3316 : ℕ)^2 - 9*1^2 = 3316^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3316 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨32, by norm_num, by norm_num,
      by rw [show (3317 : ℕ)^2 - 9*32^2 = 3317^2 - (96)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3317 96 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (3322 : ℕ)^2 - 9*3^2 = 3322^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3322 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (3325 : ℕ)^2 - 9*2^2 = 3325^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3325 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (3326 : ℕ)^2 - 9*1^2 = 3326^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3326 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (3334 : ℕ)^2 - 9*9^2 = 3334^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3334 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (3335 : ℕ)^2 - 9*4^2 = 3335^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3335 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (3337 : ℕ)^2 - 9*2^2 = 3337^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3337 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (3340 : ℕ)^2 - 9*7^2 = 3340^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3340 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (3344 : ℕ)^2 - 9*5^2 = 3344^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3344 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (3349 : ℕ)^2 - 9*14^2 = 3349^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3349 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (3350 : ℕ)^2 - 9*7^2 = 3350^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3350 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq

private theorem blk_3354 (k : ℕ) (hlo : 3354 ≤ k) (hhi : k ≤ 3403) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact absurd (by norm_num) h3
  · exact ⟨12, by norm_num, by norm_num,
      by rw [show (3355 : ℕ)^2 - 9*12^2 = 3355^2 - (36)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3355 36 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (3358 : ℕ)^2 - 9*5^2 = 3358^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3358 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨35, by norm_num, by norm_num,
      by rw [show (3362 : ℕ)^2 - 9*35^2 = 3362^2 - (105)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3362 105 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨31, by norm_num, by norm_num,
      by rw [show (3364 : ℕ)^2 - 9*31^2 = 3364^2 - (93)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3364 93 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (3365 : ℕ)^2 - 9*2^2 = 3365^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3365 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (3367 : ℕ)^2 - 9*2^2 = 3367^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3367 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (3374 : ℕ)^2 - 9*5^2 = 3374^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3374 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (3376 : ℕ)^2 - 9*5^2 = 3376^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3376 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (3377 : ℕ)^2 - 9*10^2 = 3377^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3377 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨26, by norm_num, by norm_num,
      by rw [show (3379 : ℕ)^2 - 9*26^2 = 3379^2 - (78)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3379 78 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (3380 : ℕ)^2 - 9*3^2 = 3380^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3380 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨24, by norm_num, by norm_num,
      by rw [show (3385 : ℕ)^2 - 9*24^2 = 3385^2 - (72)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3385 72 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (3386 : ℕ)^2 - 9*9^2 = 3386^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3386 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (3388 : ℕ)^2 - 9*15^2 = 3388^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3388 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨21, by norm_num, by norm_num,
      by rw [show (3394 : ℕ)^2 - 9*21^2 = 3394^2 - (63)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3394 63 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨22, by norm_num, by norm_num,
      by rw [show (3395 : ℕ)^2 - 9*22^2 = 3395^2 - (66)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3395 66 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨19, by norm_num, by norm_num,
      by rw [show (3400 : ℕ)^2 - 9*19^2 = 3400^2 - (57)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3400 57 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (3401 : ℕ)^2 - 9*4^2 = 3401^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3401 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq

private theorem blk_3404 (k : ℕ) (hlo : 3404 ≤ k) (hhi : k ≤ 3453) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (3404 : ℕ)^2 - 9*15^2 = 3404^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3404 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨21, by norm_num, by norm_num,
      by rw [show (3406 : ℕ)^2 - 9*21^2 = 3406^2 - (63)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3406 63 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨16, by norm_num, by norm_num,
      by rw [show (3409 : ℕ)^2 - 9*16^2 = 3409^2 - (48)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3409 48 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (3410 : ℕ)^2 - 9*1^2 = 3410^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3410 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (3412 : ℕ)^2 - 9*7^2 = 3412^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3412 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (3419 : ℕ)^2 - 9*10^2 = 3419^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3419 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨16, by norm_num, by norm_num,
      by rw [show (3421 : ℕ)^2 - 9*16^2 = 3421^2 - (48)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3421 48 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (3424 : ℕ)^2 - 9*11^2 = 3424^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3424 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨12, by norm_num, by norm_num,
      by rw [show (3425 : ℕ)^2 - 9*12^2 = 3425^2 - (36)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3425 36 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨12, by norm_num, by norm_num,
      by rw [show (3427 : ℕ)^2 - 9*12^2 = 3427^2 - (36)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3427 36 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (3428 : ℕ)^2 - 9*7^2 = 3428^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3428 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (3431 : ℕ)^2 - 9*6^2 = 3431^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3431 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (3434 : ℕ)^2 - 9*9^2 = 3434^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3434 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨26, by norm_num, by norm_num,
      by rw [show (3439 : ℕ)^2 - 9*26^2 = 3439^2 - (78)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3439 78 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (3440 : ℕ)^2 - 9*9^2 = 3440^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3440 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨23, by norm_num, by norm_num,
      by rw [show (3442 : ℕ)^2 - 9*23^2 = 3442^2 - (69)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3442 69 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (3445 : ℕ)^2 - 9*4^2 = 3445^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3445 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨29, by norm_num, by norm_num,
      by rw [show (3446 : ℕ)^2 - 9*29^2 = 3446^2 - (87)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3446 87 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (3448 : ℕ)^2 - 9*5^2 = 3448^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3448 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (3452 : ℕ)^2 - 9*13^2 = 3452^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3452 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3

private theorem blk_3454 (k : ℕ) (hlo : 3454 ≤ k) (hhi : k ≤ 3503) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨21, by norm_num, by norm_num,
      by rw [show (3454 : ℕ)^2 - 9*21^2 = 3454^2 - (63)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3454 63 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (3458 : ℕ)^2 - 9*3^2 = 3458^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3458 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (3464 : ℕ)^2 - 9*1^2 = 3464^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3464 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (3466 : ℕ)^2 - 9*1^2 = 3466^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3466 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (3470 : ℕ)^2 - 9*7^2 = 3470^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3470 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (3472 : ℕ)^2 - 9*13^2 = 3472^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3472 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨20, by norm_num, by norm_num,
      by rw [show (3473 : ℕ)^2 - 9*20^2 = 3473^2 - (60)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3473 60 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (3478 : ℕ)^2 - 9*7^2 = 3478^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3478 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (3479 : ℕ)^2 - 9*4^2 = 3479^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3479 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (3484 : ℕ)^2 - 9*5^2 = 3484^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3484 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (3488 : ℕ)^2 - 9*13^2 = 3488^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3488 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (3494 : ℕ)^2 - 9*11^2 = 3494^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3494 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (3496 : ℕ)^2 - 9*11^2 = 3496^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3496 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨12, by norm_num, by norm_num,
      by rw [show (3503 : ℕ)^2 - 9*12^2 = 3503^2 - (36)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3503 36 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_3504 (k : ℕ) (hlo : 3504 ≤ k) (hhi : k ≤ 3553) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (3505 : ℕ)^2 - 9*2^2 = 3505^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3505 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨39, by norm_num, by norm_num,
      by rw [show (3506 : ℕ)^2 - 9*39^2 = 3506^2 - (117)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3506 117 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (3509 : ℕ)^2 - 9*6^2 = 3509^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3509 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (3512 : ℕ)^2 - 9*7^2 = 3512^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3512 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (3514 : ℕ)^2 - 9*1^2 = 3514^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3514 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨35, by norm_num, by norm_num,
      by rw [show (3518 : ℕ)^2 - 9*35^2 = 3518^2 - (105)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3518 105 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (3520 : ℕ)^2 - 9*3^2 = 3520^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3520 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (3524 : ℕ)^2 - 9*11^2 = 3524^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3524 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (3526 : ℕ)^2 - 9*5^2 = 3526^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3526 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (3532 : ℕ)^2 - 9*5^2 = 3532^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3532 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (3535 : ℕ)^2 - 9*2^2 = 3535^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3535 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (3538 : ℕ)^2 - 9*3^2 = 3538^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3538 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (3542 : ℕ)^2 - 9*5^2 = 3542^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3542 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (3544 : ℕ)^2 - 9*1^2 = 3544^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3544 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (3545 : ℕ)^2 - 9*4^2 = 3545^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3545 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (3548 : ℕ)^2 - 9*3^2 = 3548^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3548 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (3550 : ℕ)^2 - 9*3^2 = 3550^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3550 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨76, by norm_num, by norm_num,
      by rw [show (3551 : ℕ)^2 - 9*76^2 = 3551^2 - (228)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3551 228 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq

private theorem blk_3554 (k : ℕ) (hlo : 3554 ≤ k) (hhi : k ≤ 3603) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (3554 : ℕ)^2 - 9*9^2 = 3554^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3554 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (3560 : ℕ)^2 - 9*7^2 = 3560^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3560 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (3563 : ℕ)^2 - 9*10^2 = 3563^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3563 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (3568 : ℕ)^2 - 9*13^2 = 3568^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3568 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (3569 : ℕ)^2 - 9*4^2 = 3569^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3569 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (3572 : ℕ)^2 - 9*15^2 = 3572^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3572 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (3574 : ℕ)^2 - 9*11^2 = 3574^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3574 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (3575 : ℕ)^2 - 9*6^2 = 3575^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3575 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (3578 : ℕ)^2 - 9*13^2 = 3578^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3578 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (3580 : ℕ)^2 - 9*11^2 = 3580^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3580 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨31, by norm_num, by norm_num,
      by rw [show (3584 : ℕ)^2 - 9*31^2 = 3584^2 - (93)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3584 93 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (3586 : ℕ)^2 - 9*9^2 = 3586^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3586 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (3587 : ℕ)^2 - 9*2^2 = 3587^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3587 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (3589 : ℕ)^2 - 9*6^2 = 3589^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3589 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (3592 : ℕ)^2 - 9*7^2 = 3592^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3592 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨21, by norm_num, by norm_num,
      by rw [show (3596 : ℕ)^2 - 9*21^2 = 3596^2 - (63)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3596 63 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (3599 : ℕ)^2 - 9*6^2 = 3599^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3599 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (3601 : ℕ)^2 - 9*10^2 = 3601^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3601 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (3602 : ℕ)^2 - 9*7^2 = 3602^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3602 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3

private theorem blk_3604 (k : ℕ) (hlo : 3604 ≤ k) (hhi : k ≤ 3653) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (3604 : ℕ)^2 - 9*11^2 = 3604^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3604 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (3610 : ℕ)^2 - 9*1^2 = 3610^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3610 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨19, by norm_num, by norm_num,
      by rw [show (3614 : ℕ)^2 - 9*19^2 = 3614^2 - (57)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3614 57 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (3619 : ℕ)^2 - 9*4^2 = 3619^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3619 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (3622 : ℕ)^2 - 9*3^2 = 3622^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3622 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (3626 : ℕ)^2 - 9*11^2 = 3626^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3626 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨16, by norm_num, by norm_num,
      by rw [show (3629 : ℕ)^2 - 9*16^2 = 3629^2 - (48)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3629 48 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (3632 : ℕ)^2 - 9*13^2 = 3632^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3632 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (3634 : ℕ)^2 - 9*1^2 = 3634^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3634 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (3635 : ℕ)^2 - 9*14^2 = 3635^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3635 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (3638 : ℕ)^2 - 9*7^2 = 3638^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3638 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (3640 : ℕ)^2 - 9*1^2 = 3640^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3640 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (3641 : ℕ)^2 - 9*6^2 = 3641^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3641 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (3644 : ℕ)^2 - 9*9^2 = 3644^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3644 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨21, by norm_num, by norm_num,
      by rw [show (3646 : ℕ)^2 - 9*21^2 = 3646^2 - (63)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3646 63 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (3647 : ℕ)^2 - 9*8^2 = 3647^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3647 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (3649 : ℕ)^2 - 9*14^2 = 3649^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3649 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (3652 : ℕ)^2 - 9*7^2 = 3652^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3652 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨38, by norm_num, by norm_num,
      by rw [show (3653 : ℕ)^2 - 9*38^2 = 3653^2 - (114)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3653 114 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_3654 (k : ℕ) (hlo : 3654 ≤ k) (hhi : k ≤ 3703) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (3658 : ℕ)^2 - 9*5^2 = 3658^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3658 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (3661 : ℕ)^2 - 9*10^2 = 3661^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3661 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (3664 : ℕ)^2 - 9*9^2 = 3664^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3664 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (3665 : ℕ)^2 - 9*2^2 = 3665^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3665 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (3670 : ℕ)^2 - 9*9^2 = 3670^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3670 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (3674 : ℕ)^2 - 9*1^2 = 3674^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3674 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨16, by norm_num, by norm_num,
      by rw [show (3679 : ℕ)^2 - 9*16^2 = 3679^2 - (48)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3679 48 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (3680 : ℕ)^2 - 9*7^2 = 3680^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3680 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (3682 : ℕ)^2 - 9*3^2 = 3682^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3682 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨50, by norm_num, by norm_num,
      by rw [show (3683 : ℕ)^2 - 9*50^2 = 3683^2 - (150)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3683 150 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (3685 : ℕ)^2 - 9*4^2 = 3685^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3685 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (3688 : ℕ)^2 - 9*15^2 = 3688^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3688 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (3689 : ℕ)^2 - 9*4^2 = 3689^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3689 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨23, by norm_num, by norm_num,
      by rw [show (3692 : ℕ)^2 - 9*23^2 = 3692^2 - (69)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3692 69 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (3694 : ℕ)^2 - 9*1^2 = 3694^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3694 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (3695 : ℕ)^2 - 9*8^2 = 3695^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3695 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨3, by norm_num, by norm_num,
      by rw [show (3700 : ℕ)^2 - 9*3^2 = 3700^2 - (9)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3700 9 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (3703 : ℕ)^2 - 9*2^2 = 3703^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3703 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_3704 (k : ℕ) (hlo : 3704 ≤ k) (hhi : k ≤ 3753) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨49, by norm_num, by norm_num,
      by rw [show (3704 : ℕ)^2 - 9*49^2 = 3704^2 - (147)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3704 147 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (3706 : ℕ)^2 - 9*11^2 = 3706^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3706 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (3712 : ℕ)^2 - 9*5^2 = 3712^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3712 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨18, by norm_num, by norm_num,
      by rw [show (3713 : ℕ)^2 - 9*18^2 = 3713^2 - (54)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3713 54 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (3715 : ℕ)^2 - 9*6^2 = 3715^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3715 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (3716 : ℕ)^2 - 9*15^2 = 3716^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3716 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (3721 : ℕ)^2 - 9*4^2 = 3721^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3721 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (3722 : ℕ)^2 - 9*15^2 = 3722^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3722 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (3724 : ℕ)^2 - 9*5^2 = 3724^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3724 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨18, by norm_num, by norm_num,
      by rw [show (3725 : ℕ)^2 - 9*18^2 = 3725^2 - (54)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3725 54 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨17, by norm_num, by norm_num,
      by rw [show (3728 : ℕ)^2 - 9*17^2 = 3728^2 - (51)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3728 51 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (3734 : ℕ)^2 - 9*11^2 = 3734^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3734 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (3736 : ℕ)^2 - 9*1^2 = 3736^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3736 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨20, by norm_num, by norm_num,
      by rw [show (3737 : ℕ)^2 - 9*20^2 = 3737^2 - (60)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3737 60 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (3743 : ℕ)^2 - 9*8^2 = 3743^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3743 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (3748 : ℕ)^2 - 9*7^2 = 3748^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3748 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (3749 : ℕ)^2 - 9*10^2 = 3749^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3749 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨17, by norm_num, by norm_num,
      by rw [show (3752 : ℕ)^2 - 9*17^2 = 3752^2 - (51)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3752 51 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3

private theorem blk_3754 (k : ℕ) (hlo : 3754 ≤ k) (hhi : k ≤ 3803) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (3754 : ℕ)^2 - 9*5^2 = 3754^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3754 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨22, by norm_num, by norm_num,
      by rw [show (3757 : ℕ)^2 - 9*22^2 = 3757^2 - (66)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3757 66 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (3758 : ℕ)^2 - 9*13^2 = 3758^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3758 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (3764 : ℕ)^2 - 9*1^2 = 3764^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3764 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (3773 : ℕ)^2 - 9*2^2 = 3773^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3773 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨15, by norm_num, by norm_num,
      by rw [show (3778 : ℕ)^2 - 9*15^2 = 3778^2 - (45)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3778 45 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨31, by norm_num, by norm_num,
      by rw [show (3784 : ℕ)^2 - 9*31^2 = 3784^2 - (93)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3784 93 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (3785 : ℕ)^2 - 9*6^2 = 3785^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3785 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨20, by norm_num, by norm_num,
      by rw [show (3787 : ℕ)^2 - 9*20^2 = 3787^2 - (60)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3787 60 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (3791 : ℕ)^2 - 9*4^2 = 3791^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3791 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (3794 : ℕ)^2 - 9*9^2 = 3794^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3794 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨30, by norm_num, by norm_num,
      by rw [show (3799 : ℕ)^2 - 9*30^2 = 3799^2 - (90)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3799 90 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (3800 : ℕ)^2 - 9*1^2 = 3800^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3800 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨25, by norm_num, by norm_num,
      by rw [show (3802 : ℕ)^2 - 9*25^2 = 3802^2 - (75)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3802 75 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp

private theorem blk_3804 (k : ℕ) (hlo : 3804 ≤ k) (hhi : k ≤ 3853) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (3806 : ℕ)^2 - 9*9^2 = 3806^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3806 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (3808 : ℕ)^2 - 9*5^2 = 3808^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3808 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (3809 : ℕ)^2 - 9*4^2 = 3809^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3809 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (3811 : ℕ)^2 - 9*14^2 = 3811^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3811 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨25, by norm_num, by norm_num,
      by rw [show (3814 : ℕ)^2 - 9*25^2 = 3814^2 - (75)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3814 75 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (3815 : ℕ)^2 - 9*6^2 = 3815^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3815 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨30, by norm_num, by norm_num,
      by rw [show (3817 : ℕ)^2 - 9*30^2 = 3817^2 - (90)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3817 90 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (3818 : ℕ)^2 - 9*5^2 = 3818^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3818 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (3820 : ℕ)^2 - 9*9^2 = 3820^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3820 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (3824 : ℕ)^2 - 9*9^2 = 3824^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3824 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (3827 : ℕ)^2 - 9*2^2 = 3827^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3827 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨20, by norm_num, by norm_num,
      by rw [show (3829 : ℕ)^2 - 9*20^2 = 3829^2 - (60)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3829 60 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (3830 : ℕ)^2 - 9*11^2 = 3830^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3830 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨33, by norm_num, by norm_num,
      by rw [show (3832 : ℕ)^2 - 9*33^2 = 3832^2 - (99)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3832 99 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨4, by norm_num, by norm_num,
      by rw [show (3835 : ℕ)^2 - 9*4^2 = 3835^2 - (12)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3835 12 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (3839 : ℕ)^2 - 9*14^2 = 3839^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3839 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨16, by norm_num, by norm_num,
      by rw [show (3841 : ℕ)^2 - 9*16^2 = 3841^2 - (48)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3841 48 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨25, by norm_num, by norm_num,
      by rw [show (3844 : ℕ)^2 - 9*25^2 = 3844^2 - (75)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3844 75 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (3848 : ℕ)^2 - 9*5^2 = 3848^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3848 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (3850 : ℕ)^2 - 9*1^2 = 3850^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3850 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp

private theorem blk_3854 (k : ℕ) (hlo : 3854 ≤ k) (hhi : k ≤ 3903) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨19, by norm_num, by norm_num,
      by rw [show (3854 : ℕ)^2 - 9*19^2 = 3854^2 - (57)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3854 57 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (3856 : ℕ)^2 - 9*11^2 = 3856^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3856 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (3857 : ℕ)^2 - 9*2^2 = 3857^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3857 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨54, by norm_num, by norm_num,
      by rw [show (3859 : ℕ)^2 - 9*54^2 = 3859^2 - (162)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3859 162 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (3862 : ℕ)^2 - 9*5^2 = 3862^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3862 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (3866 : ℕ)^2 - 9*5^2 = 3866^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3866 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (3868 : ℕ)^2 - 9*7^2 = 3868^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3868 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨16, by norm_num, by norm_num,
      by rw [show (3869 : ℕ)^2 - 9*16^2 = 3869^2 - (48)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3869 48 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (3871 : ℕ)^2 - 9*6^2 = 3871^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3871 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨49, by norm_num, by norm_num,
      by rw [show (3874 : ℕ)^2 - 9*49^2 = 3874^2 - (147)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3874 147 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (3875 : ℕ)^2 - 9*14^2 = 3875^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3875 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (3883 : ℕ)^2 - 9*2^2 = 3883^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3883 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (3884 : ℕ)^2 - 9*11^2 = 3884^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3884 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (3886 : ℕ)^2 - 9*11^2 = 3886^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3886 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (3887 : ℕ)^2 - 9*8^2 = 3887^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3887 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (3890 : ℕ)^2 - 9*9^2 = 3890^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3890 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (3892 : ℕ)^2 - 9*5^2 = 3892^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3892 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (3893 : ℕ)^2 - 9*10^2 = 3893^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3893 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨16, by norm_num, by norm_num,
      by rw [show (3895 : ℕ)^2 - 9*16^2 = 3895^2 - (48)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3895 48 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (3899 : ℕ)^2 - 9*6^2 = 3899^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3899 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨64, by norm_num, by norm_num,
      by rw [show (3901 : ℕ)^2 - 9*64^2 = 3901^2 - (192)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3901 192 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨7, by norm_num, by norm_num,
      by rw [show (3902 : ℕ)^2 - 9*7^2 = 3902^2 - (21)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3902 21 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3

private theorem blk_3904 (k : ℕ) (hlo : 3904 ≤ k) (hhi : k ≤ 3953) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (3904 : ℕ)^2 - 9*5^2 = 3904^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3904 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨8, by norm_num, by norm_num,
      by rw [show (3905 : ℕ)^2 - 9*8^2 = 3905^2 - (24)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3905 24 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨35, by norm_num, by norm_num,
      by rw [show (3908 : ℕ)^2 - 9*35^2 = 3908^2 - (105)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3908 105 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (3914 : ℕ)^2 - 9*1^2 = 3914^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3914 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (3920 : ℕ)^2 - 9*1^2 = 3920^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3920 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (3925 : ℕ)^2 - 9*2^2 = 3925^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3925 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨1, by norm_num, by norm_num,
      by rw [show (3926 : ℕ)^2 - 9*1^2 = 3926^2 - (3)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3926 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨5, by norm_num, by norm_num,
      by rw [show (3932 : ℕ)^2 - 9*5^2 = 3932^2 - (15)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3932 15 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨29, by norm_num, by norm_num,
      by rw [show (3934 : ℕ)^2 - 9*29^2 = 3934^2 - (87)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3934 87 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (3937 : ℕ)^2 - 9*2^2 = 3937^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3937 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact ⟨21, by norm_num, by norm_num,
      by rw [show (3944 : ℕ)^2 - 9*21^2 = 3944^2 - (63)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3944 63 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨19, by norm_num, by norm_num,
      by rw [show (3946 : ℕ)^2 - 9*19^2 = 3946^2 - (57)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3946 57 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (3949 : ℕ)^2 - 9*6^2 = 3949^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3949 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (3950 : ℕ)^2 - 9*13^2 = 3950^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3950 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨12, by norm_num, by norm_num,
      by rw [show (3953 : ℕ)^2 - 9*12^2 = 3953^2 - (36)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3953 36 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_3954 (k : ℕ) (hlo : 3954 ≤ k) (hhi : k ≤ 4000) (hp : ¬ k.Prime) (h3 : ¬ 3 ∣ k) (hq : ¬ (2*k - 3).Prime) :
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2 := by
  interval_cases k
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (3956 : ℕ)^2 - 9*11^2 = 3956^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3956 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨23, by norm_num, by norm_num,
      by rw [show (3958 : ℕ)^2 - 9*23^2 = 3958^2 - (69)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3958 69 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (3959 : ℕ)^2 - 9*10^2 = 3959^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3959 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (3962 : ℕ)^2 - 9*13^2 = 3962^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3962 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨19, by norm_num, by norm_num,
      by rw [show (3964 : ℕ)^2 - 9*19^2 = 3964^2 - (57)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3964 57 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact ⟨14, by norm_num, by norm_num,
      by rw [show (3971 : ℕ)^2 - 9*14^2 = 3971^2 - (42)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3971 42 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (3973 : ℕ)^2 - 9*10^2 = 3973^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3973 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (3974 : ℕ)^2 - 9*9^2 = 3974^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3974 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨16, by norm_num, by norm_num,
      by rw [show (3979 : ℕ)^2 - 9*16^2 = 3979^2 - (48)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3979 48 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨11, by norm_num, by norm_num,
      by rw [show (3980 : ℕ)^2 - 9*11^2 = 3980^2 - (33)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3980 33 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨13, by norm_num, by norm_num,
      by rw [show (3982 : ℕ)^2 - 9*13^2 = 3982^2 - (39)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3982 39 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨6, by norm_num, by norm_num,
      by rw [show (3985 : ℕ)^2 - 9*6^2 = 3985^2 - (18)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3985 18 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨21, by norm_num, by norm_num,
      by rw [show (3986 : ℕ)^2 - 9*21^2 = 3986^2 - (63)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3986 63 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨23, by norm_num, by norm_num,
      by rw [show (3988 : ℕ)^2 - 9*23^2 = 3988^2 - (69)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3988 69 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hp
  · exact absurd (by norm_num) h3
  · exact ⟨20, by norm_num, by norm_num,
      by rw [show (3991 : ℕ)^2 - 9*20^2 = 3991^2 - (60)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3991 60 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨27, by norm_num, by norm_num,
      by rw [show (3992 : ℕ)^2 - 9*27^2 = 3992^2 - (81)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3992 81 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨9, by norm_num, by norm_num,
      by rw [show (3994 : ℕ)^2 - 9*9^2 = 3994^2 - (27)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3994 27 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨2, by norm_num, by norm_num,
      by rw [show (3995 : ℕ)^2 - 9*2^2 = 3995^2 - (6)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3995 6 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact ⟨10, by norm_num, by norm_num,
      by rw [show (3997 : ℕ)^2 - 9*10^2 = 3997^2 - (30)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 3997 30 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) hq
  · exact absurd (by norm_num) h3
  · exact ⟨19, by norm_num, by norm_num,
      by rw [show (4000 : ℕ)^2 - 9*19^2 = 4000^2 - (57)^2 by norm_num]
         exact (OMA.R_oeis_a104772_R2.displacement_iff 4000 57 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

/-- The finite range `4 ≤ k ≤ 4000` (proved below as `H1_holds`). -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 4000 → ¬ k.Prime → ¬ 3 ∣ k → ¬ (2*k - 3).Prime →
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2

/-- The open range `k > 4000`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4000 < k → ¬ k.Prime → ¬ 3 ∣ k → ¬ (2*k - 3).Prime →
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2

theorem H1_holds : H1 := by
  intro k hk hle hp h3 hq
  rcases Nat.lt_or_ge k 54 with g53 | g53
  · exact blk_4 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 104 with g103 | g103
  · exact blk_54 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 154 with g153 | g153
  · exact blk_104 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 204 with g203 | g203
  · exact blk_154 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 254 with g253 | g253
  · exact blk_204 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 304 with g303 | g303
  · exact blk_254 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 354 with g353 | g353
  · exact blk_304 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 404 with g403 | g403
  · exact blk_354 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 454 with g453 | g453
  · exact blk_404 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 504 with g503 | g503
  · exact blk_454 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 554 with g553 | g553
  · exact blk_504 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 604 with g603 | g603
  · exact blk_554 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 654 with g653 | g653
  · exact blk_604 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 704 with g703 | g703
  · exact blk_654 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 754 with g753 | g753
  · exact blk_704 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 804 with g803 | g803
  · exact blk_754 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 854 with g853 | g853
  · exact blk_804 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 904 with g903 | g903
  · exact blk_854 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 954 with g953 | g953
  · exact blk_904 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 1004 with g1003 | g1003
  · exact blk_954 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 1054 with g1053 | g1053
  · exact blk_1004 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 1104 with g1103 | g1103
  · exact blk_1054 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 1154 with g1153 | g1153
  · exact blk_1104 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 1204 with g1203 | g1203
  · exact blk_1154 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 1254 with g1253 | g1253
  · exact blk_1204 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 1304 with g1303 | g1303
  · exact blk_1254 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 1354 with g1353 | g1353
  · exact blk_1304 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 1404 with g1403 | g1403
  · exact blk_1354 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 1454 with g1453 | g1453
  · exact blk_1404 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 1504 with g1503 | g1503
  · exact blk_1454 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 1554 with g1553 | g1553
  · exact blk_1504 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 1604 with g1603 | g1603
  · exact blk_1554 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 1654 with g1653 | g1653
  · exact blk_1604 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 1704 with g1703 | g1703
  · exact blk_1654 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 1754 with g1753 | g1753
  · exact blk_1704 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 1804 with g1803 | g1803
  · exact blk_1754 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 1854 with g1853 | g1853
  · exact blk_1804 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 1904 with g1903 | g1903
  · exact blk_1854 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 1954 with g1953 | g1953
  · exact blk_1904 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 2004 with g2003 | g2003
  · exact blk_1954 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 2054 with g2053 | g2053
  · exact blk_2004 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 2104 with g2103 | g2103
  · exact blk_2054 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 2154 with g2153 | g2153
  · exact blk_2104 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 2204 with g2203 | g2203
  · exact blk_2154 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 2254 with g2253 | g2253
  · exact blk_2204 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 2304 with g2303 | g2303
  · exact blk_2254 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 2354 with g2353 | g2353
  · exact blk_2304 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 2404 with g2403 | g2403
  · exact blk_2354 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 2454 with g2453 | g2453
  · exact blk_2404 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 2504 with g2503 | g2503
  · exact blk_2454 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 2554 with g2553 | g2553
  · exact blk_2504 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 2604 with g2603 | g2603
  · exact blk_2554 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 2654 with g2653 | g2653
  · exact blk_2604 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 2704 with g2703 | g2703
  · exact blk_2654 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 2754 with g2753 | g2753
  · exact blk_2704 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 2804 with g2803 | g2803
  · exact blk_2754 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 2854 with g2853 | g2853
  · exact blk_2804 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 2904 with g2903 | g2903
  · exact blk_2854 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 2954 with g2953 | g2953
  · exact blk_2904 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 3004 with g3003 | g3003
  · exact blk_2954 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 3054 with g3053 | g3053
  · exact blk_3004 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 3104 with g3103 | g3103
  · exact blk_3054 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 3154 with g3153 | g3153
  · exact blk_3104 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 3204 with g3203 | g3203
  · exact blk_3154 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 3254 with g3253 | g3253
  · exact blk_3204 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 3304 with g3303 | g3303
  · exact blk_3254 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 3354 with g3353 | g3353
  · exact blk_3304 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 3404 with g3403 | g3403
  · exact blk_3354 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 3454 with g3453 | g3453
  · exact blk_3404 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 3504 with g3503 | g3503
  · exact blk_3454 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 3554 with g3553 | g3553
  · exact blk_3504 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 3604 with g3603 | g3603
  · exact blk_3554 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 3654 with g3653 | g3653
  · exact blk_3604 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 3704 with g3703 | g3703
  · exact blk_3654 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 3754 with g3753 | g3753
  · exact blk_3704 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 3804 with g3803 | g3803
  · exact blk_3754 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 3854 with g3853 | g3853
  · exact blk_3804 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 3904 with g3903 | g3903
  · exact blk_3854 k (by omega) (by omega) hp h3 hq
  rcases Nat.lt_or_ge k 3954 with g3953 | g3953
  · exact blk_3904 k (by omega) (by omega) hp h3 hq
  exact blk_3954 k (by omega) (by omega) hp h3 hq

theorem main : H1 → H2 → OMA.R_oeis_a104772_R2.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 4000
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_oeis_a104772_R2_H2_R1
