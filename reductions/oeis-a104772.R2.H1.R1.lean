import OMAReductions.R_oeis_a104772_R2
import Mathlib

/-!
Threshold split of `oeis-a104772.R2.H1` at `k = 5000`.

`H1` is the finite range `4 ≤ k ≤ 5000`, proved below as `H1_holds`: for every qualifying `k` an
explicit displacement makes both `k - d` and `k + d` prime, which gives the bound through
`displacement_iff`; every other `k` contradicts a hypothesis. `H2` is the open range `k > 5000`.
-/

namespace OMA.R_oeis_a104772_R2_H1_R1

open OMA.S_oeis_a104772 ArithmeticFunction

private theorem blk_4 (k : ℕ) (hlo : 4 ≤ k) (hhi : k ≤ 53) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 6 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 9 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 12 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 15 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 18 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 21 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 24 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 27 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 30 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 33 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 36 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 39 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 42 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 45 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 48 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 51 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)

private theorem blk_54 (k : ℕ) (hlo : 54 ≤ k) (hhi : k ≤ 103) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 54 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 57 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 60 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 63 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 66 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 69 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 72 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 75 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 78 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 81 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 84 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 87 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 90 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 93 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 96 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 99 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 102 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)

private theorem blk_104 (k : ℕ) (hlo : 104 ≤ k) (hhi : k ≤ 153) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 105 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 108 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 111 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 114 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 117 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 120 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 123 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 126 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 129 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 132 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 135 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 138 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 141 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 144 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 147 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 150 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 153 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_154 (k : ℕ) (hlo : 154 ≤ k) (hhi : k ≤ 203) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 156 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 159 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 162 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 165 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 168 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 171 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 174 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 177 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 180 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 183 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 186 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 189 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 192 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 195 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 198 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 201 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)

private theorem blk_204 (k : ℕ) (hlo : 204 ≤ k) (hhi : k ≤ 253) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 204 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 207 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 210 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 213 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 216 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 219 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 222 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 225 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 228 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 231 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 234 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 237 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 240 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 243 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 246 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 249 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 252 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)

private theorem blk_254 (k : ℕ) (hlo : 254 ≤ k) (hhi : k ≤ 303) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 255 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 258 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 261 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 264 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 267 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 270 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 273 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 276 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 279 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 282 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 285 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 288 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 291 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 294 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 297 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 300 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 303 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_304 (k : ℕ) (hlo : 304 ≤ k) (hhi : k ≤ 353) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 306 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 309 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 312 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 315 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨35, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 318 35 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 321 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 324 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 327 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 330 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 333 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨23, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 336 23 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 339 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 342 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 345 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 348 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 351 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)

private theorem blk_354 (k : ℕ) (hlo : 354 ≤ k) (hhi : k ≤ 403) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 354 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 357 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 360 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 363 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 366 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 369 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 372 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 375 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 378 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 381 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 384 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 387 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 390 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 393 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 396 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 399 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 402 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)

private theorem blk_404 (k : ℕ) (hlo : 404 ≤ k) (hhi : k ≤ 453) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 405 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 408 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 411 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 414 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 417 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 420 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 423 26 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 426 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 429 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 432 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 435 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 438 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 441 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 444 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 447 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 450 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 453 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_454 (k : ℕ) (hlo : 454 ≤ k) (hhi : k ≤ 503) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 456 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 459 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 462 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 465 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 468 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 471 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 474 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 477 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 480 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 483 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨23, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 486 23 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 489 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨29, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 492 29 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 495 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 498 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 501 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)

private theorem blk_504 (k : ℕ) (hlo : 504 ≤ k) (hhi : k ≤ 553) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 504 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 507 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 510 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 513 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 516 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 519 28 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 522 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 525 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 528 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 531 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 534 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 537 34 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 540 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 543 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨23, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 546 23 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 549 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 552 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)

private theorem blk_554 (k : ℕ) (hlo : 554 ≤ k) (hhi : k ≤ 603) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 555 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 558 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 561 38 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 564 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 567 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 570 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 573 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨55, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 576 55 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 579 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 582 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 585 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 588 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 591 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 594 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 597 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 600 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 603 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_604 (k : ℕ) (hlo : 604 ≤ k) (hhi : k ≤ 653) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 606 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 609 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 612 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 615 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 618 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 621 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 624 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 627 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 630 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 633 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 636 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 639 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 642 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 645 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 648 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 651 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)

private theorem blk_654 (k : ℕ) (hlo : 654 ≤ k) (hhi : k ≤ 703) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 654 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 657 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 660 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 663 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 666 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 669 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 672 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 675 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 678 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 681 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 684 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 687 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨29, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 690 29 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 693 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 696 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 699 40 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 702 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)

private theorem blk_704 (k : ℕ) (hlo : 704 ≤ k) (hhi : k ≤ 753) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 705 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 708 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 711 28 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 714 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 717 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 720 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 723 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 726 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 729 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨41, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 732 41 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 735 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 738 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 741 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 744 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 747 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 750 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 753 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_754 (k : ℕ) (hlo : 754 ≤ k) (hhi : k ≤ 803) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 756 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 759 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 762 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 765 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨29, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 768 29 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 771 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 774 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 777 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 780 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 783 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 786 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 789 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 792 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 795 26 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 798 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 801 28 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)

private theorem blk_804 (k : ℕ) (hlo : 804 ≤ k) (hhi : k ≤ 853) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 804 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 807 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 810 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 813 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 816 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 819 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 822 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 825 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 828 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 831 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 834 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 837 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 840 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 843 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 846 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 849 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 852 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)

private theorem blk_854 (k : ℕ) (hlo : 854 ≤ k) (hhi : k ≤ 903) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 855 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 858 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 861 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨43, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 864 43 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 867 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 870 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 873 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨53, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 876 53 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 879 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 882 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 885 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨31, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 888 31 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 891 28 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 894 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 897 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 900 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 903 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_904 (k : ℕ) (hlo : 904 ≤ k) (hhi : k ≤ 953) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨23, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 906 23 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 909 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 912 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 915 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 918 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨62, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 921 62 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 924 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 927 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 930 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 933 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 936 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 939 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 942 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 945 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 948 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 951 32 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)

private theorem blk_954 (k : ℕ) (hlo : 954 ≤ k) (hhi : k ≤ 1003) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 954 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 957 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 960 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 963 34 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 966 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 969 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 972 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 975 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨31, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 978 31 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 981 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 984 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 987 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 990 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 993 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 996 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 999 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1002 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)

private theorem blk_1004 (k : ℕ) (hlo : 1004 ≤ k) (hhi : k ≤ 1053) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1005 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1008 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1011 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1014 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1017 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1020 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1023 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1026 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1029 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1032 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1035 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1038 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1041 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1044 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1047 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1050 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1053 34 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_1054 (k : ℕ) (hlo : 1054 ≤ k) (hhi : k ≤ 1103) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1056 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1059 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1062 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1065 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1068 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1071 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1074 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1077 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1080 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1083 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1086 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1089 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1092 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1095 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1098 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1101 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)

private theorem blk_1104 (k : ℕ) (hlo : 1104 ≤ k) (hhi : k ≤ 1153) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1104 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1107 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1110 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1113 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1116 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1119 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨29, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1122 29 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1125 28 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1128 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1131 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1134 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1137 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1140 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1143 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1146 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1149 32 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1152 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)

private theorem blk_1154 (k : ℕ) (hlo : 1154 ≤ k) (hhi : k ≤ 1203) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1155 26 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1158 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1161 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨67, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1164 67 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1167 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1170 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1173 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1176 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1179 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1182 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1185 32 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1188 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1191 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1194 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1197 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1200 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1203 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_1204 (k : ℕ) (hlo : 1204 ≤ k) (hhi : k ≤ 1253) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1206 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1209 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1212 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1215 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1218 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1221 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1224 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1227 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1230 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1233 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1236 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1239 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨41, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1242 41 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1245 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1248 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1251 28 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)

private theorem blk_1254 (k : ℕ) (hlo : 1254 ≤ k) (hhi : k ≤ 1303) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1254 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1257 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨23, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1260 23 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1263 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1266 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1269 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨35, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1272 35 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1275 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1278 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1281 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1284 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1287 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1290 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1293 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1296 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1299 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1302 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)

private theorem blk_1304 (k : ℕ) (hlo : 1304 ≤ k) (hhi : k ≤ 1353) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1305 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1308 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1311 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1314 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1317 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1320 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1323 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨35, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1326 35 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1329 32 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨29, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1332 29 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1335 32 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨35, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1338 35 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1341 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1344 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1347 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨23, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1350 23 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨46, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1353 46 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_1354 (k : ℕ) (hlo : 1354 ≤ k) (hhi : k ≤ 1403) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨53, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1356 53 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1359 40 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨61, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1362 61 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨44, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1365 44 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨41, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1368 41 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1371 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1374 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1377 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1380 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1383 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1386 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨62, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1389 62 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨31, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1392 31 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1395 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1398 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1401 28 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)

private theorem blk_1404 (k : ℕ) (hlo : 1404 ≤ k) (hhi : k ≤ 1453) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1404 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1407 26 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨29, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1410 29 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1413 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1416 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1419 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨49, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1422 49 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1425 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1428 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1431 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1434 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1437 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1440 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1443 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1446 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1449 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1452 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)

private theorem blk_1454 (k : ℕ) (hlo : 1454 ≤ k) (hhi : k ≤ 1503) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1455 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1458 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1461 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1464 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1467 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1470 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1473 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1476 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1479 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1482 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1485 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1488 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1491 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1494 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1497 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1500 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1503 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_1504 (k : ℕ) (hlo : 1504 ≤ k) (hhi : k ≤ 1553) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1506 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1509 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1512 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1515 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1518 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1521 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1524 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1527 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1530 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1533 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1536 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1539 28 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1542 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1545 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1548 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1551 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)

private theorem blk_1554 (k : ℕ) (hlo : 1554 ≤ k) (hhi : k ≤ 1603) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1554 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1557 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1560 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1563 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1566 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1569 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨29, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1572 29 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1575 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1578 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1581 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1584 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1587 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1590 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1593 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1596 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1599 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1602 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)

private theorem blk_1604 (k : ℕ) (hlo : 1604 ≤ k) (hhi : k ≤ 1653) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1605 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1608 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1611 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1614 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1617 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1620 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1623 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨43, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1626 43 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1629 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1632 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1635 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1638 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1641 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨23, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1644 23 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1647 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1650 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1653 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_1654 (k : ℕ) (hlo : 1654 ≤ k) (hhi : k ≤ 1703) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨37, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1656 37 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1659 38 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1662 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1665 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1668 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨50, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1671 50 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨47, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1674 47 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1677 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1680 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1683 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨23, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1686 23 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1689 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨29, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1692 29 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1695 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1698 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1701 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)

private theorem blk_1704 (k : ℕ) (hlo : 1704 ≤ k) (hhi : k ≤ 1753) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1704 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1707 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1710 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1713 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1716 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1719 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1722 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1725 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1728 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1731 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1734 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1737 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1740 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1743 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1746 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1749 28 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨31, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1752 31 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)

private theorem blk_1754 (k : ℕ) (hlo : 1754 ≤ k) (hhi : k ≤ 1803) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1755 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1758 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1761 28 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨23, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1764 23 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1767 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1770 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1773 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨35, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1776 35 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1779 32 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1782 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1785 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1788 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1791 32 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1794 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1797 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1800 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1803 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_1804 (k : ℕ) (hlo : 1804 ≤ k) (hhi : k ≤ 1853) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1806 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1809 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1812 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1815 32 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨29, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1818 29 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1821 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨23, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1824 23 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1827 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨41, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1830 41 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨44, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1833 44 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1836 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1839 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1842 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1845 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1848 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1851 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)

private theorem blk_1854 (k : ℕ) (hlo : 1854 ≤ k) (hhi : k ≤ 1903) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1854 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1857 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1860 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1863 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1866 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1869 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1872 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1875 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1878 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1881 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1884 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1887 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1890 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1893 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1896 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1899 32 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨29, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1902 29 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)

private theorem blk_1904 (k : ℕ) (hlo : 1904 ≤ k) (hhi : k ≤ 1953) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1905 26 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨41, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1908 41 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1911 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨35, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1914 35 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1917 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1920 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1923 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1926 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1929 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1932 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨58, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1935 58 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨49, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1938 49 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1941 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨43, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1944 43 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1947 40 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1950 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1953 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_1954 (k : ℕ) (hlo : 1954 ≤ k) (hhi : k ≤ 2003) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨23, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1956 23 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1959 28 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1962 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1965 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1968 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1971 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨23, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1974 23 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1977 26 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1980 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1983 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1986 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1989 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1992 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1995 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 1998 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2001 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)

private theorem blk_2004 (k : ℕ) (hlo : 2004 ≤ k) (hhi : k ≤ 2053) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2004 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2007 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2010 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2013 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2016 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2019 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2022 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2025 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2028 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2031 32 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2034 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2037 26 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2040 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2043 26 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2046 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2049 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨35, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2052 35 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)

private theorem blk_2054 (k : ℕ) (hlo : 2054 ≤ k) (hhi : k ≤ 2103) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2055 26 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2058 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2061 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2064 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2067 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2070 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2073 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2076 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2079 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2082 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2085 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2088 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2091 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2094 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2097 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2100 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2103 34 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_2104 (k : ℕ) (hlo : 2104 ≤ k) (hhi : k ≤ 2153) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2106 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2109 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2112 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2115 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2118 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2121 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2124 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2127 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2130 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2133 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2136 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2139 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2142 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2145 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2148 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2151 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)

private theorem blk_2154 (k : ℕ) (hlo : 2154 ≤ k) (hhi : k ≤ 2203) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2154 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2157 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2160 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨50, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2163 50 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2166 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2169 38 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨31, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2172 31 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2175 32 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2178 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2181 40 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨23, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2184 23 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2187 26 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨47, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2190 47 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2193 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2196 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2199 38 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨41, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2202 41 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)

private theorem blk_2204 (k : ℕ) (hlo : 2204 ≤ k) (hhi : k ≤ 2253) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2205 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2208 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2211 32 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2214 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2217 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2220 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2223 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2226 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2229 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2232 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2235 32 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2238 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2241 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2244 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2247 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨37, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2250 37 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2253 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_2254 (k : ℕ) (hlo : 2254 ≤ k) (hhi : k ≤ 2303) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2256 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2259 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2262 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2265 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2268 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2271 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2274 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2277 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2280 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2283 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨47, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2286 47 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2289 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2292 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2295 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2298 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2301 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)

private theorem blk_2304 (k : ℕ) (hlo : 2304 ≤ k) (hhi : k ≤ 2353) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2304 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2307 26 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2310 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2313 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨23, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2316 23 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2319 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2322 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2325 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2328 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2331 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨23, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2334 23 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2337 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2340 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2343 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2346 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2349 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2352 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)

private theorem blk_2354 (k : ℕ) (hlo : 2354 ≤ k) (hhi : k ≤ 2403) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2355 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2358 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2361 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2364 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2367 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2370 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2373 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2376 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2379 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2382 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2385 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2388 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2391 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2394 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2397 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2400 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2403 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_2404 (k : ℕ) (hlo : 2404 ≤ k) (hhi : k ≤ 2453) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2406 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2409 28 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨29, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2412 29 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2415 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2418 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2421 38 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2424 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2427 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2430 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2433 34 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨37, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2436 37 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2439 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2442 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2445 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2448 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨52, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2451 52 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)

private theorem blk_2454 (k : ℕ) (hlo : 2454 ≤ k) (hhi : k ≤ 2503) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2454 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2457 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2460 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2463 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2466 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨52, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2469 52 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2472 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2475 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨61, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2478 61 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2481 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨37, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2484 37 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨64, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2487 64 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2490 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨46, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2493 46 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨55, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2496 55 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2499 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨29, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2502 29 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)

private theorem blk_2504 (k : ℕ) (hlo : 2504 ≤ k) (hhi : k ≤ 2553) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2505 38 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨31, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2508 31 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2511 38 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨37, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2514 37 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2517 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨73, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2520 73 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2523 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2526 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨62, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2529 62 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2532 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2535 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨71, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2538 71 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2541 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2544 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2547 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2550 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2553 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_2554 (k : ℕ) (hlo : 2554 ≤ k) (hhi : k ≤ 2603) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨35, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2556 35 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2559 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨31, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2562 31 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2565 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2568 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2571 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2574 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨56, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2577 56 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨29, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2580 29 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2583 26 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2586 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2589 32 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2592 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2595 38 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2598 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2601 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)

private theorem blk_2604 (k : ℕ) (hlo : 2604 ≤ k) (hhi : k ≤ 2653) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2604 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2607 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨53, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2610 53 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2613 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨67, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2616 67 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2619 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨65, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2622 65 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2625 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2628 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2631 40 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2634 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2637 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2640 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2643 34 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2646 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2649 28 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2652 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)

private theorem blk_2654 (k : ℕ) (hlo : 2654 ≤ k) (hhi : k ≤ 2703) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2655 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2658 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2661 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2664 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2667 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2670 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2673 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2676 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2679 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2682 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2685 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2688 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2691 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2694 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2697 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2700 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2703 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_2704 (k : ℕ) (hlo : 2704 ≤ k) (hhi : k ≤ 2753) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2706 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2709 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2712 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2715 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2718 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2721 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2724 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2727 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2730 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2733 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2736 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2739 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2742 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2745 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2748 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2751 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)

private theorem blk_2754 (k : ℕ) (hlo : 2754 ≤ k) (hhi : k ≤ 2803) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2754 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨44, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2757 44 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2760 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2763 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2766 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2769 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2772 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2775 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2778 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨52, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2781 52 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2784 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2787 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2790 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2793 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2796 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2799 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2802 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)

private theorem blk_2804 (k : ℕ) (hlo : 2804 ≤ k) (hhi : k ≤ 2853) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2805 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2808 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2811 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨23, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2814 23 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2817 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2820 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2823 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2826 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2829 28 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨29, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2832 29 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2835 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2838 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2841 38 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2844 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2847 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2850 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2853 34 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_2854 (k : ℕ) (hlo : 2854 ≤ k) (hhi : k ≤ 2903) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2856 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2859 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2862 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2865 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2868 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2871 38 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2874 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2877 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨23, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2880 23 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2883 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨53, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2886 53 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2889 28 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2892 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2895 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2898 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨68, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2901 68 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)

private theorem blk_2904 (k : ℕ) (hlo : 2904 ≤ k) (hhi : k ≤ 2953) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact ⟨53, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2904 53 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2907 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2910 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2913 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨37, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2916 37 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨82, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2919 82 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2922 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2925 28 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2928 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2931 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨37, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2934 37 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2937 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2940 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2943 26 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2946 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2949 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨49, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2952 49 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)

private theorem blk_2954 (k : ℕ) (hlo : 2954 ≤ k) (hhi : k ≤ 3003) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2955 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2958 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2961 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2964 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2967 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2970 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨46, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2973 46 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨23, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2976 23 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2979 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2982 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2985 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨31, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2988 31 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2991 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2994 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 2997 26 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3000 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3003 34 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_3004 (k : ℕ) (hlo : 3004 ≤ k) (hhi : k ≤ 3053) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3006 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3009 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3012 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3015 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3018 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3021 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3024 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨56, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3027 56 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3030 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3033 34 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3036 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3039 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3042 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3045 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨121, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3048 121 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3051 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)

private theorem blk_3054 (k : ℕ) (hlo : 3054 ≤ k) (hhi : k ≤ 3103) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3054 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨130, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3057 130 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3060 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3063 26 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3066 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3069 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3072 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3075 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3078 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3081 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3084 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨50, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3087 50 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨29, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3090 29 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3093 26 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3096 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3099 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3102 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)

private theorem blk_3104 (k : ℕ) (hlo : 3104 ≤ k) (hhi : k ≤ 3153) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3105 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨29, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3108 29 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨70, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3111 70 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3114 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨50, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3117 50 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3120 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3123 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨37, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3126 37 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3129 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨49, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3132 49 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨46, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3135 46 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨29, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3138 29 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3141 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨23, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3144 23 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨106, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3147 106 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3150 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3153 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_3154 (k : ℕ) (hlo : 3154 ≤ k) (hhi : k ≤ 3203) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨35, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3156 35 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3159 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3162 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3165 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3168 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨50, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3171 50 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3174 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3177 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3180 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3183 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3186 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3189 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3192 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3195 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3198 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3201 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)

private theorem blk_3204 (k : ℕ) (hlo : 3204 ≤ k) (hhi : k ≤ 3253) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3204 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨44, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3207 44 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3210 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3213 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3216 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3219 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨31, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3222 31 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3225 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3228 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3231 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3234 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3237 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3240 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3243 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3246 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨58, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3249 58 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3252 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)

private theorem blk_3254 (k : ℕ) (hlo : 3254 ≤ k) (hhi : k ≤ 3303) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3255 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3258 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3261 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3264 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨46, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3267 46 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨49, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3270 49 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨56, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3273 56 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨23, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3276 23 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3279 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3282 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3285 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨31, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3288 31 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3291 32 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨35, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3294 35 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3297 26 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3300 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3303 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_3304 (k : ℕ) (hlo : 3304 ≤ k) (hhi : k ≤ 3353) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3306 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3309 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3312 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3315 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3318 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3321 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3324 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3327 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3330 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3333 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3336 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3339 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3342 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3345 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3348 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3351 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)

private theorem blk_3354 (k : ℕ) (hlo : 3354 ≤ k) (hhi : k ≤ 3403) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3354 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3357 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3360 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨44, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3363 44 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3366 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3369 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3372 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3375 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨35, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3378 35 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3381 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨23, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3384 23 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3387 26 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3390 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3393 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨37, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3396 37 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3399 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3402 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)

private theorem blk_3404 (k : ℕ) (hlo : 3404 ≤ k) (hhi : k ≤ 3453) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact ⟨44, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3405 44 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨49, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3408 49 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3411 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨43, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3414 43 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨44, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3417 44 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3420 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3423 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨35, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3426 35 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3429 38 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3432 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3435 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3438 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3441 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨55, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3444 55 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3447 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3450 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3453 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_3454 (k : ℕ) (hlo : 3454 ≤ k) (hhi : k ≤ 3503) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3456 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3459 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3462 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3465 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3468 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨58, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3471 58 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3474 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3477 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3480 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3483 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3486 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3489 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3492 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3495 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨29, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3498 29 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3501 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)

private theorem blk_3504 (k : ℕ) (hlo : 3504 ≤ k) (hhi : k ≤ 3553) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3504 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3507 40 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3510 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3513 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3516 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3519 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3522 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3525 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3528 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3531 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3534 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3537 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3540 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3543 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3546 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3549 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3552 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)

private theorem blk_3554 (k : ℕ) (hlo : 3554 ≤ k) (hhi : k ≤ 3603) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3555 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3558 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3561 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3564 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3567 26 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3570 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3573 34 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3576 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3579 38 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3582 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3585 28 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3588 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3591 32 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3594 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3597 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3600 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3603 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_3604 (k : ℕ) (hlo : 3604 ≤ k) (hhi : k ≤ 3653) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3606 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3609 28 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3612 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3615 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3618 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3621 38 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3624 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3627 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3630 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3633 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨23, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3636 23 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3639 32 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨29, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3642 29 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3645 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3648 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3651 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)

private theorem blk_3654 (k : ℕ) (hlo : 3654 ≤ k) (hhi : k ≤ 3703) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3654 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3657 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3660 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨46, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3663 46 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3666 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3669 32 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3672 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3675 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3678 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3681 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3684 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3687 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3690 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3693 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3696 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3699 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3702 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)

private theorem blk_3704 (k : ℕ) (hlo : 3704 ≤ k) (hhi : k ≤ 3753) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3705 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3708 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨68, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3711 68 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3714 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3717 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3720 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3723 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3726 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3729 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨35, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3732 35 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3735 26 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨29, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3738 29 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨82, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3741 82 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3744 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3747 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3750 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3753 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_3754 (k : ℕ) (hlo : 3754 ≤ k) (hhi : k ≤ 3803) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨23, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3756 23 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3759 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨35, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3762 35 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3765 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3768 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3771 32 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3774 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3777 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3780 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3783 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3786 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨62, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3789 62 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨31, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3792 31 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3795 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3798 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3801 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)

private theorem blk_3804 (k : ℕ) (hlo : 3804 ≤ k) (hhi : k ≤ 3853) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact ⟨43, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3804 43 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3807 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3810 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3813 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨37, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3816 37 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨58, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3819 58 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3822 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3825 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3828 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨92, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3831 92 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3834 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3837 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3840 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3843 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨43, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3846 43 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3849 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3852 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)

private theorem blk_3854 (k : ℕ) (hlo : 3854 ≤ k) (hhi : k ≤ 3903) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3855 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3858 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3861 28 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3864 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3867 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3870 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨50, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3873 50 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3876 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3879 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨29, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3882 29 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3885 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨35, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3888 35 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3891 28 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3894 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3897 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3900 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3903 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_3904 (k : ℕ) (hlo : 3904 ≤ k) (hhi : k ≤ 3953) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3906 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3909 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3912 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3915 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3918 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3921 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3924 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3927 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3930 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3933 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3936 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3939 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3942 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3945 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3948 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨62, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3951 62 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)

private theorem blk_3954 (k : ℕ) (hlo : 3954 ≤ k) (hhi : k ≤ 4003) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact ⟨35, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3954 35 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3957 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨29, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3960 29 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3963 40 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨23, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3966 23 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3969 38 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨29, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3972 29 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3975 28 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3978 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3981 38 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3984 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3987 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨23, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3990 23 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3993 26 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3996 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨52, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 3999 52 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4002 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)

private theorem blk_4004 (k : ℕ) (hlo : 4004 ≤ k) (hhi : k ≤ 4053) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4005 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4008 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4011 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4014 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4017 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4020 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4023 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨23, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4026 23 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4029 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4032 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4035 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4038 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4041 38 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨55, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4044 55 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4047 26 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4050 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4053 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_4054 (k : ℕ) (hlo : 4054 ≤ k) (hhi : k ≤ 4103) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨35, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4056 35 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4059 32 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4062 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4065 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4068 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4071 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4074 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨50, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4077 50 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨31, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4080 31 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4083 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4086 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4089 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4092 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4095 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨41, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4098 41 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4101 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)

private theorem blk_4104 (k : ℕ) (hlo : 4104 ≤ k) (hhi : k ≤ 4153) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4104 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨50, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4107 50 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4110 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4113 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4116 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4119 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4122 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4125 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4128 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4131 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4134 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨64, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4137 64 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4140 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4143 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4146 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4149 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4152 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)

private theorem blk_4154 (k : ℕ) (hlo : 4154 ≤ k) (hhi : k ≤ 4203) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4155 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4158 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨50, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4161 50 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨37, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4164 37 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4167 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨31, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4170 31 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨44, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4173 44 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨43, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4176 43 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4179 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨29, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4182 29 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4185 26 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨29, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4188 29 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4191 38 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4194 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4197 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨41, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4200 41 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4203 26 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_4204 (k : ℕ) (hlo : 4204 ≤ k) (hhi : k ≤ 4253) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4206 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4209 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4212 59 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4215 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4218 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4221 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4224 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4227 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4230 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨56, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4233 56 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4236 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4239 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4242 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4245 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4248 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4251 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)

private theorem blk_4254 (k : ℕ) (hlo : 4254 ≤ k) (hhi : k ≤ 4303) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact ⟨35, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4254 35 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4257 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4260 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4263 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4266 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4269 28 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4272 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4275 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4278 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4281 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4284 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨70, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4287 70 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4290 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4293 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨43, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4296 43 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4299 28 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨61, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4302 61 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)

private theorem blk_4304 (k : ℕ) (hlo : 4304 ≤ k) (hhi : k ≤ 4353) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4305 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4308 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4311 28 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4314 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4317 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨37, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4320 37 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4323 26 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨37, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4326 37 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨68, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4329 68 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4332 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4335 38 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4338 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨68, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4341 68 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4344 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4347 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4350 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4353 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_4354 (k : ℕ) (hlo : 4354 ≤ k) (hhi : k ≤ 4403) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4356 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4359 32 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨35, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4362 35 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4365 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4368 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨110, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4371 110 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4374 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4377 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4380 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4383 26 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨23, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4386 23 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4389 32 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨29, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4392 29 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨46, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4395 46 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4398 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨62, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4401 62 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)

private theorem blk_4404 (k : ℕ) (hlo : 4404 ≤ k) (hhi : k ≤ 4453) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact ⟨47, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4404 47 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4407 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4410 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨50, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4413 50 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4416 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4419 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4422 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4425 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4428 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4431 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4434 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4437 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4440 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4443 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4446 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4449 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4452 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)

private theorem blk_4454 (k : ℕ) (hlo : 4454 ≤ k) (hhi : k ≤ 4503) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4455 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨35, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4458 35 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4461 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4464 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4467 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4470 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4473 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨85, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4476 85 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4479 28 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4482 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4485 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4488 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4491 28 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4494 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4497 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4500 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4503 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_4504 (k : ℕ) (hlo : 4504 ≤ k) (hhi : k ≤ 4553) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4506 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨52, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4509 52 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4512 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4515 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4518 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4521 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨43, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4524 43 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4527 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4530 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4533 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4536 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4539 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4542 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4545 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4548 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4551 32 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)

private theorem blk_4554 (k : ℕ) (hlo : 4554 ≤ k) (hhi : k ≤ 4603) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4554 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4557 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨37, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4560 37 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4563 40 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4566 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4569 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4572 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4575 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4578 59 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨58, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4581 58 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨37, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4584 37 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4587 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4590 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4593 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨47, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4596 47 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4599 38 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4602 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)

private theorem blk_4604 (k : ℕ) (hlo : 4604 ≤ k) (hhi : k ≤ 4653) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4605 38 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨41, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4608 41 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4611 28 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨23, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4614 23 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4617 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4620 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4623 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨23, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4626 23 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4629 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4632 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4635 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4638 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4641 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4644 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4647 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4650 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4653 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_4654 (k : ℕ) (hlo : 4654 ≤ k) (hhi : k ≤ 4703) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4656 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4659 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4662 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4665 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4668 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4671 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4674 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4677 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨23, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4680 23 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4683 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨35, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4686 35 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4689 32 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨29, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4692 29 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4695 38 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4698 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4701 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)

private theorem blk_4704 (k : ℕ) (hlo : 4704 ≤ k) (hhi : k ≤ 4753) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4704 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4707 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4710 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4713 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4716 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4719 40 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4722 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4725 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4728 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4731 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨55, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4734 55 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4737 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4740 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4743 40 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4746 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨112, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4749 112 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨31, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4752 31 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)

private theorem blk_4754 (k : ℕ) (hlo : 4754 ≤ k) (hhi : k ≤ 4803) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4755 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4758 25 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4761 28 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨35, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4764 35 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4767 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4770 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4773 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4776 17 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4779 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨31, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4782 31 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4785 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4788 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4791 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4794 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4797 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4800 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4803 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_4804 (k : ℕ) (hlo : 4804 ≤ k) (hhi : k ≤ 4853) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4806 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4809 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4812 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4815 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4818 59 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨88, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4821 88 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4824 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4827 34 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨31, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4830 31 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨44, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4833 44 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨35, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4836 35 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4839 22 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨29, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4842 29 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4845 32 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨55, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4848 55 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4851 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)

private theorem blk_4854 (k : ℕ) (hlo : 4854 ≤ k) (hhi : k ≤ 4903) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact ⟨23, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4854 23 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨74, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4857 74 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨29, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4860 29 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨46, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4863 46 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4866 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4869 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4872 59 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4875 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨65, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4878 65 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨50, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4881 50 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨53, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4884 53 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4887 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4890 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4893 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4896 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4899 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨31, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4902 31 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)

private theorem blk_4904 (k : ℕ) (hlo : 4904 ≤ k) (hhi : k ≤ 4953) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4905 28 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨91, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4908 91 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4911 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4914 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4917 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4920 11 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4923 14 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4926 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4929 40 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4932 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4935 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4938 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4941 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4944 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4947 4 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4950 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4953 16 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩

private theorem blk_4954 (k : ℕ) (hlo : 4954 ≤ k) (hhi : k ≤ 5000) (hp : ¬ k.Prime) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  interval_cases k
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4956 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4959 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4962 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4965 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨1, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4968 1 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4971 2 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨37, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4974 37 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4977 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4980 7 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4983 10 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨13, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4986 13 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4989 20 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨19, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4992 19 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4995 8 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      (OMA.R_oeis_a104772_R2.displacement_iff 4998 5 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)

/-- The finite range `4 ≤ k ≤ 5000` (proved below as `H1_holds`). -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 5000 → ¬ k.Prime → 3 ∣ k →
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2

/-- The open range `k > 5000`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5000 < k → ¬ k.Prime → 3 ∣ k →
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2

theorem H1_holds : H1 := by
  intro k hk hle hp h3
  rcases Nat.lt_or_ge k 54 with g53 | g53
  · exact blk_4 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 104 with g103 | g103
  · exact blk_54 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 154 with g153 | g153
  · exact blk_104 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 204 with g203 | g203
  · exact blk_154 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 254 with g253 | g253
  · exact blk_204 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 304 with g303 | g303
  · exact blk_254 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 354 with g353 | g353
  · exact blk_304 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 404 with g403 | g403
  · exact blk_354 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 454 with g453 | g453
  · exact blk_404 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 504 with g503 | g503
  · exact blk_454 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 554 with g553 | g553
  · exact blk_504 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 604 with g603 | g603
  · exact blk_554 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 654 with g653 | g653
  · exact blk_604 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 704 with g703 | g703
  · exact blk_654 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 754 with g753 | g753
  · exact blk_704 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 804 with g803 | g803
  · exact blk_754 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 854 with g853 | g853
  · exact blk_804 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 904 with g903 | g903
  · exact blk_854 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 954 with g953 | g953
  · exact blk_904 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 1004 with g1003 | g1003
  · exact blk_954 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 1054 with g1053 | g1053
  · exact blk_1004 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 1104 with g1103 | g1103
  · exact blk_1054 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 1154 with g1153 | g1153
  · exact blk_1104 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 1204 with g1203 | g1203
  · exact blk_1154 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 1254 with g1253 | g1253
  · exact blk_1204 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 1304 with g1303 | g1303
  · exact blk_1254 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 1354 with g1353 | g1353
  · exact blk_1304 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 1404 with g1403 | g1403
  · exact blk_1354 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 1454 with g1453 | g1453
  · exact blk_1404 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 1504 with g1503 | g1503
  · exact blk_1454 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 1554 with g1553 | g1553
  · exact blk_1504 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 1604 with g1603 | g1603
  · exact blk_1554 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 1654 with g1653 | g1653
  · exact blk_1604 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 1704 with g1703 | g1703
  · exact blk_1654 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 1754 with g1753 | g1753
  · exact blk_1704 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 1804 with g1803 | g1803
  · exact blk_1754 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 1854 with g1853 | g1853
  · exact blk_1804 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 1904 with g1903 | g1903
  · exact blk_1854 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 1954 with g1953 | g1953
  · exact blk_1904 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 2004 with g2003 | g2003
  · exact blk_1954 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 2054 with g2053 | g2053
  · exact blk_2004 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 2104 with g2103 | g2103
  · exact blk_2054 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 2154 with g2153 | g2153
  · exact blk_2104 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 2204 with g2203 | g2203
  · exact blk_2154 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 2254 with g2253 | g2253
  · exact blk_2204 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 2304 with g2303 | g2303
  · exact blk_2254 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 2354 with g2353 | g2353
  · exact blk_2304 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 2404 with g2403 | g2403
  · exact blk_2354 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 2454 with g2453 | g2453
  · exact blk_2404 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 2504 with g2503 | g2503
  · exact blk_2454 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 2554 with g2553 | g2553
  · exact blk_2504 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 2604 with g2603 | g2603
  · exact blk_2554 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 2654 with g2653 | g2653
  · exact blk_2604 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 2704 with g2703 | g2703
  · exact blk_2654 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 2754 with g2753 | g2753
  · exact blk_2704 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 2804 with g2803 | g2803
  · exact blk_2754 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 2854 with g2853 | g2853
  · exact blk_2804 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 2904 with g2903 | g2903
  · exact blk_2854 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 2954 with g2953 | g2953
  · exact blk_2904 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 3004 with g3003 | g3003
  · exact blk_2954 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 3054 with g3053 | g3053
  · exact blk_3004 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 3104 with g3103 | g3103
  · exact blk_3054 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 3154 with g3153 | g3153
  · exact blk_3104 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 3204 with g3203 | g3203
  · exact blk_3154 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 3254 with g3253 | g3253
  · exact blk_3204 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 3304 with g3303 | g3303
  · exact blk_3254 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 3354 with g3353 | g3353
  · exact blk_3304 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 3404 with g3403 | g3403
  · exact blk_3354 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 3454 with g3453 | g3453
  · exact blk_3404 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 3504 with g3503 | g3503
  · exact blk_3454 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 3554 with g3553 | g3553
  · exact blk_3504 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 3604 with g3603 | g3603
  · exact blk_3554 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 3654 with g3653 | g3653
  · exact blk_3604 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 3704 with g3703 | g3703
  · exact blk_3654 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 3754 with g3753 | g3753
  · exact blk_3704 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 3804 with g3803 | g3803
  · exact blk_3754 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 3854 with g3853 | g3853
  · exact blk_3804 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 3904 with g3903 | g3903
  · exact blk_3854 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 3954 with g3953 | g3953
  · exact blk_3904 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 4004 with g4003 | g4003
  · exact blk_3954 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 4054 with g4053 | g4053
  · exact blk_4004 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 4104 with g4103 | g4103
  · exact blk_4054 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 4154 with g4153 | g4153
  · exact blk_4104 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 4204 with g4203 | g4203
  · exact blk_4154 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 4254 with g4253 | g4253
  · exact blk_4204 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 4304 with g4303 | g4303
  · exact blk_4254 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 4354 with g4353 | g4353
  · exact blk_4304 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 4404 with g4403 | g4403
  · exact blk_4354 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 4454 with g4453 | g4453
  · exact blk_4404 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 4504 with g4503 | g4503
  · exact blk_4454 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 4554 with g4553 | g4553
  · exact blk_4504 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 4604 with g4603 | g4603
  · exact blk_4554 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 4654 with g4653 | g4653
  · exact blk_4604 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 4704 with g4703 | g4703
  · exact blk_4654 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 4754 with g4753 | g4753
  · exact blk_4704 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 4804 with g4803 | g4803
  · exact blk_4754 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 4854 with g4853 | g4853
  · exact blk_4804 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 4904 with g4903 | g4903
  · exact blk_4854 k (by omega) (by omega) hp h3
  rcases Nat.lt_or_ge k 4954 with g4953 | g4953
  · exact blk_4904 k (by omega) (by omega) hp h3
  exact blk_4954 k (by omega) (by omega) hp h3

theorem main : H1 → H2 → OMA.R_oeis_a104772_R2.H1 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 5000
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_oeis_a104772_R2_H1_R1
