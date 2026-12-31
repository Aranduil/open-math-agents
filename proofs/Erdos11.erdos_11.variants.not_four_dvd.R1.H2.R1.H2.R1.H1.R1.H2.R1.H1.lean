import OMAReductions.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos11.erdos_11.variants.not_four_dvd.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1:
-- hypothesis H1 of reduction Erdos11.erdos_11.variants.not_four_dvd.R1.H2.R1.H2.R1.H1.R1.H2.R1
-- Finite certificate: every odd multiple m = 6*k + 3 of 3 in (800, 1600] (133 <= k <= 266)
-- admits j in {1, 2, 5} such that m - 2^j is squarefree (a product of 1 to 3 distinct primes >= 5).
-- Each prime factor is certified via norm_num and Squarefree follows from Nat.squarefree_mul_iff.

private def P (m : ℕ) : Prop :=
  ∃ j : ℕ, 0 < j ∧ 2 ^ j < m ∧
    ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ p * p ∣ m - 2 ^ j

private theorem of_sqf {m j : ℕ} (hj : 0 < j) (hlt : 2 ^ j < m) (hs : Squarefree (m - 2 ^ j)) :
    P m :=
  ⟨j, hj, hlt, fun p hp _ => Nat.squarefree_iff_prime_squarefree.mp hs p hp⟩

private theorem sqf_p1 {m : ℕ} (j a : ℕ) (hj : 0 < j) (hlt : 2 ^ j < m)
    (ha : a.Prime) (heq : m - 2 ^ j = a) : P m :=
  of_sqf hj hlt (heq ▸ ha.squarefree)

private theorem sqf_p2 {m : ℕ} (j a b : ℕ) (hj : 0 < j) (hlt : 2 ^ j < m)
    (ha : a.Prime) (hb : b.Prime) (hab : a < b) (heq : m - 2 ^ j = a * b) : P m :=
  of_sqf hj hlt (heq ▸ Nat.squarefree_mul_iff.mpr
    ⟨(Nat.coprime_primes ha hb).mpr (Nat.ne_of_lt hab), ha.squarefree, hb.squarefree⟩)

private theorem sqf_p3 {m : ℕ} (j a b c : ℕ) (hj : 0 < j) (hlt : 2 ^ j < m)
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hab : a < b) (hbc : b < c)
    (heq : m - 2 ^ j = a * b * c) : P m := by
  apply of_sqf hj hlt
  rw [heq]
  refine Nat.squarefree_mul_iff.mpr ⟨Nat.Coprime.mul_left ?_ ?_, ?_, hc.squarefree⟩
  · exact (Nat.coprime_primes ha hc).mpr (Nat.ne_of_lt (lt_trans hab hbc))
  · exact (Nat.coprime_primes hb hc).mpr (Nat.ne_of_lt hbc)
  · exact Nat.squarefree_mul_iff.mpr
      ⟨(Nat.coprime_primes ha hb).mpr (Nat.ne_of_lt hab), ha.squarefree, hb.squarefree⟩

private theorem chunk_0 {k : ℕ} (hlo : 133 ≤ k) (hhi : k ≤ 142) : P (6 * k + 3) := by
  interval_cases k
  · exact sqf_p2 1 17 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p3 1 5 7 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 811 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 19 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 823 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 829 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 5 167 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 2 839 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 5 19 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 853 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem chunk_1 {k : ℕ} (hlo : 143 ≤ k) (hhi : k ≤ 152) : P (6 * k + 3) := by
  interval_cases k
  · exact sqf_p1 1 859 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 5 173 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 13 67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 877 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 883 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 7 127 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 5 179 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 17 53 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 907 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 11 83 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem chunk_2 {k : ℕ} (hlo : 153 ≤ k) (hhi : k ≤ 162) : P (6 * k + 3) := by
  interval_cases k
  · exact sqf_p1 1 919 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 2 13 71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 2 929 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 937 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 23 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 13 73 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 5 191 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 2 7 137 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 967 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 7 139 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem chunk_3 {k : ℕ} (hlo : 163 ≤ k) (hhi : k ≤ 172) : P (6 * k + 3) := by
  interval_cases k
  · exact sqf_p2 1 11 89 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 5 197 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 991 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 997 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 17 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1009 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p3 1 5 7 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1021 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 13 79 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1033 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem chunk_4 {k : ℕ} (hlo : 173 ≤ k) (hhi : k ≤ 182) : P (6 * k + 3) := by
  interval_cases k
  · exact sqf_p1 1 1039 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p3 1 5 11 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1051 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 7 151 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1063 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1069 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 2 29 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 23 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1087 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1093 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem chunk_5 {k : ℕ} (hlo : 183 ≤ k) (hhi : k ≤ 192) : P (6 * k + 3) := by
  interval_cases k
  · exact sqf_p2 1 7 157 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p3 1 5 13 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 11 101 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1117 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1123 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1129 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 5 227 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 7 163 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 31 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1153 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem chunk_6 {k : ℕ} (hlo : 193 ≤ k) (hhi : k ≤ 202) : P (6 * k + 3) := by
  interval_cases k
  · exact sqf_p2 1 19 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 5 233 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1171 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 11 107 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 2 1181 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 29 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 5 239 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1201 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 17 71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1213 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem chunk_7 {k : ℕ} (hlo : 203 ≤ k) (hhi : k ≤ 212) : P (6 * k + 3) := by
  interval_cases k
  · exact sqf_p2 1 23 53 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 2 1223 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1231 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1237 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 11 113 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1249 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 5 251 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 13 97 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 7 181 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 19 67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem chunk_8 {k : ℕ} (hlo : 213 ≤ k) (hhi : k ≤ 222) : P (6 * k + 3) := by
  interval_cases k
  · exact sqf_p1 1 1279 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 5 257 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1291 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1297 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1303 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p3 1 7 11 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 5 263 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1321 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1327 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 31 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem chunk_9 {k : ℕ} (hlo : 223 ≤ k) (hhi : k ≤ 232) : P (6 * k + 3) := by
  interval_cases k
  · exact sqf_p2 1 13 103 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 5 269 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 7 193 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 23 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 29 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 2 1367 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 2 1373 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1381 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 19 73 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 7 199 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem chunk_10 {k : ℕ} (hlo : 233 ≤ k) (hhi : k ≤ 242) : P (6 * k + 3) := by
  interval_cases k
  · exact sqf_p1 1 1399 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 5 281 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 17 83 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 13 109 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1423 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1429 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p3 1 5 7 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 11 131 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1447 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1453 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem chunk_11 {k : ℕ} (hlo : 243 ≤ k) (hhi : k ≤ 252) : P (6 * k + 3) := by
  interval_cases k
  · exact sqf_p1 1 1459 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 5 293 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1471 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 7 211 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1483 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1489 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p3 1 5 13 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 19 79 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 11 137 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 17 89 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem chunk_12 {k : ℕ} (hlo : 253 ≤ k) (hhi : k ≤ 262) : P (6 * k + 3) := by
  interval_cases k
  · exact sqf_p2 2 37 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 2 1523 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1531 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 29 53 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1543 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1549 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 5 311 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 7 223 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1567 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 2 1571 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem chunk_13 {k : ℕ} (hlo : 263 ≤ k) (hhi : k ≤ 266) : P (6 * k + 3) := by
  interval_cases k
  · exact sqf_p1 1 1579 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 5 317 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p2 1 37 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqf_p1 1 1597 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro m hlo hhi hodd h3 _
  obtain ⟨k, rfl⟩ : ∃ k, m = 6 * k + 3 := ⟨m / 6, by omega⟩
  have hk1 : 133 ≤ k := by omega
  have hk2 : k ≤ 266 := by omega
  by_cases h0 : k ≤ 142
  · exact chunk_0 (by omega) h0
  by_cases h1 : k ≤ 152
  · exact chunk_1 (by omega) h1
  by_cases h2 : k ≤ 162
  · exact chunk_2 (by omega) h2
  by_cases h3 : k ≤ 172
  · exact chunk_3 (by omega) h3
  by_cases h4 : k ≤ 182
  · exact chunk_4 (by omega) h4
  by_cases h5 : k ≤ 192
  · exact chunk_5 (by omega) h5
  by_cases h6 : k ≤ 202
  · exact chunk_6 (by omega) h6
  by_cases h7 : k ≤ 212
  · exact chunk_7 (by omega) h7
  by_cases h8 : k ≤ 222
  · exact chunk_8 (by omega) h8
  by_cases h9 : k ≤ 232
  · exact chunk_9 (by omega) h9
  by_cases h10 : k ≤ 242
  · exact chunk_10 (by omega) h10
  by_cases h11 : k ≤ 252
  · exact chunk_11 (by omega) h11
  by_cases h12 : k ≤ 262
  · exact chunk_12 (by omega) h12
  exact chunk_13 (by omega) hk2
