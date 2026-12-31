import OMAReductions.R_Erdos11_erdos_11_variants_not_four_dvd_R2_H3_R1_H2_R1
import Mathlib

/-! H2 of Erdos11.erdos_11.variants.not_four_dvd.R2.H3.R1.H2.R1: explicit witnesses for `1199 < n ≤ 1349`, open tail above. -/

namespace OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R2_H3_R1_H2_R1_H2_R1

private theorem block_1200 (n : ℕ) (hlo : 1200 ≤ n) (hhi : n ≤ 1224) :
    n % 4 = 2 → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  interval_cases n
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1201, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1205, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1209, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1213, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1217, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1221, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)

private theorem block_1225 (n : ℕ) (hlo : 1225 ≤ n) (hhi : n ≤ 1249) :
    n % 4 = 2 → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  interval_cases n
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1222, 2, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1229, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1230, 2, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1237, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1241, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1245, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)

private theorem block_1250 (n : ℕ) (hlo : 1250 ≤ n) (hhi : n ≤ 1274) :
    n % 4 = 2 → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  interval_cases n
  · intro h0; exact ⟨1249, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1253, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1257, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1261, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1265, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1266, 2, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1273, 0, (by decide +kernel), (by norm_num)⟩

private theorem block_1275 (n : ℕ) (hlo : 1275 ≤ n) (hhi : n ≤ 1299) :
    n % 4 = 2 → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  interval_cases n
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1277, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1281, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1285, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1289, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1293, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1297, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)

private theorem block_1300 (n : ℕ) (hlo : 1300 ≤ n) (hhi : n ≤ 1324) :
    n % 4 = 2 → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  interval_cases n
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1301, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1302, 2, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1309, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1313, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1317, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1321, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)

private theorem block_1325 (n : ℕ) (hlo : 1325 ≤ n) (hhi : n ≤ 1349) :
    n % 4 = 2 → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  interval_cases n
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1322, 2, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1329, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1333, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1337, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1338, 2, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact ⟨1345, 0, (by decide +kernel), (by norm_num)⟩
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)
  · intro h0; exact absurd h0 (by norm_num)

def H1 : Prop := ∀ n : ℕ, 1199 < n → n ≤ 1349 → n % 4 = 2 → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

def H2 : Prop := ∀ n : ℕ, 1349 < n → n % 4 = 2 → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  rcases Nat.lt_or_ge n 1225 with g1224 | g1224
  · exact block_1200 n (by omega) (by omega) h0
  rcases Nat.lt_or_ge n 1250 with g1249 | g1249
  · exact block_1225 n (by omega) (by omega) h0
  rcases Nat.lt_or_ge n 1275 with g1274 | g1274
  · exact block_1250 n (by omega) (by omega) h0
  rcases Nat.lt_or_ge n 1300 with g1299 | g1299
  · exact block_1275 n (by omega) (by omega) h0
  rcases Nat.lt_or_ge n 1325 with g1324 | g1324
  · exact block_1300 n (by omega) (by omega) h0
  exact block_1325 n (by omega) (by omega) h0

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R2_H3_R1_H2_R1.H2 := by
  intro hA hB n s0 s1
  by_cases hle : n ≤ 1349
  · exact hA n (by omega) hle s1
  · exact hB n (by omega) s1

end OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R2_H3_R1_H2_R1_H2_R1
