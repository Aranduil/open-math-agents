import OMAReductions.R_oeis_a161460_R2_H2_R1
import Mathlib

/-!
Threshold split of `oeis-a161460.R2.H2.R1.H2` at `k = 2000`.

`H1` is the finite range `k ≤ 2000`, proved below as `H1_holds`. `dc n n` counts the divisors of `n`
(`card_divisors_eq`); kernel evaluation shows that every prime `k ≤ 2000` with `11 ≤ d(k + 1)` is one
of the 166 values in `L`, and for each an explicit prime `m ≠ k` with `d(m + 1) = d(k + 1)` is
given. `H2` is the open range `k > 2000`.
-/

namespace OMA.R_oeis_a161460_R2_H2_R1_H2_R1

/-- `dc n k` counts the divisors of `n` that are at most `k`. -/
private def dc (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (if n % (k + 1) = 0 then 1 else 0) + dc n k

private theorem dc_eq (n k : ℕ) :
    dc n k = ∑ d ∈ Finset.Ico 1 (k + 1), if d ∣ n then 1 else 0 := by
  induction k with
  | zero => simp [dc]
  | succ k ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1), ← ih]
    simp only [dc, Nat.dvd_iff_mod_eq_zero]
    exact add_comm _ _

private theorem card_divisors_eq (n : ℕ) : n.divisors.card = dc n n := by
  unfold Nat.divisors
  rw [Finset.card_filter]
  exact (dc_eq n n).symm

/-- The primes `k ≤ 2000` with `11 ≤ d(k + 1)`. -/
private def L : List ℕ := [59, 71, 83, 89, 107, 131, 139, 149, 167, 179, 191, 197, 199, 223, 227, 233, 239, 251, 263, 269, 293, 307, 311, 347, 349, 359, 379, 383, 389, 419, 431, 439, 443, 449, 461, 467, 479, 491, 499, 503, 509, 521, 557, 563, 569, 571, 587, 593, 599, 607, 619, 643, 647, 659, 683, 701, 719, 727, 739, 743, 769, 773, 797, 809, 811, 827, 839, 857, 859, 863, 881, 883, 887, 911, 919, 929, 947, 953, 967, 971, 983, 991, 1013, 1019, 1031, 1039, 1049, 1061, 1063, 1087, 1091, 1097, 1103, 1109, 1151, 1163, 1187, 1217, 1223, 1229, 1231, 1259, 1277, 1279, 1283, 1289, 1291, 1301, 1307, 1319, 1367, 1399, 1409, 1427, 1429, 1439, 1451, 1459, 1471, 1481, 1483, 1487, 1493, 1499, 1511, 1523, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1601, 1607, 1609, 1619, 1627, 1637, 1663, 1667, 1693, 1699, 1709, 1721, 1733, 1747, 1759, 1787, 1811, 1823, 1847, 1861, 1871, 1879, 1889, 1907, 1913, 1931, 1949, 1951, 1973, 1979, 1987, 1997, 1999]

private theorem blk_0 : ∀ j : ℕ, j < 500 →
    (0 + j).minFac = 0 + j ∧ 2 ≤ 0 + j ∧ 11 ≤ dc (0 + j + 1) (0 + j + 1) →
    0 + j ∈ L := by
  decide +kernel

private theorem blk_500 : ∀ j : ℕ, j < 500 →
    (500 + j).minFac = 500 + j ∧ 2 ≤ 500 + j ∧ 11 ≤ dc (500 + j + 1) (500 + j + 1) →
    500 + j ∈ L := by
  decide +kernel

private theorem blk_1000 : ∀ j : ℕ, j < 500 →
    (1000 + j).minFac = 1000 + j ∧ 2 ≤ 1000 + j ∧ 11 ≤ dc (1000 + j + 1) (1000 + j + 1) →
    1000 + j ∈ L := by
  decide +kernel

private theorem blk_1500 : ∀ j : ℕ, j < 500 →
    (1500 + j).minFac = 1500 + j ∧ 2 ≤ 1500 + j ∧ 11 ≤ dc (1500 + j + 1) (1500 + j + 1) →
    1500 + j ∈ L := by
  decide +kernel

private theorem blk_2000 : ∀ j : ℕ, j < 1 →
    (2000 + j).minFac = 2000 + j ∧ 2 ≤ 2000 + j ∧ 11 ≤ dc (2000 + j + 1) (2000 + j + 1) →
    2000 + j ∈ L := by
  decide +kernel

private theorem inL (k : ℕ) (hk : k ≤ 2000) (hm : k.minFac = k) (h2 : 2 ≤ k)
    (h11 : 11 ≤ dc (k + 1) (k + 1)) : k ∈ L := by
  rcases Nat.lt_or_ge k 500 with g500 | g500
  · obtain ⟨j, rfl⟩ : ∃ j, k = 0 + j := ⟨k - 0, by omega⟩
    exact blk_0 j (by omega) ⟨hm, h2, h11⟩
  rcases Nat.lt_or_ge k 1000 with g1000 | g1000
  · obtain ⟨j, rfl⟩ : ∃ j, k = 500 + j := ⟨k - 500, by omega⟩
    exact blk_500 j (by omega) ⟨hm, h2, h11⟩
  rcases Nat.lt_or_ge k 1500 with g1500 | g1500
  · obtain ⟨j, rfl⟩ : ∃ j, k = 1000 + j := ⟨k - 1000, by omega⟩
    exact blk_1000 j (by omega) ⟨hm, h2, h11⟩
  rcases Nat.lt_or_ge k 2000 with g2000 | g2000
  · obtain ⟨j, rfl⟩ : ∃ j, k = 1500 + j := ⟨k - 1500, by omega⟩
    exact blk_1500 j (by omega) ⟨hm, h2, h11⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = 2000 + j := ⟨k - 2000, by omega⟩
  exact blk_2000 j (by omega) ⟨hm, h2, h11⟩

/-- The finite range `k ≤ 2000` (proved below as `H1_holds`). -/
def H1 : Prop :=
  ∀ k : ℕ, k ≤ 2000 → 0 < k → Nat.Prime k → ¬ IsSquare (k + 1) → 11 ≤ (Nat.divisors (k + 1)).card →
    ∃ m : ℕ, 0 < m ∧ m ≠ k ∧ Nat.Prime m ∧
      (Nat.divisors (m + 1)).card = (Nat.divisors (k + 1)).card

/-- The open range `k > 2000`. -/
def H2 : Prop :=
  ∀ k : ℕ, 2000 < k → 0 < k → Nat.Prime k → ¬ IsSquare (k + 1) → 11 ≤ (Nat.divisors (k + 1)).card →
    ∃ m : ℕ, 0 < m ∧ m ≠ k ∧ Nat.Prime m ∧
      (Nat.divisors (m + 1)).card = (Nat.divisors (k + 1)).card

theorem H1_holds : H1 := by
  intro k hle _ hp _ h11
  rw [card_divisors_eq] at h11
  have hL := inL k hle hp.minFac_eq hp.two_le h11
  simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨71, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨263, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨251, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨1087, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨431, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨179, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨419, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨359, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨239, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨179, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨179, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨359, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨359, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨179, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨359, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨239, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨359, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨179, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨1583, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨239, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨179, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨1319, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨359, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨179, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨239, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨179, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨359, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨239, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨359, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨191, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨359, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨239, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨359, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨359, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨359, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨239, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨1439, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨179, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨839, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨359, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨359, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨359, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨1259, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨179, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨191, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨239, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨359, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨839, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨839, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨179, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨719, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨719, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨359, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨179, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨359, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨359, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨359, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨839, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨719, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨839, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨179, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨359, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨359, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨1259, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨167, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩
  · exact ⟨239, by norm_num, by norm_num, by norm_num,
      by rw [card_divisors_eq, card_divisors_eq]; decide +kernel⟩

theorem main : H1 → H2 → OMA.R_oeis_a161460_R2_H2_R1.H2 := by
  intro h1 h2 k hk hp hsq h11
  by_cases hle : k ≤ 2000
  · exact h1 k hle hk hp hsq h11
  · exact h2 k (by omega) hk hp hsq h11

end OMA.R_oeis_a161460_R2_H2_R1_H2_R1
