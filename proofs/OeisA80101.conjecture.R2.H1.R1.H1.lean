import OMAReductions.R_OeisA80101_conjecture_R2_H1_R1

open OeisA80101 Finset

private def P301 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem P301_prime : ∀ r ∈ P301, r.Prime := by
  simp only [P301, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

set_option maxHeartbeats 0 in
private theorem P301_nodup : P301.Nodup := by decide +kernel

set_option maxHeartbeats 0 in
private theorem P301_lt : ∀ r ∈ P301, r < 2000 := by decide +kernel

private theorem cnt_ge : 301 ≤ Nat.count Nat.Prime 2000 := by
  rw [Nat.count_eq_card_filter_range]
  have hl : P301.toFinset.card = 301 := by
    rw [List.toFinset_card_of_nodup P301_nodup]; decide +kernel
  rw [← hl]
  apply Finset.card_le_card
  intro r hr
  rw [List.mem_toFinset] at hr
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨P301_lt r hr, P301_prime r hr⟩

private def PPl : List ℕ := [4, 8, 9, 16, 25, 27, 32, 49, 64, 81, 121, 125, 128, 169, 243, 256, 289, 343, 361, 512, 529, 625, 729, 841, 961, 1024, 1331, 1369, 1681, 1849]
private def Rl : List ℕ := [5, 11, 17, 29, 37, 53, 67, 83, 127, 131, 173, 251, 257, 293, 347, 367, 521, 541, 631, 733, 853, 967, 1031, 1361, 1373, 1693]

set_option maxHeartbeats 0 in
private theorem pp_cover : ∀ r : Fin 45, ∀ k : Fin 11, r.val.Prime → 2 ≤ k.val → r.val ^ k.val < 2000 → r.val ^ k.val ∈ PPl := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem pp_tri : ∀ x ∈ PPl, ∀ y ∈ PPl, ∀ z ∈ PPl, x ≠ y → x ≠ z → y ≠ z →
    ∃ r ∈ Rl, min x (min y z) < r ∧ r < max x (max y z) := by
  decide +kernel

private theorem R_prime : ∀ r ∈ Rl, r.Prime := by
  simp only [Rl, List.mem_cons, List.not_mem_nil, or_false]
  rintro r (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num

private theorem pp_mem (s : ℕ) (hs : s < 2000) (h1 : IsPrimePow s) (h2 : ¬ s.Prime) : s ∈ PPl := by
  obtain ⟨r, k, hr, hk, rfl⟩ := (isPrimePow_nat_iff _).mp h1
  have hk2 : 2 ≤ k := by
    by_contra h
    have : k = 1 := by omega
    subst this; simp at h2; exact h2 hr
  have hr2 := hr.two_le
  have hrk : r ^ 2 ≤ r ^ k := Nat.pow_le_pow_right (by omega) hk2
  have h2k : 2 ^ k ≤ r ^ k := Nat.pow_le_pow_left hr2 k
  have hr45 : r < 45 := by nlinarith
  have hk11 : k < 11 := by
    by_contra h
    have : 2 ^ 11 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  exact pp_cover ⟨r, hr45⟩ ⟨k, hk11⟩ hr hk2 hs

theorem OMA.solution : OMA.R_OeisA80101_conjecture_R2_H1_R1.H1 := by
  intro n hn _
  unfold a
  split_ifs with h0
  · omega
  simp only
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hq : Nat.nth Nat.Prime n < 2000 := Nat.nth_lt_of_lt_count (by have := cnt_ge; omega)
  have nop : ∀ x, Nat.nth Nat.Prime (n-1) < x → x < Nat.nth Nat.Prime n → ¬ x.Prime := by
    intro x h1 h2 hx
    have e := Nat.nth_count hx
    rw [← e] at h1 h2
    have := hmono.lt_iff_lt.mp h1
    have := hmono.lt_iff_lt.mp h2
    omega
  by_contra hc
  push Not at hc
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp hc
  simp only [Finset.mem_filter, Finset.mem_Ioo] at hx hy hz
  have mx := pp_mem x (by omega) hx.2 (nop x hx.1.1 hx.1.2)
  have my := pp_mem y (by omega) hy.2 (nop y hy.1.1 hy.1.2)
  have mz := pp_mem z (by omega) hz.2 (nop z hz.1.1 hz.1.2)
  obtain ⟨r, hr, hr1, hr2⟩ := pp_tri x mx y my z mz hxy hxz hyz
  exact nop r (by omega) (by omega) (R_prime r hr)
