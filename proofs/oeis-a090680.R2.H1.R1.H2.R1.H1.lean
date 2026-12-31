import OMAReductions.R_oeis_a090680_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @AIandLabor

theorem OMA.solution : OMA.R_oeis_a090680_R2_H1_R1_H2_R1.H1 := by
  intro n h1 h2 _
  have hA : 37 ≤ OMA.S_oeis_a090680.A033677 n := by
    unfold OMA.S_oeis_a090680.A033677
    apply le_csInf
    · exact ⟨n, dvd_refl n, Nat.le_mul_self n⟩
    · rintro b ⟨-, hb⟩
      by_contra h
      have : b * b ≤ 36 * 36 := Nat.mul_le_mul (by omega) (by omega)
      omega
  suffices h : ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + 37 by
    obtain ⟨p, hp, h3, h4⟩ := h
    exact ⟨p, hp, h3, by omega⟩
  rcases Nat.lt_or_ge n 1303 with h | h
  · exact ⟨1303, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1307 with h | h
  · exact ⟨1307, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1319 with h | h
  · exact ⟨1319, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1321 with h | h
  · exact ⟨1321, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1327 with h | h
  · exact ⟨1327, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1361 with h | h
  · exact ⟨1361, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1367 with h | h
  · exact ⟨1367, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1373 with h | h
  · exact ⟨1373, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1381 with h | h
  · exact ⟨1381, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1399 with h | h
  · exact ⟨1399, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1409 with h | h
  · exact ⟨1409, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1423 with h | h
  · exact ⟨1423, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1427 with h | h
  · exact ⟨1427, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1429 with h | h
  · exact ⟨1429, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1433 with h | h
  · exact ⟨1433, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1439 with h | h
  · exact ⟨1439, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1447 with h | h
  · exact ⟨1447, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1451 with h | h
  · exact ⟨1451, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1453 with h | h
  · exact ⟨1453, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1459 with h | h
  · exact ⟨1459, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1471 with h | h
  · exact ⟨1471, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1481 with h | h
  · exact ⟨1481, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1483 with h | h
  · exact ⟨1483, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1487 with h | h
  · exact ⟨1487, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1489 with h | h
  · exact ⟨1489, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1493 with h | h
  · exact ⟨1493, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1499 with h | h
  · exact ⟨1499, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1511 with h | h
  · exact ⟨1511, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1523 with h | h
  · exact ⟨1523, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1531 with h | h
  · exact ⟨1531, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1543 with h | h
  · exact ⟨1543, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1549 with h | h
  · exact ⟨1549, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1553 with h | h
  · exact ⟨1553, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1559 with h | h
  · exact ⟨1559, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1567 with h | h
  · exact ⟨1567, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1571 with h | h
  · exact ⟨1571, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1579 with h | h
  · exact ⟨1579, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1583 with h | h
  · exact ⟨1583, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1597 with h | h
  · exact ⟨1597, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1601 with h | h
  · exact ⟨1601, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1607 with h | h
  · exact ⟨1607, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1609 with h | h
  · exact ⟨1609, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1613 with h | h
  · exact ⟨1613, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1619 with h | h
  · exact ⟨1619, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1621 with h | h
  · exact ⟨1621, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1627 with h | h
  · exact ⟨1627, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1637 with h | h
  · exact ⟨1637, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1657 with h | h
  · exact ⟨1657, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1663 with h | h
  · exact ⟨1663, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1667 with h | h
  · exact ⟨1667, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1669 with h | h
  · exact ⟨1669, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1693 with h | h
  · exact ⟨1693, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1697 with h | h
  · exact ⟨1697, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1699 with h | h
  · exact ⟨1699, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1709 with h | h
  · exact ⟨1709, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1721 with h | h
  · exact ⟨1721, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1723 with h | h
  · exact ⟨1723, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1733 with h | h
  · exact ⟨1733, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1741 with h | h
  · exact ⟨1741, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1747 with h | h
  · exact ⟨1747, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1753 with h | h
  · exact ⟨1753, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1759 with h | h
  · exact ⟨1759, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1777 with h | h
  · exact ⟨1777, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1783 with h | h
  · exact ⟨1783, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1787 with h | h
  · exact ⟨1787, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1789 with h | h
  · exact ⟨1789, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1801 with h | h
  · exact ⟨1801, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1811 with h | h
  · exact ⟨1811, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1823 with h | h
  · exact ⟨1823, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1831 with h | h
  · exact ⟨1831, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1847 with h | h
  · exact ⟨1847, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1861 with h | h
  · exact ⟨1861, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1867 with h | h
  · exact ⟨1867, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1871 with h | h
  · exact ⟨1871, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1873 with h | h
  · exact ⟨1873, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1877 with h | h
  · exact ⟨1877, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1879 with h | h
  · exact ⟨1879, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1889 with h | h
  · exact ⟨1889, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1901 with h | h
  · exact ⟨1901, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1907 with h | h
  · exact ⟨1907, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1913 with h | h
  · exact ⟨1913, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1931 with h | h
  · exact ⟨1931, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1933 with h | h
  · exact ⟨1933, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1949 with h | h
  · exact ⟨1949, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1951 with h | h
  · exact ⟨1951, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1973 with h | h
  · exact ⟨1973, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1979 with h | h
  · exact ⟨1979, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1987 with h | h
  · exact ⟨1987, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1993 with h | h
  · exact ⟨1993, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1997 with h | h
  · exact ⟨1997, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1999 with h | h
  · exact ⟨1999, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2003 with h | h
  · exact ⟨2003, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2011 with h | h
  · exact ⟨2011, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2017 with h | h
  · exact ⟨2017, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2027 with h | h
  · exact ⟨2027, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2029 with h | h
  · exact ⟨2029, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2039 with h | h
  · exact ⟨2039, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2053 with h | h
  · exact ⟨2053, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2063 with h | h
  · exact ⟨2063, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2069 with h | h
  · exact ⟨2069, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2081 with h | h
  · exact ⟨2081, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2083 with h | h
  · exact ⟨2083, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2087 with h | h
  · exact ⟨2087, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2089 with h | h
  · exact ⟨2089, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2099 with h | h
  · exact ⟨2099, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2111 with h | h
  · exact ⟨2111, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2113 with h | h
  · exact ⟨2113, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2129 with h | h
  · exact ⟨2129, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2131 with h | h
  · exact ⟨2131, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2137 with h | h
  · exact ⟨2137, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2141 with h | h
  · exact ⟨2141, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2143 with h | h
  · exact ⟨2143, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2153 with h | h
  · exact ⟨2153, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2161 with h | h
  · exact ⟨2161, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2179 with h | h
  · exact ⟨2179, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2203 with h | h
  · exact ⟨2203, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2207 with h | h
  · exact ⟨2207, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2213 with h | h
  · exact ⟨2213, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2221 with h | h
  · exact ⟨2221, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2237 with h | h
  · exact ⟨2237, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2239 with h | h
  · exact ⟨2239, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2243 with h | h
  · exact ⟨2243, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2251 with h | h
  · exact ⟨2251, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2267 with h | h
  · exact ⟨2267, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2269 with h | h
  · exact ⟨2269, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2273 with h | h
  · exact ⟨2273, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2281 with h | h
  · exact ⟨2281, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2287 with h | h
  · exact ⟨2287, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2293 with h | h
  · exact ⟨2293, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2297 with h | h
  · exact ⟨2297, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2309 with h | h
  · exact ⟨2309, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2311 with h | h
  · exact ⟨2311, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2333 with h | h
  · exact ⟨2333, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2339 with h | h
  · exact ⟨2339, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2341 with h | h
  · exact ⟨2341, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2347 with h | h
  · exact ⟨2347, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2351 with h | h
  · exact ⟨2351, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2357 with h | h
  · exact ⟨2357, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2371 with h | h
  · exact ⟨2371, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2377 with h | h
  · exact ⟨2377, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2381 with h | h
  · exact ⟨2381, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2383 with h | h
  · exact ⟨2383, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2389 with h | h
  · exact ⟨2389, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2393 with h | h
  · exact ⟨2393, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2399 with h | h
  · exact ⟨2399, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2411 with h | h
  · exact ⟨2411, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2417 with h | h
  · exact ⟨2417, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2423 with h | h
  · exact ⟨2423, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2437 with h | h
  · exact ⟨2437, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2441 with h | h
  · exact ⟨2441, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2447 with h | h
  · exact ⟨2447, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2459 with h | h
  · exact ⟨2459, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2467 with h | h
  · exact ⟨2467, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2473 with h | h
  · exact ⟨2473, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2477 with h | h
  · exact ⟨2477, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2503 with h | h
  · exact ⟨2503, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2521 with h | h
  · exact ⟨2521, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2531 with h | h
  · exact ⟨2531, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2539 with h | h
  · exact ⟨2539, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2543 with h | h
  · exact ⟨2543, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2549 with h | h
  · exact ⟨2549, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2551 with h | h
  · exact ⟨2551, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2557 with h | h
  · exact ⟨2557, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2579 with h | h
  · exact ⟨2579, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2591 with h | h
  · exact ⟨2591, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2593 with h | h
  · exact ⟨2593, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2609 with h | h
  · exact ⟨2609, by norm_num, by omega, by omega⟩
  omega
