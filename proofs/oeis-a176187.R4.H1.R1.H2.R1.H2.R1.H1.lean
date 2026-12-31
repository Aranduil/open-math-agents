import OMAReductions.R_oeis_a176187_R4_H1_R1_H2_R1_H2_R1

-- Credit: @BAIPIAOKER

/-!
OEIS A176187. A finite invariant for both branches of R4.

The starting interval [0,1200] needs only its upper half checked explicitly.
Adjoin 110 exceptional values, then certify closure by return exponents.
The exponents need not be least. We check possible quotients by one, two
and three, since all quotients by four or more are in the starting interval.

The divisor argument extends @qwe75983's proof of R4.H2.R1.H1. Compare
@jmillertasirio and @yxchen-leo on the first two segments of R4.H1.
The periodicity implication is from the parent reduction R4.
-/

namespace Orbit176187
open OMA.S_oeis_a176187 hiding main
open OMA.R_oeis_a176187_R4 hiding main

def fringe : List ℕ :=
  [1204, 1210, 1212, 1220, 1228, 1236, 1244, 1258, 1276, 1282, 1290, 1300, 1306, 1318,
   1332, 1340, 1372, 1380, 1398, 1420, 1426, 1428, 1450, 1452, 1458, 1482, 1492, 1498,
   1510, 1518, 1522, 1530, 1548, 1558, 1570, 1578, 1596, 1612, 1618, 1620, 1626, 1636,
   1666, 1668, 1692, 1698, 1708, 1711, 1722, 1732, 1740, 1746, 1786, 1788, 1806, 1810,
   1830, 1860, 1866, 1876, 1900, 1906, 1930, 1932, 1948, 1972, 1978, 1986, 1996, 2002,
   2010, 2026, 2028, 2052, 2068, 2082, 2098, 2130, 2140, 2178, 2202, 2212, 2220, 2236,
   2242, 2250, 2266, 2268, 2292, 2308, 2332, 2338, 2340, 2346, 2356, 2370, 2380, 2388,
   2796, 2916, 3036, 3060, 3252, 3422, 3612, 3660, 3732, 4020, 4260, 4356]

def Inside (n : ℕ) : Prop := n ≤ 1200 ∨ n ∈ fringe

instance (n : ℕ) : Decidable (Inside n) := by unfold Inside; infer_instance

/-- It suffices to cover the large divisors of one return exponent. -/
def row (n k : ℕ) : Bool :=
  decide (0 < k ∧ k ≤ 4356 ∧ (2:ℕ)^k % (2*n+1) = 1 % (2*n+1) ∧
    Inside k ∧ (2 ∣ k → Inside (k/2)) ∧ (3 ∣ k → Inside (k/3)))

theorem row_sound {n k : ℕ} (h : row n k = true) : Inside (f n) := by
  unfold row at h
  obtain ⟨hk, hb, he, a, b, c⟩ := of_decide_eq_true h
  have hr : (2 : ZMod (2*n+1))^k = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff' (2^k) 1 (2*n+1)).mpr he
  obtain ⟨d, hd⟩ : f n ∣ k := orderOf_dvd_of_pow_eq_one hr
  by_cases big : 4 ≤ d
  · have hle := Nat.mul_le_mul_left (f n) big
    exact Or.inl (by omega)
  interval_cases d
  · simp at hd
    omega
  · rw [hd, mul_one] at a
    exact a
  · have h2 : k = f n * 2 := hd
    rw [show f n = k/2 by omega]
    exact b (by omega)
  · have h3 : k = f n * 3 := hd
    rw [show f n = k/3 by omega]
    exact c (by omega)

def audit : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: xs, k :: ks => row x k && audit xs ks
  | _, _ => false

theorem audit_sound {xs ks : List ℕ} (h : audit xs ks = true) :
    ∀ x ∈ xs, Inside (f x) := by
  induction xs generalizing ks with
  | nil => simp
  | cons y ys ih =>
    cases ks with
    | nil => simp [audit] at h
    | cons k ks =>
      rw [audit, Bool.and_eq_true] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hy
      · exact row_sound h.1
      · exact ih h.2 _ hy

def exponents : List ℕ :=
  [200, 120, 280, 60, 516, 1212, 324, 608, 572, 180, 611, 420, 204, 1228,
   615, 204, 36, 1236, 174, 72, 280, 164, 84, 624, 138, 534, 500, 418,
   1258, 48, 420, 220, 180, 414, 60, 198, 40, 1276, 639, 60, 1282, 128,
   60, 644, 1290, 430, 36, 648, 216, 1300, 651, 84, 1306, 120, 198, 300,
   524, 438, 659, 660, 126, 260, 663, 442, 1210, 210, 44, 285, 204, 444,
   312, 268, 224, 630, 96, 20, 540, 638, 150, 680, 644, 12, 683, 1332,
   228, 1372, 100, 216, 588, 1380, 460, 276, 36, 462, 636, 99, 60, 630,
   699, 466, 660, 140, 66, 704, 328, 156, 564, 108, 210, 84, 711, 180,
   1426, 1428, 468, 716, 60, 478, 719, 130, 36, 136, 723, 66, 1450, 1452,
   48, 345, 1458, 486, 90, 292, 162, 168, 735, 490, 580, 210, 56, 740,
   1482, 180, 743, 744, 210, 1492, 132, 498, 1498, 234, 498, 84, 340, 502,
   755, 88, 100, 180, 105, 156, 1522, 60, 508, 690, 1530, 36, 612, 364,
   54, 66, 771, 204, 24, 1548, 230, 776, 620, 516, 779, 111, 260, 156,
   783, 522, 1570, 660, 60, 738, 1578, 120, 791, 316, 506, 678, 252, 522,
   140, 1596, 60, 800, 228, 212, 803, 804, 534, 1612, 72, 210, 1618, 1620,
   540, 300, 1626, 180, 348, 385, 108, 1636, 740, 546, 780, 276, 180, 48,
   252, 252, 660, 828, 78, 150, 831, 36, 1666, 1668, 556, 357, 660, 84,
   396, 820, 120, 168, 120, 562, 396, 1692, 56, 848, 1698, 162, 780, 60,
   284, 1708, 812, 570, 588, 200, 570, 860, 1722, 220, 780, 36, 288, 1732,
   692, 96, 828, 1740, 246, 348, 1746, 260, 408, 876, 36, 750, 879, 586,
   420, 176, 90, 420, 330, 588, 140, 888, 296, 204, 891, 24, 1786, 1788,
   198, 810, 716, 598, 384, 900, 300, 684, 276, 198, 1810, 252, 220, 429,
   424, 606, 911, 180, 84, 870, 915, 276, 732, 830, 612, 393, 144, 60,
   923, 1806, 308, 216, 156, 618, 780, 1860, 594, 372, 1866, 132, 935, 936,
   500, 1876, 939, 90, 804, 84, 72, 944, 60, 630, 756, 135, 210, 1900,
   860, 252, 1906, 902, 84, 956, 764, 630, 900, 56, 320, 60, 460, 642,
   1930, 1932, 84, 444, 276, 646, 924, 388, 290, 1948, 975, 30, 88, 306,
   652, 468, 300, 260, 420, 890, 36, 1972, 780, 658, 1978, 282, 660, 396,
   1986, 24, 180, 996, 36, 1996, 999, 308, 2002, 200, 222, 420, 2010, 60,
   60, 1008, 336, 966, 408, 540, 2026, 2028, 676, 954, 180, 48, 1019, 156,
   678, 204, 44, 682, 876, 2052, 68, 440, 140, 228, 1031, 348, 156, 2068,
   108, 690, 820, 330, 90, 1040, 2082, 276, 1043, 1044, 40, 132, 836, 348,
   2098, 190, 700, 420, 42, 36, 1055, 1056, 276, 252, 324, 300, 480, 200,
   708, 1064, 2130, 234, 60, 1068, 330, 2140, 1071, 60, 504, 306, 714, 1076,
   860, 718, 504, 1080, 102, 216, 980, 120, 996, 260, 140, 465, 2178, 726,
   1044, 396, 1458, 990, 156, 168, 876, 2028, 732, 105, 2202, 84, 1103, 1081,
   330, 2212, 884, 738, 948, 2220, 36, 220, 520, 742, 528, 420, 148, 2236,
   1119, 738, 2242, 224, 318, 516, 2250, 750, 20, 180, 750, 72, 180, 300,
   2266, 2268, 756, 1136, 60, 330, 1092, 1140, 380, 228, 1143, 108, 1092, 2292,
   72, 1148, 990, 348, 483, 460, 384, 2308, 1155, 384, 924, 330, 772, 210,
   1100, 60, 1068, 136, 36, 2332, 932, 180, 2338, 2340, 70, 132, 2346, 756,
   1175, 180, 156, 2356, 168, 786, 552, 420, 786, 561, 2370, 168, 900, 1188,
   60, 2380, 1191, 156, 30, 2388, 796, 1196, 956, 184, 1199, 1029, 180, 804,
   240, 1220, 36, 1236, 1170, 838, 396, 36, 308, 408, 132, 876, 60, 573,
   60, 250, 2796, 946, 948, 1428, 966, 492, 2916, 296, 396, 108, 468, 3036,
   84, 3060, 162, 1038, 348, 60, 255, 420, 492, 231, 3252, 1090, 100, 805,
   676, 546, 264, 162, 156, 60, 3422, 498, 396, 252, 3612, 280, 522, 3660,
   3732, 414, 180, 60, 180, 772, 216, 524, 1318, 476, 1210, 132, 4020, 96,
   2028, 820, 588, 168, 1398, 4260, 1426, 4356, 440, 580, 2220, 210, 132, 642,
   1510, 348, 780, 162, 620, 1558, 75, 684, 1570, 430, 1518, 280, 552, 306,
   3036, 3060, 1300, 1332, 680, 3660, 1492, 840, 4260, 4356]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem verified : audit (List.range' 601 600 ++ fringe) exponents = true := by
  decide +kernel

theorem closed {n : ℕ} (hn : Inside n) : Inside (f n) := by
  by_cases low : n ≤ 600
  · left
    by_cases h : n = 0
    · subst n
      exact (Nat.le_of_dvd (Nat.totient_pos.mpr (by decide : 0 < 2*0+1))
        (f_dvd_totient 0)).trans (by simp)
    · exact (f_le_two_mul (n := n) (by omega)).trans (by omega)
  apply audit_sound verified
  rcases hn with hi | out
  · exact List.mem_append_left _ (List.mem_range'.mpr ⟨n-601, by omega, by omega⟩)
  · exact List.mem_append_right _ out

theorem bounded {n : ℕ} (hn : Inside n) (t : ℕ) : f^[t] n ≤ 4356 := by
  have inv : Inside (f^[t] n) := by
    induction t with
    | zero => exact hn
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact closed ih
  have le : ∀ v ∈ fringe, v ≤ 4356 := by decide +kernel
  exact inv.elim (fun h => h.trans (by decide)) (le _)

/-- This also handles starts above the cutoff that reach the invariant. -/
theorem periodic_of_entry (n t : ℕ) (h : Inside (f^[t] n)) :
    ∃ N p : ℕ, 0 < p ∧ ∀ m ≥ N, f^[m+p] n = f^[m] n := by
  obtain ⟨N,p,hp,e⟩ := eventually_periodic_of_bounded _ ⟨4356,bounded h⟩
  refine ⟨N+t,p,hp,fun m hm => ?_⟩
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ m by omega)
  rw [show t+v+p = v+p+t by omega, show t+v = v+t by omega,
    Function.iterate_add_apply, Function.iterate_add_apply f v t]
  exact e v (by omega)

end Orbit176187

theorem OMA.solution : OMA.R_oeis_a176187_R4_H1_R1_H2_R1_H2_R1.H1 := by
  intro n _ hn
  refine ⟨4356, fun m _ => ?_⟩
  simpa only [Function.iterate_succ_apply'] using
    Orbit176187.bounded (n := n) (Or.inl hn) (m+1)
