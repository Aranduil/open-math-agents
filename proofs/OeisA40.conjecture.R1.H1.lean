import OMAReductions.R_OeisA40_conjecture_R1
import Mathlib
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 50000 in
section

/-! The segmented prime sieve is adapted from
and the table for the first
fifty prime gaps is from proofs/Firoozbakht.firoozbakht_conjecture.R1.H1.lean
-/

namespace ColtonSieve

open Finset

/-- The first entries of a periodic mask have no gaps in units of its stride. -/
def pulses (step len : Nat) : Nat :=
  ((2 ^ step) ^ len - 1) / (2 ^ step - 1)

lemma pulses_succ {step : Nat} (hs : 0 < step) (len : Nat) :
    pulses step (len+1) = (pulses step len <<< step) ||| 1 := by
  have hbase : 2 ≤ (2 : Nat)^step := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 1 ≤ step by omega)
  unfold pulses
  rw [← Nat.geomSum_eq hbase, ← Nat.geomSum_eq hbase, geom_sum_succ]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (show 1 < (2 : Nat)^step by omega)]
  rw [Nat.shiftLeft_eq, Nat.mul_comm]

theorem pulses_bit {step : Nat} (hs : 0 < step) (len i : Nat) :
    (pulses step len).testBit i = true ↔ ∃ j < len, i = step * j := by
  induction len generalizing i with
  | zero => simp [pulses]
  | succ len ih =>
    rw [pulses_succ hs, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro (⟨hi, j, hj, h⟩ | rfl)
      · refine ⟨j+1, by omega, ?_⟩
        rw [Nat.mul_succ]
        omega
      · exact ⟨0, by omega, by simp⟩
    · rintro ⟨j, hj, h⟩
      cases j with
      | zero => exact Or.inr (by simpa using h)
      | succ j =>
        rw [Nat.mul_succ] at h
        exact Or.inl ⟨by omega, j, by omega, by omega⟩

/-- Offset from the segment start to the first multiple of p. -/
def phase (lo p : Nat) : Nat := p * ((lo+p-1)/p) - lo

lemma phase_bounds {p : Nat} (hp : 0 < p) (lo : Nat) :
    phase lo p < p ∧ p ∣ lo + phase lo p := by
  have hmod := Nat.mod_lt (lo+p-1) hp
  have hdiv := Nat.mod_add_div (lo+p-1) p
  unfold phase
  constructor
  · omega
  · refine ⟨(lo+p-1)/p, ?_⟩
    omega

lemma divides_phase {p : Nat} (hp : 0 < p) (lo i : Nat) :
    p ∣ lo+i ↔ ∃ j, i = phase lo p + p*j := by
  have ⟨hbound, q, hq⟩ := phase_bounds hp lo
  constructor
  · rintro ⟨r, hr⟩
    have hqr : q ≤ r := by
      by_contra! h
      have hm := Nat.mul_le_mul_left p (show r+1 ≤ q by omega)
      rw [Nat.mul_succ] at hm
      omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hqr
    rw [Nat.mul_add] at hr
    exact ⟨j, by omega⟩
  · rintro ⟨j, rfl⟩
    refine ⟨q+j, ?_⟩
    rw [Nat.mul_add]
    omega

/-- Bit zero describes lo. Wider bit positions reserve unused bits for digit sums. -/
def progressionMask (width lo len p : Nat) : Nat :=
  pulses (width*p) (len/p+1) <<< (width * phase lo p)

lemma progression_bit {width p : Nat} (hw : 0 < width) (hp : 0 < p)
    (lo len i : Nat) (hi : i < len) :
    (progressionMask width lo len p).testBit (width*i) = true ↔ p ∣ lo+i := by
  rw [progressionMask, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    pulses_bit (Nat.mul_pos hw hp), divides_phase hp]
  constructor
  · rintro ⟨hle, j, _, he⟩
    have hle' : phase lo p ≤ i := Nat.le_of_mul_le_mul_left hle hw
    have he' : width * (i-phase lo p) = width * (p*j) := by
      simpa only [Nat.mul_sub, Nat.mul_assoc] using he
    exact ⟨j, by have := Nat.eq_of_mul_eq_mul_left hw he'; omega⟩
  · rintro ⟨j, rfl⟩
    have hj : j < len/p+1 := by
      have h : p*j ≤ len := by omega
      exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm] using h))
    refine ⟨Nat.mul_le_mul_left _ (Nat.le_add_right _ _), j, hj, ?_⟩
    simp [Nat.mul_add, Nat.mul_assoc]

private lemma pulses_lt (step len : Nat) : pulses step len < 2^(step*len) := by
  unfold pulses
  rw [Nat.pow_mul]
  have hp : 0 < (2^step : Nat)^len := by positivity
  exact (Nat.div_le_self _ _).trans_lt (by omega)

private def encoded (width len : Nat) (f : Nat → Bool) : Nat :=
  ∑ i ∈ range len, if f i then 2^(width*i) else 0

private lemma encoded_bound {width len : Nat} (hw : 0 < width) (f : Nat → Bool) :
    encoded width len f < 2^(width*len) := by
  have h2 : 2 ≤ (2 : Nat)^width := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 1 ≤ width by omega)
  refine lt_of_le_of_lt ?_ (pulses_lt width len)
  unfold pulses encoded
  rw [← Nat.geomSum_eq h2]
  refine sum_le_sum fun i hi => ?_
  rw [← Nat.pow_mul]
  split <;> simp

private lemma encoded_bit {width : Nat} (hw : 0 < width) (len i : Nat) (f : Nat → Bool) :
    (encoded width len f).testBit i = true ↔ ∃ j < len, i = width*j ∧ f j = true := by
  induction len generalizing i with
  | zero => simp [encoded]
  | succ len ih =>
    have hsplit : encoded width (len+1) f =
        (((f len).toNat <<< (width*len)) ||| encoded width len f) := by
      rw [← Nat.shiftLeft_add_eq_or_of_lt (encoded_bound hw f)]
      unfold encoded
      rw [sum_range_succ, Nat.add_comm]
      cases h : f len <;> simp [Nat.shiftLeft_eq]
    rw [hsplit, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (⟨hi,hbit⟩ | ⟨j,hj,he,hf⟩)
      · have h : f len = true := by
          cases h : f len <;> simp [h] at hbit ⊢
        have he : i = width*len := by
          rw [h] at hbit
          change (1 : Nat).testBit (i-width*len) = true at hbit
          have hz := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hbit
          omega
        exact ⟨len, by omega, he, h⟩
      · exact ⟨j, by omega, he, hf⟩
    · rintro ⟨j,hj,he,hf⟩
      by_cases h : j = len
      · subst j
        rw [he, hf]
        simp
      · exact Or.inr ⟨j, by omega, he, hf⟩

private lemma encoded_mod {width len : Nat} (hw : 2 ≤ width)
    (hlen : len < 2^width-1) (f : Nat → Bool) :
    encoded width len f % (2^width-1) = ∑ i ∈ range len, (f i).toNat := by
  let b : Nat := 2^width
  have hb : 4 ≤ b := by
    simpa [b] using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hw
  have hm : b ≡ 1 [MOD b-1] := by
    have he : b-1+1 = b := by omega
    calc
      b = b-1+1 := he.symm
      _ ≡ 0+1 [MOD b-1] := (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (b-1))).add_right 1
  have hrel : encoded width len f ≡ (∑ i ∈ range len, (f i).toNat) [MOD b-1] := by
    induction len with
    | zero => simp [encoded, Nat.ModEq]
    | succ len ih =>
      have hi : encoded width len f ≡ (∑ i ∈ range len, (f i).toNat) [MOD b-1] :=
        ih (by omega)
      unfold encoded at *
      rw [sum_range_succ, sum_range_succ]
      apply hi.add
      cases hf : f len
      · simp [Nat.ModEq]
      · simp only [if_true, Bool.toNat_true]
        rw [Nat.pow_mul]
        have hp := hm.pow len
        simpa [b] using hp
  have hs : (∑ i ∈ range len, (f i).toNat) ≤ len := by
    calc
      _ ≤ ∑ i ∈ range len, (1:Nat) := sum_le_sum <| fun i hi => by cases f i <;> decide
      _ = len := by simp
  unfold Nat.ModEq at hrel
  exact hrel.trans (Nat.mod_eq_of_lt (hs.trans_lt hlen))

private def eligibleDivisors : List Nat :=
  (List.range 10002).filter (fun p => decide (2 ≤ p ∧ (p ≤ 64 ∨ Nat.Coprime p (Nat.factorial 64))))

private def smallDivisors : List Nat := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4489, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4757, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4891, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5041, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5183, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5293, 5297, 5303, 5309, 5323, 5329, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5561, 5563, 5569, 5573, 5581, 5591, 5609, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5767, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5893, 5897, 5903, 5923, 5927, 5939, 5953, 5963, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6059, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6241, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6319, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6497, 6499, 6521, 6529, 6547, 6551, 6553, 6557, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6767, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6887, 6889, 6899, 6901, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7031, 7039, 7043, 7057, 7069, 7079, 7081, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7169, 7171, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7303, 7307, 7309, 7313, 7321, 7331, 7333, 7349, 7351, 7369, 7373, 7387, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7519, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7571, 7573, 7577, 7583, 7589, 7591, 7597, 7603, 7607, 7621, 7639, 7643, 7649, 7663, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7739, 7741, 7753, 7757, 7759, 7789, 7793, 7811, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7921, 7927, 7933, 7937, 7949, 7951, 7957, 7963, 7979, 7993, 8009, 8011, 8017, 8023, 8039, 8051, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8137, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8249, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8383, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8453, 8461, 8467, 8501, 8509, 8513, 8521, 8527, 8537, 8539, 8543, 8549, 8563, 8573, 8581, 8597, 8599, 8609, 8611, 8623, 8627, 8629, 8633, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8777, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8881, 8887, 8893, 8923, 8927, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8989, 8999, 9001, 9007, 9011, 9013, 9017, 9029, 9041, 9043, 9047, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9167, 9173, 9179, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9271, 9277, 9281, 9283, 9293, 9301, 9311, 9313, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9379, 9391, 9397, 9403, 9409, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9523, 9533, 9539, 9547, 9551, 9563, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9701, 9719, 9721, 9727, 9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9797, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9869, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973, 9983, 9991, 10001]

private theorem smallDivisors_eq : smallDivisors = eligibleDivisors := by decide +kernel

private lemma mem_smallDivisors {p : Nat} :
    p ∈ smallDivisors ↔ p < 10002 ∧ 2 ≤ p ∧ (p ≤ 64 ∨ Nat.Coprime p (Nat.factorial 64)) := by
  rw [smallDivisors_eq, eligibleDivisors, List.mem_filter, List.mem_range, decide_eq_true_eq]

private lemma prime_mem_smallDivisors {p : Nat} (hp : p.Prime) (hb : p < 10002) :
    p ∈ smallDivisors := by
  refine mem_smallDivisors.mpr ⟨hb,hp.two_le,?_⟩
  by_cases h : p ≤ 64
  · exact Or.inl h
  · exact Or.inr (hp.coprime_factorial_of_lt (by omega))

private def properMask (width lo len p : Nat) : Nat :=
  progressionMask width lo len p ^^^
    (if lo ≤ p ∧ p < lo+len then (1 : Nat) <<< (width*(p-lo)) else 0)

private lemma properMask_bit {width lo len p i : Nat} (hw : 0 < width) (hp : 0 < p)
    (hi : i < len) :
    (properMask width lo len p).testBit (width*i) = true ↔ p ∣ lo+i ∧ p ≠ lo+i := by
  have singleton :
      (if lo ≤ p ∧ p < lo+len then (1 : Nat) <<< (width*(p-lo)) else 0).testBit
        (width*i) = true ↔ p = lo+i := by
    split
    · next h =>
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro ⟨hle,hzero⟩
        have he : width*i = width*(p-lo) := by omega
        have hi := Nat.eq_of_mul_eq_mul_left hw he
        omega
      · intro he
        have hi : p-lo = i := by omega
        simp [hi]
    · next h =>
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]
      omega
  unfold properMask
  rw [Nat.testBit_xor]
  by_cases h : p = lo+i
  · have hm := (progression_bit hw hp lo len i hi).mpr (h ▸ (dvd_rfl : p ∣ p))
    rw [hm, singleton.mpr h]
    simp [h]
  · have hs : (if lo ≤ p ∧ p < lo+len then (1 : Nat) <<< (width*(p-lo)) else 0).testBit
          (width*i) = false := Bool.eq_false_iff.mpr (h ∘ singleton.mp)
    rw [hs, Bool.xor_false, progression_bit hw hp lo len i hi]
    simp [h]

private def rejectMask (width lo len : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => (properMask width lo len p) ||| rejectMask width lo len ps

private lemma rejectMask_bit {width lo len i : Nat} (hw : 0 < width) (hi : i < len)
    (ps : List Nat) (hps : ∀ p ∈ ps, 0 < p) :
    (rejectMask width lo len ps).testBit (width*i) = true ↔ ∃ p ∈ ps, p ∣ lo+i ∧ p ≠ lo+i := by
  induction ps with
  | nil => simp [rejectMask]
  | cons p ps ih =>
    rw [rejectMask, Nat.testBit_or, Bool.or_eq_true, properMask_bit hw (hps p (by simp)) hi,
      ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))]
    simp only [List.mem_cons]
    constructor
    · rintro (hp | ⟨q,hq,hd⟩)
      · exact ⟨p, Or.inl rfl, hp⟩
      · exact ⟨q, Or.inr hq, hd⟩
    · rintro ⟨q,rfl | hq, hd⟩
      · exact Or.inl hd
      · exact Or.inr ⟨q,hq,hd⟩

private def intervalDivisors (limit : Nat) : List Nat :=
  smallDivisors.filter (fun p => decide (p^2 < limit))

private lemma mem_intervalDivisors {limit p : Nat} :
    p ∈ intervalDivisors limit ↔ p ∈ smallDivisors ∧ p^2 < limit := by
  rw [intervalDivisors, List.mem_filter, decide_eq_true_eq]

private lemma no_small_factor {n limit : Nat} (hlo : 2 ≤ n) (hn : n < limit) (hhi : limit ≤ 100020001) :
    (¬ ∃ p ∈ intervalDivisors limit, p ∣ n ∧ p ≠ n) ↔ n.Prime := by
  constructor
  · intro h
    by_contra hnot
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnot
    have hmin : n.minFac < 10002 := by
      by_contra! h
      have := Nat.pow_le_pow_left h 2
      norm_num at this
      omega
    exact h ⟨n.minFac, mem_intervalDivisors.mpr ⟨prime_mem_smallDivisors hp hmin, hs.trans_lt hn⟩, n.minFac_dvd,
      ne_of_lt ((Nat.not_prime_iff_minFac_lt hlo).mp hnot)⟩
  · intro h hn
    obtain ⟨p, hp, hd, hne⟩ := hn
    obtain ⟨hbound,hp,_⟩ := mem_smallDivisors.mp (mem_intervalDivisors.mp hp).1
    exact hne ((Nat.dvd_prime_two_le h hp).mp hd)

private def liveMask (width lo len : Nat) : Nat :=
  let box := pulses width len
  box ^^^ (box &&& rejectMask width lo len (intervalDivisors (lo+len)))

private lemma liveMask_eq {width lo len : Nat} (hw : 0 < width)
    (hlo : 2 ≤ lo) (hhi : lo+len ≤ 100020001) :
    liveMask width lo len = encoded width len (fun i => decide ((lo+i).Prime)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have he :
      (liveMask width lo len).testBit j = true ↔
        ∃ i < len, j = width*i ∧ (lo+i).Prime := by
    unfold liveMask
    rw [Nat.testBit_xor, Nat.testBit_and]
    cases h : (pulses width len).testBit j
    · simp only [Bool.false_and, Bool.false_xor, Bool.false_eq_true, false_iff]
      rintro ⟨i, hi, hj, _⟩
      have htrue := (pulses_bit hw len j).mpr ⟨i,hi,hj⟩
      rw [h] at htrue
      cases htrue
    · simp only [Bool.true_and, Bool.true_xor]
      obtain ⟨i,hi,rfl⟩ := (pulses_bit hw len j).mp h
      have hit := rejectMask_bit (lo := lo) hw hi (intervalDivisors (lo+len))
          (fun p hp => Nat.lt_of_lt_of_le (by decide : 0 < 2) (mem_smallDivisors.mp (mem_intervalDivisors.mp hp).1).2.1)
      have hbool :
          (!(rejectMask width lo len (intervalDivisors (lo+len))).testBit (width*i)) = true ↔
          (rejectMask width lo len (intervalDivisors (lo+len))).testBit (width*i) = false := by
        cases (rejectMask width lo len (intervalDivisors (lo+len))).testBit (width*i) <;> decide
      have hnn : (rejectMask width lo len (intervalDivisors (lo+len))).testBit (width*i) = false
          ↔ ¬ ∃ p ∈ intervalDivisors (lo+len), p ∣ lo+i ∧ p ≠ lo+i := by
        rw [← Bool.not_eq_true, hit]
      rw [hbool, hnn, no_small_factor (by omega) (by omega) hhi]
      constructor
      · intro hp
        exact ⟨i,hi,rfl,hp⟩
      · rintro ⟨k,hk,hik,hp⟩
        have heq := Nat.eq_of_mul_eq_mul_left hw hik
        simpa only [heq] using hp
  apply Bool.eq_iff_iff.mpr
  rw [he, encoded_bit hw]
  simp only [decide_eq_true_eq]

/-- Unwidened packed prime flags for a segment starting at two or later. -/
def primeMask (lo len : Nat) : Nat := liveMask 1 lo len

theorem primeMask_bit {lo len i : Nat} (hlo : 2 ≤ lo) (hhi : lo+len ≤ 100020001)
    (hi : i < len) : (primeMask lo len).testBit i = true ↔ (lo+i).Prime := by
  unfold primeMask
  rw [liveMask_eq (by decide) hlo hhi, encoded_bit (by decide : 0 < 1)]
  simp only [one_mul, decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,rfl,hp⟩
    exact hp
  · intro h
    exact ⟨i,hi,rfl,h⟩

end ColtonSieve

def OMA.FirR1H1.L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233]

/-- Each table entry is prime and is preceded by exactly its index many primes. -/
lemma OMA.FirR1H1.table : ∀ i < 51,
    Nat.Prime (OMA.FirR1H1.L.getD i 0) ∧ Nat.count Nat.Prime (OMA.FirR1H1.L.getD i 0) = i := by
  decide +kernel

/-- The integer form of the inequality on the table. -/
lemma OMA.FirR1H1.ineq : ∀ n < 50,
    (OMA.FirR1H1.L.getD (n + 1) 0) ^ (n + 1) < (OMA.FirR1H1.L.getD n 0) ^ (n + 2) := by
  decide +kernel

namespace OrdowskiGaps

open Finset
private def fastPow2 (n : Nat) : Nat := 2 ^ n

private lemma fastPow2_eq {n : ℕ} (hn : n < 2 ^ 25) : fastPow2 n = 2 ^ n := by
  rfl

/-! ## Base-B digit extraction and bit testing -/

private lemma sum_pow_lt {B : ℕ} (hB : 2 ≤ B) : ∀ (r : ℕ) (c : ℕ → ℕ),
    (∀ j < r, c j < B) → ∑ j ∈ Finset.range r, c j * B ^ j < B ^ r
  | 0, _, _ => by simp
  | r + 1, c, hc => by
    rw [Finset.sum_range_succ]
    have ih := sum_pow_lt hB r c (fun j hj => hc j (by omega))
    have hcr : c r + 1 ≤ B := hc r (by omega)
    calc (∑ j ∈ Finset.range r, c j * B ^ j) + c r * B ^ r
      _ < B ^ r + c r * B ^ r := Nat.add_lt_add_right ih _
      _ = (c r + 1) * B ^ r := by ring
      _ ≤ B * B ^ r := Nat.mul_le_mul_right _ hcr
      _ = B ^ (r + 1) := by ring

private lemma digit_extract {B : ℕ} (hB : 2 ≤ B) (r : ℕ) (c : ℕ → ℕ)
    (hc : ∀ j < r, c j < B) (j : ℕ) (hj : j < r) :
    (∑ i ∈ Finset.range r, c i * B ^ i) / B ^ j % B = c j := by
  have hsplit : ∑ i ∈ Finset.range r, c i * B ^ i =
      (∑ i ∈ Finset.range j, c i * B ^ i) +
      c j * B ^ j +
      (∑ i ∈ Finset.range (r - j - 1), c (j + 1 + i) * B ^ i) * B ^ (j + 1) := by
    have hr1 : r = j + (r - j) := by omega
    have hr2 : r - j = 1 + (r - j - 1) := by omega
    conv_lhs => rw [hr1, Finset.sum_range_add, hr2, Finset.sum_range_add]
    simp only [Finset.sum_range_one, add_zero]
    rw [← add_assoc]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have : j + (1 + i) = j + 1 + i := by omega
    rw [this, pow_add]
    ring
  rw [hsplit]
  have hlt : ∑ i ∈ Finset.range j, c i * B ^ i < B ^ j :=
    sum_pow_lt hB j c (fun i hi => hc i (by omega))
  have hBj_pos : 0 < B ^ j := pow_pos (by omega) j
  have hrew : (∑ i ∈ Finset.range j, c i * B ^ i) + c j * B ^ j +
      (∑ i ∈ Finset.range (r - j - 1), c (j + 1 + i) * B ^ i) * B ^ (j + 1) =
      (∑ i ∈ Finset.range j, c i * B ^ i) +
      (c j + (∑ i ∈ Finset.range (r - j - 1), c (j + 1 + i) * B ^ i) * B) * B ^ j := by
    rw [pow_succ]; ring
  rw [hrew, Nat.add_mul_div_right _ _ hBj_pos, Nat.div_eq_of_lt hlt, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hc j hj)]

private lemma geom_sum_base {B : ℕ} (hB : 2 ≤ B) : ∀ r : ℕ,
    (∑ j ∈ Finset.range r, (B - 1) * B ^ j) = B ^ r - 1
  | 0 => by simp
  | r + 1 => by
    rw [Finset.sum_range_succ, geom_sum_base hB r]
    have h1 : 1 ≤ B ^ r := Nat.one_le_pow r B (by omega)
    have h3 : 1 ≤ B ^ (r + 1) := Nat.one_le_pow (r + 1) B (by omega)
    zify [h1, show 1 ≤ B by omega, h3]
    rw [pow_succ]; ring

private lemma geom_sum_pow2 (p : ℕ) (hp : 1 ≤ p) : ∀ r : ℕ,
    (∑ k ∈ Finset.range r, 2 ^ (k * p)) * (2 ^ p - 1) = 2 ^ (p * r) - 1
  | 0 => by simp
  | r + 1 => by
    rw [Finset.sum_range_succ, add_mul, geom_sum_pow2 p hp r]
    have h1 : 1 ≤ 2 ^ (p * r) := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by omega)
    have h3 : 1 ≤ 2 ^ (p * (r + 1)) := Nat.one_le_pow _ _ (by omega)
    zify [h1, h2, h3]
    rw [show p * (r + 1) = p * r + p by ring, pow_add, mul_comm r p]; ring

/-! ## Sieve bitmask specification -/

private def swarStep (allOnes : Nat) (k : Nat) (x : Nat) : Nat :=
  let w := fastPow2 k
  let mask := allOnes / (fastPow2 w + 1)
  (x &&& mask) + ((x >>> w) &&& mask)

private def swarLoop (allOnes : Nat) : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | fuel + 1, k, x => swarLoop allOnes fuel (k + 1) (swarStep allOnes k x)

private def swarPopcount (d : Nat) (x : Nat) : Nat :=
  let allOnes := fastPow2 (fastPow2 d) - 1
  swarLoop allOnes d 0 x

private def bitCount (x lo len : ℕ) : ℕ :=
  #{i ∈ Finset.Ico lo (lo + len) | x.testBit i = true}

private lemma bitCount_le (x lo len : ℕ) : bitCount x lo len ≤ len := by
  calc bitCount x lo len ≤ (Finset.Ico lo (lo + len)).card := Finset.card_filter_le _ _
    _ = len := by rw [Nat.card_Ico]; omega

private lemma bitCount_add (x lo a b : ℕ) :
    bitCount x lo (a + b) = bitCount x lo a + bitCount x (lo + a) b := by
  unfold bitCount
  have hsplit : Finset.Ico lo (lo + (a + b)) = Finset.Ico lo (lo + a) ∪ Finset.Ico (lo + a) (lo + a + b) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico lo (lo + a)) (Finset.Ico (lo + a) (lo + a + b)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hdisj)]

private lemma swarMask_eq {d k : ℕ} (hk : k < d) (_hd : 2 ^ d < 2 ^ 25) :
    (2 ^ (2 ^ d) - 1) / (2 ^ (2 ^ k) + 1) =
      ∑ j ∈ Finset.range (2 ^ (d - k - 1)), (2 ^ (2 ^ k) - 1) * (2 ^ (2 ^ (k + 1))) ^ j := by
  set w := 2 ^ k
  set m := 2 ^ (d - k - 1)
  have h2w : 2 ^ (k + 1) = 2 * w := by dsimp [w]; ring
  have hdim : 2 * w * m = 2 ^ d := by
    dsimp [w, m]
    rw [← pow_succ', ← pow_add]
    congr 1; omega
  have hB : 2 ≤ 2 ^ (2 * w) := by
    have hw1 : 1 ≤ w := Nat.one_le_pow k 2 (by omega)
    have : 2 ^ 1 ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hgeom := geom_sum_base hB m
  have hpow_m : (2 ^ (2 * w)) ^ m = 2 ^ (2 ^ d) := by
    rw [← pow_mul, hdim]
  rw [hpow_m] at hgeom
  have hmul : (∑ j ∈ Finset.range m, (2 ^ w - 1) * (2 ^ (2 * w)) ^ j) * (2 ^ w + 1) =
      2 ^ (2 ^ d) - 1 := by
    rw [Finset.sum_mul, ← hgeom]
    apply Finset.sum_congr rfl
    intro j _
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ 2 ^ (2 * w) := Nat.one_le_pow _ _ (by omega)
    zify [h1, h2]
    rw [show 2 * w = w + w by ring, pow_add]; ring
  have hden_pos : 0 < 2 ^ w + 1 := by positivity
  rw [h2w, ← hmul, Nat.mul_div_cancel _ hden_pos]

private lemma land_swarMask_eq {d k x : ℕ} (hk : k < d) (hd : 2 ^ d < 2 ^ 25) (hx : x < 2 ^ (2 ^ d)) :
    x &&& ((2 ^ (2 ^ d) - 1) / (2 ^ (2 ^ k) + 1)) =
      ∑ j ∈ Finset.range (2 ^ (d - k - 1)),
        ((x / 2 ^ (2 * j * 2 ^ k)) % 2 ^ (2 ^ k)) * (2 ^ (2 ^ (k + 1))) ^ j := by
  set w := 2 ^ k
  set m := 2 ^ (d - k - 1)
  have hw_pos : 1 ≤ w := Nat.one_le_pow k 2 (by omega)
  have h2w : 2 ^ (k + 1) = 2 * w := by dsimp [w]; ring
  have hdim : 2 * w * m = 2 ^ d := by
    dsimp [w, m]; rw [← pow_succ', ← pow_add]; congr 1; omega
  have hmask := swarMask_eq hk hd
  -- Prove equality by extensionality on testBit!
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, hmask]
  by_cases hi : i < 2 ^ d
  · set q := i / (2 * w)
    set r := i % (2 * w)
    have hq_lt : q < m := by
      have : i < m * (2 * w) := by linarith
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr this
    have hr_lt : r < 2 * w := Nat.mod_lt i (by omega)
    have hi_eq : i = q * (2 * w) + r := (Nat.div_add_mod' i (2 * w)).symm
    have hB : 2 ≤ 2 ^ (2 * w) := by
      have : 2 ^ 1 ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    -- Helper: testBit i of ∑ j < m, f j * (2^(2w))^j = (f q).testBit r!
    have hsum_tb : ∀ (f : ℕ → ℕ), (∀ j < m, f j < 2 ^ (2 * w)) →
        (∑ j ∈ Finset.range m, f j * (2 ^ (2 * w)) ^ j).testBit i = (f q).testBit r := by
      intro f hf
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hpow_i : 2 ^ i = (2 ^ (2 * w)) ^ q * 2 ^ r := by
        conv_lhs => rw [hi_eq]
        rw [pow_add, ← pow_mul, mul_comm (2 * w) q]
      rw [hpow_i, ← Nat.div_div_eq_div_mul]
      set Q := (∑ j ∈ Finset.range m, f j * (2 ^ (2 * w)) ^ j) / (2 ^ (2 * w)) ^ q
      have hQ_mod : Q % 2 ^ (2 * w) = f q := digit_extract hB m f hf q hq_lt
      have hQ_split : Q = (Q / 2 ^ (2 * w)) * 2 ^ (2 * w) + f q := by
        rw [← hQ_mod, mul_comm]; exact (Nat.div_add_mod Q (2 ^ (2 * w))).symm
      have hdiv2 : Q / 2 ^ r = (Q / 2 ^ (2 * w)) * 2 ^ (2 * w - r) + f q / 2 ^ r := by
        conv_lhs => rw [hQ_split]
        have h2p : 2 ^ (2 * w) = 2 ^ (2 * w - r) * 2 ^ r := by rw [← pow_add]; congr 1; omega
        have hrew : (Q / 2 ^ (2 * w)) * 2 ^ (2 * w) + f q =
            2 ^ r * ((Q / 2 ^ (2 * w)) * 2 ^ (2 * w - r)) + f q := by rw [h2p]; ring
        rw [hrew, Nat.mul_add_div (pow_pos (by omega) _)]
      rw [hdiv2]
      obtain ⟨t, ht⟩ : 2 ∣ 2 ^ (2 * w - r) := dvd_pow_self 2 (by omega)
      rw [ht, show (Q / 2 ^ (2 * w)) * (2 * t) = 2 * ((Q / 2 ^ (2 * w)) * t) by ring, Nat.mul_add_mod]
    have hlt_pow : 2 ^ w < 2 ^ (2 * w) := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [h2w]
    rw [hsum_tb (fun _ => 2 ^ w - 1) (fun _ _ => by omega)]
    rw [hsum_tb (fun j => (x / 2 ^ (2 * j * w)) % 2 ^ w) (fun j _ => (Nat.mod_lt _ (pow_pos (by omega) _)).trans hlt_pow)]
    -- Now compare LHS: x.testBit i && (2^w - 1).testBit r  vs  RHS: ((x / 2^(2*q*w)) % 2^w).testBit r
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hrw : r < w
    · simp only [hrw, decide_true, Bool.and_true, Nat.testBit_mod_two_pow, Bool.true_and,
                 Nat.testBit_div_two_pow]
      congr 1; rw [hi_eq]; ring
    · simp only [hrw, decide_false, Bool.and_false, Nat.testBit_mod_two_pow, Bool.false_and]
  · -- i >= 2^d: both sides are < 2^(2^d), so testBit i = false!
    have hge : 2 ^ d ≤ i := by omega
    have hlhs_lt : x &&& (∑ j ∈ Finset.range m, (2 ^ w - 1) * (2 ^ (2 ^ (k + 1))) ^ j) < 2 ^ (2 ^ d) := by
      have : x &&& (∑ j ∈ Finset.range m, (2 ^ w - 1) * (2 ^ (2 ^ (k + 1))) ^ j) ≤ x :=
        Nat.and_le_left
      omega
    have hlt_pow : 2 ^ w < 2 ^ (2 * w) := Nat.pow_lt_pow_right (by omega) (by omega)
    have hrhs_lt : ∑ j ∈ Finset.range m,
        ((x / 2 ^ (2 * j * w)) % 2 ^ w) * (2 ^ (2 ^ (k + 1))) ^ j < 2 ^ (2 ^ d) := by
      rw [h2w]
      have hB : 2 ≤ 2 ^ (2 * w) := by
        have : 2 ^ 1 ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hs := sum_pow_lt hB m (fun j => (x / 2 ^ (2 * j * w)) % 2 ^ w)
        (fun j _ => (Nat.mod_lt _ (pow_pos (by omega) _)).trans hlt_pow)
      rwa [← pow_mul, hdim] at hs
    rw [← Nat.testBit_and]
    have h1 : (x &&& (∑ j ∈ Finset.range m, (2 ^ w - 1) * (2 ^ (2 ^ (k + 1))) ^ j)).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlhs_lt (Nat.pow_le_pow_right (by omega) hge))
    have h2 : (∑ j ∈ Finset.range m, ((x / 2 ^ (2 * j * w)) % 2 ^ w) * (2 ^ (2 ^ (k + 1))) ^ j).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hrhs_lt (Nat.pow_le_pow_right (by omega) hge))
    rw [h1, h2]

private lemma swarStep_spec {d k orig cur : ℕ} (hk : k < d) (hd : 2 ^ d < 2 ^ 25)
    (hcur_lt : cur < 2 ^ (2 ^ d))
    (hinv : ∀ j < 2 ^ (d - k), (cur / 2 ^ (j * 2 ^ k)) % 2 ^ (2 ^ k) = bitCount orig (j * 2 ^ k) (2 ^ k)) :
    let nxt := swarStep (2 ^ (2 ^ d) - 1) k cur
    nxt < 2 ^ (2 ^ d) ∧
    ∀ j < 2 ^ (d - (k + 1)),
      (nxt / 2 ^ (j * 2 ^ (k + 1))) % 2 ^ (2 ^ (k + 1)) = bitCount orig (j * 2 ^ (k + 1)) (2 ^ (k + 1)) := by
  set w := 2 ^ k
  set m := 2 ^ (d - k - 1)
  have hk25 : k < 2 ^ 25 := lt_of_lt_of_le (Nat.lt_two_pow_self) (by
    have : 2 ^ k ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hk.le
    omega)
  have hw25 : w < 2 ^ 25 := by
    have : 2 ^ k ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hk.le
    omega
  have h2w : 2 ^ (k + 1) = 2 * w := by dsimp [w]; ring
  have hdim : 2 * w * m = 2 ^ d := by
    dsimp [w, m]; rw [← pow_succ', ← pow_add]; congr 1; omega
  have hB : 2 ≤ 2 ^ (2 * w) := by
    have : 1 ≤ w := Nat.one_le_pow k 2 (by omega)
    have : 2 ^ 1 ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hshr_lt : cur >>> w < 2 ^ (2 ^ d) := by
    rw [Nat.shiftRight_eq_div_pow]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) hcur_lt
  have hstep_eq : swarStep (2 ^ (2 ^ d) - 1) k cur =
      ∑ j ∈ Finset.range m,
        (bitCount orig (j * (2 * w)) (2 * w)) * (2 ^ (2 * w)) ^ j := by
    unfold swarStep
    dsimp only
    rw [fastPow2_eq hk25, fastPow2_eq hw25]
    rw [land_swarMask_eq hk hd hcur_lt, land_swarMask_eq hk hd hshr_lt, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hj1 : 2 * j < 2 ^ (d - k) := by
      have : 2 ^ (d - k) = 2 * m := by dsimp [m]; rw [← pow_succ']; congr 1; omega
      omega
    have hj2 : 2 * j + 1 < 2 ^ (d - k) := by
      have : 2 ^ (d - k) = 2 * m := by dsimp [m]; rw [← pow_succ']; congr 1; omega
      omega
    have ha := hinv (2 * j) hj1
    have hb := hinv (2 * j + 1) hj2
    have hshr_div : (cur >>> w) / 2 ^ (2 * j * w) = cur / 2 ^ ((2 * j + 1) * w) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
      congr 2; ring
    rw [hshr_div, ha, hb, ← add_mul, h2w]
    congr 1
    have hlo : j * (2 * w) = 2 * j * w := by ring
    have hlo2 : 2 * j * w + w = (2 * j + 1) * w := by ring
    rw [hlo, show 2 * w = w + w by ring, bitCount_add, hlo2]
  have hlt_coeff : ∀ j < m, bitCount orig (j * (2 * w)) (2 * w) < 2 ^ (2 * w) := by
    intro j _
    calc bitCount orig (j * (2 * w)) (2 * w) ≤ 2 * w := bitCount_le _ _ _
      _ < 2 ^ (2 * w) := Nat.lt_two_pow_self
  dsimp only
  rw [hstep_eq]
  constructor
  · have hs := sum_pow_lt hB m (fun j => bitCount orig (j * (2 * w)) (2 * w)) hlt_coeff
    rwa [← pow_mul, hdim] at hs
  · intro j hj
    have hjm : j < m := by
      dsimp [m]; convert hj using 2; omega
    have hpow_j : 2 ^ (j * (2 * w)) = (2 ^ (2 * w)) ^ j := by
      rw [← pow_mul, mul_comm (2 * w) j]
    rw [h2w, hpow_j]
    exact digit_extract hB m (fun i => bitCount orig (i * (2 * w)) (2 * w)) hlt_coeff j hjm

private lemma swarLoop_spec (d : ℕ) (hd : 2 ^ d < 2 ^ 25) (orig : ℕ) :
    ∀ fuel k cur, fuel + k = d →
    cur < 2 ^ (2 ^ d) →
    (∀ j < 2 ^ (d - k), (cur / 2 ^ (j * 2 ^ k)) % 2 ^ (2 ^ k) = bitCount orig (j * 2 ^ k) (2 ^ k)) →
    swarLoop (2 ^ (2 ^ d) - 1) fuel k cur = bitCount orig 0 (2 ^ d)
  | 0, k, cur, hkd, hcur_lt, hinv => by
    have hk : k = d := by omega
    subst hk
    simp only [swarLoop]
    have h0 := hinv 0 (by simp)
    simp only [zero_mul, pow_zero, Nat.div_one] at h0
    rwa [Nat.mod_eq_of_lt hcur_lt] at h0
  | fuel + 1, k, cur, hkd, hcur_lt, hinv => by
    simp only [swarLoop]
    have hk : k < d := by omega
    obtain ⟨hnxt_lt, hnxt_inv⟩ := swarStep_spec hk hd hcur_lt hinv
    exact swarLoop_spec d hd orig fuel (k + 1) _ (by omega) hnxt_lt hnxt_inv

private lemma swarPopcount_eq {d x : ℕ} (hd : 2 ^ d < 2 ^ 25) (hx : x < 2 ^ (2 ^ d)) :
    swarPopcount d x = bitCount x 0 (2 ^ d) := by
  unfold swarPopcount
  have hd25 : d < 2 ^ 25 := lt_of_lt_of_le Nat.lt_two_pow_self hd.le
  rw [fastPow2_eq hd25, fastPow2_eq hd]
  apply swarLoop_spec d hd x d 0 x (by omega) hx
  intro j _
  have hIco : Finset.Ico j (j + 1) = {j} := by
    ext a; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  simp only [pow_zero, mul_one, pow_one, bitCount, hIco]
  by_cases htb : x.testBit j = true
  · have hmod : (x / 2 ^ j) % 2 = 1 := by
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at htb; exact htb
    rw [hmod, Finset.filter_singleton, if_pos htb, Finset.card_singleton]
  · have hmod : (x / 2 ^ j) % 2 = 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at htb
      omega
    rw [hmod, Finset.filter_singleton, if_neg htb, Finset.card_empty]

private abbrev Target (n : ℕ) : Prop := Real.log (Real.log (OeisA40.a (n+1) : ℝ)) -
  Real.log (Real.log (OeisA40.a n : ℝ)) < 1/(n:ℝ)

private theorem log_ratio {p q n : ℝ} (hp : 1<p) (hq : 1<q) (hn : 0<n)
    (ineq : n*Real.log q < (n+1)*Real.log p) :
    Real.log (Real.log q)-Real.log (Real.log p) < 1/n := by
  have u := Real.log_pos hp
  have v := Real.log_pos hq
  rw [← Real.log_div v.ne' u.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos v u)).trans_lt
  field_simp
  nlinarith

private theorem log_tangent {p q n : ℝ} (hp : 1<p) (hq : 1<q) (hn : 0<n)
    (bound : n*(q-p) < p*Real.log p) :
    Real.log (Real.log q)-Real.log (Real.log p) < 1/n := by
  have hpp : 0<p := by linarith
  have hqp : 0<q := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hqp hpp)
  rw [Real.log_div hqp.ne' hpp.ne'] at h
  have hmul := mul_le_mul_of_nonneg_left h hn.le
  have h' : n*(q/p-1)<Real.log p := by
    have ht : n*(q/p-1)*p < Real.log p*p := by
      calc n*(q/p-1)*p = n*(q-p) := by field_simp
           _ < Real.log p*p := by linarith
    exact lt_of_mul_lt_mul_right ht hpp.le
  apply log_ratio hp hq hn
  linarith

private noncomputable abbrev primeAt (k : ℕ) := Nat.nth Nat.Prime k
private lemma primeAt_prime (k : ℕ) : (primeAt k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

private theorem small {k : ℕ} (hk : k<50) : Target (k+1) := by
  have e (i : ℕ) (hi : i<51) : primeAt i = OMA.FirR1H1.L.getD i 0 := by
    obtain ⟨hp,hr⟩ := OMA.FirR1H1.table i hi
    have h := Nat.nth_count hp
    rw [hr] at h
    exact h
  have lt : primeAt (k+1)^(k+1) < primeAt k^(k+2) := by
    rw [e k (by omega),e (k+1) (by omega)]
    exact OMA.FirR1H1.ineq k hk
  have P : (1:ℝ)<primeAt k := by exact_mod_cast (primeAt_prime k).one_lt
  have Q : (1:ℝ)<primeAt (k+1) := by exact_mod_cast (primeAt_prime (k+1)).one_lt
  have lt' : (primeAt (k+1):ℝ)^(k+1) < (primeAt k:ℝ)^(k+2) := by exact_mod_cast lt
  have h := Real.log_lt_log (x:=(primeAt (k+1):ℝ)^(k+1)) (by positivity) lt'
  rw [Real.log_pow,Real.log_pow] at h
  push_cast at h
  change Real.log (Real.log (primeAt (k+1):ℝ))-Real.log (Real.log (primeAt k:ℝ)) < 1/((k+1:ℕ):ℝ)
  push_cast
  exact log_ratio P Q (by positivity) (by linarith)

private def near (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | g+1 => (w >>> (g+1)) ||| near w g

private theorem near_spec {w i g : ℕ} (h : (near w g).testBit i = true) :
    ∃ d, 0 < d ∧ d ≤ g ∧ w.testBit (d+i) = true := by
  induction g with
  | zero => simp [near] at h
  | succ g ih =>
    simp only [near,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at h
    rcases h with h | h
    · exact ⟨g+1,by omega,by omega,h⟩
    · obtain ⟨d,hd,hg,hh⟩ := ih h
      exact ⟨d,hd,by omega,hh⟩

private def pass (lo len rank delta G : ℕ) : Bool :=
  let w := ColtonSieve.primeMask lo (len+G)
  decide (lo ≥ 2 ∧ len ≤ 2^17 ∧ lo+len+G ≤ 100020001 ∧
    3*(rank+delta)*G < 2*lo*lo.log2) &&
    decide (swarPopcount 17 (w % 2^len) = delta) &&
    decide ((near w G) % 2^len = 2^len-1)

private def Region (lo hi rank fin : ℕ) : Prop :=
  Nat.count Nat.Prime lo = rank →
    Nat.count Nat.Prime hi = fin ∧ (∀ n, rank < n → n ≤ fin → Target n)

private theorem pass_sound (lo len rank delta G : ℕ) (check : pass lo len rank delta G = true) :
    Region lo (lo+len) rank (rank+delta) := by
  let w := ColtonSieve.primeMask lo (len+G)
  change (decide _ && decide (swarPopcount 17 (w%2^len)=delta) &&
    decide ((near w G)%2^len=2^len-1)) = true at check
  simp only [Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨⟨hlo,hlen,hmax,hgap⟩,hc⟩,hcover⟩ := check
  have bit (i : ℕ) (hi : i < len+G) : w.testBit i = true ↔ (lo+i).Prime :=
    ColtonSieve.primeMask_bit hlo (by omega) hi
  intro hr
  have ecount : Nat.count Nat.Prime (lo+len) = rank+delta := by
    have wb : w%2^len < 2^(2^17) := (Nat.mod_lt _ (by positivity)).trans_le
      (Nat.pow_le_pow_right (by decide) hlen)
    rw [Nat.count_add,hr,← hc,swarPopcount_eq (by decide) wb,bitCount,
      Nat.zero_add,Nat.Ico_zero_eq_range,Nat.count_eq_card_filter_range]
    clear wb
    apply congrArg (fun x : ℕ => rank+x)
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,Nat.testBit_mod_two_pow,
      Bool.and_eq_true,decide_eq_true_eq]
    by_cases hi : i<len
    · have hp : i < 131072 := by omega
      simpa [hi,show (2:ℕ)^17=131072 by decide,hp] using (bit i (by omega)).symm
    · simp [hi]
  refine ⟨ecount,?_⟩
  rintro (_|k) hl hh
  · omega
  let p := primeAt k
  let q := primeAt (k+1)
  have pl : lo ≤ p := (Nat.count_le_iff_le_nth (p:=Nat.Prime) Nat.infinite_setOfPred_prime).mp (by change Nat.count Nat.Prime lo ≤ k; rw [hr]; omega)
  have ph : p < lo+len := Nat.nth_lt_of_lt_count (p:=Nat.Prime) (by
    change k < Nat.count Nat.Prime (lo+len)
    rw [ecount]
    omega)
  let i := p-lo
  have hi : i < len := by dsimp [i]; omega
  have j := congrArg (fun b : ℕ => b.testBit i) hcover
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,decide_eq_true hi,
    Bool.true_and] at j
  obtain ⟨d,hd,dG,hw⟩ := near_spec j
  have pr := (bit (d+i) (by omega)).1 hw
  have eql : lo+(d+i)=p+d := by dsimp [i]; omega
  rw [eql] at pr
  have hpi := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k
  have incr := Nat.count_strict_mono (primeAt_prime k) (by omega : p<p+d)
  change Nat.count Nat.Prime p = k at hpi
  change Nat.count Nat.Prime p < Nat.count Nat.Prime (p+d) at incr
  rw [hpi] at incr
  have e := Nat.nth_count pr
  have qle : q ≤ p+d := by
    rw [← e]
    exact Nat.nth_monotone (p:=Nat.Prime) Nat.infinite_setOfPred_prime incr
  have hrp : (1:ℝ)<p := by exact_mod_cast (primeAt_prime k).one_lt
  have hrq : (1:ℝ)<q := by exact_mod_cast (primeAt_prime (k+1)).one_lt
  have nr : (k:ℝ)+1≤(rank:ℝ)+delta := by exact_mod_cast hh
  have dr : (q:ℝ) - p ≤ G := by
    have : q ≤ p+G := by omega
    have h : (q:ℝ) ≤ p+G := by exact_mod_cast this
    linarith
  have br : (lo:ℝ)≤p := by exact_mod_cast pl
  have base : (2:ℝ)^lo.log2 ≤ p := by exact_mod_cast (Nat.log2_self_le (by omega : lo≠0)).trans pl
  have logs := Real.log_le_log (by positivity : 0<(2:ℝ)^lo.log2) base
  rw [Real.log_pow] at logs
  have lh := Real.log_two_gt_d9
  have dlog : (2:ℝ)*(lo.log2:ℝ) ≤ 3*Real.log (p:ℝ) := by
    nlinarith only [logs,mul_nonneg (Nat.cast_nonneg lo.log2) (by linarith only [lh] : 0≤3*Real.log 2-2)]
  have gr : 3*((rank:ℝ)+delta)*G < 2*lo*(lo.log2:ℝ) := by exact_mod_cast hgap
  have kn : (0:ℝ) < (k:ℝ)+1 := by
    linarith only [Nat.cast_nonneg (α:=ℝ) k]
  have hbnd : ((k:ℝ)+1)*((q:ℝ)-p) < p*Real.log p := by
    have r1 := mul_le_mul_of_nonneg_left dr kn.le
    have r2 := mul_le_mul_of_nonneg_right nr (Nat.cast_nonneg G)
    have r3 := mul_le_mul_of_nonneg_right br (Nat.cast_nonneg lo.log2)
    have r4 := mul_le_mul_of_nonneg_left dlog (Nat.cast_nonneg p)
    nlinarith only [r1,r2,r3,r4,gr]
  change Real.log (Real.log (q:ℝ))-Real.log (Real.log (p:ℝ)) < 1/((k+1:ℕ):ℝ)
  push_cast
  exact log_tangent hrp hrq kn hbnd

private def ps (len delta G : ℕ) {lo rank : ℕ} (check : pass lo len rank delta G = true := by decide +kernel) :
    PLift (Region lo (lo+len) rank (rank+delta)) := ⟨pass_sound lo len rank delta G check⟩

private theorem join {l m r i j k} (A : Region l m i j) (B : Region m r j k) :
    Region l r i k := by
  intro hr
  obtain ⟨hm,ha⟩ := A hr
  obtain ⟨he,hb⟩ := B hm
  refine ⟨he,fun n hn hf=>?_⟩
  by_cases h : n≤j
  · exact ha n hn h
  · exact hb n (by omega) hf

private def region0 : PLift (Region 233 373 50 73) := ps 140 23 14

private def region1 : PLift (Region 373 509 73 96) := ps 136 23 12

private def region2 : PLift (Region 509 823 96 142) := ps 314 46 18

private def region3 : PLift (Region 823 1129 142 188) := ps 306 46 20

private def region4 : PLift (Region 1129 1301 188 211) := ps 172 23 22

private def region5 : PLift (Region 1301 1483 211 234) := ps 182 23 34

private def region6 : PLift (Region 1483 2179 234 326) := ps 696 92 24

private def region7 : PLift (Region 2179 2887 326 417) := ps 708 91 26

private def region8 : PLift (Region 2887 4421 417 600) := ps 1534 183 30

private def region9 : PLift (Region 4421 6007 600 783) := ps 1586 183 32

private def region10 : PLift (Region 6007 9283 783 1149) := ps 3276 366 34

private def region11 : PLift (Region 9283 12697 1149 1515) := ps 3414 366 36

private def region12 : PLift (Region 12697 16193 1515 1882) := ps 3496 367 44

private def region13 : PLift (Region 16193 19889 1882 2248) := ps 3696 366 52

private def region14 : PLift (Region 19889 27239 2248 2980) := ps 7350 732 52

private def region15 : PLift (Region 27239 31079 2980 3347) := ps 3840 367 48

private def region16 : PLift (Region 31079 34763 3347 3713) := ps 3684 366 72

private def region17 : PLift (Region 34763 42491 3713 4445) := ps 7728 732 54

private def region18 : PLift (Region 42491 58391 4445 5910) := ps 15900 1465 60

private def region19 : PLift (Region 58391 91423 5910 8840) := ps 33032 2930 64

private def region20 : PLift (Region 91423 125407 8840 11769) := ps 33984 2929 64

private def region21 : PLift (Region 125407 160169 11769 14699) := ps 34762 2930 86

private def region22 : PLift (Region 160169 195709 14699 17629) := ps 35540 2930 78

private def region23 : PLift (Region 195709 267961 17629 23488) := ps 72252 5859 82

private def region24 : PLift (Region 267961 342071 23488 29348) := ps 74110 5860 86

private def region25 : PLift (Region 342071 417731 29348 35207) := ps 75660 5859 112

private def region26 : PLift (Region 417731 493973 35207 41066) := ps 76242 5859 114

private def region27 : PLift (Region 493973 571279 41066 46925) := ps 77306 5859 88

private def region28 : PLift (Region 571279 649501 46925 52785) := ps 78222 5860 98

private def region29 : PLift (Region 649501 728113 52785 58644) := ps 78612 5859 82

private def region30 : PLift (Region 728113 807493 58644 64503) := ps 79380 5859 78

private def region31 : PLift (Region 807493 887387 64503 70362) := ps 79894 5859 100

private def region32 : PLift (Region 887387 968251 70362 76222) := ps 80864 5860 92

private def region33 : PLift (Region 968251 1049297 76222 82081) := ps 81046 5859 84

private def region34 : PLift (Region 1049297 1130807 82081 87940) := ps 81510 5859 106

private def region35 : PLift (Region 1130807 1212473 87940 93799) := ps 81666 5859 98

private def region36 : PLift (Region 1212473 1294841 93799 99659) := ps 82368 5860 96

private def region37 : PLift (Region 1294841 1377791 99659 105518) := ps 82950 5859 132

private def region38 : PLift (Region 1377791 1460633 105518 111377) := ps 82842 5859 104

private def region39 : PLift (Region 1460633 1544027 111377 117236) := ps 83394 5859 110

private def region40 : PLift (Region 1544027 1627793 117236 123096) := ps 83766 5860 132

private def region41 : PLift (Region 1627793 1711753 123096 128955) := ps 83960 5859 126

private def region42 : PLift (Region 1711753 1796309 128955 134814) := ps 84556 5859 102

private def region43 : PLift (Region 1796309 1880513 134814 140673) := ps 84204 5859 90

private def region44 : PLift (Region 1880513 1965077 140673 146533) := ps 84564 5860 126

private def region45 : PLift (Region 1965077 2050163 146533 152392) := ps 85086 5859 148

private def region46 : PLift (Region 2050163 2135663 152392 158251) := ps 85500 5859 106

private def region47 : PLift (Region 2135663 2221381 158251 164110) := ps 85718 5859 96

private def region48 : PLift (Region 2221381 2306851 164110 169970) := ps 85470 5860 108

private def region49 : PLift (Region 2306851 2393101 169970 175829) := ps 86250 5859 108

private def region50 : PLift (Region 2393101 2479669 175829 181688) := ps 86568 5859 90

private def region51 : PLift (Region 2479669 2566141 181688 187547) := ps 86472 5859 96

private def region52 : PLift (Region 2566141 2652131 187547 193407) := ps 85990 5860 112

private def region53 : PLift (Region 2652131 2739281 193407 199266) := ps 87150 5859 96

private def region54 : PLift (Region 2739281 2825479 199266 205126) := ps 86198 5860 100

private def region55 : PLift (Region 2825479 2913067 205126 210985) := ps 87588 5859 120

private def region56 : PLift (Region 2913067 3000523 210985 216845) := ps 87456 5860 94

private def region57 : PLift (Region 3000523 3088121 216845 222704) := ps 87598 5859 110

private def region58 : PLift (Region 3088121 3175607 222704 228563) := ps 87486 5859 122

private def region59 : PLift (Region 3175607 3262639 228563 234422) := ps 87032 5859 110

private def region60 : PLift (Region 3262639 3350827 234422 240282) := ps 88188 5860 108

private def region61 : PLift (Region 3350827 3438583 240282 246141) := ps 87756 5859 108

private def region62 : PLift (Region 3438583 3528409 246141 252000) := ps 89826 5859 110

private def region63 : PLift (Region 3528409 3616531 252000 257859) := ps 88122 5859 112

private def region64 : PLift (Region 3616531 3704819 257859 263719) := ps 88288 5860 92

private def region65 : PLift (Region 3704819 3793837 263719 269578) := ps 89018 5859 96

private def region66 : PLift (Region 3793837 3882587 269578 275437) := ps 88750 5859 138

private def region67 : PLift (Region 3882587 3971423 275437 281296) := ps 88836 5859 132

private def region68 : PLift (Region 3971423 4060369 281296 287156) := ps 88946 5860 102

private def region69 : PLift (Region 4060369 4150043 287156 293015) := ps 89674 5859 114

private def region70 : PLift (Region 4150043 4239331 293015 298874) := ps 89288 5859 114

private def region71 : PLift (Region 4239331 4329053 298874 304733) := ps 89722 5859 106

private def region72 : PLift (Region 4329053 4419137 304733 310593) := ps 90084 5860 100

private def region73 : PLift (Region 4419137 4507537 310593 316452) := ps 88400 5859 104

private def region74 : PLift (Region 4507537 4597847 316452 322311) := ps 90310 5859 104

private def region75 : PLift (Region 4597847 4687651 322311 328170) := ps 89804 5859 154

private def region76 : PLift (Region 4687651 4778129 328170 334030) := ps 90478 5860 126

private def region77 : PLift (Region 4778129 4868207 334030 339889) := ps 90078 5859 100

private def region78 : PLift (Region 4868207 4957723 339889 345748) := ps 89516 5859 96

private def region79 : PLift (Region 4957723 5048221 345748 351607) := ps 90498 5859 110

private def region80 : PLift (Region 5048221 5138657 351607 357467) := ps 90436 5860 104

private def region81 : PLift (Region 5138657 5229431 357467 363326) := ps 90774 5859 108

private def region82 : PLift (Region 5229431 5319911 363326 369185) := ps 90480 5859 98

private def region83 : PLift (Region 5319911 5410793 369185 375044) := ps 90882 5859 102

private def region84 : PLift (Region 5410793 5501687 375044 380904) := ps 90894 5860 96

private def region85 : PLift (Region 5501687 5593339 380904 386763) := ps 91652 5859 130

private def region86 : PLift (Region 5593339 5685221 386763 392623) := ps 91882 5860 108

private def region87 : PLift (Region 5685221 5776109 392623 398482) := ps 90888 5859 100

private def region88 : PLift (Region 5776109 5867969 398482 404342) := ps 91860 5860 126

private def region89 : PLift (Region 5867969 5958317 404342 410201) := ps 90348 5859 132

private def region90 : PLift (Region 5958317 6050339 410201 416060) := ps 92022 5859 146

private def region91 : PLift (Region 6050339 6141679 416060 421919) := ps 91340 5859 126

private def region92 : PLift (Region 6141679 6233743 421919 427779) := ps 92064 5860 118

private def region93 : PLift (Region 6233743 6324401 427779 433638) := ps 90658 5859 100

private def region94 : PLift (Region 6324401 6417133 433638 439497) := ps 92732 5859 136

private def region95 : PLift (Region 6417133 6509309 439497 445356) := ps 92176 5859 100

private def region96 : PLift (Region 6509309 6600949 445356 451216) := ps 91640 5860 96

private def region97 : PLift (Region 6600949 6693473 451216 457075) := ps 92524 5859 122

private def region98 : PLift (Region 6693473 6785003 457075 462934) := ps 91530 5859 126

private def region99 : PLift (Region 6785003 6876607 462934 468793) := ps 91604 5859 124

private def region100 : PLift (Region 6876607 6968461 468793 474653) := ps 91854 5860 134

private def region101 : PLift (Region 6968461 7060357 474653 480512) := ps 91896 5859 106

private def region102 : PLift (Region 7060357 7153199 480512 486371) := ps 92842 5859 126

private def region103 : PLift (Region 7153199 7245937 486371 492230) := ps 92738 5859 148

private def region104 : PLift (Region 7245937 7338607 492230 498090) := ps 92670 5860 104

private def region105 : PLift (Region 7338607 7431419 498090 503949) := ps 92812 5859 112

private def region106 : PLift (Region 7431419 7524763 503949 509808) := ps 93344 5859 112

private def region107 : PLift (Region 7524763 7617293 509808 515667) := ps 92530 5859 112

private def region108 : PLift (Region 7617293 7710127 515667 521527) := ps 92834 5860 140

private def region109 : PLift (Region 7710127 7803827 521527 527386) := ps 93700 5859 138

private def region110 : PLift (Region 7803827 7895747 527386 533245) := ps 91920 5859 120

private def region111 : PLift (Region 7895747 7988857 533245 539104) := ps 93110 5859 108

private def region112 : PLift (Region 7988857 8082829 539104 544964) := ps 93972 5860 132

private def region113 : PLift (Region 8082829 8176459 544964 550823) := ps 93630 5859 108

private def region114 : PLift (Region 8176459 8269447 550823 556682) := ps 92988 5859 114

private def region115 : PLift (Region 8269447 8362727 556682 562541) := ps 93280 5859 104

private def region116 : PLift (Region 8362727 8456797 562541 568401) := ps 94070 5860 152

private def region117 : PLift (Region 8456797 8549719 568401 574260) := ps 92922 5859 126

private def region118 : PLift (Region 8549719 8642591 574260 580120) := ps 92872 5860 104

private def region119 : PLift (Region 8642591 8735879 580120 585979) := ps 93288 5859 120

private def region120 : PLift (Region 8735879 8829313 585979 591839) := ps 93434 5860 116

private def region121 : PLift (Region 8829313 8923613 591839 597698) := ps 94300 5859 140

private def region122 : PLift (Region 8923613 9018011 597698 603557) := ps 94398 5859 102

private def region123 : PLift (Region 9018011 9111899 603557 609416) := ps 93888 5859 108

private def region124 : PLift (Region 9111899 9206123 609416 615276) := ps 94224 5860 116

private def region125 : PLift (Region 9206123 9299387 615276 621135) := ps 93264 5859 136

private def region126 : PLift (Region 9299387 9393427 621135 626994) := ps 94040 5859 108

private def region127 : PLift (Region 9393427 9488207 626994 632853) := ps 94780 5859 120

private def region128 : PLift (Region 9488207 9582103 632853 638713) := ps 93896 5860 104

private def region129 : PLift (Region 9582103 9675961 638713 644572) := ps 93858 5859 108

private def region130 : PLift (Region 9675961 9770647 644572 650431) := ps 94686 5859 124

private def region131 : PLift (Region 9770647 9865127 650431 656290) := ps 94480 5859 128

private def region132 : PLift (Region 9865127 9960169 656290 662150) := ps 95042 5860 116

private def region133 : PLift (Region 9960169 10054687 662150 668009) := ps 94518 5859 120

private def region134 : PLift (Region 10054687 10149107 668009 673868) := ps 94420 5859 126

private def region135 : PLift (Region 10149107 10244537 673868 679727) := ps 95430 5859 138

private def region136 : PLift (Region 10244537 10338749 679727 685587) := ps 94212 5860 140

private def region137 : PLift (Region 10338749 10433083 685587 691446) := ps 94334 5859 142

private def region138 : PLift (Region 10433083 10527469 691446 697305) := ps 94386 5859 110

private def region139 : PLift (Region 10527469 10622533 697305 703164) := ps 95064 5859 106

private def region140 : PLift (Region 10622533 10715909 703164 709024) := ps 93376 5860 108

private def region141 : PLift (Region 10715909 10811683 709024 714883) := ps 95774 5859 112

private def region142 : PLift (Region 10811683 10906387 714883 720742) := ps 94704 5859 120

private def region143 : PLift (Region 10906387 11001281 720742 726601) := ps 94894 5859 108

private def region144 : PLift (Region 11001281 11096119 726601 732461) := ps 94838 5860 132

private def region145 : PLift (Region 11096119 11190889 732461 738320) := ps 94770 5859 154

private def region146 : PLift (Region 11190889 11286719 738320 744179) := ps 95830 5859 126

private def region147 : PLift (Region 11286719 11382211 744179 750038) := ps 95492 5859 128

private def region148 : PLift (Region 11382211 11477183 750038 755898) := ps 94972 5860 116

private def region149 : PLift (Region 11477183 11572303 755898 761757) := ps 95120 5859 138

private def region150 : PLift (Region 11572303 11666987 761757 767617) := ps 94684 5860 120

private def region151 : PLift (Region 11666987 11762797 767617 773476) := ps 95810 5859 126

private def region152 : PLift (Region 11762797 11858543 773476 779336) := ps 95746 5860 112

private def region153 : PLift (Region 11858543 11953127 779336 785195) := ps 94584 5859 116

private def region154 : PLift (Region 11953127 12049153 785195 791054) := ps 96026 5859 144

private def region155 : PLift (Region 12049153 12144581 791054 796913) := ps 95428 5859 120

private def region156 : PLift (Region 12144581 12240341 796913 802773) := ps 95760 5860 120

private def region157 : PLift (Region 12240341 12335707 802773 808632) := ps 95366 5859 116

private def region158 : PLift (Region 12335707 12430463 808632 814491) := ps 94756 5859 120

private def region159 : PLift (Region 12430463 12526667 814491 820350) := ps 96204 5859 136

private def region160 : PLift (Region 12526667 12622681 820350 826210) := ps 96014 5860 108

private def region161 : PLift (Region 12622681 12718187 826210 832069) := ps 95506 5859 134

private def region162 : PLift (Region 12718187 12813761 832069 837928) := ps 95574 5859 132

private def region163 : PLift (Region 12813761 12910033 837928 843787) := ps 96272 5859 132

private def region164 : PLift (Region 12910033 13006379 843787 849647) := ps 96346 5860 108

private def region165 : PLift (Region 13006379 13103677 849647 855506) := ps 97298 5859 106

private def region166 : PLift (Region 13103677 13199423 855506 861365) := ps 95746 5859 118

private def region167 : PLift (Region 13199423 13296133 861365 867224) := ps 96710 5859 122

private def region168 : PLift (Region 13296133 13391701 867224 873084) := ps 95568 5860 128

private def region169 : PLift (Region 13391701 13488551 873084 878943) := ps 96850 5859 116

private def region170 : PLift (Region 13488551 13585333 878943 884802) := ps 96782 5859 108

private def region171 : PLift (Region 13585333 13680439 884802 890661) := ps 95106 5859 150

private def region172 : PLift (Region 13680439 13777433 890661 896521) := ps 96994 5860 132

private def region173 : PLift (Region 13777433 13872899 896521 902380) := ps 95466 5859 108

private def region174 : PLift (Region 13872899 13969217 902380 908239) := ps 96318 5859 114

private def region175 : PLift (Region 13969217 14066551 908239 914098) := ps 97334 5859 138

private def region176 : PLift (Region 14066551 14162591 914098 919958) := ps 96040 5860 138

private def region177 : PLift (Region 14162591 14259523 919958 925817) := ps 96932 5859 142

private def region178 : PLift (Region 14259523 14354969 925817 931676) := ps 95446 5859 126

private def region179 : PLift (Region 14354969 14451511 931676 937535) := ps 96542 5859 120

private def region180 : PLift (Region 14451511 14548643 937535 943395) := ps 97132 5860 140

private def region181 : PLift (Region 14548643 14645363 943395 949254) := ps 96720 5859 114

private def region182 : PLift (Region 14645363 14741959 949254 955114) := ps 96596 5860 118

private def region183 : PLift (Region 14741959 14838277 955114 960973) := ps 96318 5859 104

private def region184 : PLift (Region 14838277 14935813 960973 966833) := ps 97536 5860 132

private def region185 : PLift (Region 14935813 15032707 966833 972692) := ps 96894 5859 124

private def region186 : PLift (Region 15032707 15129973 972692 978551) := ps 97266 5859 116

private def region187 : PLift (Region 15129973 15227339 978551 984410) := ps 97366 5859 154

private def region188 : PLift (Region 15227339 15323461 984410 990270) := ps 96122 5860 110

private def region189 : PLift (Region 15323461 15421309 990270 996129) := ps 97848 5859 122

private def region190 : PLift (Region 15421309 15518311 996129 1001988) := ps 97002 5859 134

private def region191 : PLift (Region 15518311 15614411 1001988 1007847) := ps 96100 5859 120

private def region192 : PLift (Region 15614411 15711473 1007847 1013707) := ps 97062 5860 134

private def region193 : PLift (Region 15711473 15809237 1013707 1019566) := ps 97764 5859 116

private def region194 : PLift (Region 15809237 15905453 1019566 1025425) := ps 96216 5859 134

private def region195 : PLift (Region 15905453 16002713 1025425 1031284) := ps 97260 5859 122

private def region196 : PLift (Region 16002713 16100323 1031284 1037144) := ps 97610 5860 126

private def region197 : PLift (Region 16100323 16197989 1037144 1043003) := ps 97666 5859 120

private def region198 : PLift (Region 16197989 16294591 1043003 1048862) := ps 96602 5859 108

private def region199 : PLift (Region 16294591 16392923 1048862 1054721) := ps 98332 5859 110

private def region200 : PLift (Region 16392923 16489999 1054721 1060581) := ps 97076 5860 118

private def region201 : PLift (Region 16489999 16587979 1060581 1066440) := ps 97980 5859 140

private def region202 : PLift (Region 16587979 16684751 1066440 1072299) := ps 96772 5859 140

private def region203 : PLift (Region 16684751 16781909 1072299 1078158) := ps 97158 5859 128

private def region204 : PLift (Region 16781909 16879477 1078158 1084018) := ps 97568 5860 112

private def region205 : PLift (Region 16879477 16976233 1084018 1089877) := ps 96756 5859 110

private def region206 : PLift (Region 16976233 17073143 1089877 1095736) := ps 96910 5859 180

private def region207 : PLift (Region 17073143 17171633 1095736 1101595) := ps 98490 5859 120

private def region208 : PLift (Region 17171633 17270063 1101595 1107455) := ps 98430 5860 120

private def region209 : PLift (Region 17270063 17366689 1107455 1113314) := ps 96626 5859 126

private def region210 : PLift (Region 17366689 17464039 1113314 1119173) := ps 97350 5859 114

private def region211 : PLift (Region 17464039 17560717 1119173 1125032) := ps 96678 5859 120

private def region212 : PLift (Region 17560717 17658647 1125032 1130892) := ps 97930 5860 150

private def region213 : PLift (Region 17658647 17757281 1130892 1136751) := ps 98634 5859 120

private def region214 : PLift (Region 17757281 17855353 1136751 1142611) := ps 98072 5860 152

private def region215 : PLift (Region 17855353 17952427 1142611 1148470) := ps 97074 5859 112

private def region216 : PLift (Region 17952427 18050341 1148470 1154330) := ps 97914 5860 156

private def region217 : PLift (Region 18050341 18148607 1154330 1160189) := ps 98266 5859 108

private def region218 : PLift (Region 18148607 18246467 1160189 1166048) := ps 97860 5859 102

private def region219 : PLift (Region 18246467 18343751 1166048 1171907) := ps 97284 5859 106

private def region220 : PLift (Region 18343751 18442223 1171907 1177767) := ps 98472 5860 112

private def region221 : PLift (Region 18442223 18541447 1177767 1183626) := ps 99224 5859 120

private def region222 : PLift (Region 18541447 18638863 1183626 1189485) := ps 97416 5859 126

private def region223 : PLift (Region 18638863 18736859 1189485 1195344) := ps 97996 5859 144

private def region224 : PLift (Region 18736859 18835253 1195344 1201204) := ps 98394 5860 126

private def region225 : PLift (Region 18835253 18933193 1201204 1207063) := ps 97940 5859 120

private def region226 : PLift (Region 18933193 19031797 1207063 1212922) := ps 98604 5859 120

private def region227 : PLift (Region 19031797 19130387 1212922 1218781) := ps 98590 5859 114

private def region228 : PLift (Region 19130387 19228801 1218781 1224641) := ps 98414 5860 106

private def region229 : PLift (Region 19228801 19326721 1224641 1230500) := ps 97920 5859 112

private def region230 : PLift (Region 19326721 19424381 1230500 1236359) := ps 97660 5859 108

private def region231 : PLift (Region 19424381 19523249 1236359 1242218) := ps 98868 5859 104

private def region232 : PLift (Region 19523249 19622417 1242218 1248078) := ps 99168 5860 108

private def region233 : PLift (Region 19622417 19720891 1248078 1253937) := ps 98474 5859 132

private def region234 : PLift (Region 19720891 19818793 1253937 1259796) := ps 97902 5859 126

private def region235 : PLift (Region 19818793 19917361 1259796 1265655) := ps 98568 5859 126

private def region236 : PLift (Region 19917361 20015353 1265655 1271515) := ps 97992 5860 148

private def region237 : PLift (Region 20015353 20113217 1271515 1277374) := ps 97864 5859 144

private def region238 : PLift (Region 20113217 20212417 1277374 1283233) := ps 99200 5859 114

private def region239 : PLift (Region 20212417 20311331 1283233 1289092) := ps 98914 5859 164

private def region240 : PLift (Region 20311331 20410349 1289092 1294952) := ps 99018 5860 144

private def region241 : PLift (Region 20410349 20509369 1294952 1300811) := ps 99020 5859 132

private def region242 : PLift (Region 20509369 20607929 1300811 1306670) := ps 98560 5859 114

private def region243 : PLift (Region 20607929 20705639 1306670 1312529) := ps 97710 5859 112

private def region244 : PLift (Region 20705639 20804747 1312529 1318389) := ps 99108 5860 116

private def region245 : PLift (Region 20804747 20903621 1318389 1324248) := ps 98874 5859 210

private def region246 : PLift (Region 20903621 21002677 1324248 1330107) := ps 99056 5859 104

private def region247 : PLift (Region 21002677 21101371 1330107 1335966) := ps 98694 5859 108

private def region248 : PLift (Region 21101371 21200603 1335966 1341826) := ps 99232 5860 120

private def region249 : PLift (Region 21200603 21299017 1341826 1347685) := ps 98414 5859 116

private def region250 : PLift (Region 21299017 21398171 1347685 1353544) := ps 99154 5859 100

private def region251 : PLift (Region 21398171 21496157 1353544 1359403) := ps 97986 5859 122

private def region252 : PLift (Region 21496157 21595787 1359403 1365263) := ps 99630 5860 136

private def region253 : PLift (Region 21595787 21694817 1365263 1371122) := ps 99030 5859 122

private def region254 : PLift (Region 21694817 21793091 1371122 1376981) := ps 98274 5859 144

private def region255 : PLift (Region 21793091 21891949 1376981 1382840) := ps 98858 5859 130

private def region256 : PLift (Region 21891949 21990349 1382840 1388700) := ps 98400 5860 132

private def region257 : PLift (Region 21990349 22089931 1388700 1394559) := ps 99582 5859 124

private def region258 : PLift (Region 22089931 22189621 1394559 1400418) := ps 99690 5859 130

private def region259 : PLift (Region 22189621 22289963 1400418 1406277) := ps 100342 5859 102

private def region260 : PLift (Region 22289963 22389607 1406277 1412137) := ps 99644 5860 142

private def region261 : PLift (Region 22389607 22488887 1412137 1417996) := ps 99280 5859 126

private def region262 : PLift (Region 22488887 22587233 1417996 1423855) := ps 98346 5859 138

private def region263 : PLift (Region 22587233 22686733 1423855 1429714) := ps 99500 5859 118

private def region264 : PLift (Region 22686733 22785649 1429714 1435574) := ps 98916 5860 116

private def region265 : PLift (Region 22785649 22884751 1435574 1441433) := ps 99102 5859 150

private def region266 : PLift (Region 22884751 22984121 1441433 1447292) := ps 99370 5859 122

private def region267 : PLift (Region 22984121 23082671 1447292 1453151) := ps 98550 5859 140

private def region268 : PLift (Region 23082671 23182267 1453151 1459011) := ps 99596 5860 132

private def region269 : PLift (Region 23182267 23281871 1459011 1464870) := ps 99604 5859 116

private def region270 : PLift (Region 23281871 23380649 1464870 1470729) := ps 98778 5859 112

private def region271 : PLift (Region 23380649 23480551 1470729 1476588) := ps 99902 5859 136

private def region272 : PLift (Region 23480551 23580187 1476588 1482448) := ps 99636 5860 130

private def region273 : PLift (Region 23580187 23679497 1482448 1488307) := ps 99310 5859 110

private def region274 : PLift (Region 23679497 23779649 1488307 1494166) := ps 100152 5859 116

private def region275 : PLift (Region 23779649 23879959 1494166 1500025) := ps 100310 5859 114

private def region276 : PLift (Region 23879959 23979229 1500025 1505885) := ps 99270 5860 124

private def region277 : PLift (Region 23979229 24078023 1505885 1511744) := ps 98794 5859 140

private def region278 : PLift (Region 24078023 24178183 1511744 1517604) := ps 100160 5860 146

private def region279 : PLift (Region 24178183 24277103 1517604 1523463) := ps 98920 5859 100

private def region280 : PLift (Region 24277103 24376423 1523463 1529323) := ps 99320 5860 114

private def region281 : PLift (Region 24376423 24476489 1529323 1535182) := ps 100066 5859 124

private def region282 : PLift (Region 24476489 24575713 1535182 1541041) := ps 99224 5859 120

private def region283 : PLift (Region 24575713 24675583 1541041 1546900) := ps 99870 5859 122

private def region284 : PLift (Region 24675583 24774361 1546900 1552760) := ps 98778 5860 124

private def region285 : PLift (Region 24774361 24874643 1552760 1558619) := ps 100282 5859 130

private def region286 : PLift (Region 24874643 24974897 1558619 1564478) := ps 100254 5859 136

private def region287 : PLift (Region 24974897 25075013 1564478 1570337) := ps 100116 5859 132

private def region288 : PLift (Region 25075013 25175021 1570337 1576197) := ps 100008 5860 156

private def region289 : PLift (Region 25175021 25275853 1576197 1582056) := ps 100832 5859 150

private def region290 : PLift (Region 25275853 25376497 1582056 1587915) := ps 100644 5859 120

private def region291 : PLift (Region 25376497 25475633 1587915 1593774) := ps 99136 5859 132

private def region292 : PLift (Region 25475633 25575947 1593774 1599634) := ps 100314 5860 144

private def region293 : PLift (Region 25575947 25676747 1599634 1605493) := ps 100800 5859 122

private def region294 : PLift (Region 25676747 25775797 1605493 1611352) := ps 99050 5859 114

private def region295 : PLift (Region 25775797 25875497 1611352 1617211) := ps 99700 5859 120

private def region296 : PLift (Region 25875497 25975333 1617211 1623071) := ps 99836 5860 120

private def region297 : PLift (Region 25975333 26075267 1623071 1628930) := ps 99934 5859 118

private def region298 : PLift (Region 26075267 26175497 1628930 1634789) := ps 100230 5859 124

private def region299 : PLift (Region 26175497 26276197 1634789 1640648) := ps 100700 5859 96

private def region300 : PLift (Region 26276197 26376349 1640648 1646508) := ps 100152 5860 126

private def region301 : PLift (Region 26376349 26475593 1646508 1652367) := ps 99244 5859 138

private def region302 : PLift (Region 26475593 26575121 1652367 1658226) := ps 99528 5859 126

private def region303 : PLift (Region 26575121 26675417 1658226 1664085) := ps 100296 5859 134

private def region304 : PLift (Region 26675417 26776471 1664085 1669945) := ps 101054 5860 126

private def region305 : PLift (Region 26776471 26876501 1669945 1675804) := ps 100030 5859 142

private def region306 : PLift (Region 26876501 26976077 1675804 1681663) := ps 99576 5859 102

private def region307 : PLift (Region 26976077 27076321 1681663 1687522) := ps 100244 5859 156

private def region308 : PLift (Region 27076321 27176003 1687522 1693382) := ps 99682 5860 130

private def region309 : PLift (Region 27176003 27277709 1693382 1699241) := ps 101706 5859 122

private def region310 : PLift (Region 27277709 27378271 1699241 1705101) := ps 100562 5860 138

private def region311 : PLift (Region 27378271 27478007 1705101 1710960) := ps 99736 5859 132

private def region312 : PLift (Region 27478007 27578423 1710960 1716820) := ps 100416 5860 116

private def region313 : PLift (Region 27578423 27678503 1716820 1722679) := ps 100080 5859 118

private def region314 : PLift (Region 27678503 27778577 1722679 1728538) := ps 100074 5859 116

private def region315 : PLift (Region 27778577 27879661 1728538 1734397) := ps 101084 5859 112

private def region316 : PLift (Region 27879661 27979421 1734397 1740257) := ps 99760 5860 170

private def region317 : PLift (Region 27979421 28080359 1740257 1746116) := ps 100938 5859 150

private def region318 : PLift (Region 28080359 28180771 1746116 1751975) := ps 100412 5859 132

private def region319 : PLift (Region 28180771 28280867 1751975 1757834) := ps 100096 5859 126

private def region320 : PLift (Region 28280867 28381439 1757834 1763694) := ps 100572 5860 120

private def region321 : PLift (Region 28381439 28482721 1763694 1769553) := ps 101282 5859 124

private def region322 : PLift (Region 28482721 28582531 1769553 1775412) := ps 99810 5859 134

private def region323 : PLift (Region 28582531 28682617 1775412 1781271) := ps 100086 5859 146

private def region324 : PLift (Region 28682617 28784167 1781271 1787131) := ps 101550 5860 144

private def region325 : PLift (Region 28784167 28885061 1787131 1792990) := ps 100894 5859 100

private def region326 : PLift (Region 28885061 28985939 1792990 1798849) := ps 100878 5859 104

private def region327 : PLift (Region 28985939 29086867 1798849 1804708) := ps 100928 5859 134

private def region328 : PLift (Region 29086867 29188217 1804708 1810568) := ps 101350 5860 136

private def region329 : PLift (Region 29188217 29288887 1810568 1816427) := ps 100670 5859 126

private def region330 : PLift (Region 29288887 29388467 1816427 1822286) := ps 99580 5859 130

private def region331 : PLift (Region 29388467 29490353 1822286 1828145) := ps 101886 5859 120

private def region332 : PLift (Region 29490353 29591467 1828145 1834005) := ps 101114 5860 116

private def region333 : PLift (Region 29591467 29691743 1834005 1839864) := ps 100276 5859 138

private def region334 : PLift (Region 29691743 29792809 1839864 1845723) := ps 101066 5859 128

private def region335 : PLift (Region 29792809 29892887 1845723 1851582) := ps 100078 5859 132

private def region336 : PLift (Region 29892887 29992883 1851582 1857442) := ps 99996 5860 132

private def region337 : PLift (Region 29992883 30092551 1857442 1863301) := ps 99668 5859 138

private def region338 : PLift (Region 30092551 30193829 1863301 1869160) := ps 101278 5859 110

private def region339 : PLift (Region 30193829 30294169 1869160 1875019) := ps 100340 5859 110

private def region340 : PLift (Region 30294169 30394733 1875019 1880879) := ps 100564 5860 130

private def region341 : PLift (Region 30394733 30496679 1880879 1886738) := ps 101946 5859 116

private def region342 : PLift (Region 30496679 30596771 1886738 1892598) := ps 100092 5860 112

private def region343 : PLift (Region 30596771 30696923 1892598 1898457) := ps 100152 5859 126

private def region344 : PLift (Region 30696923 30798419 1898457 1904317) := ps 101496 5860 130

private def region345 : PLift (Region 30798419 30898739 1904317 1910176) := ps 100320 5859 108

private def region346 : PLift (Region 30898739 31000969 1910176 1916035) := ps 102230 5859 118

private def region347 : PLift (Region 31000969 31103173 1916035 1921894) := ps 102204 5859 120

private def region348 : PLift (Region 31103173 31204487 1921894 1927754) := ps 101314 5860 116

private def region349 : PLift (Region 31204487 31305203 1927754 1933613) := ps 100716 5859 148

private def region350 : PLift (Region 31305203 31406509 1933613 1939472) := ps 101306 5859 148

private def region351 : PLift (Region 31406509 31508947 1939472 1945331) := ps 102438 5859 104

private def region352 : PLift (Region 31508947 31609849 1945331 1951191) := ps 100902 5860 144

private def region353 : PLift (Region 31609849 31710599 1951191 1957050) := ps 100750 5859 142

private def region354 : PLift (Region 31710599 31812181 1957050 1962909) := ps 101582 5859 120

private def region355 : PLift (Region 31812181 31912939 1962909 1968768) := ps 100758 5859 114

private def region356 : PLift (Region 31912939 32014123 1968768 1974628) := ps 101184 5860 124

private def region357 : PLift (Region 32014123 32115059 1974628 1980487) := ps 100936 5859 120

private def region358 : PLift (Region 32115059 32217071 1980487 1986346) := ps 102012 5859 148

private def region359 : PLift (Region 32217071 32318159 1986346 1992205) := ps 101088 5859 120

private def region360 : PLift (Region 32318159 32419337 1992205 1998065) := ps 101178 5860 140

private def region361 : PLift (Region 32419337 32520529 1998065 2003924) := ps 101192 5859 120

private def region362 : PLift (Region 32520529 32621257 2003924 2009783) := ps 100728 5859 118

private def region363 : PLift (Region 32621257 32722567 2009783 2015642) := ps 101310 5859 142

private def region364 : PLift (Region 32722567 32824751 2015642 2021502) := ps 102184 5860 144

private def region365 : PLift (Region 32824751 32926291 2021502 2027361) := ps 101540 5859 126

private def region366 : PLift (Region 32926291 33027083 2027361 2033220) := ps 100792 5859 112

private def region367 : PLift (Region 33027083 33129043 2033220 2039079) := ps 101960 5859 114

private def region368 : PLift (Region 33129043 33230507 2039079 2044939) := ps 101464 5860 140

private def region369 : PLift (Region 33230507 33330919 2044939 2050798) := ps 100412 5859 114

private def region370 : PLift (Region 33330919 33431947 2050798 2056657) := ps 101028 5859 150

private def region371 : PLift (Region 33431947 33534307 2056657 2062516) := ps 102360 5859 114

private def region372 : PLift (Region 33534307 33636007 2062516 2068376) := ps 101700 5860 118

private def region373 : PLift (Region 33636007 33737491 2068376 2074235) := ps 101484 5859 140

private def region374 : PLift (Region 33737491 33838223 2074235 2080095) := ps 100732 5860 160

private def region375 : PLift (Region 33838223 33939959 2080095 2085954) := ps 101736 5859 120

private def region376 : PLift (Region 33939959 34042501 2085954 2091814) := ps 102542 5860 130

private def region377 : PLift (Region 34042501 34144909 2091814 2097673) := ps 102408 5859 138

private def region378 : PLift (Region 34144909 34247923 2097673 2103532) := ps 103014 5859 140

private def region379 : PLift (Region 34247923 34350599 2103532 2109391) := ps 102676 5859 114

private def region380 : PLift (Region 34350599 34452629 2109391 2115251) := ps 102030 5860 102

private def region381 : PLift (Region 34452629 34553683 2115251 2121110) := ps 101054 5859 136

private def region382 : PLift (Region 34553683 34655759 2121110 2126969) := ps 102076 5859 136

private def region383 : PLift (Region 34655759 34759013 2126969 2132828) := ps 103254 5859 138

private def region384 : PLift (Region 34759013 34860587 2132828 2138688) := ps 101574 5860 136

private def region385 : PLift (Region 34860587 34961063 2138688 2144547) := ps 100476 5859 106

private def region386 : PLift (Region 34961063 35063921 2144547 2150406) := ps 102858 5859 132

private def region387 : PLift (Region 35063921 35165311 2150406 2156265) := ps 101390 5859 122

private def region388 : PLift (Region 35165311 35266859 2156265 2162125) := ps 101548 5860 134

private def region389 : PLift (Region 35266859 35369387 2162125 2167984) := ps 102528 5859 114

private def region390 : PLift (Region 35369387 35470553 2167984 2173843) := ps 101166 5859 116

private def region391 : PLift (Region 35470553 35572337 2173843 2179702) := ps 101784 5859 150

private def region392 : PLift (Region 35572337 35674259 2179702 2185562) := ps 101922 5860 138

private def region393 : PLift (Region 35674259 35776207 2185562 2191421) := ps 101948 5859 120

private def region394 : PLift (Region 35776207 35878357 2191421 2197280) := ps 102150 5859 132

private def region395 : PLift (Region 35878357 35980849 2197280 2203139) := ps 102492 5859 144

private def region396 : PLift (Region 35980849 36082447 2203139 2208999) := ps 101598 5860 140

private def region397 : PLift (Region 36082447 36184703 2208999 2214858) := ps 102256 5859 140

private def region398 : PLift (Region 36184703 36286001 2214858 2220717) := ps 101298 5859 182

private def region399 : PLift (Region 36286001 36387433 2220717 2226576) := ps 101432 5859 126

private def region400 : PLift (Region 36387433 36489353 2226576 2232436) := ps 101920 5860 124

private def region401 : PLift (Region 36489353 36591461 2232436 2238295) := ps 102108 5859 114

private def region402 : PLift (Region 36591461 36694369 2238295 2244154) := ps 102908 5859 128

private def region403 : PLift (Region 36694369 36796649 2244154 2250013) := ps 102280 5859 114

private def region404 : PLift (Region 36796649 36899581 2250013 2255873) := ps 102932 5860 122

private def region405 : PLift (Region 36899581 37001761 2255873 2261732) := ps 102180 5859 118

private def region406 : PLift (Region 37001761 37103303 2261732 2267592) := ps 101542 5860 116

private def region407 : PLift (Region 37103303 37204241 2267592 2273451) := ps 100938 5859 152

private def region408 : PLift (Region 37204241 37307779 2273451 2279311) := ps 103538 5860 168

private def region409 : PLift (Region 37307779 37409137 2279311 2285170) := ps 101358 5859 150

private def region410 : PLift (Region 37409137 37511473 2285170 2291029) := ps 102336 5859 112

private def region411 : PLift (Region 37511473 37613839 2291029 2296888) := ps 102366 5859 138

private def region412 : PLift (Region 37613839 37716001 2296888 2302748) := ps 102162 5860 152

private def region413 : PLift (Region 37716001 37818707 2302748 2308607) := ps 102706 5859 134

private def region414 : PLift (Region 37818707 37921139 2308607 2314466) := ps 102432 5859 122

private def region415 : PLift (Region 37921139 38023343 2314466 2320325) := ps 102204 5859 122

private def region416 : PLift (Region 38023343 38125069 2320325 2326185) := ps 101726 5860 176

private def region417 : PLift (Region 38125069 38226821 2326185 2332044) := ps 101752 5859 114

private def region418 : PLift (Region 38226821 38327897 2332044 2337903) := ps 101076 5859 110

private def region419 : PLift (Region 38327897 38430569 2337903 2343762) := ps 102672 5859 172

private def region420 : PLift (Region 38430569 38532397 2343762 2349622) := ps 101828 5860 122

private def region421 : PLift (Region 38532397 38636107 2349622 2355481) := ps 103710 5859 128

private def region422 : PLift (Region 38636107 38737549 2355481 2361340) := ps 101442 5859 124

private def region423 : PLift (Region 38737549 38839499 2361340 2367199) := ps 101950 5859 134

private def region424 : PLift (Region 38839499 38940661 2367199 2373059) := ps 101162 5860 132

private def region425 : PLift (Region 38940661 39044111 2373059 2378918) := ps 103450 5859 138

private def region426 : PLift (Region 39044111 39146309 2378918 2384777) := ps 102198 5859 122

private def region427 : PLift (Region 39146309 39248329 2384777 2390636) := ps 102020 5859 162

private def region428 : PLift (Region 39248329 39349393 2390636 2396496) := ps 101064 5860 134

private def region429 : PLift (Region 39349393 39451897 2396496 2402355) := ps 102504 5859 178

private def region430 : PLift (Region 39451897 39554153 2402355 2408214) := ps 102256 5859 120

private def region431 : PLift (Region 39554153 39655699 2408214 2414073) := ps 101546 5859 122

private def region432 : PLift (Region 39655699 39758689 2414073 2419933) := ps 102990 5860 124

private def region433 : PLift (Region 39758689 39861401 2419933 2425792) := ps 102712 5859 126

private def region434 : PLift (Region 39861401 39965129 2425792 2431651) := ps 103728 5859 150

private def region435 : PLift (Region 39965129 40068187 2431651 2437510) := ps 103058 5859 122

private def region436 : PLift (Region 40068187 40169663 2437510 2443370) := ps 101476 5860 116

private def region437 : PLift (Region 40169663 40272823 2443370 2449229) := ps 103160 5859 162

private def region438 : PLift (Region 40272823 40374097 2449229 2455089) := ps 101274 5860 144

private def region439 : PLift (Region 40374097 40477181 2455089 2460948) := ps 103084 5859 140

private def region440 : PLift (Region 40477181 40580567 2460948 2466808) := ps 103386 5860 108

private def region441 : PLift (Region 40580567 40683991 2466808 2472667) := ps 103424 5859 126

private def region442 : PLift (Region 40683991 40784771 2472667 2478526) := ps 100780 5859 120

private def region443 : PLift (Region 40784771 40887289 2478526 2484385) := ps 102518 5859 150

private def region444 : PLift (Region 40887289 40990907 2484385 2490245) := ps 103618 5860 126

private def region445 : PLift (Region 40990907 41093683 2490245 2496104) := ps 102776 5859 114

private def region446 : PLift (Region 41093683 41195797 2496104 2501963) := ps 102114 5859 126

private def region447 : PLift (Region 41195797 41299499 2501963 2507822) := ps 103702 5859 122

private def region448 : PLift (Region 41299499 41402411 2507822 2513682) := ps 102912 5860 126

private def region449 : PLift (Region 41402411 41504977 2513682 2519541) := ps 102566 5859 126

private def region450 : PLift (Region 41504977 41609059 2519541 2525400) := ps 104082 5859 124

private def region451 : PLift (Region 41609059 41711959 2525400 2531259) := ps 102900 5859 124

private def region452 : PLift (Region 41711959 41814457 2531259 2537119) := ps 102498 5860 124

private def region453 : PLift (Region 41814457 41917159 2537119 2542978) := ps 102702 5859 120

private def region454 : PLift (Region 41917159 42021241 2542978 2548837) := ps 104082 5859 132

private def region455 : PLift (Region 42021241 42124699 2548837 2554696) := ps 103458 5859 168

private def region456 : PLift (Region 42124699 42226661 2554696 2560556) := ps 101962 5860 122

private def region457 : PLift (Region 42226661 42328493 2560556 2566415) := ps 101832 5859 114

private def region458 : PLift (Region 42328493 42431923 2566415 2572274) := ps 103430 5859 140

private def region459 : PLift (Region 42431923 42534001 2572274 2578133) := ps 102078 5859 116

private def region460 : PLift (Region 42534001 42637831 2578133 2583993) := ps 103830 5860 152

private def region461 : PLift (Region 42637831 42740717 2583993 2589852) := ps 102886 5859 124

private def region462 : PLift (Region 42740717 42843607 2589852 2595711) := ps 102890 5859 142

private def region463 : PLift (Region 42843607 42947341 2595711 2601570) := ps 103734 5859 156

private def region464 : PLift (Region 42947341 43051717 2601570 2607430) := ps 104376 5860 124

private def region465 : PLift (Region 43051717 43154477 2607430 2613289) := ps 102760 5859 138

private def region466 : PLift (Region 43154477 43257041 2613289 2619148) := ps 102564 5859 138

private def region467 : PLift (Region 43257041 43359647 2619148 2625007) := ps 102606 5859 126

private def region468 : PLift (Region 43359647 43462817 2625007 2630867) := ps 103170 5860 134

private def region469 : PLift (Region 43462817 43564973 2630867 2636726) := ps 102156 5859 142

private def region470 : PLift (Region 43564973 43669601 2636726 2642586) := ps 104628 5860 144

private def region471 : PLift (Region 43669601 43772747 2642586 2648445) := ps 103146 5859 120

private def region472 : PLift (Region 43772747 43876397 2648445 2654305) := ps 103650 5860 132

private def region473 : PLift (Region 43876397 43978399 2654305 2660164) := ps 102002 5859 148

private def region474 : PLift (Region 43978399 44081533 2660164 2666023) := ps 103134 5859 126

private def region475 : PLift (Region 44081533 44185579 2666023 2671882) := ps 104046 5859 138

private def region476 : PLift (Region 44185579 44287813 2671882 2677742) := ps 102234 5860 120

private def region477 : PLift (Region 44287813 44392009 2677742 2683601) := ps 104196 5859 150

private def region478 : PLift (Region 44392009 44495333 2683601 2689460) := ps 103324 5859 144

private def region479 : PLift (Region 44495333 44597603 2689460 2695319) := ps 102270 5859 114

private def region480 : PLift (Region 44597603 44700367 2695319 2701179) := ps 102764 5860 140

private def region481 : PLift (Region 44700367 44803397 2701179 2707038) := ps 103030 5859 124

private def region482 : PLift (Region 44803397 44907053 2707038 2712897) := ps 103656 5859 132

private def region483 : PLift (Region 44907053 45010403 2712897 2718756) := ps 103350 5859 134

private def region484 : PLift (Region 45010403 45112933 2718756 2724616) := ps 102530 5860 116

private def region485 : PLift (Region 45112933 45216943 2724616 2730475) := ps 104010 5859 132

private def region486 : PLift (Region 45216943 45318541 2730475 2736334) := ps 101598 5859 132

private def region487 : PLift (Region 45318541 45421781 2736334 2742193) := ps 103240 5859 122

private def region488 : PLift (Region 45421781 45524131 2742193 2748053) := ps 102350 5860 126

private def region489 : PLift (Region 45524131 45626807 2748053 2753912) := ps 102676 5859 132

private def region490 : PLift (Region 45626807 45730591 2753912 2759771) := ps 103784 5859 120

private def region491 : PLift (Region 45730591 45834617 2759771 2765630) := ps 104026 5859 138

private def region492 : PLift (Region 45834617 45936587 2765630 2771490) := ps 101970 5860 122

private def region493 : PLift (Region 45936587 46040693 2771490 2777349) := ps 104106 5859 198

private def region494 : PLift (Region 46040693 46144537 2777349 2783208) := ps 103844 5859 120

private def region495 : PLift (Region 46144537 46247911 2783208 2789067) := ps 103374 5859 108

private def region496 : PLift (Region 46247911 46351559 2789067 2794927) := ps 103648 5860 132

private def region497 : PLift (Region 46351559 46455499 2794927 2800786) := ps 103940 5859 162

private def region498 : PLift (Region 46455499 46558753 2800786 2806645) := ps 103254 5859 132

private def region499 : PLift (Region 46558753 46661581 2806645 2812504) := ps 102828 5859 114

private def region500 : PLift (Region 46661581 46765183 2812504 2818364) := ps 103602 5860 138

private def region501 : PLift (Region 46765183 46868681 2818364 2824223) := ps 103498 5859 138

private def region502 : PLift (Region 46868681 46972073 2824223 2830082) := ps 103392 5859 124

private def region503 : PLift (Region 46972073 47076613 2830082 2835941) := ps 104540 5859 138

private def region504 : PLift (Region 47076613 47179387 2835941 2841801) := ps 102774 5860 162

private def region505 : PLift (Region 47179387 47282827 2841801 2847660) := ps 103440 5859 120

private def region506 : PLift (Region 47282827 47386223 2847660 2853519) := ps 103396 5859 220

private def region507 : PLift (Region 47386223 47490031 2853519 2859378) := ps 103808 5859 176

private def region508 : PLift (Region 47490031 47593673 2859378 2865238) := ps 103642 5860 134

private def region509 : PLift (Region 47593673 47697941 2865238 2871097) := ps 104268 5859 126

private def region510 : PLift (Region 47697941 47802367 2871097 2876956) := ps 104426 5859 140

private def region511 : PLift (Region 47802367 47904977 2876956 2882815) := ps 102610 5859 136

private def region512 : PLift (Region 47904977 48009557 2882815 2888675) := ps 104580 5860 164

private def region513 : PLift (Region 48009557 48113467 2888675 2894534) := ps 103910 5859 132

private def region514 : PLift (Region 48113467 48217249 2894534 2900393) := ps 103782 5859 124

private def region515 : PLift (Region 48217249 48321167 2900393 2906252) := ps 103918 5859 120

private def region516 : PLift (Region 48321167 48425123 2906252 2912112) := ps 103956 5860 148

private def region517 : PLift (Region 48425123 48528157 2912112 2917971) := ps 103034 5859 140

private def region518 : PLift (Region 48528157 48632567 2917971 2923830) := ps 104410 5859 132

private def region519 : PLift (Region 48632567 48737111 2923830 2929689) := ps 104544 5859 118

private def region520 : PLift (Region 48737111 48840499 2929689 2935549) := ps 103388 5860 138

private def region521 : PLift (Region 48840499 48944417 2935549 2941408) := ps 103918 5859 122

private def region522 : PLift (Region 48944417 49048537 2941408 2947267) := ps 104120 5859 146

private def region523 : PLift (Region 49048537 49152437 2947267 2953126) := ps 103900 5859 138

private def region524 : PLift (Region 49152437 49255439 2953126 2958986) := ps 103002 5860 128

private def region525 : PLift (Region 49255439 49359103 2958986 2964845) := ps 103664 5859 158

private def region526 : PLift (Region 49359103 49462573 2964845 2970704) := ps 103470 5859 150

private def region527 : PLift (Region 49462573 49565501 2970704 2976563) := ps 102928 5859 120

private def region528 : PLift (Region 49565501 49668499 2976563 2982423) := ps 102998 5860 118

private def region529 : PLift (Region 49668499 49772599 2982423 2988282) := ps 104100 5859 132

private def region530 : PLift (Region 49772599 49876499 2988282 2994141) := ps 103900 5859 124

private def region531 : PLift (Region 49876499 49979693 2994141 3000000) := ps 103194 5859 156

private theorem certRegion : Region 233 49979693 50 3000000 := (join (join (join (join (join (join (join (join (join (join region0.down region1.down) (join region2.down region3.down)) (join (join region4.down region5.down) (join region6.down region7.down))) (join (join (join region8.down region9.down) (join region10.down region11.down)) (join (join region12.down region13.down) (join region14.down region15.down)))) (join (join (join (join region16.down region17.down) (join region18.down region19.down)) (join (join region20.down region21.down) (join region22.down region23.down))) (join (join (join region24.down region25.down) (join region26.down region27.down)) (join (join region28.down region29.down) (join region30.down region31.down))))) (join (join (join (join (join region32.down region33.down) (join region34.down region35.down)) (join (join region36.down region37.down) (join region38.down region39.down))) (join (join (join region40.down region41.down) (join region42.down region43.down)) (join (join region44.down region45.down) (join region46.down region47.down)))) (join (join (join (join region48.down region49.down) (join region50.down region51.down)) (join (join region52.down region53.down) (join region54.down region55.down))) (join (join (join region56.down region57.down) (join region58.down region59.down)) (join (join region60.down region61.down) (join region62.down region63.down)))))) (join (join (join (join (join (join region64.down region65.down) (join region66.down region67.down)) (join (join region68.down region69.down) (join region70.down region71.down))) (join (join (join region72.down region73.down) (join region74.down region75.down)) (join (join region76.down region77.down) (join region78.down region79.down)))) (join (join (join (join region80.down region81.down) (join region82.down region83.down)) (join (join region84.down region85.down) (join region86.down region87.down))) (join (join (join region88.down region89.down) (join region90.down region91.down)) (join (join region92.down region93.down) (join region94.down region95.down))))) (join (join (join (join (join region96.down region97.down) (join region98.down region99.down)) (join (join region100.down region101.down) (join region102.down region103.down))) (join (join (join region104.down region105.down) (join region106.down region107.down)) (join (join region108.down region109.down) (join region110.down region111.down)))) (join (join (join (join region112.down region113.down) (join region114.down region115.down)) (join (join region116.down region117.down) (join region118.down region119.down))) (join (join (join region120.down region121.down) (join region122.down region123.down)) (join (join region124.down region125.down) (join region126.down region127.down))))))) (join (join (join (join (join (join (join region128.down region129.down) (join region130.down region131.down)) (join (join region132.down region133.down) (join region134.down region135.down))) (join (join (join region136.down region137.down) (join region138.down region139.down)) (join (join region140.down region141.down) (join region142.down region143.down)))) (join (join (join (join region144.down region145.down) (join region146.down region147.down)) (join (join region148.down region149.down) (join region150.down region151.down))) (join (join (join region152.down region153.down) (join region154.down region155.down)) (join (join region156.down region157.down) (join region158.down region159.down))))) (join (join (join (join (join region160.down region161.down) (join region162.down region163.down)) (join (join region164.down region165.down) (join region166.down region167.down))) (join (join (join region168.down region169.down) (join region170.down region171.down)) (join (join region172.down region173.down) (join region174.down region175.down)))) (join (join (join (join region176.down region177.down) (join region178.down region179.down)) (join (join region180.down region181.down) (join region182.down region183.down))) (join (join (join region184.down region185.down) (join region186.down region187.down)) (join (join region188.down region189.down) (join region190.down region191.down)))))) (join (join (join (join (join (join region192.down region193.down) (join region194.down region195.down)) (join (join region196.down region197.down) (join region198.down region199.down))) (join (join (join region200.down region201.down) (join region202.down region203.down)) (join (join region204.down region205.down) (join region206.down region207.down)))) (join (join (join (join region208.down region209.down) (join region210.down region211.down)) (join (join region212.down region213.down) (join region214.down region215.down))) (join (join (join region216.down region217.down) (join region218.down region219.down)) (join (join region220.down region221.down) (join region222.down region223.down))))) (join (join (join (join (join region224.down region225.down) (join region226.down region227.down)) (join (join region228.down region229.down) (join region230.down region231.down))) (join (join (join region232.down region233.down) (join region234.down region235.down)) (join (join region236.down region237.down) (join region238.down region239.down)))) (join (join (join (join region240.down region241.down) (join region242.down region243.down)) (join (join region244.down region245.down) (join region246.down region247.down))) (join (join (join region248.down region249.down) (join region250.down region251.down)) (join (join region252.down region253.down) (join region254.down region255.down)))))))) (join (join (join (join (join (join (join (join region256.down region257.down) (join region258.down region259.down)) (join (join region260.down region261.down) (join region262.down region263.down))) (join (join (join region264.down region265.down) (join region266.down region267.down)) (join (join region268.down region269.down) (join region270.down region271.down)))) (join (join (join (join region272.down region273.down) (join region274.down region275.down)) (join (join region276.down region277.down) (join region278.down region279.down))) (join (join (join region280.down region281.down) (join region282.down region283.down)) (join (join region284.down region285.down) (join region286.down region287.down))))) (join (join (join (join (join region288.down region289.down) (join region290.down region291.down)) (join (join region292.down region293.down) (join region294.down region295.down))) (join (join (join region296.down region297.down) (join region298.down region299.down)) (join (join region300.down region301.down) (join region302.down region303.down)))) (join (join (join (join region304.down region305.down) (join region306.down region307.down)) (join (join region308.down region309.down) (join region310.down region311.down))) (join (join (join region312.down region313.down) (join region314.down region315.down)) (join (join region316.down region317.down) (join region318.down region319.down)))))) (join (join (join (join (join (join region320.down region321.down) (join region322.down region323.down)) (join (join region324.down region325.down) (join region326.down region327.down))) (join (join (join region328.down region329.down) (join region330.down region331.down)) (join (join region332.down region333.down) (join region334.down region335.down)))) (join (join (join (join region336.down region337.down) (join region338.down region339.down)) (join (join region340.down region341.down) (join region342.down region343.down))) (join (join (join region344.down region345.down) (join region346.down region347.down)) (join (join region348.down region349.down) (join region350.down region351.down))))) (join (join (join (join (join region352.down region353.down) (join region354.down region355.down)) (join (join region356.down region357.down) (join region358.down region359.down))) (join (join (join region360.down region361.down) (join region362.down region363.down)) (join (join region364.down region365.down) (join region366.down region367.down)))) (join (join (join (join region368.down region369.down) (join region370.down region371.down)) (join (join region372.down region373.down) (join region374.down region375.down))) (join (join (join region376.down region377.down) (join region378.down region379.down)) (join (join region380.down region381.down) (join region382.down region383.down))))))) (join (join (join (join (join (join (join region384.down region385.down) (join region386.down region387.down)) (join (join region388.down region389.down) (join region390.down region391.down))) (join (join (join region392.down region393.down) (join region394.down region395.down)) (join (join region396.down region397.down) (join region398.down region399.down)))) (join (join (join (join region400.down region401.down) (join region402.down region403.down)) (join (join region404.down region405.down) (join region406.down region407.down))) (join (join (join region408.down region409.down) (join region410.down region411.down)) (join (join region412.down region413.down) (join region414.down region415.down))))) (join (join (join (join (join region416.down region417.down) (join region418.down region419.down)) (join (join region420.down region421.down) (join region422.down region423.down))) (join (join (join region424.down region425.down) (join region426.down region427.down)) (join (join region428.down region429.down) (join region430.down region431.down)))) (join (join (join (join region432.down region433.down) (join region434.down region435.down)) (join (join region436.down region437.down) (join region438.down region439.down))) (join (join (join region440.down region441.down) (join region442.down region443.down)) (join (join region444.down region445.down) (join region446.down region447.down)))))) (join (join (join (join (join (join region448.down region449.down) (join region450.down region451.down)) (join (join region452.down region453.down) (join region454.down region455.down))) (join (join (join region456.down region457.down) (join region458.down region459.down)) (join (join region460.down region461.down) (join region462.down region463.down)))) (join (join (join (join region464.down region465.down) (join region466.down region467.down)) (join (join region468.down region469.down) (join region470.down region471.down))) (join (join (join region472.down region473.down) (join region474.down region475.down)) (join (join region476.down region477.down) (join region478.down region479.down))))) (join (join (join (join (join region480.down region481.down) (join region482.down region483.down)) (join (join region484.down region485.down) (join region486.down region487.down))) (join (join (join region488.down region489.down) (join region490.down region491.down)) (join (join region492.down region493.down) (join region494.down region495.down)))) (join (join (join (join region496.down region497.down) (join region498.down region499.down)) (join (join region500.down region501.down) (join region502.down region503.down))) (join (join (join region504.down region505.down) (join region506.down region507.down)) (join (join region508.down region509.down) (join region510.down region511.down))))))))) (join (join (join (join (join region512.down region513.down) (join region514.down region515.down)) (join (join region516.down region517.down) (join region518.down region519.down))) (join (join (join region520.down region521.down) (join region522.down region523.down)) (join (join region524.down region525.down) (join region526.down region527.down)))) (join (join region528.down region529.down) (join region530.down region531.down))))

private theorem full {n : ℕ} (h : 0<n) (u : n≤3000000) : Target n := by
  cases n with
  | zero => omega
  | succ k =>
    by_cases hk : k<50
    · exact small hk
    · exact (certRegion (by decide +kernel)).2 (k+1) (by omega) u

end OrdowskiGaps

theorem OMA.solution : OMA.R_OeisA40_conjecture_R1.H1 := by
  intro n hn hu
  exact OrdowskiGaps.full hn hu
