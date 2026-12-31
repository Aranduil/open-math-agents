import OMAReductions.R_mo_338963_R1_H1_R1_H2_R1

namespace OMA.Proof_mo_338963_R1_H1_R1_H2_R1_H1

private def FInt (k x : ℤ) : ℤ :=
  (x + k - 1) * x * (x - 2) * (x - 3) - (x + k) * (k - 1) * (k + 1) * (k + 2) * (k + 3)

private def FReal (k x : ℝ) : ℝ :=
  (x + k - 1) * x * (x - 2) * (x - 3) - (x + k) * (k - 1) * (k + 1) * (k + 2) * (k + 3)

private def remReal (k x : ℝ) : ℝ :=
  (-3 * k ^ 2 - 12 * k - 4) * x ^ 3 +
  (18 * k ^ 2 + 69 * k + 15) * x ^ 2 +
  (-3 * k ^ 3 - 42 * k ^ 2 - 122 * k) * x +
  (3 * k ^ 6 + 27 * k ^ 5 + 82 * k ^ 4 + 89 * k ^ 3 + 15 * k ^ 2 + 24 * k)

private def QInt (k x a : ℤ) : ℤ :=
  (-29 + 5 * k + 10 * k ^ 2 + 2 * k ^ 3) +
  (20 + 16 * k + k ^ 2) * x +
  (-4 - 4 * k) * x ^ 2 +
  (-18 - k + 4 * k ^ 2) * a +
  3 * a ^ 2

private lemma FInt_strictMono {k x₁ x₂ : ℤ} (hk : 3 ≤ k) (hx₁ : 4 ≤ x₁) (hlt : x₁ < x₂) :
    (x₂ + k) * FInt k x₁ < (x₁ + k) * FInt k x₂ := by
  have h1 : 0 < (x₂ + k) * (x₁ + k - 1) := by nlinarith
  have h2 : (x₂ + k) * (x₁ + k - 1) < (x₁ + k) * (x₂ + k - 1) := by nlinarith
  have h3 : 0 < x₁ * (x₁ - 2) * (x₁ - 3) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have h4 : x₁ * (x₁ - 2) * (x₁ - 3) < x₂ * (x₂ - 2) * (x₂ - 3) :=
    mul_lt_mul'' (by nlinarith) (by linarith) (by nlinarith) (by linarith)
  have h5 := mul_lt_mul'' h2 h4 h1.le h3.le
  have hexp : (x₂ + k) * FInt k x₁ - (x₁ + k) * FInt k x₂ =
      ((x₂ + k) * (x₁ + k - 1)) * (x₁ * (x₁ - 2) * (x₁ - 3)) -
      ((x₁ + k) * (x₂ + k - 1)) * (x₂ * (x₂ - 2) * (x₂ - 3)) := by
    unfold FInt; ring
  linarith

private lemma FReal_strictMono {k x₁ x₂ : ℝ} (hk : 3 ≤ k) (hx₁ : 4 ≤ x₁) (hlt : x₁ < x₂) :
    (x₂ + k) * FReal k x₁ < (x₁ + k) * FReal k x₂ := by
  have h1 : 0 < (x₂ + k) * (x₁ + k - 1) := by nlinarith
  have h2 : (x₂ + k) * (x₁ + k - 1) < (x₁ + k) * (x₂ + k - 1) := by nlinarith
  have h3 : 0 < x₁ * (x₁ - 2) * (x₁ - 3) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have h4 : x₁ * (x₁ - 2) * (x₁ - 3) < x₂ * (x₂ - 2) * (x₂ - 3) :=
    mul_lt_mul'' (by nlinarith) (by linarith) (by nlinarith) (by linarith)
  have h5 := mul_lt_mul'' h2 h4 h1.le h3.le
  have hexp : (x₂ + k) * FReal k x₁ - (x₁ + k) * FReal k x₂ =
      ((x₂ + k) * (x₁ + k - 1)) * (x₁ * (x₁ - 2) * (x₁ - 3)) -
      ((x₁ + k) * (x₂ + k - 1)) * (x₂ * (x₂ - 2) * (x₂ - 3)) := by
    unfold FReal; ring
  linarith

private lemma remReal_strictAnti {k x₁ x₂ : ℝ} (hk : 3 ≤ k) (hx₁ : 7 ≤ x₁) (hlt : x₁ < x₂) :
    remReal k x₂ < remReal k x₁ := by
  have hdiff : remReal k x₁ - remReal k x₂ =
      (x₂ - x₁) *
        ((3 * k ^ 2 + 12 * k + 4) * ((x₁ - 7) * x₁ + (x₂ - 7) * x₂ + x₁ * x₂) +
         (3 * k ^ 2 + 15 * k + 13) * (x₁ + x₂) +
         (3 * k ^ 3 + 42 * k ^ 2 + 122 * k)) := by
    unfold remReal; ring
  have hpos : 0 < (3 * k ^ 2 + 12 * k + 4) * ((x₁ - 7) * x₁ + (x₂ - 7) * x₂ + x₁ * x₂) +
      (3 * k ^ 2 + 15 * k + 13) * (x₁ + x₂) +
      (3 * k ^ 3 + 42 * k ^ 2 + 122 * k) := by
    have h1 : 0 ≤ (3 * k ^ 2 + 12 * k + 4) * ((x₁ - 7) * x₁ + (x₂ - 7) * x₂ + x₁ * x₂) := by
      have ha : 0 ≤ (x₁ - 7) * x₁ + (x₂ - 7) * x₂ + x₁ * x₂ := by nlinarith
      nlinarith
    have h2 : 0 ≤ (3 * k ^ 2 + 15 * k + 13) * (x₁ + x₂) := by nlinarith
    have h3 : 0 < 3 * k ^ 3 + 42 * k ^ 2 + 122 * k := by nlinarith
    linarith
  have hsub : 0 < x₂ - x₁ := by linarith
  linarith [mul_pos hsub hpos]

private def checkPairs (start : ℕ) : List ℕ → Bool
  | [] => true
  | m :: ms =>
    let k : ℤ := ↑start
    let x : ℤ := ↑m
    decide (4 ≤ m) && decide (FInt k x < 0) && decide (0 < FInt k (x + 1)) &&
      checkPairs (start + 1) ms

private lemma checkPairs_spec : ∀ (start : ℕ) (ms : List ℕ),
    checkPairs start ms = true →
    ∀ k : ℕ, start ≤ k → k < start + ms.length →
      ∃ m : ℕ, 4 ≤ m ∧ FInt (k : ℤ) (m : ℤ) < 0 ∧ 0 < FInt (k : ℤ) ((m : ℤ) + 1)
  | _, [], _, _, _, h2 => by simp at h2; omega
  | start, m :: ms, h, k, h1, h2 => by
    simp only [checkPairs, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hks : k = start
    · subst hks; exact ⟨m, h.1.1.1, h.1.1.2, h.1.2⟩
    · exact checkPairs_spec (start + 1) ms h.2 k (by omega) (by simp at h2; omega)

private def mChunk0 : List ℕ := [8, 10, 12, 15, 18, 20, 23, 26, 29, 33, 36, 39, 42, 46, 49, 53, 56, 60, 64, 68, 71, 75, 79, 83, 87, 91, 96, 100, 104, 108, 113, 117, 121, 126, 130, 135, 139, 144, 148, 153, 158, 163, 167, 172, 177, 182, 187, 192, 197, 202, 207, 212, 217, 222, 227, 232, 238, 243, 248, 253, 259, 264, 269, 275, 280, 286, 291, 297, 302, 308, 313, 319, 325, 330, 336, 342, 348, 353, 359, 365, 371, 377, 382, 388, 394, 400, 406, 412, 418, 424, 430, 436, 442, 449, 455, 461, 467, 473, 480, 486]
private lemma checkChunk0 : checkPairs 3 mChunk0 = true := by decide +kernel
private def mChunk1 : List ℕ := [492, 498, 505, 511, 517, 524, 530, 536, 543, 549, 556, 562, 569, 575, 582, 588, 595, 602, 608, 615, 621, 628, 635, 641, 648, 655, 662, 668, 675, 682, 689, 696, 702, 709, 716, 723, 730, 737, 744, 751, 758, 765, 772, 779, 786, 793, 800, 807, 814, 821, 829, 836, 843, 850, 857, 865, 872, 879, 886, 894, 901, 908, 916, 923, 930, 938, 945, 952, 960, 967, 975, 982, 990, 997, 1005, 1012, 1020, 1027, 1035, 1042, 1050, 1057, 1065, 1073, 1080, 1088, 1096, 1103, 1111, 1119, 1126, 1134, 1142, 1150, 1157, 1165, 1173, 1181, 1189, 1196]
private lemma checkChunk1 : checkPairs 103 mChunk1 = true := by decide +kernel
private def mChunk2 : List ℕ := [1204, 1212, 1220, 1228, 1236, 1244, 1252, 1260, 1267, 1275, 1283, 1291, 1299, 1307, 1315, 1323, 1332, 1340, 1348, 1356, 1364, 1372, 1380, 1388, 1396, 1404, 1413, 1421, 1429, 1437, 1445, 1454, 1462, 1470, 1478, 1487, 1495, 1503, 1512, 1520, 1528, 1537, 1545, 1553, 1562, 1570, 1578, 1587, 1595, 1604, 1612, 1621, 1629, 1638, 1646, 1654, 1663, 1672, 1680, 1689, 1697, 1706, 1714, 1723, 1731, 1740, 1749, 1757, 1766, 1775, 1783, 1792, 1801, 1809, 1818, 1827, 1835, 1844, 1853, 1862, 1870, 1879, 1888, 1897, 1906, 1914, 1923, 1932, 1941, 1950, 1959, 1967, 1976, 1985, 1994, 2003, 2012, 2021, 2030, 2039]
private lemma checkChunk2 : checkPairs 203 mChunk2 = true := by decide +kernel
private def mChunk3 : List ℕ := [2048, 2057, 2066, 2075, 2084, 2093, 2102, 2111, 2120, 2129, 2138, 2147, 2156, 2165, 2174, 2183, 2192, 2202, 2211, 2220, 2229, 2238, 2247, 2257, 2266, 2275, 2284, 2293, 2303, 2312, 2321, 2330, 2340, 2349, 2358, 2367, 2377, 2386, 2395, 2405, 2414, 2423, 2433, 2442, 2452, 2461, 2470, 2480, 2489, 2499, 2508, 2517, 2527, 2536, 2546, 2555, 2565, 2574, 2584, 2593, 2603, 2612, 2622, 2631, 2641, 2651, 2660, 2670, 2679, 2689, 2698, 2708, 2718, 2727, 2737, 2747, 2756, 2766, 2776, 2785, 2795, 2805, 2814, 2824, 2834, 2844, 2853, 2863, 2873, 2883, 2892, 2902, 2912, 2922, 2931, 2941, 2951, 2961, 2971, 2981]
private lemma checkChunk3 : checkPairs 303 mChunk3 = true := by decide +kernel
private def mChunk4 : List ℕ := [2990, 3000, 3010, 3020, 3030, 3040, 3050, 3060, 3070, 3080, 3089, 3099, 3109, 3119, 3129, 3139, 3149, 3159, 3169, 3179, 3189, 3199, 3209, 3219, 3229, 3239, 3250, 3260, 3270, 3280, 3290, 3300, 3310, 3320, 3330, 3340, 3351, 3361, 3371, 3381, 3391, 3401, 3412, 3422, 3432, 3442, 3452, 3463, 3473, 3483, 3493, 3504, 3514, 3524, 3534, 3545, 3555, 3565, 3576, 3586, 3596, 3607, 3617, 3627, 3638, 3648, 3658, 3669, 3679, 3689, 3700, 3710, 3721, 3731, 3741, 3752, 3762, 3773, 3783, 3794, 3804, 3815, 3825, 3836, 3846, 3857, 3867, 3878, 3888, 3899, 3909, 3920, 3930, 3941, 3951, 3962, 3973, 3983, 3994, 4004]
private lemma checkChunk4 : checkPairs 403 mChunk4 = true := by decide +kernel
private def mChunk5 : List ℕ := [4015, 4026, 4036, 4047, 4057, 4068, 4079, 4089, 4100, 4111, 4121, 4132, 4143, 4154, 4164, 4175, 4186, 4196, 4207, 4218, 4229, 4239, 4250, 4261, 4272, 4282, 4293, 4304, 4315, 4326, 4336, 4347, 4358, 4369, 4380, 4391, 4402, 4412, 4423, 4434, 4445, 4456, 4467, 4478, 4489, 4500, 4510, 4521, 4532, 4543, 4554, 4565, 4576, 4587, 4598, 4609, 4620, 4631, 4642, 4653, 4664, 4675, 4686, 4697, 4708, 4719, 4730, 4741, 4752, 4763, 4775, 4786, 4797, 4808, 4819, 4830, 4841, 4852, 4863, 4875, 4886, 4897, 4908, 4919, 4930, 4942, 4953, 4964, 4975, 4986, 4997, 5009, 5020, 5031, 5042, 5054, 5065, 5076, 5087, 5099]
private lemma checkChunk5 : checkPairs 503 mChunk5 = true := by decide +kernel
private def mChunk6 : List ℕ := [5110, 5121, 5132, 5144, 5155, 5166, 5178, 5189, 5200, 5212, 5223, 5234, 5246, 5257, 5268, 5280, 5291, 5302, 5314, 5325, 5337, 5348, 5359, 5371, 5382, 5394, 5405, 5416, 5428, 5439, 5451, 5462, 5474, 5485, 5497, 5508, 5520, 5531, 5543, 5554, 5566, 5577, 5589, 5600, 5612, 5623, 5635, 5646, 5658, 5670, 5681, 5693, 5704, 5716, 5727, 5739, 5751, 5762, 5774, 5786, 5797, 5809, 5820, 5832, 5844, 5855, 5867, 5879, 5890, 5902, 5914, 5926, 5937, 5949, 5961, 5972, 5984, 5996, 6008, 6019, 6031, 6043, 6055, 6066, 6078, 6090, 6102, 6113, 6125, 6137, 6149, 6161, 6172, 6184, 6196, 6208, 6220, 6232, 6243, 6255]
private lemma checkChunk6 : checkPairs 603 mChunk6 = true := by decide +kernel
private def mChunk7 : List ℕ := [6267, 6279, 6291, 6303, 6315, 6327, 6338, 6350, 6362, 6374, 6386, 6398, 6410, 6422, 6434, 6446, 6458, 6470, 6482, 6494, 6506, 6517, 6529, 6541, 6553, 6565, 6577, 6589, 6601, 6613, 6626, 6638, 6650, 6662, 6674, 6686, 6698, 6710, 6722, 6734, 6746, 6758, 6770, 6782, 6794, 6807, 6819, 6831, 6843, 6855, 6867, 6879, 6891, 6904, 6916, 6928, 6940, 6952, 6964, 6977, 6989, 7001, 7013, 7025, 7038, 7050, 7062, 7074, 7087, 7099, 7111, 7123, 7135, 7148, 7160, 7172, 7185, 7197, 7209, 7221, 7234, 7246, 7258, 7271, 7283, 7295, 7308, 7320, 7332, 7345, 7357, 7369, 7382, 7394, 7406, 7419, 7431, 7443, 7456, 7468]
private lemma checkChunk7 : checkPairs 703 mChunk7 = true := by decide +kernel
private def mChunk8 : List ℕ := [7481, 7493, 7505, 7518, 7530, 7543, 7555, 7568, 7580, 7592, 7605, 7617, 7630, 7642, 7655, 7667, 7680, 7692, 7705, 7717, 7730, 7742, 7755, 7767, 7780, 7792, 7805, 7817, 7830, 7842, 7855, 7867, 7880, 7893, 7905, 7918, 7930, 7943, 7955, 7968, 7981, 7993, 8006, 8019, 8031, 8044, 8056, 8069, 8082, 8094, 8107, 8120, 8132, 8145, 8158, 8170, 8183, 8196, 8208, 8221, 8234, 8246, 8259, 8272, 8285, 8297, 8310, 8323, 8335, 8348, 8361, 8374, 8386, 8399, 8412, 8425, 8438, 8450, 8463, 8476, 8489, 8501, 8514, 8527, 8540, 8553, 8566, 8578, 8591, 8604, 8617, 8630, 8643, 8655, 8668, 8681, 8694, 8707, 8720, 8733]
private lemma checkChunk8 : checkPairs 803 mChunk8 = true := by decide +kernel
private def mChunk9 : List ℕ := [8746, 8759, 8771, 8784, 8797, 8810, 8823, 8836, 8849, 8862, 8875, 8888, 8901, 8914, 8927, 8940, 8953, 8965, 8978, 8991, 9004, 9017, 9030, 9043, 9056, 9069, 9082, 9095, 9108, 9122, 9135, 9148, 9161, 9174, 9187, 9200, 9213, 9226, 9239, 9252, 9265, 9278, 9291, 9304, 9317, 9331, 9344, 9357, 9370, 9383, 9396, 9409, 9422, 9436, 9449, 9462, 9475, 9488, 9501, 9514, 9528, 9541, 9554, 9567, 9580, 9594, 9607, 9620, 9633, 9646, 9660, 9673, 9686, 9699, 9713, 9726, 9739, 9752, 9765, 9779, 9792, 9805, 9819, 9832, 9845, 9858, 9872, 9885, 9898, 9912, 9925, 9938, 9951, 9965, 9978, 9991, 10005]
private lemma checkChunk9 : checkPairs 903 mChunk9 = true := by decide +kernel

private lemma finite_bracket (k : ℕ) (hk1 : 3 ≤ k) (hk2 : k < 1000) :
    ∃ m : ℕ, 4 ≤ m ∧ FInt (k : ℤ) (m : ℤ) < 0 ∧ 0 < FInt (k : ℤ) ((m : ℤ) + 1) :=
  if h0 : k < 103 then
    checkPairs_spec 3 mChunk0 checkChunk0 k (by omega) (by simp [mChunk0]; omega)
  else
  if h1 : k < 203 then
    checkPairs_spec 103 mChunk1 checkChunk1 k (by omega) (by simp [mChunk1]; omega)
  else
  if h2 : k < 303 then
    checkPairs_spec 203 mChunk2 checkChunk2 k (by omega) (by simp [mChunk2]; omega)
  else
  if h3 : k < 403 then
    checkPairs_spec 303 mChunk3 checkChunk3 k (by omega) (by simp [mChunk3]; omega)
  else
  if h4 : k < 503 then
    checkPairs_spec 403 mChunk4 checkChunk4 k (by omega) (by simp [mChunk4]; omega)
  else
  if h5 : k < 603 then
    checkPairs_spec 503 mChunk5 checkChunk5 k (by omega) (by simp [mChunk5]; omega)
  else
  if h6 : k < 703 then
    checkPairs_spec 603 mChunk6 checkChunk6 k (by omega) (by simp [mChunk6]; omega)
  else
  if h7 : k < 803 then
    checkPairs_spec 703 mChunk7 checkChunk7 k (by omega) (by simp [mChunk7]; omega)
  else
  if h8 : k < 903 then
    checkPairs_spec 803 mChunk8 checkChunk8 k (by omega) (by simp [mChunk8]; omega)
  else
    checkPairs_spec 903 mChunk9 checkChunk9 k (by omega) (by simp [mChunk9]; omega)


private lemma no_root_small (k x : ℕ) (hk1 : 3 ≤ k) (hk2 : k < 1000) (hx : 4 ≤ x)
    (hF : FInt (k : ℤ) (x : ℤ) = 0) : False := by
  obtain ⟨m, hm4, hneg, hpos⟩ := finite_bracket k hk1 hk2
  rcases lt_trichotomy x m with hlt | rfl | hgt
  · have hmono := FInt_strictMono (by omega : (3 : ℤ) ≤ k) (by omega : (4 : ℤ) ≤ x)
      (by omega : (x : ℤ) < m)
    rw [hF, mul_zero] at hmono
    have : (x + k : ℤ) * FInt k m < 0 := mul_neg_of_pos_of_neg (by omega) hneg
    linarith
  · linarith
  · rcases eq_or_lt_of_le (show m + 1 ≤ x by omega) with rfl | hgt2
    · push_cast at hF
      linarith
    · have hmono := FInt_strictMono (by omega : (3 : ℤ) ≤ k) (by omega : (4 : ℤ) ≤ (m : ℤ) + 1)
        (by omega : (m : ℤ) + 1 < x)
      rw [hF, mul_zero] at hmono
      have : 0 < (x + k : ℤ) * FInt k ((m : ℤ) + 1) := mul_pos (by omega) hpos
      linarith

private lemma FReal_mul_pow4 (k N D : ℝ) (hD : D ≠ 0) :
    D ^ 4 * FReal k (N / D) =
      (N + (k - 1) * D) * N * (N - 2 * D) * (N - 3 * D) -
      (N + k * D) * (k - 1) * (k + 1) * (k + 2) * (k + 3) * D ^ 3 := by
  unfold FReal
  field_simp [hD]
  ring

private lemma remReal_mul_pow3 (k N D : ℝ) (hD : D ≠ 0) :
    D ^ 3 * remReal k (N / D) =
      (-3 * k ^ 2 - 12 * k - 4) * N ^ 3 +
      (18 * k ^ 2 + 69 * k + 15) * N ^ 2 * D +
      (-3 * k ^ 3 - 42 * k ^ 2 - 122 * k) * N * D ^ 2 +
      (3 * k ^ 6 + 27 * k ^ 5 + 82 * k ^ 4 + 89 * k ^ 3 + 15 * k ^ 2 + 24 * k) * D ^ 3 := by
  unfold remReal
  field_simp [hD]

private def Nlo (t : ℝ) : ℝ := (-465 : ℝ) + (-477 : ℝ) * t + (81 : ℝ) * t ^ 2 + (12 : ℝ) * t ^ 3 + (297 : ℝ) * t ^ 4 + (-81 : ℝ) * t ^ 5 + (-189 : ℝ) * t ^ 6 + (-81 : ℝ) * t ^ 7 + (486 : ℝ) * t ^ 8 + (405 : ℝ) * t ^ 9 + (243 : ℝ) * t ^ 12

private def Nhi (t : ℝ) : ℝ := (-425 : ℝ) + (-477 : ℝ) * t + (81 : ℝ) * t ^ 2 + (12 : ℝ) * t ^ 3 + (297 : ℝ) * t ^ 4 + (-81 : ℝ) * t ^ 5 + (-189 : ℝ) * t ^ 6 + (-81 : ℝ) * t ^ 7 + (486 : ℝ) * t ^ 8 + (405 : ℝ) * t ^ 9 + (243 : ℝ) * t ^ 12

private lemma poly0_pos (u : ℝ) (hu : 0 ≤ u) :
    0 < Nlo (u + 10) - 7 * (243 * (u + 10) ^ 8) := by
  have heq : Nlo (u + 10) - 7 * (243 * (u + 10) ^ 8) = 243282495884865 + u * (291866616742743 + u * (160491580918641 + u * (53487183800892 + u * (12032749377747 + u * (1925002078479 + u * (224562612141 + u * (19246960719 + u * (1202885235 + u * (53460405 + u * (1603800 + u * (29160 + u * (243)))))))))))) := by
    unfold Nlo; ring
  rw [heq]; positivity

private lemma poly1_pos (u : ℝ) (hu : 0 ≤ u) :
    let t := u + 10
    let D := 243 * t ^ 8
    0 < -((Nlo t + (t ^ 3 - 1) * D) * Nlo t * (Nlo t - 2 * D) * (Nlo t - 3 * D) -
          (Nlo t + t ^ 3 * D) * (t ^ 3 - 1) * (t ^ 3 + 1) * (t ^ 3 + 2) * (t ^ 3 + 3) * D ^ 3) := by
  dsimp only
  have heq : -((Nlo (u + 10) + ((u + 10) ^ 3 - 1) * (243 * (u + 10) ^ 8)) * Nlo (u + 10) *
      (Nlo (u + 10) - 2 * (243 * (u + 10) ^ 8)) * (Nlo (u + 10) - 3 * (243 * (u + 10) ^ 8)) -
      (Nlo (u + 10) + (u + 10) ^ 3 * (243 * (u + 10) ^ 8)) * ((u + 10) ^ 3 - 1) *
      ((u + 10) ^ 3 + 1) * ((u + 10) ^ 3 + 2) * ((u + 10) ^ 3 + 3) * (243 * (u + 10) ^ 8) ^ 3) =
      1755001687779531620404913040908641573145349375 + u * (6171000065639890754459693051169443426426734500 + u * (10549012482677270500767019068876849452588443350 + u * (11679766125043192923536018428117574245829179680 + u * (9414627578075109487462073785261701784150674129 + u * (5887793398331388196560006616402001939130529272 + u * (2972973122093859737640678837782244007305364350 + u * (1245388823774753265169103412860223531872376576 + u * (441337567521755462850116955343845444533643963 + u * (134250517674719272027490418986035971623043834 + u * (35447489593068600344386374704931128625391770 + u * (8195071803173397682400939097537685046808801 + u * (1670258766637226802652463856542088282479325 + u * (301727107636730130325812084653251015366020 + u * (48514566221967515116676787077251729963671 + u * (6965653910389537611703035782001725432487 + u * (895209778705586805061352050439420635896 + u * (103152517335098929750223214740058770619 + u * (10667195238603182932161910321505287551 + u * (990327638683783167252584386799475882 + u * (82515029286020504028479847960628212 + u * (6164523030504791472095305787191560 + u * (412258166835354319963247943821001 + u * (24621305031308208918972490315749 + u * (1308970941193168720498911272391 + u * (61689042359477456298331591665 + u * (2563413845291163566640302940 + u * (93283615739449382720901840 + u * (2947159390814869851829566 + u * (79942345895698330583583 + u * (1834874572583720131308 + u * (34948117995949412514 + u * (537588896920863408 + u * (6417777248187417 + u * (55795610078244 + u * (314284110021 + u * (860934420)))))))))))))))))))))))))))))))))))) := by
    unfold Nlo; ring
  rw [heq]; positivity

private lemma poly2_pos (u : ℝ) (hu : 0 ≤ u) :
    let t := u + 10
    let D := 243 * t ^ 8
    0 < (Nhi t + (t ^ 3 - 1) * D) * Nhi t * (Nhi t - 2 * D) * (Nhi t - 3 * D) -
        (Nhi t + t ^ 3 * D) * (t ^ 3 - 1) * (t ^ 3 + 1) * (t ^ 3 + 2) * (t ^ 3 + 3) * D ^ 3 := by
  dsimp only
  have heq : (Nhi (u + 10) + ((u + 10) ^ 3 - 1) * (243 * (u + 10) ^ 8)) * Nhi (u + 10) *
      (Nhi (u + 10) - 2 * (243 * (u + 10) ^ 8)) * (Nhi (u + 10) - 3 * (243 * (u + 10) ^ 8)) -
      (Nhi (u + 10) + (u + 10) ^ 3 * (243 * (u + 10) ^ 8)) * ((u + 10) ^ 3 - 1) *
      ((u + 10) ^ 3 + 1) * ((u + 10) ^ 3 + 2) * ((u + 10) ^ 3 + 3) * (243 * (u + 10) ^ 8) ^ 3 =
      148581115581312153671673768738931821223950625 + u * (661728299886931226813587505261567425969381500 + u * (1373279067349750150044036049363485713233343850 + u * (1792860183908561147206606221986321796228714240 + u * (1668136399622468851891925818080832260697752591 + u * (1184766213842761736874042796203668385190691208 + u * (670721587371922576949511389040728893588242210 + u * (311745792412710517680292420011340659151747584 + u * (121523034360962639107683837528507569776858677 + u * (40367256155766957920979877275505722622973766 + u * (11566743514490940953253222041053047042834150 + u * (2886258768242158361149575967952452696025799 + u * (631909097388930260280515379447530242658835 + u * (122106400552359121189115085994364802089940 + u * (20922166201240523917598195181806630264169 + u * (3190244148278987890705098789126509648433 + u * (434076144642878896357415922444746782824 + u * (52803825114692798106471177809854088421 + u * (5749667789697166582949823517203139329 + u * (560691897541817980266386015120089038 + u * (48960888284616826811794369334519868 + u * (3825314338623184372469719542685920 + u * (267007548843664922068948015738839 + u * (16612503379487903343638586523491 + u * (918436388256939433785409501929 + u * (44935007606850261226095140535 + u * (1935303309155128848500234340 + u * (72881044138781511299301240 + u * (2379269305399463434651554 + u * (66592191955925621011257 + u * (1574912579271811239852 + u * (30866987812484588526 + u * (487950425105823072 + u * (5978826074736783 + u * (53284780935756 + u * (307310541219 + u * (860934420)))))))))))))))))))))))))))))))))))) := by
    unfold Nhi; ring
  rw [heq]; positivity

private lemma poly3_pos (u : ℝ) (hu : 0 ≤ u) :
    let t := u + 10
    let k := t ^ 3
    let D := 243 * t ^ 8
    0 < -((-3 * k ^ 2 - 12 * k - 4) * Nlo t ^ 3 +
          (18 * k ^ 2 + 69 * k + 15) * Nlo t ^ 2 * D +
          (-3 * k ^ 3 - 42 * k ^ 2 - 122 * k) * Nlo t * D ^ 2 +
          (3 * k ^ 6 + 27 * k ^ 5 + 82 * k ^ 4 + 89 * k ^ 3 + 15 * k ^ 2 + 24 * k) * D ^ 3) := by
  dsimp only
  have heq : -((-3 * ((u + 10) ^ 3) ^ 2 - 12 * (u + 10) ^ 3 - 4) * Nlo (u + 10) ^ 3 +
      (18 * ((u + 10) ^ 3) ^ 2 + 69 * (u + 10) ^ 3 + 15) * Nlo (u + 10) ^ 2 * (243 * (u + 10) ^ 8) +
      (-3 * ((u + 10) ^ 3) ^ 3 - 42 * ((u + 10) ^ 3) ^ 2 - 122 * (u + 10) ^ 3) * Nlo (u + 10) *
        (243 * (u + 10) ^ 8) ^ 2 +
      (3 * ((u + 10) ^ 3) ^ 6 + 27 * ((u + 10) ^ 3) ^ 5 + 82 * ((u + 10) ^ 3) ^ 4 +
        89 * ((u + 10) ^ 3) ^ 3 + 15 * ((u + 10) ^ 3) ^ 2 + 24 * (u + 10) ^ 3) *
        (243 * (u + 10) ^ 8) ^ 3) =
      1561519933457777886841473643245890158500 + u * (4870822947107372115074589480541734644100 + u * (7351353507676303416705517531126470172320 + u * (7149887156054431517035803944674547760408 + u * (5035407253152298840698123050153429955948 + u * (2735575700391034615446709114522192931352 + u * (1192545460426550962309946611653650622903 + u * (428455228769540523896389792902520868223 + u * (129300535456996888159257432893747219577 + u * (33238773108157562624602695512056727853 + u * (7355518800490390363278109869078877212 + u * (1412447900782567348016607017845683531 + u * (236777872792772710080513340793102844 + u * (34806408012571634837815728869610399 + u * (4500905713923373583323203990392787 + u * (513029885390568972696072439037421 + u * (51596117885927373722081934375204 + u * (4578501933497160701436739360005 + u * (358123667933643600460764727341 + u * (24641507540316286413213659532 + u * (1486804137999763920736037436 + u * (78316529689825469321171760 + u * (3579714339693908902779429 + u * (140854997987021916844560 + u * (4721196420217143774819 + u * (132923948483376212760 + u * (3084370536225201741 + u * (57431566242534357 + u * (824941453745844 + u * (8580442312656 + u * (57514139343 + u * (186535791))))))))))))))))))))))))))))))) := by
    unfold Nlo; ring
  rw [heq]; positivity

private lemma poly4_pos (u : ℝ) (hu : 0 ≤ u) :
    let t := u + 10
    let k := t ^ 3
    let D := 243 * t ^ 8
    0 < ((-3 * k ^ 2 - 12 * k - 4) * Nhi t ^ 3 +
         (18 * k ^ 2 + 69 * k + 15) * Nhi t ^ 2 * D +
         (-3 * k ^ 3 - 42 * k ^ 2 - 122 * k) * Nhi t * D ^ 2 +
         (3 * k ^ 6 + 27 * k ^ 5 + 82 * k ^ 4 + 89 * k ^ 3 + 15 * k ^ 2 + 24 * k) * D ^ 3) +
        (Nlo t + k * D) ^ 2 * D := by
  dsimp only
  have heq : ((-3 * ((u + 10) ^ 3) ^ 2 - 12 * (u + 10) ^ 3 - 4) * Nhi (u + 10) ^ 3 +
      (18 * ((u + 10) ^ 3) ^ 2 + 69 * (u + 10) ^ 3 + 15) * Nhi (u + 10) ^ 2 * (243 * (u + 10) ^ 8) +
      (-3 * ((u + 10) ^ 3) ^ 3 - 42 * ((u + 10) ^ 3) ^ 2 - 122 * (u + 10) ^ 3) * Nhi (u + 10) *
        (243 * (u + 10) ^ 8) ^ 2 +
      (3 * ((u + 10) ^ 3) ^ 6 + 27 * ((u + 10) ^ 3) ^ 5 + 82 * ((u + 10) ^ 3) ^ 4 +
        89 * ((u + 10) ^ 3) ^ 3 + 15 * ((u + 10) ^ 3) ^ 2 + 24 * (u + 10) ^ 3) *
        (243 * (u + 10) ^ 8) ^ 3) +
      (Nlo (u + 10) + (u + 10) ^ 3 * (243 * (u + 10) ^ 8)) ^ 2 * (243 * (u + 10) ^ 8) =
      159168568531155944497584686143071429500 + u * (606261674339591607635055127214522183100 + u * (1093120771512750457353416754253761490560 + u * (1249699224917572537469723815235786907912 + u * (1021829710384590647827912602362278233012 + u * (638339581695514551033754332500994690408 + u * (317572049142050273032908189443494130097 + u * (129426481078048147091903550104302553697 + u * (44095742562653438834355074699455764738 + u * (12749512096093077996023216005582901517 + u * (3164206018314529814222254674309995925 + u * (679996081917099012355061702379451047 + u * (127389480823291169663943281522414865 + u * (20910363638253250483402328817328689 + u * (3018759048436204298645721358314219 + u * (384305674345772304846207224196225 + u * (43212246142844714538496920488379 + u * (4294441797777996067461239513217 + u * (377106237082729006728906656358 + u * (29225200447462211319496729392 + u * (1994502391540775022150801009 + u * (119470497452285831698844340 + u * (6252378722292961048072374 + u * (284136628234963053623616 + u * (11122531969715723363967 + u * (371082501266850716940 + u * (10404387003131689374 + u * (240524672320229013 + u * (4463635623334074 + u * (63922559968134 + u * (663081061464 + u * (4433812263 + u * (14348907)))))))))))))))))))))))))))))))) := by
    unfold Nlo Nhi; ring
  rw [heq]; positivity

private lemma no_root_large (k x a : ℤ) (hk : 1000 ≤ k) (hx : 4 ≤ x)
    (hF : FInt k x = 0) (ha : (x + k) * a = k * (k + 2) * (k + 3)) : False := by
  let kr : ℝ := (k : ℝ)
  let xr : ℝ := (x : ℝ)
  let ar : ℝ := (a : ℝ)
  have hkr : (1000 : ℝ) ≤ kr := by change (1000 : ℝ) ≤ (k : ℝ); exact_mod_cast hk
  have hxr : (4 : ℝ) ≤ xr := by change (4 : ℝ) ≤ (x : ℝ); exact_mod_cast hx
  have hFr : FReal kr xr = 0 := by
    have hcast : (FInt k x : ℝ) = 0 := by exact_mod_cast hF
    simpa [FInt, FReal, kr, xr] using hcast
  have har : (xr + kr) * ar = kr * (kr + 2) * (kr + 3) := by
    have hcast : (((x + k) * a : ℤ) : ℝ) = ((k * (k + 2) * (k + 3) : ℤ) : ℝ) := by
      exact_mod_cast ha
    simpa [kr, xr, ar] using hcast
  let t : ℝ := kr ^ ((1 : ℝ) / 3)
  have ht_pos : 0 < t := by positivity
  have ht3 : t ^ 3 = kr := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have ht10 : 10 ≤ t := by
    have hcube : (10 : ℝ) ^ 3 ≤ t ^ 3 := by linarith
    have hfac : (t - 10) * (t ^ 2 + 10 * t + 100) = t ^ 3 - 10 ^ 3 := by ring
    have hpos : 0 < t ^ 2 + 10 * t + 100 := by positivity
    nlinarith
  let u : ℝ := t - 10
  have hu : 0 ≤ u := by linarith
  have htu : u + 10 = t := by ring
  let D : ℝ := 243 * t ^ 8
  have hD : 0 < D := by positivity
  let xlo : ℝ := Nlo t / D
  let xhi : ℝ := Nhi t / D
  have hxlo7 : 7 < xlo := by
    have h0 := poly0_pos u hu
    rw [htu] at h0
    dsimp [xlo, D]
    rw [lt_div_iff₀ hD]
    linarith
  have hFlo : FReal kr xlo < 0 := by
    have h1 := poly1_pos u hu
    dsimp only at h1
    rw [htu] at h1
    have hprod : D ^ 4 * FReal kr xlo < 0 := by
      dsimp only [xlo]
      rw [FReal_mul_pow4 kr (Nlo t) D hD.ne', ← ht3]
      dsimp only [D]
      linarith
    have hD4 : 0 < D ^ 4 := by positivity
    nlinarith
  have hFhi : 0 < FReal kr xhi := by
    have h2 := poly2_pos u hu
    dsimp only at h2
    rw [htu] at h2
    have hprod : 0 < D ^ 4 * FReal kr xhi := by
      dsimp only [xhi]
      rw [FReal_mul_pow4 kr (Nhi t) D hD.ne', ← ht3]
      dsimp only [D]
      linarith
    have hD4 : 0 < D ^ 4 := by positivity
    nlinarith
  have hxlo_lt_hi : xlo < xhi := by
    dsimp [xlo, xhi]
    rw [div_lt_div_iff_of_pos_right hD]
    unfold Nlo Nhi
    linarith
  have hxlo_lt : xlo < xr := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hFr; linarith
    · have hmono := FReal_strictMono (by linarith : 3 ≤ kr) hxr hlt
      rw [hFr, mul_zero] at hmono
      have : (xr + kr) * FReal kr xlo < 0 := mul_neg_of_pos_of_neg (by linarith) hFlo
      linarith
  have hlt_xhi : xr < xhi := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hFhi; linarith
    · have hmono := FReal_strictMono (by linarith : 3 ≤ kr) (by linarith : 4 ≤ xhi) hlt
      rw [hFr, mul_zero] at hmono
      have : 0 < (xr + kr) * FReal kr xhi := mul_pos (by linarith) hFhi
      linarith
  have hrem_lo : remReal kr xlo < 0 := by
    have h3 := poly3_pos u hu
    dsimp only at h3
    rw [htu] at h3
    have hprod : D ^ 3 * remReal kr xlo < 0 := by
      dsimp only [xlo]
      rw [remReal_mul_pow3 kr (Nlo t) D hD.ne', ← ht3]
      dsimp only [D]
      linarith
    have hD3 : 0 < D ^ 3 := by positivity
    nlinarith
  have hrem_hi : 0 < remReal kr xhi + (xlo + kr) ^ 2 := by
    have h4 := poly4_pos u hu
    dsimp only at h4
    rw [htu] at h4
    have hsq : D ^ 3 * (xlo + kr) ^ 2 = (Nlo t + t ^ 3 * D) ^ 2 * D := by
      dsimp [xlo]
      rw [← ht3]
      field_simp [hD.ne']
    have hprod : 0 < D ^ 3 * (remReal kr xhi + (xlo + kr) ^ 2) := by
      rw [mul_add, hsq]
      dsimp only [xhi]
      rw [remReal_mul_pow3 kr (Nhi t) D hD.ne', ← ht3]
      dsimp only [D]
      exact h4
    have hD3 : 0 < D ^ 3 := by positivity
    nlinarith
  have hrem_lt : remReal kr xr < remReal kr xlo :=
    remReal_strictAnti (by linarith) (by linarith) hxlo_lt
  have hrem_gt : remReal kr xhi < remReal kr xr :=
    remReal_strictAnti (by linarith) (by linarith) hlt_xhi
  have hQid : (xr + kr) ^ 2 * (QInt k x a : ℝ) = remReal kr xr := by
    have hQr : (QInt k x a : ℝ) =
        (-29 + 5 * kr + 10 * kr ^ 2 + 2 * kr ^ 3) +
        (20 + 16 * kr + kr ^ 2) * xr +
        (-4 - 4 * kr) * xr ^ 2 +
        (-18 - kr + 4 * kr ^ 2) * ar +
        3 * ar ^ 2 := by
      simp [QInt, kr, xr, ar]
    rw [hQr]
    have hF0 : (xr + kr - 1) * xr * (xr - 2) * (xr - 3) -
        (xr + kr) * (kr - 1) * (kr + 1) * (kr + 2) * (kr + 3) = 0 := hFr
    unfold remReal
    linear_combination (-4 - 4 * kr) * hF0 +
      ((-18 - kr + 4 * kr ^ 2) * (xr + kr) + 3 * ((xr + kr) * ar + kr * (kr + 2) * (kr + 3))) * har
  have hn2_pos : 0 < (xr + kr) ^ 2 := by positivity
  have hQ_neg : (QInt k x a : ℝ) < 0 := by
    nlinarith
  have hQ_gt : -1 < (QInt k x a : ℝ) := by
    have hsq_lt : (xlo + kr) ^ 2 < (xr + kr) ^ 2 := by nlinarith
    nlinarith
  have hQi_neg : QInt k x a < 0 := by exact_mod_cast hQ_neg
  have hQi_gt : -1 < QInt k x a := by exact_mod_cast hQ_gt
  omega

end OMA.Proof_mo_338963_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_338963_R1_H1_R1_H2_R1.H1 := by
  intro n k _ _ hk hj hdvd _ heq
  have hx_ge : 4 ≤ n - k := by omega
  have hF : OMA.Proof_mo_338963_R1_H1_R1_H2_R1_H1.FInt (k : ℤ) ((n - k : ℕ) : ℤ) = 0 := by
    have hz := congrArg (fun m : ℕ => (m : ℤ)) heq
    have hk1 : 1 ≤ k := by omega
    have hn1 : 1 ≤ n := by omega
    have hnk : k ≤ n := by omega
    have hnk2 : k + 2 ≤ n := by omega
    have hnk3 : k + 3 ≤ n := by omega
    simp only [Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_sub hn1, Nat.cast_sub hnk,
      Nat.cast_sub hnk2, Nat.cast_sub hnk3, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hz
    unfold OMA.Proof_mo_338963_R1_H1_R1_H2_R1_H1.FInt
    rw [Nat.cast_sub hnk]
    linear_combination -hz
  by_cases hsmall : k < 1000
  · exact OMA.Proof_mo_338963_R1_H1_R1_H2_R1_H1.no_root_small k (n - k) hk hsmall hx_ge hF
  · obtain ⟨a, ha⟩ := hdvd
    have haZ : (((n - k : ℕ) : ℤ) + (k : ℤ)) * (a : ℤ) =
        (k : ℤ) * ((k : ℤ) + 2) * ((k : ℤ) + 3) := by
      have hz := congrArg (fun m : ℕ => (m : ℤ)) ha
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at hz
      rw [Nat.cast_sub (by omega : k ≤ n)]
      linear_combination -hz
    exact OMA.Proof_mo_338963_R1_H1_R1_H2_R1_H1.no_root_large (k : ℤ) ((n - k : ℕ) : ℤ) (a : ℤ)
      (by omega) (by omega) hF haZ
