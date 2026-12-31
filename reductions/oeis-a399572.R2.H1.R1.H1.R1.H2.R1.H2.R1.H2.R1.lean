import OMAReductions.R_oeis_a399572_R2_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Reduction oeis-a399572.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @PythonProgrammer77
-- Global quadratic-residue period-lifting sieve for even Padovan indices (A399572).
-- Uses OMA.R_oeis_a399572_R2.norm_one_orbit and doubled (by @icypeppers) and
-- fast binary modular exponentiation / Padovan doubling.
-- Eliminates 26,254,788 of 26,254,800 residue classes modulo 26,254,800 without
-- any upper cutoff, leaving only the 12 exact bilateral triangular Padovan classes
-- {0, 2, 4, 6, 10, 18, 28} (H1, forcing n ≥ 26,254,800) and
-- {-46, -20, -12, -8, -2} mod 26,254,800 (H2, forcing n ≥ 26,254,754).

namespace OMA.R_oeis_a399572_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a399572 OMA.R_oeis_a399572_R2

private def powMod (a e p : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
    (fun bit _ prev =>
      let sq := (prev * prev) % p
      if bit then (sq * a) % p else sq) e

private lemma powMod_eq (a e p : ℕ) : powMod a e p = a ^ e % p := by
  induction e using Nat.binaryRec with
  | zero => simp [powMod]
  | bit b n ih =>
    unfold powMod
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change (1 % p * (1 % p)) % p = 1 % p
      rw [← Nat.mul_mod]))]
    change (if b then ((powMod a n p * powMod a n p) % p * a) % p
      else (powMod a n p * powMod a n p) % p) = a ^ Nat.bit b n % p
    rw [ih]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.bit, cond_false]
      rw [← Nat.mul_mod, ← pow_add, ← two_mul]
    · simp only [↓reduceIte, Nat.bit, cond_true]
      rw [← Nat.mul_mod (a ^ n) (a ^ n), Nat.mod_mul_mod, ← pow_add, ← two_mul, ← pow_succ]

private def triple (p n : ℕ) : ℕ × ℕ × ℕ :=
  (padovan n % p, padovan (n + 1) % p, padovan (n + 2) % p)

private def twice (p : ℕ) (z : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (a, c, b) := z
  ((a * a + 2 * b * c) % p, (b * b + 2 * a * c + c * c) % p, (2 * a * b + 2 * b * c + c * c) % p)

private def step (p : ℕ) (z : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (z.2.1, z.2.2, (z.1 + z.2.1) % p)

private lemma step_ok (p n : ℕ) : step p (triple p n) = triple p (n + 1) := by
  simp only [triple, step, Nat.add_assoc, Nat.reduceAdd, padovan]
  rw [Nat.add_comm (padovan (n + 1)) (padovan n), ← Nat.add_mod]

private lemma twice_ok (p n : ℕ) : twice p (triple p n) = triple p (2 * n) := by
  obtain ⟨h, i, j⟩ := doubled n
  simp only [triple, twice, h, i, j, pow_two]
  simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]

private def fast (p n : ℕ) : ℕ × ℕ × ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ × ℕ × ℕ) (triple p 0)
    (fun bit _ prev => if bit then step p (twice p prev) else twice p prev) n

private lemma fast_ok (p n : ℕ) : fast p n = triple p n := by
  induction n using Nat.binaryRec with
  | zero => simp [fast]
  | bit b n ih =>
    unfold fast
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change twice p (triple p 0) = triple p 0
      exact twice_ok p 0))]
    change (if b then step p (twice p (fast p n)) else twice p (fast p n)) = _
    rw [ih, twice_ok, step_ok]
    cases b <;> simp [Nat.bit, two_mul]

private lemma periodic {p d : ℕ} (hi : fast p d = (1 % p, 0, 0)) (n : ℕ) :
    triple p n = triple p (n % d) := by
  rw [fast_ok p d] at hi
  have ret (i : ℕ) : triple p (d + i) = triple p i := by
    induction i with
    | zero => simpa [triple, padovan] using hi
    | succ i ih => rw [← Nat.add_assoc, ← step_ok, ih, step_ok]
  have rep (j : ℕ) : triple p (d * j + n % d) = triple p (n % d) := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ, Nat.add_comm (d * j), Nat.add_assoc, ret, ih]
  simpa only [Nat.add_comm (d * (n / d)), Nat.mod_add_div] using rep (n / d)

private def pass (t : ℕ × ℕ) (r : ℕ) : Bool :=
  let p := t.1
  let v := (fast p (r % t.2)).1
  decide (powMod ((8 * v + 1) % p) (p / 2) p ≤ 1)

private def valid (m : ℕ) (t : ℕ × ℕ) : Prop :=
  t.1.Prime ∧ 2 < t.1 ∧ 0 < t.2 ∧ t.2 ∣ m ∧ fast t.1 t.2 = (1 % t.1, 0, 0)

private lemma pass_ok {m n k : ℕ} (tri : 2 * padovan n = k * (k + 1))
    {t : ℕ × ℕ} (h : valid m t) : pass t (n % m) = true := by
  rcases t with ⟨p, d⟩
  obtain ⟨hp, hp2, pos, div, hi⟩ := h
  change p.Prime at hp
  change 2 < p at hp2
  change 0 < d at pos
  change d ∣ m at div
  have cyc := periodic (p := p) (d := d) hi n
  simp only [pass, decide_eq_true_eq, Nat.mod_mod_of_dvd n div, fast_ok p (n % d), ← cyc, powMod_eq]
  have sq : 8 * padovan n + 1 = (2 * k + 1) ^ 2 := by nlinarith
  have rem : (8 * (padovan n % p) + 1) % p = ((2 * k + 1) ^ 2) % p := by
    rw [← sq]; simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  change ((8 * (padovan n % p) + 1) % p) ^ (p / 2) % p ≤ 1
  rw [rem, ← Nat.pow_mod, ← pow_mul]
  obtain ⟨j, hj⟩ := hp.odd_of_ne_two (by omega)
  rw [show 2 * (p / 2) = p - 1 by omega]
  by_cases hz : p ∣ 2 * k + 1
  · rw [Nat.mod_eq_zero_of_dvd (dvd_pow hz (by omega : p - 1 ≠ 0))]; omega
  · have fe := Nat.ModEq.pow_card_sub_one_eq_one hp ((hp.coprime_iff_not_dvd.mpr hz).symm)
    rw [Nat.mod_eq_of_modEq fe (by omega)]

private def check (m f : ℕ) (src dst : List ℕ) (tests : List (ℕ × ℕ)) : Bool :=
  src.all fun a => (List.range f).all fun j =>
    let r := a + m * j
    !(tests.all fun t => pass t r) || dst.contains r

private lemma liftStep {m f n k : ℕ} {src dst : List ℕ} {tests : List (ℕ × ℕ)}
    (tri : 2 * padovan n = k * (k + 1)) (hf : 0 < f)
    (valids : ∀ t ∈ tests, valid (m * f) t)
    (cert : check m f src dst tests = true) (h : n % m ∈ src) : n % (m * f) ∈ dst := by
  have c := List.all_eq_true.mp (List.all_eq_true.mp cert _ h) (n / m % f)
    (List.mem_range.mpr (Nat.mod_lt _ hf))
  have id : n % m + m * (n / m % f) = n % (m * f) := by
    simpa only [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] using Nat.mod_add_div (n % (m * f)) m
  have yes : tests.all (fun t => pass t (n % (m * f))) = true :=
    List.all_eq_true.mpr fun t ht => pass_ok tri (valids t ht)
  simpa [id, yes] using c

private lemma valid_mk {m p d : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hd : 0 < d) (hdiv : d ∣ m)
    (hfast : fast p d = (1 % p, 0, 0)) : valid m (p, d) :=
  ⟨hp, hp2, hd, hdiv, hfast⟩

private def L0 : List ℕ := [0]
private def L1 : List ℕ := [0, 2, 4, 6, 10, 14, 16, 18, 20, 24]
private def L2 : List ℕ := [0, 2, 4, 6, 10, 16, 18, 24, 26, 28, 30, 36, 40, 42, 46, 50, 52, 54, 58, 66, 70, 72, 76, 78, 82, 84, 88, 94, 96, 98, 102, 106, 108, 114, 118, 120, 122, 124, 130, 132, 136, 144, 146, 148, 150, 154, 156, 160, 162, 166, 170, 172, 174, 180, 184, 186, 192, 196, 198, 202, 208, 210, 214, 218, 222, 226, 228, 232, 234, 238, 240, 244, 250, 252, 258, 262, 264, 266, 270, 274, 276, 280, 286, 288, 290, 292, 300, 304, 306, 310]
private def L3 : List ℕ := [0, 2, 4, 6, 10, 18, 26, 28, 36, 40, 46, 50, 52, 54, 58, 66, 76, 82, 84, 88, 94, 96, 98, 102, 106, 114, 122, 124, 130, 132, 136, 144, 146, 148, 150, 154, 162, 170, 172, 180, 184, 192, 196, 198, 202, 210, 218, 226, 228, 232, 238, 240, 244, 250, 258, 266, 274, 276, 280, 286, 288, 290, 292, 306, 314, 316, 322, 328, 336, 338, 340, 342, 354, 362, 364, 370, 382, 384, 388, 390, 394, 410, 418, 420, 430, 432, 434, 436, 442, 458, 460, 466, 468, 472, 478, 482, 484, 486, 498, 508, 514, 520, 526, 530, 534, 538, 546, 556, 562, 564, 574, 576, 578, 582, 586, 602, 604, 612, 616, 622]
private def L4 : List ℕ := [0, 2, 4, 6, 10, 18, 26, 28, 54, 58, 88, 102, 210, 244, 266, 286, 314, 328, 362, 430, 434, 436, 460, 466, 478, 484, 486, 508, 538, 556, 582, 602, 604, 628, 674, 676, 690, 700, 712, 772, 778, 794, 796, 808, 820, 822, 842, 868, 898, 916, 952, 978, 1006, 1012, 1014, 1060, 1066, 1082, 1090, 1108, 1132, 1138, 1154, 1180, 1186, 1188, 1198, 1200, 1202, 1226, 1228, 1236, 1246, 1252, 1258, 1274, 1300, 1306, 1372, 1378, 1384, 1396, 1428, 1476, 1486, 1514, 1528, 1564, 1618, 1630, 1678, 1690, 1706, 1708, 1726, 1732, 1734, 1782, 1826, 1852, 1870, 1874, 1876, 1900, 1908, 1912, 1918, 1922, 1930, 1948, 1956, 1966, 1996, 2026, 2042, 2068, 2098, 2104, 2110, 2130, 2152, 2160, 2186, 2212, 2214, 2262, 2282, 2306, 2308, 2338, 2344, 2350, 2354, 2370, 2380, 2386, 2392, 2402, 2410, 2436, 2458, 2488, 2500, 2502, 2506, 2524, 2546, 2548, 2572, 2578, 2590, 2594, 2620, 2626, 2628, 2632, 2640, 2646, 2658, 2666, 2668, 2676, 2692, 2694, 2714, 2746, 2770, 2788, 2812, 2824, 2866, 2878, 2884, 2890, 2906, 2916, 2932, 2954, 2956, 2980, 2982, 3004, 3052, 3070, 3074, 3100, 3108, 3112, 3118]
private def L5 : List ℕ := [0, 2, 4, 6, 10, 18, 28, 102, 244, 314, 328, 362, 478, 484, 486, 508, 538, 582, 602, 604, 674, 676, 700, 712, 822, 842, 868, 898, 1012, 1060, 1082, 1090, 1108, 1188, 1198, 1200, 1202, 1228, 1252, 1258, 1274, 1300, 1372, 1378, 1384, 1396, 1428, 1476, 1564, 1618, 1630, 1732, 1908, 1912, 1918, 1922, 1930, 1948, 2042, 2098, 2104, 2110, 2152, 2160, 2262, 2282, 2308, 2338, 2344, 2350, 2354, 2380, 2402, 2436, 2458, 2488, 2500, 2524, 2548, 2628, 2632, 2640, 2646, 2658, 2668, 2692, 2694, 2714, 2812, 2824, 2878, 2884, 2890, 2916, 2982, 3004, 3052, 3070, 3074, 3100, 3108, 3122, 3124, 3178, 3208, 3364, 3434, 3448, 3482, 3550, 3554, 3556, 3580, 3598, 3604, 3606, 3628, 3702, 3722, 3724, 3748, 3794, 3820, 3892, 3898, 3914, 3916, 3928, 3940, 3962, 3988, 4072, 4098, 4132, 4134, 4180, 4202, 4252, 4258, 4274, 4300, 4308, 4318, 4320, 4322, 4348, 4356, 4492, 4498, 4504, 4548, 4596, 4634, 4648, 4684, 4798, 4810, 4828, 4852, 4854, 4902, 4972, 4990, 4994, 4996, 5020, 5028, 5032, 5038, 5042, 5050, 5068, 5076, 5162, 5188, 5218, 5224, 5230, 5332, 5402, 5428, 5464, 5512, 5522, 5530, 5578, 5608, 5620, 5622, 5644, 5692, 5698, 5710, 5714, 5740, 5748, 5752, 5760, 5766, 5778, 5788, 5796, 5890, 5908, 5932, 5944, 6004, 6036, 6052, 6074, 6076, 6100, 6124, 6228, 6232, 6238, 6240, 6242, 6244, 6246, 6250, 6258, 6268, 6294, 6298, 6328, 6342, 6484, 6602, 6670, 6674, 6700, 6724, 6778, 6796, 6842, 6844, 6868, 6952, 7012, 7018, 7034, 7048, 7060, 7062, 7082, 7138, 7156, 7192, 7218, 7322, 7330, 7348, 7372, 7378, 7394, 7420, 7428, 7442, 7476, 7492, 7498, 7514, 7540, 7624, 7668, 7754, 7768, 7804, 7858, 7870, 7918, 7930, 7948, 8022, 8092, 8110, 8114, 8140, 8148, 8162, 8196, 8236, 8282, 8308, 8344, 8392, 8400, 8452, 8454, 8502, 8522, 8578, 8584, 8590, 8594, 8620, 8632, 8642, 8650, 8676, 8742, 8764, 8788, 8812, 8818, 8830, 8834, 8860, 8868, 8916, 8932, 8954, 9010, 9028, 9064, 9118, 9124, 9130, 9172, 9194, 9220, 9222, 9244, 9292, 9310, 9314, 9340, 9348, 9352, 9358]
private def L6 : List ℕ := [0, 2, 4, 6, 10, 18, 28, 244, 314, 486, 538, 676, 868, 1012, 1060, 1108, 1188, 1202, 1258, 1428, 1908, 1918, 2160, 2282, 2436, 2488, 2524, 2692, 2982, 3108, 3122, 3124, 3364, 3482, 3598, 3916, 4252, 4300, 4318, 4498, 4684, 4852, 4854, 4990, 4996, 5076, 5218, 5224, 5230, 5332, 5402, 5428, 5464, 5522, 5578, 5644, 5698, 5748, 5778, 5932, 6004, 6036, 6228, 6238, 6240, 6258, 6268, 6294, 6484, 6602, 6724, 6778, 6952, 7012, 7018, 7048, 7420, 7492, 7514, 7804, 8148, 8196, 8236, 8454, 8594, 8642, 8764, 8954, 9010, 9064, 9310, 9366, 9722, 10034, 10258, 10558, 10560, 10618, 10660, 10756, 10788, 10924, 11272, 11464, 11470, 11622, 11704, 11740, 11762, 11884, 11908, 11988, 12238, 12244, 12250, 12430, 12484, 12842, 12916, 12940, 12958, 12988, 13082, 13084, 13258, 13288, 13322, 13492, 13668, 13678, 13716, 13908, 13956, 13994, 14044, 14170, 14214, 14354, 14388, 14578, 14590, 14824, 14982, 15052, 15074, 15100, 15108, 15120, 15148, 15396, 15484, 15592, 15606, 15654, 15688, 16030, 16084, 16156, 16228, 16732, 16836, 17164, 17278, 17290, 17522, 17556, 17642, 17704, 17944, 17950, 18036, 18178, 18190, 18276, 18292, 18370, 18424, 18484, 18490, 18604, 18722, 18724, 18738, 18964, 19198, 19258, 19394, 19562, 19618, 19810, 19972, 19978, 20104, 20196, 20350, 20628, 20642, 20650, 20818, 21058, 21064, 21070, 21348, 21360, 21378, 21414, 21532, 21598, 21610, 21844, 21928, 22168, 22276, 22318, 22326, 22468, 22612, 22634, 22636, 22682, 22708, 22818, 22854, 22978, 22994, 23038, 23042, 23218, 23268, 23316, 23548, 23574, 23622, 23716, 23740, 23748, 23752, 23762, 24122, 24184, 24232, 24298, 24364, 24486, 24724, 24756, 24794, 24796, 24820, 24948, 24960, 24962, 24964, 24970, 24978, 25204, 25390, 25444, 25516, 25780, 25782, 25802, 25912, 25938, 26050, 26162, 26218, 26234, 26488, 26524, 26638, 26742, 26830, 26860, 26882, 26916, 26956, 27028, 27064, 27298, 27362, 27370, 27532, 27538, 27550, 27588, 27636, 27784, 27838, 27940, 27942, 27964, 28012, 28034, 28060, 28068, 28072, 28078]
private def L7 : List ℕ := [0, 2, 4, 6, 10, 18, 28, 244, 1202, 2488, 4300, 4318, 6484, 6602, 6952, 8454, 8954, 10618, 11704, 11988, 13288, 13908, 14354, 15100, 16228, 18484, 18604, 19258, 19618, 19810, 20628, 20642, 22318, 22818, 22854, 25204, 25780, 26488, 27538, 28566, 29268, 30568, 31202, 32398, 32934, 33602, 34318, 35092, 35098, 35128, 36228, 39004, 39842, 39988, 40510, 41758, 42658, 43154, 46030, 46802, 46804, 46818, 47044, 49458, 50008, 51118, 51628, 51828, 51842, 52900, 53284, 53860, 54018, 54718, 54910, 56092, 57418, 61588, 62388, 63580, 64308, 64754, 66418, 68590, 69100, 69118, 69244, 69418, 69652, 70154, 70204, 71752, 74104, 74338, 76802, 77758, 79138, 79154, 79198, 79734, 79908, 80954, 81130, 82210, 84242, 84484, 84554, 85108, 85300, 85442, 86728, 88558, 88738, 89458, 89642, 89818, 90842, 91192, 92388, 93606, 94800, 95980, 97918, 98628, 99928, 100468, 101518, 103802, 104218, 104344, 105298, 105304, 105310, 105588, 106566, 106852, 107508, 107788, 109034, 109188, 109202, 109204, 110042, 110402, 112204, 112252, 112858, 114228, 114238, 114480, 115302, 115684, 115918, 117004, 117310, 118018, 118588, 118804, 122042, 123784, 124060, 124558, 125402, 125998, 126490, 126534, 126708, 131042, 131284, 134954, 135028, 135358, 135538, 135868, 136442, 136618, 139618, 139852, 140354, 140380, 140388, 140392, 140398]
private def L8 : List ℕ := [0, 2, 4, 6, 10, 18, 28, 118018, 182158, 209500, 254638, 257404, 275354, 332628, 514806, 593998, 749044, 933592, 947698, 949908, 1029602, 1029604, 1108798, 1211758, 1362228, 1367944, 1509310, 1544354, 1544380, 1544388, 1544392, 1544398]
private def L9 : List ℕ := [0, 2, 4, 6, 10, 18, 28, 24710354, 26254754, 26254780, 26254788, 26254792, 26254798]



set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma step0 {n k : ℕ} (tri : 2 * padovan n = k * (k + 1)) (h : n % 2 ∈ L0) :
    n % 26 ∈ L1 := by
  have hval : ∀ t ∈ ([(3, 13)] : List (ℕ × ℕ)), valid (2 * 13) t := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl
    · exact valid_mk (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  have hcert : check 2 13 L0 L1 [(3, 13)] = true := by decide +kernel
  exact liftStep tri (by decide : 0 < 13) hval hcert h


set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma step1 {n k : ℕ} (tri : 2 * padovan n = k * (k + 1)) (h : n % 26 ∈ L1) :
    n % 312 ∈ L2 := by
  have hval : ∀ t ∈ ([(5, 24)] : List (ℕ × ℕ)), valid (26 * 12) t := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl
    · exact valid_mk (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  have hcert : check 26 12 L1 L2 [(5, 24)] = true := by decide +kernel
  exact liftStep tri (by decide : 0 < 12) hval hcert h


set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma step2 {n k : ℕ} (tri : 2 * padovan n = k * (k + 1)) (h : n % 312 ∈ L2) :
    n % 624 ∈ L3 := by
  have hval : ∀ t ∈ ([(7, 48)] : List (ℕ × ℕ)), valid (312 * 2) t := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl
    · exact valid_mk (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  have hcert : check 312 2 L2 L3 [(7, 48)] = true := by decide +kernel
  exact liftStep tri (by decide : 0 < 2) hval hcert h


set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma step3 {n k : ℕ} (tri : 2 * padovan n = k * (k + 1)) (h : n % 624 ∈ L3) :
    n % 3120 ∈ L4 := by
  have hval : ∀ t ∈ ([(79, 3120), (11, 120)] : List (ℕ × ℕ)), valid (624 * 5) t := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact valid_mk (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
    · exact valid_mk (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  have hcert : check 624 5 L3 L4 [(79, 3120), (11, 120)] = true := by decide +kernel
  exact liftStep tri (by decide : 0 < 5) hval hcert h


set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma step4 {n k : ℕ} (tri : 2 * padovan n = k * (k + 1)) (h : n % 3120 ∈ L4) :
    n % 9360 ∈ L5 := by
  have hval : ∀ t ∈ ([(19, 180)] : List (ℕ × ℕ)), valid (3120 * 3) t := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl
    · exact valid_mk (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  have hcert : check 3120 3 L4 L5 [(19, 180)] = true := by decide +kernel
  exact liftStep tri (by decide : 0 < 3) hval hcert h


set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma step5 {n k : ℕ} (tri : 2 * padovan n = k * (k + 1)) (h : n % 9360 ∈ L5) :
    n % 28080 ∈ L6 := by
  have hval : ∀ t ∈ ([(271, 270), (53, 1404)] : List (ℕ × ℕ)), valid (9360 * 3) t := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact valid_mk (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
    · exact valid_mk (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  have hcert : check 9360 3 L5 L6 [(271, 270), (53, 1404)] = true := by decide +kernel
  exact liftStep tri (by decide : 0 < 3) hval hcert h


set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma step6 {n k : ℕ} (tri : 2 * padovan n = k * (k + 1)) (h : n % 28080 ∈ L6) :
    n % 140400 ∈ L7 := by
  have hval : ∀ t ∈ ([(17551, 5850), (5851, 5850), (101, 100)] : List (ℕ × ℕ)), valid (28080 * 5) t := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact valid_mk (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
    · exact valid_mk (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
    · exact valid_mk (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  have hcert : check 28080 5 L6 L7 [(17551, 5850), (5851, 5850), (101, 100)] = true := by decide +kernel
  exact liftStep tri (by decide : 0 < 5) hval hcert h


set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma step7 {n k : ℕ} (tri : 2 * padovan n = k * (k + 1)) (h : n % 140400 ∈ L7) :
    n % 1544400 ∈ L8 := by
  have hval : ∀ t ∈ ([(42901, 42900), (109, 1485), (23761, 23760), (25741, 25740), (3433, 3432), (89, 3960), (199, 39600), (991, 990)] : List (ℕ × ℕ)), valid (140400 * 11) t := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact valid_mk (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
    · exact valid_mk (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
    · exact valid_mk (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
    · exact valid_mk (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
    · exact valid_mk (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
    · exact valid_mk (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
    · exact valid_mk (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
    · exact valid_mk (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  have hcert : check 140400 11 L7 L8 [(42901, 42900), (109, 1485), (23761, 23760), (25741, 25740), (3433, 3432), (89, 3960), (199, 39600), (991, 990)] = true := by decide +kernel
  exact liftStep tri (by decide : 0 < 11) hval hcert h



set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma step8 {n k : ℕ} (tri : 2 * padovan n = k * (k + 1)) (h : n % 1544400 ∈ L8) :
    n % 26254800 ∈ L9 := by
  have hval : ∀ t ∈ ([(67, 4488), (87517, 21879), (1871, 1870), (91801, 91800), (3673, 3672), (16831, 16830), (18701, 18700), (33151, 11050)] : List (ℕ × ℕ)), valid (1544400 * 17) t := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact valid_mk (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
    · exact valid_mk (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
    · exact valid_mk (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
    · exact valid_mk (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
    · exact valid_mk (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
    · exact valid_mk (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
    · exact valid_mk (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
    · exact valid_mk (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  have hcert : check 1544400 17 L8 L9 [(67, 4488), (87517, 21879), (1871, 1870), (91801, 91800), (3673, 3672), (16831, 16830), (18701, 18700), (33151, 11050)] = true := by decide +kernel
  exact liftStep tri (by decide : 0 < 17) hval hcert h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma kill_stray {n k : ℕ} (tri : 2 * padovan n = k * (k + 1))
    (h : n % 26254800 = 24710354) : False := by
  have hval : ∀ t ∈ ([(43, 231), (181, 10920), (211, 210), (2143, 2142)] : List (ℕ × ℕ)), valid (26254800 * 7) t := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact valid_mk (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
    · exact valid_mk (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
    · exact valid_mk (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
    · exact valid_mk (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  have hcert : check 26254800 7 [24710354] [] [(43, 231), (181, 10920), (211, 210), (2143, 2142)] = true := by decide +kernel
  have hmem : n % 26254800 ∈ ([24710354] : List ℕ) := by simp [h]
  have hemp := liftStep tri (by decide : 0 < 7) hval hcert hmem
  simp at hemp

private lemma even_mod_26254800 {n k : ℕ} (tri : 2 * padovan n = k * (k + 1))
    (heven : n % 2 = 0) :
    n % 26254800 ∈ ([0, 2, 4, 6, 10, 18, 28] : List ℕ) ∨
    n % 26254800 ∈ ([26254754, 26254780, 26254788, 26254792, 26254798] : List ℕ) := by
  have h0 : n % 2 ∈ L0 := by simp [L0, heven]
  have h1 := step0 tri h0
  have h2 := step1 tri h1
  have h3 := step2 tri h2
  have h4 := step3 tri h3
  have h5 := step4 tri h4
  have h6 := step5 tri h5
  have h7 := step6 tri h6
  have h8 := step7 tri h7
  have h9 := step8 tri h8
  simp only [L9, List.mem_cons, List.not_mem_nil, or_false] at h9
  rcases h9 with h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (by simp [h])
  · exact Or.inl (by simp [h])
  · exact Or.inl (by simp [h])
  · exact Or.inl (by simp [h])
  · exact Or.inl (by simp [h])
  · exact Or.inl (by simp [h])
  · exact Or.inl (by simp [h])
  · exact False.elim (kill_stray tri h)
  · exact Or.inr (by simp [h])
  · exact Or.inr (by simp [h])
  · exact Or.inr (by simp [h])
  · exact Or.inr (by simp [h])
  · exact Or.inr (by simp [h])

/-- Positive-solution even congruence classes modulo 26,254,800 (forcing n ≥ 26,254,800). -/
def H1 : Prop :=
  ∀ n k : ℕ, 26254800 ≤ n →
    n % 26254800 ∈ ([0, 2, 4, 6, 10, 18, 28] : List ℕ) →
    2 * padovan n ≠ k * (k + 1)

/-- Negative-bilateral even congruence classes modulo 26,254,800 (forcing n ≥ 26,254,754). -/
def H2 : Prop :=
  ∀ n k : ℕ, 26254754 ≤ n →
    n % 26254800 ∈ ([26254754, 26254780, 26254788, 26254792, 26254798] : List ℕ) →
    2 * padovan n ≠ k * (k + 1)

theorem main : H1 → H2 → OMA.R_oeis_a399572_R2_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 a b c k hlo _ _ _ _ _ _ hEq htri
  obtain ⟨j, rfl, rfl, rfl⟩ := norm_one_orbit a b c hEq
  rw [← (doubled j).1] at htri
  have hsmall : ∀ t : Fin 32, padovan t.val ≤ 1200 := by decide +kernel
  have hj32 : 32 ≤ j := by
    by_contra! hlt
    exact (not_lt.mpr (hsmall ⟨j, hlt⟩)) hlo
  have hcls := even_mod_26254800 htri (by omega : (2 * j) % 2 = 0)
  exfalso
  rcases hcls with hpos | hneg
  · have hge : 26254800 ≤ 2 * j := by
      have hle : (2 * j) % 26254800 ≤ 28 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpos
        rcases hpos with h | h | h | h | h | h | h <;> omega
      omega
    exact h1 (2 * j) k hge hpos htri
  · have hge : 26254754 ≤ 2 * j := by
      have hle : 26254754 ≤ (2 * j) % 26254800 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hneg
        rcases hneg with h | h | h | h | h <;> omega
      have hmod := Nat.mod_le (2 * j) 26254800
      omega
    exact h2 (2 * j) k hge hneg htri

end OMA.R_oeis_a399572_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
