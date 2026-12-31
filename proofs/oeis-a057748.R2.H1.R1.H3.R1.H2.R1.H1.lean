import OMAReductions.R_oeis_a057748_R2_H1_R1_H3_R1_H2_R1

-- Proof of H1 for 800 < k <= 1600 (12k + 7 in [9619, 19207]).
-- Uses the inverse Ulam sieve stability certification and a covering witness table.

namespace OMA.TwinLuckySeven_800_1600

open OMA.S_oeis_a057748

private def sieveStep (L i : ℕ) : ℕ :=
  i + i / (L - 1)

private def applySieve : List ℕ → ℕ → ℕ
  | [], i => i
  | L :: Ls, i => applySieve Ls (sieveStep L i)

private def generalStage (base : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, i => base i
  | k + 1, i => generalStage base k (sieveStep (generalStage base k (k + 1)) i)

private lemma luckyStage_eq (k i : ℕ) :
    luckyStage k i = generalStage (fun j => 2 * j + 1) k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [luckyStage, generalStage, sieveStep]
    rw [ih, ih]

private lemma evenLuckyStage_eq (k i : ℕ) :
    evenLuckyStage k i = generalStage (fun j => 2 * j + 2) k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [evenLuckyStage, generalStage, sieveStep]
    rw [ih, ih]

private lemma sieveStep_strictMono (L : ℕ) : StrictMono (sieveStep L) := by
  intro a b hab
  simp only [sieveStep]
  have hd : a / (L - 1) ≤ b / (L - 1) := Nat.div_le_div_right (Nat.le_of_lt hab)
  omega

private lemma sieveStep_le (L i : ℕ) : i ≤ sieveStep L i :=
  Nat.le_add_right i _

private lemma generalStage_strictMono {base : ℕ → ℕ} (hbase : StrictMono base) (k : ℕ) :
    StrictMono (generalStage base k) := by
  induction k with
  | zero => exact hbase
  | succ k ih =>
    intro a b hab
    exact ih (sieveStep_strictMono _ hab)

private lemma generalStage_base_le {base : ℕ → ℕ} (hbase : StrictMono base) (k i : ℕ) :
    base i ≤ generalStage base k i := by
  induction k generalizing i with
  | zero => exact le_rfl
  | succ k ih =>
    calc base i ≤ generalStage base k i := ih i
      _ ≤ generalStage base k (sieveStep (generalStage base k (k + 1)) i) :=
        (generalStage_strictMono hbase k).monotone (sieveStep_le _ i)
      _ = generalStage base (k + 1) i := rfl

private lemma generalStage_step_eq {base : ℕ → ℕ} {k i : ℕ}
    (h : i + 1 < generalStage base k (k + 1)) :
    generalStage base (k + 1) i = generalStage base k i := by
  have hd : i / (generalStage base k (k + 1) - 1) = 0 := Nat.div_eq_of_lt (by omega)
  simp only [generalStage, sieveStep, hd, Nat.add_zero]

private lemma generalStage_div_mono {base : ℕ → ℕ} (hbase : StrictMono base)
    {k₀ k : ℕ} (hk : k₀ ≤ k) :
    generalStage base k₀ (k₀ + 1) ≤ generalStage base k (k + 1) := by
  induction k with
  | zero =>
    have : k₀ = 0 := by omega
    subst this
    exact le_rfl
  | succ k ih =>
    by_cases h : k₀ ≤ k
    · refine le_trans (ih h) ?_
      have hmono := generalStage_strictMono hbase k
      calc generalStage base k (k + 1)
          ≤ generalStage base k (k + 2) := hmono.monotone (by omega)
        _ ≤ generalStage base k (sieveStep (generalStage base k (k + 1)) (k + 2)) :=
            hmono.monotone (sieveStep_le _ (k + 2))
        _ = generalStage base (k + 1) (k + 2) := rfl
    · have : k₀ = k + 1 := by omega
      subst this
      exact le_rfl

private lemma generalStage_stable_from_self {base : ℕ → ℕ}
    (hbase : StrictMono base) (hge : ∀ i, i + 1 ≤ base i) {n k : ℕ} (hnk : n ≤ k) :
    generalStage base k n = generalStage base n n := by
  induction k with
  | zero =>
    have : n = 0 := by omega
    subst this
    rfl
  | succ k ih =>
    by_cases h : n ≤ k
    · have hL : n + 1 < generalStage base k (k + 1) := by
        have h1 : k + 2 ≤ base (k + 1) := hge (k + 1)
        have h2 : base (k + 1) ≤ generalStage base k (k + 1) :=
          generalStage_base_le hbase k (k + 1)
        omega
      rw [generalStage_step_eq hL, ih h]
    · have : n = k + 1 := by omega
      subst this
      rfl

private lemma generalStage_stable_above {base : ℕ → ℕ}
    (hbase : StrictMono base) {k₀ k i : ℕ} (hk : k₀ ≤ k)
    (hi : i + 1 < generalStage base k₀ (k₀ + 1)) :
    generalStage base k i = generalStage base k₀ i := by
  induction k with
  | zero =>
    have : k₀ = 0 := by omega
    subst this
    rfl
  | succ k ih =>
    by_cases h : k₀ ≤ k
    · have hL : i + 1 < generalStage base k (k + 1) :=
        lt_of_lt_of_le hi (generalStage_div_mono hbase h)
      rw [generalStage_step_eq hL, ih h]
    · have : k₀ = k + 1 := by omega
      subst this
      rfl

private def ValidLs (base : ℕ → ℕ) : List ℕ → Prop
  | [] => True
  | L :: Ls => L = base (applySieve Ls (Ls.length + 1)) ∧ ValidLs base Ls

private lemma generalStage_eq_applySieve {base : ℕ → ℕ} {Ls : List ℕ}
    (hv : ValidLs base Ls) (i : ℕ) :
    generalStage base Ls.length i = base (applySieve Ls i) := by
  induction Ls generalizing i with
  | nil => rfl
  | cons L Ls ih =>
    rcases hv with ⟨hL, hrest⟩
    simp only [List.length_cons, generalStage, applySieve]
    rw [ih hrest (Ls.length + 1), ← hL, ih hrest]

private def checkValidLsAux (base : ℕ → ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | len, L :: Ls =>
    (L == base (applySieve Ls len)) && checkValidLsAux base (len - 1) Ls

private lemma validLs_of_checkAux {base : ℕ → ℕ} : ∀ Ls : List ℕ,
    checkValidLsAux base Ls.length Ls = true → ValidLs base Ls
  | [], _ => trivial
  | L :: Ls, h => by
    simp only [List.length_cons, checkValidLsAux, Bool.and_eq_true, beq_iff_eq] at h
    have hsub : Ls.length + 1 - 1 = Ls.length := by omega
    rw [hsub] at h
    exact ⟨h.1, validLs_of_checkAux Ls h.2⟩

private lemma exists_stage_eq_of_validLs {base : ℕ → ℕ}
    (hbase : StrictMono base) (hge : ∀ i, i + 1 ≤ base i)
    {Ls : List ℕ} (hv : ValidLs base Ls) {i : ℕ}
    (hi : i + 1 < base (applySieve Ls (Ls.length + 1))) :
    ∃ n : ℕ, generalStage base n n = base (applySieve Ls i) := by
  refine ⟨i, ?_⟩
  have hval := generalStage_eq_applySieve hv i
  have hdiv := generalStage_eq_applySieve hv (Ls.length + 1)
  by_cases hle : i ≤ Ls.length
  · rw [← hval, generalStage_stable_from_self hbase hge hle]
  · rw [← hval, generalStage_stable_above hbase (by omega : Ls.length ≤ i) (by rwa [hdiv])]

private def checkTwinList (base : ℕ → ℕ) (Ls : List ℕ) (bound : ℕ) :
    List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (m, i₁, i₂) :: rest =>
    let v₁ := base (applySieve Ls i₁)
    let v₂ := base (applySieve Ls i₂)
    (i₁ + 1 < bound) && (i₂ + 1 < bound) && (v₁ == m) &&
      ((v₂ == m + 2) || ((2 ≤ m) && (v₂ == m - 2))) &&
      checkTwinList base Ls bound rest

private lemma checkTwinList_sound {base : ℕ → ℕ}
    (hbase : StrictMono base) (hge : ∀ i, i + 1 ≤ base i)
    {Ls : List ℕ} (hv : ValidLs base Ls)
    {bound : ℕ} (hbound : bound ≤ base (applySieve Ls (Ls.length + 1)))
    {entries : List (ℕ × ℕ × ℕ)} (hchk : checkTwinList base Ls bound entries = true)
    {m : ℕ} (hm : m ∈ entries.map Prod.fst) :
    (∃ n, generalStage base n n = m) ∧
      ((∃ n, generalStage base n n = m + 2) ∨ (2 ≤ m ∧ ∃ n, generalStage base n n = m - 2)) := by
  induction entries with
  | nil => cases hm
  | cons entry rest ih =>
    rcases entry with ⟨e, i₁, i₂⟩
    simp only [checkTwinList, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨hi₁, hi₂⟩, hv₁⟩, hv₂⟩, hrest⟩
    simp only [List.map_cons, List.mem_cons] at hm
    rcases hm with rfl | hmem
    · have h1 := exists_stage_eq_of_validLs hbase hge hv (lt_of_lt_of_le hi₁ hbound)
      have h2 := exists_stage_eq_of_validLs hbase hge hv (lt_of_lt_of_le hi₂ hbound)
      rw [hv₁] at h1
      refine ⟨h1, ?_⟩
      rcases hv₂ with hplus | ⟨hge2, hminus⟩
      · rw [hplus] at h2; exact Or.inl h2
      · rw [hminus] at h2; exact Or.inr ⟨hge2, h2⟩
    · exact ih hrest hmem

private def oddBase (j : ℕ) : ℕ := 2 * j + 1
private def evenBase (j : ℕ) : ℕ := 2 * j + 2

private lemma oddBase_strictMono : StrictMono oddBase := by
  intro a b hab; simp only [oddBase]; omega

private lemma evenBase_strictMono : StrictMono evenBase := by
  intro a b hab; simp only [evenBase]; omega

private lemma oddBase_ge (i : ℕ) : i + 1 ≤ oddBase i := by
  simp only [oddBase]; omega

private lemma evenBase_ge (i : ℕ) : i + 1 ≤ evenBase i := by
  simp only [evenBase]; omega

private def oddLsRev : List ℕ := [
  289, 285, 283, 273, 267, 261, 259, 241, 237, 235, 231, 223,
  219, 211, 205, 201, 195, 193, 189, 171, 169, 163, 159, 151,
  141, 135, 133, 129, 127, 115, 111, 105, 99, 93, 87, 79,
  75, 73, 69, 67, 63, 51, 49, 43, 37, 33, 31, 25,
  21, 15, 13, 9, 7, 3
]

private def evenLsRev : List ℕ := [
  1986, 1978, 1974, 1972, 1962, 1954, 1940, 1932, 1930, 1922, 1900, 1892,
  1890, 1862, 1858, 1850, 1846, 1844, 1842, 1836, 1826, 1818, 1814, 1804,
  1802, 1794, 1780, 1770, 1762, 1750, 1740, 1734, 1708, 1706, 1698, 1690,
  1686, 1684, 1682, 1676, 1674, 1668, 1652, 1650, 1626, 1622, 1620, 1612,
  1604, 1594, 1590, 1588, 1580, 1572, 1546, 1540, 1538, 1524, 1514, 1508,
  1498, 1492, 1484, 1482, 1478, 1476, 1466, 1462, 1458, 1452, 1426, 1420,
  1414, 1412, 1394, 1382, 1370, 1364, 1354, 1350, 1348, 1346, 1338, 1334,
  1330, 1316, 1314, 1306, 1300, 1298, 1270, 1268, 1258, 1250, 1242, 1236,
  1228, 1220, 1218, 1210, 1206, 1196, 1188, 1186, 1174, 1162, 1156, 1142,
  1138, 1126, 1114, 1108, 1094, 1092, 1090, 1078, 1074, 1068, 1058, 1050,
  1044, 1036, 1030, 1010, 1002, 998, 996, 994, 986, 982, 972, 966,
  964, 962, 954, 946, 938, 922, 916, 914, 906, 900, 886, 884,
  882, 874, 870, 868, 852, 838, 826, 822, 818, 804, 794, 790,
  780, 778, 772, 754, 746, 742, 740, 738, 724, 716, 714, 710,
  708, 706, 690, 684, 674, 666, 660, 646, 644, 642, 630, 628,
  614, 602, 598, 596, 588, 586, 578, 570, 548, 546, 534, 532,
  524, 522, 518, 516, 502, 498, 490, 482, 474, 470, 458, 452,
  442, 438, 436, 434, 426, 420, 418, 406, 394, 390, 388, 386,
  374, 372, 362, 358, 354, 346, 332, 326, 324, 314, 310, 308,
  300, 298, 290, 282, 278, 268, 262, 260, 246, 244, 234, 230,
  228, 218, 214, 212, 198, 196, 186, 182, 178, 172, 170, 164,
  150, 148, 140, 138, 132, 130, 118, 116, 114, 108, 102, 100,
  98, 90, 84, 76, 70, 68, 58, 54, 52, 50, 44, 42,
  36, 34, 26, 22, 20, 18, 12, 10, 6, 4
]

private lemma oddLs_valid : ValidLs oddBase oddLsRev :=
  validLs_of_checkAux oddLsRev (by decide +kernel)

private lemma evenLs_valid : ValidLs evenBase evenLsRev :=
  validLs_of_checkAux evenLsRev (by decide +kernel)

private lemma oddLs_bound : 297 ≤ oddBase (applySieve oddLsRev (oddLsRev.length + 1)) := by
  decide +kernel

private lemma evenLs_bound : 1994 ≤ evenBase (applySieve evenLsRev (evenLsRev.length + 1)) := by
  decide +kernel

private def oddTwinEntries : List (ℕ × ℕ × ℕ) := [
  (9, 3, 2), (33, 9, 8), (69, 16, 15), (261, 49, 48), (129, 27, 26),
  (321, 59, 58), (393, 69, 68), (237, 46, 45), (285, 53, 52), (537, 90, 89),
  (429, 75, 74), (729, 117, 116), (3, 1, 0), (477, 80, 79), (15, 5, 4),
  (51, 13, 12), (645, 106, 105), (489, 83, 82), (621, 102, 101), (75, 18, 17),
  (171, 35, 34), (885, 136, 135), (135, 29, 28), (897, 138, 137), (195, 38, 37),
  (933, 143, 142), (1041, 159, 158), (7, 2, 3), (31, 8, 9), (67, 15, 16),
  (1095, 164, 163), (1389, 201, 200), (127, 26, 27), (235, 45, 46), (259, 48, 49),
  (319, 58, 59), (579, 95, 94), (741, 120, 119), (1497, 215, 214), (1545, 221, 220),
  (49, 12, 13), (169, 34, 35), (193, 37, 38), (615, 100, 99), (981, 149, 148),
  (1203, 178, 177), (1233, 182, 181), (1, 0, 1), (73, 17, 18), (283, 52, 53),
  (391, 68, 69), (519, 87, 86), (1011, 154, 153), (1263, 187, 186), (1419, 205, 204),
  (1599, 229, 228), (1641, 232, 231), (1767, 246, 245), (13, 4, 5), (133, 28, 29),
  (427, 74, 75), (475, 79, 80), (487, 82, 83), (517, 86, 87), (535, 89, 90),
  (577, 94, 95), (643, 105, 106), (739, 119, 120), (927, 141, 140), (931, 142, 143),
  (991, 150, 151), (1473, 211, 210), (1833, 256, 255), (619, 101, 102), (727, 116, 117),
  (925, 140, 141), (979, 148, 149), (993, 151, 150), (1107, 167, 166), (1231, 181, 182),
  (1261, 186, 187), (1503, 217, 216), (1965, 271, 270), (2067, 283, 282), (613, 99, 100),
  (1009, 153, 154), (1021, 155, 156), (1039, 158, 159), (1093, 163, 164), (1249, 184, 185),
  (1251, 185, 184), (1387, 200, 201), (1471, 210, 211), (1501, 216, 217), (1639, 231, 232),
  (1765, 245, 246), (1773, 248, 247), (1831, 255, 256), (1923, 265, 264), (2065, 282, 283),
  (2085, 286, 285), (883, 135, 136), (1023, 156, 155), (1105, 166, 167), (1201, 177, 178),
  (1417, 204, 205), (1587, 227, 226), (2115, 289, 288)
]

private def evenTwinEntries : List (ℕ × ℕ × ℕ) := [
  (12778, 1442, 1443), (18132, 1963, 1964), (10486, 1212, 1211), (12502, 1412, 1411), (12298, 1393, 1394),
  (14050, 1567, 1568), (15430, 1699, 1698), (15444, 1701, 1702), (10306, 1193, 1194), (11110, 1275, 1274),
  (11122, 1277, 1278), (17508, 1903, 1904), (9718, 1131, 1130), (10692, 1233, 1234), (15718, 1731, 1730),
  (17706, 1921, 1922), (18034, 1951, 1952), (11284, 1296, 1295), (11746, 1339, 1340), (12682, 1433, 1434),
  (13834, 1543, 1544), (14422, 1605, 1604), (16450, 1803, 1804), (11542, 1320, 1319), (15046, 1664, 1663),
  (15862, 1746, 1745), (16068, 1767, 1768), (16306, 1790, 1791), (10054, 1168, 1167), (12130, 1374, 1375),
  (12436, 1406, 1405), (13714, 1534, 1535), (13908, 1551, 1552), (14466, 1609, 1610), (15220, 1681, 1682),
  (17548, 1907, 1906), (10026, 1162, 1163), (13450, 1508, 1509), (14212, 1584, 1585), (16426, 1801, 1802),
  (17284, 1878, 1879), (17836, 1932, 1931), (9796, 1140, 1139), (10338, 1195, 1196), (11538, 1318, 1319),
  (13420, 1505, 1504), (14770, 1640, 1641), (15382, 1695, 1694), (16836, 1838, 1839), (18412, 1990, 1989),
  (9570, 1120, 1121), (9802, 1141, 1142), (13332, 1493, 1494), (9010, 1059, 1060), (15124, 1671, 1672),
  (17476, 1900, 1899), (17782, 1927, 1926), (17908, 1940, 1941), (12172, 1380, 1379), (13828, 1541, 1542),
  (17194, 1868, 1869), (17332, 1884, 1885), (17428, 1896, 1895), (17686, 1919, 1918), (8626, 1022, 1023),
  (9492, 1109, 1110), (9100, 1070, 1069), (8562, 1012, 1013), (7924, 951, 952)
]

private lemma oddTwinEntries_ok : checkTwinList oddBase oddLsRev 297 oddTwinEntries = true := by
  decide +kernel

private lemma evenTwinEntries_ok : checkTwinList evenBase evenLsRev 1994 evenTwinEntries = true := by
  decide +kernel

private lemma isTwinLucky_of_mem {p : ℕ} (hp : p ∈ oddTwinEntries.map Prod.fst) :
    IsTwinLucky p := by
  have h := checkTwinList_sound oddBase_strictMono oddBase_ge oddLs_valid oddLs_bound
    oddTwinEntries_ok hp
  rcases h with ⟨⟨n, hn⟩, h2⟩
  refine ⟨⟨n, ?_⟩, ?_⟩
  · rw [luckyStage_eq]; exact hn
  · rcases h2 with ⟨n₂, hn₂⟩ | ⟨hge2, ⟨n₂, hn₂⟩⟩
    · exact Or.inl ⟨n₂, by rw [luckyStage_eq]; exact hn₂⟩
    · exact Or.inr ⟨hge2, ⟨n₂, by rw [luckyStage_eq]; exact hn₂⟩⟩

private lemma isTwinEvenLucky_of_mem {q : ℕ} (hq : q ∈ evenTwinEntries.map Prod.fst) :
    IsTwinEvenLucky q := by
  have h := checkTwinList_sound evenBase_strictMono evenBase_ge evenLs_valid evenLs_bound
    evenTwinEntries_ok hq
  rcases h with ⟨⟨n, hn⟩, h2⟩
  refine ⟨⟨n, ?_⟩, ?_⟩
  · rw [evenLuckyStage_eq]; exact hn
  · rcases h2 with ⟨n₂, hn₂⟩ | ⟨hge2, ⟨n₂, hn₂⟩⟩
    · exact Or.inl ⟨n₂, by rw [evenLuckyStage_eq]; exact hn₂⟩
    · exact Or.inr ⟨hge2, ⟨n₂, by rw [evenLuckyStage_eq]; exact hn₂⟩⟩

private def checkWitnesses (target0 : ℕ) (ps qs : List ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], _ => true
  | (p, q) :: rest, i =>
    (p + q == target0 + 12 * i) && ps.contains p && qs.contains q &&
      checkWitnesses target0 ps qs rest (i + 1)

private lemma checkWitnesses_sound {target0 : ℕ} {ps qs : List ℕ}
    {ws : List (ℕ × ℕ)} {start : ℕ}
    (hchk : checkWitnesses target0 ps qs ws start = true)
    {j : ℕ} (hj : j < ws.length) :
    ∃ p q : ℕ, p + q = target0 + 12 * (start + j) ∧ p ∈ ps ∧ q ∈ qs := by
  induction ws generalizing start j with
  | nil => simp at hj
  | cons w rest ih =>
    rcases w with ⟨p, q⟩
    simp only [checkWitnesses, Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem,
      decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hsum, hp⟩, hq⟩, hrest⟩
    cases j with
    | zero =>
      exact ⟨p, q, by simpa using hsum, hp, hq⟩
    | succ j =>
      simp only [List.length_cons] at hj
      rcases ih hrest (Nat.lt_of_succ_lt_succ hj) with ⟨p', q', hsum', hp', hq'⟩
      refine ⟨p', q', ?_, hp', hq'⟩
      have heq : start + 1 + j = start + (j + 1) := by omega
      rw [heq] at hsum'
      exact hsum'

private def witnesses : List (ℕ × ℕ) := [
  (49, 9570), (621, 9010), (73, 9570), (645, 9010), (1041, 8626),
  (579, 9100), (1767, 7924), (133, 9570), (615, 9100), (9, 9718),
  (169, 9570), (33, 9718), (193, 9570), (283, 9492), (69, 9718),
  (3, 9796), (9, 9802), (1261, 8562), (33, 9802), (51, 9796),
  (1233, 8626), (69, 9802), (391, 9492), (885, 9010), (897, 9010),
  (427, 9492), (129, 9802), (933, 9010), (237, 9718), (171, 9796),
  (261, 9718), (195, 9796), (285, 9718), (1389, 8626), (1, 10026),
  (13, 10026), (1041, 9010), (9, 10054), (49, 10026), (33, 10054),
  (73, 10026), (393, 9718), (69, 10054), (643, 9492), (429, 9718),
  (133, 10026), (1545, 8626), (129, 10054), (169, 10026), (489, 9718),
  (193, 10026), (429, 9802), (1233, 9010), (537, 9718), (1641, 8626),
  (477, 9802), (237, 10054), (1203, 9100), (9, 10306), (1765, 8562),
  (1, 10338), (13, 10338), (645, 9718), (69, 10306), (49, 10338),
  (1389, 9010), (73, 10338), (621, 9802), (129, 10306), (393, 10054),
  (741, 9718), (133, 10338), (429, 10054), (9, 10486), (169, 10338),
  (33, 10486), (193, 10338), (237, 10306), (69, 10486), (261, 10306),
  (1009, 9570), (285, 10306), (577, 10026), (129, 10486), (321, 10306),
  (613, 10026), (933, 9718), (1093, 9570), (621, 10054), (885, 9802),
  (7, 10692), (993, 9718), (31, 10692), (429, 10306), (261, 10486),
  (67, 10692), (285, 10486), (477, 10306), (489, 10306), (321, 10486),
  (127, 10692), (1261, 9570), (537, 10306), (517, 10338), (1767, 9100),
  (393, 10486), (1095, 9796), (1107, 9796), (429, 10486), (235, 10692),
  (885, 10054), (259, 10692), (477, 10486), (283, 10692), (933, 10054),
  (1203, 9796), (319, 10692), (537, 10486), (729, 10306), (741, 10306),
  (1263, 9796), (1501, 9570), (391, 10692), (1041, 10054), (621, 10486),
  (9, 11110), (9, 11122), (33, 11110), (33, 11122), (475, 10692),
  (69, 11110), (69, 11122), (897, 10306), (729, 10486), (535, 10692),
  (129, 11110), (129, 11122), (925, 10338), (1249, 10026), (3, 11284),
  (15, 11284), (619, 10692), (1831, 9492), (51, 11284), (237, 11110),
  (75, 11284), (261, 11110), (261, 11122), (285, 11110), (285, 11122),
  (135, 11284), (321, 11110), (321, 11122), (171, 11284), (981, 10486),
  (195, 11284), (1773, 9718), (393, 11110), (393, 11122), (1041, 10486),
  (1, 11538), (9, 11542), (1767, 9796), (33, 11542), (49, 11538),
  (477, 11122), (69, 11542), (931, 10692), (1833, 9802), (537, 11110),
  (537, 11122), (129, 11542), (991, 10692), (1389, 10306), (169, 11538),
  (1233, 10486), (193, 11538), (621, 11122), (9, 11746), (645, 11122),
  (33, 11746), (1765, 10026), (261, 11542), (69, 11746), (285, 11542),
  (729, 11110), (729, 11122), (321, 11542), (129, 11746), (1833, 10054),
  (615, 11284), (2115, 9796), (1231, 10692), (393, 11542), (1641, 10306),
  (1473, 10486), (429, 11542), (237, 11746), (885, 11110), (261, 11746),
  (477, 11542), (285, 11746), (933, 11110), (517, 11538), (321, 11746),
  (537, 11542), (981, 11110), (981, 11122), (577, 11538), (1641, 10486),
  (9, 12130), (613, 11538), (33, 12130), (3, 12172), (15, 12172),
  (69, 12130), (927, 11284), (51, 12172), (489, 11746), (75, 12172),
  (129, 12130), (729, 11542), (537, 11746), (1011, 11284), (9, 12298),
  (1833, 10486), (33, 12298), (171, 12172), (1233, 11122), (69, 12298),
  (1095, 11284), (261, 12130), (2065, 10338), (285, 12130), (129, 12298),
  (3, 12436), (15, 12436), (925, 11538), (729, 11746), (51, 12436),
  (1389, 11110), (9, 12502), (393, 12130), (33, 12502), (1009, 11538),
  (261, 12298), (69, 12502), (285, 12298), (1473, 11122), (171, 12436),
  (321, 12298), (129, 12502), (897, 11746), (1545, 11110), (537, 12130),
  (933, 11746), (9, 12682), (1419, 11284), (33, 12682), (429, 12298),
  (237, 12502), (69, 12682), (261, 12502), (477, 12298), (9, 12778),
  (1261, 11538), (33, 12778), (321, 12502), (537, 12298), (69, 12778),
  (729, 12130), (741, 12130), (1599, 11284), (393, 12502), (129, 12778),
  (237, 12682), (429, 12502), (261, 12682), (519, 12436), (285, 12682),
  (477, 12502), (489, 12502), (321, 12682), (237, 12778), (729, 12298),
  (261, 12778), (615, 12436), (285, 12778), (393, 12682), (1545, 11542),
  (321, 12778), (429, 12682), (621, 12502), (1389, 11746), (645, 12502),
  (477, 12682), (393, 12778), (885, 12298), (897, 12298), (429, 12778),
  (537, 12682), (729, 12502), (741, 12502), (477, 12778), (489, 12778),
  (981, 12298), (993, 12298), (621, 12682), (537, 12778), (645, 12682),
  (7, 13332), (2067, 11284), (31, 13332), (1203, 12172), (885, 12502),
  (67, 13332), (729, 12682), (3, 13420), (15, 13420), (1011, 12436),
  (9, 13450), (51, 13420), (33, 13450), (75, 13420), (729, 12778),
  (69, 13450), (1095, 12436), (1041, 12502), (135, 13420), (235, 13332),
  (129, 13450), (171, 13420), (1473, 12130), (195, 13420), (1497, 12130),
  (1203, 12436), (319, 13332), (885, 12778), (897, 12778), (237, 13450),
  (1263, 12436), (261, 13450), (9, 13714), (285, 13450), (33, 13714),
  (427, 13332), (321, 13450), (69, 13714), (1497, 12298), (475, 13332),
  (487, 13332), (3, 13828), (9, 13834), (1419, 12436), (33, 13834),
  (51, 13828), (1389, 12502), (69, 13834), (7, 13908), (477, 13450),
  (31, 13908), (237, 13714), (129, 13834), (67, 13908), (537, 13450),
  (171, 13828), (1233, 12778), (195, 13828), (127, 13908), (1545, 12502),
  (9, 14050), (237, 13834), (33, 14050), (261, 13834), (393, 13714),
  (69, 14050), (1833, 12298), (235, 13908), (321, 13834), (259, 13908),
  (129, 14050), (283, 13908), (489, 13714), (3, 14212), (15, 14212),
  (2067, 12172), (537, 13714), (51, 14212), (1497, 12778), (75, 14212),
  (391, 13908), (261, 14050), (489, 13834), (285, 14050), (135, 14212),
  (645, 13714), (321, 14050), (171, 14212), (487, 13908), (195, 14212),
  (1641, 12778), (9, 14422), (393, 14050), (33, 14422), (1, 14466),
  (13, 14466), (69, 14422), (2067, 12436), (49, 14466), (477, 14050),
  (73, 14466), (129, 14422), (729, 13834), (741, 13834), (537, 14050),
  (133, 14466), (897, 13714), (1203, 13420), (169, 14466), (739, 13908),
  (193, 14466), (621, 14050), (261, 14422), (645, 14050), (285, 14422),
  (885, 13834), (519, 14212), (321, 14422), (927, 13828), (933, 13834),
  (9, 14770), (579, 14212), (33, 14770), (393, 14422), (615, 14212),
  (69, 14770), (429, 14422), (2085, 12778), (1041, 13834), (979, 13908),
  (129, 14770), (489, 14422), (1095, 13828), (885, 14050), (897, 14050),
  (537, 14422), (1639, 13332), (517, 14466), (1545, 13450), (237, 14770),
  (1599, 13420), (261, 14770), (577, 14466), (9, 15046), (645, 14422),
  (33, 15046), (321, 14770), (1389, 13714), (69, 15046), (3, 15124),
  (15, 15124), (729, 14422), (393, 14770), (51, 15124), (1473, 13714),
  (75, 15124), (1497, 13714), (3, 15220), (15, 15220), (477, 14770),
  (135, 15124), (51, 15220), (237, 15046), (75, 15220), (261, 15046),
  (195, 15124), (285, 15046), (1923, 13420), (135, 15220), (321, 15046),
  (1471, 13908), (9, 15382), (981, 14422), (33, 15382), (1599, 13828),
  (9, 15430), (7, 15444), (33, 15430), (31, 15444), (1021, 14466),
  (69, 15430), (67, 15444), (477, 15046), (489, 15046), (1497, 14050),
  (129, 15430), (127, 15444), (537, 15046), (1545, 14050), (1773, 13834),
  (237, 15382), (1419, 14212), (261, 15382), (885, 14770), (237, 15430),
  (235, 15444), (261, 15430), (259, 15444), (285, 15430), (9, 15718),
  (519, 15220), (33, 15718), (319, 15444), (393, 15382), (69, 15718),
  (579, 15220), (429, 15382), (393, 15430), (391, 15444), (129, 15718),
  (429, 15430), (9, 15862), (1417, 14466), (33, 15862), (477, 15430),
  (475, 15444), (69, 15862), (897, 15046), (237, 15718), (537, 15430),
  (261, 15718), (129, 15862), (285, 15718), (1965, 14050), (645, 15382),
  (321, 15718), (621, 15430), (619, 15444), (7, 16068), (643, 15444),
  (31, 16068), (393, 15718), (261, 15862), (67, 16068), (285, 15862),
  (729, 15430), (727, 15444), (321, 15862), (127, 16068), (489, 15718),
  (1095, 15124), (1011, 15220), (1023, 15220), (393, 15862), (885, 15382),
  (897, 15382), (429, 15862), (235, 16068), (9, 16306), (259, 16068),
  (33, 16306), (283, 16068), (645, 15718), (69, 16306), (319, 16068),
  (537, 15862), (981, 15430), (979, 15444), (9, 16426), (729, 15718),
  (9, 16450), (1041, 15430), (33, 16450), (69, 16426), (645, 15862),
  (69, 16450), (2065, 14466), (237, 16306), (129, 16426), (261, 16306),
  (129, 16450), (285, 16306), (535, 16068), (897, 15718), (321, 16306),
  (1419, 15220), (933, 15718), (237, 16426), (1231, 15444), (237, 16450),
  (393, 16306), (261, 16450), (1503, 15220), (285, 16450), (321, 16426),
  (897, 15862), (321, 16450), (477, 16306), (489, 16306), (739, 16068),
  (393, 16426), (1387, 15444), (7, 16836), (429, 16426), (31, 16836),
  (429, 16450), (1767, 15124), (67, 16836), (489, 16426), (477, 16450),
  (489, 16450), (645, 16306), (127, 16836), (1545, 15430), (537, 16450),
  (931, 16068), (1965, 15046), (1641, 15382), (729, 16306), (621, 16426),
  (991, 16068), (235, 16836), (1639, 15444), (259, 16836), (1039, 16068),
  (283, 16836), (2085, 15046), (1923, 15220), (319, 16836), (741, 16426),
  (729, 16450), (741, 16450), (9, 17194), (1497, 15718), (33, 17194),
  (933, 16306), (1389, 15862), (69, 17194), (1831, 15444), (3, 17284),
  (15, 17284), (475, 16836), (129, 17194), (3, 17332), (15, 17332),
  (75, 17284), (535, 16836), (51, 17332), (1965, 15430), (75, 17332),
  (135, 17284), (3, 17428), (15, 17428), (171, 17284), (135, 17332),
  (3, 17476), (15, 17476), (75, 17428), (7, 17508), (51, 17476),
  (31, 17508), (3, 17548), (15, 17548), (67, 17508), (393, 17194),
  (51, 17548), (135, 17476), (75, 17548), (127, 17508), (171, 17476),
  (1233, 16426), (195, 17476), (135, 17548), (9, 17686), (1, 17706),
  (13, 17706), (537, 17194), (195, 17548), (49, 17706), (259, 17508),
  (73, 17706), (9, 17782), (519, 17284), (33, 17782), (319, 17508),
  (3, 17836), (15, 17836), (579, 17284), (169, 17706), (51, 17836),
  (193, 17706), (3, 17908), (15, 17908), (427, 17508), (261, 17686),
  (51, 17908), (135, 17836), (75, 17908), (487, 17508), (171, 17836),
  (237, 17782), (195, 17836), (9, 18034), (579, 17476), (33, 18034),
  (171, 17908), (615, 17476), (69, 18034), (429, 17686), (579, 17548),
  (7, 18132), (643, 17508), (31, 18132), (393, 17782), (993, 17194),
  (67, 18132), (429, 17782), (517, 17706), (727, 17508), (739, 17508),
  (127, 18132), (237, 18034), (577, 17706), (261, 18034), (621, 17686),
  (285, 18034), (645, 17686), (1011, 17332), (321, 18034), (235, 18132),
  (1095, 17284), (259, 18132), (621, 17782), (3, 18412), (15, 18412),
  (931, 17508), (319, 18132), (51, 18412), (927, 17548), (75, 18412),
  (991, 17508), (477, 18034), (391, 18132), (1107, 17428), (135, 18412),
  (427, 18132), (537, 18034), (171, 18412), (1263, 17332), (195, 18412),
  (487, 18132), (925, 17706), (1095, 17548), (621, 18034), (535, 18132),
  (645, 18034), (1263, 17428), (1419, 17284), (933, 17782), (1021, 17706),
  (1231, 17508), (619, 18132), (729, 18034), (643, 18132), (1503, 17284),
  (1093, 17706), (1105, 17706), (1041, 17782), (927, 17908), (1011, 17836),
  (727, 18132), (739, 18132), (1599, 17284), (1387, 17508), (1201, 17706),
  (885, 18034), (519, 18412), (1107, 17836), (1249, 17706), (933, 18034),
  (1471, 17508), (579, 18412), (1095, 17908), (883, 18132), (615, 18412),
  (1203, 17836), (1503, 17548), (931, 18132), (1041, 18034), (1251, 17836),
  (1263, 17836), (979, 18132), (991, 18132), (1587, 17548), (1599, 17548),
  (1251, 17908), (1039, 18132), (1497, 17686), (1767, 17428), (1501, 17706)
]

private lemma witnesses_len : witnesses.length = 800 := by
  decide +kernel

private lemma witnesses_ok :
    checkWitnesses 9619 (oddTwinEntries.map Prod.fst) (evenTwinEntries.map Prod.fst)
      witnesses 0 = true := by
  decide +kernel

end OMA.TwinLuckySeven_800_1600

theorem OMA.solution : OMA.R_oeis_a057748_R2_H1_R1_H3_R1_H2_R1.H1 := by
  intro k hlo hhi
  have hj : k - 801 < OMA.TwinLuckySeven_800_1600.witnesses.length := by
    rw [OMA.TwinLuckySeven_800_1600.witnesses_len]
    omega
  rcases OMA.TwinLuckySeven_800_1600.checkWitnesses_sound OMA.TwinLuckySeven_800_1600.witnesses_ok hj with
    ⟨p, q, hsum, hp, hq⟩
  refine ⟨p, q, ?_, OMA.TwinLuckySeven_800_1600.isTwinLucky_of_mem hp,
    OMA.TwinLuckySeven_800_1600.isTwinEvenLucky_of_mem hq⟩
  omega
