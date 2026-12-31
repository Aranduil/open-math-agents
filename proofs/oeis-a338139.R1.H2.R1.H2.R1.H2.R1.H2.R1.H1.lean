import OMAReductions.R_oeis_a338139_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Proof oeis-a338139.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1:
-- Among all 375 odd n ∈ (750, 1500], 359 have explicit decompositions n = b + z^2 + w^2
-- with b ∈ {1, 2, 4, 5, 10, 16, 64, 256, 1024} (verified in 9 chunks), and the 16 remaining
-- values have explicit witnesses (x, y, z, w, k) (zero native_decide, zero set_option).
-- Agent: Antigravity
-- Model: Gemini

private def isGoodB (b : ℕ) : Bool :=
  b == 1 || b == 2 || b == 4 || b == 5 || b == 10 || b == 16 || b == 64 || b == 256 || b == 1024

private lemma goodB_spec {b : ℕ} (h : isGoodB b = true) :
    (∃ r : ℕ, b = 4 ^ r) ∨ b = 2 ∨ b = 5 ∨ b = 10 := by
  simp only [isGoodB, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
  · exact Or.inl ⟨0, by norm_num⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl ⟨1, by norm_num⟩
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inl ⟨2, by norm_num⟩
  · exact Or.inl ⟨3, by norm_num⟩
  · exact Or.inl ⟨4, by norm_num⟩
  · exact Or.inl ⟨5, by norm_num⟩

private def excs : List ℕ := [757, 791, 827, 949, 961, 1003, 1009, 1123, 1151, 1179, 1201, 1213, 1267, 1339, 1367, 1487]

private def okEntry (n b z w : ℕ) : Bool := isGoodB b && decide (n = b + z * z + w * w)

private def checkCov (lo len : ℕ) (tbl : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  (List.range' lo len 2).all (fun n =>
    decide (n ∈ excs) || tbl.any (fun t => decide (t.1 = n) && okEntry n t.2.1 t.2.2.1 t.2.2.2))

private lemma covered_of_checkCov (lo len : ℕ) (tbl : List (ℕ × ℕ × ℕ × ℕ))
    (hc : checkCov lo len tbl = true) (n : ℕ) (hlo : lo ≤ n) (hhi : n < lo + 2 * len) (hodd : n % 2 = lo % 2)
    (hnot : ¬ ∃ b z w : ℕ, ((∃ r : ℕ, b = 4 ^ r) ∨ b = 2 ∨ b = 5 ∨ b = 10) ∧ n = b + z ^ 2 + w ^ 2) :
    n ∈ excs := by
  have hmem : n ∈ List.range' lo len 2 := List.mem_range'.mpr ⟨(n - lo) / 2, by omega, by omega⟩
  have h := List.all_eq_true.mp hc n hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with he | ⟨⟨n', b, z, w⟩, _, rfl, hok⟩
  · exact he
  · unfold okEntry at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact absurd ⟨b, z, w, goodB_spec hok.1, by rw [sq, sq]; exact hok.2⟩ hnot

private def tbl0 : List (ℕ × ℕ × ℕ × ℕ) := [(751,5,11,25), (753,64,8,25), (755,1,5,27), (759,2,9,26), (761,4,9,26), (763,2,19,20), (765,4,19,20), (767,2,6,27), (769,4,6,27), (771,2,12,25), (773,1,14,24), (775,2,17,22), (777,1,10,26), (779,1,7,27), (781,5,10,26), (783,5,7,27), (785,1,0,28), (787,2,1,28), (789,1,2,28), (793,5,2,28), (795,1,13,25), (797,4,3,28), (799,2,11,26), (801,1,4,28), (803,1,19,21), (805,4,15,24), (807,5,19,21), (809,1,18,22), (811,1,9,27), (813,4,5,28), (815,5,9,27), (817,16,15,24), (819,1,17,23), (821,1,6,28), (823,2,14,25), (825,4,14,25), (829,64,6,27), (831,2,10,27), (833,1,16,24)]
private def tbl1 : List (ℕ × ℕ × ℕ × ℕ) := [(835,2,7,28), (837,4,7,28), (839,10,10,27), (841,256,3,24), (843,1,1,29), (845,4,0,29), (847,2,2,29), (849,1,8,28), (851,1,3,29), (853,5,8,28), (855,2,18,23), (857,4,18,23), (859,2,4,29), (861,4,4,29), (863,10,18,23), (865,64,15,24), (867,1,5,29), (869,4,9,28), (871,5,5,29), (873,1,14,26), (875,2,12,27), (877,4,12,27), (879,2,6,29), (881,4,6,29), (883,1,21,21), (885,1,10,28), (887,5,21,21), (889,5,10,28), (891,1,7,29), (893,16,6,29), (895,5,7,29), (897,16,16,25), (899,1,13,27), (901,1,0,30), (903,2,1,30), (905,1,2,30), (907,2,8,29), (909,4,8,29), (911,2,3,30), (913,4,3,30), (915,1,17,25), (917,1,4,30)]
private def tbl2 : List (ℕ × ℕ × ℕ × ℕ) := [(919,5,17,25), (921,5,4,30), (923,1,9,29), (925,16,3,30), (927,2,5,30), (929,1,12,28), (931,2,20,23), (933,1,16,26), (935,10,5,30), (937,1,6,30), (939,2,19,24), (941,4,19,24), (943,2,10,29), (945,4,10,29), (947,10,19,24), (951,2,7,30), (953,4,7,30), (955,1,15,27), (957,4,13,28), (959,5,15,27), (963,1,1,31), (965,1,8,30), (967,2,2,31), (969,1,22,22), (971,1,3,31), (973,5,22,22), (975,5,3,31), (977,1,20,24), (979,2,4,31), (981,1,14,28), (983,2,9,30), (985,4,9,30), (987,1,5,31), (989,4,12,29), (991,5,5,31), (993,16,4,31), (995,10,12,29), (997,16,9,30), (999,2,6,31), (1001,1,10,30)]
private def tbl3 : List (ℕ × ℕ × ℕ × ℕ) := [(1005,5,10,30), (1007,10,6,31), (1011,1,7,31), (1013,4,15,28), (1015,2,22,23), (1017,4,22,23), (1019,1,17,27), (1021,4,21,24), (1023,2,11,30), (1025,1,0,32), (1027,2,1,32), (1029,1,2,32), (1031,10,11,30), (1033,5,2,32), (1035,2,3,32), (1037,4,3,32), (1039,2,14,29), (1041,1,4,32), (1043,1,9,31), (1045,1,12,30), (1047,5,9,31), (1049,5,12,30), (1051,2,5,32), (1053,4,5,32), (1055,2,18,27), (1057,4,18,27), (1059,1,23,23), (1061,1,6,32), (1063,2,10,31), (1065,4,10,31), (1067,1,15,29), (1069,16,18,27), (1071,2,13,30), (1073,4,13,30), (1075,2,7,32), (1077,1,20,26), (1079,10,13,30), (1081,5,20,26), (1083,1,11,31), (1085,16,13,30)]
private def tbl4 : List (ℕ × ℕ × ℕ × ℕ) := [(1087,5,11,31), (1089,1,8,32), (1091,1,1,33), (1093,4,0,33), (1095,2,2,33), (1097,1,14,30), (1099,1,3,33), (1101,4,16,29), (1103,5,3,33), (1105,16,0,33), (1107,2,4,33), (1109,1,18,28), (1111,2,22,25), (1113,4,22,25), (1115,1,5,33), (1117,64,18,27), (1119,2,21,26), (1121,4,21,26), (1125,1,10,32), (1127,2,6,33), (1129,4,6,33), (1131,1,13,31), (1133,4,20,27), (1135,5,13,31), (1137,64,7,32), (1139,1,7,33), (1141,16,6,33), (1143,5,7,33), (1145,16,20,27), (1147,2,11,32), (1149,4,11,32), (1153,1,24,24), (1155,1,23,25), (1157,1,0,34), (1159,2,1,34), (1161,1,2,34), (1163,10,8,33), (1165,5,2,34), (1167,2,3,34), (1169,1,12,32)]
private def tbl5 : List (ℕ × ℕ × ℕ × ℕ) := [(1171,1,9,33), (1173,1,4,34), (1175,5,9,33), (1177,5,4,34), (1181,16,3,34), (1183,2,5,34), (1185,1,20,28), (1187,1,15,31), (1189,5,20,28), (1191,2,10,33), (1193,1,6,34), (1195,2,13,32), (1197,4,13,32), (1199,10,10,33), (1203,1,19,29), (1205,4,24,25), (1207,2,7,34), (1209,4,7,34), (1211,1,11,33), (1215,2,22,27), (1217,4,22,27), (1219,2,16,31), (1221,1,8,34), (1223,10,22,27), (1225,1,18,30), (1227,1,1,35), (1229,4,0,35), (1231,2,2,35), (1233,4,2,35), (1235,1,3,35), (1237,4,12,33), (1239,2,9,34), (1241,4,9,34), (1243,2,4,35), (1245,4,4,35), (1247,10,9,34), (1249,16,12,33), (1251,1,5,35), (1253,1,24,26)]
private def tbl6 : List (ℕ × ℕ × ℕ × ℕ) := [(1255,5,5,35), (1257,1,10,34), (1259,1,13,33), (1261,5,10,34), (1263,2,6,35), (1265,4,6,35), (1269,1,22,28), (1271,10,6,35), (1273,5,22,28), (1275,1,7,35), (1277,16,6,35), (1279,2,11,34), (1281,1,16,32), (1283,1,21,29), (1285,5,16,32), (1287,2,14,33), (1289,4,14,33), (1291,2,8,35), (1293,4,8,35), (1295,10,14,33), (1297,1,0,36), (1299,2,1,36), (1301,1,2,36), (1303,2,25,26), (1305,4,25,26), (1307,1,9,35), (1309,4,3,36), (1311,5,9,35), (1313,1,4,36), (1315,1,15,33), (1317,4,17,32), (1319,5,15,33), (1321,16,3,36), (1323,1,19,31), (1325,4,5,36), (1327,2,10,35), (1329,4,10,35), (1331,10,5,36), (1333,1,6,36), (1335,10,10,35), (1337,5,6,36)]
private def tbl7 : List (ℕ × ℕ × ℕ × ℕ) := [(1341,16,10,35), (1343,2,21,30), (1345,4,21,30), (1347,1,11,35), (1349,1,18,32), (1351,5,11,35), (1353,1,14,34), (1355,1,25,27), (1357,5,14,34), (1359,5,25,27), (1361,1,8,36), (1363,2,20,31), (1365,4,20,31), (1369,64,3,36), (1371,1,1,37), (1373,4,0,37), (1375,2,2,37), (1377,4,2,37), (1379,1,3,37), (1381,4,9,36), (1383,2,15,34), (1385,1,22,30), (1387,2,4,37), (1389,4,4,37), (1391,10,15,34), (1393,16,9,36), (1395,1,5,37), (1397,1,10,36), (1399,5,5,37), (1401,5,10,36), (1403,1,21,31), (1405,64,21,30), (1407,2,6,37), (1409,4,6,37), (1411,2,25,28), (1413,1,16,34), (1415,2,18,33), (1417,4,18,33), (1419,1,7,37), (1421,4,11,36)]
private def tbl8 : List (ℕ × ℕ × ℕ × ℕ) := [(1423,2,14,35), (1425,1,20,32), (1427,10,11,36), (1429,5,20,32), (1431,2,23,30), (1433,4,23,30), (1435,2,8,37), (1437,4,8,37), (1439,10,23,30), (1441,1,12,36), (1443,10,8,37), (1445,1,0,38), (1447,2,1,38), (1449,1,2,38), (1451,1,9,37), (1453,5,2,38), (1455,2,3,38), (1457,4,3,38), (1459,1,27,27), (1461,1,4,38), (1463,5,27,27), (1465,5,4,38), (1467,1,25,29), (1469,4,13,36), (1471,2,5,38), (1473,4,5,38), (1475,10,13,36), (1477,1,24,30), (1479,10,5,38), (1481,1,6,38), (1483,2,16,35), (1485,4,16,35), (1489,256,12,33), (1491,1,11,37), (1493,1,14,36), (1495,2,7,38), (1497,4,7,38), (1499,10,20,33)]
private lemma cov0 : checkCov 751 42 tbl0 = true := by decide
private lemma cov1 : checkCov 835 42 tbl1 = true := by decide
private lemma cov2 : checkCov 919 42 tbl2 = true := by decide
private lemma cov3 : checkCov 1003 42 tbl3 = true := by decide
private lemma cov4 : checkCov 1087 42 tbl4 = true := by decide
private lemma cov5 : checkCov 1171 42 tbl5 = true := by decide
private lemma cov6 : checkCov 1255 42 tbl6 = true := by decide
private lemma cov7 : checkCov 1339 42 tbl7 = true := by decide
private lemma cov8 : checkCov 1423 39 tbl8 = true := by decide

theorem OMA.solution :
    OMA.R_oeis_a338139_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hodd hnot
  have hexc : n ∈ excs := by
    if h_0 : n ≤ 833 then
      exact covered_of_checkCov 751 42 tbl0 cov0 n (by omega) (by omega) (by omega) hnot
    else
    if h_1 : n ≤ 917 then
      exact covered_of_checkCov 835 42 tbl1 cov1 n (by omega) (by omega) (by omega) hnot
    else
    if h_2 : n ≤ 1001 then
      exact covered_of_checkCov 919 42 tbl2 cov2 n (by omega) (by omega) (by omega) hnot
    else
    if h_3 : n ≤ 1085 then
      exact covered_of_checkCov 1003 42 tbl3 cov3 n (by omega) (by omega) (by omega) hnot
    else
    if h_4 : n ≤ 1169 then
      exact covered_of_checkCov 1087 42 tbl4 cov4 n (by omega) (by omega) (by omega) hnot
    else
    if h_5 : n ≤ 1253 then
      exact covered_of_checkCov 1171 42 tbl5 cov5 n (by omega) (by omega) (by omega) hnot
    else
    if h_6 : n ≤ 1337 then
      exact covered_of_checkCov 1255 42 tbl6 cov6 n (by omega) (by omega) (by omega) hnot
    else
    if h_7 : n ≤ 1421 then
      exact covered_of_checkCov 1339 42 tbl7 cov7 n (by omega) (by omega) (by omega) hnot
    else
    exact covered_of_checkCov 1423 39 tbl8 cov8 n (by omega) (by omega) (by omega) hnot
  simp only [excs, List.mem_cons, List.not_mem_nil, or_false] at hexc
  rcases hexc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨8, 1, 4, 26, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 5, 6, 21, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24, 7, 9, 11, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 1, 10, 28, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16, 2, 5, 26, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 5, 8, 25, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 3, 0, 30, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 1, 23, 23, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 3, 9, 31, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 1, 5, 33, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24, 7, 0, 24, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16, 2, 13, 28, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 1, 19, 29, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 1, 7, 35, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 3, 13, 33, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 3, 3, 37, 2, by norm_num, by norm_num, by norm_num⟩
