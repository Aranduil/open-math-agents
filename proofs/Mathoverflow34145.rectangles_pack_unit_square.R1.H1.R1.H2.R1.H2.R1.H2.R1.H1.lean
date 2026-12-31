import OMAReductions.R_Mathoverflow34145_rectangles_pack_unit_square_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step Mathoverflow34145.rectangles_pack_unit_square.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: GPT-6 (new greedy slicing plan for indices 1 through 1459, Lean adaptation and verification)
-- Credit: @iKzN (GridPacking730 checker, soundness argument and scaling proof)
-- Credit: @walterreade (1460 split)
-- Credit: The Formal Conjectures Authors (formal statement), Kaveh (MathOverflow 34145)
-- Source: https://mathoverflow.net/q/34145
-- Source: https://lefttosolve.com/r/176360
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7c19a13c01e4425ed88e168b968b6e1257ca35c8/proofs/Mathoverflow34145.rectangles_pack_unit_square.R1.H1.R1.H2.R1.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7c19a13c01e4425ed88e168b968b6e1257ca35c8/reductions/Mathoverflow34145.rectangles_pack_unit_square.R1.H1.R1.H2.R1.H2.R1.H2.R1.lean

/-!
Use a 15120 by 7560 grid. Place the rectangles in index order. Among the
free boxes that fit, prefer the longest side, then the longest shorter side.
Cut off a full-height strip if the horizontal slack is at least the vertical
slack, and a full-width strip otherwise. The certificate omits empty boxes.

The kernel checks the two enclosing dimensions and the coverage mask.
The slicing argument below separates the leaves in every pair of subtrees.
-/
namespace GridPacking1460

private def cell (q : ℕ) : ℕ := 15119 / q + 1

private inductive Plan where
  | t (i : ℕ)
  | h (left right : Plan)
  | v (lower upper : Plan)

open Plan

private def Plan.width : Plan → ℕ
  | t i => cell (i + 1)
  | h a b => a.width + b.width
  | v a b => max a.width b.width

private def Plan.height : Plan → ℕ
  | t i => cell (i + 2)
  | h a b => max a.height b.height
  | v a b => a.height + b.height

private def Plan.mask : Plan → ℕ
  | t i => 2 ^ i
  | h a b | v a b => a.mask ||| b.mask

private def Packed (s w h : ℕ) : Prop :=
  ∃ x y : ℕ → ℕ,
    (∀ i, s.testBit i = true → x i + cell (i+1) ≤ w ∧ y i + cell (i+2) ≤ h) ∧
    (∀ i j, s.testBit i = true → s.testBit j = true → i ≠ j →
      x i + cell (i+1) ≤ x j ∨ x j + cell (j+1) ≤ x i ∨
      y i + cell (i+2) ≤ y j ∨ y j + cell (j+2) ≤ y i)

-- If both subtrees contain an index, retain its first placement.
private theorem glue {s t a b c d : ℕ} (p : Packed s a b) (q : Packed t c d)
    (dx dy W H : ℕ) (aw : a ≤ W) (bh : b ≤ H) (cw : dx + c ≤ W) (dh : dy + d ≤ H)
    (cut : a ≤ dx ∨ b ≤ dy) : Packed (s ||| t) W H := by
  obtain ⟨x, y, bounds, sep⟩ := p
  obtain ⟨u, v, bounds', sep'⟩ := q
  have right (i : ℕ) (hi : (s ||| t).testBit i = true) (e : ¬s.testBit i = true) :
      t.testBit i = true := by
    simpa [Nat.testBit_or, e] using hi
  refine ⟨fun i => if s.testBit i then x i else dx + u i,
    fun i => if s.testBit i then y i else dy + v i, ?_, ?_⟩
  · intro i hi
    by_cases e : s.testBit i = true
    · simp only [if_pos e]
      exact ⟨(bounds i e).1.trans aw, (bounds i e).2.trans bh⟩
    · simp only [if_neg e]
      have := bounds' i (right i hi e)
      omega
  · intro i j hi hj ne
    by_cases ei : s.testBit i = true <;> by_cases ej : s.testBit j = true
    · simp only [if_pos ei, if_pos ej]
      exact sep i j ei ej ne
    · simp only [if_pos ei, if_neg ej]
      have := bounds i ei
      omega
    · simp only [if_neg ei, if_pos ej]
      have := bounds j ej
      omega
    · simp only [if_neg ei, if_neg ej]
      have := sep' i j (right i hi ei) (right j hj ej) ne
      omega

private theorem sound (p : Plan) : Packed p.mask p.width p.height := by
  induction p with
  | t i =>
    simp only [Packed, Plan.mask, Plan.width, Plan.height, Nat.testBit_two_pow,
      decide_eq_true_eq]
    refine ⟨fun _ => 0, fun _ => 0, ?_, ?_⟩
    · intro j e
      subst j
      simp
    · intro j k ej ek ne
      exact (ne (ej.symm.trans ek)).elim
  | h a b left right =>
    simp only [Plan.mask, Plan.width, Plan.height]
    exact glue left right a.width 0 _ _ (by omega) (by omega) (by omega) (by omega)
      (Or.inl le_rfl)
  | v a b lower upper =>
    simp only [Plan.mask, Plan.width, Plan.height]
    exact glue lower upper 0 a.height _ _ (by omega) (by omega) (by omega) (by omega)
      (Or.inr le_rfl)

private theorem scale {a q b : ℕ} (pos : 0 < q) (e : a + cell q ≤ b) :
    (a : ℝ) / 15120 + 1 / (q : ℝ) ≤ (b : ℝ) / 15120 := by
  have large : 15120 ≤ cell q * q := by
    have := Nat.mod_add_div 15119 q
    have := Nat.mod_lt 15119 pos
    rw [cell, Nat.add_mul, one_mul, Nat.mul_comm (15119 / q)]
    omega
  calc
    _ ≤ (a : ℝ) / 15120 + (cell q : ℝ) / 15120 := by
      apply add_le_add_right
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
      rw [one_mul]
      exact_mod_cast large
    _ ≤ _ := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast e

private def block1 : Plan :=
  h (t 953) (h (t 954) (h (t 955) (h (t 956) (h (t 957) (h (t 958) (h (t 960) (h (t 962) (h (t 964) (h (t 967) (h (t 972) (t 1236)))))))))))

private def block2 : Plan :=
  v (t 42) (h (t 943) (h (t 944) (h (t 945) (h (t 946) (h (t 947) (h (t 948) (h (t 949) (h (t 950) (h (t 951) (h (t 952) block1))))))))))

private def block3 : Plan :=
  h (t 632) (h (t 633) (h (t 634) (h (t 636) (h (t 638) (h (t 640) (h (t 642) (h (t 644) (h (t 646) (h (t 861) (v (t 1197) (t 1454)))))))))))

private def block4 : Plan :=
  h (t 488) (h (t 489) (h (t 490) (h (t 491) (h (t 492) (h (t 493) (h (t 494) (h (t 575) (v (h (t 858) (t 1421)) (h (t 1180) (t 1247))))))))))

private def block5 : Plan :=
  v (h (t 177) (v (t 756) (v (t 758) (v (t 760) (t 1033))))) (h (t 290) (h (v (t 593) (t 993)) (v (t 607) (h (v (t 981) (t 1436)) (v (t 1386) (t 1440))))))

private def block6 : Plan :=
  v (t 128) (h (t 264) (h (v (t 530) (h (v (t 883) (t 1423)) (v (t 1378) (t 1428)))) (v (t 559) (h (v (t 854) (t 1212)) (v (t 1171) (t 1214))))))

private def block7 : Plan :=
  h block6 (v (t 162) (h (v (t 307) (h (t 620) (v (t 823) (h (t 1095) (t 1449))))) (v (t 357) (h (v (t 679) (t 1068)) (v (t 762) (t 1123))))))

private def block8 : Plan :=
  h (v (t 66) (h (v (t 124) (h (t 888) (h (t 892) (h (t 894) (h (t 896) (h (t 898) (h (t 906) (t 1152)))))))) block5)) (v (h (t 80) (v (t 635) (v (t 637) (v (t 639) (v (t 641) (v (t 643) (v (t 645) (v (t 709) (t 1046))))))))) block7)

private def block9 : Plan :=
  h (v (t 46) (h (t 334) (h (t 335) (h (t 336) (h (t 337) (h (t 338) (h (t 339) (h (v (t 608) (t 1030)) (v (t 673) (t 1000)))))))))) block8

private def block10 : Plan :=
  h block2 (h (v (t 43) (h (t 628) (h (t 629) (h (t 630) (h (t 631) block3))))) (h (v (t 44) (h (t 486) (h (t 487) block4))) block9))

private def block11 : Plan :=
  v (t 190) (v (t 195) (h (v (t 385) (h (t 723) (t 1061))) (v (h (t 517) (v (t 1377) (t 1418))) (h (v (t 705) (t 1398)) (v (t 825) (t 1146))))))

private def block12 : Plan :=
  h (v (t 280) (h (t 592) (h (t 932) (v (t 1384) (t 1438))))) (v (h (t 388) (v (t 839) (t 1111))) (h (v (t 561) (h (t 1022) (t 1345))) (v (t 696) (h (t 877) (t 1311)))))

private def block13 : Plan :=
  h (v (t 114) (h (t 254) (h (v (t 417) (h (t 782) (t 1067))) (v (t 536) (h (v (t 789) (t 1406)) (v (t 1018) (t 1238))))))) (v (t 136) block12)

private def block14 : Plan :=
  v (h (t 75) (v (t 343) (v (t 344) (v (t 345) (v (h (t 512) (v (t 1088) (t 1242))) (h (v (t 675) (t 1299)) (v (t 793) (t 1119)))))))) block13

private def block15 : Plan :=
  v (t 51) (h (t 327) (h (t 328) (h (t 329) (h (t 330) (h (t 331) (h (v (t 531) (h (t 931) (t 1338))) (v (t 668) (h (t 862) (t 1201)))))))))

private def block16 : Plan :=
  h (v (t 148) (h (t 313) (h (v (t 595) (t 999)) (v (t 655) (h (t 985) (t 1397)))))) (v (t 194) (h (v (t 349) (h (t 677) (v (t 987) (t 1403)))) (v (t 479) (h (v (t 725) (t 1109)) (v (t 841) (t 1113))))))

private def block17 : Plan :=
  h (t 157) (v (h (t 303) (v (t 804) (v (t 865) (t 1211)))) (h (v (t 498) (h (t 1017) (t 1237))) (v (h (t 665) (t 1073)) (h (t 770) (t 1065)))))

private def block18 : Plan :=
  h (v (t 81) block16) (v (t 92) (v block17 (h (t 202) (h (v (t 309) (h (t 625) (t 997))) (v (t 404) (h (v (t 702) (t 1106)) (v (t 810) (t 1139))))))))

private def block19 : Plan :=
  v (h (t 150) (v (t 581) (v (t 582) (v (t 656) (t 996))))) (h (t 215) (v (h (t 389) (v (t 840) (t 1112))) (h (v (t 562) (h (t 1091) (t 1254))) (v (t 707) (h (t 878) (t 1318))))))

private def block20 : Plan :=
  h (t 84) (h (t 85) (h (t 86) (h (v (t 103) (h (t 451) (h (t 459) (h (t 469) (h (v (t 666) (t 1200)) (v (t 788) (t 1070))))))) block19)))

private def block21 : Plan :=
  h (t 88) (v (t 196) (v (h (t 308) (v (t 624) (h (t 934) (v (t 1394) (t 1457))))) (h (t 396) (v (h (t 694) (t 1104)) (h (t 774) (t 1127))))))

private def block22 : Plan :=
  v (h (t 152) (v (t 1007) (v (t 1008) (v (t 1009) (v (t 1010) (v (t 1014) (t 1056))))))) (h (v (t 273) (h (t 754) (h (t 811) (t 1132)))) (v (h (t 403) (v (t 773) (t 1126))) (h (t 558) (v (t 780) (h (t 920) (t 1230))))))

private def block23 : Plan :=
  h (t 24) (v (t 61) (v block21 (h (v (t 113) (h (t 378) (h (t 381) (h (v (t 596) (t 1004)) (v (t 698) (h (t 990) (t 1412))))))) block22)))

private def block24 : Plan :=
  h (v (t 208) (h (t 1260) (h (t 1263) (h (t 1266) (h (t 1270) (h (t 1291) (t 1367))))))) (v (h (t 346) (v (t 761) (t 1045))) (h (t 514) (v (h (t 714) (t 1303)) (h (t 848) (t 1154)))))

private def block25 : Plan :=
  h (v (t 218) (h (t 484) (h (v (t 745) (t 1121)) (v (t 905) (t 1151))))) (v (t 332) (v (h (t 555) (v (t 942) (t 1426))) (h (t 670) (v (t 874) (t 1301)))))

private def block26 : Plan :=
  v (t 201) (v (t 206) (h (v (t 399) (h (v (t 744) (t 1120)) (v (t 904) (t 1150)))) (v (t 416) (h (v (t 743) (t 1118)) (v (t 903) (t 1141))))))

private def block27 : Plan :=
  v (h (t 277) (v (t 1079) (v (t 1083) (v (t 1093) (t 1256))))) (h (v (t 496) (h (t 859) (v (t 1190) (t 1360)))) (v (h (t 564) (v (t 1383) (t 1437))) (h (t 753) (v (t 919) (t 1229)))))

private def block28 : Plan :=
  v (h (t 133) block27) (h (t 184) (h (v (t 295) (h (t 601) (v (t 860) (h (t 1191) (t 1361))))) (v (t 356) (h (v (t 649) (t 1054)) (v (t 742) (t 1050))))))

private def block29 : Plan :=
  h (v (t 283) (h (t 647) (h (t 872) (v (t 1293) (t 1369))))) (v (h (t 395) (v (t 901) (t 1103))) (h (v (t 574) (h (t 1284) (t 1349))) (v (t 735) (h (t 930) (t 1329)))))

private def block30 : Plan :=
  v (h (t 285) (v (t 598) (h (v (t 980) (t 1435)) (v (t 1385) (t 1439))))) (h (v (t 390) (h (t 969) (t 1071))) (v (h (t 577) (v (t 1092) (t 1255))) (h (t 708) (v (t 940) (t 1416)))))

private def block31 : Plan :=
  h (v (t 31) (h (t 68) (h (v (t 110) block24) (v (t 130) block25)))) (v (h (t 49) (v (t 199) block26)) (v (h (t 76) block28) (h (t 79) (h (v (t 137) block29) (v (t 191) block30)))))

private def block32 : Plan :=
  v (h (t 10) (v (h (t 26) (v (t 186) (v (t 187) (v (t 188) (v (t 189) block11))))) (v (h (t 37) block14) (h block15 block18)))) (h (v (t 12) (h (t 82) (h (t 83) block20))) (v block23 block31))

private def block33 : Plan :=
  h (v (t 284) (h (t 591) (v (h (t 922) (t 1431)) (h (t 1281) (t 1344))))) (v (h (t 355) (v (t 1374) (v (t 1376) (t 1404)))) (h (v (t 588) (h (t 1186) (t 1356))) (v (t 739) (h (t 977) (t 1333)))))

private def block34 : Plan :=
  v (h (t 168) (v (t 340) (h (v (t 663) (t 1058)) (v (t 678) (t 1059))))) (h (t 253) (h (v (t 400) (h (t 771) (t 1099))) (v (t 532) (h (t 748) (v (t 914) (t 1222))))))

private def block35 : Plan :=
  h (v (t 172) (h (t 312) (v (h (t 578) (v (t 1285) (t 1350))) (h (t 736) (v (t 974) (t 1330)))))) (v (t 274) (v (t 318) (h (v (t 579) (h (t 1286) (t 1351))) (v (t 737) (h (t 975) (t 1331))))))

private def block36 : Plan :=
  h (v (t 156) (h (t 386) (h (v (t 563) (h (t 1282) (t 1347))) (v (t 733) (h (t 882) (t 1327)))))) (v (t 210) (h (v (t 402) (h (t 767) (t 1038))) (v (t 520) (h (v (t 777) (t 1135)) (v (t 908) (t 1216))))))

private def block37 : Plan :=
  h (v (t 153) (h (t 299) (v (h (t 586) (t 998)) (h (t 654) (v (t 936) (h (t 1396) (t 1459))))))) (v (t 207) (v (h (t 392) (v (h (t 730) (t 1205)) (h (t 849) (t 1155)))) (h (t 415) (v (h (t 712) (t 1107)) (h (t 844) (t 1147))))))

private def block38 : Plan :=
  h (v (t 87) block36) (v (h (t 97) (v (t 889) (v (t 890) (v (t 891) (v (t 893) (v (t 895) (v (t 897) (v (t 899) (v (t 910) (t 1218)))))))))) block37)

private def block39 : Plan :=
  h (v (t 52) (v (h (t 100) block34) (h (t 105) block35))) (v (h (t 55) (v (t 204) (v (t 205) (v (t 217) (h (t 405) (v (h (t 651) (v (t 1292) (t 1368))) (h (t 786) (t 1052)))))))) block38)

private def block40 : Plan :=
  h (v (t 298) (h (t 966) (h (t 970) (t 1144)))) (v (h (t 507) (v (t 880) (t 1325))) (h (v (t 650) (h (t 1196) (t 1453))) (v (t 781) (t 1051))))

private def block41 : Plan :=
  v (t 170) (h (v (t 305) (h (t 1373) (h (t 1375) (h (t 1387) (t 1441))))) (v (h (t 527) (v (t 1020) (t 1248))) (h (t 676) (v (t 836) (t 1207)))))

private def block42 : Plan :=
  v (h (t 95) (v (t 296) (v (t 297) (v (h (t 585) (t 994)) (h (t 613) (v (t 933) (h (t 1388) (t 1446)))))))) (h (v (t 131) (h (t 457) (h (t 467) (h (v (t 652) (h (t 1393) (t 1456))) (v (t 791) (t 1055)))))) block41)

private def block43 : Plan :=
  v (t 34) (h (v (t 67) (h (t 176) (h (t 181) (v (t 325) (h (v (t 597) (h (t 1288) (t 1354))) (v (t 764) (h (t 992) (t 1427)))))))) block42)

private def block44 : Plan :=
  h (t 48) (v (t 182) (v (t 183) (v (t 197) (h (v (t 350) (h (t 794) (t 1049))) (v (t 524) (h (v (t 732) (t 1307)) (v (t 853) (t 1159))))))))

private def block45 : Plan :=
  v (h (t 127) (v (t 265) (v (h (t 525) (v (t 885) (h (t 1380) (t 1432)))) (h (t 565) (v (h (t 829) (t 1415)) (h (t 1175) (t 1233))))))) (h (t 158) (v (h (t 304) (v (t 621) (h (t 871) (v (t 1290) (t 1366))))) (h (t 391) (v (h (t 672) (t 1063)) (h (t 710) (t 1097))))))

private def block46 : Plan :=
  v (h (t 266) (v (t 1166) (v (t 1168) (v (t 1172) (t 1215))))) (h (v (t 482) (h (t 832) (v (t 1185) (t 1353)))) (v (t 548) (h (t 751) (v (t 917) (t 1225)))))

private def block47 : Plan :=
  v (h (t 129) block46) (h (t 161) (h (v (t 306) (h (v (t 615) (t 1035)) (v (t 684) (t 1031)))) (v (t 352) (v (h (t 616) (t 1036)) (h (t 685) (t 1032))))))

private def block48 : Plan :=
  h (v (t 21) (h (t 224) (h (t 225) (h (t 226) (h (t 228) (h (t 230) (h (t 232) (h (t 234) (h (t 236) (h (t 251) block40)))))))))) (h block43 (v block44 (v (h (t 69) block45) (h (t 73) block47))))

private def block49 : Plan :=
  v (t 249) (v (t 250) (v (t 252) (v (h (t 311) (v (t 1081) (v (t 1085) (t 1122)))) (h (t 518) (v (h (t 716) (t 1400)) (h (t 852) (t 1158)))))))

private def block50 : Plan :=
  h (t 15) (v (t 239) (v (t 240) (v (t 241) (v (t 242) (v (t 243) (v (t 244) (v (t 245) (v (t 246) (v (t 247) (v (t 248) block49))))))))))

private def block51 : Plan :=
  v (h (t 180) (v (t 800) (v (t 802) (v (t 805) (v (t 991) (t 1417)))))) (h (t 293) (v (h (t 594) (t 995)) (h (t 614) (v (t 982) (h (t 1389) (t 1447))))))

private def block52 : Plan :=
  v (h (t 213) (v (t 477) (h (v (t 700) (t 1100)) (v (t 808) (t 1125))))) (h (t 279) (h (v (t 553) (v (h (t 921) (t 1430)) (h (t 1280) (t 1343)))) (v (t 568) (h (v (t 868) (t 1324)) (v (t 1276) (t 1337))))))

private def block53 : Plan :=
  h (v (t 62) (h (t 538) (h (t 539) (h (t 540) (h (t 541) (h (t 542) (h (t 543) (h (t 544) (h (t 682) (v (t 937) (t 1407))))))))))) (v (h (t 109) block51) (h (t 117) block52))

private def block54 : Plan :=
  v (h (t 7) (v (t 23) (v (h (t 28) (v (t 139) (v (t 140) (v (t 141) (v (t 149) block33))))) block39))) (h (v (t 9) block48) (v (t 14) (v block50 (h (t 56) (h (t 57) block53)))))

private def block55 : Plan :=
  h (t 437) (h (t 439) (h (t 442) (h (t 445) (h (t 450) (h (t 456) (h (t 466) (h (v (t 619) (h (t 1390) (t 1450))) (v (t 785) (t 1041)))))))))

private def block56 : Plan :=
  h (t 420) (h (t 421) (h (t 422) (h (t 423) (h (t 424) (h (t 425) (h (t 427) (h (t 429) (h (t 431) (h (t 433) (h (t 435) block55))))))))))

private def block57 : Plan :=
  h (t 237) (h (t 262) (v (h (t 500) (h (v (t 820) (t 1314)) (v (t 1086) (t 1227)))) (h (t 516) (v (h (t 776) (t 1134)) (h (t 907) (t 1161))))))

private def block58 : Plan :=
  h (v (t 164) (h (t 462) (h (t 550) (v (h (t 814) (t 1313)) (h (t 1019) (t 1239)))))) (v (t 259) (v (h (t 501) (h (v (t 826) (t 1317)) (v (t 1170) (t 1213)))) (h (t 521) (v (h (t 778) (t 1136)) (h (t 909) (t 1217))))))

private def block59 : Plan :=
  h (t 185) (h (t 193) (v (h (t 384) (v (h (t 715) (t 1399)) (h (t 851) (t 1157)))) (h (t 406) (v (h (t 703) (t 1202)) (h (t 812) (t 1142))))))

private def block60 : Plan :=
  v (t 238) (v (h (t 300) (v (t 1080) (v (t 1084) (t 1096)))) (h (v (t 511) (h (t 973) (t 1240))) (v (h (t 667) (t 1298)) (h (t 792) (t 1075)))))

private def block61 : Plan :=
  v (h (t 166) (v (t 1163) (v (t 1164) (v (t 1165) (v (t 1167) (v (t 1169) (v (t 1195) (t 1365)))))))) (h (t 288) (v (h (t 526) (v (t 928) (t 1305))) (h (t 612) (v (t 834) (h (t 1189) (t 1359))))))

private def block62 : Plan :=
  h (v (t 64) block59) (v (h (t 93) block60) (h (v (t 123) (h (t 502) (h (t 503) (h (t 529) (h (v (t 827) (t 1413)) (v (t 1173) (t 1231))))))) block61))

private def block63 : Plan :=
  v (t 200) (v (t 203) (v (h (t 326) (v (t 659) (h (t 925) (v (t 1295) (t 1371))))) (h (t 413) (h (v (t 727) (t 1115)) (v (t 843) (t 1140))))))

private def block64 : Plan :=
  v (h (t 287) (v (t 1011) (v (t 1015) (t 1076)))) (h (v (t 506) (h (t 876) (t 1309))) (v (h (t 610) (v (t 1193) (t 1363))) (h (t 766) (t 1002))))

private def block65 : Plan :=
  v (h (t 122) (v (t 397) (v (t 398) (v (h (t 664) (t 1072)) (h (t 769) (t 1064)))))) (h (v (t 163) (h (t 1258) (h (t 1259) (h (t 1262) (h (t 1265) (h (t 1268) (h (t 1272) (t 1312)))))))) block64)

private def block66 : Plan :=
  h (t 147) (v (h (t 294) (v (t 600) (h (t 816) (v (t 1025) (t 1443))))) (h (t 324) (v (h (t 617) (v (t 1094) (t 1448))) (h (t 741) (t 1037)))))

private def block67 : Plan :=
  h (v (t 74) (h (t 686) (h (t 687) (h (t 688) (h (t 689) (h (t 690) (h (t 691) (h (t 692) (h (t 693) (t 1028)))))))))) (v (h (t 126) (v (t 220) (h (v (t 497) (h (t 863) (t 1209))) (v (h (t 618) (v (t 1194) (t 1364))) (h (t 768) (t 1039)))))) block66)

private def block68 : Plan :=
  h (v (t 22) (h (t 118) (h (t 119) (h (t 120) (h (t 121) block58))))) (h (v (t 32) block62) (v (h (t 47) (v (t 198) block63)) (v (h (t 65) block65) block67)))

private def block69 : Plan :=
  h (v (t 19) (h (t 418) (h (t 419) block56))) (h (v (t 20) (h (t 221) (h (t 222) (h (t 223) (h (t 227) (h (t 229) (h (t 231) (h (t 233) (h (t 235) block57))))))))) block68)

private def block70 : Plan :=
  v (t 436) (v (t 438) (v (t 441) (v (t 444) (v (t 447) (v (t 453) (v (t 461) (v (t 480) (v (h (t 728) (t 1116)) (h (t 845) (t 1148))))))))))

private def block71 : Plan :=
  v (h (t 175) (v (t 473) (v (t 590) (h (t 831) (v (t 1183) (t 1253)))))) (h (t 289) (h (v (t 510) (h (t 875) (t 1304))) (v (t 599) (h (t 790) (v (t 1024) (t 1442))))))

private def block72 : Plan :=
  v (h (t 211) (v (h (t 476) (v (t 835) (t 1204))) (h (v (t 589) (h (t 1187) (t 1357))) (v (t 740) (h (t 978) (t 1334)))))) (h (t 260) (h (v (t 505) (h (v (t 869) (t 1422)) (v (t 1277) (t 1339)))) (v (t 549) (h (t 752) (v (t 918) (t 1226))))))

private def block73 : Plan :=
  h (v (t 169) (h (t 382) (h (v (t 623) (t 1042)) (v (t 721) (t 1047))))) (v (t 255) (v (h (t 481) (v (t 830) (h (t 1182) (t 1252)))) (h (t 533) (v (t 749) (h (t 915) (t 1223))))))

private def block74 : Plan :=
  v (h (t 173) (v (t 323) (h (v (t 657) (t 1066)) (v (t 722) (t 1048))))) (h (t 272) (h (v (t 394) (h (t 900) (t 1102))) (v (h (t 573) (v (t 1283) (t 1348))) (h (t 734) (v (t 929) (t 1328))))))

private def block75 : Plan :=
  v (h (t 60) (v (t 440) (v (t 443) (v (t 446) (v (t 452) (v (t 460) (v (t 470) (v (h (t 704) (t 1203)) (h (t 813) (t 1143)))))))))) (h (v (t 101) block73) (v (t 112) block74))

private def block76 : Plan :=
  v (h (t 29) (v (t 426) (v (t 428) (v (t 430) (v (t 432) (v (t 434) block70)))))) (h (v (t 58) (v (h (t 108) block71) (h (t 115) block72))) block75)

private def block77 : Plan :=
  h (t 372) (h (t 373) (h (t 374) (h (t 375) (h (t 377) (h (t 380) (h (v (t 528) (h (t 1177) (t 1244))) (v (t 695) (h (t 837) (t 1208)))))))))

private def block78 : Plan :=
  h (t 361) (h (t 362) (h (t 363) (h (t 364) (h (t 365) (h (t 366) (h (t 367) (h (t 368) (h (t 369) (h (t 370) (h (t 371) block77))))))))))

private def block79 : Plan :=
  h (v (t 212) (h (t 478) (v (h (t 711) (t 1101)) (h (t 838) (t 1128))))) (v (t 281) (h (v (t 546) (v (t 886) (h (t 1381) (t 1433)))) (v (t 566) (h (v (t 855) (t 1321)) (v (t 1176) (t 1234))))))

private def block80 : Plan :=
  v (h (t 214) (v (t 483) (h (v (t 701) (t 1105)) (v (t 809) (t 1138))))) (h (t 278) (v (h (t 552) (h (t 887) (v (t 1382) (t 1434)))) (h (t 567) (h (v (t 867) (t 1323)) (v (t 1275) (t 1336))))))

private def block81 : Plan :=
  v (h (t 275) (v (h (t 576) (v (t 1023) (t 1346))) (h (t 697) (v (t 939) (t 1409))))) (h (t 301) (v (h (t 554) (v (t 941) (t 1425))) (h (t 669) (v (t 873) (t 1300)))))

private def block82 : Plan :=
  v (h (t 132) (v (t 458) (v (t 468) (v (h (t 658) (t 1199)) (h (t 787) (t 1053)))))) (h (t 174) (v (h (t 319) (v (t 1012) (v (t 1016) (t 1160)))) (h (t 519) (v (h (t 746) (t 1308)) (h (t 911) (t 1219))))))

private def block83 : Plan :=
  v (h (t 70) (v (t 155) block81)) (h (v (t 94) (h (t 376) (h (t 379) (h (t 393) (v (h (t 699) (t 1098)) (h (t 807) (t 1108))))))) block82)

private def block84 : Plan :=
  h (v (t 16) (h (t 358) (h (t 359) (h (t 360) block78)))) (v (h (t 30) (v (t 63) (h (v (t 116) block79) (v (t 134) block80)))) (h (t 35) block83))

private def block85 : Plan :=
  h (t 269) (h (t 270) (h (t 271) (h (t 291) (v (h (t 569) (v (t 984) (h (t 1392) (t 1452)))) (h (t 606) (v (t 923) (h (t 1287) (t 1352))))))))

private def block86 : Plan :=
  v (h (t 292) (v (t 648) (v (t 935) (h (t 1395) (t 1458))))) (h (v (t 401) (h (t 1162) (h (t 1198) (t 1455)))) (v (h (t 609) (v (t 1192) (t 1362))) (h (t 765) (t 1001))))

private def block87 : Plan :=
  h (v (t 276) (h (t 584) (h (v (t 884) (t 1424)) (v (t 1379) (t 1429))))) (v (h (t 347) (v (t 1082) (v (t 1089) (t 1243)))) (h (v (t 556) (h (t 1278) (t 1341))) (v (t 717) (h (t 881) (t 1326)))))

private def block88 : Plan :=
  v (h (t 142) (v (t 351) (v (h (t 523) (v (t 1090) (t 1250))) (h (t 681) (v (t 824) (t 1137)))))) (h (t 178) (v (h (t 342) (v (t 806) (t 1034))) (h (t 513) (v (h (t 713) (t 1302)) (h (t 847) (t 1153))))))

private def block89 : Plan :=
  v (h (t 78) (v (t 143) block87)) (h (v (t 96) (h (t 448) (h (t 454) (h (t 464) (h (t 583) (v (t 815) (h (t 1021) (t 1249)))))))) block88)

private def block90 : Plan :=
  h (v (t 267) (h (t 1006) (h (t 1013) (h (t 1027) (t 1445))))) (v (h (t 474) (v (t 833) (h (t 1188) (t 1358)))) (h (v (t 557) (h (t 1279) (t 1342))) (v (t 720) (h (t 879) (t 1319)))))

private def block91 : Plan :=
  h (v (t 111) (h (t 471) (h (t 472) (h (t 485) (h (v (t 747) (t 1401)) (v (t 912) (t 1220))))))) (v (h (t 159) (v (t 755) (v (t 757) (v (t 759) (v (t 818) (t 1133)))))) block90)

private def block92 : Plan :=
  h (v (t 216) (h (t 1261) (h (t 1264) (h (t 1267) (h (t 1271) (t 1306)))))) (v (h (t 354) (v (t 1269) (v (t 1273) (t 1320)))) (h (v (t 580) (h (t 1184) (t 1257))) (v (t 738) (h (t 976) (t 1332)))))

private def block93 : Plan :=
  h (v (t 104) (h (t 320) (h (t 322) (h (v (t 622) (t 1005)) (v (t 662) (t 1044)))))) (v (h (t 138) (v (t 959) (v (t 961) (v (t 963) (v (t 965) (v (t 968) (v (t 979) (t 1340)))))))) block92)

private def block94 : Plan :=
  h (t 36) (v (h (t 71) (v (t 256) (v (t 257) (v (t 310) (h (v (t 547) (h (t 1181) (t 1251))) (v (t 706) (h (t 864) (t 1210)))))))) block93)

private def block95 : Plan :=
  v (t 50) (h (t 407) (h (t 408) (h (t 409) (h (t 410) (h (t 411) (h (t 412) (h (t 414) (h (v (t 775) (t 1130)) (v (t 902) (t 1131))))))))))

private def block96 : Plan :=
  h (v (t 135) (h (t 603) (h (t 604) (h (t 605) (h (t 784) (t 1040)))))) (v (t 209) (h (v (t 353) (h (t 719) (t 1077))) (v (t 515) (h (v (t 731) (t 1206)) (v (t 850) (t 1156))))))

private def block97 : Plan :=
  h (v (t 144) (h (t 286) (v (h (t 560) (v (t 983) (h (t 1391) (t 1451)))) (h (t 602) (v (t 870) (h (t 1289) (t 1355))))))) (v (t 192) (v (h (t 348) (v (h (t 674) (t 1074)) (h (t 772) (t 1110)))) (h (t 387) (h (v (t 680) (t 1069)) (v (t 763) (t 1124))))))

private def block98 : Plan :=
  h (v (t 77) block96) (v (h (t 89) (v (t 795) (v (t 796) (v (t 797) (v (t 798) (v (t 799) (v (t 801) (v (t 803) (v (t 819) (t 1145)))))))))) block97)

private def block99 : Plan :=
  h (t 59) (v (t 314) (v (t 315) (v (t 316) (v (t 317) (v (h (t 570) (v (t 986) (t 1402))) (h (t 653) (v (t 924) (h (t 1294) (t 1370)))))))))

private def block100 : Plan :=
  h (v (t 165) (h (t 463) (h (t 551) (v (h (t 822) (t 1316)) (h (t 1078) (t 1241)))))) (v (t 261) (v (h (t 508) (h (v (t 866) (t 1322)) (v (t 1274) (t 1335)))) (h (t 535) (v (h (t 783) (t 1405)) (h (t 971) (t 1235))))))

private def block101 : Plan :=
  h (v (t 171) (h (t 383) (h (v (t 627) (t 1043)) (v (t 724) (t 1062))))) (v (t 258) (v (h (t 495) (v (h (t 856) (t 1419)) (h (t 1178) (t 1245)))) (h (t 534) (v (t 750) (h (t 916) (t 1224))))))

private def block102 : Plan :=
  h (v (t 160) (h (t 333) (h (v (t 626) (t 1029)) (v (t 671) (t 1057))))) (v (t 219) (v (h (t 475) (h (v (t 779) (t 1310)) (v (t 913) (t 1221)))) (h (t 499) (v (h (t 726) (t 1114)) (h (t 842) (t 1129))))))

private def block103 : Plan :=
  v (h (t 167) (v (t 504) (v (t 545) (v (h (t 828) (t 1414)) (h (t 1174) (t 1232)))))) (h (t 263) (h (v (t 522) (v (h (t 857) (t 1420)) (h (t 1179) (t 1246)))) (v (t 537) (h (v (t 821) (t 1315)) (v (t 1087) (t 1228))))))

private def block104 : Plan :=
  h (v (t 282) (h (v (t 587) (t 1003)) (v (t 683) (h (t 938) (t 1408))))) (v (t 302) (h (v (t 571) (h (t 988) (t 1410))) (v (t 660) (h (t 926) (v (t 1296) (t 1372))))))

private def block105 : Plan :=
  h (v (t 146) (h (t 321) (h (v (t 572) (h (t 989) (t 1411))) (v (t 661) (h (t 927) (t 1297)))))) (v (t 179) (h (v (t 341) (h (t 718) (t 1060))) (v (t 509) (h (v (t 729) (t 1117)) (v (t 846) (t 1149))))))

private def block106 : Plan :=
  h (v (t 72) (h (t 154) block104)) (v (h (t 98) (v (t 449) (v (t 455) (v (t 465) (v (t 611) (h (t 817) (v (t 1026) (t 1444)))))))) block105)

private def block107 : Plan :=
  v (h (t 27) (v block99 (h (v (t 99) block100) (v (t 102) block101)))) (h (v (t 33) (h (t 106) (h (t 107) block102))) (v (h (t 54) (v (t 125) block103)) block106))

private def block108 : Plan :=
  h (v (t 8) (h (t 38) (h (t 39) (h (v (t 45) (h (t 268) block85)) (h (v (t 53) (h (t 145) (h (t 151) block86))) block89))))) (h (v (t 11) (h (v (t 25) (h (t 90) (h (t 91) block91))) (v block94 (h block95 block98)))) (v (t 17) block107))

private def block109 : Plan :=
  h (v (t 1) (h (t 4) (h (v (t 5) (h (t 40) (h (t 41) block10))) block32))) (v (h (t 2) block54) (h (v (t 3) (h (t 18) block69)) (v (h (t 6) (v (h (t 13) block76) block84)) block108)))

private def certificate : Plan :=
  block109

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem fits : certificate.width ≤ 15120 ∧ certificate.height ≤ 7560 ∧
    certificate.mask ||| 1 = 2 ^ 1460 - 1 := by
  decide +kernel

private theorem covers (i : ℕ) (lo : 1 ≤ i) (hi : i < 1460) :
    certificate.mask.testBit i = true := by
  have one : (1 : ℕ).testBit i = false := by
    rw [show (1 : ℕ) = 2 ^ 0 by rfl, Nat.testBit_two_pow]
    simp [show 0 ≠ i by omega]
  have e := congrArg (fun m : ℕ => m.testBit i) fits.2.2
  simpa only [Nat.testBit_or, one, Bool.or_false, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi] using e

end GridPacking1460

open GridPacking1460

theorem OMA.solution : OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro N _ hN
  obtain ⟨x, y, bounds, sep⟩ := sound certificate
  refine ⟨fun i => (x i : ℝ) / 15120, fun i => 1 / 2 + (y i : ℝ) / 15120, ?_, ?_⟩
  · intro i lo hi
    have e := bounds i (covers i lo (by omega))
    have X := scale (by omega) (e.1.trans fits.1)
    have Y := scale (by omega) (e.2.trans fits.2.1)
    norm_num at X Y
    refine ⟨by positivity, by simpa using X, le_add_of_nonneg_right (by positivity), ?_⟩
    rw [add_assoc, one_div (↑i + 2 : ℝ)]
    linarith only [Y]
  · intro i j li hi lj hj ne
    rcases sep i j (covers i li (by omega)) (covers j lj (by omega)) ne with e|e|e|e
    · left
      simpa using scale (by omega) e
    · right; left
      simpa using scale (by omega) e
    · right; right; left
      rw [add_assoc]
      exact add_le_add_right (by simpa using scale (by omega) e) _
    · right; right; right
      rw [add_assoc]
      exact add_le_add_right (by simpa using scale (by omega) e) _
