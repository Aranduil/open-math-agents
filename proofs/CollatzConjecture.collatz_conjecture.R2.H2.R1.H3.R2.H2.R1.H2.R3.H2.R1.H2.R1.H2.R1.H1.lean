import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1

open CollatzConjecture

private def OMA_fastStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

private theorem OMA_fastStep_eq (n : ℕ) : OMA_fastStep n = collatzStep n := by
  unfold OMA_fastStep collatzStep
  by_cases h : n % 2 = 0
  · have he : Even n := Nat.even_iff.mpr h
    simp [h, he]
  · have he : ¬ Even n := by rw [Nat.even_iff]; exact h
    simp [h, he]

private def OMA_evAcc : ℕ → ℕ → ℕ → ℕ
  | _, 0, acc => acc
  | x, m + 1, acc => OMA_evAcc (OMA_fastStep x) m (if x % 2 = 0 then acc + 1 else acc)

private theorem OMA_evAcc_add (x m acc : ℕ) :
    OMA_evAcc x m acc = OMA_evAcc x m 0 + acc := by
  induction m generalizing x acc with
  | zero => simp [OMA_evAcc]
  | succ m ih =>
    simp only [OMA_evAcc]
    rw [ih (OMA_fastStep x) (if x % 2 = 0 then acc + 1 else acc),
        ih (OMA_fastStep x) (if x % 2 = 0 then 1 else 0)]
    split_ifs <;> omega

private theorem OMA_evAcc_eq_sum (x m : ℕ) :
    OMA_evAcc x m 0 = ∑ i ∈ Finset.range m, (1 - collatzStep^[i] x % 2) := by
  induction m generalizing x with
  | zero => simp [OMA_evAcc]
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
    rw [← ih (collatzStep x), ← OMA_fastStep_eq x, OMA_evAcc]
    rw [OMA_evAcc_add (OMA_fastStep x) m (if x % 2 = 0 then 1 else 0)]
    split_ifs <;> omega

private theorem OMA_evAcc_eq_card (x m : ℕ) :
    ((Finset.range m).filter (fun i => collatzStep^[i] x % 2 = 0)).card = OMA_evAcc x m 0 := by
  rw [Finset.card_filter, OMA_evAcc_eq_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs <;> omega

private theorem OMA_pow2_mul_odd_eq {a b x y : ℕ}
    (hx : x % 2 = 1) (hy : y % 2 = 1) (h : 2 ^ a * x = 2 ^ b * y) : a = b ∧ x = y := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp at h; exact ⟨rfl, h⟩
    | succ b =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at h
      omega
  | succ a ih =>
    cases b with
    | zero =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at h
      omega
    | succ b =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc] at h
      have h' : 2 ^ a * x = 2 ^ b * y := by omega
      obtain ⟨hab, hxy⟩ := ih h'
      exact ⟨congrArg Nat.succ hab, hxy⟩

private def OMA_isAdm (q : ℕ) : Bool :=
  decide (q % 3 ≠ 2) &&
    !(decide (q % 16 = 4) || decide (q % 16 = 5) || decide (q % 16 = 9) ||
      decide (q % 16 = 11) || decide (q % 16 = 13))

private def OMA_checkRow (q k u e v m : ℕ) : Bool :=
  (138 + 19683 * q == 2 ^ k * u) &&
  (u % 2 == 1) &&
  (3 ^ k * u == 2 ^ e * v + 1) &&
  (v % 2 == 1) &&
  (decide (39 + 10 * k ≤ 17 * e) ||
    decide (27 * m + 39 + 10 * k ≤ 44 * OMA_evAcc v m 0 + 17 * e))

private def OMA_checkRange : ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | _, 0, _ => true
  | q, n + 1, rows =>
    if OMA_isAdm q then
      match rows with
      | [] => false
      | (q', k, u, e, v, m) :: rest =>
        (q == q') && OMA_checkRow q k u e v m && OMA_checkRange (q + 1) n rest
    else
      OMA_checkRange (q + 1) n rows

private theorem OMA_checkRange_sound :
    ∀ (n q : ℕ) (rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)),
      OMA_checkRange q n rows = true →
      ∀ t, q ≤ t → t < q + n → OMA_isAdm t = true →
        ∃ k u e v m, OMA_checkRow t k u e v m = true := by
  intro n
  induction n with
  | zero =>
    intro q rows _ t h1 h2
    omega
  | succ n ih =>
    intro q rows hchk t h1 h2 hadm
    simp only [OMA_checkRange] at hchk
    by_cases hq : OMA_isAdm q = true
    · simp only [hq, ↓reduceIte] at hchk
      cases rows with
      | nil => simp at hchk
      | cons r rest =>
        rcases r with ⟨q', k, u, e, v, m⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hchk
        obtain ⟨⟨rfl, hrow⟩, hrest⟩ := hchk
        by_cases ht : t = q
        · subst ht; exact ⟨k, u, e, v, m, hrow⟩
        · exact ih (q + 1) rest hrest t (by omega) (by omega) hadm
    · have hqf : OMA_isAdm q = false := Bool.eq_false_iff.mpr hq
      simp only [hqf, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases ht : t = q
      · subst ht; simp [hqf] at hadm
      · exact ih (q + 1) rows hchk t (by omega) (by omega) hadm

private def mkRow (q k e m : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let u := (138 + 19683 * q) / 2 ^ k
  let v := (3 ^ k * u - 1) / 2 ^ e
  (q, k, u, e, v, m)

private def OMA_rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  mkRow 604 1 2 9, mkRow 606 2 6 0,
  mkRow 607 0 1 7, mkRow 609 0 2 6,
  mkRow 610 4 1 17, mkRow 615 0 1 43,
  mkRow 616 1 1 10, mkRow 618 3 1 16,
  mkRow 622 2 2 12, mkRow 624 1 1 8,
  mkRow 625 0 2 14, mkRow 627 0 1 10,
  mkRow 630 2 1 11, mkRow 631 0 1 22,
  mkRow 634 3 2 13, mkRow 636 1 2 14,
  mkRow 639 0 1 12, mkRow 640 1 1 20,
  mkRow 642 4 2 24, mkRow 643 0 1 10,
  mkRow 646 2 1 18, mkRow 648 1 1 10,
  mkRow 652 1 2 9, mkRow 654 2 2 12,
  mkRow 655 0 1 15, mkRow 657 0 2 14,
  mkRow 658 13 1 105, mkRow 663 0 1 22,
  mkRow 664 1 1 31, mkRow 666 3 4 19,
  mkRow 670 2 4 0, mkRow 672 1 1 33,
  mkRow 673 0 2 6, mkRow 675 0 1 17,
  mkRow 678 2 1 16, mkRow 679 0 1 22,
  mkRow 682 3 1 35, mkRow 684 1 2 4,
  mkRow 687 0 1 41, mkRow 688 1 1 15,
  mkRow 690 5 3 26, mkRow 691 0 1 35,
  mkRow 694 2 1 65, mkRow 696 1 1 5,
  mkRow 700 1 2 14, mkRow 702 2 3 19,
  mkRow 703 0 1 15, mkRow 705 0 2 14,
  mkRow 706 4 3 20, mkRow 711 0 1 48,
  mkRow 712 1 1 20, mkRow 714 3 1 14,
  mkRow 718 2 2 7, mkRow 720 1 1 13,
  mkRow 721 0 2 11, mkRow 723 0 1 7,
  mkRow 726 2 1 6, mkRow 727 0 1 10,
  mkRow 730 3 3 74, mkRow 732 1 2 22,
  mkRow 735 0 1 7, mkRow 736 1 1 57,
  mkRow 738 4 1 58, mkRow 739 0 1 30,
  mkRow 742 2 1 13, mkRow 744 1 1 8,
  mkRow 748 1 2 4, mkRow 750 2 2 7,
  mkRow 751 0 1 12, mkRow 753 0 2 11,
  mkRow 754 5 1 12, mkRow 759 0 1 15,
  mkRow 760 1 1 5, mkRow 762 3 2 26,
  mkRow 766 2 3 50, mkRow 768 1 1 23,
  mkRow 769 0 2 34, mkRow 771 0 1 17,
  mkRow 774 2 1 34, mkRow 775 0 1 35,
  mkRow 778 3 1 29, mkRow 780 1 2 7,
  mkRow 783 0 1 22, mkRow 784 1 1 10,
  mkRow 786 7 8 0, mkRow 787 0 1 7,
  mkRow 790 2 1 16, mkRow 792 1 1 15,
  mkRow 796 1 2 7, mkRow 798 2 4 0,
  mkRow 799 0 1 7, mkRow 801 0 2 6,
  mkRow 802 4 1 9, mkRow 807 0 1 12,
  mkRow 808 1 1 10, mkRow 810 3 1 9,
  mkRow 814 2 2 20, mkRow 816 1 1 20,
  mkRow 817 0 2 29, mkRow 819 0 1 17,
  mkRow 822 2 1 13, mkRow 823 0 1 33,
  mkRow 826 3 2 8, mkRow 828 1 2 12,
  mkRow 831 0 1 10, mkRow 832 1 1 18,
  mkRow 834 4 4 6, mkRow 835 0 1 22,
  mkRow 838 2 1 16, mkRow 840 1 1 124,
  mkRow 844 1 2 9, mkRow 846 2 2 5,
  mkRow 847 0 1 10, mkRow 849 0 2 9,
  mkRow 850 6 6 0, mkRow 855 0 1 12,
  mkRow 856 1 1 10, mkRow 858 3 3 7,
  mkRow 862 2 8 0, mkRow 864 1 1 116,
  mkRow 865 0 2 6, mkRow 867 0 1 33,
  mkRow 870 2 1 18, mkRow 871 0 1 33,
  mkRow 874 3 1 6, mkRow 876 1 2 4,
  mkRow 879 0 1 38, mkRow 880 1 1 8,
  mkRow 882 5 1 67, mkRow 883 0 1 10,
  mkRow 886 2 1 8, mkRow 888 1 1 5,
  mkRow 892 1 2 27, mkRow 894 2 3 42,
  mkRow 895 0 1 22, mkRow 897 0 2 16,
  mkRow 898 4 2 37, mkRow 903 0 1 33,
  mkRow 904 1 1 13, mkRow 906 3 1 45,
  mkRow 910 2 2 7, mkRow 912 1 1 18,
  mkRow 913 0 2 11, mkRow 915 0 1 7,
  mkRow 918 2 1 11, mkRow 919 0 1 17,
  mkRow 922 3 4 3, mkRow 924 1 2 9,
  mkRow 927 0 1 7, mkRow 928 1 1 15,
  mkRow 930 4 1 48, mkRow 931 0 1 25,
  mkRow 934 2 1 52, mkRow 936 1 1 36,
  mkRow 940 1 2 4, mkRow 942 2 2 23,
  mkRow 943 0 1 28, mkRow 945 0 2 50,
  mkRow 946 5 6 0, mkRow 951 0 1 22,
  mkRow 952 1 1 5, mkRow 954 3 2 5,
  mkRow 958 2 3 6, mkRow 960 1 1 15,
  mkRow 961 0 2 11, mkRow 963 0 1 48,
  mkRow 966 2 1 78, mkRow 967 0 1 48,
  mkRow 970 3 1 27, mkRow 972 1 2 14,
  mkRow 975 0 1 15, mkRow 976 1 1 20,
  mkRow 978 6 1 16, mkRow 979 0 1 7,
  mkRow 982 2 1 6, mkRow 984 1 1 8,
  mkRow 988 1 2 17, mkRow 990 2 5 0,
  mkRow 991 0 1 7, mkRow 993 0 2 6,
  mkRow 994 4 1 27, mkRow 999 0 1 22,
  mkRow 1000 1 1 8, mkRow 1002 3 1 16,
  mkRow 1006 2 2 12, mkRow 1008 1 1 20,
  mkRow 1009 0 2 21, mkRow 1011 0 1 41,
  mkRow 1014 2 1 13, mkRow 1015 0 1 22,
  mkRow 1018 3 2 15, mkRow 1020 1 2 14,
  mkRow 1023 0 1 30, mkRow 1024 1 1 57,
  mkRow 1026 4 2 32, mkRow 1027 0 1 12,
  mkRow 1030 2 1 16, mkRow 1032 1 1 15,
  mkRow 1036 1 2 7, mkRow 1038 2 2 56,
  mkRow 1039 0 1 17, mkRow 1041 0 2 29,
  mkRow 1042 7 1 55, mkRow 1047 0 1 12,
  mkRow 1048 1 1 10, mkRow 1050 3 5 0,
  mkRow 1054 2 4 0, mkRow 1056 1 1 28,
  mkRow 1057 0 2 6, mkRow 1059 0 1 12,
  mkRow 1062 2 1 70, mkRow 1063 0 1 15,
  mkRow 1066 3 1 63, mkRow 1068 1 2 4,
  mkRow 1071 0 1 41, mkRow 1072 1 1 26,
  mkRow 1074 5 2 87, mkRow 1075 0 1 22,
  mkRow 1078 2 1 21, mkRow 1080 1 1 5,
  mkRow 1084 1 2 19, mkRow 1086 2 3 4,
  mkRow 1087 0 1 10, mkRow 1089 0 2 9,
  mkRow 1090 4 6 0, mkRow 1095 0 1 48,
  mkRow 1096 1 1 18, mkRow 1098 3 1 9,
  mkRow 1102 2 2 5, mkRow 1104 1 1 28,
  mkRow 1105 0 2 9, mkRow 1107 0 1 7,
  mkRow 1110 2 1 13, mkRow 1111 0 1 15,
  mkRow 1114 3 3 4, mkRow 1116 1 2 9,
  mkRow 1119 0 1 7, mkRow 1120 1 1 26,
  mkRow 1122 4 1 43, mkRow 1123 0 1 41,
  mkRow 1126 2 1 26, mkRow 1128 1 1 10,
  mkRow 1132 1 2 4, mkRow 1134 2 2 20,
  mkRow 1135 0 1 25, mkRow 1137 0 2 16,
  mkRow 1138 5 1 46, mkRow 1143 0 1 35,
  mkRow 1144 1 1 5, mkRow 1146 3 2 41,
  mkRow 1150 2 3 6, mkRow 1152 1 1 15,
  mkRow 1153 0 2 11, mkRow 1155 0 1 10,
  mkRow 1158 2 1 18, mkRow 1159 0 1 35,
  mkRow 1162 3 1 16, mkRow 1164 1 2 9,
  mkRow 1167 0 1 20, mkRow 1168 1 1 20,
  mkRow 1170 9 3 39, mkRow 1171 0 1 7,
  mkRow 1174 2 1 18, mkRow 1176 1 1 23,
  mkRow 1180 1 2 12, mkRow 1182 2 4 0,
  mkRow 1183 0 1 7, mkRow 1185 0 2 6,
  mkRow 1186 4 1 22, mkRow 1191 0 1 17,
  mkRow 1192 1 1 13, mkRow 1194 3 1 29,
  mkRow 1198 2 2 12, mkRow 1200 1 1 18
]

set_option maxRecDepth 4096 in
private theorem OMA_table_ok : OMA_checkRange 601 600 OMA_rows = true := by
  decide +kernel

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro q k u e v hlo hhi _ h3 h16 hN hu hM hv he
  have hadm : OMA_isAdm q = true := by
    simp only [OMA_isAdm, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not]
    refine ⟨h3, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h16
    exact ⟨⟨⟨⟨h16.1, h16.2.1⟩, h16.2.2.1⟩, h16.2.2.2.1⟩, h16.2.2.2.2⟩
  obtain ⟨k', u', e', v', m, hrow⟩ :=
    OMA_checkRange_sound 600 601 OMA_rows OMA_table_ok q (by omega) (by omega) hadm
  simp only [OMA_checkRow, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨⟨hN', hu'⟩, hM'⟩, hv'⟩, hineq⟩ := hrow
  have ⟨hk_eq, hu_eq⟩ := OMA_pow2_mul_odd_eq hu hu' (hN.symm.trans hN')
  subst hk_eq
  subst hu_eq
  have hpow : 2 ^ e * v = 2 ^ e' * v' := by omega
  have ⟨he_eq, hv_eq⟩ := OMA_pow2_mul_odd_eq hv hv' hpow
  subst he_eq
  subst hv_eq
  rcases hineq with hvac | hok
  · omega
  · refine ⟨m, ?_⟩
    rw [OMA_evAcc_eq_card]
    exact hok
