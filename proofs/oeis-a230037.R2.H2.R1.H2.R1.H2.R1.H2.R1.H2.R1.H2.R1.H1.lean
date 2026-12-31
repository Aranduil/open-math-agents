import OMAReductions.R_oeis_a230037_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a230037_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  -- Take x = 1, so the fourth pair of primes is exactly the second pair.
  -- For n = 2749 + i the table gives y, and the sum determines z.
  let y : Fin 150 → ℕ := fun i =>
    ([1325, 1202, 1248, 1313, 1370, 1348, 1372, 1260, 913, 1075, 1335, 1202,
      1265, 1188, 1260, 1325, 1382, 1265, 1293, 1265, 1370, 1222, 1372, 1348,
      1265, 1335, 1202, 1370, 1033, 1372, 1158, 1222, 1382, 1348, 1225, 1313,
      682, 1130, 1348, 1382, 1293, 747, 1313, 1218, 1222, 1370, 1222, 1372,
      1398, 1225, 1325, 1222, 1293, 1188, 1325, 1398, 1092, 1382, 1138, 1260,
      1370, 1127, 1405, 1138, 1335, 1313, 1132, 1382, 1243, 1260, 1348, 957,
      1382, 1398, 1265, 1218, 542, 1348, 1158, 1325, 1405, 1117, 1335, 1398,
      1325, 1293, 1117, 1335, 1398, 1335, 1405, 1127, 1370, 688, 1372, 1405,
      1132, 1372, 1423, 1370, 1348, 1372, 1348, 628, 1382, 1313, 1132, 1382,
      1423, 1202, 1115, 1382, 1313, 1423, 1145, 1293, 837, 1370, 1433, 1372,
      1398, 247, 1370, 1433, 1372, 1260, 1372, 1405, 1438, 1382, 1405, 1372,
      1260, 1138, 1405, 1313, 1382, 1313, 1313, 1132, 1348, 1382, 1313, 1248,
      1335, 1423, 612, 1348, 1423, 1325] : List ℕ)[i.val]?.getD 0
  let z : Fin 150 → ℕ := fun i => 2748 + i.val - y i
  have cert : ∀ i : Fin 150,
      1 ≤ y i ∧ y i ≤ z i ∧ 1 + y i + z i = 2749 + i.val ∧
      (6 * y i - 1).Prime ∧ (6 * y i + 1).Prime ∧
      (6 * z i - 1).Prime ∧ (6 * z i + 1).Prime := by
    unfold z y
    simp only [Nat.prime_def_minFac]
    decide +kernel
  let i : Fin 150 := ⟨n - 2749, by omega⟩
  have hn : n = 2749 + i.val := by
    change n = 2749 + (n - 2749)
    omega
  obtain ⟨hy, hyz, hsum, hym, hyp, hzm, hzp⟩ := cert i
  rw [hn]
  exact ⟨1, y i, z i, by decide, hy, hyz, hsum, by decide, by decide,
    hym, hyp, hzm, hzp, hym, hyp⟩
