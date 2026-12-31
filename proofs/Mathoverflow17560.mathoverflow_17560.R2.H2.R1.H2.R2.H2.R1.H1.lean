import OMAReductions.R_Mathoverflow17560_mathoverflow_17560_R2_H2_R1_H2_R2_H2_R1

-- Credit: @sashaMSU
-- A row (k,a,b,c,d) separates n from m by the cut a/b if n ≤ k,
-- or by c/d if n ≥ k+1. All comparisons are of integer powers.
private def table17560 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(747, 271, 45, 259, 43),
    (765, 411, 68, 272, 45),
    (783, 279, 46, 734, 121),
    (802, 140, 23, 347, 57),
    (821, 507, 83, 281, 46),
    (840, 190, 31, 331, 54),
    (859, 535, 87, 123, 20),
    (878, 327, 53, 290, 47),
    (898, 1337, 216, 130, 21),
    (917, 267, 43, 385, 62),
    (937, 218, 35, 299, 48),
    (957, 681, 109, 756, 121),
    (977, 94, 15, 539, 86),
    (997, 1257, 200, 44, 7),
    (1017, 353, 56, 498, 79),
    (1038, 550, 87, 373, 59),
    (1058, 336, 53, 970, 153),
    (1079, 89, 14, 782, 123),
    (1100, 51, 8, 2735, 429),
    (1121, 326, 51, 505, 79),
    (1143, 2051, 320, 391, 61),
    (1164, 392, 61, 437, 68),
    (1185, 335, 52, 960, 149),
    (1207, 394, 61, 239, 37),
    (1229, 395, 61, 803, 124),
    (1251, 396, 61, 409, 63),
    (1273, 423, 65, 410, 63),
    (1295, 424, 65, 1383, 212),
    (1318, 752, 115, 412, 63),
    (1340, 544, 83, 780, 119),
    (1363, 519, 79, 611, 93),
    (1386, 349, 53, 270, 41),
    (1409, 7075, 1072, 33, 5),
    (1432, 635, 96, 807, 122),
    (1455, 590, 89, 179, 27)]

private lemma separate17560 (n m : ℕ) (hi : n ≤ 1458) (lo : 64 < m) :
    ∃ a b : ℕ, 0 < b ∧ ((n^b ≤ 3^a ∧ 2^a ≤ m^b) ∨ (m^b ≤ 2^a ∧ 3^a ≤ n^b)) := by
  by_cases large : 100 ≤ m
  · exact ⟨485,73,by decide,Or.inl ⟨(Nat.pow_le_pow_left hi _).trans (by decide +kernel),
      (show 2^485 ≤ (100:ℕ)^73 by decide +kernel).trans (Nat.pow_le_pow_left large _)⟩⟩
  have check : ((List.range' 65 35).all fun i =>
      let (k,a,b,c,d) := table17560[i-65]?.getD (0,0,0,0,0)
      decide (0 < b ∧ 0 < d ∧ k^b ≤ 3^a ∧ 2^a ≤ i^b ∧
        3^c ≤ (k+1)^d ∧ i^d ≤ 2^c)) = true := by decide +kernel
  have H := List.all_eq_true.mp check m
    (List.mem_range'.mpr ⟨m-65,by omega,by omega⟩)
  generalize table17560[m-65]?.getD (0,0,0,0,0) = t at H
  obtain ⟨k,a,b,c,d⟩ := t
  dsimp only at H
  obtain ⟨hb,hd,A,B,C,D⟩ := of_decide_eq_true H
  rcases Nat.lt_or_ge k n with h|h
  · exact ⟨c,d,hd,Or.inr ⟨D,C.trans (Nat.pow_le_pow_left h _)⟩⟩
  · exact ⟨a,b,hb,Or.inl ⟨(Nat.pow_le_pow_left h b).trans A,B⟩⟩

-- In the upper approximation case, the multiples of q occur in reverse
-- order. Multiplication by the base increases the exponent by b.
private lemma gap17560 {u v x y a b p q : ℕ} (hx : 1 < x) (hy : 1 < y)
    (hb : 0 < b) (hq : b < q) (A : u^b ≤ x^a) (B : y^a ≤ v^b)
    (U : x^(p*q) < x*u^(q*q)) (V : v^(q*q) < y^(p*q)) : False := by
  have L := Nat.pow_lt_pow_left U hb.ne'
  have R := Nat.pow_lt_pow_left V hb.ne'
  rw [← Nat.pow_mul, mul_pow, ← Nat.pow_mul, Nat.mul_comm (q*q), Nat.pow_mul u] at L
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (q*q), Nat.pow_mul v] at R
  have H := L.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left A (q*q)))
  have J := (Nat.pow_le_pow_left B (q*q)).trans_lt R
  rw [← Nat.pow_mul, ← Nat.pow_add, Nat.pow_lt_pow_iff_right hx, Nat.mul_right_comm p q b,
    ← Nat.mul_assoc a] at H
  rw [← Nat.pow_mul, Nat.pow_lt_pow_iff_right hy,
    Nat.mul_right_comm p q b, ← Nat.mul_assoc a] at J
  have E := (Nat.mul_lt_mul_right (hb.trans hq)).mp J
  have F := Nat.mul_le_mul_right q (show a*q+1 ≤ p*b from E)
  rw [Nat.add_mul, Nat.one_mul] at F
  omega

theorem OMA.solution : OMA.R_Mathoverflow17560_mathoverflow_17560_R2_H2_R1_H2_R2_H2_R1.H1 := by
  intro n m _ hi _ lo
  obtain ⟨a,b,hb,h⟩ := separate17560 n m hi lo
  refine ⟨b,?_⟩
  intro q hq p h₁ h₂ h₃ h₄
  rcases h with ⟨A,B⟩|⟨A,B⟩
  · exact gap17560 (by decide) (by decide) hb hq A B h₂ h₃
  · exact gap17560 (by decide) (by decide) hb hq A B h₄ h₁
