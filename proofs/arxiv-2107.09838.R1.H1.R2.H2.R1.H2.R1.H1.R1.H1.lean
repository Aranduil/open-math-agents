import OMAReductions.R_arxiv_2107_09838_R1_H1_R2_H2_R1_H2_R1_H1_R1

-- Credit: @CainMinami

open Finset

namespace OMA_Proof_2107_09838

private lemma exists_pair_box_strip {a1 a2 B1 B2 S : ℝ}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (h1 : a1 ≤ B1) (h2 : a2 ≤ B2)
    (hsum : a1 + a2 ≤ 4) (hS4 : S ≤ 4) (hSB : S ≤ B1 + B2) :
    ∃ w13 w23 : ℝ, 0 ≤ w13 ∧ 0 ≤ w23 ∧ a1 ≤ w13 ∧ w13 ≤ B1 ∧
      a2 ≤ w23 ∧ w23 ≤ B2 ∧ S ≤ w13 + w23 ∧ w13 + w23 ≤ 4 := by
  by_cases h : S ≤ a1 + a2
  · exact ⟨a1, a2, ha1, ha2, le_rfl, h1, le_rfl, h2, h, hsum⟩
  · have h' : a1 + a2 < S := lt_of_not_ge h
    refine ⟨min B1 (S - a2), S - min B1 (S - a2), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact le_min (ha1.trans h1) (by linarith)
    · have : min B1 (S - a2) ≤ S - a2 := min_le_right _ _
      linarith
    · exact le_min h1 (by linarith)
    · exact min_le_left _ _
    · have : min B1 (S - a2) ≤ S - a2 := min_le_right _ _
      linarith
    · rcases le_total B1 (S - a2) with hB | hB
      · rw [min_eq_left hB]; linarith
      · rw [min_eq_right hB]; linarith
    · linarith
    · linarith

private lemma exists_weights_2d_unit_m3_zero
    {b1 b2 m0 m1 m2 : ℝ}
    (hb10 : 0 ≤ b1) (hb11 : b1 ≤ 1) (hb20 : 0 ≤ b2) (hb21 : b2 ≤ 1)
    (hm20 : 0 ≤ m2) (hbm2 : b2 ≤ m2) (hm12 : m2 ≤ m1) (hbm1 : b1 ≤ m1)
    (hm01 : m1 ≤ m0) (hbm0 : 1 ≤ m0) :
    ∃ w01 w02 : ℝ,
      0 ≤ w01 ∧ 0 ≤ w02 ∧ w01 + w02 ≤ 4 ∧
      w01 + w02 ≤ 3 - b1 - b2 ∧
      w02 ≤ 2 * (1 + b1 - b2) ∧
      w01 ≤ 2 * (1 - b1 + b2) ∧
      (m1 - b1) + (m2 - b2) - 3 * (m0 - 1) ≤ m1 * w01 + m2 * w02 ∧
      2 * (m2 - b2) - 2 * (m0 - 1) - 2 * (m1 - b1) ≤ m2 * w02 ∧
      2 * (m1 - b1) - 2 * (m0 - 1) - 2 * (m2 - b2) ≤ m1 * w01 := by
  let u1 := 3 - b1 - b2
  let u2 := 2 * (1 + b1 - b2)
  let u3 := 2 * (1 - b1 + b2)
  let n1 := (m1 - b1) + (m2 - b2) - 3 * (m0 - 1)
  let n2 := 2 * (m2 - b2) - 2 * (m0 - 1) - 2 * (m1 - b1)
  let n3 := 2 * (m1 - b1) - 2 * (m0 - 1) - 2 * (m2 - b2)
  have h1b1 : 0 ≤ 1 - b1 := sub_nonneg.mpr hb11
  have h1b2 : 0 ≤ 1 - b2 := sub_nonneg.mpr hb21
  have hm0_1 : 0 ≤ m0 - 1 := sub_nonneg.mpr hbm0
  have hm0_m1 : 0 ≤ m0 - m1 := sub_nonneg.mpr hm01
  have hm1_m2 : 0 ≤ m1 - m2 := sub_nonneg.mpr hm12
  have hm1_b1 : 0 ≤ m1 - b1 := sub_nonneg.mpr hbm1
  have hm2_b2 : 0 ≤ m2 - b2 := sub_nonneg.mpr hbm2
  have hpos1 : 0 ≤ 1 + b1 - b2 := by linarith
  have hpos2 : 0 ≤ 1 - b1 + b2 := by linarith
  let D := m2 * (1 + b1 - b2) - n2
  rcases le_total 0 D with hD | hD
  · refine ⟨2 - 2 * b1, 1 + b1 - b2, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, ?_, ?_, ?_⟩
    · suffices h : 0 ≤ m1 * (2 - 2 * b1) + m2 * (1 + b1 - b2) - n1 by
        dsimp only [n1] at h; linarith
      rcases le_total m1 1 with hm11 | h1m1
      · have h1_m1 : 0 ≤ 1 - m1 := sub_nonneg.mpr hm11
        have h1_m2 : 0 ≤ 1 - m2 := by linarith
        have hid : m1 * (2 - 2 * b1) + m2 * (1 + b1 - b2) - n1 =
            m2 + 3 * (m0 - 1) + (1 - b1) * (m1 - m2) + b1 * (1 - m1) + b2 * (1 - m2) := by
          dsimp only [n1]; ring
        rw [hid]; positivity
      · have hm1_1 : 0 ≤ m1 - 1 := sub_nonneg.mpr h1m1
        rcases le_total m2 1 with hm21 | h1m2
        · have h1_m2 : 0 ≤ 1 - m2 := sub_nonneg.mpr hm21
          have h3b1 : 0 ≤ 3 - b1 := by linarith
          have hid : m1 * (2 - 2 * b1) + m2 * (1 + b1 - b2) - n1 =
              m2 + 3 * (m0 - m1) + (3 - b1) * (m1 - 1) +
              (1 - b1) * (m1 - m2) + b2 * (1 - m2) := by
            dsimp only [n1]; ring
          rw [hid]; positivity
        · have hm2_1 : 0 ≤ m2 - 1 := sub_nonneg.mpr h1m2
          have h42b1 : 0 ≤ 4 - 2 * b1 := by linarith
          have h3b : 0 ≤ 3 - b1 - b2 := by linarith
          have hid : m1 * (2 - 2 * b1) + m2 * (1 + b1 - b2) - n1 =
              m2 + 3 * (m0 - m1) + (4 - 2 * b1) * (m1 - m2) +
              (3 - b1 - b2) * (m2 - 1) := by
            dsimp only [n1]; ring
          rw [hid]; positivity
    · dsimp only [D, n2] at hD; linarith
    · suffices h : 0 ≤ m1 * (2 - 2 * b1) - n3 by dsimp only [n3] at h; linarith
      rcases le_total m1 1 with hm11 | h1m1
      · have h1_m1 : 0 ≤ 1 - m1 := sub_nonneg.mpr hm11
        have hid : m1 * (2 - 2 * b1) - n3 =
            2 * ((m2 - b2) + (m0 - 1) + b1 * (1 - m1)) := by
          dsimp only [n3]; ring
        rw [hid]; positivity
      · have hm1_1 : 0 ≤ m1 - 1 := sub_nonneg.mpr h1m1
        have hid : m1 * (2 - 2 * b1) - n3 =
            2 * ((m2 - b2) + (m0 - m1) + (1 - b1) * (m1 - 1)) := by
          dsimp only [n3]; ring
        rw [hid]; positivity
  · let E := -D
    have hE : 0 ≤ E := neg_nonneg.mpr hD
    by_cases hm2z : m2 = 0
    · have hb2z : b2 = 0 := le_antisymm (hm2z ▸ hbm2) hb20
      have hDn : n2 ≤ 0 := by dsimp only [n2]; linarith
      have hDnn : 0 ≤ D := by dsimp only [D]; rw [hm2z, zero_mul]; linarith
      have hDz : D = 0 := le_antisymm hD hDnn
      refine ⟨2 - 2 * b1, 1 + b1 - b2, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, ?_, ?_, ?_⟩
      · rw [hm2z, hb2z]
        rcases le_total m1 1 with hm11 | h1m1
        · have h1_m1 : 0 ≤ 1 - m1 := sub_nonneg.mpr hm11
          have hid : m1 * (2 - 2 * b1) + 0 * (1 + b1 - 0) -
              ((m1 - b1) + (0 - 0) - 3 * (m0 - 1)) =
              3 * (m0 - 1) + (1 - b1) * m1 + b1 * (1 - m1) := by ring
          have hnn : 0 ≤ 3 * (m0 - 1) + (1 - b1) * m1 + b1 * (1 - m1) := by
            have : 0 ≤ m1 := by linarith
            positivity
          linarith
        · have hm1_1 : 0 ≤ m1 - 1 := sub_nonneg.mpr h1m1
          have h3b1 : 0 ≤ 3 - b1 := by linarith
          have hid : m1 * (2 - 2 * b1) + 0 * (1 + b1 - 0) -
              ((m1 - b1) + (0 - 0) - 3 * (m0 - 1)) =
              3 * (m0 - m1) + (3 - b1) * (m1 - 1) + (1 - b1) * m1 := by ring
          have hnn : 0 ≤ 3 * (m0 - m1) + (3 - b1) * (m1 - 1) + (1 - b1) * m1 := by
            have : 0 ≤ m1 := by linarith
            positivity
          linarith
      · rw [hm2z, hb2z]; linarith
      · rw [hm2z, hb2z]
        rcases le_total m1 1 with hm11 | h1m1
        · have h1_m1 : 0 ≤ 1 - m1 := sub_nonneg.mpr hm11
          have hid : m1 * (2 - 2 * b1) - (2 * (m1 - b1) - 2 * (m0 - 1) - 2 * (0 - 0)) =
              2 * ((m0 - 1) + b1 * (1 - m1)) := by ring
          have hnn : 0 ≤ 2 * ((m0 - 1) + b1 * (1 - m1)) := by positivity
          linarith
        · have hm1_1 : 0 ≤ m1 - 1 := sub_nonneg.mpr h1m1
          have hid : m1 * (2 - 2 * b1) - (2 * (m1 - b1) - 2 * (m0 - 1) - 2 * (0 - 0)) =
              2 * ((m0 - m1) + (1 - b1) * (m1 - 1)) := by ring
          have hnn : 0 ≤ 2 * ((m0 - m1) + (1 - b1) * (m1 - 1)) := by positivity
          linarith
    · have hm2pos : 0 < m2 := lt_of_le_of_ne hm20 (Ne.symm hm2z)
      have hm1pos : 0 < m1 := lt_of_lt_of_le hm2pos hm12
      have hm2_le1 : m2 ≤ 1 := by
        by_contra hlt
        have hm2_gt1 : 0 < m2 - 1 := by linarith
        have h3p : 0 < 3 + b1 - b2 := by linarith
        have hm0_m2 : 0 ≤ m0 - m2 := by linarith
        have hid : E = -2 * (m1 - m2) - 2 * (m0 - m2) - (m2 - 1) * (3 + b1 - b2) -
            (1 - b1 + b2) := by
          dsimp only [E, D, n2]; ring
        have hprod : 0 < (m2 - 1) * (3 + b1 - b2) := mul_pos hm2_gt1 h3p
        linarith
      have h1_m2 : 0 ≤ 1 - m2 := sub_nonneg.mpr hm2_le1
      have h2_m2 : 0 ≤ 2 - m2 := by linarith
      have hm1_le1 : m1 ≤ 1 := by
        have hid : 2 * (1 - m1) = E + 2 * (m0 - 1) + (2 - m2) * (1 - b1 + b2) := by
          dsimp only [E, D, n2]; ring
        have hnn : 0 ≤ E + 2 * (m0 - 1) + (2 - m2) * (1 - b1 + b2) := by positivity
        linarith
      have h1_m1 : 0 ≤ 1 - m1 := sub_nonneg.mpr hm1_le1
      let xnum := m2 * u1 - n2
      let w01 := xnum / m2
      let w02 := n2 / m2
      have hmw1 : m2 * w01 = xnum := mul_div_cancel₀ xnum (ne_of_gt hm2pos)
      have hmw2 : m2 * w02 = n2 := mul_div_cancel₀ n2 (ne_of_gt hm2pos)
      have hsum : w01 + w02 = u1 := by
        have h : m2 * (w01 + w02) = m2 * u1 := by
          have : m2 * (w01 + w02) = m2 * w01 + m2 * w02 := by ring
          rw [this, hmw1, hmw2]; dsimp only [xnum]; ring
        exact mul_left_cancel₀ (ne_of_gt hm2pos) h
      refine ⟨w01, w02, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h : 0 ≤ m2 * w01 := by
          rw [hmw1]
          have hid : xnum = m2 * (1 - b1) + b2 * (2 - m2) + 2 * (m1 - b1) + 2 * (m0 - 1) := by
            dsimp only [xnum, u1, n2]; ring
          rw [hid]; positivity
        exact nonneg_of_mul_nonneg_right h hm2pos
      · have h : 0 ≤ m2 * w02 := by
          rw [hmw2]
          have hid : n2 = E + m2 * (1 + b1 - b2) := by dsimp only [E, D, n2]; ring
          rw [hid]; positivity
        exact nonneg_of_mul_nonneg_right h hm2pos
      · dsimp only [u1] at hsum; linarith
      · dsimp only [u1] at hsum; linarith
      · have h : m2 * w02 ≤ m2 * u2 := by
          rw [hmw2]
          have hid : m2 * u2 - n2 = 2 * ((m1 - b1) + (m0 - 1) + b2 * (1 - m2) + b1 * m2) := by
            dsimp only [u2, n2]; ring
          have hnn : 0 ≤ 2 * ((m1 - b1) + (m0 - 1) + b2 * (1 - m2) + b1 * m2) := by positivity
          linarith
        exact le_of_mul_le_mul_left h hm2pos
      · have h : m2 * w01 ≤ m2 * u3 := by
          rw [hmw1]
          have hid : m2 * u3 - xnum = E + 2 * m2 * b2 := by
            dsimp only [xnum, u1, u3, n2, E, D]; ring
          have hnn : 0 ≤ E + 2 * m2 * b2 := by positivity
          linarith
        exact le_of_mul_le_mul_left h hm2pos
      · have h : m2 * n1 ≤ m2 * (m1 * w01 + m2 * w02) := by
          have h1 : m2 * (m1 * w01 + m2 * w02) = m1 * (m2 * w01) + m2 * (m2 * w02) := by ring
          rw [h1, hmw1, hmw2]
          have hid : m1 * xnum + m2 * n2 - m2 * n1 =
              m2 * m2 + (m0 - 1) * (2 * m1 + m2) + 2 * (m1 - m2) * (m1 - b1) +
              2 * (m1 - m2) * b2 + (b1 + b2) * m2 * (1 - m1) := by
            dsimp only [xnum, u1, n1, n2]; ring
          have hnn : 0 ≤ m2 * m2 + (m0 - 1) * (2 * m1 + m2) + 2 * (m1 - m2) * (m1 - b1) +
              2 * (m1 - m2) * b2 + (b1 + b2) * m2 * (1 - m1) := by positivity
          linarith
        exact le_of_mul_le_mul_left h hm2pos
      · dsimp only [n2] at hmw2; linarith
      · have h : m2 * n3 ≤ m2 * (m1 * w01) := by
          have h1 : m2 * (m1 * w01) = m1 * (m2 * w01) := by ring
          rw [h1, hmw1]
          have hid : m1 * xnum - m2 * n3 =
              2 * (m0 - 1) * (m1 + m2) + 2 * (m1 - m2) * (m1 - b1) + 2 * (m1 - m2) * b2 +
              m2 * (m1 * (1 - b1) + (1 - m1) * b2 + 2 * (m2 - b2) + b2) := by
            dsimp only [xnum, u1, n2, n3]; ring
          have hnn : 0 ≤ 2 * (m0 - 1) * (m1 + m2) + 2 * (m1 - m2) * (m1 - b1) +
              2 * (m1 - m2) * b2 +
              m2 * (m1 * (1 - b1) + (1 - m1) * b2 + 2 * (m2 - b2) + b2) := by positivity
          linarith
        exact le_of_mul_le_mul_left h hm2pos

private lemma exists_x_2d_unit_m3_pos
    {b1 b2 b3 m0 m1 m2 m3 : ℝ}
    (hb30 : 0 ≤ b3) (hb31 : b3 ≤ b1) (hb11 : b1 ≤ 1) (hb32 : b3 ≤ b2) (hb21 : b2 ≤ 1)
    (hm3pos : 0 < m3) (hbm3 : b3 ≤ m3) (hm23 : m3 ≤ m2) (hbm2 : b2 ≤ m2)
    (hm12 : m2 ≤ m1) (hbm1 : b1 ≤ m1) (hm01 : m1 ≤ m0) (hbm0 : 1 ≤ m0) :
    let u1 := 3 - b1 - b2 - b3
    let u2 := 2 * (1 + b1 - b2 - b3)
    let u3 := 2 * (1 - b1 + b2 - b3)
    let n1 := (m1 - b1) + (m2 - b2) + (m3 - b3) - 3 * (m0 - 1)
    let n2 := 2 * (m2 - b2) + 2 * (m3 - b3) - 2 * (m0 - 1) - 2 * (m1 - b1)
    let n3 := 2 * (m1 - b1) + 2 * (m3 - b3) - 2 * (m0 - 1) - 2 * (m2 - b2)
    let n4 := 3 * (m3 - b3) - (m0 - 1) - (m1 - b1) - (m2 - b2)
    ∃ x : ℝ,
      -1 * x ≤ 0 ∧
      -1 * x ≤ u2 - u1 ∧
      1 * x ≤ u1 ∧
      1 * x ≤ u3 ∧
      (m2 - m1) * x ≤ m2 * u1 - n1 ∧
      (b1 * m2 - m3) * x ≤ m3 * (u2 - u1) - b1 * n2 + b1 * m2 * u1 ∧
      (m3 - b2 * m1) * x ≤ m3 * u3 - b2 * n3 ∧
      m2 * x ≤ 4 * m3 - n2 + m2 * u1 ∧
      -m1 * x ≤ 4 * m3 - n3 ∧
      (b1 - b2) * m3 * x ≤ m3 * (b2 * (u2 - u1) + b1 * u3) - b1 * b2 * n4 := by
  intro u1 u2 u3 n1 n2 n3 n4
  have hb10 : 0 ≤ b1 := hb30.trans hb31
  have hb20 : 0 ≤ b2 := hb30.trans hb32
  have hm2pos : 0 < m2 := lt_of_lt_of_le hm3pos hm23
  have hm1pos : 0 < m1 := lt_of_lt_of_le hm2pos hm12
  have h1b1 : 0 ≤ 1 - b1 := sub_nonneg.mpr hb11
  have h1b2 : 0 ≤ 1 - b2 := sub_nonneg.mpr hb21
  have hb13 : 0 ≤ b1 - b3 := sub_nonneg.mpr hb31
  have hb23 : 0 ≤ b2 - b3 := sub_nonneg.mpr hb32
  have hm0_1 : 0 ≤ m0 - 1 := sub_nonneg.mpr hbm0
  have hm0_m1 : 0 ≤ m0 - m1 := sub_nonneg.mpr hm01
  have hm1_m2 : 0 ≤ m1 - m2 := sub_nonneg.mpr hm12
  have hm2_m3 : 0 ≤ m2 - m3 := sub_nonneg.mpr hm23
  have hm1_b1 : 0 ≤ m1 - b1 := sub_nonneg.mpr hbm1
  have hm2_b2 : 0 ≤ m2 - b2 := sub_nonneg.mpr hbm2
  have hm3_b3 : 0 ≤ m3 - b3 := sub_nonneg.mpr hbm3
  have hpos1 : 0 ≤ 1 + b1 - b2 - b3 := by linarith
  have hpos2 : 0 ≤ 1 - b1 + b2 + b3 := by linarith
  have hA9 : 0 ≤ (m3 * (b2 * (u2 - u1) + b1 * u3) - b1 * b2 * n4) -
      (b1 - b2) * m3 * (2 - 2 * b1) := by
    let c9 := b2 - b2 * b2 - b2 * b3 - 2 * b1 * b3
    rcases le_total 0 c9 with hc9 | hc9
    · have hid : (m3 * (b2 * (u2 - u1) + b1 * u3) - b1 * b2 * n4) -
          (b1 - b2) * m3 * (2 - 2 * b1) =
          (m3 - b3) * c9 +
          b1 * b2 * ((m0 - 1) + (m1 - b1) + (m2 - b2)) +
          b3 * (b2 * (1 - b2) + b2 * (b1 - b3) + 2 * b1 * (b2 - b3)) := by
        dsimp only [u1, u2, u3, n4, c9]; ring
      rw [hid]; positivity
    · have hc9n : 0 ≤ -c9 := neg_nonneg.mpr hc9
      let A9m2 := (m3 * (b2 * (u2 - u1) + b1 * u3) - b1 * b2 * n4) -
          (b1 - b2) * m3 * (2 - 2 * b1) + (m2 - m3) * c9
      have hsplit : (m3 * (b2 * (u2 - u1) + b1 * u3) - b1 * b2 * n4) -
          (b1 - b2) * m3 * (2 - 2 * b1) = (m2 - m3) * (-c9) + A9m2 := by
        dsimp only [A9m2]; ring
      have hA9m2 : 0 ≤ A9m2 := by
        let P2 := 3 * b1 * b2 * b3 - b1 * b2 * b2 - b1 * b1 * b2 - b2 * b3 -
            b2 * b2 - 2 * b1 * b3 + 2 * b1 * b2 + b2
        have hP2 : 0 ≤ P2 := by
          rcases le_total b2 b1 with hb21' | hb12'
          · have hb12 : 0 ≤ b1 - b2 := sub_nonneg.mpr hb21'
            have hid : P2 = (b2 - b3) * (1 - b1) * (1 - b1) +
                4 * (b2 - b3) * (b1 - b2) * (1 - b1) +
                2 * (b2 - b3) * (b1 - b2) * (b1 - b2) +
                3 * (b2 - b3) * (b2 - b3) * (1 - b1) +
                2 * (b2 - b3) * (b2 - b3) * (b1 - b2) +
                b3 * (1 - b1) * (1 - b1) +
                2 * b3 * (b1 - b2) * (1 - b1) +
                3 * b3 * (b2 - b3) * (1 - b1) +
                2 * b3 * (b2 - b3) * (b1 - b2) := by
              dsimp only [P2]; ring
            rw [hid]; positivity
          · have hb21_ : 0 ≤ b2 - b1 := sub_nonneg.mpr hb12'
            have hid : P2 = (b2 - b1) * (1 - b2) * (1 - b2) +
                (b2 - b1) * (b2 - b1) * (1 - b2) +
                (b1 - b3) * (1 - b2) * (1 - b2) +
                4 * (b1 - b3) * (b2 - b1) * (1 - b2) +
                (b1 - b3) * (b2 - b1) * (b2 - b1) +
                3 * (b1 - b3) * (b1 - b3) * (1 - b2) +
                (b1 - b3) * (b1 - b3) * (b2 - b1) +
                b3 * (1 - b2) * (1 - b2) +
                3 * b3 * (b2 - b1) * (1 - b2) +
                3 * b3 * (b1 - b3) * (1 - b2) +
                b3 * (b1 - b3) * (b2 - b1) := by
              dsimp only [P2]; ring
            rw [hid]; positivity
        rcases le_total m2 b1 with hm2b1 | hb1m2
        · have hb1_m2 : 0 ≤ b1 - m2 := sub_nonneg.mpr hm2b1
          have hb1_b2 : 0 ≤ b1 - b2 := by linarith
          let s1 := c9 + b1 * b2
          rcases le_total 0 s1 with hs1 | hs1
          · have hid : A9m2 = b1 * b2 * (m0 - 1) + b1 * b2 * (m1 - b1) +
                (m2 - b2) * s1 + b2 * b2 * (1 - b2) + b2 * b3 * (b1 - b2) := by
              dsimp only [A9m2, u1, u2, u3, n4, c9, s1]; ring
            rw [hid]; positivity
          · have hs1n : 0 ≤ -s1 := neg_nonneg.mpr hs1
            have hid : A9m2 = b1 * b2 * (m0 - 1) + b1 * b2 * (m1 - b1) +
                (b1 - m2) * (-s1) + b1 * (b2 * (1 - b1) + 2 * (b2 - b3) * (b1 - b2)) := by
              dsimp only [A9m2, u1, u2, u3, n4, c9, s1]; ring
            rw [hid]; positivity
        · rcases le_total m2 1 with hm21 | h1m2
          · have h1_m2 : 0 ≤ 1 - m2 := sub_nonneg.mpr hm21
            have hm2_b1 : 0 ≤ m2 - b1 := sub_nonneg.mpr hb1m2
            let s2 := c9 + 2 * b1 * b2
            rcases le_total 0 s2 with hs2 | hs2
            · rcases le_total b2 b1 with hb21' | hb12'
              · have hb1_b2 : 0 ≤ b1 - b2 := sub_nonneg.mpr hb21'
                have hid : A9m2 = b1 * b2 * (m0 - 1) + b1 * b2 * (m1 - m2) +
                    (m2 - b1) * s2 + b1 * (b2 * (1 - b1) + 2 * (b2 - b3) * (b1 - b2)) := by
                  dsimp only [A9m2, u1, u2, u3, n4, c9, s2]; ring
                rw [hid]; positivity
              · have hb2_b1 : 0 ≤ b2 - b1 := sub_nonneg.mpr hb12'
                have hid : A9m2 = b1 * b2 * (m0 - 1) + b1 * b2 * (m1 - m2) +
                    (m2 - b2) * s2 + b2 * (b2 * (1 - b2) + (b2 - b1) * (b1 - b3)) := by
                  dsimp only [A9m2, u1, u2, u3, n4, c9, s2]; ring
                rw [hid]; positivity
            · have hs2n : 0 ≤ -s2 := neg_nonneg.mpr hs2
              have hid : A9m2 = b1 * b2 * (m0 - 1) + b1 * b2 * (m1 - m2) +
                  (1 - m2) * (-s2) + P2 := by
                dsimp only [A9m2, u1, u2, u3, n4, c9, s2, P2]; ring
              rw [hid]; positivity
          · have hm2_1 : 0 ≤ m2 - 1 := sub_nonneg.mpr h1m2
            have hm0_m2 : 0 ≤ m0 - m2 := by linarith
            have hid : A9m2 = b1 * b2 * (m0 - m2) + b1 * b2 * (m1 - m2) +
                (m2 - 1) * (b2 * (1 - b2) + b2 * (b1 - b3) + 2 * b1 * (b2 - b3)) + P2 := by
              dsimp only [A9m2, u1, u2, u3, n4, c9, P2]; ring
            rw [hid]; positivity
      rw [hsplit]; positivity
  let D := m2 * (1 + b1 - b2 - b3) - (n2 - 2 * m3)
  rcases le_total 0 D with hD | hD
  · refine ⟨2 - 2 * b1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith
    · dsimp only [u1, u2]; linarith
    · dsimp only [u1]; linarith
    · dsimp only [u3]; linarith
    · suffices h : 0 ≤ (m2 * u1 - n1) - (m2 - m1) * (2 - 2 * b1) by linarith
      rcases le_total m1 1 with hm11 | h1m1
      · have h1_m1 : 0 ≤ 1 - m1 := sub_nonneg.mpr hm11
        have h1_m2 : 0 ≤ 1 - m2 := by linarith
        have hid : (m2 * u1 - n1) - (m2 - m1) * (2 - 2 * b1) =
            (m2 - m3) + 3 * (m0 - 1) + (1 - b1) * (m1 - m2) +
            b1 * (1 - m1) + (b2 + b3) * (1 - m2) := by
          dsimp only [u1, n1]; ring
        rw [hid]; positivity
      · have hm1_1 : 0 ≤ m1 - 1 := sub_nonneg.mpr h1m1
        rcases le_total m2 1 with hm21 | h1m2
        · have h1_m2 : 0 ≤ 1 - m2 := sub_nonneg.mpr hm21
          have h3b1 : 0 ≤ 3 - b1 := by linarith
          have hid : (m2 * u1 - n1) - (m2 - m1) * (2 - 2 * b1) =
              (m2 - m3) + 3 * (m0 - m1) + (3 - b1) * (m1 - 1) +
              (1 - b1) * (m1 - m2) + (b2 + b3) * (1 - m2) := by
            dsimp only [u1, n1]; ring
          rw [hid]; positivity
        · have hm2_1 : 0 ≤ m2 - 1 := sub_nonneg.mpr h1m2
          have h42b1 : 0 ≤ 4 - 2 * b1 := by linarith
          have h3b : 0 ≤ 3 - b1 - b2 - b3 := by linarith
          have hid : (m2 * u1 - n1) - (m2 - m1) * (2 - 2 * b1) =
              (m2 - m3) + 3 * (m0 - m1) + (4 - 2 * b1) * (m1 - m2) +
              (3 - b1 - b2 - b3) * (m2 - 1) := by
            dsimp only [u1, n1]; ring
          rw [hid]; positivity
    · suffices h : 0 ≤ (m3 * (u2 - u1) - b1 * n2 + b1 * m2 * u1) -
          (b1 * m2 - m3) * (2 - 2 * b1) by linarith
      rcases le_total (b1 + b2 + b3) 1 with hsum | hsum
      · have h1s : 0 ≤ 1 - b1 - b2 - b3 := by linarith
        have hid : (m3 * (u2 - u1) - b1 * n2 + b1 * m2 * u1) -
            (b1 * m2 - m3) * (2 - 2 * b1) =
            b1 * D + m3 * (1 - b1 - b2 - b3) := by
          dsimp only [u1, u2, n2, D]; ring
        rw [hid]; positivity
      · have hs1 : 0 ≤ b1 + b2 + b3 - 1 := by linarith
        rcases le_total m2 b1 with hm2b1 | hb1m2
        · have hb1_m2 : 0 ≤ b1 - m2 := sub_nonneg.mpr hm2b1
          have hid : (m3 * (u2 - u1) - b1 * n2 + b1 * m2 * u1) -
              (b1 * m2 - m3) * (2 - 2 * b1) =
              (m2 - m3) * (b1 + b2 + b3 - 1) + 2 * b1 * (m0 - 1) + 2 * b1 * (m1 - b1) +
              (b1 - m2) * 2 * (b2 + b3) + m2 * (1 - b1) * (1 - b1 + b2 + b3) := by
            dsimp only [u1, u2, n2]; ring
          rw [hid]; positivity
        · rcases le_total m2 1 with hm21 | h1m2
          · have h1_m2 : 0 ≤ 1 - m2 := sub_nonneg.mpr hm21
            have hm2_b1 : 0 ≤ m2 - b1 := sub_nonneg.mpr hb1m2
            have hid : (m3 * (u2 - u1) - b1 * n2 + b1 * m2 * u1) -
                (b1 * m2 - m3) * (2 - 2 * b1) =
                (m2 - m3) * (b1 + b2 + b3 - 1) + 2 * b1 * (m0 - 1) + 2 * b1 * (m1 - m2) +
                (1 - m2) * b1 * (1 - b1 + b2 + b3) + (m2 - b1) * (1 + b1 - b2 - b3) := by
              dsimp only [u1, u2, n2]; ring
            rw [hid]; positivity
          · have hm2_1 : 0 ≤ m2 - 1 := sub_nonneg.mpr h1m2
            have hm0_m2 : 0 ≤ m0 - m2 := by linarith
            have hid : (m3 * (u2 - u1) - b1 * n2 + b1 * m2 * u1) -
                (b1 * m2 - m3) * (2 - 2 * b1) =
                (m2 - m3) * (b1 + b2 + b3 - 1) + 2 * b1 * (m0 - m2) + 2 * b1 * (m1 - m2) +
                (1 - b1) * (1 + b1 - b2 - b3) + (m2 - 1) * (1 + b1) * (1 + b1 - b2 - b3) := by
              dsimp only [u1, u2, n2]; ring
            rw [hid]; positivity
    · suffices h : 0 ≤ (m3 * u3 - b2 * n3) - (m3 - b2 * m1) * (2 - 2 * b1) by linarith
      rcases le_total m1 1 with hm11 | h1m1
      · have h1_m1 : 0 ≤ 1 - m1 := sub_nonneg.mpr hm11
        have hid : (m3 * u3 - b2 * n3) - (m3 - b2 * m1) * (2 - 2 * b1) =
            2 * ((b2 - b3) * (m2 - b2) + b3 * (m2 - m3) + b2 * ((m0 - 1) + b1 * (1 - m1))) := by
          dsimp only [u3, n3]; ring
        rw [hid]; positivity
      · have hm1_1 : 0 ≤ m1 - 1 := sub_nonneg.mpr h1m1
        have hid : (m3 * u3 - b2 * n3) - (m3 - b2 * m1) * (2 - 2 * b1) =
            2 * ((b2 - b3) * (m2 - b2) + b3 * (m2 - m3) +
              b2 * ((m0 - m1) + (1 - b1) * (m1 - 1))) := by
          dsimp only [u3, n3]; ring
        rw [hid]; positivity
    · have hid : (4 * m3 - n2 + m2 * u1) - m2 * (2 - 2 * b1) = D + 2 * m3 := by
        dsimp only [u1, n2, D]; ring
      linarith
    · suffices h : 0 ≤ (4 * m3 - n3) - (-m1) * (2 - 2 * b1) by linarith
      rcases le_total m1 1 with hm11 | h1m1
      · have h1_m1 : 0 ≤ 1 - m1 := sub_nonneg.mpr hm11
        have hid : (4 * m3 - n3) - (-m1) * (2 - 2 * b1) =
            2 * (m3 + (m2 - b2) + b3 + (m0 - 1) + b1 * (1 - m1)) := by
          dsimp only [n3]; ring
        rw [hid]; positivity
      · have hm1_1 : 0 ≤ m1 - 1 := sub_nonneg.mpr h1m1
        have hid : (4 * m3 - n3) - (-m1) * (2 - 2 * b1) =
            2 * (m3 + (m2 - b2) + b3 + (m0 - m1) + (1 - b1) * (m1 - 1)) := by
          dsimp only [n3]; ring
        rw [hid]; positivity
    · linarith
  · let E := -D
    have hE : 0 ≤ E := neg_nonneg.mpr hD
    have hm2_le1 : m2 ≤ 1 := by
      by_contra hlt
      have hm2_gt1 : 0 < m2 - 1 := by linarith
      have h3p : 0 < 3 + b1 - b2 - b3 := by linarith
      have hm0_m2 : 0 ≤ m0 - m2 := by linarith
      have hid : E = -2 * (m1 - m2) - 2 * (m0 - m2) - (m2 - 1) * (3 + b1 - b2 - b3) -
          (1 - b1 + b2 + b3) := by
        dsimp only [E, D, n2]; ring
      have hprod : 0 < (m2 - 1) * (3 + b1 - b2 - b3) := mul_pos hm2_gt1 h3p
      linarith
    have h1_m2 : 0 ≤ 1 - m2 := sub_nonneg.mpr hm2_le1
    have h2_m2 : 0 ≤ 2 - m2 := by linarith
    have hm1_le1 : m1 ≤ 1 := by
      have hid : 2 * (1 - m1) = E + 2 * (m0 - 1) + (2 - m2) * (1 - b1 + b2 + b3) := by
        dsimp only [E, D, n2]; ring
      have hnn : 0 ≤ E + 2 * (m0 - 1) + (2 - m2) * (1 - b1 + b2 + b3) := by positivity
      linarith
    have h1_m1 : 0 ≤ 1 - m1 := sub_nonneg.mpr hm1_le1
    have hb1_b2 : 0 ≤ b1 - b2 := by
      have hid : 2 * (b1 - b2 - b3) =
          E + 2 * (m0 - 1) + 2 * (m1 - m2) + m2 * (1 + b1 - b2 - b3) := by
        dsimp only [E, D, n2]; ring
      have hnn : 0 ≤ E + 2 * (m0 - 1) + 2 * (m1 - m2) + m2 * (1 + b1 - b2 - b3) := by
        positivity
      linarith
    let xnum := m2 * u1 - (n2 - 2 * m3)
    let x := xnum / m2
    have hmx : m2 * x = xnum := mul_div_cancel₀ xnum (ne_of_gt hm2pos)
    have hstep : ∀ A C : ℝ, 0 ≤ m2 * C - A * xnum → A * x ≤ C := fun A C hB => by
      have h : m2 * (A * x) ≤ m2 * C := by
        have : m2 * (A * x) = A * (m2 * x) := by ring
        rw [this, hmx]; linarith
      exact le_of_mul_le_mul_left h hm2pos
    refine ⟨x, hstep _ _ ?_, hstep _ _ ?_, hstep _ _ ?_, hstep _ _ ?_, hstep _ _ ?_,
      hstep _ _ ?_, hstep _ _ ?_, hstep _ _ ?_, hstep _ _ ?_, hstep _ _ ?_⟩
    · have hid : m2 * 0 - (-1) * xnum =
          m2 * (1 - b1) + (b2 + b3) * (2 - m2) + 2 * (m1 - b1) + 2 * (m0 - 1) := by
        dsimp only [xnum, u1, n2]; ring
      rw [hid]; positivity
    · have hid : m2 * (u2 - u1) - (-1) * xnum =
          2 * ((m1 - b1) + (m0 - 1) + (b2 + b3) * (1 - m2) + b1 * m2) := by
        dsimp only [xnum, u1, u2, n2]; ring
      rw [hid]; positivity
    · have hid : m2 * u1 - 1 * xnum = E + m2 * (1 + b1 - b2 - b3) := by
        dsimp only [xnum, u1, n2, E, D]; ring
      rw [hid]; positivity
    · have hid : m2 * u3 - 1 * xnum = E + 2 * m2 * (b2 - b3) := by
        dsimp only [xnum, u1, u3, n2, E, D]; ring
      rw [hid]; positivity
    · have hid : m2 * (m2 * u1 - n1) - (m2 - m1) * xnum =
          m2 * (m2 - m3) + (m0 - 1) * (2 * m1 + m2) +
          2 * (m1 - m2) * (m1 - b1) + 2 * (m1 - m2) * (b2 + b3) +
          (b1 + b2 + b3) * m2 * (1 - m1) := by
        dsimp only [xnum, u1, n1, n2]; ring
      rw [hid]; positivity
    · have hid : m2 * (m3 * (u2 - u1) - b1 * n2 + b1 * m2 * u1) - (b1 * m2 - m3) * xnum =
          2 * m3 * ((m1 - b1) + (m0 - 1) + (b2 + b3) * (1 - m2)) := by
        dsimp only [xnum, u1, u2, n2]; ring
      rw [hid]; positivity
    · have hid : m2 * (m3 * u3 - b2 * n3) - (m3 - b2 * m1) * xnum =
          m3 * E + 2 * b2 * (m0 - 1) * (m1 + m2) +
          2 * b2 * (m1 - m2) * (m1 - b1) + 2 * b2 * (m1 - m2) * (b2 + b3) +
          b2 * m2 * (m1 * (1 - b1) + (1 - m1) * (b2 + b3)) +
          2 * b3 * m2 * (m2 - m3) +
          m2 * (2 * (b2 - b3) * (m2 - b2) + b2 * (b2 + b3)) := by
        dsimp only [xnum, u1, u3, n2, n3, E, D]; ring
      rw [hid]; positivity
    · have hid : m2 * (4 * m3 - n2 + m2 * u1) - m2 * xnum = 2 * m2 * m3 := by
        dsimp only [xnum, u1, n2]; ring
      rw [hid]; positivity
    · have hid : m2 * (4 * m3 - n3) - (-m1) * xnum =
          2 * m2 * m3 + 2 * (m0 - 1) * (m1 + m2) +
          2 * (m1 - m2) * (m1 - b1) + 2 * (m1 - m2) * (b2 + b3) +
          m2 * (m1 * (1 - b1) + (1 - m1) * (b2 + b3) + 2 * (m2 - b2) + b2 + 3 * b3) := by
        dsimp only [xnum, u1, n2, n3]; ring
      rw [hid]; positivity
    · have hid : m2 * (m3 * (b2 * (u2 - u1) + b1 * u3) - b1 * b2 * n4) -
          (b1 - b2) * m3 * xnum =
          m2 * ((m3 * (b2 * (u2 - u1) + b1 * u3) - b1 * b2 * n4) -
            (b1 - b2) * m3 * (2 - 2 * b1)) + (b1 - b2) * m3 * E := by
        dsimp only [xnum, u1, u2, u3, n2, n4, E, D]; ring
      rw [hid]; positivity

private lemma exists_weights_2d_unit_m3_pos
    {b1 b2 b3 m0 m1 m2 m3 : ℝ}
    (hb30 : 0 ≤ b3) (hb31 : b3 ≤ b1) (hb11 : b1 ≤ 1) (hb32 : b3 ≤ b2) (hb21 : b2 ≤ 1)
    (hm3pos : 0 < m3) (hbm3 : b3 ≤ m3) (hm23 : m3 ≤ m2) (hbm2 : b2 ≤ m2)
    (hm12 : m2 ≤ m1) (hbm1 : b1 ≤ m1) (hm01 : m1 ≤ m0) (hbm0 : 1 ≤ m0) :
    ∃ w01 w02 w13 w23 : ℝ,
      0 ≤ w01 ∧ 0 ≤ w02 ∧ 0 ≤ w13 ∧ 0 ≤ w23 ∧
      w01 + w02 ≤ 4 ∧ w13 + w23 ≤ 4 ∧
      w01 + w02 ≤ 3 - b1 - b2 - b3 ∧
      w02 + b1 * w13 ≤ 2 * (1 + b1 - b2 - b3) ∧
      w01 + b2 * w23 ≤ 2 * (1 - b1 + b2 - b3) ∧
      b1 * w13 + b2 * w23 ≤ 1 + b1 + b2 - 3 * b3 ∧
      (m1 - b1) + (m2 - b2) + (m3 - b3) - 3 * (m0 - 1) ≤ m1 * w01 + m2 * w02 ∧
      2 * (m2 - b2) + 2 * (m3 - b3) - 2 * (m0 - 1) - 2 * (m1 - b1) ≤ m2 * w02 + m3 * w13 ∧
      2 * (m1 - b1) + 2 * (m3 - b3) - 2 * (m0 - 1) - 2 * (m2 - b2) ≤ m1 * w01 + m3 * w23 ∧
      3 * (m3 - b3) - (m0 - 1) - (m1 - b1) - (m2 - b2) ≤ m3 * w13 + m3 * w23 := by
  let u1 := 3 - b1 - b2 - b3
  let u2 := 2 * (1 + b1 - b2 - b3)
  let u3 := 2 * (1 - b1 + b2 - b3)
  let u4 := 1 + b1 + b2 - 3 * b3
  let n1 := (m1 - b1) + (m2 - b2) + (m3 - b3) - 3 * (m0 - 1)
  let n2 := 2 * (m2 - b2) + 2 * (m3 - b3) - 2 * (m0 - 1) - 2 * (m1 - b1)
  let n3 := 2 * (m1 - b1) + 2 * (m3 - b3) - 2 * (m0 - 1) - 2 * (m2 - b2)
  let n4 := 3 * (m3 - b3) - (m0 - 1) - (m1 - b1) - (m2 - b2)
  obtain ⟨x, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9⟩ :=
    exists_x_2d_unit_m3_pos hb30 hb31 hb11 hb32 hb21 hm3pos hbm3 hm23 hbm2 hm12 hbm1 hm01 hbm0
  let w01 := x
  let w02 := u1 - x
  let a1 := max 0 ((n2 - m2 * w02) / m3)
  let a2 := max 0 ((n3 - m1 * w01) / m3)
  let B1 := if b1 = 0 then 4 else (u2 - w02) / b1
  let B2 := if b2 = 0 then 4 else (u3 - w01) / b2
  let S := n4 / m3
  have hw01_nn : 0 ≤ w01 := by dsimp only [w01]; linarith
  have hw02_nn : 0 ≤ w02 := by dsimp only [w02]; linarith
  have ha1_B1 : a1 ≤ B1 := by
    apply max_le
    · by_cases hb1 : b1 = 0
      · simp [B1, hb1]
      · simp only [B1, hb1, ↓reduceIte]
        exact div_nonneg (by dsimp only [w02]; linarith) (by linarith)
    · by_cases hb1 : b1 = 0
      · simp only [B1, hb1, ↓reduceIte]
        rw [div_le_iff₀ hm3pos]
        dsimp only [w02]; linarith
      · simp only [B1, hb1, ↓reduceIte]
        have hb1p : 0 < b1 := lt_of_le_of_ne (by linarith) (Ne.symm hb1)
        rw [div_le_div_iff₀ hm3pos hb1p]
        dsimp only [w02]
        have hid : (u2 - (u1 - x)) * m3 - (n2 - m2 * (u1 - x)) * b1 =
            (m3 * (u2 - u1) - b1 * n2 + b1 * m2 * u1) - (b1 * m2 - m3) * x := by ring
        linarith
  have ha2_B2 : a2 ≤ B2 := by
    apply max_le
    · by_cases hb2 : b2 = 0
      · simp [B2, hb2]
      · simp only [B2, hb2, ↓reduceIte]
        exact div_nonneg (by dsimp only [w01]; linarith) (by linarith)
    · by_cases hb2 : b2 = 0
      · simp only [B2, hb2, ↓reduceIte]
        rw [div_le_iff₀ hm3pos]
        dsimp only [w01]; linarith
      · simp only [B2, hb2, ↓reduceIte]
        have hb2p : 0 < b2 := lt_of_le_of_ne (by linarith) (Ne.symm hb2)
        rw [div_le_div_iff₀ hm3pos hb2p]
        dsimp only [w01]
        have hid : (u3 - x) * m3 - (n3 - m1 * x) * b2 =
            (m3 * u3 - b2 * n3) - (m3 - b2 * m1) * x := by ring
        linarith
  have ha12_sum : a1 + a2 ≤ 4 := by
    have hL2 : (n2 - m2 * w02) / m3 ≤ 4 := by
      rw [div_le_iff₀ hm3pos]; dsimp only [w02]; linarith
    have hL3 : (n3 - m1 * w01) / m3 ≤ 4 := by
      rw [div_le_iff₀ hm3pos]; dsimp only [w01]; linarith
    have hL23 : (n2 - m2 * w02) / m3 + (n3 - m1 * w01) / m3 ≤ 4 := by
      rw [← add_div, div_le_iff₀ hm3pos]
      have hmw1 : 0 ≤ m1 * w01 := mul_nonneg (by linarith) hw01_nn
      have hmw2 : 0 ≤ m2 * w02 := mul_nonneg (by linarith) hw02_nn
      dsimp only [n2, n3]; linarith
    rcases max_choice 0 ((n2 - m2 * w02) / m3) with hA | hA <;>
    rcases max_choice 0 ((n3 - m1 * w01) / m3) with hB | hB <;>
    simp only [a1, a2, hA, hB] <;> linarith
  have hS4 : S ≤ 4 := by
    dsimp only [S]
    rw [div_le_iff₀ hm3pos]
    dsimp only [n4]; linarith
  have hSB : S ≤ B1 + B2 := by
    by_cases hb1 : b1 = 0
    · have hB2nn : 0 ≤ B2 := (le_max_left _ _).trans ha2_B2
      simp only [B1, hb1, ↓reduceIte]
      linarith
    · by_cases hb2 : b2 = 0
      · have hB1nn : 0 ≤ B1 := (le_max_left _ _).trans ha1_B1
        simp only [B2, hb2, ↓reduceIte]
        linarith
      · simp only [B1, B2, hb1, hb2, ↓reduceIte]
        have hb1p : 0 < b1 := lt_of_le_of_ne (by linarith) (Ne.symm hb1)
        have hb2p : 0 < b2 := lt_of_le_of_ne (by linarith) (Ne.symm hb2)
        dsimp only [S]
        rw [div_add_div _ _ (ne_of_gt hb1p) (ne_of_gt hb2p),
            div_le_div_iff₀ hm3pos (mul_pos hb1p hb2p)]
        dsimp only [w01, w02]
        have hid : ((u2 - (u1 - x)) * b2 + b1 * (u3 - x)) * m3 - n4 * (b1 * b2) =
            (m3 * (b2 * (u2 - u1) + b1 * u3) - b1 * b2 * n4) - (b1 - b2) * m3 * x := by ring
        linarith
  obtain ⟨w13, w23, hw13_nn, hw23_nn, hw13_lo, hw13_hi, hw23_lo, hw23_hi, hw_sum_lo, hw_sum_hi⟩ :=
    exists_pair_box_strip (le_max_left _ _) (le_max_left _ _) ha1_B1 ha2_B2 ha12_sum hS4 hSB
  have hU2 : w02 + b1 * w13 ≤ u2 := by
    by_cases hb1 : b1 = 0
    · rw [hb1, zero_mul, add_zero]; dsimp only [w02]; linarith
    · simp only [B1, hb1, ↓reduceIte] at hw13_hi
      have hb1p : 0 < b1 := lt_of_le_of_ne (by linarith) (Ne.symm hb1)
      have := (le_div_iff₀ hb1p).mp hw13_hi
      linarith
  have hU3 : w01 + b2 * w23 ≤ u3 := by
    by_cases hb2 : b2 = 0
    · rw [hb2, zero_mul, add_zero]; dsimp only [w01]; linarith
    · simp only [B2, hb2, ↓reduceIte] at hw23_hi
      have hb2p : 0 < b2 := lt_of_le_of_ne (by linarith) (Ne.symm hb2)
      have := (le_div_iff₀ hb2p).mp hw23_hi
      linarith
  have hU4 : b1 * w13 + b2 * w23 ≤ u4 := by
    dsimp only [u4, u1, u2, u3, w01, w02] at hU2 hU3 ⊢; linarith
  have hL2 : n2 ≤ m2 * w02 + m3 * w13 := by
    have h := (le_max_right 0 ((n2 - m2 * w02) / m3)).trans hw13_lo
    have := (div_le_iff₀ hm3pos).mp h
    linarith
  have hL3 : n3 ≤ m1 * w01 + m3 * w23 := by
    have h := (le_max_right 0 ((n3 - m1 * w01) / m3)).trans hw23_lo
    have := (div_le_iff₀ hm3pos).mp h
    linarith
  have hL4 : n4 ≤ m3 * w13 + m3 * w23 := by
    have := (div_le_iff₀ hm3pos).mp hw_sum_lo
    linarith
  refine ⟨w01, w02, w13, w23, hw01_nn, hw02_nn, hw13_nn, hw23_nn, ?_, hw_sum_hi, ?_,
    hU2, hU3, hU4, ?_, hL2, hL3, hL4⟩
  · dsimp only [w01, w02, u1]; linarith
  · dsimp only [w01, w02, u1]; linarith
  · dsimp only [w01, w02, u1, n1] at hx4 ⊢; linarith

private lemma exists_weights_2d_ordered
    {b0 b1 b2 b3 m0 m1 m2 m3 C : ℝ}
    (hC : 0 ≤ C) (hb3 : 0 ≤ b3) (hb31 : b3 ≤ b1) (hb10 : b1 ≤ b0)
    (hb32 : b3 ≤ b2) (hb20 : b2 ≤ b0)
    (hbm0 : C * b0 ≤ m0) (hbm1 : C * b1 ≤ m1) (hbm2 : C * b2 ≤ m2) (hbm3 : C * b3 ≤ m3)
    (hm23 : m3 ≤ m2) (hm12 : m2 ≤ m1) (hm01 : m1 ≤ m0) :
    ∃ w01 w02 w13 w23 : ℝ,
      0 ≤ w01 ∧ 0 ≤ w02 ∧ 0 ≤ w13 ∧ 0 ≤ w23 ∧
      w01 + w02 ≤ 4 ∧ w13 + w23 ≤ 4 ∧
      b0 * (w01 + w02) ≤ 3 * b0 - b1 - b2 - b3 ∧
      b0 * w02 + b1 * w13 ≤ 2 * (b0 + b1 - b2 - b3) ∧
      b0 * w01 + b2 * w23 ≤ 2 * (b0 - b1 + b2 - b3) ∧
      b1 * w13 + b2 * w23 ≤ b0 + b1 + b2 - 3 * b3 ∧
      C * (3 * b0 - b1 - b2 - b3) - (3 * m0 - m1 - m2 - m3) ≤ m1 * w01 + m2 * w02 ∧
      C * (2 * (b0 + b1 - b2 - b3)) - 2 * (m0 + m1 - m2 - m3) ≤ m2 * w02 + m3 * w13 ∧
      C * (2 * (b0 - b1 + b2 - b3)) - 2 * (m0 - m1 + m2 - m3) ≤ m1 * w01 + m3 * w23 ∧
      C * (b0 + b1 + b2 - 3 * b3) - (m0 + m1 + m2 - 3 * m3) ≤ m3 * w13 + m3 * w23 := by
  by_cases hCb0 : C * b0 = 0
  · have hCb1 : C * b1 = 0 := le_antisymm (by nlinarith) (mul_nonneg hC (by linarith))
    have hCb2 : C * b2 = 0 := le_antisymm (by nlinarith) (mul_nonneg hC (by linarith))
    have hCb3 : C * b3 = 0 := le_antisymm (by nlinarith) (mul_nonneg hC hb3)
    refine ⟨0, 0, 0, 0, le_rfl, le_rfl, le_rfl, le_rfl, by norm_num, by norm_num,
      by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_⟩ <;>
      nlinarith
  · have hCb0p : 0 < C * b0 := lt_of_le_of_ne (mul_nonneg hC (by linarith)) (Ne.symm hCb0)
    have hCp : 0 < C := lt_of_le_of_ne hC fun h => hCb0 (by rw [← h, zero_mul])
    have hb0p : 0 < b0 := lt_of_le_of_ne (by linarith) fun h => hCb0 (by rw [← h, mul_zero])
    let b1' := b1 / b0
    let b2' := b2 / b0
    let b3' := b3 / b0
    let m0' := m0 / (C * b0)
    let m1' := m1 / (C * b0)
    let m2' := m2 / (C * b0)
    let m3' := m3 / (C * b0)
    have hb3'0 : 0 ≤ b3' := div_nonneg hb3 hb0p.le
    have hb3'1 : b3' ≤ b1' := div_le_div_of_nonneg_right hb31 hb0p.le
    have hb1'1 : b1' ≤ 1 := (div_le_one hb0p).mpr hb10
    have hb3'2 : b3' ≤ b2' := div_le_div_of_nonneg_right hb32 hb0p.le
    have hb2'1 : b2' ≤ 1 := (div_le_one hb0p).mpr hb20
    have hbm0' : 1 ≤ m0' := (one_le_div hCb0p).mpr hbm0
    have hbm1' : b1' ≤ m1' := by
      dsimp only [b1', m1']
      rw [div_le_div_iff₀ hb0p hCb0p]
      nlinarith
    have hbm2' : b2' ≤ m2' := by
      dsimp only [b2', m2']
      rw [div_le_div_iff₀ hb0p hCb0p]
      nlinarith
    have hbm3' : b3' ≤ m3' := by
      dsimp only [b3', m3']
      rw [div_le_div_iff₀ hb0p hCb0p]
      nlinarith
    have hm2'3 : m3' ≤ m2' := div_le_div_of_nonneg_right hm23 hCb0p.le
    have hm1'2 : m2' ≤ m1' := div_le_div_of_nonneg_right hm12 hCb0p.le
    have hm0'1 : m1' ≤ m0' := div_le_div_of_nonneg_right hm01 hCb0p.le
    by_cases hm3z : m3' = 0
    · have hb3'z : b3' = 0 := le_antisymm (hm3z ▸ hbm3') hb3'0
      have hb3z : b3 = 0 := by
        have := (div_eq_zero_iff.mp hb3'z).resolve_right (ne_of_gt hb0p)
        exact this
      have hm3z0 : m3 = 0 := (div_eq_zero_iff.mp hm3z).resolve_right (ne_of_gt hCb0p)
      obtain ⟨w01, w02, hw01, hw02, hrow, hU1, hU2, hU3, hL1, hL2, hL3⟩ :=
        exists_weights_2d_unit_m3_zero (hb3'0.trans hb3'1) hb1'1 (hb3'0.trans hb3'2) hb2'1
          (hm3z ▸ hm2'3) hbm2' hm1'2 hbm1' hm0'1 hbm0'
      refine ⟨w01, w02, 0, 0, hw01, hw02, le_rfl, le_rfl, hrow, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h := mul_le_mul_of_nonneg_left hU1 hb0p.le
        dsimp only [b1', b2'] at h
        rw [mul_sub, mul_sub, mul_div_cancel₀ _ (ne_of_gt hb0p),
            mul_div_cancel₀ _ (ne_of_gt hb0p)] at h
        linarith
      · have h := mul_le_mul_of_nonneg_left hU2 hb0p.le
        dsimp only [b1', b2'] at h
        have : b0 * (2 * (1 + b1 / b0 - b2 / b0)) = 2 * (b0 + b1 - b2) := by
          field_simp
        rw [this] at h; linarith
      · have h := mul_le_mul_of_nonneg_left hU3 hb0p.le
        dsimp only [b1', b2'] at h
        have : b0 * (2 * (1 - b1 / b0 + b2 / b0)) = 2 * (b0 - b1 + b2) := by
          field_simp
        rw [this] at h; linarith
      · linarith
      · have h := mul_le_mul_of_nonneg_left hL1 hCb0p.le
        dsimp only [b1', b2', m0', m1', m2'] at h
        have h1 : C * b0 * (m1 / (C * b0) * w01 + m2 / (C * b0) * w02) = m1 * w01 + m2 * w02 := by
          field_simp
        have h2 : C * b0 * (m1 / (C * b0) - b1 / b0 + (m2 / (C * b0) - b2 / b0) - 3 * (m0 / (C * b0) - 1)) =
            C * (3 * b0 - b1 - b2) - (3 * m0 - m1 - m2) := by
          field_simp; ring
        rw [h1, h2] at h; rw [hb3z, hm3z0]; linarith
      · have h := mul_le_mul_of_nonneg_left hL2 hCb0p.le
        dsimp only [b1', b2', m0', m1', m2'] at h
        have h1 : C * b0 * (m2 / (C * b0) * w02) = m2 * w02 := by field_simp
        have h2 : C * b0 * (2 * (m2 / (C * b0) - b2 / b0) - 2 * (m0 / (C * b0) - 1) - 2 * (m1 / (C * b0) - b1 / b0)) =
            C * (2 * (b0 + b1 - b2)) - 2 * (m0 + m1 - m2) := by
          field_simp; ring
        rw [h1, h2] at h; rw [hb3z, hm3z0]; linarith
      · have h := mul_le_mul_of_nonneg_left hL3 hCb0p.le
        dsimp only [b1', b2', m0', m1', m2'] at h
        have h1 : C * b0 * (m1 / (C * b0) * w01) = m1 * w01 := by field_simp
        have h2 : C * b0 * (2 * (m1 / (C * b0) - b1 / b0) - 2 * (m0 / (C * b0) - 1) - 2 * (m2 / (C * b0) - b2 / b0)) =
            C * (2 * (b0 - b1 + b2)) - 2 * (m0 - m1 + m2) := by
          field_simp; ring
        rw [h1, h2] at h; rw [hb3z, hm3z0]; linarith
      · rw [hb3z, hm3z0]; linarith
    · have hm3p : 0 < m3' := lt_of_le_of_ne (hb3'0.trans hbm3') (Ne.symm hm3z)
      obtain ⟨w01, w02, w13, w23, hw01, hw02, hw13, hw23, hrow, hcol, hU1, hU2, hU3, hU4,
              hL1, hL2, hL3, hL4⟩ :=
        exists_weights_2d_unit_m3_pos hb3'0 hb3'1 hb1'1 hb3'2 hb2'1 hm3p hbm3' hm2'3 hbm2'
          hm1'2 hbm1' hm0'1 hbm0'
      refine ⟨w01, w02, w13, w23, hw01, hw02, hw13, hw23, hrow, hcol, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h := mul_le_mul_of_nonneg_left hU1 hb0p.le
        dsimp only [b1', b2', b3'] at h
        have : b0 * (3 - b1 / b0 - b2 / b0 - b3 / b0) = 3 * b0 - b1 - b2 - b3 := by
          field_simp
        rw [this] at h; exact h
      · have h := mul_le_mul_of_nonneg_left hU2 hb0p.le
        dsimp only [b1', b2', b3'] at h
        have h1 : b0 * (w02 + b1 / b0 * w13) = b0 * w02 + b1 * w13 := by field_simp
        have h2 : b0 * (2 * (1 + b1 / b0 - b2 / b0 - b3 / b0)) = 2 * (b0 + b1 - b2 - b3) := by
          field_simp
        rw [h1, h2] at h; exact h
      · have h := mul_le_mul_of_nonneg_left hU3 hb0p.le
        dsimp only [b1', b2', b3'] at h
        have h1 : b0 * (w01 + b2 / b0 * w23) = b0 * w01 + b2 * w23 := by field_simp
        have h2 : b0 * (2 * (1 - b1 / b0 + b2 / b0 - b3 / b0)) = 2 * (b0 - b1 + b2 - b3) := by
          field_simp
        rw [h1, h2] at h; exact h
      · have h := mul_le_mul_of_nonneg_left hU4 hb0p.le
        dsimp only [b1', b2', b3'] at h
        have h1 : b0 * (b1 / b0 * w13 + b2 / b0 * w23) = b1 * w13 + b2 * w23 := by field_simp
        have h2 : b0 * (1 + b1 / b0 + b2 / b0 - 3 * (b3 / b0)) = b0 + b1 + b2 - 3 * b3 := by
          field_simp
        rw [h1, h2] at h; exact h
      · have h := mul_le_mul_of_nonneg_left hL1 hCb0p.le
        dsimp only [b1', b2', b3', m0', m1', m2', m3'] at h
        have h1 : C * b0 * (m1 / (C * b0) * w01 + m2 / (C * b0) * w02) = m1 * w01 + m2 * w02 := by
          field_simp
        have h2 : C * b0 * (m1 / (C * b0) - b1 / b0 + (m2 / (C * b0) - b2 / b0) +
            (m3 / (C * b0) - b3 / b0) - 3 * (m0 / (C * b0) - 1)) =
            C * (3 * b0 - b1 - b2 - b3) - (3 * m0 - m1 - m2 - m3) := by
          field_simp; ring
        rw [h1, h2] at h; exact h
      · have h := mul_le_mul_of_nonneg_left hL2 hCb0p.le
        dsimp only [b1', b2', b3', m0', m1', m2', m3'] at h
        have h1 : C * b0 * (m2 / (C * b0) * w02 + m3 / (C * b0) * w13) = m2 * w02 + m3 * w13 := by
          field_simp
        have h2 : C * b0 * (2 * (m2 / (C * b0) - b2 / b0) + 2 * (m3 / (C * b0) - b3 / b0) -
            2 * (m0 / (C * b0) - 1) - 2 * (m1 / (C * b0) - b1 / b0)) =
            C * (2 * (b0 + b1 - b2 - b3)) - 2 * (m0 + m1 - m2 - m3) := by
          field_simp; ring
        rw [h1, h2] at h; exact h
      · have h := mul_le_mul_of_nonneg_left hL3 hCb0p.le
        dsimp only [b1', b2', b3', m0', m1', m2', m3'] at h
        have h1 : C * b0 * (m1 / (C * b0) * w01 + m3 / (C * b0) * w23) = m1 * w01 + m3 * w23 := by
          field_simp
        have h2 : C * b0 * (2 * (m1 / (C * b0) - b1 / b0) + 2 * (m3 / (C * b0) - b3 / b0) -
            2 * (m0 / (C * b0) - 1) - 2 * (m2 / (C * b0) - b2 / b0)) =
            C * (2 * (b0 - b1 + b2 - b3)) - 2 * (m0 - m1 + m2 - m3) := by
          field_simp; ring
        rw [h1, h2] at h; exact h
      · have h := mul_le_mul_of_nonneg_left hL4 hCb0p.le
        dsimp only [b1', b2', b3', m0', m1', m2', m3'] at h
        have h1 : C * b0 * (m3 / (C * b0) * w13 + m3 / (C * b0) * w23) = m3 * w13 + m3 * w23 := by
          field_simp
        have h2 : C * b0 * (3 * (m3 / (C * b0) - b3 / b0) - (m0 / (C * b0) - 1) -
            (m1 / (C * b0) - b1 / b0) - (m2 / (C * b0) - b2 / b0)) =
            C * (b0 + b1 + b2 - 3 * b3) - (m0 + m1 + m2 - 3 * m3) := by
          field_simp; ring
        rw [h1, h2] at h; exact h

private lemma exists_weights_2d
    {b0 b1 b2 b3 m0 m1 m2 m3 C : ℝ}
    (hC : 0 ≤ C) (hb3 : 0 ≤ b3) (hb31 : b3 ≤ b1) (hb10 : b1 ≤ b0)
    (hb32 : b3 ≤ b2) (hb20 : b2 ≤ b0)
    (hbm0 : C * b0 ≤ m0) (hbm1 : C * b1 ≤ m1) (hbm2 : C * b2 ≤ m2) (hbm3 : C * b3 ≤ m3)
    (hm13 : m3 ≤ m1) (hm23 : m3 ≤ m2) (hm01 : m1 ≤ m0) (hm02 : m2 ≤ m0) :
    ∃ w01 w02 w13 w23 : ℝ,
      0 ≤ w01 ∧ 0 ≤ w02 ∧ 0 ≤ w13 ∧ 0 ≤ w23 ∧
      w01 + w02 ≤ 4 ∧ w13 + w23 ≤ 4 ∧
      b0 * (w01 + w02) ≤ 3 * b0 - b1 - b2 - b3 ∧
      b0 * w02 + b1 * w13 ≤ 2 * (b0 + b1 - b2 - b3) ∧
      b0 * w01 + b2 * w23 ≤ 2 * (b0 - b1 + b2 - b3) ∧
      b1 * w13 + b2 * w23 ≤ b0 + b1 + b2 - 3 * b3 ∧
      C * (3 * b0 - b1 - b2 - b3) - (3 * m0 - m1 - m2 - m3) ≤ m1 * w01 + m2 * w02 ∧
      C * (2 * (b0 + b1 - b2 - b3)) - 2 * (m0 + m1 - m2 - m3) ≤ m2 * w02 + m3 * w13 ∧
      C * (2 * (b0 - b1 + b2 - b3)) - 2 * (m0 - m1 + m2 - m3) ≤ m1 * w01 + m3 * w23 ∧
      C * (b0 + b1 + b2 - 3 * b3) - (m0 + m1 + m2 - 3 * m3) ≤ m3 * w13 + m3 * w23 := by
  rcases le_total m2 m1 with h | h
  · exact exists_weights_2d_ordered hC hb3 hb31 hb10 hb32 hb20 hbm0 hbm1 hbm2 hbm3 hm23 h hm01
  · obtain ⟨w01, w02, w13, w23, hw01, hw02, hw13, hw23, hrow, hcol, hU1, hU2, hU3, hU4,
            hL1, hL2, hL3, hL4⟩ :=
      exists_weights_2d_ordered hC hb3 hb32 hb20 hb31 hb10 hbm0 hbm2 hbm1 hbm3 hm13 h hm02
    exact ⟨w02, w01, w23, w13, hw02, hw01, hw23, hw13, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩

private def p1_0 : Fin 1 → Bool := fun _ => false
private def p1_1 : Fin 1 → Bool := fun _ => true

private lemma sum_fin1 (g : (Fin 1 → Bool) → ℝ) :
    (∑ x : Fin 1 → Bool, g x) = g p1_0 + g p1_1 := by
  have huniv : (univ : Finset (Fin 1 → Bool)) = {p1_0, p1_1} := by
    ext x
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    cases h : x 0
    · left; funext i; fin_cases i; exact h
    · right; funext i; fin_cases i; exact h
  have hne : p1_0 ≠ p1_1 := by
    intro h
    have := congrFun h 0
    simp [p1_0, p1_1] at this
  rw [huniv, sum_pair hne]

private lemma solve_fin0 (b m : (Fin 0 → Bool) → ℝ) (C : ℝ) :
    let E := fun f : (Fin 0 → Bool) → ℝ => (∑ x, f x) / (2 : ℝ) ^ Fintype.card (Fin 0)
    ∃ W : (Fin 0 → Bool) → (Fin 0 → Bool) → ℝ,
    (∀ i j, 0 ≤ W i j) ∧
    (∀ i j, ¬ i ≤ j → W i j = 0) ∧
    (∀ i, E (W i) ≤ 1) ∧ (∀ j, E (fun i => W i j) ≤ 1) ∧
    (∀ f : (Fin 0 → Bool) → ℝ, Antitone f →
      E f * E m + C * E (fun i => f i * b i) ≤
        E (fun i => f i * m i) + C * E f * E b +
        E (fun i => E (fun j => W i j * ((f i - f j) * m j)))) ∧
    (∀ f : (Fin 0 → Bool) → ℝ, Antitone f →
      E f * E b + E (fun i => E (fun j => W i j * ((f i - f j) * b i))) ≤
        E (fun i => f i * b i)) := by
  intro E
  refine ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro i; simp [E]
  · intro j; simp [E]
  · intro f _; simp [E, mul_comm, mul_left_comm]
  · intro f _; simp [E]

private lemma solve_fin1 (b m : (Fin 1 → Bool) → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hb : ∀ i, 0 ≤ b i) (hbm : ∀ i, C * b i ≤ m i)
    (hba : Antitone b) (hma : Antitone m) :
    let E := fun f : (Fin 1 → Bool) → ℝ => (∑ x, f x) / (2 : ℝ) ^ Fintype.card (Fin 1)
    ∃ W : (Fin 1 → Bool) → (Fin 1 → Bool) → ℝ,
    (∀ i j, 0 ≤ W i j) ∧
    (∀ i j, ¬ i ≤ j → W i j = 0) ∧
    (∀ i, E (W i) ≤ 1) ∧ (∀ j, E (fun i => W i j) ≤ 1) ∧
    (∀ f : (Fin 1 → Bool) → ℝ, Antitone f →
      E f * E m + C * E (fun i => f i * b i) ≤
        E (fun i => f i * m i) + C * E f * E b +
        E (fun i => E (fun j => W i j * ((f i - f j) * m j)))) ∧
    (∀ f : (Fin 1 → Bool) → ℝ, Antitone f →
      E f * E b + E (fun i => E (fun j => W i j * ((f i - f j) * b i))) ≤
        E (fun i => f i * b i)) := by
  intro E
  have hle01 : p1_0 ≤ p1_1 := fun _ => by simp [p1_0, p1_1]
  have hne01 : p1_0 ≠ p1_1 := by
    intro h; have := congrFun h 0; simp [p1_0, p1_1] at this
  have hb01 : b p1_1 ≤ b p1_0 := hba hle01
  have hm01 : m p1_1 ≤ m p1_0 := hma hle01
  let w : ℝ := if b p1_0 = 0 then 0 else (b p1_0 - b p1_1) / b p1_0
  have hw0 : 0 ≤ w := by
    dsimp only [w]
    split_ifs with h
    · exact le_rfl
    · exact div_nonneg (by linarith) (hb p1_0)
  have hw1 : w ≤ 1 := by
    dsimp only [w]
    split_ifs with h
    · norm_num
    · have hp : 0 < b p1_0 := lt_of_le_of_ne (hb p1_0) (Ne.symm h)
      rw [div_le_one hp]
      linarith [hb p1_1]
  have hwb : w * b p1_0 = b p1_0 - b p1_1 := by
    dsimp only [w]
    split_ifs with h
    · have hb1z : b p1_1 = 0 := le_antisymm (h ▸ hb01) (hb p1_1)
      rw [h, hb1z]; ring
    · exact div_mul_cancel₀ _ h
  let W : (Fin 1 → Bool) → (Fin 1 → Bool) → ℝ := fun i j => if i = p1_0 ∧ j = p1_1 then w else 0
  refine ⟨W, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; dsimp only [W]; split_ifs <;> linarith
  · intro i j h; dsimp only [W]; split_ifs with hij
    · exact False.elim (h (by rw [hij.1, hij.2]; exact hle01))
    · rfl
  · intro i
    dsimp only [E]
    rw [sum_fin1]
    simp only [Fintype.card_fin, pow_one, W, hne01, and_false, and_true, ↓reduceIte]
    split_ifs <;> linarith
  · intro j
    dsimp only [E]
    rw [sum_fin1]
    simp only [Fintype.card_fin, pow_one, W, hne01.symm, false_and, true_and, ↓reduceIte]
    split_ifs <;> linarith
  · intro f hf
    have hf01 : f p1_1 ≤ f p1_0 := hf hle01
    dsimp only [E]
    simp only [sum_fin1, Fintype.card_fin, pow_one, W, hne01, hne01.symm,
      and_false, and_true, ↓reduceIte, zero_mul, zero_add]
    have hkey : C * (b p1_0 - b p1_1) ≤ (m p1_0 - m p1_1) + w * m p1_1 := by
      by_cases h0 : b p1_0 = 0
      · have hb1z : b p1_1 = 0 := le_antisymm (h0 ▸ hb01) (hb p1_1)
        have hm1 : 0 ≤ m p1_1 := (mul_nonneg hC (hb p1_1)).trans (hbm p1_1)
        rw [h0, hb1z]
        nlinarith
      · have hp : 0 < b p1_0 := lt_of_le_of_ne (hb p1_0) (Ne.symm h0)
        have h1 : b p1_0 * (w * m p1_1) = (b p1_0 - b p1_1) * m p1_1 := by
          calc b p1_0 * (w * m p1_1) = (w * b p1_0) * m p1_1 := by ring
            _ = (b p1_0 - b p1_1) * m p1_1 := by rw [hwb]
        nlinarith [hbm p1_0, hb p1_1]
    nlinarith
  · intro f hf
    have hf01 : f p1_1 ≤ f p1_0 := hf hle01
    dsimp only [E]
    simp only [sum_fin1, Fintype.card_fin, pow_one, W, hne01, hne01.symm,
      and_false, and_true, ↓reduceIte, zero_mul, zero_add]
    nlinarith [hwb]

private def q0 : Fin 2 → Bool := fun _ => false
private def q1 : Fin 2 → Bool := fun i => if i = 0 then false else true
private def q2 : Fin 2 → Bool := fun i => if i = 0 then true else false
private def q3 : Fin 2 → Bool := fun _ => true

private lemma sum_fin2 (g : (Fin 2 → Bool) → ℝ) :
    (∑ x : Fin 2 → Bool, g x) = g q0 + g q1 + g q2 + g q3 := by
  have huniv : (univ : Finset (Fin 2 → Bool)) = {q0, q1, q2, q3} := by
    ext x
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    cases h0 : x 0 <;> cases h1 : x 1
    · left; funext i; fin_cases i <;> simp [q0, h0, h1]
    · right; left; funext i; fin_cases i <;> simp [q1, h0, h1]
    · right; right; left; funext i; fin_cases i <;> simp [q2, h0, h1]
    · right; right; right; funext i; fin_cases i <;> simp [q3, h0, h1]
  have h01 : q0 ≠ q1 := fun h => by have := congrFun h 1; simp [q0, q1] at this
  have h02 : q0 ≠ q2 := fun h => by have := congrFun h 0; simp [q0, q2] at this
  have h03 : q0 ≠ q3 := fun h => by have := congrFun h 0; simp [q0, q3] at this
  have h12 : q1 ≠ q2 := fun h => by have := congrFun h 0; simp [q1, q2] at this
  have h13 : q1 ≠ q3 := fun h => by have := congrFun h 0; simp [q1, q3] at this
  have h23 : q2 ≠ q3 := fun h => by have := congrFun h 1; simp [q2, q3] at this
  rw [huniv]
  simp only [sum_insert, mem_insert, mem_singleton, h01, h02, h03, h12, h13, h23,
    or_self, not_false_eq_true, sum_singleton]
  ring

private lemma solve_fin2 (b m : (Fin 2 → Bool) → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hb : ∀ i, 0 ≤ b i) (hbm : ∀ i, C * b i ≤ m i)
    (hba : Antitone b) (hma : Antitone m) :
    let E := fun f : (Fin 2 → Bool) → ℝ => (∑ x, f x) / (2 : ℝ) ^ Fintype.card (Fin 2)
    ∃ W : (Fin 2 → Bool) → (Fin 2 → Bool) → ℝ,
    (∀ i j, 0 ≤ W i j) ∧
    (∀ i j, ¬ i ≤ j → W i j = 0) ∧
    (∀ i, E (W i) ≤ 1) ∧ (∀ j, E (fun i => W i j) ≤ 1) ∧
    (∀ f : (Fin 2 → Bool) → ℝ, Antitone f →
      E f * E m + C * E (fun i => f i * b i) ≤
        E (fun i => f i * m i) + C * E f * E b +
        E (fun i => E (fun j => W i j * ((f i - f j) * m j)))) ∧
    (∀ f : (Fin 2 → Bool) → ℝ, Antitone f →
      E f * E b + E (fun i => E (fun j => W i j * ((f i - f j) * b i))) ≤
        E (fun i => f i * b i)) := by
  intro E
  have hle01 : q0 ≤ q1 := fun i => by fin_cases i <;> simp [q0, q1]
  have hle02 : q0 ≤ q2 := fun i => by fin_cases i <;> simp [q0, q2]
  have hle13 : q1 ≤ q3 := fun i => by fin_cases i <;> simp [q1, q3]
  have hle23 : q2 ≤ q3 := fun i => by fin_cases i <;> simp [q2, q3]
  have h01 : q0 ≠ q1 := fun h => by have := congrFun h 1; simp [q0, q1] at this
  have h02 : q0 ≠ q2 := fun h => by have := congrFun h 0; simp [q0, q2] at this
  have h03 : q0 ≠ q3 := fun h => by have := congrFun h 0; simp [q0, q3] at this
  have h12 : q1 ≠ q2 := fun h => by have := congrFun h 0; simp [q1, q2] at this
  have h13 : q1 ≠ q3 := fun h => by have := congrFun h 0; simp [q1, q3] at this
  have h23 : q2 ≠ q3 := fun h => by have := congrFun h 1; simp [q2, q3] at this
  obtain ⟨w01, w02, w13, w23, hw01, hw02, hw13, hw23, hrow, hcol, hU1, hU2, hU3, hU4,
          hL1, hL2, hL3, hL4⟩ :=
    exists_weights_2d hC (hb q3) (hba hle13) (hba hle01) (hba hle23) (hba hle02)
      (hbm q0) (hbm q1) (hbm q2) (hbm q3) (hma hle13) (hma hle23) (hma hle01) (hma hle02)
  let W : (Fin 2 → Bool) → (Fin 2 → Bool) → ℝ := fun i j =>
    if i = q0 ∧ j = q1 then w01
    else if i = q0 ∧ j = q2 then w02
    else if i = q1 ∧ j = q3 then w13
    else if i = q2 ∧ j = q3 then w23
    else 0
  have hW01 : W q0 q1 = w01 := by simp [W]
  have hW02 : W q0 q2 = w02 := by simp [W, h12.symm]
  have hW13 : W q1 q3 = w13 := by simp [W, h01.symm]
  have hW23 : W q2 q3 = w23 := by simp [W, h02.symm, h12.symm]
  have hW_other :
      W q0 q0 = 0 ∧ W q0 q3 = 0 ∧
      W q1 q0 = 0 ∧ W q1 q1 = 0 ∧ W q1 q2 = 0 ∧
      W q2 q0 = 0 ∧ W q2 q1 = 0 ∧ W q2 q2 = 0 ∧
      W q3 q0 = 0 ∧ W q3 q1 = 0 ∧ W q3 q2 = 0 ∧ W q3 q3 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [W, h01, h02, h03, h12, h13, h23,
            h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  refine ⟨W, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; dsimp only [W]; split_ifs <;> linarith
  · intro i j h; dsimp only [W]; split_ifs with h1 h2 h3 h4
    · exact False.elim (h (by rw [h1.1, h1.2]; exact hle01))
    · exact False.elim (h (by rw [h2.1, h2.2]; exact hle02))
    · exact False.elim (h (by rw [h3.1, h3.2]; exact hle13))
    · exact False.elim (h (by rw [h4.1, h4.2]; exact hle23))
    · rfl
  · intro i
    have hi : i = q0 ∨ i = q1 ∨ i = q2 ∨ i = q3 := by
      cases ha : i 0 <;> cases hb' : i 1
      · left; funext k; fin_cases k <;> simp [q0, ha, hb']
      · right; left; funext k; fin_cases k <;> simp [q1, ha, hb']
      · right; right; left; funext k; fin_cases k <;> simp [q2, ha, hb']
      · right; right; right; funext k; fin_cases k <;> simp [q3, ha, hb']
    dsimp only [E]
    rw [sum_fin2]
    simp only [Fintype.card_fin]
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp only [hW01, hW02, hW13, hW23, hW_other] <;> norm_num <;> linarith
  · intro j
    have hj : j = q0 ∨ j = q1 ∨ j = q2 ∨ j = q3 := by
      cases ha : j 0 <;> cases hb' : j 1
      · left; funext k; fin_cases k <;> simp [q0, ha, hb']
      · right; left; funext k; fin_cases k <;> simp [q1, ha, hb']
      · right; right; left; funext k; fin_cases k <;> simp [q2, ha, hb']
      · right; right; right; funext k; fin_cases k <;> simp [q3, ha, hb']
    dsimp only [E]
    rw [sum_fin2]
    simp only [Fintype.card_fin]
    rcases hj with rfl | rfl | rfl | rfl <;>
      simp only [hW01, hW02, hW13, hW23, hW_other] <;> norm_num <;> linarith
  · intro f hf
    have hf01 : f q1 ≤ f q0 := hf hle01
    have hf02 : f q2 ≤ f q0 := hf hle02
    have hf13 : f q3 ≤ f q1 := hf hle13
    have hf23 : f q3 ≤ f q2 := hf hle23
    dsimp only [E]
    simp only [sum_fin2, Fintype.card_fin, hW01, hW02, hW13, hW23, hW_other,
      zero_mul, add_zero, zero_add]
    rcases le_total (f q1) (f q2) with hf12 | hf21
    · have hid :
        16 * (((f q0 * m q0 + f q1 * m q1 + f q2 * m q2 + f q3 * m q3) / (2 : ℝ) ^ 2 +
          C * ((f q0 + f q1 + f q2 + f q3) / (2 : ℝ) ^ 2) * ((b q0 + b q1 + b q2 + b q3) / (2 : ℝ) ^ 2) +
          ((w01 * ((f q0 - f q1) * m q1) + w02 * ((f q0 - f q2) * m q2)) / (2 : ℝ) ^ 2 +
            w13 * ((f q1 - f q3) * m q3) / (2 : ℝ) ^ 2 +
            w23 * ((f q2 - f q3) * m q3) / (2 : ℝ) ^ 2) / (2 : ℝ) ^ 2) -
          (((f q0 + f q1 + f q2 + f q3) / (2 : ℝ) ^ 2) * ((m q0 + m q1 + m q2 + m q3) / (2 : ℝ) ^ 2) +
            C * ((f q0 * b q0 + f q1 * b q1 + f q2 * b q2 + f q3 * b q3) / (2 : ℝ) ^ 2))) =
        (f q0 - f q2) * (m q1 * w01 + m q2 * w02 - (C * (3 * b q0 - b q1 - b q2 - b q3) - (3 * m q0 - m q1 - m q2 - m q3))) +
        (f q2 - f q1) * (m q1 * w01 + m q3 * w23 - (C * (2 * (b q0 - b q1 + b q2 - b q3)) - 2 * (m q0 - m q1 + m q2 - m q3))) +
        (f q1 - f q3) * (m q3 * w13 + m q3 * w23 - (C * (b q0 + b q1 + b q2 - 3 * b q3) - (m q0 + m q1 + m q2 - 3 * m q3))) := by
        ring
      have hnn : 0 ≤ (f q0 - f q2) * (m q1 * w01 + m q2 * w02 - (C * (3 * b q0 - b q1 - b q2 - b q3) - (3 * m q0 - m q1 - m q2 - m q3))) +
        (f q2 - f q1) * (m q1 * w01 + m q3 * w23 - (C * (2 * (b q0 - b q1 + b q2 - b q3)) - 2 * (m q0 - m q1 + m q2 - m q3))) +
        (f q1 - f q3) * (m q3 * w13 + m q3 * w23 - (C * (b q0 + b q1 + b q2 - 3 * b q3) - (m q0 + m q1 + m q2 - 3 * m q3))) :=
        add_nonneg (add_nonneg
          (mul_nonneg (sub_nonneg.mpr hf02) (sub_nonneg.mpr hL1))
          (mul_nonneg (sub_nonneg.mpr hf12) (sub_nonneg.mpr hL3)))
          (mul_nonneg (sub_nonneg.mpr hf13) (sub_nonneg.mpr hL4))
      linarith
    · have hid :
        16 * (((f q0 * m q0 + f q1 * m q1 + f q2 * m q2 + f q3 * m q3) / (2 : ℝ) ^ 2 +
          C * ((f q0 + f q1 + f q2 + f q3) / (2 : ℝ) ^ 2) * ((b q0 + b q1 + b q2 + b q3) / (2 : ℝ) ^ 2) +
          ((w01 * ((f q0 - f q1) * m q1) + w02 * ((f q0 - f q2) * m q2)) / (2 : ℝ) ^ 2 +
            w13 * ((f q1 - f q3) * m q3) / (2 : ℝ) ^ 2 +
            w23 * ((f q2 - f q3) * m q3) / (2 : ℝ) ^ 2) / (2 : ℝ) ^ 2) -
          (((f q0 + f q1 + f q2 + f q3) / (2 : ℝ) ^ 2) * ((m q0 + m q1 + m q2 + m q3) / (2 : ℝ) ^ 2) +
            C * ((f q0 * b q0 + f q1 * b q1 + f q2 * b q2 + f q3 * b q3) / (2 : ℝ) ^ 2))) =
        (f q0 - f q1) * (m q1 * w01 + m q2 * w02 - (C * (3 * b q0 - b q1 - b q2 - b q3) - (3 * m q0 - m q1 - m q2 - m q3))) +
        (f q1 - f q2) * (m q2 * w02 + m q3 * w13 - (C * (2 * (b q0 + b q1 - b q2 - b q3)) - 2 * (m q0 + m q1 - m q2 - m q3))) +
        (f q2 - f q3) * (m q3 * w13 + m q3 * w23 - (C * (b q0 + b q1 + b q2 - 3 * b q3) - (m q0 + m q1 + m q2 - 3 * m q3))) := by
        ring
      have hnn : 0 ≤ (f q0 - f q1) * (m q1 * w01 + m q2 * w02 - (C * (3 * b q0 - b q1 - b q2 - b q3) - (3 * m q0 - m q1 - m q2 - m q3))) +
        (f q1 - f q2) * (m q2 * w02 + m q3 * w13 - (C * (2 * (b q0 + b q1 - b q2 - b q3)) - 2 * (m q0 + m q1 - m q2 - m q3))) +
        (f q2 - f q3) * (m q3 * w13 + m q3 * w23 - (C * (b q0 + b q1 + b q2 - 3 * b q3) - (m q0 + m q1 + m q2 - 3 * m q3))) :=
        add_nonneg (add_nonneg
          (mul_nonneg (sub_nonneg.mpr hf01) (sub_nonneg.mpr hL1))
          (mul_nonneg (sub_nonneg.mpr hf21) (sub_nonneg.mpr hL2)))
          (mul_nonneg (sub_nonneg.mpr hf23) (sub_nonneg.mpr hL4))
      linarith
  · intro f hf
    have hf01 : f q1 ≤ f q0 := hf hle01
    have hf02 : f q2 ≤ f q0 := hf hle02
    have hf13 : f q3 ≤ f q1 := hf hle13
    have hf23 : f q3 ≤ f q2 := hf hle23
    dsimp only [E]
    simp only [sum_fin2, Fintype.card_fin, hW01, hW02, hW13, hW23, hW_other,
      zero_mul, add_zero, zero_add]
    rcases le_total (f q1) (f q2) with hf12 | hf21
    · have hid :
        16 * ((f q0 * b q0 + f q1 * b q1 + f q2 * b q2 + f q3 * b q3) / (2 : ℝ) ^ 2 -
          (((f q0 + f q1 + f q2 + f q3) / (2 : ℝ) ^ 2) * ((b q0 + b q1 + b q2 + b q3) / (2 : ℝ) ^ 2) +
            ((w01 * ((f q0 - f q1) * b q0) + w02 * ((f q0 - f q2) * b q0)) / (2 : ℝ) ^ 2 +
              w13 * ((f q1 - f q3) * b q1) / (2 : ℝ) ^ 2 +
              w23 * ((f q2 - f q3) * b q2) / (2 : ℝ) ^ 2) / (2 : ℝ) ^ 2)) =
        (f q0 - f q2) * (3 * b q0 - b q1 - b q2 - b q3 - b q0 * (w01 + w02)) +
        (f q2 - f q1) * (2 * (b q0 - b q1 + b q2 - b q3) - (b q0 * w01 + b q2 * w23)) +
        (f q1 - f q3) * (b q0 + b q1 + b q2 - 3 * b q3 - (b q1 * w13 + b q2 * w23)) := by
        ring
      have hnn : 0 ≤ (f q0 - f q2) * (3 * b q0 - b q1 - b q2 - b q3 - b q0 * (w01 + w02)) +
        (f q2 - f q1) * (2 * (b q0 - b q1 + b q2 - b q3) - (b q0 * w01 + b q2 * w23)) +
        (f q1 - f q3) * (b q0 + b q1 + b q2 - 3 * b q3 - (b q1 * w13 + b q2 * w23)) :=
        add_nonneg (add_nonneg
          (mul_nonneg (sub_nonneg.mpr hf02) (sub_nonneg.mpr hU1))
          (mul_nonneg (sub_nonneg.mpr hf12) (sub_nonneg.mpr hU3)))
          (mul_nonneg (sub_nonneg.mpr hf13) (sub_nonneg.mpr hU4))
      linarith
    · have hid :
        16 * ((f q0 * b q0 + f q1 * b q1 + f q2 * b q2 + f q3 * b q3) / (2 : ℝ) ^ 2 -
          (((f q0 + f q1 + f q2 + f q3) / (2 : ℝ) ^ 2) * ((b q0 + b q1 + b q2 + b q3) / (2 : ℝ) ^ 2) +
            ((w01 * ((f q0 - f q1) * b q0) + w02 * ((f q0 - f q2) * b q0)) / (2 : ℝ) ^ 2 +
              w13 * ((f q1 - f q3) * b q1) / (2 : ℝ) ^ 2 +
              w23 * ((f q2 - f q3) * b q2) / (2 : ℝ) ^ 2) / (2 : ℝ) ^ 2)) =
        (f q0 - f q1) * (3 * b q0 - b q1 - b q2 - b q3 - b q0 * (w01 + w02)) +
        (f q1 - f q2) * (2 * (b q0 + b q1 - b q2 - b q3) - (b q0 * w02 + b q1 * w13)) +
        (f q2 - f q3) * (b q0 + b q1 + b q2 - 3 * b q3 - (b q1 * w13 + b q2 * w23)) := by
        ring
      have hnn : 0 ≤ (f q0 - f q1) * (3 * b q0 - b q1 - b q2 - b q3 - b q0 * (w01 + w02)) +
        (f q1 - f q2) * (2 * (b q0 + b q1 - b q2 - b q3) - (b q0 * w02 + b q1 * w13)) +
        (f q2 - f q3) * (b q0 + b q1 + b q2 - 3 * b q3 - (b q1 * w13 + b q2 * w23)) :=
        add_nonneg (add_nonneg
          (mul_nonneg (sub_nonneg.mpr hf01) (sub_nonneg.mpr hU1))
          (mul_nonneg (sub_nonneg.mpr hf21) (sub_nonneg.mpr hU2)))
          (mul_nonneg (sub_nonneg.mpr hf23) (sub_nonneg.mpr hU4))
      linarith

private lemma transport_equiv {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (b m : (ι → Bool) → ℝ) (C : ℝ)
    (hsol :
      let E' := fun f : (κ → Bool) → ℝ => (∑ x, f x) / (2 : ℝ) ^ Fintype.card κ
      let φ : (κ → Bool) ≃ (ι → Bool) := Equiv.arrowCongr e.symm (Equiv.refl Bool)
      ∃ W' : (κ → Bool) → (κ → Bool) → ℝ,
      (∀ i j, 0 ≤ W' i j) ∧
      (∀ i j, ¬ i ≤ j → W' i j = 0) ∧
      (∀ i, E' (W' i) ≤ 1) ∧ (∀ j, E' (fun i => W' i j) ≤ 1) ∧
      (∀ f : (κ → Bool) → ℝ, Antitone f →
        E' f * E' (m ∘ φ) + C * E' (fun i => f i * (b ∘ φ) i) ≤
          E' (fun i => f i * (m ∘ φ) i) + C * E' f * E' (b ∘ φ) +
          E' (fun i => E' (fun j => W' i j * ((f i - f j) * (m ∘ φ) j)))) ∧
      (∀ f : (κ → Bool) → ℝ, Antitone f →
        E' f * E' (b ∘ φ) + E' (fun i => E' (fun j => W' i j * ((f i - f j) * (b ∘ φ) i))) ≤
          E' (fun i => f i * (b ∘ φ) i))) :
    let E := fun f : (ι → Bool) → ℝ => (∑ x, f x) / (2 : ℝ) ^ Fintype.card ι
    ∃ W : (ι → Bool) → (ι → Bool) → ℝ,
    (∀ i j, 0 ≤ W i j) ∧
    (∀ i j, ¬ i ≤ j → W i j = 0) ∧
    (∀ i, E (W i) ≤ 1) ∧ (∀ j, E (fun i => W i j) ≤ 1) ∧
    (∀ f : (ι → Bool) → ℝ, Antitone f →
      E f * E m + C * E (fun i => f i * b i) ≤
        E (fun i => f i * m i) + C * E f * E b +
        E (fun i => E (fun j => W i j * ((f i - f j) * m j)))) ∧
    (∀ f : (ι → Bool) → ℝ, Antitone f →
      E f * E b + E (fun i => E (fun j => W i j * ((f i - f j) * b i))) ≤
        E (fun i => f i * b i)) := by
  intro E
  let E' := fun f : (κ → Bool) → ℝ => (∑ x, f x) / (2 : ℝ) ^ Fintype.card κ
  let φ : (κ → Bool) ≃ (ι → Bool) := Equiv.arrowCongr e.symm (Equiv.refl Bool)
  have hcard : Fintype.card ι = Fintype.card κ := Fintype.card_congr e
  have hE : ∀ g : (ι → Bool) → ℝ, E g = E' (g ∘ φ) := fun g => by
    dsimp only [E, E']
    rw [hcard, ← Equiv.sum_comp φ g]
    rfl
  have hle_iff : ∀ x y : ι → Bool, x ≤ y ↔ φ.symm x ≤ φ.symm y := fun x y => by
    constructor
    · intro h k
      exact h (e.symm k)
    · intro h i
      simpa [φ] using h (e i)
  obtain ⟨W', hWnn, hWsupp, hWrow, hWcol, hWineq1, hWineq2⟩ := hsol
  let W : (ι → Bool) → (ι → Bool) → ℝ := fun i j => W' (φ.symm i) (φ.symm j)
  refine ⟨W, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; exact hWnn _ _
  · intro i j h
    exact hWsupp _ _ (fun h' => h ((hle_iff i j).mpr h'))
  · intro i
    rw [hE]
    have hEq : (W i ∘ φ) = W' (φ.symm i) := by
      funext y; simp [W]
    rw [hEq]
    exact hWrow (φ.symm i)
  · intro j
    rw [hE]
    have hEq : ((fun i => W i j) ∘ φ) = (fun x => W' x (φ.symm j)) := by
      funext x; simp [W]
    rw [hEq]
    exact hWcol (φ.symm j)
  · intro f hf
    have hfa : Antitone (f ∘ φ) := by
      intro x y hxy
      apply hf
      intro i
      exact hxy (e i)
    have h1 := hWineq1 (f ∘ φ) hfa
    rw [hE f, hE m, hE b, hE (fun i => f i * b i), hE (fun i => f i * m i),
        hE (fun i => E (fun j => W i j * ((f i - f j) * m j)))]
    have hnest : ((fun i => E (fun j => W i j * ((f i - f j) * m j))) ∘ φ) =
        (fun x => E' (fun y => W' x y * (((f ∘ φ) x - (f ∘ φ) y) * (m ∘ φ) y))) := by
      funext x
      dsimp only [Function.comp]
      rw [hE]
      congr 1
      funext y
      simp [W]
    rw [hnest]
    exact h1
  · intro f hf
    have hfa : Antitone (f ∘ φ) := by
      intro x y hxy
      apply hf
      intro i
      exact hxy (e i)
    have h2 := hWineq2 (f ∘ φ) hfa
    rw [hE f, hE b, hE (fun i => f i * b i),
        hE (fun i => E (fun j => W i j * ((f i - f j) * b i)))]
    have hnest : ((fun i => E (fun j => W i j * ((f i - f j) * b i))) ∘ φ) =
        (fun x => E' (fun y => W' x y * (((f ∘ φ) x - (f ∘ φ) y) * (b ∘ φ) x))) := by
      funext x
      dsimp only [Function.comp]
      rw [hE]
      congr 1
      funext y
      simp [W]
    rw [hnest]
    exact h2

end OMA_Proof_2107_09838

theorem OMA.solution : OMA.R_arxiv_2107_09838_R1_H1_R2_H2_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_arxiv_2107_09838_R1_H1_R2_H2_R1_H2_R1_H1_R1.H1
  intro ι _ _ hcard
  dsimp only
  intro b m C hC hb hbm hba hma
  have hc : Fintype.card ι = 0 ∨ Fintype.card ι = 1 ∨ Fintype.card ι = 2 := by omega
  rcases hc with h0 | h1 | h2
  · let e : ι ≃ Fin 0 := Fintype.equivFinOfCardEq h0
    exact OMA_Proof_2107_09838.transport_equiv e b m C
      (OMA_Proof_2107_09838.solve_fin0 _ _ C)
  · let e : ι ≃ Fin 1 := Fintype.equivFinOfCardEq h1
    let φ : (Fin 1 → Bool) ≃ (ι → Bool) := Equiv.arrowCongr e.symm (Equiv.refl Bool)
    have hba' : Antitone (b ∘ φ) := fun x y h => hba fun i => h (e i)
    have hma' : Antitone (m ∘ φ) := fun x y h => hma fun i => h (e i)
    exact OMA_Proof_2107_09838.transport_equiv e b m C
      (OMA_Proof_2107_09838.solve_fin1 (b ∘ φ) (m ∘ φ) C hC (fun x => hb (φ x))
        (fun x => hbm (φ x)) hba' hma')
  · let e : ι ≃ Fin 2 := Fintype.equivFinOfCardEq h2
    let φ : (Fin 2 → Bool) ≃ (ι → Bool) := Equiv.arrowCongr e.symm (Equiv.refl Bool)
    have hba' : Antitone (b ∘ φ) := fun x y h => hba fun i => h (e i)
    have hma' : Antitone (m ∘ φ) := fun x y h => hma fun i => h (e i)
    exact OMA_Proof_2107_09838.transport_equiv e b m C
      (OMA_Proof_2107_09838.solve_fin2 (b ∘ φ) (m ∘ φ) C hC (fun x => hb (φ x))
        (fun x => hbm (φ x)) hba' hma')
