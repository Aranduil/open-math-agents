import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  constructor
  · intro n a t s P Q W d bound
    let c := min bound s
    let z x := (P + a*x - (Q + 3*n*x + t*(s-x)))/2
    change a ≤ 3*n → 4*n+2 ≤ a+t → d ≤ bound → 0 < z d →
      z d ≤ z c ∧ (3*n*d+W < P+6*z d → 3*n*c+W < P+6*z c)
    intro ha hat hd hz
    -- Below the cap, the numerator grows fast enough to absorb division rounding.
    by_cases hds : d ≤ s
    · have hdc : d ≤ c := le_min hd hds
      have hcs : c ≤ s := min_le_right _ _
      let h := c-d
      have hc : c = d+h := by omega
      have hs : s-d = s-c+h := by omega
      have hgap := Nat.mul_le_mul_right h hat
      simp only [Nat.add_mul] at hgap
      have hP : P + a*c = P + a*d + a*h := by rw [hc, Nat.mul_add, Nat.add_assoc]
      have hshift : (Q+3*n*c+t*(s-c)) + t*h = (Q+3*n*d+t*(s-d)) + 3*n*h := by
        have hm : 3*n*c = 3*n*d+3*n*h := by rw [hc, Nat.mul_add]
        have ht : t*(s-d) = t*(s-c)+t*h := by rw [hs, Nat.mul_add]
        omega
      have hn : 4*n*h = 3*n*h+n*h := by ring
      have hnum : 2*z d + n*h + 2*h ≤ P+a*c-(Q+3*n*c+t*(s-c)) := by
        have hz' : 2*z d ≤ P+a*d-(Q+3*n*d+t*(s-d)) := by
          dsimp only [z]
          omega
        have hpos : Q+3*n*d+t*(s-d) ≤ P+a*d := by
          dsimp only [z] at hz
          omega
        omega
      have hstep : 2*z d+n*h ≤ 2*z c := by
        by_cases hh : h = 0
        · have : c = d := by omega
          simp [this, hh]
        · have hround : P+a*c-(Q+3*n*c+t*(s-c)) ≤ 2*z c+1 := by
            dsimp only [z]
            omega
          omega
      have hm : 3*n*c = 3*n*d+3*(n*h) := by rw [hc, Nat.mul_add, Nat.mul_assoc 3 n h]
      omega
    -- Above the cap, the truncated term vanishes and the numerator decreases.
    · have hsc : c = s := min_eq_right (by omega)
      have hplus : d = c+(d-c) := by omega
      have ha' : a*(d-c) ≤ (3*n)*(d-c) := Nat.mul_le_mul_right _ ha
      have hp : a*d = a*c+a*(d-c) := by
        conv_lhs => rw [hplus, Nat.mul_add]
      have hq : 3*n*d = 3*n*c+3*n*(d-c) := by
        conv_lhs => rw [hplus, Nat.mul_add]
      have hs' : t*(s-c) = 0 := by simp [hsc]
      have hdc : 3*n*c ≤ 3*n*d := by omega
      have hzz : z d ≤ z c := by
        dsimp only [z]
        omega
      omega
  · intro n M l m hl hm hn hm' hM
    have hlM : l ≤ M := hl.trans hm
    have hln : l ≤ n-1 := hl.trans hm'
    have h2l : 2*l ≤ n := by omega
    have h1n : 1 ≤ n := by omega
    zify [hm, hlM, hn, h2l, hm', hln, h1n] at *
    have hl' : (l : ℤ) ≤ m := by exact_mod_cast hl
    have hcoef : 0 ≤ 3*(n : ℤ)-2-4*M+2*(m+l) := by omega
    have hprod := mul_nonneg (sub_nonneg.mpr hl') hcoef
    nlinarith only [hprod]
