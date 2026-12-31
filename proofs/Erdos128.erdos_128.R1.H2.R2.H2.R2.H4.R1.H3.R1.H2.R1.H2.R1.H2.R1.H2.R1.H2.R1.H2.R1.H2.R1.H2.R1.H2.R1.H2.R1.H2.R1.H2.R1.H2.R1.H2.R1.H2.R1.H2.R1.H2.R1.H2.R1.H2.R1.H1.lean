import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Keep the largest color class in the lower bound for the sum of the color-pair edge counts. -/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k A B C x y z hn hk hAk hBk hCB hBA hsum hx hy hz
  let m := n/3
  let d := k-m
  let s := A-m
  have hs : 0 ≤ s := by dsimp [s,m]; linarith
  have hda : 0 < d-s := by dsimp [d,s]; linarith
  have hd : 0 < d := by linarith
  have hd2 : 0 < 2*d+s := by linarith
  have hmd : 0 ≤ m-2*d := by dsimp [d,m]; linarith
  have hDb : 0 < k-B := sub_pos.mpr hBk
  have hMass : B+C = 2*m-s := by dsimp [s,m]; linarith
  have hDiff : 0 ≤ n-A-k := by linarith
  have hRatio : (2*m-s)/(2*d+s) ≤ C/(k-B) := by
    apply (div_le_div_iff₀ hd2 hDb).mpr
    have hProduct := mul_nonneg (sub_nonneg.mpr hCB) hDiff
    have hDen : 2*d+s = 2*k-(B+C) := by dsimp [d,s,m]; linarith
    rw [hDen, ← hMass]
    nlinarith only [hProduct, hsum,
      show (B-C)*(n-A-k) = (B-C)*(B+C-k) by rw [← hsum]; ring]
  have hBase : (n+3*A)/(2*d) ≤ (2*m-s)*(3*d)/((d-s)*(2*d+s)) := by
    apply (div_le_div_iff₀ (by positivity) (mul_pos hda hd2)).mpr
    have hLinear := mul_nonneg (mul_nonneg hd.le hs) hmd
    have hSquare := mul_nonneg (sq_nonneg s) (show 0 ≤ 2*m+d+s by
      have : 0 ≤ m := by dsimp [m]; positivity
      linarith)
    rw [show n+3*A = 6*m+3*s by dsimp [m,s]; ring]
    nlinarith only [hLinear, hSquare]
  have hSplit :
      (2*m-s)*(3*d)/((d-s)*(2*d+s)) =
      (2*m-s)/(d-s)+(2*m-s)/(2*d+s) := by
    field_simp [hda.ne', hd2.ne']
    ring
  have hLower : (n+3*A)/(2*d) ≤ (B+C)/(k-A)+C/(k-B) := by
    rw [hSplit] at hBase
    rw [show d-s=k-A by dsimp [d,s]; ring] at hBase
    rw [hMass]
    exact hBase.trans (add_le_add le_rfl hRatio)
  have hn2 : 0 < n^2 := by positivity
  have hL : (B+C)/(k-A) < 50*(x+y)/n^2 := by
    apply (div_lt_div_iff₀ (sub_pos.mpr hAk) hn2).mpr
    linarith only [hx,hy, show (B+C)*n^2=B*n^2+C*n^2 by ring,
      show 50*(x+y)*(k-A)=50*(k-A)*x+50*(k-A)*y by ring]
  have hR : C/(k-B) < 50*z/n^2 := by
    apply (div_lt_div_iff₀ hDb hn2).mpr
    simpa only [mul_right_comm] using hz
  have hUpper := hLower.trans_lt (add_lt_add hL hR)
  rw [← add_div, ← mul_add, add_assoc] at hUpper
  have h := (div_lt_div_iff₀ (by positivity) hn2).mp hUpper
  dsimp [d,m] at h
  nlinarith only [h]
