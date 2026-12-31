import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @sashaMSU

open Finset in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ d e M n D J hd h
  have point (x : V) :
      4*e*d x + 3*n*d x^2 + 2*d x^3 + (n+1)*d x ≤
        n^2*d x + (4*M+2)*d x^2 := by
    obtain ⟨hl, hm, he⟩ := h x
    have hg : 4*e+1 ≤ 4*d x*(M-d x)+(n-1-d x)*(n-2*d x) := he
    zify [hm, show 1 ≤ n by omega, show d x ≤ n-1 by omega, hl.le] at hg ⊢
    linear_combination (d x : ℤ) * hg
  have hs := sum_le_sum (s := univ) (fun x _ => point x)
  simp only [sum_add_distrib, ← mul_sum, hd] at hs
  unfold D J
  linarith
