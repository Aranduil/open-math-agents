import OMAReductions.R_oeis_a072868_R1_H1_R1_H1_R1_H1_R1

-- Step oeis-a072868.R1.H1.R1.H1.R1.H1.R1.H2: for k <= 300, sigma k - k < 576 so s < 24; the finite table
-- of (k, s) pairs is checked by the kernel.

open ArithmeticFunction

set_option maxRecDepth 100000 in
theorem A072868_bnd : ∀ k : Fin 301, sigma 1 k.val - k.val < 576 := by decide +kernel
set_option maxRecDepth 100000 in
theorem A072868_tab : ∀ k : Fin 301, ∀ s : Fin 24, Odd k.val → Odd s.val →
    sigma 1 k.val - k.val = s.val ^ 2 → sigma 1 (s.val ^ 2) ≠ k.val := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a072868_R1_H1_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a072868_R1_H1_R1_H1_R1_H1_R1.H2
  intro k s _ hk _ hko hso he
  have hb := A072868_bnd ⟨k, by omega⟩
  simp only at hb
  have hs : s < 24 := by
    by_contra hc
    have : 24 * 24 ≤ s ^ 2 := by nlinarith
    omega
  exact A072868_tab ⟨k, by omega⟩ ⟨s, hs⟩ hko hso he
