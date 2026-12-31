import OMAReductions.R_oeis_a375345_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a375345

private theorem b_mono (n m k : ℕ) (h : m ≤ k) : b n m ≤ b n k := by
  induction k with
  | zero => have : m = 0 := by omega
            subst this; exact le_refl _
  | succ k ih =>
    rcases Nat.lt_or_ge m (k + 1) with h' | h'
    · have := ih (by omega)
      show b n m ≤ b n k + Nat.gcd (b n k) (n - (k + 1))
      omega
    · have : m = k + 1 := by omega
      subst this; exact le_refl _

set_option maxHeartbeats 0 in
private theorem tbl : ∀ i : Fin 600, b (601 + i.val) (600 + i.val) < 3 * (601 + i.val) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a375345_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n m h1 h2 _ h3
  have := tbl ⟨n - 601, by omega⟩
  simp only at this
  rw [show 601 + (n - 601) = n by omega, show 600 + (n - 601) = n - 1 by omega] at this
  exact lt_of_le_of_lt (b_mono n m (n - 1) h3) this
