import OMAReductions.R_oeis_a285004_R1_H1_R1_H1_R1

namespace OMA.A285004P
open OMA.S_oeis_a285004

lemma per (n N p : ℕ) (hp : p % 2 = 0) (h : s n (N + p) = s n N) :
    ∀ k, N ≤ k → s n (k + p) = s n k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ k hk ih =>
    rw [show k + 1 + p = (k + p) + 1 by omega]
    simp only [s]
    rw [ih, show (k + p) % 2 = k % 2 by omega]

set_option maxHeartbeats 4000000 in
lemma key : ∀ n, n ≤ 300 → s n 22 = s n 10 := by decide +kernel

end OMA.A285004P

theorem OMA.solution : OMA.R_oeis_a285004_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a285004_R1_H1_R1_H1_R1.H2
  intro n _ hn _ _
  exact ⟨10, 12, by norm_num, OMA.A285004P.per n 10 12 rfl (OMA.A285004P.key n (by omega))⟩
