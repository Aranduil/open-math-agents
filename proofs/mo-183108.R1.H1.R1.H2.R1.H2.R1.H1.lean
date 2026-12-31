import OMAReductions.R_mo_183108_R1_H1_R1_H2_R1_H2_R1

-- Source: https://mathoverflow.net/questions/183108
-- Related numerical search: https://mathoverflow.net/a/247980 (WhatsUp)
-- Credit: @Aranduil

namespace BinomialWindow

/-- Check consecutive central coefficients in a single traversal. The state
starts with the coefficient at n. The recurrence uses exact division. -/
def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, n, c =>
    let p := 2*n*(n-1)+1
    decide (c % p ≠ 2 % p) && scan k (n+1) (2*(2*n+1)*c/(n+1))

/-- The scan certifies the whole half-open interval for arbitrary initial n.
In particular, no primality or residue-class hypothesis is needed. -/
theorem scan_sound (k n : ℕ) (h : scan k n (Nat.centralBinom n) = true) :
    ∀ j : ℕ, n ≤ j → j < n+k →
      ¬ (Nat.choose (2*j) j ≡ 2 [MOD 2*j*(j-1)+1]) := by
  induction k generalizing n with
  | zero =>
    intro j hl hu
    omega
  | succ k ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq,
      ← Nat.succ_mul_centralBinom_succ, Nat.mul_div_cancel_left _ (Nat.succ_pos n)] at h
    intro j hl hu
    rcases eq_or_lt_of_le hl with e | e
    · subst j
      exact h.1
    · exact ih (n+1) h.2 j e (by omega)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem interval (j : ℕ) (hl : 2 ≤ j) (hu : j ≤ 1212) :
    ¬ (Nat.choose (2*j) j ≡ 2 [MOD 2*j*(j-1)+1]) := by
  have h : scan 1211 2 6 = true := by decide +kernel
  exact scan_sound 1211 2 h j hl (by omega)

end BinomialWindow

theorem OMA.solution : OMA.R_mo_183108_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu _ _
  exact BinomialWindow.interval n (by omega) hu
