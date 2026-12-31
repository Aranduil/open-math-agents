import OMAReductions.R_mse_5135958_R1_H1_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-!
Write k = 605 + 5i. The table stores n - 6k² for the 22 surviving
indices. A zero entry is discarded either by the condition modulo 7
or by a common divisor of (6k-1)(6k+1) and 90!.

For the other entries, coprimality with 7200! rules out all the
forbidden divisors at once. Blocks of 60 keep the recursion shallow.
-/

namespace OMA.TwinBlock1200

private def blocks : ℕ → ℕ
  | 0 => 1
  | j + 1 => blocks j * (60 * j + 1).ascFactorial 60

private lemma blocks_eq (j : ℕ) : blocks j = (60 * j).factorial := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [blocks, ih, Nat.mul_succ 60 j, Nat.factorial_mul_ascFactorial]

private def offsets : List ℕ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  7, 0, 0, 35, 20, 0, 0, 0, 0, 0,
  37, 40, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 25, 0, 0, 0, 0, 35,
  0, 0, 0, 0, 0, 0, 23, 0, 0, 7,
  0, 0, 0, 0, 0, 67, 0, 0, 0, 0,
  0, 0, 0, 40, 0, 0, 0, 20, 0, 0,
  0, 0, 0, 0, 30, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 58, 0,
  0, 125, 0, 0, 35, 0, 0, 0, 137, 0,
  0, 5, 18, 0, 0, 167, 0, 0, 20, 0,
  0, 27, 0, 0, 0, 0, 0, 0, 0, 0]

private def checkRow (k n : ℕ) : Bool :=
  decide (k % 7 = 0 ∨
    Nat.gcd ((6 * k - 1) * (6 * k + 1)) (Nat.factorial 90) ≠ 1 ∨
    (6 * k ^ 2 - 2 * k < n ∧ n < 6 * k ^ 2 + 2 * k ∧
      (n % 5 ≠ 1 ∧ n % 5 ≠ 4) ∧ (n % 7 ≠ 1 ∧ n % 7 ≠ 6) ∧
      Nat.gcd ((6 * n - 1) * (6 * n + 1)) (blocks 120) = 1))

set_option maxRecDepth 10000 in
private lemma checked :
    ∀ i : Fin 120, checkRow (605 + 5 * i.val)
      (6 * (605 + 5 * i.val) ^ 2 + offsets.getD i.val 0) = true := by
  decide +kernel

end OMA.TwinBlock1200

open OMA.TwinBlock1200 in
theorem OMA.solution : OMA.R_mse_5135958_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k hlo hhi h5 h7 hm hp
  let i : Fin 120 := ⟨k / 5 - 121, by omega⟩
  have hk : 605 + 5 * i.val = k := by
    dsimp only [i]
    omega
  have h := checked i
  rw [hk] at h
  simp only [checkRow, decide_eq_true_eq] at h
  rcases h with h | h | ⟨hl, hu, r5, r7, hg⟩
  · exact False.elim (h7 h)
  · have hcop : Nat.Coprime ((6 * k - 1) * (6 * k + 1)) (Nat.factorial 90) :=
      (hm.coprime_factorial_of_lt (by omega)).mul_left (hp.coprime_factorial_of_lt (by omega))
    exact False.elim (h hcop)
  · refine ⟨6 * k ^ 2 + offsets.getD i.val 0, hl, hu, r5, r7, ?_⟩
    intro p hprime _ hle hdiv
    have hfac : p ∣ blocks 120 := by
      rw [blocks_eq]
      exact hprime.dvd_factorial.mpr (by omega)
    have hd := Nat.dvd_gcd hdiv hfac
    rw [hg] at hd
    exact hprime.ne_one (Nat.eq_one_of_dvd_one hd)
