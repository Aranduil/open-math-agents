import OMAReductions.R_OeisA2426_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-
Check the stronger statement for every even n in [304,606]. To avoid evaluating
binomial coefficients separately, carry the summand and the partial sum together.
The factorial identity below proves that each division is exact.
-/

namespace TrinomialInterval

open Nat

private def term (n k : ℕ) := n.choose (2 * k) * (2 * k).choose k

private lemma term_spec {n k : ℕ} (h : 2 * k ≤ n) :
    term n k * k.factorial ^ 2 * (n - 2 * k).factorial = n.factorial := by
  have e := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
  rw [show 2 * k - k = k by omega] at e
  unfold term
  rw [sq, mul_assoc (n.choose _), ← mul_assoc ((2 * k).choose k), e]
  exact Nat.choose_mul_factorial_mul_factorial h

private lemma next_term {n k : ℕ} (h : 2 * (k + 1) ≤ n) :
    term n k * (n - 2 * k) * (n - 2 * k - 1) / (k + 1) ^ 2 = term n (k + 1) := by
  have a := term_spec (by omega : 2 * k ≤ n)
  have b := term_spec h
  rw [Nat.factorial_succ] at b
  have e : (n - 2 * k).factorial =
      (n - 2 * k) * ((n - 2 * k - 1) * (n - 2 * (k + 1)).factorial) := by
    conv => lhs; rw [show n - 2 * k = n - 2 * (k + 1) + 1 + 1 by omega]
    rw [Nat.factorial_succ, Nat.factorial_succ,
      show n - 2 * (k + 1) + 1 = n - 2 * k - 1 by omega,
      show n - 2 * k - 1 + 1 = n - 2 * k by omega]
  rw [e] at a
  have eq : term n k * (n - 2 * k) * (n - 2 * k - 1) = term n (k + 1) * (k + 1) ^ 2 := by
    apply Nat.mul_right_cancel (show 0 < k.factorial ^ 2 * (n - 2 * (k + 1)).factorial by positivity)
    calc
      _ = n.factorial := by rw [← a]; ring
      _ = _ := by rw [← b]; ring
  rw [eq, Nat.mul_div_cancel _ (by positivity)]

private def run (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 =>
    let (t, s) := run n k
    let u := t * (n - 2 * k) * (n - 2 * k - 1) / (k + 1) ^ 2
    (u, s + u)

private lemma run_spec (n k : ℕ) (h : 2 * k ≤ n) :
    run n k = (term n k, ∑ i ∈ Finset.range (k + 1), term n i) := by
  induction k with
  | zero => simp [run, term]
  | succ k ih =>
    rw [run, ih (by omega), Finset.sum_range_succ _ (k + 1)]
    dsimp only
    rw [next_term h]

private theorem check (j : Fin 19) : ∀ i : Fin 8,
    let k := 152 + 8 * j.val + i.val
    (run (2 * k) k).2 % (2 * k) ^ 2 ≠ 1 := by
  fin_cases j <;> decide +kernel

private theorem even_case (n : ℕ) (lo : 303 < n) (hi : n ≤ 606) (he : Even n) :
    ¬ OeisA2426.a n ≡ 1 [MOD n ^ 2] := by
  obtain ⟨s, hs⟩ := he
  let j : Fin 19 := ⟨(s - 152) / 8, by omega⟩
  let i : Fin 8 := ⟨(s - 152) % 8, by omega⟩
  have e : 152 + 8 * j.val + i.val = s := by dsimp [i, j]; omega
  have h := check j i
  dsimp only at h
  rw [e, show 2 * s = n by omega, run_spec n s (by omega)] at h
  intro bad
  unfold Nat.ModEq OeisA2426.a at bad
  rw [show n / 2 = s by omega, Nat.mod_eq_of_lt (by nlinarith : 1 < n ^ 2)] at bad
  exact h bad

end TrinomialInterval

theorem OMA.solution : OMA.R_OeisA2426_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _ he _ _
  exact TrinomialInterval.even_case n lo hi he
