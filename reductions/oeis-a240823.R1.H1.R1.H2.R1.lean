import OMAReductions.R_oeis_a240823_R1_H1_R1
import Mathlib

/-!
# Cross comparisons for the threefold lower envelope

Credit: @Zihanbubu. Source: https://oeis.org/A240823.
Parent #403172 studies the half-scale recurrence coming from #150850.
See also @ckpxgfnksd-max, board plan 3354218 on first failure and
neighboring sums. Here the test uses *one* of two cross comparisons
between the lags and the opposite summands. Either can fail, and
they can both fail at 192 and 384, hence the verified initial segment.
The infinite comparison beyond this segment is open.
-/

namespace OMA.R_oeis_a240823_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (q : ℕ → ℕ) (n : ℕ), 2 < n →
    q n = q (n - q (n-1)) + q (n - q (n-2)) →
    (∀ i < n, 0 < q i) → (∀ i < n, i ≤ 3*q i) →
    3*q n < n →
    n < q (n-1) + q (n-2) ∧
    3*q (n - q (n-2)) < q (n-1) ∧ 3*q (n - q (n-1)) < q (n-2)

def H2 : Prop :=
  ∀ q : ℕ → ℕ, q 0 = 1 → q 1 = 1 → q 2 = 2 →
    (∀ n : ℕ, 2 < n → q n = q (n - q (n-1)) + q (n - q (n-2))) →
    ∀ n : ℕ, 384 < n → n < q (n-1) + q (n-2) →
      q (n-1) ≤ 3*q (n - q (n-2)) ∨ q (n-2) ≤ 3*q (n - q (n-1))

theorem cross : H1 := by
  intro q n hn h pos ih bad
  have u := pos (n-1) (by omega)
  have v := pos (n-2) (by omega)
  have x := ih (n - q (n-1)) (by omega)
  have y := ih (n - q (n-2)) (by omega)
  omega

private theorem posQ (q : ℕ → ℕ) (h0 : q 0 = 1) (h1 : q 1 = 1) (h2 : q 2 = 2)
    (h : ∀ n : ℕ, 2 < n → q n = q (n - q (n-1)) + q (n - q (n-2)))
    (i : ℕ) : 0 < q i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : 2 < i
    · have u := ih (i-1) (by omega)
      have a := ih (i-q (i-1)) (by omega)
      rw [h i hi]
      omega
    · interval_cases i <;> omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem segment (q : ℕ → ℕ) (h0 : q 0 = 1) (h1 : q 1 = 1) (h2 : q 2 = 2)
    (h : ∀ n : ℕ, 2 < n → q n = q (n - q (n-1)) + q (n - q (n-2)))
    (n : ℕ) (hn : n ≤ 384) : n ≤ 3*q n ∧
    ((2 < n ∧ n < q (n-1) + q (n-2) ∧
      3*q (n - q (n-2)) < q (n-1) ∧ 3*q (n - q (n-1)) < q (n-2)) ↔
      n = 192 ∨ n = 384) := by
  let table : Array ℕ := #[1, 1, 2, 3, 3, 4, 5, 5, 6, 6, 6, 8, 8, 8, 10, 9, 10, 11,
    11, 12, 12, 12, 12, 16, 14, 14, 16, 16, 16, 16, 20, 17, 17, 20, 21, 19,
    20, 22, 21, 22, 23, 23, 24, 24, 24, 24, 24, 32, 24, 25, 30, 28, 26, 30,
    30, 28, 32, 30, 32, 32, 32, 32, 40, 33, 31, 38, 35, 33, 39, 40, 37, 38,
    40, 39, 40, 39, 42, 40, 41, 43, 44, 43, 43, 46, 44, 45, 47, 47, 46, 48,
    48, 48, 48, 48, 48, 64, 41, 52, 54, 56, 48, 54, 54, 50, 60, 52, 54, 58,
    60, 53, 60, 60, 52, 62, 66, 55, 62, 68, 62, 58, 72, 58, 61, 78, 57, 71,
    68, 64, 63, 73, 63, 71, 72, 72, 80, 61, 71, 77, 65, 80, 71, 69, 77, 75,
    73, 77, 79, 76, 80, 79, 75, 82, 77, 80, 80, 78, 83, 83, 78, 85, 82, 85,
    84, 84, 88, 83, 87, 88, 87, 86, 90, 88, 87, 92, 90, 91, 92, 92, 94, 92,
    93, 94, 94, 96, 94, 96, 96, 96, 96, 96, 96, 128, 72, 96, 115, 100, 84, 114,
    110, 93, 106, 124, 82, 101, 111, 108, 118, 104, 108, 106, 114, 104, 114, 109, 100, 109,
    120, 112, 108, 118, 106, 105, 130, 110, 114, 115, 112, 107, 120, 114, 122, 121, 120, 114,
    138, 110, 122, 119, 120, 130, 132, 113, 133, 123, 118, 125, 121, 129, 122, 136, 129, 116,
    149, 137, 120, 123, 143, 146, 107, 139, 138, 139, 135, 120, 146, 135, 143, 129, 151, 133,
    135, 136, 148, 148, 136, 144, 143, 152, 129, 139, 151, 140, 148, 136, 151, 159, 125, 147,
    153, 148, 154, 152, 136, 152, 155, 146, 144, 162, 151, 157, 154, 149, 160, 155, 152, 155,
    162, 154, 159, 153, 165, 157, 154, 168, 161, 156, 160, 168, 153, 169, 170, 159, 161, 172,
    161, 168, 161, 172, 171, 161, 171, 172, 167, 172, 172, 168, 175, 170, 171, 173, 174, 175,
    175, 174, 176, 174, 177, 182, 175, 178, 178, 184, 177, 178, 184, 180, 179, 186, 179, 185,
    185, 184, 186, 184, 187, 188, 186, 186, 188, 190, 187, 188, 190, 192, 188, 192, 190, 192,
    192, 192, 192, 192, 192, 256, 135]
  let v : ℕ → ℕ := fun j => table[j]?.getD 0
  have cert : ∀ j : Fin 385, j.val ≤ 3*v j.val ∧
      (2 < j.val → v j.val = v (j.val - v (j.val-1)) + v (j.val - v (j.val-2))) := by
    unfold v table
    decide +kernel
  have good (i : ℕ) (hi : i ≤ 384) : i ≤ 3*v i ∧
      (2 < i → v i = v (i - v (i-1)) + v (i - v (i-2))) := cert ⟨i,by omega⟩
  have eq (i : ℕ) (hi : i ≤ 384) : q i = v i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hbig : 2 < i
      · have a := posQ q h0 h1 h2 h (i-1)
        have c := posQ q h0 h1 h2 h (i-2)
        have ha := ih (i-1) (by omega) (by omega)
        have hc := ih (i-2) (by omega) (by omega)
        rw [h i hbig,ha,hc,ih (i-v (i-1)) (by omega) (by omega),
          ih (i-v (i-2)) (by omega) (by omega)]
        exact ((good i hi).2 hbig).symm
      · interval_cases i
        · exact h0
        · exact h1
        · exact h2
  have casesV : ∀ j : Fin 385,
      ((2 < j.val ∧ j.val < v (j.val-1) + v (j.val-2) ∧
      3*v (j.val - v (j.val-2)) < v (j.val-1) ∧ 3*v (j.val - v (j.val-1)) < v (j.val-2)) ↔
      j.val = 192 ∨ j.val = 384) := by
    unfold v table
    decide +kernel
  constructor
  · rw [eq n hn]
    exact (good n hn).1
  · rw [eq (n-1) (by omega), eq (n-2) (by omega),
        eq (n-v (n-2)) (by omega), eq (n-v (n-1)) (by omega)]
    exact casesV ⟨n,by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a240823_R1_H1_R1.H2 := by
  intro test bound q h0 h1 h2 h n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 384
    · exact (segment q h0 h1 h2 h n hn).1
    by_contra! bad
    have fail := test q n (by omega) (h n (by omega))
      (fun i _ => posQ q h0 h1 h2 h i) ih bad
    have ok := bound q h0 h1 h2 h n (by omega) fail.1
    omega

end OMA.R_oeis_a240823_R1_H1_R1_H2_R1
