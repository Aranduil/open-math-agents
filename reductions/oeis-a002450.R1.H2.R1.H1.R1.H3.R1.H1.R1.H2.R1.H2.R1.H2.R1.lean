import OMAReductions.R_oeis_a002450_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1204.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a002450

def H1 : Prop :=
  ∀ n : ℕ, 602 < n → n ≤ 1204 → n % 2 = 1 → n % 262144 ∈ ([12335, 24603, 24607, 24623, 24859, 24895, 24903, 25135, 25407, 25627, 25631, 25883, 25919, 25927, 26159, 26395, 26687, 26951, 27419, 27679, 27931, 27967, 28207, 28443, 28699, 28719, 40987, 40991] : List ℕ) →
    (0x7573e537d371f5f3fffdb7dffdfdfffde3ebe6eae7ca6fa6fffedbeffefefffedfffdfffdb7dffdf1141185059101958ffffffffffffff7f1f5f37573e537d372c880cac08a08c28df4dc7d7cdd5cf946141644065604504dc7d7cdd5cf94df4dfdfffdfffdb7dfffbffffffffffffffc7d7cdd5cf94df4d9f29be9b8faf9bab371f5f37573e537d282c880cac08a08cfefffedbeffefeff019581141185059185059101958114115cf94df4dc7d7cddfffffffff7fffffffdfffdb7dffdfdff6fa6e3ebe6eae7ca6440656045046141fffefffedbeffefe6eae7ca6fa6e3ebe : ℕ).testBit (([12335, 24603, 24607, 24623, 24859, 24895, 24903, 25135, 25407, 25627, 25631, 25883, 25919, 25927, 26159, 26395, 26687, 26951, 27419, 27679, 27931, 27967, 28207, 28443, 28699, 28719, 40987, 40991] : List ℕ).idxOf (n % 262144) * 64 + n / 262144 % 64) = true →
    ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

def H2 : Prop :=
  ∀ n : ℕ, 1204 < n → n % 2 = 1 → n % 262144 ∈ ([12335, 24603, 24607, 24623, 24859, 24895, 24903, 25135, 25407, 25627, 25631, 25883, 25919, 25927, 26159, 26395, 26687, 26951, 27419, 27679, 27931, 27967, 28207, 28443, 28699, 28719, 40987, 40991] : List ℕ) →
    (0x7573e537d371f5f3fffdb7dffdfdfffde3ebe6eae7ca6fa6fffedbeffefefffedfffdfffdb7dffdf1141185059101958ffffffffffffff7f1f5f37573e537d372c880cac08a08c28df4dc7d7cdd5cf946141644065604504dc7d7cdd5cf94df4dfdfffdfffdb7dfffbffffffffffffffc7d7cdd5cf94df4d9f29be9b8faf9bab371f5f37573e537d282c880cac08a08cfefffedbeffefeff019581141185059185059101958114115cf94df4dc7d7cddfffffffff7fffffffdfffdb7dffdfdff6fa6e3ebe6eae7ca6440656045046141fffefffedbeffefe6eae7ca6fa6e3ebe : ℕ).testBit (([12335, 24603, 24607, 24623, 24859, 24895, 24903, 25135, 25407, 25627, 25631, 25883, 25919, 25927, 26159, 26395, 26687, 26951, 27419, 27679, 27931, 27967, 28207, 28443, 28699, 28719, 40987, 40991] : List ℕ).idxOf (n % 262144) * 64 + n / 262144 % 64) = true →
    ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

theorem main : H1 → H2 → OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1204
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
