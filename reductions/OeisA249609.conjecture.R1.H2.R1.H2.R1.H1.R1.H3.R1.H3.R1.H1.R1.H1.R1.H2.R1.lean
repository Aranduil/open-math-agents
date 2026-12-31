import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1

open OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → (2*n) % 693 ∈ ([17, 41, 49, 59, 74, 124, 126, 137, 167, 188, 197, 210, 226, 248, 251, 280, 289, 368,
      373, 386, 398, 428, 441, 474, 479, 502, 520, 521, 536, 554, 571, 586, 595, 599,
      620, 629, 650, 662, 688] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (135545 + 30618000*(2*n))),
      OeisA249609.isEvil ((2 ^ (135545 + 30618000*(2*n))).choose k) = true

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → (2*n) % 693 ∈ ([17, 41, 49, 59, 74, 124, 126, 137, 167, 188, 197, 210, 226, 248, 251, 280, 289, 368,
      373, 386, 398, 428, 441, 474, 479, 502, 520, 521, 536, 554, 571, 586, 595, 599,
      620, 629, 650, 662, 688] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (135545 + 30618000*(2*n))),
      OeisA249609.isEvil ((2 ^ (135545 + 30618000*(2*n))).choose k) = true

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
