import OMAReductions.R_Mersenne_catalans_mersenne_conjecture_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 1216.
-/

namespace OMA.R_Mersenne_catalans_mersenne_conjecture_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 608 < n → n ≤ 1216 → Nat.Prime (Mersenne.catalanMersenne n) →
    (fun x : ZMod (2 ^ Mersenne.catalanMersenne n - 1) => x ^ 2 - 2)^[Mersenne.catalanMersenne n - 2] 4 = 0

def H2 : Prop :=
  ∀ n : ℕ, 1216 < n → Nat.Prime (Mersenne.catalanMersenne n) →
    (fun x : ZMod (2 ^ Mersenne.catalanMersenne n - 1) => x ^ 2 - 2)^[Mersenne.catalanMersenne n - 2] 4 = 0

theorem main : H1 → H2 → OMA.R_Mersenne_catalans_mersenne_conjecture_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1216
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Mersenne_catalans_mersenne_conjecture_R1_H3_R1_H2_R1_H2_R1
