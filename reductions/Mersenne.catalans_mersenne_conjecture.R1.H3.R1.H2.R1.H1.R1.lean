import OMAReductions.R_Mersenne_catalans_mersenne_conjecture_R1_H3_R1_H2_R1

/-!
Bisect H1 band (304, 608] at n = 456.
-/

namespace OMA.R_Mersenne_catalans_mersenne_conjecture_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 304 < n → n ≤ 456 → Nat.Prime (Mersenne.catalanMersenne n) →
    (fun x : ZMod (2 ^ Mersenne.catalanMersenne n - 1) => x ^ 2 - 2)^[Mersenne.catalanMersenne n - 2] 4 = 0

def H2 : Prop :=
  ∀ n : ℕ, 456 < n → n ≤ 608 → Nat.Prime (Mersenne.catalanMersenne n) →
    (fun x : ZMod (2 ^ Mersenne.catalanMersenne n - 1) => x ^ 2 - 2)^[Mersenne.catalanMersenne n - 2] 4 = 0

theorem main : H1 → H2 → OMA.R_Mersenne_catalans_mersenne_conjecture_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 456
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_Mersenne_catalans_mersenne_conjecture_R1_H3_R1_H2_R1_H1_R1
