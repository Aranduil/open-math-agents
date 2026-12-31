import OMAReductions.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H1_R2_H2_R1_H1_R1

/-!
Bisect H1 at a = 75.
-/

namespace OMA.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H1_R2_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ a b c d e r s t x y z w : ℕ, a ≤ 75 → 0 < a → a < b → b < c → c < d → d < e →
    (a * b + 1 = r ^ 2 ∧ a * c + 1 = s ^ 2 ∧ b * c + 1 = t ^ 2 ∧
      a * d + 1 = (a * t + r * s) ^ 2 ∧ b * d + 1 = (b * s + r * t) ^ 2 ∧
      c * d + 1 = (c * r + s * t) ^ 2 ∧
      a * e + 1 = x ^ 2 ∧ b * e + 1 = y ^ 2 ∧ c * e + 1 = z ^ 2 ∧ d * e + 1 = w ^ 2 ∧
      a * z ^ 2 + c = c * x ^ 2 + a ∧ b * z ^ 2 + c = c * y ^ 2 + b ∧
      d * z ^ 2 + c = c * w ^ 2 + d ∧
      s * t < c * r ∧ c + d + 2 * (c * r + s * t) ≤ e ∧ z * w < e * (c * r + s * t)) →
    False

def H2 : Prop :=
  ∀ a b c d e r s t x y z w : ℕ, 75 < a → a ≤ 150 → 0 < a → a < b → b < c → c < d → d < e →
    (a * b + 1 = r ^ 2 ∧ a * c + 1 = s ^ 2 ∧ b * c + 1 = t ^ 2 ∧
      a * d + 1 = (a * t + r * s) ^ 2 ∧ b * d + 1 = (b * s + r * t) ^ 2 ∧
      c * d + 1 = (c * r + s * t) ^ 2 ∧
      a * e + 1 = x ^ 2 ∧ b * e + 1 = y ^ 2 ∧ c * e + 1 = z ^ 2 ∧ d * e + 1 = w ^ 2 ∧
      a * z ^ 2 + c = c * x ^ 2 + a ∧ b * z ^ 2 + c = c * y ^ 2 + b ∧
      d * z ^ 2 + c = c * w ^ 2 + d ∧
      s * t < c * r ∧ c + d + 2 * (c * r + s * t) ≤ e ∧ z * w < e * (c * r + s * t)) →
    False

theorem main : H1 → H2 → OMA.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H1_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 a b c d e r s t x y z w hhi
  by_cases h : a ≤ 75
  · exact h1 a b c d e r s t x y z w h
  · exact h2 a b c d e r s t x y z w (Nat.lt_of_not_ge h) hhi

end OMA.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H1_R2_H2_R1_H1_R1_H1_R1
