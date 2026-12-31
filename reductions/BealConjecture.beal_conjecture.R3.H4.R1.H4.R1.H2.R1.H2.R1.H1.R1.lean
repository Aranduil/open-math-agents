import OMAReductions.R_BealConjecture_beal_conjecture_R3_H4_R1_H4_R1_H2_R1_H2_R1

/-!
Bisect H1 band (0, 10] at u = 5.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ u v p r s t : ℕ, 0 < u → u ≤ 5 → 0 < v → u.Coprime v → p.Prime → 7 ≤ p →
    r.Prime → p < r →
    p ∣ u + v → p ∣ s → p ^ (r - 1) ∣ u + v → (u + v) * p = s ^ r →
    p ≤ s → ¬ p ∣ t → 2 * p + 1 ≤ t → t % (2 * p) = 1 → t % 2 = 1 →
    u.Coprime s → v.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    p ^ p * t ^ r < (s ^ (p - 1)) ^ r → t < s ^ (p - 1) →
    (s ^ (p - 1)) ^ r ≤ 2 ^ (p - 1) * p ^ p * t ^ r →
    (u * v * (s * t)) ^ 2 < (s * t) ^ r →
    t ^ r ≡ v ^ (p - 1) [MOD u + v] →
    t ^ r + ((p - 1) / 2) * v ^ (p - 2) * (u + v) ≡
      v ^ (p - 1) [MOD (u + v) * ((u + v) / p)] →
    (∃ z : ZMod (u + v), z ^ 2 = (t : ZMod (u + v))) →
    u % 2 ≠ v % 2 → s % 2 = 1 →
    (u ^ p + v ^ p) / (u + v) ≠ p * t ^ r

def H2 : Prop :=
  ∀ u v p r s t : ℕ, 5 < u → u ≤ 10 → 0 < v → u.Coprime v → p.Prime → 7 ≤ p →
    r.Prime → p < r →
    p ∣ u + v → p ∣ s → p ^ (r - 1) ∣ u + v → (u + v) * p = s ^ r →
    p ≤ s → ¬ p ∣ t → 2 * p + 1 ≤ t → t % (2 * p) = 1 → t % 2 = 1 →
    u.Coprime s → v.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    p ^ p * t ^ r < (s ^ (p - 1)) ^ r → t < s ^ (p - 1) →
    (s ^ (p - 1)) ^ r ≤ 2 ^ (p - 1) * p ^ p * t ^ r →
    (u * v * (s * t)) ^ 2 < (s * t) ^ r →
    t ^ r ≡ v ^ (p - 1) [MOD u + v] →
    t ^ r + ((p - 1) / 2) * v ^ (p - 2) * (u + v) ≡
      v ^ (p - 1) [MOD (u + v) * ((u + v) / p)] →
    (∃ z : ZMod (u + v), z ^ 2 = (t : ZMod (u + v))) →
    u % 2 ≠ v % 2 → s % 2 = 1 →
    (u ^ p + v ^ p) / (u + v) ≠ p * t ^ r

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 u v p r s t hlo hhi
  by_cases h : u ≤ 5
  · exact h1 u v p r s t hlo h
  · exact h2 u v p r s t (Nat.lt_of_not_ge h) hhi

end OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
