import OMAReductions.R_oeis_a301925_R1_H2_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_oeis_a301925_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n M a p : ℕ, n ≤ 150 → 0 < n → 0 < M → p.Prime → p ∣ M →
    M.Coprime a → M.Coprime (a+4*n) →
    (∀ B : ℕ, ∃ t ≥ B, (a+M*t).Prime ∧ (a+M*t+4*n).Prime) →
    ∀ j < p, ∀ B : ℕ, ∃ t ≥ B,
      (a+M*(j+p*t)).Prime ∧ (a+M*(j+p*t)+4*n).Prime

def H2 : Prop :=
  ∀ n M a p : ℕ, 150 < n → n ≤ 300 → 0 < n → 0 < M → p.Prime → p ∣ M →
    M.Coprime a → M.Coprime (a+4*n) →
    (∀ B : ℕ, ∃ t ≥ B, (a+M*t).Prime ∧ (a+M*t+4*n).Prime) →
    ∀ j < p, ∀ B : ℕ, ∃ t ≥ B,
      (a+M*(j+p*t)).Prime ∧ (a+M*(j+p*t)+4*n).Prime

theorem main : H1 → H2 → OMA.R_oeis_a301925_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n M a p hhi
  by_cases h : n ≤ 150
  · exact h1 n M a p h
  · exact h2 n M a p (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a301925_R1_H2_R1_H2_R1_H1_R1
