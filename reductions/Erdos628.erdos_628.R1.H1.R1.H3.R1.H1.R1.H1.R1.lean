import OMAReductions.R_Erdos628_erdos_628_R1_H1_R1_H3_R1_H1_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_Erdos628_erdos_628_R1_H1_R1_H3_R1_H1_R1_H1_R1

open SimpleGraph

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 150 → ∀ (G : SimpleGraph (Fin n)),
    G.chromaticNumber = (k : ℕ∞) → G.CliqueFree (k - 1) → ¬ G.CliqueFree (k - 2) →
    (∀ v : Fin n, (G.induce ({v}ᶜ : Set (Fin n))).chromaticNumber < (k : ℕ∞)) →
    6 ≤ k →
    ∃ s : Set (Fin n), (G.induce s).chromaticNumber ≥ (2 : ℕ∞) ∧
      (G.induce sᶜ).chromaticNumber ≥ ((k - 1 : ℕ) : ℕ∞)

def H2 : Prop :=
  ∀ n k : ℕ, 150 < n → n ≤ 300 → ∀ (G : SimpleGraph (Fin n)),
    G.chromaticNumber = (k : ℕ∞) → G.CliqueFree (k - 1) → ¬ G.CliqueFree (k - 2) →
    (∀ v : Fin n, (G.induce ({v}ᶜ : Set (Fin n))).chromaticNumber < (k : ℕ∞)) →
    6 ≤ k →
    ∃ s : Set (Fin n), (G.induce s).chromaticNumber ≥ (2 : ℕ∞) ∧
      (G.induce sᶜ).chromaticNumber ≥ ((k - 1 : ℕ) : ℕ∞)

theorem main : H1 → H2 → OMA.R_Erdos628_erdos_628_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 n k hhi
  by_cases h : n ≤ 150
  · exact h1 n k h
  · exact h2 n k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos628_erdos_628_R1_H1_R1_H3_R1_H1_R1_H1_R1
