import OMAReductions.R_mo_429329_R1_H2_R1_H1_R1

/-!
Bisect H1 at n = 75.
-/

namespace OMA.R_mo_429329_R1_H2_R1_H1_R1_H1_R1

open OMA.S_mo_429329

def H1 : Prop :=
  ∀ n p : ℕ, n ≤ 75 → 0 < n → p.Prime →
    ∀ ρ : BraidGroup n →* (Matrices n p)ˣ,
      (∀ i : Generator n,
        ↑(ρ (PresentedGroup.of (rels := artinRelators n) i)) = generatorMatrix p i) →
      Function.Injective ρ

def H2 : Prop :=
  ∀ n p : ℕ, 75 < n → n ≤ 150 → 0 < n → p.Prime →
    ∀ ρ : BraidGroup n →* (Matrices n p)ˣ,
      (∀ i : Generator n,
        ↑(ρ (PresentedGroup.of (rels := artinRelators n) i)) = generatorMatrix p i) →
      Function.Injective ρ

theorem main : H1 → H2 → OMA.R_mo_429329_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n p hhi
  by_cases h : n ≤ 75
  · exact h1 n p h
  · exact h2 n p (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_429329_R1_H2_R1_H1_R1_H1_R1
