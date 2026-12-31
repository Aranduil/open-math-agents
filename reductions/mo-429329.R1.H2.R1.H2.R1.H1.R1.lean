import OMAReductions.R_mo_429329_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at n = 450.
-/

namespace OMA.R_mo_429329_R1_H2_R1_H2_R1_H1_R1

open OMA.S_mo_429329

def H1 : Prop :=
  ∀ n p : ℕ, 300 < n → n ≤ 450 → 0 < n → p.Prime →
    ∀ ρ : BraidGroup n →* (Matrices n p)ˣ,
      (∀ i : Generator n,
        ↑(ρ (PresentedGroup.of (rels := artinRelators n) i)) = generatorMatrix p i) →
      Function.Injective ρ

def H2 : Prop :=
  ∀ n p : ℕ, 450 < n → n ≤ 600 → 0 < n → p.Prime →
    ∀ ρ : BraidGroup n →* (Matrices n p)ˣ,
      (∀ i : Generator n,
        ↑(ρ (PresentedGroup.of (rels := artinRelators n) i)) = generatorMatrix p i) →
      Function.Injective ρ

theorem main : H1 → H2 → OMA.R_mo_429329_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n p hlo hhi
  by_cases h : n ≤ 450
  · exact h1 n p hlo h
  · exact h2 n p (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_429329_R1_H2_R1_H2_R1_H1_R1
