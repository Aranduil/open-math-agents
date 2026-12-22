import OMAReductions.R_oeis_a080149_R1

namespace OMA.R_oeis_a080149_R1_H1_R1

open Polynomial

def H1 : Prop :=
  ∀ fs : Finset ℤ[X], fs = ∅ →
    (∀ f ∈ fs, 1 ≤ f.degree ∧ Irreducible f ∧ 0 < f.leadingCoeff) →
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ f ∈ fs, ¬ (p : ℤ) ∣ f.eval (n : ℤ)) →
    Set.Infinite {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime}

def H2 : Prop :=
  ∀ fs : Finset ℤ[X], fs.Nonempty →
    (∀ f ∈ fs, 1 ≤ f.degree ∧ Irreducible f ∧ 0 < f.leadingCoeff) →
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ f ∈ fs, ¬ (p : ℤ) ∣ f.eval (n : ℤ)) →
    Set.Infinite {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime}

theorem main : H1 → H2 → OMA.R_oeis_a080149_R1.H1 := by
  intro h1 h2 fs hdeg hloc
  by_cases hempty : fs = ∅
  · exact h1 fs hempty hdeg hloc
  · exact h2 fs (Finset.nonempty_iff_ne_empty.mpr hempty) hdeg hloc

end OMA.R_oeis_a080149_R1_H1_R1
