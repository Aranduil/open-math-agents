import OMAReductions.R_oeis_a279040_R1_H2_R1

/-!
Split step `oeis-a279040.R1.H2.R1.H1` at `k = 300000`.
H1 is the finite range `251611 < k ≤ 300000`, checked by kernel computation.
H2 is the remaining range `300000 < k ≤ 2 * 10^18`.
-/

namespace OMA.R_oeis_a279040_R1_H2_R1_H1_R1

/-- The finite range `251611 < k ≤ 300000`. -/
def H1 : Prop :=
  ∀ k ∈ Finset.Ioc (251611 : ℕ) 300000,
    ∃ q ∈ Finset.Icc (2 : ℕ) (Nat.sqrt (k - 1)),
      q.Prime ∧ (2 * k - q).Prime

/-- The remaining range `300000 < k ≤ 2 * 10^18`. -/
def H2 : Prop :=
  ∀ k ∈ Finset.Ioc (300000 : ℕ) 2000000000000000000,
    ∃ q ∈ Finset.Icc (2 : ℕ) (Nat.sqrt (k - 1)),
      q.Prime ∧ (2 * k - q).Prime

theorem main : H1 → H2 → OMA.R_oeis_a279040_R1_H2_R1.H1 := by
  intro h1 h2 k hk
  rw [Finset.mem_Ioc] at hk
  by_cases hle : k ≤ 300000
  · exact h1 k (Finset.mem_Ioc.mpr ⟨hk.1, hle⟩)
  · exact h2 k (Finset.mem_Ioc.mpr ⟨by omega, hk.2⟩)

end OMA.R_oeis_a279040_R1_H2_R1_H1_R1
