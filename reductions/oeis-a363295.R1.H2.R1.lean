import OMAReductions.R_oeis_a363295_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a363295_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n % 4 = 0 →
    ¬ (∃ u ∈ ({60, 840, 924, 1092, 1428, 1596} : Finset ℕ), u ∣ n ∧ Nat.Coprime u (n / u)) →
    ¬ OMA.S_oeis_a363295.IsUnitaryWeird n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 4 = 0 →
    ¬ (∃ u ∈ ({60, 840, 924, 1092, 1428, 1596} : Finset ℕ), u ∣ n ∧ Nat.Coprime u (n / u)) →
    ¬ OMA.S_oeis_a363295.IsUnitaryWeird n

theorem main : H1 → H2 → OMA.R_oeis_a363295_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a363295_R1_H2_R1
