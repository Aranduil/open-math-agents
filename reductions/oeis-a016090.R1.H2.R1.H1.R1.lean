import OMAReductions.R_oeis_a016090_R1_H2_R1

/-!
Bisect H1 at m = 150.
-/

namespace OMA.R_oeis_a016090_R1_H2_R1_H1_R1

open Filter
open OMA.S_oeis_a016090

def H1 : Prop :=
  ∀ m r j : ℕ, m ≤ 150 → 2 ≤ m → ¬ m.Prime → Nat.Coprime m 10 → r < m →
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      j * N ≤ (j + 1) * m * ((Finset.range N).filter (fun n => OMA.S_oeis_a016090.a n % m = r)).card

def H2 : Prop :=
  ∀ m r j : ℕ, 150 < m → m ≤ 300 → 2 ≤ m → ¬ m.Prime → Nat.Coprime m 10 → r < m →
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      j * N ≤ (j + 1) * m * ((Finset.range N).filter (fun n => OMA.S_oeis_a016090.a n % m = r)).card

theorem main : H1 → H2 → OMA.R_oeis_a016090_R1_H2_R1.H1 := by
  intro h1 h2 m r j hhi
  by_cases h : m ≤ 150
  · exact h1 m r j h
  · exact h2 m r j (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a016090_R1_H2_R1_H1_R1
