import OMAReductions.R_oeis_a085108_R1_H1_R1

/-!
Bisect H1 at d = 150.
-/

namespace OMA.R_oeis_a085108_R1_H1_R1_H1_R1

open Filter Topology
open OMA.S_oeis_a085108

def H1 : Prop :=
  ∀ d j : ℕ, d ≤ 150 → d < 2 →
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      j * N ≤ (j + 1) * 2 *
        ((Finset.range N).filter (fun i => OMA.S_oeis_a085108.fracDigit 2 OMA.S_oeis_a085108.artinConstant i = d)).card

def H2 : Prop :=
  ∀ d j : ℕ, 150 < d → d ≤ 300 → d < 2 →
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      j * N ≤ (j + 1) * 2 *
        ((Finset.range N).filter (fun i => OMA.S_oeis_a085108.fracDigit 2 OMA.S_oeis_a085108.artinConstant i = d)).card

theorem main : H1 → H2 → OMA.R_oeis_a085108_R1_H1_R1.H1 := by
  intro h1 h2 d j hhi
  by_cases h : d ≤ 150
  · exact h1 d j h
  · exact h2 d j (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a085108_R1_H1_R1_H1_R1
