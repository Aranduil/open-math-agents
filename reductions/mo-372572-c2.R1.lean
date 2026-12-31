import OMAStatements.S_mo_372572_c2

namespace OMA.R_mo_372572_c2_R1

open OMA.S_mo_372572_c2

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 5 → f2 n ≤ f1 n

def H2 : Prop :=
  ∀ n : ℕ, f1 n + f2 n = ((Finset.range n).filter fun i => p (i + 1) ≤ n).card

def H3 : Prop :=
  ∀ n : ℕ, 5 < n →
    f1 n + f2 n = ((Finset.range n).filter fun i => p (i + 1) ≤ n).card →
    f2 n ≤ f1 n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_372572_c2.main := by
  intro h1 h2 h3 n
  by_cases hn : n ≤ 5
  · exact h1 n hn
  · exact h3 n (by omega) (h2 n)

end OMA.R_mo_372572_c2_R1
