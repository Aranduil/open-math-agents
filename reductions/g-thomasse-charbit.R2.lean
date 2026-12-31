import OMAStatements.S_g_thomasse_charbit

/-!
A split by the size of the digraph. It proves nothing by itself.
-/

namespace OMA.R_g_thomasse_charbit_R2

/-- The conjecture when the number of candidates is at most t ⌊(t+4)/2⌋, where t = ⌊1/(1-α)⌋. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (k : ℕ), 0 < k → ∀ (r : Fin k → (V ≃ Fin (Fintype.card V)))
    (α : ℝ), 3/4 ≤ α → α < 1 →
    Fintype.card V ≤ Int.toNat ⌊1/(1-α)⌋ * ((Int.toNat ⌊1/(1-α)⌋ + 4) / 2) →
    ∃ v : V, ((Finset.univ.filter fun u =>
      α * k < ((Finset.univ.filter fun i => r i u < r i v).card : ℝ)).card : ℝ)
      < (Fintype.card V : ℝ) / (⌊1/(1-α)⌋ : ℤ)

/-- The conjecture when the number of candidates is larger than t ⌊(t+4)/2⌋. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (k : ℕ), 0 < k → ∀ (r : Fin k → (V ≃ Fin (Fintype.card V)))
    (α : ℝ), 3/4 ≤ α → α < 1 →
    ¬ Fintype.card V ≤ Int.toNat ⌊1/(1-α)⌋ * ((Int.toNat ⌊1/(1-α)⌋ + 4) / 2) →
    ∃ v : V, ((Finset.univ.filter fun u =>
      α * k < ((Finset.univ.filter fun i => r i u < r i v).card : ℝ)).card : ℝ)
      < (Fintype.card V : ℝ) / (⌊1/(1-α)⌋ : ℤ)

/-- The two cases give the target. -/
theorem main : H1 → H2 → type_of% @OMA.S_g_thomasse_charbit.main := by
  intro near far V _ _ _ k hk r α ha hu
  by_cases e : Fintype.card V ≤ Int.toNat ⌊1/(1-α)⌋ * ((Int.toNat ⌊1/(1-α)⌋ + 4) / 2)
  · exact near V k hk r α ha hu e
  · exact far V k hk r α ha hu e

end OMA.R_g_thomasse_charbit_R2
