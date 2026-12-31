import FormalConjectures.ErdosProblems.«853»

/-!
Splits the divergence `r n / log n → ∞` across even (`n = 2 * k`) and odd (`n = 2 * k + 1`)
cutoffs.
-/

namespace OMA.R_Erdos853_erdos_853_parts_ii_R4

open Filter Erdos853

/-- Divergence along even cutoffs `n = 2 * k`. -/
def H1 : Prop :=
  atTop.Tendsto (fun k : ℕ ↦ r (2 * k) / Real.log (2 * k : ℕ)) atTop

/-- Divergence along odd cutoffs `n = 2 * k + 1`. -/
def H2 : Prop :=
  atTop.Tendsto (fun k : ℕ ↦ r (2 * k + 1) / Real.log (2 * k + 1 : ℕ)) atTop

theorem main : H1 → H2 → type_of% @Erdos853.erdos_853.parts.ii := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  rw [Filter.tendsto_atTop_atTop] at h1 h2 ⊢
  intro b
  obtain ⟨N1, hN1⟩ := h1 b
  obtain ⟨N2, hN2⟩ := h2 b
  refine ⟨2 * max N1 N2 + 2, fun n hn => ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact hN1 k (by omega)
  · exact hN2 k (by omega)

end OMA.R_Erdos853_erdos_853_parts_ii_R4
