import FormalConjectures.ErdosProblems.«950»

/-!
Splits the little-o estimate `f n = o(log log n)` across even (`n = 2 * k`) and odd
(`n = 2 * k + 1`) integers.
-/

namespace OMA.R_Erdos950_erdos_950_parts_iii_R2

open Filter Erdos950
open scoped Asymptotics

/-- Little-o estimate along even integers `n = 2 * k`. -/
def H1 : Prop :=
  (fun k : ℕ ↦ f (2 * k)) =o[atTop] (fun k : ℕ ↦ Real.log (Real.log (2 * k : ℕ)))

/-- Little-o estimate along odd integers `n = 2 * k + 1`. -/
def H2 : Prop :=
  (fun k : ℕ ↦ f (2 * k + 1)) =o[atTop] (fun k : ℕ ↦ Real.log (Real.log (2 * k + 1 : ℕ)))

theorem main : H1 → H2 → type_of% @Erdos950.erdos_950.parts.iii := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  rw [Asymptotics.isLittleO_iff] at h1 h2 ⊢
  intro c hc
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (h1 hc)
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (h2 hc)
  refine Filter.eventually_atTop.mpr ⟨2 * max N1 N2 + 2, fun n hn => ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact hN1 k (by omega)
  · exact hN2 k (by omega)

end OMA.R_Erdos950_erdos_950_parts_iii_R2
