import OMAStatements.S_oeis_a214780

/-!
Split Thomas Ordowski's two conjectures on the Firoozbakht prime-gap exponent y(n)
(OEIS A214780) into the Cramer-type big-O bound and the Cesaro average limit 1.
-/

namespace OMA.R_oeis_a214780_R1

open Filter Topology

def H1 : Prop :=
  OMA.S_oeis_a214780.y =O[atTop] fun n : ℕ => Real.log (OMA.S_oeis_a214780.p n)

def H2 : Prop :=
  Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, OMA.S_oeis_a214780.y n) / (N : ℝ)) atTop (𝓝 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214780.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a214780_R1
