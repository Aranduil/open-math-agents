import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R3

-- Reduction Erdos128.erdos_128.R2.H3.R5.H2.R3.H1.R1 of step Erdos128.erdos_128.R2.H3.R5.H2.R3.H1
-- Credit: @adavidzh


namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R3_H1_R1

open Matrix Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R3

/-- First half. -/
def H1 : Prop :=
  ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj], Nonempty V → G.CliqueFree 3 → {i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard=4 →
 (¬∃f:Fin 10→V,∀i j,G.Adj (f i) (f j) ↔ ((#[896,608,336,176,524,266,134,73,37,19]:Array ℕ)[i.val]?.getD 0).testBit j.val=true) →
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤ (Fintype.card V)^2

/-- Second half. -/
def H2 : Prop :=
  ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj], ¬ Nonempty V → G.CliqueFree 3 → {i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard=4 →
 (¬∃f:Fin 10→V,∀i j,G.Adj (f i) (f j) ↔ ((#[896,608,336,176,524,266,134,73,37,19]:Array ℕ)[i.val]?.getD 0).testBit j.val=true) →
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤ (Fintype.card V)^2

theorem main : H1 → H2 →
    OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R3.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 _inst2 G _inst4
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 _inst2 G _inst4 hc
  · exact @h2 V _inst1 _inst2 G _inst4 hc

end OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R3_H1_R1
