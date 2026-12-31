import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H3_R5_H1_R1
import Mathlib
/-! Partition the explicit Petersen extension-anchor roster into small groups,
retaining an actual 26-neighborhood theorem in every child. This is only an
organizing reduction, with no numerical assumptions or unmerged imported proofs.
Credit @damred. -/
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H3_R5_H1_R1_H2_R1
open SimpleGraph
def H1 : Prop :=
 ∀ (W:Type) [Fintype W] [DecidableEq W] (J:SimpleGraph W) [DecidableRel J.Adj],
 J.CliqueFree 3 → {i|(J.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤5 →
 ∀a:Array ℕ, a∈[#[1920,608,336,176,524,266,134,73,37,19,1]] → ∀ e:Fin 11→W, (∀i j, J.Adj (e i) (e j) ↔ ((getElem? a i.val).getD 0).testBit j.val = true) →
 (Set.range J.neighborSet).ncard≤26

def H2 : Prop :=
 ∀ (W:Type) [Fintype W] [DecidableEq W] (J:SimpleGraph W) [DecidableRel J.Adj],
 J.CliqueFree 3 → {i|(J.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤5 →
 ∀a:Array ℕ, a∈[#[1920,1632,336,176,524,266,134,73,37,19,3]] → ∀ e:Fin 11→W, (∀i j, J.Adj (e i) (e j) ↔ ((getElem? a i.val).getD 0).testBit j.val = true) →
 (Set.range J.neighborSet).ncard≤26

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H3_R5_H3_R5_H1_R1.H2 := by
 intro h1 h2 W _ _ J _ tri cap a ma e he
 by_cases m1:a∈([#[1920,608,336,176,524,266,134,73,37,19,1]]:List (Array ℕ))
 · exact h1 W J tri cap a m1 e he
 have mf:a∈([#[1920,1632,336,176,524,266,134,73,37,19,3]]:List (Array ℕ)):=by
  simp only[List.mem_cons,List.not_mem_nil,or_false] at ma m1 ⊢
  tauto
 exact h2 W J tri cap a mf e he
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H3_R5_H1_R1_H2_R1
