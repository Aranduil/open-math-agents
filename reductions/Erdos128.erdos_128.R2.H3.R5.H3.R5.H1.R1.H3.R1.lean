import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H3_R5_H1_R1
import Mathlib
/-! Partition the explicit Petersen extension-anchor roster into small groups,
retaining an actual 26-neighborhood theorem in every child. This is only an
organizing reduction, with no numerical assumptions or unmerged imported proofs.
Credit @damred. -/
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H3_R5_H1_R1_H3_R1
open SimpleGraph
def H1 : Prop :=
 ∀ (W:Type) [Fintype W] [DecidableEq W] (J:SimpleGraph W) [DecidableRel J.Adj],
 J.CliqueFree 3 → {i|(J.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤5 →
 ∀a:Array ℕ, a∈[#[896,608,336,176,524,266,134,73,37,19,2048,1024],#[2944,2656,2384,176,524,266,134,73,37,19,2048,1031],#[2944,2656,2384,2224,524,266,134,73,37,19,2048,1039]] → ∀ e:Fin 12→W, (∀i j, J.Adj (e i) (e j) ↔ ((getElem? a i.val).getD 0).testBit j.val = true) →
 (Set.range J.neighborSet).ncard≤26

def H2 : Prop :=
 ∀ (W:Type) [Fintype W] [DecidableEq W] (J:SimpleGraph W) [DecidableRel J.Adj],
 J.CliqueFree 3 → {i|(J.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤5 →
 ∀a:Array ℕ, a∈[#[2944,2656,336,176,2572,266,134,73,37,19,2048,1043],#[3968,3680,1360,2224,524,266,134,73,37,19,7,11],#[3968,3680,3408,2224,524,266,134,73,37,19,7,15]] → ∀ e:Fin 12→W, (∀i j, J.Adj (e i) (e j) ↔ ((getElem? a i.val).getD 0).testBit j.val = true) →
 (Set.range J.neighborSet).ncard≤26

def H3 : Prop :=
 ∀ (W:Type) [Fintype W] [DecidableEq W] (J:SimpleGraph W) [DecidableRel J.Adj],
 J.CliqueFree 3 → {i|(J.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤5 →
 ∀a:Array ℕ, a∈[#[3968,1632,1360,176,2572,266,2182,73,37,19,7,81],#[1920,1632,1360,176,2572,2314,2182,73,37,19,7,112],#[1920,1632,1360,176,2572,2314,2182,73,37,19,2055,1136]] → ∀ e:Fin 12→W, (∀i j, J.Adj (e i) (e j) ↔ ((getElem? a i.val).getD 0).testBit j.val = true) →
 (Set.range J.neighborSet).ncard≤26

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R2_H3_R5_H3_R5_H1_R1.H3 := by
 intro h1 h2 h3 W _ _ J _ tri cap a ma e he
 by_cases m1:a∈([#[896,608,336,176,524,266,134,73,37,19,2048,1024],#[2944,2656,2384,176,524,266,134,73,37,19,2048,1031],#[2944,2656,2384,2224,524,266,134,73,37,19,2048,1039]]:List (Array ℕ))
 · exact h1 W J tri cap a m1 e he
 by_cases m2:a∈([#[2944,2656,336,176,2572,266,134,73,37,19,2048,1043],#[3968,3680,1360,2224,524,266,134,73,37,19,7,11],#[3968,3680,3408,2224,524,266,134,73,37,19,7,15]]:List (Array ℕ))
 · exact h2 W J tri cap a m2 e he
 have mf:a∈([#[3968,1632,1360,176,2572,266,2182,73,37,19,7,81],#[1920,1632,1360,176,2572,2314,2182,73,37,19,7,112],#[1920,1632,1360,176,2572,2314,2182,73,37,19,2055,1136]]:List (Array ℕ)):=by
  simp only[List.mem_cons,List.not_mem_nil,or_false] at ma m1 m2 ⊢
  tauto
 exact h3 W J tri cap a mf e he
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H3_R5_H1_R1_H3_R1
