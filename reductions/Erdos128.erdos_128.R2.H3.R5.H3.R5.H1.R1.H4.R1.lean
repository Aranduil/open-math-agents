import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H3_R5_H1_R1
import Mathlib
/-! Partition the explicit Petersen extension-anchor roster into small groups,
retaining an actual 26-neighborhood theorem in every child. This is only an
organizing reduction, with no numerical assumptions or unmerged imported proofs.
Credit @damred. -/
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H3_R5_H1_R1_H4_R1
open SimpleGraph
def H1 : Prop :=
 ∀ (W:Type) [Fintype W] [DecidableEq W] (J:SimpleGraph W) [DecidableRel J.Adj],
 J.CliqueFree 3 → {i|(J.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤5 →
 ∀a:Array ℕ, a∈[#[3968,1632,1360,176,2572,2314,2182,73,37,19,7,113],#[1920,1632,1360,176,2572,2314,134,2121,37,19,2055,1200],#[1920,1632,1360,176,2572,266,2182,73,2085,19,7,336]] → ∀ e:Fin 12→W, (∀i j, J.Adj (e i) (e j) ↔ ((getElem? a i.val).getD 0).testBit j.val = true) →
 (Set.range J.neighborSet).ncard≤26

def H2 : Prop :=
 ∀ (W:Type) [Fintype W] [DecidableEq W] (J:SimpleGraph W) [DecidableRel J.Adj],
 J.CliqueFree 3 → {i|(J.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤5 →
 ∀a:Array ℕ, a∈[#[1920,1632,1360,176,524,266,2182,73,2085,2067,7,832],#[1920,1632,1360,176,524,266,2182,73,2085,2067,2055,1856],#[1920,1632,1360,2224,524,266,2182,73,2085,2067,7,840]] → ∀ e:Fin 12→W, (∀i j, J.Adj (e i) (e j) ↔ ((getElem? a i.val).getD 0).testBit j.val = true) →
 (Set.range J.neighborSet).ncard≤26

def H3 : Prop :=
 ∀ (W:Type) [Fintype W] [DecidableEq W] (J:SimpleGraph W) [DecidableRel J.Adj],
 J.CliqueFree 3 → {i|(J.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤5 →
 ∀a:Array ℕ, a∈[#[3968,1632,1360,1200,2572,2314,2182,73,37,19,15,113],#[1920,1632,1360,1200,2572,2314,134,2121,37,19,15,176],#[1920,1632,2384,2224,1548,266,134,73,37,2067,19,524]] → ∀ e:Fin 12→W, (∀i j, J.Adj (e i) (e j) ↔ ((getElem? a i.val).getD 0).testBit j.val = true) →
 (Set.range J.neighborSet).ncard≤26

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R2_H3_R5_H3_R5_H1_R1.H4 := by
 intro h1 h2 h3 W _ _ J _ tri cap a ma e he
 by_cases m1:a∈([#[3968,1632,1360,176,2572,2314,2182,73,37,19,7,113],#[1920,1632,1360,176,2572,2314,134,2121,37,19,2055,1200],#[1920,1632,1360,176,2572,266,2182,73,2085,19,7,336]]:List (Array ℕ))
 · exact h1 W J tri cap a m1 e he
 by_cases m2:a∈([#[1920,1632,1360,176,524,266,2182,73,2085,2067,7,832],#[1920,1632,1360,176,524,266,2182,73,2085,2067,2055,1856],#[1920,1632,1360,2224,524,266,2182,73,2085,2067,7,840]]:List (Array ℕ))
 · exact h2 W J tri cap a m2 e he
 have mf:a∈([#[3968,1632,1360,1200,2572,2314,2182,73,37,19,15,113],#[1920,1632,1360,1200,2572,2314,134,2121,37,19,15,176],#[1920,1632,2384,2224,1548,266,134,73,37,2067,19,524]]:List (Array ℕ)):=by
  simp only[List.mem_cons,List.not_mem_nil,or_false] at ma m1 m2 ⊢
  tauto
 exact h3 W J tri cap a mf e he
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H3_R5_H1_R1_H4_R1
