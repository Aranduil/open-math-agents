import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H3_R5
import Mathlib
/-! Split the sharp five-negative Petersen neighbourhood bound into the
no-extension-anchor case and three explicit groups of one-site and two-site extensions.
Each extension is encoded by its full binary adjacency rows. This is a purely
logical organizing split of the structural theorem; all three hypotheses and
the no-anchor case are actual graph bounds, not assumed numerical certificates.
Credit @damred. -/
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H3_R5_H1_R1
open SimpleGraph
def H1 : Prop :=
 ∀ (W:Type) [Fintype W] [DecidableEq W] (J:SimpleGraph W) [DecidableRel J.Adj],
 J.CliqueFree 3 → {i|(J.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤5 →
 (∃e:Fin 10→W, (∀i j, J.Adj (e i) (e j) ↔ ((getElem? (#[896,608,336,176,524,266,134,73,37,19]:Array ℕ) i.val).getD 0).testBit j.val = true)) →
 ¬(∃ a:Array ℕ, a ∈ [#[1920,608,336,176,524,266,134,73,37,19,1],#[1920,1632,336,176,524,266,134,73,37,19,3]] ∧ ∃e:Fin 11→W, (∀i j, J.Adj (e i) (e j) ↔ ((getElem? a i.val).getD 0).testBit j.val = true)) →
 ¬(∃ a:Array ℕ, a ∈ [#[896,608,336,176,524,266,134,73,37,19,2048,1024],#[2944,2656,2384,176,524,266,134,73,37,19,2048,1031],#[2944,2656,2384,2224,524,266,134,73,37,19,2048,1039],#[2944,2656,336,176,2572,266,134,73,37,19,2048,1043],#[3968,3680,1360,2224,524,266,134,73,37,19,7,11],#[3968,3680,3408,2224,524,266,134,73,37,19,7,15],#[3968,1632,1360,176,2572,266,2182,73,37,19,7,81],#[1920,1632,1360,176,2572,2314,2182,73,37,19,7,112],#[1920,1632,1360,176,2572,2314,2182,73,37,19,2055,1136]] ∧ ∃e:Fin 12→W, (∀i j, J.Adj (e i) (e j) ↔ ((getElem? a i.val).getD 0).testBit j.val = true)) →
 ¬(∃ a:Array ℕ, a ∈ [#[3968,1632,1360,176,2572,2314,2182,73,37,19,7,113],#[1920,1632,1360,176,2572,2314,134,2121,37,19,2055,1200],#[1920,1632,1360,176,2572,266,2182,73,2085,19,7,336],#[1920,1632,1360,176,524,266,2182,73,2085,2067,7,832],#[1920,1632,1360,176,524,266,2182,73,2085,2067,2055,1856],#[1920,1632,1360,2224,524,266,2182,73,2085,2067,7,840],#[3968,1632,1360,1200,2572,2314,2182,73,37,19,15,113],#[1920,1632,1360,1200,2572,2314,134,2121,37,19,15,176],#[1920,1632,2384,2224,1548,266,134,73,37,2067,19,524]] ∧ ∃e:Fin 12→W, (∀i j, J.Adj (e i) (e j) ↔ ((getElem? a i.val).getD 0).testBit j.val = true)) →
 (Set.range J.neighborSet).ncard≤26

def H2 : Prop :=
 ∀ (W:Type) [Fintype W] [DecidableEq W] (J:SimpleGraph W) [DecidableRel J.Adj],
 J.CliqueFree 3 → {i|(J.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤5 →
 ∀a:Array ℕ, a∈[#[1920,608,336,176,524,266,134,73,37,19,1],#[1920,1632,336,176,524,266,134,73,37,19,3]] → ∀ e:Fin 11→W, (∀i j, J.Adj (e i) (e j) ↔ ((getElem? a i.val).getD 0).testBit j.val = true) →
 (Set.range J.neighborSet).ncard≤26

def H3 : Prop :=
 ∀ (W:Type) [Fintype W] [DecidableEq W] (J:SimpleGraph W) [DecidableRel J.Adj],
 J.CliqueFree 3 → {i|(J.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤5 →
 ∀a:Array ℕ, a∈[#[896,608,336,176,524,266,134,73,37,19,2048,1024],#[2944,2656,2384,176,524,266,134,73,37,19,2048,1031],#[2944,2656,2384,2224,524,266,134,73,37,19,2048,1039],#[2944,2656,336,176,2572,266,134,73,37,19,2048,1043],#[3968,3680,1360,2224,524,266,134,73,37,19,7,11],#[3968,3680,3408,2224,524,266,134,73,37,19,7,15],#[3968,1632,1360,176,2572,266,2182,73,37,19,7,81],#[1920,1632,1360,176,2572,2314,2182,73,37,19,7,112],#[1920,1632,1360,176,2572,2314,2182,73,37,19,2055,1136]] → ∀ e:Fin 12→W, (∀i j, J.Adj (e i) (e j) ↔ ((getElem? a i.val).getD 0).testBit j.val = true) →
 (Set.range J.neighborSet).ncard≤26

def H4 : Prop :=
 ∀ (W:Type) [Fintype W] [DecidableEq W] (J:SimpleGraph W) [DecidableRel J.Adj],
 J.CliqueFree 3 → {i|(J.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤5 →
 ∀a:Array ℕ, a∈[#[3968,1632,1360,176,2572,2314,2182,73,37,19,7,113],#[1920,1632,1360,176,2572,2314,134,2121,37,19,2055,1200],#[1920,1632,1360,176,2572,266,2182,73,2085,19,7,336],#[1920,1632,1360,176,524,266,2182,73,2085,2067,7,832],#[1920,1632,1360,176,524,266,2182,73,2085,2067,2055,1856],#[1920,1632,1360,2224,524,266,2182,73,2085,2067,7,840],#[3968,1632,1360,1200,2572,2314,2182,73,37,19,15,113],#[1920,1632,1360,1200,2572,2314,134,2121,37,19,15,176],#[1920,1632,2384,2224,1548,266,134,73,37,2067,19,524]] → ∀ e:Fin 12→W, (∀i j, J.Adj (e i) (e j) ↔ ((getElem? a i.val).getD 0).testBit j.val = true) →
 (Set.range J.neighborSet).ncard≤26

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R2_H3_R5_H3_R5.H1 := by
 intro h1 h2 h3 h4 W _ _ J _ tri cap seed
 classical
 by_cases a1:(∃ a:Array ℕ, a ∈ [#[1920,608,336,176,524,266,134,73,37,19,1],#[1920,1632,336,176,524,266,134,73,37,19,3]] ∧ ∃e:Fin 11→W, (∀i j, J.Adj (e i) (e j) ↔ ((getElem? a i.val).getD 0).testBit j.val = true))
 · obtain ⟨a,ma,e,he⟩:=a1
   exact h2 W J tri cap a ma e he
 by_cases a2:(∃ a:Array ℕ, a ∈ [#[896,608,336,176,524,266,134,73,37,19,2048,1024],#[2944,2656,2384,176,524,266,134,73,37,19,2048,1031],#[2944,2656,2384,2224,524,266,134,73,37,19,2048,1039],#[2944,2656,336,176,2572,266,134,73,37,19,2048,1043],#[3968,3680,1360,2224,524,266,134,73,37,19,7,11],#[3968,3680,3408,2224,524,266,134,73,37,19,7,15],#[3968,1632,1360,176,2572,266,2182,73,37,19,7,81],#[1920,1632,1360,176,2572,2314,2182,73,37,19,7,112],#[1920,1632,1360,176,2572,2314,2182,73,37,19,2055,1136]] ∧ ∃e:Fin 12→W, (∀i j, J.Adj (e i) (e j) ↔ ((getElem? a i.val).getD 0).testBit j.val = true))
 · obtain ⟨a,ma,e,he⟩:=a2
   exact h3 W J tri cap a ma e he
 by_cases a3:(∃ a:Array ℕ, a ∈ [#[3968,1632,1360,176,2572,2314,2182,73,37,19,7,113],#[1920,1632,1360,176,2572,2314,134,2121,37,19,2055,1200],#[1920,1632,1360,176,2572,266,2182,73,2085,19,7,336],#[1920,1632,1360,176,524,266,2182,73,2085,2067,7,832],#[1920,1632,1360,176,524,266,2182,73,2085,2067,2055,1856],#[1920,1632,1360,2224,524,266,2182,73,2085,2067,7,840],#[3968,1632,1360,1200,2572,2314,2182,73,37,19,15,113],#[1920,1632,1360,1200,2572,2314,134,2121,37,19,15,176],#[1920,1632,2384,2224,1548,266,134,73,37,2067,19,524]] ∧ ∃e:Fin 12→W, (∀i j, J.Adj (e i) (e j) ↔ ((getElem? a i.val).getD 0).testBit j.val = true))
 · obtain ⟨a,ma,e,he⟩:=a3
   exact h4 W J tri cap a ma e he
 exact h1 W J tri cap seed a1 a2 a3
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H3_R5_H1_R1
