import OMAReductions.R_Erdos128_erdos_128_R2_H3_R6
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
/-!
# Sharp sparse halves on the low-independence five-negative Ramsey branch

The three selected hosts are two 17-site forms and one 19-site form. Under
the independent-fibre cap 8/27, all their weighted blow-ups have a half of
unordered energy at most 11/729. The proof certifies actual feasible selectors,
the rational linear prices controlling their edge products, and the conversion
to an ordinary half, allowing arbitrary missing legal edges. More generally
the graph rounding charges arbitrary off-template edges at unit price.

The two remaining hypotheses isolate the structural classification and graphs
outside this subcase. A separately reproducible Schur-complement census supports
the classification: 957 marked models, 504 ordinary isomorphism types and
23 maximal homomorphism types, of which just these three can have fractional
chromatic number at least 27/8. A 54-vertex example has minimum 44 on its
27-sets; sharpness and the census are not asserted as kernel-checked here.
This is a reduction, not all of Erdős #128.
Credit: @damred for the spectral and independent-cap branches and @longvvy
for the original weighted Ramsey subcase. Rounding specializes the merged
R6 parent and @bigdegenenergy's fractional rounding.
-/
namespace OMA.R_Erdos128_erdos_128_R2_H3_R6_H2_R2
open Finset SimpleGraph
/-- The remaining structural classification on the induced Ramsey branch. -/
def H1 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
 G.CliqueFree 3 → {i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤5 →
 (∃e:Fin 13→V,∀i j,G.Adj (e i) (e j) ↔ ((i.val+13-j.val)%13 ∈ ([4,6,7,9]:List ℕ))) →
 (∀I:Finset V,G.IsIndepSet (I:Set V) →27*I.card≤8*Fintype.card V) →
 ∃(k:Fin 3)(f:V→Fin 19),(∀v,(f v).val<(#[19,17,17]:Array ℕ)[k.val]?.getD 0) ∧
 (∀u v,G.Adj u v → ((#[124995849739762471406352433523303173754931348297061576901927595201222693634089539242337878061096627471532752,1443465125477676013351905128431484196811788139002365429701824050199753005697176188618937668215504,935147854724338762654157007532518650261905208711664334856009023080580444297496580806652402344656] : Array ℕ)[k.val]?.getD 0).testBit (19*(f u).val+(f v).val)=true)
/-- Everything outside the induced-Ramsey small-independence, five-negative subcase. -/
def H2 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
 G.CliqueFree 3 → 12 ≤ Fintype.card V →
 73*(Fintype.card V)^2 <800*G.edgeSet.ncard →
 500000*G.edgeSet.ncard <99999*(Fintype.card V)^2 →
 (∀ I : Set V, G.IsIndepSet I → 5*I.ncard < 2*Fintype.card V) →
 (∃v:V,3*(G.neighborSet v).ncard≤Fintype.card V) →
 (5<{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard ∨
 ¬(∃e:Fin 13→V,∀i j,G.Adj (e i) (e j) ↔ ((i.val+13-j.val)%13 ∈ ([4,6,7,9]:List ℕ))) ∨ ∃I:Finset V,G.IsIndepSet (I:Set V) ∧ 8*Fintype.card V<27*I.card) →
 ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2

namespace RamseyFiveEnergy
open Finset SimpleGraph
theorem center {x y a b c d : ℝ} (ha:a≤x) (hb:x≤b) (hc:c≤y) (hd:y≤d) :
 x*y ≤ ((c+d)*x + (a+b)*y - b*c-a*d)/2 := by
 nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc),
   mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hd)]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sharp182 (w:Fin 19→ℝ) (hp:∀i,0≤w i)(mass:(∑i:Fin 19,w i)=1)
 (hpads:∀i:Fin 19,19≤ i.val → w i=0)
 (hcap:∀I:Finset (Fin 19),(∀i∈I,∀j∈I,(124995849739762471406352433523303173754931348297061576901927595201222693634089539242337878061096627471532752 : ℕ).testBit (19*i.val+j.val)=false)→ (∑i∈I,w i)≤8/27):
 ∃x:Fin 19→ℝ,(∀i,0≤x i ∧ x i≤w i) ∧ (∑i:Fin 19,x i)=1/2 ∧
 (∑i:Fin 19,∑j:Fin 19,if (124995849739762471406352433523303173754931348297061576901927595201222693634089539242337878061096627471532752 : ℕ).testBit (19*i.val+j.val) then x i*x j else 0)≤22/729:=by
 have tot19 : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15 + w 16 + w 17 + w 18 = 1 := by simpa [Fin.sum_univ_succ, add_assoc] using mass
 have tot : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15 + w 16 + w 17 + w 18 = 1 := by linarith only [tot19]
 have pull (l:List (Fin 19)) (nd:l.Nodup)
     (ind:∀i∈l,∀j∈l,(124995849739762471406352433523303173754931348297061576901927595201222693634089539242337878061096627471532752 : ℕ).testBit (19*i.val+j.val)=false) :
     (l.map w).sum ≤ 8/27 := by
  rw [← List.sum_toFinset w nd]
  exact hcap l.toFinset (by simpa only [List.mem_toFinset] using ind)
 have h0 : w 0 + w 1 + w 2 + w 3 + w 13 ≤ 8/27 := by
  have t := pull [0,1,2,3,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h1 : w 1 + w 2 + w 3 + w 4 + w 13 ≤ 8/27 := by
  have t := pull [1,2,3,4,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h2 : w 0 + w 2 + w 3 + w 5 + w 13 ≤ 8/27 := by
  have t := pull [0,2,3,5,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h3 : w 2 + w 3 + w 4 + w 5 + w 13 ≤ 8/27 := by
  have t := pull [2,3,4,5,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h4 : w 1 + w 3 + w 4 + w 6 + w 13 ≤ 8/27 := by
  have t := pull [1,3,4,6,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h5 : w 3 + w 4 + w 5 + w 6 + w 13 ≤ 8/27 := by
  have t := pull [3,4,5,6,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h6 : w 2 + w 4 + w 5 + w 7 + w 13 ≤ 8/27 := by
  have t := pull [2,4,5,7,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h7 : w 4 + w 5 + w 6 + w 7 + w 13 ≤ 8/27 := by
  have t := pull [4,5,6,7,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h8 : w 0 + w 3 + w 5 + w 8 + w 13 ≤ 8/27 := by
  have t := pull [0,3,5,8,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h9 : w 5 + w 6 + w 7 + w 8 + w 13 ≤ 8/27 := by
  have t := pull [5,6,7,8,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h10 : w 1 + w 4 + w 6 + w 9 + w 13 ≤ 8/27 := by
  have t := pull [1,4,6,9,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h11 : w 0 + w 2 + w 5 + w 10 + w 13 ≤ 8/27 := by
  have t := pull [0,2,5,10,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h12 : w 0 + w 5 + w 8 + w 10 + w 13 ≤ 8/27 := by
  have t := pull [0,5,8,10,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h13 : w 0 + w 1 + w 3 + w 11 + w 13 ≤ 8/27 := by
  have t := pull [0,1,3,11,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h14 : w 1 + w 3 + w 6 + w 11 + w 13 ≤ 8/27 := by
  have t := pull [1,3,6,11,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h15 : w 0 + w 3 + w 8 + w 11 + w 13 ≤ 8/27 := by
  have t := pull [0,3,8,11,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h16 : w 3 + w 6 + w 8 + w 11 + w 13 ≤ 8/27 := by
  have t := pull [3,6,8,11,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h17 : w 1 + w 6 + w 9 + w 11 + w 13 ≤ 8/27 := by
  have t := pull [1,6,9,11,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h18 : w 6 + w 8 + w 9 + w 11 + w 13 ≤ 8/27 := by
  have t := pull [6,8,9,11,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h19 : w 0 + w 8 + w 10 + w 11 + w 13 ≤ 8/27 := by
  have t := pull [0,8,10,11,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h20 : w 0 + w 1 + w 2 + w 12 + w 13 ≤ 8/27 := by
  have t := pull [0,1,2,12,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h21 : w 1 + w 2 + w 4 + w 12 + w 13 ≤ 8/27 := by
  have t := pull [1,2,4,12,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h22 : w 0 + w 1 + w 11 + w 12 + w 13 ≤ 8/27 := by
  have t := pull [0,1,11,12,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h23 : w 1 + w 4 + w 6 + w 9 + w 14 ≤ 8/27 := by
  have t := pull [1,4,6,9,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h24 : w 1 + w 6 + w 9 + w 11 + w 14 ≤ 8/27 := by
  have t := pull [1,6,9,11,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h25 : w 6 + w 8 + w 9 + w 11 + w 14 ≤ 8/27 := by
  have t := pull [6,8,9,11,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h26 : w 0 + w 2 + w 5 + w 10 + w 15 ≤ 8/27 := by
  have t := pull [0,2,5,10,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h27 : w 0 + w 5 + w 8 + w 10 + w 15 ≤ 8/27 := by
  have t := pull [0,5,8,10,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h28 : w 0 + w 8 + w 10 + w 11 + w 15 ≤ 8/27 := by
  have t := pull [0,8,10,11,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h29 : w 8 + w 9 + w 10 + w 11 + w 14 + w 15 ≤ 8/27 := by
  have t := pull [8,9,10,11,14,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h30 : w 0 + w 1 + w 2 + w 12 + w 16 ≤ 8/27 := by
  have t := pull [0,1,2,12,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h31 : w 1 + w 2 + w 4 + w 12 + w 16 ≤ 8/27 := by
  have t := pull [1,2,4,12,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h32 : w 0 + w 1 + w 11 + w 12 + w 16 ≤ 8/27 := by
  have t := pull [0,1,11,12,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h33 : w 1 + w 4 + w 9 + w 12 + w 14 + w 16 ≤ 8/27 := by
  have t := pull [1,4,9,12,14,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h34 : w 1 + w 9 + w 11 + w 12 + w 14 + w 16 ≤ 8/27 := by
  have t := pull [1,9,11,12,14,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h35 : w 0 + w 2 + w 10 + w 12 + w 15 + w 16 ≤ 8/27 := by
  have t := pull [0,2,10,12,15,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h36 : w 0 + w 10 + w 11 + w 12 + w 15 + w 16 ≤ 8/27 := by
  have t := pull [0,10,11,12,15,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h37 : w 9 + w 10 + w 11 + w 12 + w 14 + w 15 + w 16 ≤ 8/27 := by
  have t := pull [9,10,11,12,14,15,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h38 : w 2 + w 4 + w 5 + w 7 + w 17 ≤ 8/27 := by
  have t := pull [2,4,5,7,17] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h39 : w 4 + w 5 + w 6 + w 7 + w 17 ≤ 8/27 := by
  have t := pull [4,5,6,7,17] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h40 : w 5 + w 6 + w 7 + w 8 + w 17 ≤ 8/27 := by
  have t := pull [5,6,7,8,17] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h41 : w 4 + w 6 + w 7 + w 9 + w 14 + w 17 ≤ 8/27 := by
  have t := pull [4,6,7,9,14,17] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h42 : w 6 + w 7 + w 8 + w 9 + w 14 + w 17 ≤ 8/27 := by
  have t := pull [6,7,8,9,14,17] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h43 : w 2 + w 5 + w 7 + w 10 + w 15 + w 17 ≤ 8/27 := by
  have t := pull [2,5,7,10,15,17] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h44 : w 5 + w 7 + w 8 + w 10 + w 15 + w 17 ≤ 8/27 := by
  have t := pull [5,7,8,10,15,17] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h45 : w 7 + w 8 + w 9 + w 10 + w 14 + w 15 + w 17 ≤ 8/27 := by
  have t := pull [7,8,9,10,14,15,17] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h46 : w 2 + w 4 + w 7 + w 12 + w 16 + w 17 ≤ 8/27 := by
  have t := pull [2,4,7,12,16,17] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h47 : w 4 + w 7 + w 9 + w 12 + w 14 + w 16 + w 17 ≤ 8/27 := by
  have t := pull [4,7,9,12,14,16,17] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h48 : w 2 + w 7 + w 10 + w 12 + w 15 + w 16 + w 17 ≤ 8/27 := by
  have t := pull [2,7,10,12,15,16,17] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h49 : w 7 + w 9 + w 10 + w 12 + w 14 + w 15 + w 16 + w 17 ≤ 8/27 := by
  have t := pull [7,9,10,12,14,15,16,17] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h50 : w 0 + w 1 + w 2 + w 3 + w 18 ≤ 8/27 := by
  have t := pull [0,1,2,3,18] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h51 : w 1 + w 2 + w 3 + w 4 + w 18 ≤ 8/27 := by
  have t := pull [1,2,3,4,18] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h52 : w 0 + w 2 + w 3 + w 5 + w 18 ≤ 8/27 := by
  have t := pull [0,2,3,5,18] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h53 : w 2 + w 3 + w 4 + w 5 + w 18 ≤ 8/27 := by
  have t := pull [2,3,4,5,18] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h54 : w 1 + w 3 + w 4 + w 6 + w 18 ≤ 8/27 := by
  have t := pull [1,3,4,6,18] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h55 : w 3 + w 4 + w 5 + w 6 + w 18 ≤ 8/27 := by
  have t := pull [3,4,5,6,18] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h56 : w 0 + w 3 + w 5 + w 8 + w 18 ≤ 8/27 := by
  have t := pull [0,3,5,8,18] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h57 : w 3 + w 5 + w 6 + w 8 + w 18 ≤ 8/27 := by
  have t := pull [3,5,6,8,18] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h58 : w 0 + w 1 + w 3 + w 11 + w 18 ≤ 8/27 := by
  have t := pull [0,1,3,11,18] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h59 : w 1 + w 3 + w 6 + w 11 + w 18 ≤ 8/27 := by
  have t := pull [1,3,6,11,18] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h60 : w 0 + w 3 + w 8 + w 11 + w 18 ≤ 8/27 := by
  have t := pull [0,3,8,11,18] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h61 : w 3 + w 6 + w 8 + w 11 + w 18 ≤ 8/27 := by
  have t := pull [3,6,8,11,18] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h62 : w 1 + w 4 + w 6 + w 14 + w 18 ≤ 8/27 := by
  have t := pull [1,4,6,14,18] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h63 : w 1 + w 6 + w 11 + w 14 + w 18 ≤ 8/27 := by
  have t := pull [1,6,11,14,18] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h64 : w 6 + w 8 + w 11 + w 14 + w 18 ≤ 8/27 := by
  have t := pull [6,8,11,14,18] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h65 : w 0 + w 2 + w 5 + w 15 + w 18 ≤ 8/27 := by
  have t := pull [0,2,5,15,18] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h66 : w 0 + w 5 + w 8 + w 15 + w 18 ≤ 8/27 := by
  have t := pull [0,5,8,15,18] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h67 : w 0 + w 8 + w 11 + w 15 + w 18 ≤ 8/27 := by
  have t := pull [0,8,11,15,18] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h68 : w 0 + w 1 + w 2 + w 16 + w 18 ≤ 8/27 := by
  have t := pull [0,1,2,16,18] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h69 : w 1 + w 2 + w 4 + w 16 + w 18 ≤ 8/27 := by
  have t := pull [1,2,4,16,18] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h70 : w 0 + w 1 + w 11 + w 16 + w 18 ≤ 8/27 := by
  have t := pull [0,1,11,16,18] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h71 : w 2 + w 4 + w 5 + w 17 + w 18 ≤ 8/27 := by
  have t := pull [2,4,5,17,18] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h72 : w 4 + w 5 + w 6 + w 17 + w 18 ≤ 8/27 := by
  have t := pull [4,5,6,17,18] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h73 : w 5 + w 6 + w 8 + w 17 + w 18 ≤ 8/27 := by
  have t := pull [5,6,8,17,18] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have r0 : (-1)*(w 0) + (-1)*(w 1) + (-1)*(w 2) + (-1)*(w 3) + (-1)*(w 4) + (-1)*(w 5) + (-1)*(w 6) + (-1)*(w 13) + (-1)*(w 18) ≤ (-5/9:ℝ) := by linarith only [tot, h65, h69, h46, h40, h16, h61, h60, h19, h44, h29, h34, h47, h49, h22]
 have r1 : (-1)*(w 0) + (-1)*(w 1) + (-1)*(w 2) + (-1)*(w 3) + (-1)*(w 4) + (-1)*(w 5) + (-1)*(w 13) + (-1)*(w 18) ≤ (-13/27:ℝ) := by linarith only [tot, h21, h69, h48, h39, h40, h42, h18, h25, h16, h61, h64, h59, h29, h49, h36]
 have r2 : (-1)*(w 0) + (-1)*(w 2) ≤ (-4/27:ℝ) := by linarith only [tot, h69, h3, h53, h71, h10, h55, h9, h16, h59, h63, h66, h19, h44, h33, h49, h58, h22]
 have r3 : (-1)*(w 0) ≤ (-2/27:ℝ) := by linarith only [tot, h1, h21, h69, h53, h9, h73, h18, h16, h61, h14, h63, h44, h34, h49, h37]
 have r4 : ((-1/18:ℝ))*(w 0) + ((-2/27:ℝ))*(w 1) + ((-7/54:ℝ))*(w 2) + ((-4/27:ℝ))*(w 3) + ((-2/27:ℝ))*(w 4) + ((-2/27:ℝ))*(w 5) + ((-1/9:ℝ))*(w 13) + ((-1/9:ℝ))*(w 18) ≤ (-32/729:ℝ) := by linarith only [tot, h38, h46, h10, h62, h5, h55, h72, h9, h42, h18, h27, h44, h34, h47, h37, h36]
 have r5 : (-1)*(w 1) ≤ (-2/27:ℝ) := by linarith only [tot, h2, h35, h53, h6, h48, h55, h72, h41, h18, h64, h15, h19, h67, h47, h49]
 have r6 : (-1)*(w 2) ≤ (-2/27:ℝ) := by linarith only [tot, h54, h10, h62, h55, h9, h73, h12, h66, h15, h44, h47, h49, h37, h13, h22, h70]
 have r7 : (-1)*(w 3) ≤ (-1/27:ℝ) := by linarith only [tot, h11, h65, h21, h31, h6, h10, h39, h73, h25, h64, h19, h28, h45, h49, h22, h70]
 have r8 : (-1)*(w 4) ≤ (-2/27:ℝ) := by linarith only [tot, h0, h50, h20, h2, h48, h57, h64, h17, h56, h44, h34, h49, h70]
 have r9 : (-1)*(w 5) ≤ (-2/27:ℝ) := by linarith only [tot, h50, h20, h35, h51, h69, h46, h10, h62, h41, h16, h19, h67, h49]
 have r10 : (-1)*(w 13) ≤ (-1/27:ℝ) := by linarith only [tot, h50, h35, h53, h46, h54, h39, h42, h59, h27, h60, h29, h34, h49]
 have r11 : (-1)*(w 18) ≤ (-1/27:ℝ) := by linarith only [tot, h30, h3, h48, h5, h41, h40, h45, h29, h13, h32]
 have r12 : w 18 ≤ (1/27:ℝ) := by linarith only [tot, h68, h52, h21, h3, h53, h71, h10, h62, h7, h9, h18, h16, h59, h66, h60, h19, h49]
 have r13 : w 13 ≤ (1/27:ℝ) := by linarith only [tot, h20, h2, h65, h1, h69, h6, h5, h72, h16, h64, h17, h56, h66, h19, h49, h70]
 have r14 : w 5 ≤ (2/27:ℝ) := by linarith only [tot, h65, h6, h43, h55, h7, h72, h73, h8, h12, h27, h34]
 have r15 : w 4 ≤ (2/27:ℝ) := by linarith only [tot, h1, h51, h21, h69, h53, h10, h5, h7, h72, h41, h63, h27, h19, h28, h67, h47, h49]
 have r16 : w 3 ≤ (1/27:ℝ) := by linarith only [tot, h35, h1, h51, h3, h41, h61, h59, h24, h8, h60, h44, h47, h49]
 have r17 : w 2 ≤ (2/27:ℝ) := by linarith only [tot, h50, h20, h11, h26, h65, h69, h3, h6, h71, h46, h48, h18, h25, h63, h45]
 have r18 : w 1 ≤ (2/27:ℝ) := by linarith only [tot, h20, h68, h1, h43, h10, h23, h62, h9, h73, h59, h24, h44, h29, h33, h49, h13]
 have r19 : w 0 ≤ (2/27:ℝ) := by linarith only [tot, h50, h11, h65, h35, h55, h41, h8, h56, h66, h28, h49, h22, h70]
 have r20 : w 0 + w 2 ≤ (4/27:ℝ) := by linarith only [tot, h0, h30, h2, h11, h26, h65, h21, h69, h46, h41, h42, h61, h24, h60, h49, h36]
 have r21 : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 13 + w 18 ≤ (13/27:ℝ) := by linarith only [tot, h20, h52, h65, h51, h3, h10, h7, h72, h9, h63, h8, h12, h47, h49, h13, h70]
 have r22 : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 13 + w 18 ≤ (5/9:ℝ) := by linarith only [tot, h50, h30, h52, h11, h65, h71, h4, h55, h7, h64, h17, h12, h47]
 have lw0 : (2/27:ℝ) ≤ w 0 := by linarith only [r3]
 have up0 : w 0 ≤ (2/27:ℝ) := by linarith only [r19]
 have lw1 : (2/27:ℝ) ≤ w 1 := by linarith only [r5]
 have up1 : w 1 ≤ (2/27:ℝ) := by linarith only [r18]
 have lw2 : (2/27:ℝ) ≤ w 2 := by linarith only [r6]
 have up2 : w 2 ≤ (2/27:ℝ) := by linarith only [r17]
 have lw3 : (1/27:ℝ) ≤ w 3 := by linarith only [r7]
 have up3 : w 3 ≤ (1/27:ℝ) := by linarith only [r16]
 have lw4 : (2/27:ℝ) ≤ w 4 := by linarith only [r8]
 have up4 : w 4 ≤ (2/27:ℝ) := by linarith only [r15]
 have lw5 : (2/27:ℝ) ≤ w 5 := by linarith only [r9]
 have up5 : w 5 ≤ (2/27:ℝ) := by linarith only [r14]
 have lw13 : (1/27:ℝ) ≤ w 13 := by linarith only [r10]
 have up13 : w 13 ≤ (1/27:ℝ) := by linarith only [r13]
 have lw18 : (1/27:ℝ) ≤ w 18 := by linarith only [r11]
 have up18 : w 18 ≤ (1/27:ℝ) := by linarith only [r12]
 have ls : (13/27:ℝ) ≤ w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 13 + w 18 := by linarith only [r1]
 have us : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 13 + w 18 ≤ (13/27:ℝ) := by linarith only [r21]
 have lt : (4/27:ℝ) ≤ w 0 + w 2 := by linarith only [r2]
 have ut : w 0 + w 2 ≤ (4/27:ℝ) := by linarith only [r20]
 have lm : (5/9:ℝ) ≤ w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 13 + w 18 := by linarith only [r0]
 have um : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 13 + w 18 ≤ (5/9:ℝ) := by linarith only [r22]
 let x : Fin 19→ℝ := ![w 0, w 1, w 2, w 3, w 4, w 5, (1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 13 + w 18)), 0, 0, 0, 0, 0, 0, w 13, 0, 0, 0, 0, w 18]
 have b0 : 0 ≤ x 0 ∧ x 0 ≤ w 0 := by
  change 0 ≤ (w 0) ∧ (w 0) ≤ w 0
  constructor <;> linarith only [hp 0, us, lm]
 have b1 : 0 ≤ x 1 ∧ x 1 ≤ w 1 := by
  change 0 ≤ (w 1) ∧ (w 1) ≤ w 1
  constructor <;> linarith only [hp 1, us, lm]
 have b2 : 0 ≤ x 2 ∧ x 2 ≤ w 2 := by
  change 0 ≤ (w 2) ∧ (w 2) ≤ w 2
  constructor <;> linarith only [hp 2, us, lm]
 have b3 : 0 ≤ x 3 ∧ x 3 ≤ w 3 := by
  change 0 ≤ (w 3) ∧ (w 3) ≤ w 3
  constructor <;> linarith only [hp 3, us, lm]
 have b4 : 0 ≤ x 4 ∧ x 4 ≤ w 4 := by
  change 0 ≤ (w 4) ∧ (w 4) ≤ w 4
  constructor <;> linarith only [hp 4, us, lm]
 have b5 : 0 ≤ x 5 ∧ x 5 ≤ w 5 := by
  change 0 ≤ (w 5) ∧ (w 5) ≤ w 5
  constructor <;> linarith only [hp 5, us, lm]
 have b6 : 0 ≤ x 6 ∧ x 6 ≤ w 6 := by
  change 0 ≤ ((1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 13 + w 18))) ∧ ((1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 13 + w 18))) ≤ w 6
  constructor <;> linarith only [hp 6, us, lm]
 have b7 : 0 ≤ x 7 ∧ x 7 ≤ w 7 := by
  change 0 ≤ (0) ∧ (0) ≤ w 7
  constructor <;> linarith only [hp 7, us, lm]
 have b8 : 0 ≤ x 8 ∧ x 8 ≤ w 8 := by
  change 0 ≤ (0) ∧ (0) ≤ w 8
  constructor <;> linarith only [hp 8, us, lm]
 have b9 : 0 ≤ x 9 ∧ x 9 ≤ w 9 := by
  change 0 ≤ (0) ∧ (0) ≤ w 9
  constructor <;> linarith only [hp 9, us, lm]
 have b10 : 0 ≤ x 10 ∧ x 10 ≤ w 10 := by
  change 0 ≤ (0) ∧ (0) ≤ w 10
  constructor <;> linarith only [hp 10, us, lm]
 have b11 : 0 ≤ x 11 ∧ x 11 ≤ w 11 := by
  change 0 ≤ (0) ∧ (0) ≤ w 11
  constructor <;> linarith only [hp 11, us, lm]
 have b12 : 0 ≤ x 12 ∧ x 12 ≤ w 12 := by
  change 0 ≤ (0) ∧ (0) ≤ w 12
  constructor <;> linarith only [hp 12, us, lm]
 have b13 : 0 ≤ x 13 ∧ x 13 ≤ w 13 := by
  change 0 ≤ (w 13) ∧ (w 13) ≤ w 13
  constructor <;> linarith only [hp 13, us, lm]
 have b14 : 0 ≤ x 14 ∧ x 14 ≤ w 14 := by
  change 0 ≤ (0) ∧ (0) ≤ w 14
  constructor <;> linarith only [hp 14, us, lm]
 have b15 : 0 ≤ x 15 ∧ x 15 ≤ w 15 := by
  change 0 ≤ (0) ∧ (0) ≤ w 15
  constructor <;> linarith only [hp 15, us, lm]
 have b16 : 0 ≤ x 16 ∧ x 16 ≤ w 16 := by
  change 0 ≤ (0) ∧ (0) ≤ w 16
  constructor <;> linarith only [hp 16, us, lm]
 have b17 : 0 ≤ x 17 ∧ x 17 ≤ w 17 := by
  change 0 ≤ (0) ∧ (0) ≤ w 17
  constructor <;> linarith only [hp 17, us, lm]
 have b18 : 0 ≤ x 18 ∧ x 18 ≤ w 18 := by
  change 0 ≤ (w 18) ∧ (w 18) ≤ w 18
  constructor <;> linarith only [hp 18, us, lm]
 refine ⟨x, ?_, ?_, ?_⟩
 · intro i; fin_cases i <;> first | exact b0 | exact b1 | exact b2 | exact b3 | exact b4 | exact b5 | exact b6 | exact b7 | exact b8 | exact b9 | exact b10 | exact b11 | exact b12 | exact b13 | exact b14 | exact b15 | exact b16 | exact b17 | exact b18
 · simp [x, Fin.sum_univ_succ] <;> ring
 · let row (i:Fin 19):ℝ:=∑j:Fin 19,if (124995849739762471406352433523303173754931348297061576901927595201222693634089539242337878061096627471532752 : ℕ).testBit (19*i.val+j.val) then x i*x j else 0
   change (∑i:Fin 19,row i)≤22/729
   have er0 : row 0 = (w 0)*(w 4) + (w 0)*((1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 13 + w 18))) := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + (0 + (0 + (0 + ((w 0)*(w 4) + (0 + ((w 0)*((1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 13 + w 18))) + ((w 0)*(0) + (0 + ((w 0)*(0) + (0 + (0 + (0 + (0 + ((w 0)*(0) + (0 + (0 + ((w 0)*(0) + (0 + 0))))))))))))))))))) = _
    ring
   have er1 : row 1 = (w 1)*(w 5) := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + (0 + (0 + (0 + (0 + ((w 1)*(w 5) + (0 + ((w 1)*(0) + ((w 1)*(0) + (0 + ((w 1)*(0) + (0 + (0 + (0 + (0 + ((w 1)*(0) + (0 + ((w 1)*(0) + (0 + 0))))))))))))))))))) = _
    ring
   have er2 : row 2 = (w 2)*((1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 13 + w 18))) := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + (0 + (0 + (0 + (0 + (0 + ((w 2)*((1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 13 + w 18))) + (0 + ((w 2)*(0) + ((w 2)*(0) + (0 + ((w 2)*(0) + (0 + (0 + ((w 2)*(0) + (0 + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er3 : row 3 = 0 := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((w 3)*(0) + (0 + ((w 3)*(0) + ((w 3)*(0) + (0 + ((w 3)*(0) + (0 + ((w 3)*(0) + ((w 3)*(0) + ((w 3)*(0) + ((w 3)*(0) + (0 + 0))))))))))))))))))) = _
    ring
   have er4 : row 4 = (w 4)*(w 0) := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change ((w 4)*(w 0) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((w 4)*(0) + (0 + ((w 4)*(0) + ((w 4)*(0) + (0 + (0 + (0 + ((w 4)*(0) + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er5 : row 5 = (w 5)*(w 1) := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + ((w 5)*(w 1) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((w 5)*(0) + (0 + ((w 5)*(0) + ((w 5)*(0) + (0 + ((w 5)*(0) + (0 + ((w 5)*(0) + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er6 : row 6 = ((1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 13 + w 18)))*(w 0) + ((1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 13 + w 18)))*(w 2) := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (((1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 13 + w 18)))*(w 0) + (0 + (((1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 13 + w 18)))*(w 2) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (((1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 13 + w 18)))*(0) + (0 + (((1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 13 + w 18)))*(0) + (0 + (0 + (((1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 13 + w 18)))*(0) + (((1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 13 + w 18)))*(0) + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er7 : row 7 = 0 := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change ((0)*(w 0) + ((0)*(w 1) + (0 + ((0)*(w 3) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((0)*(0) + (0 + (0 + (0 + (0 + (0 + (0 + ((0)*(w 18) + 0))))))))))))))))))) = _
    ring
   have er8 : row 8 = 0 := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + ((0)*(w 1) + ((0)*(w 2) + (0 + ((0)*(w 4) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((0)*(0) + (0 + (0 + (0 + ((0)*(0) + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er9 : row 9 = 0 := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change ((0)*(w 0) + (0 + ((0)*(w 2) + ((0)*(w 3) + (0 + ((0)*(w 5) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((0)*(w 18) + 0))))))))))))))))))) = _
    ring
   have er10 : row 10 = 0 := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + ((0)*(w 1) + (0 + ((0)*(w 3) + ((0)*(w 4) + (0 + ((0)*((1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 13 + w 18))) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((0)*(w 18) + 0))))))))))))))))))) = _
    ring
   have er11 : row 11 = 0 := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + (0 + ((0)*(w 2) + (0 + ((0)*(w 4) + ((0)*(w 5) + (0 + ((0)*(0) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((0)*(0) + (0 + 0))))))))))))))))))) = _
    ring
   have er12 : row 12 = 0 := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + (0 + (0 + ((0)*(w 3) + (0 + ((0)*(w 5) + ((0)*((1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 13 + w 18))) + (0 + ((0)*(0) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((0)*(w 18) + 0))))))))))))))))))) = _
    ring
   have er13 : row 13 = (w 13)*(w 18) := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((w 13)*(0) + ((w 13)*(0) + ((w 13)*(0) + ((w 13)*(0) + ((w 13)*(w 18) + 0))))))))))))))))))) = _
    ring
   have er14 : row 14 = 0 := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change ((0)*(w 0) + (0 + ((0)*(w 2) + ((0)*(w 3) + (0 + ((0)*(w 5) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((0)*(w 13) + (0 + (0 + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er15 : row 15 = 0 := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + ((0)*(w 1) + (0 + ((0)*(w 3) + ((0)*(w 4) + (0 + ((0)*((1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 13 + w 18))) + (0 + (0 + (0 + (0 + (0 + (0 + ((0)*(w 13) + (0 + (0 + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er16 : row 16 = 0 := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + (0 + (0 + ((0)*(w 3) + (0 + ((0)*(w 5) + ((0)*((1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 13 + w 18))) + (0 + ((0)*(0) + (0 + (0 + (0 + (0 + ((0)*(w 13) + (0 + (0 + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er17 : row 17 = 0 := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change ((0)*(w 0) + ((0)*(w 1) + (0 + ((0)*(w 3) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((0)*(0) + (0 + ((0)*(w 13) + (0 + (0 + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er18 : row 18 = (w 18)*(w 13) := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((w 18)*(0) + (0 + ((w 18)*(0) + ((w 18)*(0) + (0 + ((w 18)*(0) + ((w 18)*(w 13) + (0 + (0 + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have e0 := center lw4 up4 lw0 up0
   have e1 := center lw5 up5 lw1 up1
   have e2 := center lw18 up18 lw13 up13
   have cl : (1/54:ℝ) ≤ (1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 13 + w 18)) := by linarith only [us]
   have cu : (1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 13 + w 18)) ≤ (1/54:ℝ) := by linarith only [ls]
   have ep := center cl cu lt ut
   simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
   change (row 0 + (row 1 + (row 2 + (row 3 + (row 4 + (row 5 + (row 6 + (row 7 + (row 8 + (row 9 + (row 10 + (row 11 + (row 12 + (row 13 + (row 14 + (row 15 + (row 16 + (row 17 + (row 18 + 0))))))))))))))))))) ≤ 22/729
   rw [er0, er1, er2, er3, er4, er5, er6, er7, er8, er9, er10, er11, er12, er13, er14, er15, er16, er17, er18]
   nlinarith only [ep, r4, e0, e1, e2]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sharp857 (w:Fin 19→ℝ) (hp:∀i,0≤w i)(mass:(∑i:Fin 19,w i)=1)
 (hpads:∀i:Fin 19,17≤ i.val → w i=0)
 (hcap:∀I:Finset (Fin 19),(∀i∈I,∀j∈I,(1443465125477676013351905128431484196811788139002365429701824050199753005697176188618937668215504 : ℕ).testBit (19*i.val+j.val)=false)→ (∑i∈I,w i)≤8/27):
 ∃x:Fin 19→ℝ,(∀i,0≤x i ∧ x i≤w i) ∧ (∑i:Fin 19,x i)=1/2 ∧
 (∑i:Fin 19,∑j:Fin 19,if (1443465125477676013351905128431484196811788139002365429701824050199753005697176188618937668215504 : ℕ).testBit (19*i.val+j.val) then x i*x j else 0)≤22/729:=by
 have tot19 : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15 + w 16 + w 17 + w 18 = 1 := by simpa [Fin.sum_univ_succ, add_assoc] using mass
 have tot : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15 + w 16 = 1 := by linarith only [tot19, hpads 17 (by decide), hpads 18 (by decide)]
 have pull (l:List (Fin 19)) (nd:l.Nodup)
     (ind:∀i∈l,∀j∈l,(1443465125477676013351905128431484196811788139002365429701824050199753005697176188618937668215504 : ℕ).testBit (19*i.val+j.val)=false) :
     (l.map w).sum ≤ 8/27 := by
  rw [← List.sum_toFinset w nd]
  exact hcap l.toFinset (by simpa only [List.mem_toFinset] using ind)
 have h0 : w 2 + w 4 + w 5 + w 7 + w 13 ≤ 8/27 := by
  have t := pull [2,4,5,7,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h1 : w 4 + w 5 + w 6 + w 7 + w 13 ≤ 8/27 := by
  have t := pull [4,5,6,7,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h2 : w 5 + w 6 + w 7 + w 8 + w 13 ≤ 8/27 := by
  have t := pull [5,6,7,8,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h3 : w 4 + w 6 + w 7 + w 9 + w 13 ≤ 8/27 := by
  have t := pull [4,6,7,9,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h4 : w 6 + w 7 + w 8 + w 9 + w 13 ≤ 8/27 := by
  have t := pull [6,7,8,9,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h5 : w 2 + w 5 + w 7 + w 10 + w 13 ≤ 8/27 := by
  have t := pull [2,5,7,10,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h6 : w 5 + w 7 + w 8 + w 10 + w 13 ≤ 8/27 := by
  have t := pull [5,7,8,10,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h7 : w 7 + w 8 + w 9 + w 10 + w 13 ≤ 8/27 := by
  have t := pull [7,8,9,10,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h8 : w 6 + w 8 + w 9 + w 11 + w 13 ≤ 8/27 := by
  have t := pull [6,8,9,11,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h9 : w 8 + w 9 + w 10 + w 11 + w 13 ≤ 8/27 := by
  have t := pull [8,9,10,11,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h10 : w 4 + w 7 + w 9 + w 12 + w 13 ≤ 8/27 := by
  have t := pull [4,7,9,12,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h11 : w 2 + w 7 + w 10 + w 12 + w 13 ≤ 8/27 := by
  have t := pull [2,7,10,12,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h12 : w 7 + w 9 + w 10 + w 12 + w 13 ≤ 8/27 := by
  have t := pull [7,9,10,12,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h13 : w 6 + w 7 + w 8 + w 9 + w 14 ≤ 8/27 := by
  have t := pull [6,7,8,9,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h14 : w 0 + w 1 + w 3 + w 11 + w 14 ≤ 8/27 := by
  have t := pull [0,1,3,11,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h15 : w 1 + w 3 + w 6 + w 11 + w 14 ≤ 8/27 := by
  have t := pull [1,3,6,11,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h16 : w 0 + w 3 + w 8 + w 11 + w 14 ≤ 8/27 := by
  have t := pull [0,3,8,11,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h17 : w 3 + w 6 + w 8 + w 11 + w 14 ≤ 8/27 := by
  have t := pull [3,6,8,11,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h18 : w 1 + w 6 + w 9 + w 11 + w 14 ≤ 8/27 := by
  have t := pull [1,6,9,11,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h19 : w 6 + w 8 + w 9 + w 11 + w 14 ≤ 8/27 := by
  have t := pull [6,8,9,11,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h20 : w 0 + w 8 + w 10 + w 11 + w 14 ≤ 8/27 := by
  have t := pull [0,8,10,11,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h21 : w 8 + w 9 + w 10 + w 11 + w 14 ≤ 8/27 := by
  have t := pull [8,9,10,11,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h22 : w 7 + w 9 + w 10 + w 12 + w 14 ≤ 8/27 := by
  have t := pull [7,9,10,12,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h23 : w 0 + w 1 + w 11 + w 12 + w 14 ≤ 8/27 := by
  have t := pull [0,1,11,12,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h24 : w 1 + w 9 + w 11 + w 12 + w 14 ≤ 8/27 := by
  have t := pull [1,9,11,12,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h25 : w 0 + w 10 + w 11 + w 12 + w 14 ≤ 8/27 := by
  have t := pull [0,10,11,12,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h26 : w 9 + w 10 + w 11 + w 12 + w 14 ≤ 8/27 := by
  have t := pull [9,10,11,12,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h27 : w 0 + w 1 + w 2 + w 3 + w 15 ≤ 8/27 := by
  have t := pull [0,1,2,3,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h28 : w 1 + w 2 + w 3 + w 4 + w 15 ≤ 8/27 := by
  have t := pull [1,2,3,4,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h29 : w 0 + w 2 + w 3 + w 5 + w 15 ≤ 8/27 := by
  have t := pull [0,2,3,5,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h30 : w 2 + w 3 + w 4 + w 5 + w 15 ≤ 8/27 := by
  have t := pull [2,3,4,5,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h31 : w 0 + w 3 + w 5 + w 8 + w 15 ≤ 8/27 := by
  have t := pull [0,3,5,8,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h32 : w 0 + w 2 + w 5 + w 10 + w 15 ≤ 8/27 := by
  have t := pull [0,2,5,10,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h33 : w 0 + w 5 + w 8 + w 10 + w 15 ≤ 8/27 := by
  have t := pull [0,5,8,10,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h34 : w 0 + w 1 + w 3 + w 11 + w 15 ≤ 8/27 := by
  have t := pull [0,1,3,11,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h35 : w 0 + w 3 + w 8 + w 11 + w 15 ≤ 8/27 := by
  have t := pull [0,3,8,11,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h36 : w 0 + w 8 + w 10 + w 11 + w 15 ≤ 8/27 := by
  have t := pull [0,8,10,11,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h37 : w 0 + w 1 + w 2 + w 12 + w 15 ≤ 8/27 := by
  have t := pull [0,1,2,12,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h38 : w 1 + w 2 + w 4 + w 12 + w 15 ≤ 8/27 := by
  have t := pull [1,2,4,12,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h39 : w 0 + w 2 + w 10 + w 12 + w 15 ≤ 8/27 := by
  have t := pull [0,2,10,12,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h40 : w 0 + w 1 + w 11 + w 12 + w 15 ≤ 8/27 := by
  have t := pull [0,1,11,12,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h41 : w 0 + w 10 + w 11 + w 12 + w 15 ≤ 8/27 := by
  have t := pull [0,10,11,12,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h42 : w 2 + w 4 + w 5 + w 13 + w 15 ≤ 8/27 := by
  have t := pull [2,4,5,13,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h43 : w 2 + w 5 + w 10 + w 13 + w 15 ≤ 8/27 := by
  have t := pull [2,5,10,13,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h44 : w 5 + w 8 + w 10 + w 13 + w 15 ≤ 8/27 := by
  have t := pull [5,8,10,13,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h45 : w 8 + w 10 + w 11 + w 13 + w 15 ≤ 8/27 := by
  have t := pull [8,10,11,13,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h46 : w 2 + w 4 + w 12 + w 13 + w 15 ≤ 8/27 := by
  have t := pull [2,4,12,13,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h47 : w 2 + w 10 + w 12 + w 13 + w 15 ≤ 8/27 := by
  have t := pull [2,10,12,13,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h48 : w 10 + w 11 + w 12 + w 13 + w 15 ≤ 8/27 := by
  have t := pull [10,11,12,13,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h49 : w 0 + w 1 + w 2 + w 3 + w 16 ≤ 8/27 := by
  have t := pull [0,1,2,3,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h50 : w 1 + w 2 + w 3 + w 4 + w 16 ≤ 8/27 := by
  have t := pull [1,2,3,4,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h51 : w 0 + w 2 + w 3 + w 5 + w 16 ≤ 8/27 := by
  have t := pull [0,2,3,5,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h52 : w 2 + w 3 + w 4 + w 5 + w 16 ≤ 8/27 := by
  have t := pull [2,3,4,5,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h53 : w 1 + w 3 + w 4 + w 6 + w 16 ≤ 8/27 := by
  have t := pull [1,3,4,6,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h54 : w 3 + w 4 + w 5 + w 6 + w 16 ≤ 8/27 := by
  have t := pull [3,4,5,6,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h55 : w 2 + w 4 + w 5 + w 7 + w 16 ≤ 8/27 := by
  have t := pull [2,4,5,7,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h56 : w 4 + w 5 + w 6 + w 7 + w 16 ≤ 8/27 := by
  have t := pull [4,5,6,7,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h57 : w 1 + w 4 + w 6 + w 9 + w 16 ≤ 8/27 := by
  have t := pull [1,4,6,9,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h58 : w 4 + w 6 + w 7 + w 9 + w 16 ≤ 8/27 := by
  have t := pull [4,6,7,9,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h59 : w 0 + w 1 + w 2 + w 12 + w 16 ≤ 8/27 := by
  have t := pull [0,1,2,12,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h60 : w 1 + w 2 + w 4 + w 12 + w 16 ≤ 8/27 := by
  have t := pull [1,2,4,12,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h61 : w 2 + w 4 + w 7 + w 12 + w 16 ≤ 8/27 := by
  have t := pull [2,4,7,12,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h62 : w 1 + w 4 + w 9 + w 12 + w 16 ≤ 8/27 := by
  have t := pull [1,4,9,12,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h63 : w 4 + w 7 + w 9 + w 12 + w 16 ≤ 8/27 := by
  have t := pull [4,7,9,12,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h64 : w 0 + w 1 + w 3 + w 14 + w 16 ≤ 8/27 := by
  have t := pull [0,1,3,14,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h65 : w 1 + w 3 + w 6 + w 14 + w 16 ≤ 8/27 := by
  have t := pull [1,3,6,14,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h66 : w 6 + w 7 + w 9 + w 14 + w 16 ≤ 8/27 := by
  have t := pull [6,7,9,14,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h67 : w 0 + w 1 + w 12 + w 14 + w 16 ≤ 8/27 := by
  have t := pull [0,1,12,14,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h68 : w 1 + w 9 + w 12 + w 14 + w 16 ≤ 8/27 := by
  have t := pull [1,9,12,14,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h69 : w 7 + w 9 + w 12 + w 14 + w 16 ≤ 8/27 := by
  have t := pull [7,9,12,14,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have r0 : (-1)*(w 0) + (-1)*(w 1) + (-1)*(w 2) + (-1)*(w 3) + (-1)*(w 4) + (-1)*(w 5) + (-1)*(w 12) + (-1)*(w 15) + (-1)*(w 16) ≤ (-11/21:ℝ) := by linarith only [tot, h15, h5, h1, h3, h13, h66, h8, h7, h20, h21, h45, h11, h12]
 have r1 : (-1)*(w 0) + (-1)*(w 1) + (-1)*(w 2) + (-1)*(w 3) + (-1)*(w 4) + (-1)*(w 5) + (-1)*(w 15) + (-1)*(w 16) ≤ (-163/351:ℝ) := by linarith only [tot, h53, h17, h1, h6, h4, h13, h19, h23, h67, h11, h63, h12, h25, h48]
 have r2 : (-1)*(w 0) ≤ (-4/81:ℝ) := by linarith only [tot, h35, h28, h53, h30, h55, h5, h2, h66, h21, h24, h68, h22, h47, h48]
 have r3 : ((-23/378:ℝ))*(w 0) + ((-169/2835:ℝ))*(w 1) + ((-19/162:ℝ))*(w 2) + ((-1291/14742:ℝ))*(w 3) + ((-23/378:ℝ))*(w 4) + ((-1102/36855:ℝ))*(w 5) + ((-23/378:ℝ))*(w 15) + ((-23/378:ℝ))*(w 16) ≤ (-308459/9950850:ℝ) := by linarith only [tot, h16, h15, h1, h56, h2, h33, h57, h13, h45, h62, h24, h68, h12, h25, h26, h48]
 have r4 : (-1)*(w 1) ≤ (-7/135:ℝ) := by linarith only [tot, h16, h54, h32, h42, h4, h66, h61, h63, h47, h26, h48]
 have r5 : (-1)*(w 2) ≤ (-7/135:ℝ) := by linarith only [tot, h14, h64, h31, h53, h65, h56, h44, h19, h40, h10, h63, h12, h22, h41]
 have r6 : (-1)*(w 3) + (-1)*(w 5) ≤ (-1/9:ℝ) := by linarith only [tot, h3, h66, h20, h45, h59, h38]
 have r7 : (-1)*(w 3) ≤ (-7/135:ℝ) := by linarith only [tot, h55, h32, h1, h44, h66, h19, h36, h9, h59, h23, h67, h38]
 have r8 : (-1)*(w 4) ≤ (-4/81:ℝ) := by linarith only [tot, h49, h51, h35, h65, h32, h56, h6, h18, h4, h66, h24, h61, h47, h41]
 have r9 : (-1)*(w 5) ≤ (-7/135:ℝ) := by linarith only [tot, h27, h35, h28, h65, h58, h66, h8, h20, h36, h67, h61, h11, h12, h46]
 have r10 : (-1)*(w 15) ≤ (-4/81:ℝ) := by linarith only [tot, h16, h53, h52, h32, h6, h57, h13, h8, h23, h11, h12]
 have r11 : (-1)*(w 16) ≤ (-4/81:ℝ) := by linarith only [tot, h27, h16, h28, h30, h17, h32, h1, h6, h19, h23, h62, h12, h39]
 have r12 : w 16 ≤ (4/63:ℝ) := by linarith only [tot, h64, h51, h54, h55, h57, h66, h45, h59, h69]
 have r13 : w 15 ≤ (4/63:ℝ) := by linarith only [tot, h34, h35, h30, h44, h66, h38, h41, h46]
 have r14 : w 5 ≤ (4/63:ℝ) := by linarith only [tot, h29, h51, h54, h0, h43, h56, h2, h33, h6, h24]
 have r15 : w 4 ≤ (4/63:ℝ) := by linarith only [tot, h28, h53, h30, h1, h58, h20, h62, h10, h46]
 have r16 : w 3 ≤ (4/63:ℝ) := by linarith only [tot, h27, h34, h64, h31, h28, h52, h54, h17, h12]
 have r17 : w 3 + w 5 ≤ (10/81:ℝ) := by linarith only [tot, h51, h31, h30, h54, h15, h6, h24, h12]
 have r18 : w 2 ≤ (4/63:ℝ) := by linarith only [tot, h49, h29, h28, h52, h0, h5, h32, h19, h38, h61, h11, h47]
 have r19 : w 1 ≤ (4/63:ℝ) := by linarith only [tot, h14, h34, h28, h15, h6, h57, h18, h37, h60, h68]
 have r20 : w 0 ≤ (4/63:ℝ) := by linarith only [tot, h49, h51, h16, h35, h32, h33, h3, h59, h23, h67, h25]
 have r21 : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 15 + w 16 ≤ (10/21:ℝ) := by linarith only [tot, h27, h34, h64, h51, h50, h30, h55, h42, h56, h33, h57, h38, h62]
 have r22 : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 12 + w 15 + w 16 ≤ (188/351:ℝ) := by linarith only [tot, h64, h29, h31, h30, h54, h1, h56, h44, h40, h67, h60, h62, h12, h41]
 have lw0 : (4/81:ℝ) ≤ w 0 := by linarith only [r2]
 have up0 : w 0 ≤ (4/63:ℝ) := by linarith only [r20]
 have lw1 : (7/135:ℝ) ≤ w 1 := by linarith only [r4]
 have up1 : w 1 ≤ (4/63:ℝ) := by linarith only [r19]
 have lw2 : (7/135:ℝ) ≤ w 2 := by linarith only [r5]
 have up2 : w 2 ≤ (4/63:ℝ) := by linarith only [r18]
 have lw3 : (7/135:ℝ) ≤ w 3 := by linarith only [r7]
 have up3 : w 3 ≤ (4/63:ℝ) := by linarith only [r16]
 have lw4 : (4/81:ℝ) ≤ w 4 := by linarith only [r8]
 have up4 : w 4 ≤ (4/63:ℝ) := by linarith only [r15]
 have lw5 : (7/135:ℝ) ≤ w 5 := by linarith only [r9]
 have up5 : w 5 ≤ (4/63:ℝ) := by linarith only [r14]
 have lw15 : (4/81:ℝ) ≤ w 15 := by linarith only [r10]
 have up15 : w 15 ≤ (4/63:ℝ) := by linarith only [r13]
 have lw16 : (4/81:ℝ) ≤ w 16 := by linarith only [r11]
 have up16 : w 16 ≤ (4/63:ℝ) := by linarith only [r12]
 have ls : (163/351:ℝ) ≤ w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 15 + w 16 := by linarith only [r1]
 have us : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 15 + w 16 ≤ (10/21:ℝ) := by linarith only [r21]
 have lt : (1/9:ℝ) ≤ w 3 + w 5 := by linarith only [r6]
 have ut : w 3 + w 5 ≤ (10/81:ℝ) := by linarith only [r17]
 have lm : (11/21:ℝ) ≤ w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 12 + w 15 + w 16 := by linarith only [r0]
 have um : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 12 + w 15 + w 16 ≤ (188/351:ℝ) := by linarith only [r22]
 let x : Fin 19→ℝ := ![w 0, w 1, w 2, w 3, w 4, w 5, 0, 0, 0, 0, 0, 0, (1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 15 + w 16)), 0, 0, w 15, w 16, 0, 0]
 have b0 : 0 ≤ x 0 ∧ x 0 ≤ w 0 := by
  change 0 ≤ (w 0) ∧ (w 0) ≤ w 0
  constructor <;> linarith only [hp 0, us, lm]
 have b1 : 0 ≤ x 1 ∧ x 1 ≤ w 1 := by
  change 0 ≤ (w 1) ∧ (w 1) ≤ w 1
  constructor <;> linarith only [hp 1, us, lm]
 have b2 : 0 ≤ x 2 ∧ x 2 ≤ w 2 := by
  change 0 ≤ (w 2) ∧ (w 2) ≤ w 2
  constructor <;> linarith only [hp 2, us, lm]
 have b3 : 0 ≤ x 3 ∧ x 3 ≤ w 3 := by
  change 0 ≤ (w 3) ∧ (w 3) ≤ w 3
  constructor <;> linarith only [hp 3, us, lm]
 have b4 : 0 ≤ x 4 ∧ x 4 ≤ w 4 := by
  change 0 ≤ (w 4) ∧ (w 4) ≤ w 4
  constructor <;> linarith only [hp 4, us, lm]
 have b5 : 0 ≤ x 5 ∧ x 5 ≤ w 5 := by
  change 0 ≤ (w 5) ∧ (w 5) ≤ w 5
  constructor <;> linarith only [hp 5, us, lm]
 have b6 : 0 ≤ x 6 ∧ x 6 ≤ w 6 := by
  change 0 ≤ (0) ∧ (0) ≤ w 6
  constructor <;> linarith only [hp 6, us, lm]
 have b7 : 0 ≤ x 7 ∧ x 7 ≤ w 7 := by
  change 0 ≤ (0) ∧ (0) ≤ w 7
  constructor <;> linarith only [hp 7, us, lm]
 have b8 : 0 ≤ x 8 ∧ x 8 ≤ w 8 := by
  change 0 ≤ (0) ∧ (0) ≤ w 8
  constructor <;> linarith only [hp 8, us, lm]
 have b9 : 0 ≤ x 9 ∧ x 9 ≤ w 9 := by
  change 0 ≤ (0) ∧ (0) ≤ w 9
  constructor <;> linarith only [hp 9, us, lm]
 have b10 : 0 ≤ x 10 ∧ x 10 ≤ w 10 := by
  change 0 ≤ (0) ∧ (0) ≤ w 10
  constructor <;> linarith only [hp 10, us, lm]
 have b11 : 0 ≤ x 11 ∧ x 11 ≤ w 11 := by
  change 0 ≤ (0) ∧ (0) ≤ w 11
  constructor <;> linarith only [hp 11, us, lm]
 have b12 : 0 ≤ x 12 ∧ x 12 ≤ w 12 := by
  change 0 ≤ ((1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 15 + w 16))) ∧ ((1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 15 + w 16))) ≤ w 12
  constructor <;> linarith only [hp 12, us, lm]
 have b13 : 0 ≤ x 13 ∧ x 13 ≤ w 13 := by
  change 0 ≤ (0) ∧ (0) ≤ w 13
  constructor <;> linarith only [hp 13, us, lm]
 have b14 : 0 ≤ x 14 ∧ x 14 ≤ w 14 := by
  change 0 ≤ (0) ∧ (0) ≤ w 14
  constructor <;> linarith only [hp 14, us, lm]
 have b15 : 0 ≤ x 15 ∧ x 15 ≤ w 15 := by
  change 0 ≤ (w 15) ∧ (w 15) ≤ w 15
  constructor <;> linarith only [hp 15, us, lm]
 have b16 : 0 ≤ x 16 ∧ x 16 ≤ w 16 := by
  change 0 ≤ (w 16) ∧ (w 16) ≤ w 16
  constructor <;> linarith only [hp 16, us, lm]
 have b17 : 0 ≤ x 17 ∧ x 17 ≤ w 17 := by
  change 0 ≤ (0) ∧ (0) ≤ w 17
  constructor <;> linarith only [hp 17, us, lm]
 have b18 : 0 ≤ x 18 ∧ x 18 ≤ w 18 := by
  change 0 ≤ (0) ∧ (0) ≤ w 18
  constructor <;> linarith only [hp 18, us, lm]
 refine ⟨x, ?_, ?_, ?_⟩
 · intro i; fin_cases i <;> first | exact b0 | exact b1 | exact b2 | exact b3 | exact b4 | exact b5 | exact b6 | exact b7 | exact b8 | exact b9 | exact b10 | exact b11 | exact b12 | exact b13 | exact b14 | exact b15 | exact b16 | exact b17 | exact b18
 · simp [x, Fin.sum_univ_succ] <;> ring
 · let row (i:Fin 19):ℝ:=∑j:Fin 19,if (1443465125477676013351905128431484196811788139002365429701824050199753005697176188618937668215504 : ℕ).testBit (19*i.val+j.val) then x i*x j else 0
   change (∑i:Fin 19,row i)≤22/729
   have er0 : row 0 = (w 0)*(w 4) := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + (0 + (0 + (0 + ((w 0)*(w 4) + (0 + ((w 0)*(0) + ((w 0)*(0) + (0 + ((w 0)*(0) + (0 + (0 + (0 + ((w 0)*(0) + (0 + (0 + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er1 : row 1 = (w 1)*(w 5) := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + (0 + (0 + (0 + (0 + ((w 1)*(w 5) + (0 + ((w 1)*(0) + ((w 1)*(0) + (0 + ((w 1)*(0) + (0 + (0 + ((w 1)*(0) + (0 + (0 + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er2 : row 2 = 0 := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + (0 + (0 + (0 + (0 + (0 + ((w 2)*(0) + (0 + ((w 2)*(0) + ((w 2)*(0) + (0 + ((w 2)*(0) + (0 + (0 + ((w 2)*(0) + (0 + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er3 : row 3 = (w 3)*((1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 15 + w 16))) := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((w 3)*(0) + (0 + ((w 3)*(0) + ((w 3)*(0) + (0 + ((w 3)*((1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 15 + w 16))) + ((w 3)*(0) + (0 + (0 + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er4 : row 4 = (w 4)*(w 0) := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change ((w 4)*(w 0) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((w 4)*(0) + (0 + ((w 4)*(0) + ((w 4)*(0) + (0 + (0 + ((w 4)*(0) + (0 + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er5 : row 5 = (w 5)*(w 1) + (w 5)*((1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 15 + w 16))) := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + ((w 5)*(w 1) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((w 5)*(0) + (0 + ((w 5)*(0) + ((w 5)*((1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 15 + w 16))) + (0 + ((w 5)*(0) + (0 + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er6 : row 6 = 0 := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change ((0)*(w 0) + (0 + ((0)*(w 2) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((0)*(0) + (0 + ((0)*((1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 15 + w 16))) + (0 + (0 + ((0)*(w 15) + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er7 : row 7 = 0 := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change ((0)*(w 0) + ((0)*(w 1) + (0 + ((0)*(w 3) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((0)*(0) + (0 + (0 + (0 + ((0)*(w 15) + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er8 : row 8 = 0 := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + ((0)*(w 1) + ((0)*(w 2) + (0 + ((0)*(w 4) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((0)*((1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 15 + w 16))) + (0 + (0 + (0 + ((0)*(w 16) + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er9 : row 9 = 0 := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change ((0)*(w 0) + (0 + ((0)*(w 2) + ((0)*(w 3) + (0 + ((0)*(w 5) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((0)*(w 15) + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er10 : row 10 = 0 := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + ((0)*(w 1) + (0 + ((0)*(w 3) + ((0)*(w 4) + (0 + ((0)*(0) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((0)*(w 16) + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er11 : row 11 = 0 := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + (0 + ((0)*(w 2) + (0 + ((0)*(w 4) + ((0)*(w 5) + (0 + ((0)*(0) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((0)*(w 16) + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er12 : row 12 = ((1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 15 + w 16)))*(w 3) + ((1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 15 + w 16)))*(w 5) := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + (0 + (0 + (((1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 15 + w 16)))*(w 3) + (0 + (((1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 15 + w 16)))*(w 5) + (((1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 15 + w 16)))*(0) + (0 + (((1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 15 + w 16)))*(0) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er13 : row 13 = 0 := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change ((0)*(w 0) + ((0)*(w 1) + (0 + ((0)*(w 3) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((0)*(0) + (0 + ((0)*(w 16) + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er14 : row 14 = 0 := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + (0 + ((0)*(w 2) + (0 + ((0)*(w 4) + ((0)*(w 5) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((0)*(0) + (0 + ((0)*(w 15) + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er15 : row 15 = (w 15)*(w 16) := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + (0 + (0 + (0 + (0 + (0 + ((w 15)*(0) + ((w 15)*(0) + (0 + ((w 15)*(0) + (0 + (0 + (0 + (0 + ((w 15)*(0) + (0 + ((w 15)*(w 16) + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er16 : row 16 = (w 16)*(w 15) := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((w 16)*(0) + (0 + ((w 16)*(0) + ((w 16)*(0) + (0 + ((w 16)*(0) + (0 + ((w 16)*(w 15) + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er17 : row 17 = 0 := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er18 : row 18 = 0 := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have e0 := center lw4 up4 lw0 up0
   have e1 := center lw5 up5 lw1 up1
   have e2 := center lw16 up16 lw15 up15
   have cl : (1/42:ℝ) ≤ (1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 15 + w 16)) := by linarith only [us]
   have cu : (1/2-(w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 15 + w 16)) ≤ (25/702:ℝ) := by linarith only [ls]
   have ep := center cl cu lt ut
   simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
   change (row 0 + (row 1 + (row 2 + (row 3 + (row 4 + (row 5 + (row 6 + (row 7 + (row 8 + (row 9 + (row 10 + (row 11 + (row 12 + (row 13 + (row 14 + (row 15 + (row 16 + (row 17 + (row 18 + 0))))))))))))))))))) ≤ 22/729
   rw [er0, er1, er2, er3, er4, er5, er6, er7, er8, er9, er10, er11, er12, er13, er14, er15, er16, er17, er18]
   nlinarith only [ep, r3, e0, e1, e2]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sharp923 (w:Fin 19→ℝ) (hp:∀i,0≤w i)(mass:(∑i:Fin 19,w i)=1)
 (hpads:∀i:Fin 19,17≤ i.val → w i=0)
 (hcap:∀I:Finset (Fin 19),(∀i∈I,∀j∈I,(935147854724338762654157007532518650261905208711664334856009023080580444297496580806652402344656 : ℕ).testBit (19*i.val+j.val)=false)→ (∑i∈I,w i)≤8/27):
 ∃x:Fin 19→ℝ,(∀i,0≤x i ∧ x i≤w i) ∧ (∑i:Fin 19,x i)=1/2 ∧
 (∑i:Fin 19,∑j:Fin 19,if (935147854724338762654157007532518650261905208711664334856009023080580444297496580806652402344656 : ℕ).testBit (19*i.val+j.val) then x i*x j else 0)≤22/729:=by
 have tot19 : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15 + w 16 + w 17 + w 18 = 1 := by simpa [Fin.sum_univ_succ, add_assoc] using mass
 have tot : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15 + w 16 = 1 := by linarith only [tot19, hpads 17 (by decide), hpads 18 (by decide)]
 have pull (l:List (Fin 19)) (nd:l.Nodup)
     (ind:∀i∈l,∀j∈l,(935147854724338762654157007532518650261905208711664334856009023080580444297496580806652402344656 : ℕ).testBit (19*i.val+j.val)=false) :
     (l.map w).sum ≤ 8/27 := by
  rw [← List.sum_toFinset w nd]
  exact hcap l.toFinset (by simpa only [List.mem_toFinset] using ind)
 have h0 : w 2 + w 4 + w 5 + w 7 + w 13 ≤ 8/27 := by
  have t := pull [2,4,5,7,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h1 : w 4 + w 5 + w 6 + w 7 + w 13 ≤ 8/27 := by
  have t := pull [4,5,6,7,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h2 : w 5 + w 6 + w 7 + w 8 + w 13 ≤ 8/27 := by
  have t := pull [5,6,7,8,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h3 : w 4 + w 6 + w 7 + w 9 + w 13 ≤ 8/27 := by
  have t := pull [4,6,7,9,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h4 : w 6 + w 7 + w 8 + w 9 + w 13 ≤ 8/27 := by
  have t := pull [6,7,8,9,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h5 : w 2 + w 5 + w 7 + w 10 + w 13 ≤ 8/27 := by
  have t := pull [2,5,7,10,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h6 : w 5 + w 7 + w 8 + w 10 + w 13 ≤ 8/27 := by
  have t := pull [5,7,8,10,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h7 : w 7 + w 8 + w 9 + w 10 + w 13 ≤ 8/27 := by
  have t := pull [7,8,9,10,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h8 : w 6 + w 8 + w 9 + w 11 + w 13 ≤ 8/27 := by
  have t := pull [6,8,9,11,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h9 : w 8 + w 9 + w 10 + w 11 + w 13 ≤ 8/27 := by
  have t := pull [8,9,10,11,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h10 : w 2 + w 4 + w 7 + w 12 + w 13 ≤ 8/27 := by
  have t := pull [2,4,7,12,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h11 : w 4 + w 7 + w 9 + w 12 + w 13 ≤ 8/27 := by
  have t := pull [4,7,9,12,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h12 : w 2 + w 7 + w 10 + w 12 + w 13 ≤ 8/27 := by
  have t := pull [2,7,10,12,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h13 : w 7 + w 9 + w 10 + w 12 + w 13 ≤ 8/27 := by
  have t := pull [7,9,10,12,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h14 : w 9 + w 10 + w 11 + w 12 + w 13 ≤ 8/27 := by
  have t := pull [9,10,11,12,13] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h15 : w 0 + w 1 + w 2 + w 3 + w 14 ≤ 8/27 := by
  have t := pull [0,1,2,3,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h16 : w 1 + w 2 + w 3 + w 4 + w 14 ≤ 8/27 := by
  have t := pull [1,2,3,4,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h17 : w 0 + w 2 + w 3 + w 5 + w 14 ≤ 8/27 := by
  have t := pull [0,2,3,5,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h18 : w 2 + w 3 + w 4 + w 5 + w 14 ≤ 8/27 := by
  have t := pull [2,3,4,5,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h19 : w 1 + w 3 + w 4 + w 6 + w 14 ≤ 8/27 := by
  have t := pull [1,3,4,6,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h20 : w 3 + w 4 + w 5 + w 6 + w 14 ≤ 8/27 := by
  have t := pull [3,4,5,6,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h21 : w 0 + w 3 + w 5 + w 8 + w 14 ≤ 8/27 := by
  have t := pull [0,3,5,8,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h22 : w 3 + w 5 + w 6 + w 8 + w 14 ≤ 8/27 := by
  have t := pull [3,5,6,8,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h23 : w 0 + w 1 + w 3 + w 11 + w 14 ≤ 8/27 := by
  have t := pull [0,1,3,11,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h24 : w 3 + w 6 + w 8 + w 11 + w 14 ≤ 8/27 := by
  have t := pull [3,6,8,11,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h25 : w 0 + w 1 + w 2 + w 12 + w 14 ≤ 8/27 := by
  have t := pull [0,1,2,12,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h26 : w 1 + w 2 + w 4 + w 12 + w 14 ≤ 8/27 := by
  have t := pull [1,2,4,12,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h27 : w 0 + w 1 + w 11 + w 12 + w 14 ≤ 8/27 := by
  have t := pull [0,1,11,12,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h28 : w 2 + w 4 + w 5 + w 13 + w 14 ≤ 8/27 := by
  have t := pull [2,4,5,13,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h29 : w 4 + w 5 + w 6 + w 13 + w 14 ≤ 8/27 := by
  have t := pull [4,5,6,13,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h30 : w 5 + w 6 + w 8 + w 13 + w 14 ≤ 8/27 := by
  have t := pull [5,6,8,13,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h31 : w 6 + w 8 + w 11 + w 13 + w 14 ≤ 8/27 := by
  have t := pull [6,8,11,13,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h32 : w 2 + w 4 + w 12 + w 13 + w 14 ≤ 8/27 := by
  have t := pull [2,4,12,13,14] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h33 : w 0 + w 1 + w 2 + w 3 + w 15 ≤ 8/27 := by
  have t := pull [0,1,2,3,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h34 : w 1 + w 2 + w 3 + w 4 + w 15 ≤ 8/27 := by
  have t := pull [1,2,3,4,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h35 : w 0 + w 2 + w 3 + w 5 + w 15 ≤ 8/27 := by
  have t := pull [0,2,3,5,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h36 : w 2 + w 3 + w 4 + w 5 + w 15 ≤ 8/27 := by
  have t := pull [2,3,4,5,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h37 : w 2 + w 4 + w 5 + w 7 + w 15 ≤ 8/27 := by
  have t := pull [2,4,5,7,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h38 : w 0 + w 2 + w 5 + w 10 + w 15 ≤ 8/27 := by
  have t := pull [0,2,5,10,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h39 : w 1 + w 2 + w 4 + w 12 + w 15 ≤ 8/27 := by
  have t := pull [1,2,4,12,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h40 : w 2 + w 4 + w 7 + w 12 + w 15 ≤ 8/27 := by
  have t := pull [2,4,7,12,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h41 : w 1 + w 4 + w 9 + w 12 + w 15 ≤ 8/27 := by
  have t := pull [1,4,9,12,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h42 : w 4 + w 7 + w 9 + w 12 + w 15 ≤ 8/27 := by
  have t := pull [4,7,9,12,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h43 : w 0 + w 2 + w 10 + w 12 + w 15 ≤ 8/27 := by
  have t := pull [0,2,10,12,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h44 : w 2 + w 7 + w 10 + w 12 + w 15 ≤ 8/27 := by
  have t := pull [2,7,10,12,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h45 : w 7 + w 9 + w 10 + w 12 + w 15 ≤ 8/27 := by
  have t := pull [7,9,10,12,15] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h46 : w 0 + w 3 + w 5 + w 8 + w 16 ≤ 8/27 := by
  have t := pull [0,3,5,8,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h47 : w 3 + w 5 + w 6 + w 8 + w 16 ≤ 8/27 := by
  have t := pull [3,5,6,8,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h48 : w 5 + w 6 + w 7 + w 8 + w 16 ≤ 8/27 := by
  have t := pull [5,6,7,8,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h49 : w 6 + w 7 + w 8 + w 9 + w 16 ≤ 8/27 := by
  have t := pull [6,7,8,9,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h50 : w 0 + w 5 + w 8 + w 10 + w 16 ≤ 8/27 := by
  have t := pull [0,5,8,10,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h51 : w 0 + w 1 + w 3 + w 11 + w 16 ≤ 8/27 := by
  have t := pull [0,1,3,11,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h52 : w 1 + w 3 + w 6 + w 11 + w 16 ≤ 8/27 := by
  have t := pull [1,3,6,11,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h53 : w 0 + w 3 + w 8 + w 11 + w 16 ≤ 8/27 := by
  have t := pull [0,3,8,11,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h54 : w 3 + w 6 + w 8 + w 11 + w 16 ≤ 8/27 := by
  have t := pull [3,6,8,11,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h55 : w 1 + w 6 + w 9 + w 11 + w 16 ≤ 8/27 := by
  have t := pull [1,6,9,11,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h56 : w 6 + w 8 + w 9 + w 11 + w 16 ≤ 8/27 := by
  have t := pull [6,8,9,11,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h57 : w 0 + w 8 + w 10 + w 11 + w 16 ≤ 8/27 := by
  have t := pull [0,8,10,11,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h58 : w 8 + w 9 + w 10 + w 11 + w 16 ≤ 8/27 := by
  have t := pull [8,9,10,11,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h59 : w 0 + w 1 + w 3 + w 15 + w 16 ≤ 8/27 := by
  have t := pull [0,1,3,15,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h60 : w 0 + w 3 + w 5 + w 15 + w 16 ≤ 8/27 := by
  have t := pull [0,3,5,15,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h61 : w 0 + w 5 + w 10 + w 15 + w 16 ≤ 8/27 := by
  have t := pull [0,5,10,15,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h62 : w 5 + w 7 + w 10 + w 15 + w 16 ≤ 8/27 := by
  have t := pull [5,7,10,15,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have h63 : w 7 + w 9 + w 10 + w 15 + w 16 ≤ 8/27 := by
  have t := pull [7,9,10,15,16] (by decide +kernel) (by decide +kernel)
  simpa [add_assoc] using t
 have r0 : (-1)*(w 2) + (-1)*(w 4) + (-1)*(w 5) + (-1)*(w 7) + (-1)*(w 9) + (-1)*(w 10) + (-1)*(w 12) + (-1)*(w 13) + (-1)*(w 15) ≤ (-11/21:ℝ) := by linarith only [tot, h23, h51, h59, h19, h25, h22, h48, h49, h56, h57, h24, h31]
 have r1 : (-1)*(w 2) + (-1)*(w 4) + (-1)*(w 7) + (-1)*(w 9) + (-1)*(w 10) + (-1)*(w 12) + (-1)*(w 13) + (-1)*(w 15) ≤ (-163/351:ℝ) := by linarith only [tot, h23, h16, h55, h27, h39, h38, h29, h47, h48, h21, h46, h50, h61, h31]
 have r2 : (-1)*(w 2) ≤ (-7/135:ℝ) := by linarith only [tot, h23, h19, h52, h41, h27, h1, h2, h6, h60, h61, h11, h13, h45, h58, h57, h31]
 have r3 : ((-169/2835:ℝ))*(w 2) + ((-23/378:ℝ))*(w 4) + ((-19/162:ℝ))*(w 7) + ((-1102/36855:ℝ))*(w 9) + ((-23/378:ℝ))*(w 10) + ((-1291/14742:ℝ))*(w 12) + ((-23/378:ℝ))*(w 13) + ((-23/378:ℝ))*(w 15) ≤ (-308459/9950850:ℝ) := by linarith only [tot, h15, h51, h34, h55, h27, h17, h29, h22, h30, h21, h50, h61, h56, h9, h14]
 have r4 : (-1)*(w 4) ≤ (-4/81:ℝ) := by linarith only [tot, h51, h52, h27, h39, h17, h35, h30, h49, h13, h63, h9, h44]
 have r5 : (-1)*(w 7) ≤ (-7/135:ℝ) := by linarith only [tot, h59, h34, h41, h25, h38, h20, h29, h30, h46, h56, h58, h14, h54, h43]
 have r6 : (-1)*(w 9) + (-1)*(w 12) ≤ (-1/9:ℝ) := by linarith only [tot, h15, h34, h1, h62, h57, h31]
 have r7 : (-1)*(w 9) ≤ (-7/135:ℝ) := by linarith only [tot, h23, h59, h25, h39, h20, h1, h47, h6, h62, h53, h57, h31, h12, h44]
 have r8 : (-1)*(w 10) ≤ (-4/81:ℝ) := by linarith only [tot, h15, h51, h55, h39, h17, h2, h48, h60, h62, h11, h42, h56, h9, h31]
 have r9 : (-1)*(w 12) ≤ (-7/135:ℝ) := by linarith only [tot, h15, h33, h23, h52, h37, h29, h30, h3, h7, h63, h58, h57]
 have r10 : (-1)*(w 13) ≤ (-4/81:ℝ) := by linarith only [tot, h23, h19, h55, h26, h37, h20, h22, h46, h11, h49, h45, h9, h57, h44, h43]
 have r11 : (-1)*(w 15) ≤ (-4/81:ℝ) := by linarith only [tot, h15, h19, h55, h26, h18, h36, h1, h2, h21, h46, h11, h49, h13, h14, h57, h44]
 have r12 : w 15 ≤ (4/63:ℝ) := by linarith only [tot, h33, h34, h41, h39, h38, h60, h62, h42, h45, h63, h31]
 have r13 : w 13 ≤ (4/63:ℝ) := by linarith only [tot, h59, h0, h28, h29, h30, h13, h8, h9, h14, h31, h10, h12]
 have r14 : w 12 ≤ (4/63:ℝ) := by linarith only [tot, h27, h39, h47, h11, h45, h14, h44, h43, h32]
 have r15 : w 10 ≤ (4/63:ℝ) := by linarith only [tot, h19, h38, h6, h62, h13, h58, h14, h57, h12, h43]
 have r16 : w 9 ≤ (4/63:ℝ) := by linarith only [tot, h41, h55, h17, h3, h4, h13, h63, h56, h9, h58]
 have r17 : w 9 + w 12 ≤ (10/81:ℝ) := by linarith only [tot, h41, h25, h17, h47, h11, h45, h56, h14]
 have r18 : w 7 ≤ (4/63:ℝ) := by linarith only [tot, h23, h0, h48, h3, h7, h45, h63, h10, h40, h44]
 have r19 : w 4 ≤ (4/63:ℝ) := by linarith only [tot, h34, h19, h41, h39, h18, h0, h20, h29, h3, h11, h42, h57]
 have r20 : w 2 ≤ (4/63:ℝ) := by linarith only [tot, h15, h34, h39, h17, h38, h0, h28, h56, h12, h44]
 have r21 : w 2 + w 4 + w 7 + w 9 + w 10 + w 12 + w 13 + w 15 ≤ (10/21:ℝ) := by linarith only [tot, h34, h39, h38, h36, h3, h13, h45, h63, h9, h10, h43, h32]
 have r22 : w 2 + w 4 + w 5 + w 7 + w 9 + w 10 + w 12 + w 13 + w 15 ≤ (188/351:ℝ) := by linarith only [tot, h41, h39, h38, h36, h28, h5, h29, h30, h61, h11, h45, h56, h58, h14, h32]
 have lw2 : (7/135:ℝ) ≤ w 2 := by linarith only [r2]
 have up2 : w 2 ≤ (4/63:ℝ) := by linarith only [r20]
 have lw4 : (4/81:ℝ) ≤ w 4 := by linarith only [r4]
 have up4 : w 4 ≤ (4/63:ℝ) := by linarith only [r19]
 have lw7 : (7/135:ℝ) ≤ w 7 := by linarith only [r5]
 have up7 : w 7 ≤ (4/63:ℝ) := by linarith only [r18]
 have lw9 : (7/135:ℝ) ≤ w 9 := by linarith only [r7]
 have up9 : w 9 ≤ (4/63:ℝ) := by linarith only [r16]
 have lw10 : (4/81:ℝ) ≤ w 10 := by linarith only [r8]
 have up10 : w 10 ≤ (4/63:ℝ) := by linarith only [r15]
 have lw12 : (7/135:ℝ) ≤ w 12 := by linarith only [r9]
 have up12 : w 12 ≤ (4/63:ℝ) := by linarith only [r14]
 have lw13 : (4/81:ℝ) ≤ w 13 := by linarith only [r10]
 have up13 : w 13 ≤ (4/63:ℝ) := by linarith only [r13]
 have lw15 : (4/81:ℝ) ≤ w 15 := by linarith only [r11]
 have up15 : w 15 ≤ (4/63:ℝ) := by linarith only [r12]
 have ls : (163/351:ℝ) ≤ w 2 + w 4 + w 7 + w 9 + w 10 + w 12 + w 13 + w 15 := by linarith only [r1]
 have us : w 2 + w 4 + w 7 + w 9 + w 10 + w 12 + w 13 + w 15 ≤ (10/21:ℝ) := by linarith only [r21]
 have lt : (1/9:ℝ) ≤ w 9 + w 12 := by linarith only [r6]
 have ut : w 9 + w 12 ≤ (10/81:ℝ) := by linarith only [r17]
 have lm : (11/21:ℝ) ≤ w 2 + w 4 + w 5 + w 7 + w 9 + w 10 + w 12 + w 13 + w 15 := by linarith only [r0]
 have um : w 2 + w 4 + w 5 + w 7 + w 9 + w 10 + w 12 + w 13 + w 15 ≤ (188/351:ℝ) := by linarith only [r22]
 let x : Fin 19→ℝ := ![0, 0, w 2, 0, w 4, (1/2-(w 2 + w 4 + w 7 + w 9 + w 10 + w 12 + w 13 + w 15)), 0, w 7, 0, w 9, w 10, 0, w 12, w 13, 0, w 15, 0, 0, 0]
 have b0 : 0 ≤ x 0 ∧ x 0 ≤ w 0 := by
  change 0 ≤ (0) ∧ (0) ≤ w 0
  constructor <;> linarith only [hp 0, us, lm]
 have b1 : 0 ≤ x 1 ∧ x 1 ≤ w 1 := by
  change 0 ≤ (0) ∧ (0) ≤ w 1
  constructor <;> linarith only [hp 1, us, lm]
 have b2 : 0 ≤ x 2 ∧ x 2 ≤ w 2 := by
  change 0 ≤ (w 2) ∧ (w 2) ≤ w 2
  constructor <;> linarith only [hp 2, us, lm]
 have b3 : 0 ≤ x 3 ∧ x 3 ≤ w 3 := by
  change 0 ≤ (0) ∧ (0) ≤ w 3
  constructor <;> linarith only [hp 3, us, lm]
 have b4 : 0 ≤ x 4 ∧ x 4 ≤ w 4 := by
  change 0 ≤ (w 4) ∧ (w 4) ≤ w 4
  constructor <;> linarith only [hp 4, us, lm]
 have b5 : 0 ≤ x 5 ∧ x 5 ≤ w 5 := by
  change 0 ≤ ((1/2-(w 2 + w 4 + w 7 + w 9 + w 10 + w 12 + w 13 + w 15))) ∧ ((1/2-(w 2 + w 4 + w 7 + w 9 + w 10 + w 12 + w 13 + w 15))) ≤ w 5
  constructor <;> linarith only [hp 5, us, lm]
 have b6 : 0 ≤ x 6 ∧ x 6 ≤ w 6 := by
  change 0 ≤ (0) ∧ (0) ≤ w 6
  constructor <;> linarith only [hp 6, us, lm]
 have b7 : 0 ≤ x 7 ∧ x 7 ≤ w 7 := by
  change 0 ≤ (w 7) ∧ (w 7) ≤ w 7
  constructor <;> linarith only [hp 7, us, lm]
 have b8 : 0 ≤ x 8 ∧ x 8 ≤ w 8 := by
  change 0 ≤ (0) ∧ (0) ≤ w 8
  constructor <;> linarith only [hp 8, us, lm]
 have b9 : 0 ≤ x 9 ∧ x 9 ≤ w 9 := by
  change 0 ≤ (w 9) ∧ (w 9) ≤ w 9
  constructor <;> linarith only [hp 9, us, lm]
 have b10 : 0 ≤ x 10 ∧ x 10 ≤ w 10 := by
  change 0 ≤ (w 10) ∧ (w 10) ≤ w 10
  constructor <;> linarith only [hp 10, us, lm]
 have b11 : 0 ≤ x 11 ∧ x 11 ≤ w 11 := by
  change 0 ≤ (0) ∧ (0) ≤ w 11
  constructor <;> linarith only [hp 11, us, lm]
 have b12 : 0 ≤ x 12 ∧ x 12 ≤ w 12 := by
  change 0 ≤ (w 12) ∧ (w 12) ≤ w 12
  constructor <;> linarith only [hp 12, us, lm]
 have b13 : 0 ≤ x 13 ∧ x 13 ≤ w 13 := by
  change 0 ≤ (w 13) ∧ (w 13) ≤ w 13
  constructor <;> linarith only [hp 13, us, lm]
 have b14 : 0 ≤ x 14 ∧ x 14 ≤ w 14 := by
  change 0 ≤ (0) ∧ (0) ≤ w 14
  constructor <;> linarith only [hp 14, us, lm]
 have b15 : 0 ≤ x 15 ∧ x 15 ≤ w 15 := by
  change 0 ≤ (w 15) ∧ (w 15) ≤ w 15
  constructor <;> linarith only [hp 15, us, lm]
 have b16 : 0 ≤ x 16 ∧ x 16 ≤ w 16 := by
  change 0 ≤ (0) ∧ (0) ≤ w 16
  constructor <;> linarith only [hp 16, us, lm]
 have b17 : 0 ≤ x 17 ∧ x 17 ≤ w 17 := by
  change 0 ≤ (0) ∧ (0) ≤ w 17
  constructor <;> linarith only [hp 17, us, lm]
 have b18 : 0 ≤ x 18 ∧ x 18 ≤ w 18 := by
  change 0 ≤ (0) ∧ (0) ≤ w 18
  constructor <;> linarith only [hp 18, us, lm]
 refine ⟨x, ?_, ?_, ?_⟩
 · intro i; fin_cases i <;> first | exact b0 | exact b1 | exact b2 | exact b3 | exact b4 | exact b5 | exact b6 | exact b7 | exact b8 | exact b9 | exact b10 | exact b11 | exact b12 | exact b13 | exact b14 | exact b15 | exact b16 | exact b17 | exact b18
 · simp [x, Fin.sum_univ_succ] <;> ring
 · let row (i:Fin 19):ℝ:=∑j:Fin 19,if (935147854724338762654157007532518650261905208711664334856009023080580444297496580806652402344656 : ℕ).testBit (19*i.val+j.val) then x i*x j else 0
   change (∑i:Fin 19,row i)≤22/729
   have er0 : row 0 = 0 := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + (0 + (0 + (0 + ((0)*(w 4) + (0 + ((0)*(0) + ((0)*(w 7) + (0 + ((0)*(w 9) + (0 + (0 + (0 + ((0)*(w 13) + (0 + (0 + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er1 : row 1 = 0 := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + (0 + (0 + (0 + (0 + ((0)*((1/2-(w 2 + w 4 + w 7 + w 9 + w 10 + w 12 + w 13 + w 15))) + (0 + ((0)*(w 7) + ((0)*(0) + (0 + ((0)*(w 10) + (0 + (0 + ((0)*(w 13) + (0 + (0 + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er2 : row 2 = (w 2)*(w 9) := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + (0 + (0 + (0 + (0 + (0 + ((w 2)*(0) + (0 + ((w 2)*(0) + ((w 2)*(w 9) + (0 + ((w 2)*(0) + (0 + (0 + (0 + (0 + ((w 2)*(0) + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er3 : row 3 = 0 := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((0)*(w 7) + (0 + ((0)*(w 9) + ((0)*(w 10) + (0 + ((0)*(w 12) + ((0)*(w 13) + (0 + (0 + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er4 : row 4 = (w 4)*(w 10) := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change ((w 4)*(0) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((w 4)*(0) + (0 + ((w 4)*(w 10) + ((w 4)*(0) + (0 + (0 + (0 + (0 + ((w 4)*(0) + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er5 : row 5 = ((1/2-(w 2 + w 4 + w 7 + w 9 + w 10 + w 12 + w 13 + w 15)))*(w 9) + ((1/2-(w 2 + w 4 + w 7 + w 9 + w 10 + w 12 + w 13 + w 15)))*(w 12) := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + (((1/2-(w 2 + w 4 + w 7 + w 9 + w 10 + w 12 + w 13 + w 15)))*(0) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (((1/2-(w 2 + w 4 + w 7 + w 9 + w 10 + w 12 + w 13 + w 15)))*(w 9) + (0 + (((1/2-(w 2 + w 4 + w 7 + w 9 + w 10 + w 12 + w 13 + w 15)))*(0) + (((1/2-(w 2 + w 4 + w 7 + w 9 + w 10 + w 12 + w 13 + w 15)))*(w 12) + (0 + (0 + (0 + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er6 : row 6 = 0 := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change ((0)*(0) + (0 + ((0)*(w 2) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((0)*(w 10) + (0 + ((0)*(w 12) + (0 + (0 + ((0)*(w 15) + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er7 : row 7 = 0 := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change ((w 7)*(0) + ((w 7)*(0) + (0 + ((w 7)*(0) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((w 7)*(0) + (0 + (0 + ((w 7)*(0) + (0 + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er8 : row 8 = 0 := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + ((0)*(0) + ((0)*(w 2) + (0 + ((0)*(w 4) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((0)*(w 12) + (0 + (0 + ((0)*(w 15) + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er9 : row 9 = (w 9)*(w 2) + (w 9)*((1/2-(w 2 + w 4 + w 7 + w 9 + w 10 + w 12 + w 13 + w 15))) := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change ((w 9)*(0) + (0 + ((w 9)*(w 2) + ((w 9)*(0) + (0 + ((w 9)*((1/2-(w 2 + w 4 + w 7 + w 9 + w 10 + w 12 + w 13 + w 15))) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((w 9)*(0) + (0 + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er10 : row 10 = (w 10)*(w 4) := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + ((w 10)*(0) + (0 + ((w 10)*(0) + ((w 10)*(w 4) + (0 + ((w 10)*(0) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((w 10)*(0) + (0 + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er11 : row 11 = 0 := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + (0 + ((0)*(w 2) + (0 + ((0)*(w 4) + ((0)*((1/2-(w 2 + w 4 + w 7 + w 9 + w 10 + w 12 + w 13 + w 15))) + (0 + ((0)*(w 7) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((0)*(w 15) + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er12 : row 12 = (w 12)*((1/2-(w 2 + w 4 + w 7 + w 9 + w 10 + w 12 + w 13 + w 15))) := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + (0 + (0 + ((w 12)*(0) + (0 + ((w 12)*((1/2-(w 2 + w 4 + w 7 + w 9 + w 10 + w 12 + w 13 + w 15))) + ((w 12)*(0) + (0 + ((w 12)*(0) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((w 12)*(0) + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er13 : row 13 = (w 13)*(w 15) := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change ((w 13)*(0) + ((w 13)*(0) + (0 + ((w 13)*(0) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((w 13)*(w 15) + ((w 13)*(0) + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er14 : row 14 = 0 := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((0)*(w 7) + (0 + ((0)*(w 9) + ((0)*(w 10) + (0 + (0 + (0 + (0 + ((0)*(w 15) + ((0)*(0) + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er15 : row 15 = (w 15)*(w 13) := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + (0 + (0 + (0 + (0 + (0 + ((w 15)*(0) + (0 + ((w 15)*(0) + (0 + (0 + ((w 15)*(0) + (0 + ((w 15)*(w 13) + ((w 15)*(0) + (0 + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er16 : row 16 = 0 := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + (0 + ((0)*(w 2) + (0 + ((0)*(w 4) + (0 + (0 + (0 + (0 + (0 + (0 + (0 + ((0)*(w 12) + ((0)*(w 13) + ((0)*(0) + (0 + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er17 : row 17 = 0 := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have er18 : row 18 = 0 := by
    dsimp only [row]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    change (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + 0))))))))))))))))))) = _
    ring
   have e0 := center lw9 up9 lw2 up2
   have e1 := center lw10 up10 lw4 up4
   have e2 := center lw15 up15 lw13 up13
   have cl : (1/42:ℝ) ≤ (1/2-(w 2 + w 4 + w 7 + w 9 + w 10 + w 12 + w 13 + w 15)) := by linarith only [us]
   have cu : (1/2-(w 2 + w 4 + w 7 + w 9 + w 10 + w 12 + w 13 + w 15)) ≤ (25/702:ℝ) := by linarith only [ls]
   have ep := center cl cu lt ut
   simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
   change (row 0 + (row 1 + (row 2 + (row 3 + (row 4 + (row 5 + (row 6 + (row 7 + (row 8 + (row 9 + (row 10 + (row 11 + (row 12 + (row 13 + (row 14 + (row 15 + (row 16 + (row 17 + (row 18 + 0))))))))))))))))))) ≤ 22/729
   rw [er0, er1, er2, er3, er4, er5, er6, er7, er8, er9, er10, er11, er12, er13, er14, er15, er16, er17, er18]
   nlinarith only [ep, r3, e0, e1, e2]

lemma fiber_gather{V:Type}[Fintype V](f:V→ Fin 19)(x:V→ℝ)(h:Fin 19→ℝ):
 (∑i,x i*h (f i))=∑j,(∑i,if f i=j then x i else 0)*h j:=by
 simp_rw[sum_mul];rw[sum_comm];apply sum_congr rfl;intro i _;simp only[ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
lemma fiber_quad{V:Type}[Fintype V](f:V→ Fin 19)(x:V→ℝ)(B:Fin 19→ Fin 19→ℝ):
 (∑i,∑j,B (f i) (f j)*x i*x j)=∑p,∑q,B p q*(∑i,if f i=p then x i else 0)*(∑j,if f j=q then x j else 0):=by
 let l (p:Fin 19):ℝ:=∑i,if f i=p then x i else 0
 calc
  _=∑i,x i*∑j,x j*B (f i) (f j):=by apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
  _=∑i,x i*∑q,l q*B (f i) q:=by apply sum_congr rfl;intro i _;rw[fiber_gather f x (fun q=>B (f i) q)]
  _=∑p,l p*∑q,l q*B p q:=fiber_gather f x (fun p=>∑q,l q*B p q)
  _=_:=by apply sum_congr rfl;intro p _;rw[mul_sum];apply sum_congr rfl;intro q _;dsimp only[l];ring
open Finset SimpleGraph
theorem from_loads {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
 (J:Fin 19→Fin 19→Bool) (f:V→Fin 19) (nn:ℕ) (fpad:∀v,(f v).val<nn)
 (hn:0<Fintype.card V)
 (caps:∀I:Finset (Fin 19),(∀i∈I,∀j∈I,J i j=false)→
  27*(univ.filter (fun v=>f v∈I)).card≤8*Fintype.card V)
 (host:∀w:Fin 19→ℝ,(∀i,0≤w i)→(∑i,w i)=1→(∀i:Fin 19,nn ≤ i.val → w i=0)→
  (∀I:Finset (Fin 19),(∀i∈I,∀j∈I,J i j=false)→ (∑i∈I,w i)≤8/27)→
  ∃x:Fin 19→ℝ,(∀i,0≤x i ∧ x i≤w i) ∧ (∑i,x i)=1/2 ∧
  (∑i,∑j,if J i j then x i*x j else 0)≤22/729):
 ∃S:Finset V,S.card=Fintype.card V/2 ∧
 1458*(G.induce (S:Set V)).edgeSet.ncard≤22*(Fintype.card V)^2+
 729*(∑u:V,∑v:V,if G.Adj u v ∧ J (f u) (f v)=false then (1:ℕ)else 0):=by
 classical
 let N:ℝ:=Fintype.card V
 have hN:0<N:=by dsimp only[N];exact_mod_cast hn
 let a (i:Fin 19):ℝ:=∑v:V,if f v=i then 1 else 0
 have pos (i):0≤a i:=by apply sum_nonneg;intro v _;split <;> norm_num
 have total:(∑i,a i)=N:=by dsimp only[a,N];rw[sum_comm];simp
 let w (i:Fin 19):ℝ:=a i/N
 have tot:(∑i,w i)=1:=by dsimp only[w];rw[←sum_div,total,div_self hN.ne']
 have pad (i:Fin 19)(h:nn ≤ i.val):w i=0:=by
  have none (v:V):f v≠i:=by intro e;have t:=fpad v;rw[e]at t;omega
  simp [w,a,none]
 have maskCap (I:Finset (Fin 19))(hi:∀i∈I,∀j∈I,J i j=false):(∑i∈I,w i)≤8/27:=by
  have eq:(∑i∈I,a i)=((univ.filter (fun v:V=>f v∈I)).card:ℝ):=by
   unfold a;rw[sum_comm];simp only[sum_ite_eq,Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter];apply sum_congr rfl;intro v _;split <;> norm_num
  have hc:27*((univ.filter (fun v:V=>f v∈I)).card:ℝ)≤8*N:=by dsimp only[N];exact_mod_cast caps I hi
  dsimp only[w];rw[←sum_div,eq];apply (div_le_iff₀ hN).2;linarith
 obtain ⟨X,box0,half0,energy0⟩:=host w (fun i=>div_nonneg (pos i) hN.le) tot pad maskCap
 let y (i:Fin 19):ℝ:=N*X i
 have box (i):0≤y i ∧ y i≤a i:=by
  refine ⟨mul_nonneg hN.le (box0 i).1,?_⟩
  have Xle:=((le_div_iff₀ hN).mp (box0 i).2);simpa only[y,mul_comm N] using Xle
 have half:(∑i,y i)=N/2:=by dsimp only[y];rw[←mul_sum,half0];ring
 have scale:(∑i,∑j,if J i j then y i*y j else 0) = N^2*(∑i,∑j,if J i j then X i*X j else 0):=by
  rw[mul_sum];apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _
  by_cases h:J i j=true
  · simp only[h,ite_true,y];ring
  · simp [h]
 have hy:(∑i,∑j,if J i j then y i*y j else 0)≤N^2*(22/729):=by
  rw[scale];exact mul_le_mul_of_nonneg_left energy0 (sq_nonneg _)
 let ratio (i:Fin 19):ℝ:=if a i=0 then 0 else y i/a i
 have rb (i):0≤ratio i ∧ ratio i≤1:=by
  unfold ratio;split
  · norm_num
  · rename_i h;have pp:0<a i:=lt_of_le_of_ne (pos i) (Ne.symm h)
    exact ⟨div_nonneg (box i).1 pp.le,(div_le_one pp).2 (box i).2⟩
 let x (v:V):ℝ:=ratio (f v)
 have eq (i):(∑v:V,if f v=i then x v else 0)=y i:=by
  have T:(∑v:V,if f v=i then x v else 0)=a i*ratio i:=by
   dsimp only[a];rw[sum_mul];apply sum_congr rfl;intro v _
   by_cases e:f v=i <;> simp [e,x]
  rw[T];by_cases e:a i=0
  · have := box i;simp only[ratio,if_pos e,e,mul_zero,zero_mul];linarith
  · simp only[ratio,if_neg e];field_simp
 have mass:(∑v,x v)=N/2:=by rw[←half];simp_rw[←eq];rw[sum_comm];simp
 let B (i j:Fin 19):ℝ:=if J i j then 1 else 0
 have template:(∑u:V,∑v:V,B (f u) (f v)*x u*x v)=∑i:Fin 19,∑j:Fin 19,if J i j then y i*y j else 0:=by
  rw[fiber_quad];simp_rw[eq];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;by_cases h:J i j=true
  · simp only[B,if_pos h,one_mul]
  · simp only[B,if_neg h,zero_mul]
 let loss:=(∑u:V,∑v:V,if G.Adj u v ∧ J (f u) (f v)=false then (1:ℕ)else 0)
 have upper:(∑u,∑v,if G.Adj u v then x u*x v else 0)≤(∑u:V,∑v:V,B (f u) (f v)*x u*x v)+(loss:ℝ):=by
  dsimp only[loss];push_cast;rw[←sum_add_distrib];apply sum_le_sum;intro u _;rw[←sum_add_distrib];apply sum_le_sum;intro v _
  dsimp only[B]
  by_cases a:G.Adj u v <;> cases b:J (f u) (f v)
  · have le:x u*x v≤1:=mul_le_one₀ (rb _).2 (rb _).1 (rb _).2
    simpa [a,b] using le
  · simp [a,b]
  · simpa [a,b] using mul_nonneg (rb (f u)).1 (rb (f v)).1
  · simpa [a,b] using mul_nonneg (rb (f u)).1 (rb (f v)).1
 rw[template]at upper
 obtain ⟨S,sz,le⟩:=OMA.R_Erdos128_erdos_128_R2_H3_R6.round_to G x (11*N^2/729+(loss:ℝ)/2) (by positivity) (fun v=>rb (f v)) mass.ge (by linarith only[hy,upper])
 refine ⟨S,sz,?_⟩
 have sol:1458*((G.induce (S:Set V)).edgeSet.ncard:ℝ) ≤22*N^2+729*(loss:ℝ):=by linarith only[le]
 dsimp only[N,loss] at sol
 exact_mod_cast sol
end RamseyFiveEnergy

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H3_R6.H2 := by
 intro classified outside V _ _ G _ order lo hi indep square pent pair degree badmap bad tri
 classical
 have contraS (sol:∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2):False:=by
  obtain ⟨S,sz,pay⟩:=sol
  have large:2*(S:Set V).ncard+1≥Fintype.card V:=by rw[Set.ncard_coe_finset,sz];omega
  exact (not_lt_of_ge pay) (bad _ large)
 by_cases high:5<{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard
 · exact contraS (outside V G tri order lo hi indep degree (Or.inl high))
 by_cases seen:∃e:Fin 13→V,∀i j,G.Adj (e i) (e j) ↔ ((i.val+13-j.val)%13 ∈ ([4,6,7,9]:List ℕ))
 · by_cases cap0:∀I:Finset V,G.IsIndepSet (I:Set V) →27*I.card≤8*Fintype.card V
   · obtain ⟨k,f,pad,legal⟩:=classified V G tri (by omega) seen cap0
     let C (k:Fin 3):ℕ:=(#[124995849739762471406352433523303173754931348297061576901927595201222693634089539242337878061096627471532752,1443465125477676013351905128431484196811788139002365429701824050199753005697176188618937668215504,935147854724338762654157007532518650261905208711664334856009023080580444297496580806652402344656] : Array ℕ)[k.val]?.getD 0
     let nn (k:Fin 3):ℕ:=(#[19,17,17]:Array ℕ)[k.val]?.getD 0
     let J (i j:Fin 19):Bool:=(C k).testBit (19*i.val+j.val)
     change ∀v,(f v).val<nn k at pad
     change ∀u v,G.Adj u v → J (f u) (f v)=true at legal
     have caps (I:Finset (Fin 19))(hi:∀i∈I,∀j∈I,J i j=false):27*(univ.filter (fun v:V=>f v∈I)).card≤8*Fintype.card V:=by
      let S:Finset V:=univ.filter (fun v=>f v∈I)
      apply cap0 S
      intro u hu v hv _ a
      exact Bool.false_ne_true ((hi (f u) (mem_filter.mp hu).2 (f v) (mem_filter.mp hv).2).symm.trans (legal u v a))
     have rule: ∀w:Fin 19→ℝ,(∀i,0≤w i)→(∑i,w i)=1→(∀i:Fin 19,nn k ≤ i.val → w i=0)→
        (∀I:Finset (Fin 19),(∀i∈I,∀j∈I,J i j=false)→(∑i∈I,w i)≤8/27)→
        ∃x:Fin 19→ℝ,(∀i,0≤x i ∧ x i≤w i) ∧ (∑i,x i)=1/2 ∧
          (∑i,∑j,if J i j then x i*x j else 0)≤22/729 := by
      fin_cases k
      · exact RamseyFiveEnergy.sharp182
      · exact RamseyFiveEnergy.sharp857
      · exact RamseyFiveEnergy.sharp923
     obtain ⟨S,sz,le⟩:=RamseyFiveEnergy.from_loads G J f (nn k) pad (by omega) caps rule
     have zero (u v:V):¬(G.Adj u v ∧ J (f u) (f v)=false):=by intro h;exact Bool.false_ne_true (h.2.symm.trans (legal u v h.1))
     simp only[if_neg (zero _ _),Finset.sum_const_zero,mul_zero,add_zero] at le
     exact contraS ⟨S,sz,by omega⟩
   · push_neg at cap0
     exact contraS (outside V G tri order lo hi indep degree (Or.inr (Or.inr cap0)))
 · exact contraS (outside V G tri order lo hi indep degree (Or.inr (Or.inl seen)))
end OMA.R_Erdos128_erdos_128_R2_H3_R6_H2_R2
