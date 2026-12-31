import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5
import Mathlib
/-! Five-negative Petersen host reduction.
The structural hypothesis is a sharp 26-neighbourhood bound for every triangle-free
finite graph with at most five negative adjacency eigenvalues and an induced
Petersen copy; isolated vertices are allowed. The Petersen matrix is the explicitly
listed 10-site binary adjacency code. The second hypothesis is the sparse-half
claim for arbitrary homomorphic preimages of these bounded-neighbourhood hosts,
including arbitrary unequal fibres and missing edges. The last hypothesis retains
only graphs that have no homomorphism to a Petersen-containing host with at most
five negative eigenvalues (in addition to the already excluded four-negative hosts).
The reduction itself does not assume any unmerged proof or claim the unrestricted
sparse-half conjecture. Credit @damred for the proposed sharp structural theorem
and @iskamag for the previously merged low-degree core. -/
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H3_R5
open SimpleGraph Finset
def H1 : Prop :=
 ∀ (W:Type) [Fintype W] [DecidableEq W] (J:SimpleGraph W) [DecidableRel J.Adj],
 J.CliqueFree 3 → {i|(J.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤5 →
 (∃e:Fin 10→W, (∀i j:Fin 10, J.Adj (e i) (e j) ↔ ((getElem? (#[896,608,336,176,524,266,134,73,37,19]:Array ℕ) i.val).getD 0).testBit j.val = true)) → (Set.range J.neighborSet).ncard≤26

def H2 : Prop :=
 ∀ (V:Type) [Fintype V] (G:SimpleGraph V) (W:Type) [Fintype W] [DecidableEq W]
 (J:SimpleGraph W) [DecidableRel J.Adj],
 J.CliqueFree 3 → {i|(J.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤5 →
 (∃e:Fin 10→W, (∀i j:Fin 10, J.Adj (e i) (e j) ↔ ((getElem? (#[896,608,336,176,524,266,134,73,37,19]:Array ℕ) i.val).getD 0).testBit j.val = true)) → (Set.range J.neighborSet).ncard≤26 → Nonempty (G →g J) →
 ∃T:Finset V,T.card=Fintype.card V/2∧50*(G.induce (T:Set V)).edgeSet.ncard≤Fintype.card V^2

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    12 ≤ Fintype.card V →
    73 * Fintype.card V ^ 2 < 800 * G.edgeSet.ncard →
    500000 * G.edgeSet.ncard < 99999 * Fintype.card V ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ a b c d e : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
      c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    (∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →

    (∀ (W : Type) [Fintype W] [DecidableEq W] (J : SimpleGraph W) [DecidableRel J.Adj],
      J.CliqueFree 3 → {i | (J.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard ≤ 4 →
      IsEmpty (G →g J)) →
    (∀ (W:Type) [Fintype W] [DecidableEq W] (J:SimpleGraph W) [DecidableRel J.Adj],
      J.CliqueFree 3 → {i|(J.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤5 →
      (∃e:Fin 10→W, (∀i j:Fin 10, J.Adj (e i) (e j) ↔ ((getElem? (#[896,608,336,176,524,266,134,73,37,19]:Array ℕ) i.val).getD 0).testBit j.val = true)) → IsEmpty (G →g J)) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    ¬ G.CliqueFree 3


theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R2_H3_R5.H3 := by
 intro structural sparse residual V _ G hn hlo hhi hi hc4 hc5 hp hm low bad tri
 classical
 have nt : ∀ (W:Type) [Fintype W] [DecidableEq W] (J:SimpleGraph W) [DecidableRel J.Adj],
      J.CliqueFree 3 → {i|(J.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤5 →
      (∃e:Fin 10→W, (∀i j:Fin 10, J.Adj (e i) (e j) ↔ ((getElem? (#[896,608,336,176,524,266,134,73,37,19]:Array ℕ) i.val).getD 0).testBit j.val = true)) → IsEmpty (G →g J) := by
   intro W _ _ J _ htri hcap hp
   refine ⟨fun f=>?_⟩
   obtain ⟨T,sz,pay⟩:=sparse V G W J htri hcap hp (structural W J htri hcap hp) ⟨f⟩
   exact (not_lt_of_ge pay) (bad (T:Set V) (by rw[Set.ncard_coe_finset,sz];omega))
 exact residual V G hn hlo hhi hi hc4 hc5 hp hm low nt bad tri
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H3_R5
