import OMAReductions.R_opg_strong_edge_colouring_conjecture_R1_H2_R1_H2_R1

-- Credit: @yi908478-oss
/-!
# A small-order range for strong edge colouring

An injective colouring gives the proposed bound as soon as twice the
degree sum is within the numerator of the bound. In particular this
covers graphs of order at most ten and maximum degree at least four.
No structural restriction on the two parts of a bipartition is needed.
-/

open SimpleGraph OMA.S_opg_strong_edge_colouring_conjecture

namespace SmallStrong

theorem byOrder {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (he : Even G.maxDegree → 2 * Fintype.card V ≤ 5 * G.maxDegree)
    (ho : Odd G.maxDegree → 2 * Fintype.card V + 2 ≤ 5 * G.maxDegree) :
    ∃ (m : ℕ) (c : G.edgeSet → Fin m), IsStrongEdgeColouring G c ∧
      (Even G.maxDegree → 4*m ≤ 5*G.maxDegree^2) ∧
      (Odd G.maxDegree → 4*m + 2*G.maxDegree ≤ 5*G.maxDegree^2+1) := by
  classical
  let name := Fintype.equivFin G.edgeSet
  have h : 2 * Fintype.card G.edgeSet ≤ Fintype.card V * G.maxDegree := by
    rw [G.card_edgeSet, ← G.sum_degrees_eq_twice_card_edges]
    calc
      _ ≤ ∑ _ : V, G.maxDegree :=
        Finset.sum_le_sum fun v _ => G.degree_le_maxDegree v
      _ = _ := by simp
  refine ⟨_, name, fun e f hne heq => (hne (name.injective heq)).elim, ?_, ?_⟩
  · intro heven
    have h' := Nat.mul_le_mul_right G.maxDegree (he heven)
    nlinarith only [h, h']
  · intro hodd
    have h' := Nat.mul_le_mul_right G.maxDegree (ho hodd)
    nlinarith only [h, h']

end SmallStrong

theorem OMA.solution : OMA.R_opg_strong_edge_colouring_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro V _ G _ hn hd _
  refine SmallStrong.byOrder G (fun _ => by omega) ?_
  rintro ⟨j,hj⟩
  omega
