import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R2_H2_R1

/-!
# Proof of `TotalColoringConjecture.total_coloring_conjecture.R1.H3.R2.H2.R1.H2`

When `¬ Nonempty V`, both `V` and `G.edgeSet` are empty, so `G` admits a `(D + 2)`-total
coloring vacuously, hence `G.totalChromaticNumber ≤ D + 2` by `Nat.sInf_le`.
-/

theorem OMA.solution :
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R2_H2_R1.H2 := by
  intro V _ _ G _ D hne _ _ _
  have : IsEmpty V := not_nonempty_iff.mp hne
  have hEdge : ∀ e : G.edgeSet, False := fun e =>
    Sym2.ind (fun u _ => isEmptyElim u) e.val
  have hCol : G.TotalColorable (D + 2) := by
    refine ⟨Sum.elim isEmptyElim (fun e => (hEdge e).elim), ?_, ?_, ?_⟩
    · intro x; exact isEmptyElim x
    · intro f; exact (hEdge f).elim
    · intro x; exact isEmptyElim x
  exact Nat.sInf_le hCol
