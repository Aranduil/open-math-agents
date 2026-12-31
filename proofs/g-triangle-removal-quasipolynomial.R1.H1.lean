import OMAReductions.R_g_triangle_removal_quasipolynomial_R1
import Mathlib

-- Step g-triangle-removal-quasipolynomial.R1.H1
-- Credit: @charlesbreeze
-- Credit: @sbkoth for the statement and @tygyh for the note on the epsilon range.
-- Source: https://vaclavrozhon.github.io/TCS500/
-- Credit: J. Fox on graph removal and O. Goldreich on property testing, cited by TCS-1029.
-- Source: https://www.wisdom.weizmann.ac.il/~oded/PDF/pt-v3.pdf
-- Credit: @thatoneguy006 for the R1 reduction and H1 statement.
-- Source: https://lefttosolve.com/r/186766
-- Credit: Gemini Neon for the maximal packing proof and its revision.
-- Credit: GPT-6 for the edge set and cardinality review, integration and verification.

private lemma exists_ordered_triangle {n : ℕ} {G : SimpleGraph (Fin n)}
    {u v w : Fin n} (huv : G.Adj u v) (hvw : G.Adj v w) (huw : G.Adj u w) :
    ∃ a b c : Fin n, a < b ∧ b < c ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj a c := by
  have h1 : u ≠ v := huv.ne
  have h2 : v ≠ w := hvw.ne
  have h3 : u ≠ w := huw.ne
  rcases lt_or_gt_of_ne h1 with h1 | h1 <;>
  rcases lt_or_gt_of_ne h2 with h2 | h2 <;>
  rcases lt_or_gt_of_ne h3 with h3 | h3
  · exact ⟨u, v, w, h1, h2, huv, hvw, huw⟩
  · exact absurd (lt_trans h1 h2) (not_lt.mpr h3.le)
  · exact ⟨u, w, v, h3, h2, huw, hvw.symm, huv⟩
  · exact ⟨w, u, v, h3, h1, huw.symm, huv, hvw.symm⟩
  · exact ⟨v, u, w, h1, h3, huv.symm, huw, hvw⟩
  · exact ⟨v, w, u, h2, h3, hvw, huw.symm, huv.symm⟩
  · exact absurd (lt_trans h2 h1) (not_lt.mpr h3.le)
  · exact ⟨w, v, u, h2, h1, hvw.symm, huv.symm, huw.symm⟩

open OMA.S_g_triangle_removal_quasipolynomial OMA.R_g_triangle_removal_quasipolynomial_R1 in
theorem OMA.solution : OMA.R_g_triangle_removal_quasipolynomial_R1.H1 := by
  classical
  intro n ε _ _ G hfar
  let IsPacking (Q : Finset (Finset (Sym2 (Fin n)))) : Prop :=
    (Q : Set (Finset (Sym2 (Fin n)))).Pairwise Disjoint ∧
    ∀ t ∈ Q, ∃ u v w : Fin n, u < v ∧ v < w ∧
      t = {s(u, v), s(v, w), s(u, w)} ∧
      G.Adj u v ∧ G.Adj v w ∧ G.Adj u w
  let S : Finset (Finset (Finset (Sym2 (Fin n)))) := Finset.univ.filter IsPacking
  have hS_nonempty : S.Nonempty := ⟨∅, by simp [S, IsPacking]⟩
  obtain ⟨P, hP_mem, hP_max⟩ := Finset.exists_max_image S Finset.card hS_nonempty
  have hP_pack : IsPacking P := (Finset.mem_filter.mp hP_mem).2
  rcases hP_pack with ⟨hP_disj, hP_tri⟩
  let F : Finset (Sym2 (Fin n)) := P.biUnion id
  have hF_sub : (F : Set (Sym2 (Fin n))) ⊆ G.edgeSet := by
    intro e he
    obtain ⟨t, htP, het⟩ := Finset.mem_biUnion.mp he
    change e ∈ t at het
    obtain ⟨u, v, w, _, _, rfl, huv, hvw, huw⟩ := hP_tri t htP
    simp only [Finset.mem_insert, Finset.mem_singleton] at het
    rcases het with rfl | rfl | rfl
    · exact huv
    · exact hvw
    · exact huw
  have htf : IsTriangleFree (G.deleteEdges (F : Set (Sym2 (Fin n)))) := by
    intro u v w ⟨huv, hvw, huw⟩
    obtain ⟨a, b, c, hab, hbc, hab_adj, hbc_adj, hac_adj⟩ :=
      exists_ordered_triangle huv hvw huw
    rw [SimpleGraph.deleteEdges_adj] at hab_adj hbc_adj hac_adj
    let t₀ : Finset (Sym2 (Fin n)) := {s(a, b), s(b, c), s(a, c)}
    have ht₀_disj : ∀ t ∈ P, Disjoint t₀ t := by
      intro t htP
      refine Finset.disjoint_left.mpr ?_
      intro e het₀ het
      have heF : e ∈ F := Finset.mem_biUnion.mpr ⟨t, htP, het⟩
      simp only [t₀, Finset.mem_insert, Finset.mem_singleton] at het₀
      rcases het₀ with rfl | rfl | rfl
      · exact hab_adj.2 heF
      · exact hbc_adj.2 heF
      · exact hac_adj.2 heF
    have ht₀_not_mem : t₀ ∉ P := by
      intro ht₀P
      have habF : s(a, b) ∈ F :=
        Finset.mem_biUnion.mpr ⟨t₀, ht₀P, by simp [t₀]⟩
      exact hab_adj.2 habF
    have h_ins_mem : insert t₀ P ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [Finset.coe_insert, Set.pairwise_insert]
        exact ⟨hP_disj, fun t ht _ => ⟨ht₀_disj t ht, (ht₀_disj t ht).symm⟩⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | htP
        · exact ⟨a, b, c, hab, hbc, rfl, hab_adj.1, hbc_adj.1, hac_adj.1⟩
        · exact hP_tri t htP
    have h_le : (insert t₀ P).card ≤ P.card := hP_max (insert t₀ P) h_ins_mem
    rw [Finset.card_insert_of_notMem ht₀_not_mem] at h_le
    omega
  have hF_card : F.card ≤ P.card * 3 := by
    refine Finset.card_biUnion_le_card_mul P id 3 ?_
    intro t ht
    obtain ⟨u, v, w, _, _, rfl, _, _, _⟩ := hP_tri t ht
    exact Finset.card_le_three
  have hfar_F : ε * (n : ℝ) ^ 2 ≤ (F.card : ℝ) := hfar F htf
  have hF_card_real : (F.card : ℝ) ≤ (P.card : ℝ) * 3 := by exact_mod_cast hF_card
  have hP_bound : ε / 3 * (n : ℝ) ^ 2 ≤ (P.card : ℝ) := by linarith
  let H : SimpleGraph (Fin n) := G.deleteEdges ((F : Set (Sym2 (Fin n)))ᶜ)
  refine ⟨H, ?_, P, hP_disj, ?_, ?_, hP_bound⟩
  · intro x y h
    exact (SimpleGraph.deleteEdges_adj.mp h).1
  · intro t ht
    obtain ⟨u, v, w, huv, hvw, rfl, _, _, _⟩ := hP_tri t ht
    exact ⟨u, v, w, huv, hvw, rfl⟩
  · dsimp only [H]
    rw [SimpleGraph.edgeSet_deleteEdges, Set.sdiff_compl, Set.inter_eq_right.mpr hF_sub]
    ext e
    simp [F]
