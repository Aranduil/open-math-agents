import OMAReductions.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R1_H2_R2

-- Step opg-do-any-three-longest-paths-in-a-connected-graph-have-a-vertex-in-common.R1.H2.R2.H1:
-- hypothesis H1 of reduction opg-do-any-three-longest-paths-in-a-connected-graph-have-a-vertex-in-common.R1.H2.R2
-- Credit: @op200
-- H1 := ∀ (V W : Type) (G : SimpleGraph V) (B : SimpleGraph (V ⊕ W)),
--   (∀ x y, ¬ B.Adj (inl x) (inl y)) →
--   (∀ x y, ¬ B.Adj (inr x) (inr y)) →
--   (∀ x y w, x ≠ y → B.Adj (inl x) (inr w) → B.Adj (inl y) (inr w) → G.Adj x y) →
--   ∀ {a b : V} (p : G.Walk a b), IsLongestPath p →
--     ∀ {s t} (q : B.Walk s t), q.IsPath → q.length ≤ 2 * p.length + 2

/-- The walk-length compression bound already proved inside the reduction as `compression`. -/
theorem OMA.solution : OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R1_H2_R2.H1 :=
  OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R1_H2_R2.compression
