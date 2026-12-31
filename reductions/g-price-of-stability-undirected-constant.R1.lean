import OMAStatements.S_g_price_of_stability_undirected_constant

-- Reduction g-price-of-stability-undirected-constant.R1 of Constant price of stability for undirected network design
-- Credit: @thatoneguy006
-- TCS-7508. Anshelevich et al., https://doi.org/10.1137/070680096
-- Thanks to @Allknowingroger, @tygyh and @isaiahadams7 for the potential analysis,
-- and to @Harry-Jing for pointing out the Kawase–Makino obstruction to global minima.

namespace OMA.R_g_price_of_stability_undirected_constant_R1

open OMA.S_g_price_of_stability_undirected_constant

/-- Rosenthal's exact change identity for a single path replacement. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (G : Game n k),
    let Φ := fun P : Profile G => ∑ e : Sym2 (Fin n), G.cost e *
      (∑ j ∈ Finset.range (users G P e), (1 : ℝ) / ((j : ℝ) + 1))
    ∀ (P : Profile G) (i : Fin k) (q : G.graph.Path (G.source i) (G.target i)),
      Φ (Function.update P i q) - Φ P =
        payment G (Function.update P i q) i - payment G P i

/-- A local charging rule. Start at a social optimum, allowing a choice among ties.
When an improvement is available, choose one profitable move whose newly opened
edges are covered by credits and released edges. Temporary debt is allowed, but
a profile in debt must have another such move. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n k : ℕ) (G : Game n k) (Q : Profile G),
    (∀ T, socialCost G Q ≤ socialCost G T) →
    ∃ (S : Profile G) (credit : Profile G → ℝ),
      socialCost G S = socialCost G Q ∧ credit S ≤ C * socialCost G Q ∧
      ∀ P : Profile G, (credit P < 0 ∨
          ∃ (i : Fin k) (q : G.graph.Path (G.source i) (G.target i)),
            payment G (Function.update P i q) i < payment G P i) →
        ∃ (j : Fin k) (p : G.graph.Path (G.source j) (G.target j)),
          let R := Function.update P j p
          let U := fun T : Profile G => Finset.univ.biUnion (usedBy G T)
          payment G R j < payment G P j ∧
          credit R + (∑ e ∈ U R \ U P, G.cost e) ≤
            credit P + (∑ e ∈ U P \ U R, G.cost e)

/-- Common edges have identical cost before and after a move. -/
lemma edge_account {n k : ℕ} (G : Game n k) (P R : Profile G) (a b : ℝ)
    (charge : b + (∑ e ∈ (Finset.univ.biUnion (usedBy G R)) \
        (Finset.univ.biUnion (usedBy G P)), G.cost e) ≤
      a + (∑ e ∈ (Finset.univ.biUnion (usedBy G P)) \
        (Finset.univ.biUnion (usedBy G R)), G.cost e)) :
    b + socialCost G R ≤ a + socialCost G P := by
  let U := Finset.univ.biUnion (usedBy G P)
  let V := Finset.univ.biUnion (usedBy G R)
  change b + (∑ e ∈ V \ U, G.cost e) ≤ a + (∑ e ∈ U \ V, G.cost e) at charge
  change b + (∑ e ∈ V, G.cost e) ≤ a + (∑ e ∈ U, G.cost e)
  rw [← Finset.sum_inter_add_sum_sdiff V U, ← Finset.sum_inter_add_sum_sdiff U V,
    Finset.inter_comm V U]
  linarith only [charge]

lemma along_moves {α : Type} (move : α → α → Prop) (value : α → ℝ)
    (bounded : ∀ P R, move P R → value R ≤ value P) {S T : α}
    (path : Relation.ReflTransGen move S T) : value T ≤ value S := by
  induction path with
  | refl => exact le_rfl
  | tail _ edge ih => exact (bounded _ _ edge).trans ih

theorem main : H1 → H2 → type_of% @OMA.S_g_price_of_stability_undirected_constant.main := by
  classical
  intro identity
  rintro ⟨C, hC, strategy⟩
  refine ⟨C + 1, ?_⟩
  intro n k G
  have feasible (i : Fin k) : Nonempty (G.graph.Path (G.source i) (G.target i)) :=
    (G.connected i).elim_path (fun p => ⟨p⟩)
  let initial : Profile G := fun i => Classical.choice (feasible i)
  obtain ⟨Q, _, cheapest⟩ := Finset.exists_min_image (Finset.univ : Finset (Profile G))
    (socialCost G) ⟨initial, Finset.mem_univ _⟩
  have best (T : Profile G) := cheapest T (Finset.mem_univ T)
  obtain ⟨S, credit, tie, start, chooseMove⟩ := strategy n k G Q best
  let Φ := fun P : Profile G => ∑ e : Sym2 (Fin n), G.cost e *
    (∑ j ∈ Finset.range (users G P e), (1 : ℝ) / ((j : ℝ) + 1))
  let U := fun T : Profile G => Finset.univ.biUnion (usedBy G T)
  let move := fun P R : Profile G =>
    (∃ (i : Fin k) (q : G.graph.Path (G.source i) (G.target i)),
      R = Function.update P i q ∧ payment G R i < payment G P i) ∧
    credit R + (∑ e ∈ U R \ U P, G.cost e) ≤ credit P + (∑ e ∈ U P \ U R, G.cost e)
  let reachable : Set (Profile G) := {P | Relation.ReflTransGen move S P}
  have seed : S ∈ reachable := Relation.ReflTransGen.refl
  obtain ⟨P, path, low⟩ := Set.exists_min_image reachable Φ (Set.toFinite _) ⟨S, seed⟩
  have terminal : ¬ (credit P < 0 ∨
      ∃ (i : Fin k) (q : G.graph.Path (G.source i) (G.target i)),
        payment G (Function.update P i q) i < payment G P i) := by
    intro trigger
    obtain ⟨j, p, win, charge⟩ := chooseMove P trigger
    let R := Function.update P j p
    have edge : move P R := ⟨⟨j, p, rfl, win⟩, charge⟩
    have further : R ∈ reachable := Relation.ReflTransGen.tail path edge
    have eq : Φ R - Φ P = payment G R j - payment G P j := identity n k G P j p
    have drop : Φ R < Φ P := sub_neg.mp (eq.trans_lt (sub_neg.mpr win))
    exact (low R further).not_gt drop
  have paid : 0 ≤ credit P := le_of_not_gt (fun h => terminal (Or.inl h))
  have stable : IsNash G P := fun i q =>
    le_of_not_gt (fun h => terminal (Or.inr ⟨i, q, h⟩))
  have bound : credit P + socialCost G P ≤ credit S + socialCost G S :=
    along_moves move (fun R => credit R + socialCost G R)
      (fun T R edge => edge_account G T R _ _ edge.2) path
  refine ⟨P, stable, ?_⟩
  intro T
  calc
    socialCost G P ≤ (C + 1) * socialCost G Q := by
      rw [add_mul, one_mul]
      linarith only [paid, bound, start, tie]
    _ ≤ (C + 1) * socialCost G T :=
      mul_le_mul_of_nonneg_left (best T) (by linarith only [hC])

end OMA.R_g_price_of_stability_undirected_constant_R1
