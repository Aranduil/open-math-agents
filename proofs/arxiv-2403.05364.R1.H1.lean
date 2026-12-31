import OMAReductions.R_arxiv_2403_05364_R1
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Proof of `H1` for `arxiv-2403.05364.R1` (Brown–Erdős–Sós `d = 2` theorem)

Every pure 2-dimensional complex on `n ≥ 1` vertices without a triangulated 2-sphere has at
most `n^{5/2}` triangles.  For vertices `u ≠ v` the common-link graph is a forest (a cycle would
give a bipyramid), so it has at most `n - 1` edges.  Double counting bounds `∑ d(e) (d(e) - 1)`
by `n^3`, where `d(e)` counts the triangles on the pair `e`, and Cauchy–Schwarz finishes.
-/

theorem OMA.solution : OMA.R_arxiv_2403_05364_R1.H1 := by
  classical
  refine ⟨1, 1, one_pos, fun n hn X hdc _ _ hns => ?_⟩
  set T := X.filter fun A => A.card = 3
  set E := (Finset.univ : Finset (Fin n)).powersetCard 2
  -- `N e` is the set of apexes of the triangles on the pair `e`
  let N : Finset (Fin n) → Finset (Fin n) := fun e =>
    Finset.univ.filter fun u => u ∉ e ∧ insert u e ∈ X
  have h1 : ∑ e ∈ E, (N e).card = 3 * T.card := by
    have h : ∀ e ∈ E, (N e).card = (T.filter (e ⊆ ·)).card := fun e he => by
      have he2 := (Finset.mem_powersetCard.1 he).2
      have : T.filter (e ⊆ ·) = (N e).image (insert · e) := by
        ext F
        simp only [T, N, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hF, h3⟩, h⟩
          obtain ⟨u, hu, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨h, by omega⟩
          exact ⟨u, ⟨hu, hF⟩, rfl⟩
        · rintro ⟨u, ⟨hu, hF⟩, rfl⟩
          exact ⟨⟨hF, by simp [hu, he2]⟩, Finset.subset_insert _ _⟩
      rw [this, Finset.card_image_of_injOn]
      exact fun a ha _ _ h => (Finset.insert_inj (Finset.mem_filter.1 ha).2.1).1 h
    rw [Finset.sum_congr rfl h, mul_comm]
    refine (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      fun e F : Finset (Fin n) => e ⊆ F).trans (Finset.sum_const_nat fun F hF => ?_)
    have : E.filter (· ⊆ F) = F.powersetCard 2 := by
      ext
      simp [E, and_comm]
    rw [Finset.bipartiteBelow, this, Finset.card_powersetCard, (Finset.mem_filter.1 hF).2]
    rfl
  have h2 : ∑ e ∈ E, (N e).offDiag.card ≤ n ^ 3 := by
    have swap := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := E)
      (t := Finset.univ) fun e p => p ∈ (N e).offDiag
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow, Finset.filter_univ_mem] at swap
    rw [swap]
    refine (Finset.sum_le_card_nsmul _ _ (n - 1) fun ⟨u, v⟩ _ => ?_).trans
      (by simpa [pow_three'] using Nat.mul_le_mul_left (n * n) (Nat.sub_le n 1))
    -- the common-link graph of `u` and `v`
    let G := SimpleGraph.fromRel fun a b : Fin n => (u, v) ∈ (N {a, b}).offDiag
    refine (Finset.card_le_card (t := G.edgeFinset.image Sym2.toFinset) fun e he => ?_).trans
      (Finset.card_image_le.trans ?_)
    · obtain ⟨he, h⟩ := Finset.mem_filter.1 he
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 he).2
      exact Finset.mem_image.2 ⟨s(a, b), SimpleGraph.mem_edgeFinset.2 ⟨hab, Or.inl h⟩,
        Sym2.toFinset_mk_eq⟩
    have hG : G.IsAcyclic := by
      rw [SimpleGraph.isAcyclic_iff_free_cycleGraph]
      intro k hk ⟨f⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      have h i : (u, v) ∈ (N {f i, f (i + 1)}).offDiag := by
        have : G.Adj (f i) (f (i + 1)) := f.toHom.map_rel (by simp [SimpleGraph.cycleGraph_adj])
        exact this.2.elim id fun h => by rw [Finset.pair_comm]; exact h
      simp only [N, Finset.mem_offDiag, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact hns (OMA.R_arxiv_2403_05364_R1.bipyramid_contains_sphere X hdc u v (h 0).2.2 f
        f.injective (fun i e => (h i).1.1 (by simp [e])) (fun i e => (h i).2.1.1 (by simp [e]))
        (fun i => (h i).1.2) (fun i => (h i).2.1.2))
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨S, hle, -, hS⟩ :=
      SimpleGraph.connected_top.exists_isTree_le_of_le_of_isAcyclic le_top hG
    have := Finset.card_le_card (SimpleGraph.edgeFinset_mono hle)
    have := hS.card_edgeFinset
    rw [Fintype.card_fin] at this
    omega
  have hcs : (3 * T.card) ^ 2 ≤ E.card * (n ^ 3 + 3 * T.card) := by
    rw [← h1]
    refine sq_sum_le_card_mul_sum_sq.trans (Nat.mul_le_mul_left _ ?_)
    rw [Finset.sum_congr rfl fun e _ => show (N e).card ^ 2 = (N e).offDiag.card + (N e).card by
      rw [Finset.offDiag_card, sq, Nat.sub_add_cancel (Nat.le_mul_self _)], Finset.sum_add_distrib]
    exact Nat.add_le_add_right h2 _
  have hE : (E.card : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    simpa [E] using Nat.choose_le_pow_div (α := ℝ) 2 n
  have h5 : ((n : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 = (n : ℝ) ^ 5 := by
    rw [← Real.rpow_mul_natCast n.cast_nonneg]
    norm_num
  have h25 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ ((5 : ℝ) / 2) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (x := n) (y := 2) (z := 5 / 2)
      (by exact_mod_cast hn) (by norm_num)
  rw [one_mul]
  by_contra! h
  have key := (show ((3 : ℝ) * T.card) ^ 2 ≤ E.card * ((n : ℝ) ^ 3 + 3 * T.card) by
    exact_mod_cast hcs).trans (mul_le_mul_of_nonneg_right hE (by positivity))
  nlinarith [pow_lt_pow_left₀ h (by positivity) two_ne_zero,
    mul_le_mul_of_nonneg_right (h25.trans h.le) (T.card.cast_nonneg (α := ℝ))]
