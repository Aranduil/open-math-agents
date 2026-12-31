import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R3_H2_R1

-- Credit: @bigdegenenergy
-- Adapted from the accepted root reduction proof R1.H2.

/-!
Cayley's formula for the complete graph on `Fin k`.

Proof: a spanning tree is encoded by its parent map towards the root (each non-root vertex points
to a neighbour strictly closer to the root). Parent maps are counted through rooted forest maps
(non-root vertices `U` pointing into `U ∪ R`, with a strictly decreasing rank), using the
first-layer recursion `F(U, R) = ∑_{A ⊆ U} |R| ^ |A| F(U - A, A)` and the binomial theorem,
giving `F(U, R) (|U| + |R|) = |R| (|U| + |R|) ^ |U|`.
-/

namespace OMA.CayleyH2Aux

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

open Classical in
noncomputable def Fo (U R : Finset α) : Finset (α → α) :=
  univ.filter fun f => (∀ x, x ∉ U → f x = x) ∧ (∀ x ∈ U, f x ∈ U ∪ R) ∧
    ∃ ρ : α → ℕ, ∀ x ∈ U, ρ (f x) < ρ x

theorem mem_Fo {U R : Finset α} {f : α → α} : f ∈ Fo U R ↔
    (∀ x, x ∉ U → f x = x) ∧ (∀ x ∈ U, f x ∈ U ∪ R) ∧
      ∃ ρ : α → ℕ, ∀ x ∈ U, ρ (f x) < ρ x := by
  simp [Fo]

theorem card_Fo (U : Finset α) : ∀ R, Disjoint U R →
    (Fo U R).card * (U.card + R.card) = R.card * (U.card + R.card) ^ U.card := by
  induction U using Finset.strongInduction with
  | _ U ih =>
    intro R hUR
    rcases U.eq_empty_or_nonempty with rfl | hU
    · rw [show Fo ∅ R = {id} by ext; simp [mem_Fo, funext_iff]]
      simp
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 (card_pos.2 hU)
    have key : ∀ A ∈ U.powerset,
        ((Fo U R).filter fun f => U.filter (fun x => f x ∈ R) = A).card * (n + 1) =
          A.card * (n + 1) ^ (n + 1 - A.card) * R.card ^ A.card := by
      intro A hA
      rw [mem_powerset] at hA
      have e : ((Fo U R).filter fun f => U.filter (fun x => f x ∈ R) = A).card =
          (Fo (U \ A) A ×ˢ Fintype.piFinset fun x => if x ∈ A then R else {x}).card := by
        apply card_nbij' (fun f => (A.piecewise id f, A.piecewise f id))
          (fun p => A.piecewise p.2 p.1)
        · intro f hf
          obtain ⟨hF, rfl⟩ := mem_filter.1 hf
          obtain ⟨hfix, hmap, ρ, hρ⟩ := mem_Fo.1 hF
          refine mem_product.2 ⟨mem_Fo.2 ⟨fun x hx => ?_, fun x hx => ?_, ρ, fun x hx => ?_⟩,
            Fintype.mem_piFinset.2 fun x => ?_⟩
          · by_cases h : x ∈ U <;> simp_all [piecewise]
          · obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
            simp only [sdiff_union_of_subset hA, piecewise_eq_of_notMem _ _ _ h2]
            exact (mem_union.1 (hmap x h1)).resolve_right fun h => h2 (mem_filter.2 ⟨h1, h⟩)
          · obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
            simp only [piecewise_eq_of_notMem _ _ _ h2]
            exact hρ x h1
          · split_ifs with h <;> simp_all [piecewise]
        · rintro ⟨g, h⟩ hgh
          simp only [mem_coe, mem_product, mem_Fo, Fintype.mem_piFinset,
            sdiff_union_of_subset hA] at hgh
          obtain ⟨⟨gfix, gmap, ρ, hρ⟩, hh⟩ := hgh
          have hR : ∀ x ∈ A, h x ∈ R := fun x hx => by simpa [hx] using hh x
          refine mem_filter.2 ⟨mem_Fo.2 ⟨fun x hx => ?_, fun x hx => ?_,
            fun x => if x ∈ U then ρ x + 1 else 0, fun x hx => ?_⟩, ?_⟩
          · simp [mt (@hA x) hx, gfix x, hx]
          · by_cases hxA : x ∈ A <;> simp [hxA, hR, gmap x, hx]
          · by_cases hxA : x ∈ A
            · simp [hxA, hx, disjoint_right.1 hUR (hR x hxA)]
            · simpa [hxA, hx, gmap x] using hρ x (mem_sdiff.2 ⟨hx, hxA⟩)
          · ext x
            by_cases hxA : x ∈ A
            · simp [hxA, hA hxA, hR]
            · simpa [hxA] using fun hx => disjoint_left.1 hUR (gmap x (mem_sdiff.2 ⟨hx, hxA⟩))
        · intro f _
          ext x
          by_cases hx : x ∈ A <;> simp [hx]
        · rintro ⟨g, h⟩ hgh
          simp only [mem_coe, mem_product, mem_Fo, Fintype.mem_piFinset] at hgh
          ext x <;> by_cases hx : x ∈ A <;> simp [hx]
          · exact (hgh.1.1 x (by simp [hx])).symm
          · simpa [hx, eq_comm] using hgh.2 x
      rw [e, card_product]
      simp only [Fintype.card_piFinset, apply_ite card, card_singleton, prod_ite_mem, univ_inter,
        prod_const]
      rw [mul_right_comm]
      congr 1
      rcases A.eq_empty_or_nonempty with rfl | hAne
      · have : Fo U ∅ = ∅ := eq_empty_of_forall_notMem fun f hf => by
          obtain ⟨-, hmap, ρ, hρ⟩ := mem_Fo.1 hf
          obtain ⟨x, hx, hmin⟩ := exists_min_image U ρ hU
          exact (hmin _ (by simpa using hmap x hx)).not_gt (hρ x hx)
        simp [this]
      · have := ih _ (sdiff_ssubset hA hAne) A sdiff_disjoint
        rwa [card_sdiff_add_card_eq_card hA, card_sdiff_of_subset hA, hn] at this
    have h3 : (Fo U R).card = R.card * (R.card + (n + 1)) ^ n := by
      refine Nat.eq_of_mul_eq_mul_right n.add_one_pos ?_
      rw [card_eq_sum_card_fiberwise (f := fun f => U.filter (fun x => f x ∈ R))
          (t := U.powerset), sum_mul, sum_congr rfl key,
        sum_powerset_apply_card (fun j => j * (n + 1) ^ (n + 1 - j) * R.card ^ j), hn,
        sum_range_succ', add_pow R.card, mul_sum, sum_mul]
      simp only [zero_mul, smul_zero, add_zero]
      refine sum_congr rfl fun i _ => ?_
      rw [smul_eq_mul, Nat.succ_sub_succ, ← mul_assoc, ← mul_assoc, ← Nat.add_one_mul_choose_eq,
        Nat.cast_id, pow_succ]
      ring
      exact fun _ _ => mem_powerset.2 (filter_subset _ _)
    rw [h3, hn]
    ring

def Phi (r : α) (f : α → α) : Set (Sym2 α) := (fun x => s(x, f x)) '' {r}ᶜ

theorem ncard_Phi {r : α} {f : α → α} {ρ : α → ℕ} (hρ : ∀ x, x ≠ r → ρ (f x) < ρ x) :
    Nat.card (Phi r f) + 1 = Nat.card α := by
  rw [Nat.card_coe_set_eq, Phi, Set.InjOn.ncard_image, ← Set.ncard_add_ncard_compl {r},
    Set.ncard_singleton, add_comm]
  intro x hx y hy h
  rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h1, h2⟩
  · exact h
  · have a := hρ x hx
    have b := hρ y hy
    rw [h2] at a
    rw [← h1] at b
    omega

theorem edge_eq {T : Set (Sym2 α)} (h : T ⊆ (⊤ : SimpleGraph α).edgeSet) :
    (SimpleGraph.fromEdgeSet T).edgeSet = T := by
  rw [SimpleGraph.edgeSet_top, Set.subset_compl_iff_disjoint_right] at h
  rw [SimpleGraph.edgeSet_fromEdgeSet, h.sdiff_eq_left]

theorem Phi_tree {r : α} {f : α → α} {ρ : α → ℕ} (hρ : ∀ x, x ≠ r → ρ (f x) < ρ x) :
    Phi r f ⊆ (⊤ : SimpleGraph α).edgeSet ∧ (SimpleGraph.fromEdgeSet (Phi r f)).IsTree := by
  have : Nonempty α := ⟨r⟩
  have ne : ∀ x, x ≠ r → x ≠ f x := fun x hx h => (hρ x hx).ne (congrArg ρ h.symm)
  have sub : Phi r f ⊆ (⊤ : SimpleGraph α).edgeSet := by
    rintro _ ⟨x, hx, rfl⟩
    exact ne x hx
  have reach : ∀ x, (SimpleGraph.fromEdgeSet (Phi r f)).Reachable x r := fun x => by
    induction x using (measure ρ).wf.induction with
    | _ x ih =>
      by_cases hx : x = r
      · rw [hx]
      · have h : (SimpleGraph.fromEdgeSet (Phi r f)).Adj x (f x) := ⟨⟨x, hx, rfl⟩, ne x hx⟩
        exact h.reachable.trans (ih _ (hρ x hx))
  refine ⟨sub, ?_⟩
  rw [SimpleGraph.isTree_iff_connected_and_card, edge_eq sub]
  exact ⟨⟨fun u v => (reach u).trans (reach v).symm⟩, ncard_Phi hρ⟩

theorem Phi_inj {r : α} {f g : α → α} {ρ : α → ℕ} (hρ : ∀ x, x ≠ r → ρ (f x) < ρ x)
    (hf : f r = r) (hg : g r = r) (h : Phi r f = Phi r g) : f = g := by
  funext x
  induction x using (measure ρ).wf.induction with
  | _ x ih =>
    by_cases hx : x = r
    · rw [hx, hf, hg]
    · obtain ⟨z, hz, hze⟩ : s(x, f x) ∈ Phi r g := h ▸ ⟨x, hx, rfl⟩
      rcases Sym2.eq_iff.1 hze with ⟨rfl, h1⟩ | ⟨rfl, h2⟩
      · exact h1.symm
      · have a := hρ x hx
        have b := hρ _ hz
        rw [ih _ a, h2] at b
        omega

theorem Phi_surj (r : α) {G : SimpleGraph α} (hG : G.IsTree) :
    ∃ f : α → α, f r = r ∧ ∃ ρ : α → ℕ, (∀ x, x ≠ r → ρ (f x) < ρ x) ∧ Phi r f = G.edgeSet := by
  have hp : ∀ x, x ≠ r → ∃ p, G.Adj x p ∧ G.dist p r < G.dist x r := fun x hx => by
    obtain ⟨w, hw⟩ := (hG.connected.preconnected x r).exists_walk_length_eq_dist
    cases w with
    | nil => exact absurd rfl hx
    | cons h w => exact ⟨_, h, (Nat.lt_succ_of_le (SimpleGraph.dist_le w)).trans_eq hw⟩
  choose! p hp using hp
  have hρ : ∀ x, x ≠ r → G.dist (Function.update p r r x) r < G.dist x r := fun x hx => by
    simp [hx, hp x hx]
  refine ⟨Function.update p r r, Function.update_self _ _ _, fun x => G.dist x r, hρ,
    Set.eq_of_subset_of_ncard_le ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    simp [show x ≠ r from hx, hp x hx]
  · have := (SimpleGraph.isTree_iff_connected_and_card.1 hG).2
    have := ncard_Phi (ρ := (G.dist · r)) hρ
    simp only [← Nat.card_coe_set_eq]
    omega

end OMA.CayleyH2Aux

theorem OMA.solution : OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R3_H2_R1.H2 := by
  intro k hk
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have mem : ∀ f : Fin (n + 2) → Fin (n + 2), f ∈ OMA.CayleyH2Aux.Fo {0}ᶜ {0} ↔
      f 0 = 0 ∧ ∃ ρ : Fin (n + 2) → ℕ, ∀ x, x ≠ 0 → ρ (f x) < ρ x := fun f => by
    simp [OMA.CayleyH2Aux.mem_Fo]
  have h := OMA.CayleyH2Aux.card_Fo {(0 : Fin (n + 2))}ᶜ {0} disjoint_compl_left
  simp [Finset.card_compl, pow_succ] at h
  rw [Nat.add_sub_cancel, ← h, ← Set.ncard_coe_finset]
  refine (Set.ncard_congr (fun f _ => OMA.CayleyH2Aux.Phi 0 f) ?_ ?_ ?_).symm
  · intro f hf
    obtain ⟨-, ρ, hρ⟩ := (mem f).1 hf
    exact OMA.CayleyH2Aux.Phi_tree hρ
  · intro f g hf hg
    obtain ⟨h1, ρ, hρ⟩ := (mem f).1 hf
    exact OMA.CayleyH2Aux.Phi_inj hρ h1 ((mem g).1 hg).1
  · intro T hT
    obtain ⟨f, h1, ρ, hρ, h2⟩ := OMA.CayleyH2Aux.Phi_surj 0 hT.2
    exact ⟨f, (mem f).2 ⟨h1, ρ, hρ⟩, h2.trans (OMA.CayleyH2Aux.edge_eq hT.1)⟩
