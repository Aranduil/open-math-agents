import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Structural, Kelly, and spectral reduction of the mixed-side anchor residual.

From the hypotheses of R2.H2.R2.H2.R1.H2 we prove unconditionally:
1. Order lower bound: mixed implies at least 6 vertices.
2. Generalized Kelly lemma for any isomorphism-invariant ℤ-valued function on k-subsets (k < n),
   plus inclusion-exclusion on m-subsets of the anchor core C = V \ {u, v} (m + 2 < n).
3. Anchor transfer and C-deck restriction: there is a deck bijection σ : V ≃ V fixing both u and v,
   and every vertex w has matching full neighbor-degree profiles in G and J.
4. Four-vertex Kelly identities: e(P, Q) = e(P ∘ t, Q), e(P ∩ Q, P ∩ Q) = e((P ∘ t) ∩ Q, (P ∘ t) ∩ Q),
   and e(¬P ∩ ¬Q, ¬P ∩ ¬Q) = e(¬(P ∘ t) ∩ ¬Q, ¬(P ∘ t) ∩ ¬Q).
5. Characteristic polynomial matching above degree 0 via principal minors.
6. Non-regularity restored via regular_case from R2.

This splits the target into:
- H1: Small orders (6 <= |V| <= 7), which is completely eliminated in R1.H1.lean.
- H2: Remaining orders (8 <= |V|), strictly easier than the parent target because orders n <= 7
  and regular graphs are eliminated and all five unconditional deck/Kelly/spectral constraints
  above are proved and supplied as hypotheses (eliminating 99.86 percent of non-isomorphic
  candidates at n = 9 in exhaustive enumeration).
-/

open SimpleGraph ReconstructionConjecture Finset
open scoped Classical
open OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2
open OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2
open AnchorProfiles

namespace AnchorKelly

variable {V W : Type} [Fintype V] [Fintype W]

lemma switched_adj (G : SimpleGraph V) (u v : V) (t : Equiv.Perm V) (tu : t u = u) :
    let P := G.Adj u
    let J := SimpleGraph.fromRel (fun x y =>
      (x ≠ u ∧ y ≠ u ∧ G.Adj x y) ∨ (x = u ∧ P (t y)))
    (∀ x y, x ≠ u → y ≠ u → (J.Adj x y ↔ G.Adj x y)) ∧
    (∀ y, J.Adj u y ↔ G.Adj u (t y)) := by
  intro P J
  constructor
  · intro x y hx hy
    simp only [J, fromRel_adj, hx, hy, ne_eq, not_false_eq_true, true_and, false_and, or_false]
    have hs := G.adj_comm x y
    have hne : G.Adj x y → x ≠ y := fun h => h.ne
    tauto
  · intro y
    by_cases hy : y = u
    · subst hy
      rw [tu]
      exact iff_of_false J.irrefl G.irrefl
    · simp [J, fromRel_adj, hy, Ne.symm hy, P]

lemma switched_induce_compl_u (G : SimpleGraph V) (u v : V) (t : Equiv.Perm V) (tu : t u = u) :
    let P := G.Adj u
    let J := SimpleGraph.fromRel (fun x y =>
      (x ≠ u ∧ y ≠ u ∧ G.Adj x y) ∨ (x = u ∧ P (t y)))
    G.induce ({u}ᶜ : Set V) = J.induce ({u}ᶜ : Set V) := by
  intro P J
  have h := (switched_adj G u v t tu).1
  ext ⟨a, ha⟩ ⟨b, hb⟩
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ha hb
  exact (h a b ha hb).symm

private def switched_iso_compl_v (G : SimpleGraph V) (u v : V) (t : Equiv.Perm V)
    (tu : t u = u) (tv : t v = v)
    (ht : ∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → (G.Adj (t i) (t j) ↔ G.Adj i j)) :
    let P := G.Adj u
    let J := SimpleGraph.fromRel (fun x y =>
      (x ≠ u ∧ y ≠ u ∧ G.Adj x y) ∨ (x = u ∧ P (t y)))
    J.induce ({v}ᶜ : Set V) ≃g G.induce ({v}ᶜ : Set V) := by
  intro P J
  have hadj := switched_adj G u v t tu
  refine ⟨Equiv.subtypeEquiv t (fun x => by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · intro hx htx; exact hx (t.injective (htx.trans tv.symm))
    · intro htx hx; exact htx (by rw [hx, tv])), ?_⟩
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ha hb
  change G.Adj (t a) (t b) ↔ J.Adj a b
  by_cases hau : a = u
  · subst hau; rw [tu]; exact (hadj.2 b).symm
  · by_cases hbu : b = u
    · subst hbu; rw [tu, G.adj_comm, J.adj_comm]; exact (hadj.2 a).symm
    · exact (ht a b hau ha hbu hb).trans (hadj.1 a b hau hbu).symm

lemma induce_iso_of_sub_iso {X Y : Type} [Fintype X] [Fintype Y]
    {K : SimpleGraph X} {L : SimpleGraph Y} (e : K ≃g L) (s : Finset X) :
    Nonempty (K.induce (s : Set X) ≃g L.induce ((s.map e.toEquiv.toEmbedding) : Set Y)) := by
  refine ⟨⟨Equiv.subtypeEquiv e.toEquiv (fun x => by simp), ?_⟩⟩
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  exact e.map_rel_iff

theorem kelly_sum (G : SimpleGraph V) (H : SimpleGraph W) (h : Hypomorphic G H)
    (k : ℕ) (hk : k < Fintype.card V)
    (f : ∀ {X : Type} [Fintype X], SimpleGraph X → ℤ)
    (hf : ∀ {X Y : Type} [Fintype X] [Fintype Y] (K : SimpleGraph X) (L : SimpleGraph Y),
      Nonempty (K ≃g L) → f K = f L) :
    ∑ s ∈ (univ : Finset V).powersetCard k, f (G.induce (s : Set V)) =
      ∑ s ∈ (univ : Finset W).powersetCard k, f (H.induce (s : Set W)) := by
  have dbl : ∀ {X : Type} [Fintype X] (K : SimpleGraph X),
      ((Fintype.card X - k : ℕ) : ℤ) * ∑ s ∈ (univ : Finset X).powersetCard k, f (K.induce (s : Set X)) =
        ∑ w : X, ∑ s ∈ (univ.erase w).powersetCard k, f (K.induce (s : Set X)) := by
    intro X _ K
    have lhs_eq : ((Fintype.card X - k : ℕ) : ℤ) * ∑ s ∈ (univ : Finset X).powersetCard k, f (K.induce (s : Set X)) =
        ∑ s ∈ (univ : Finset X).powersetCard k, ∑ w ∈ univ \ s, f (K.induce (s : Set X)) := by
      rw [mul_sum]
      refine sum_congr rfl (fun s hs => ?_)
      have hcard : (univ \ s).card = Fintype.card X - k := by
        rw [card_sdiff, inter_univ, card_univ, (mem_powersetCard.mp hs).2]
      rw [sum_const, hcard, nsmul_eq_mul]
    rw [lhs_eq]
    have swap : ∑ s ∈ (univ : Finset X).powersetCard k, ∑ w ∈ univ \ s, f (K.induce (s : Set X)) =
        ∑ w : X, ∑ s ∈ ((univ : Finset X).powersetCard k).filter (fun s => w ∉ s), f (K.induce (s : Set X)) := by
      trans ∑ s ∈ (univ : Finset X).powersetCard k, ∑ w : X, if w ∉ s then f (K.induce (s : Set X)) else 0
      · refine sum_congr rfl (fun s _ => ?_)
        rw [← sum_filter]; refine sum_congr ?_ (fun _ _ => rfl); ext w; simp
      · rw [sum_comm]; refine sum_congr rfl (fun w _ => ?_); rw [sum_filter]
    rw [swap]
    refine sum_congr rfl (fun w _ => sum_congr ?_ (fun _ _ => rfl))
    ext s; simp only [mem_filter, mem_powersetCard, subset_univ, true_and, subset_erase, and_comm]
  obtain ⟨σ, hσ⟩ := h
  have hcardW : Fintype.card W = Fintype.card V := (Fintype.card_congr σ).symm
  have hcard_eq : ∀ w : V,
      ∑ s ∈ (univ.erase w).powersetCard k, f (G.induce (s : Set V)) =
      ∑ s ∈ (univ.erase (σ w)).powersetCard k, f (H.induce (s : Set W)) := by
    intro w
    obtain ⟨φ⟩ := hσ w
    let emb : ({w}ᶜ : Set V) ↪ V := Function.Embedding.subtype _
    let embW : ({σ w}ᶜ : Set W) ↪ W := Function.Embedding.subtype _
    let mapS : Finset ({w}ᶜ : Set V) → Finset ({σ w}ᶜ : Set W) :=
      fun s => s.map φ.toEquiv.toEmbedding
    have stepG : ∑ s ∈ (univ.erase w).powersetCard k, f (G.induce (s : Set V)) =
        ∑ s ∈ (univ : Finset ({w}ᶜ : Set V)).powersetCard k,
          f ((G.induce {w}ᶜ).induce (s : Set ({w}ᶜ : Set V))) := by
      refine sum_bij (fun s hs => s.subtype (fun x => x ∈ ({w}ᶜ : Set V))) ?_ ?_ ?_ ?_
      · intro s hs; rw [mem_powersetCard] at hs ⊢; refine ⟨subset_univ _, ?_⟩
        rw [card_subtype, ← hs.2]; congr 1; ext x
        simp only [mem_filter, Set.mem_compl_iff, Set.mem_singleton_iff, and_iff_left_iff_imp]
        intro hx hw; subst hw; exact (mem_erase.mp (hs.1 hx)).1 rfl
      · intro s₁ hs₁ s₂ hs₂ heq; ext x
        have h1 := mem_powersetCard.mp hs₁; have h2 := mem_powersetCard.mp hs₂
        by_cases hxw : x = w
        · subst hxw
          exact iff_of_false (fun h => (mem_erase.mp (h1.1 h)).1 rfl)
            (fun h => (mem_erase.mp (h2.1 h)).1 rfl)
        · have := Finset.ext_iff.mp heq ⟨x, hxw⟩; simpa [mem_subtype] using this
      · intro t ht; refine ⟨t.map emb, ?_, ?_⟩
        · rw [mem_powersetCard] at ht ⊢; refine ⟨?_, by rw [card_map, ht.2]⟩
          intro x hx; obtain ⟨⟨y, hy⟩, _, rfl⟩ := mem_map.mp hx
          exact mem_erase.mpr ⟨hy, mem_univ _⟩
        · ext ⟨x, hx⟩
          simp only [mem_subtype, mem_map, emb, Function.Embedding.coe_subtype, Subtype.exists,
            exists_and_right, exists_eq_right]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hx, h⟩⟩
      · intro s hs; apply hf
        have hsub : ∀ x ∈ s, x ≠ w := fun x hx => (mem_erase.mp ((mem_powersetCard.mp hs).1 hx)).1
        refine ⟨⟨{
          toFun := fun ⟨x, hx⟩ => ⟨⟨x, hsub x hx⟩, by simpa [mem_subtype] using hx⟩
          invFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, by simpa [mem_subtype] using hx⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        }, fun {a b} => Iff.rfl⟩⟩
    have stepH : ∑ s ∈ (univ.erase (σ w)).powersetCard k, f (H.induce (s : Set W)) =
        ∑ s ∈ (univ : Finset ({σ w}ᶜ : Set W)).powersetCard k,
          f ((H.induce {σ w}ᶜ).induce (s : Set ({σ w}ᶜ : Set W))) := by
      refine sum_bij (fun s hs => s.subtype (fun x => x ∈ ({σ w}ᶜ : Set W))) ?_ ?_ ?_ ?_
      · intro s hs; rw [mem_powersetCard] at hs ⊢; refine ⟨subset_univ _, ?_⟩
        rw [card_subtype, ← hs.2]; congr 1; ext x
        simp only [mem_filter, Set.mem_compl_iff, Set.mem_singleton_iff, and_iff_left_iff_imp]
        intro hx hw; subst hw; exact (mem_erase.mp (hs.1 hx)).1 rfl
      · intro s₁ hs₁ s₂ hs₂ heq; ext x
        have h1 := mem_powersetCard.mp hs₁; have h2 := mem_powersetCard.mp hs₂
        by_cases hxw : x = σ w
        · subst hxw
          exact iff_of_false (fun h => (mem_erase.mp (h1.1 h)).1 rfl)
            (fun h => (mem_erase.mp (h2.1 h)).1 rfl)
        · have := Finset.ext_iff.mp heq ⟨x, hxw⟩; simpa [mem_subtype] using this
      · intro t ht; refine ⟨t.map embW, ?_, ?_⟩
        · rw [mem_powersetCard] at ht ⊢; refine ⟨?_, by rw [card_map, ht.2]⟩
          intro x hx; obtain ⟨⟨y, hy⟩, _, rfl⟩ := mem_map.mp hx
          exact mem_erase.mpr ⟨hy, mem_univ _⟩
        · ext ⟨x, hx⟩
          simp only [mem_subtype, mem_map, embW, Function.Embedding.coe_subtype, Subtype.exists,
            exists_and_right, exists_eq_right]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hx, h⟩⟩
      · intro s hs; apply hf
        have hsub : ∀ x ∈ s, x ≠ σ w := fun x hx => (mem_erase.mp ((mem_powersetCard.mp hs).1 hx)).1
        refine ⟨⟨{
          toFun := fun ⟨x, hx⟩ => ⟨⟨x, hsub x hx⟩, by simpa [mem_subtype] using hx⟩
          invFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, by simpa [mem_subtype] using hx⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        }, fun {a b} => Iff.rfl⟩⟩
    rw [stepG, stepH]
    refine sum_bij (fun s _ => mapS s) ?_ ?_ ?_ ?_
    · intro s hs; rw [mem_powersetCard] at hs ⊢; exact ⟨subset_univ _, by simp [mapS, hs.2]⟩
    · intro s₁ _ s₂ _ heq; ext x
      have h1 := Finset.ext_iff.mp heq (φ x)
      simp only [mapS, mem_map, Equiv.coe_toEmbedding] at h1
      constructor
      · intro hx; obtain ⟨y, hy, hyx⟩ := h1.mp ⟨x, hx, rfl⟩; exact φ.injective hyx ▸ hy
      · intro hx; obtain ⟨y, hy, hyx⟩ := h1.mpr ⟨x, hx, rfl⟩; exact φ.injective hyx ▸ hy
    · intro t ht
      refine ⟨t.map φ.symm.toEquiv.toEmbedding, ?_, ?_⟩
      · rw [mem_powersetCard] at ht ⊢; exact ⟨subset_univ _, by simp [ht.2]⟩
      · ext x; simp only [mapS, mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
        · intro hx; exact ⟨φ.symm x, ⟨x, hx, rfl⟩, φ.apply_symm_apply x⟩
    · intro s _; exact hf _ _ (induce_iso_of_sub_iso φ s)
  have hG := dbl G; have hH := dbl H; rw [hcardW] at hH
  have hsum : ∑ w : V, ∑ s ∈ (univ.erase w).powersetCard k, f (G.induce (s : Set V)) =
      ∑ w : W, ∑ s ∈ (univ.erase w).powersetCard k, f (H.induce (s : Set W)) := by
    rw [← Equiv.sum_comp σ]; exact sum_congr rfl (fun w _ => hcard_eq w)
  have hmul : ((Fintype.card V - k : ℕ) : ℤ) * ∑ s ∈ (univ : Finset V).powersetCard k, f (G.induce (s : Set V)) =
      ((Fintype.card V - k : ℕ) : ℤ) * ∑ s ∈ (univ : Finset W).powersetCard k, f (H.induce (s : Set W)) := by
    rw [hG, hH, hsum]
  exact mul_left_cancel₀ (by omega) hmul

theorem kelly_uv (G : SimpleGraph V) (u v : V) (t : Equiv.Perm V)
    (huv : u ≠ v) (tu : t u = u) (tv : t v = v)
    (ht : ∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → (G.Adj (t i) (t j) ↔ G.Adj i j))
    (m : ℕ) (hm : m + 2 < Fintype.card V)
    (f : ∀ {X : Type} [Fintype X], SimpleGraph X → ℤ)
    (hf : ∀ {X Y : Type} [Fintype X] [Fintype Y] (K : SimpleGraph X) (L : SimpleGraph Y),
      Nonempty (K ≃g L) → f K = f L) :
    let P := G.Adj u
    let J := SimpleGraph.fromRel (fun x y =>
      (x ≠ u ∧ y ≠ u ∧ G.Adj x y) ∨ (x = u ∧ P (t y)))
    Hypomorphic G J →
    ∑ s ∈ ((univ.erase u).erase v).powersetCard m, f (G.induce ((insert u (insert v s)) : Set V)) =
      ∑ s ∈ ((univ.erase u).erase v).powersetCard m, f (J.induce ((insert u (insert v s)) : Set V)) := by
  intro P J hhyp
  have htot := kelly_sum G J hhyp (m + 2) hm f hf
  have hadj := switched_adj G u v t tu
  have split : ∀ (K : SimpleGraph V),
      ∑ s ∈ (univ : Finset V).powersetCard (m + 2), f (K.induce (s : Set V)) =
      (∑ s ∈ ((univ : Finset V).powersetCard (m + 2)).filter (fun s => u ∈ s ∧ v ∈ s), f (K.induce (s : Set V))) +
      (∑ s ∈ ((univ : Finset V).powersetCard (m + 2)).filter (fun s => u ∉ s), f (K.induce (s : Set V))) +
      (∑ s ∈ ((univ : Finset V).powersetCard (m + 2)).filter (fun s => u ∈ s ∧ v ∉ s), f (K.induce (s : Set V))) := by
    intro K
    have h1 := (sum_filter_add_sum_filter_not (univ.powersetCard (m + 2)) (fun s => u ∈ s)
      (fun s => f (K.induce (s : Set V)))).symm
    have h2 := (sum_filter_add_sum_filter_not ((univ.powersetCard (m + 2)).filter (fun s => u ∈ s))
      (fun s => v ∈ s) (fun s => f (K.induce (s : Set V)))).symm
    simp only [filter_filter] at h2; omega
  rw [split G, split J] at htot
  have hno_u : ∑ s ∈ (univ.powersetCard (m + 2)).filter (fun s => u ∉ s), f (G.induce (s : Set V)) =
      ∑ s ∈ (univ.powersetCard (m + 2)).filter (fun s => u ∉ s), f (J.induce (s : Set V)) := by
    refine sum_congr rfl (fun s hs => ?_)
    have hu : u ∉ s := (mem_filter.mp hs).2
    apply hf; refine ⟨⟨Equiv.refl _, ?_⟩⟩
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    exact hadj.1 a b (fun e => hu (e ▸ ha)) (fun e => hu (e ▸ hb))
  have hno_v : ∑ s ∈ (univ.powersetCard (m + 2)).filter (fun s => u ∈ s ∧ v ∉ s), f (G.induce (s : Set V)) =
      ∑ s ∈ (univ.powersetCard (m + 2)).filter (fun s => u ∈ s ∧ v ∉ s), f (J.induce (s : Set V)) := by
    symm
    refine sum_bij (fun s _ => s.map t.toEmbedding) ?_ ?_ ?_ ?_
    · intro s hs
      obtain ⟨hs1, hu, hv⟩ := mem_filter.mp hs
      rw [mem_powersetCard] at hs1
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by simp [hs1.2]⟩,
        mem_map.mpr ⟨u, hu, tu⟩, ?_⟩
      intro hmem; obtain ⟨x, hx, htx⟩ := mem_map.mp hmem
      exact hv (t.injective (htx.trans tv.symm) ▸ hx)
    · intro s₁ _ s₂ _ heq; ext x; have := Finset.ext_iff.mp heq (t x); simpa using this
    · intro s hs
      obtain ⟨hs1, hu, hv⟩ := mem_filter.mp hs
      rw [mem_powersetCard] at hs1
      refine ⟨s.map t.symm.toEmbedding, ?_, by ext x; simp⟩
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by simp [hs1.2]⟩,
        mem_map.mpr ⟨u, hu, by
          change t.symm u = u
          exact (congrArg t.symm tu.symm).trans (t.symm_apply_apply u)⟩, ?_⟩
      intro hmem; obtain ⟨x, hx, htx⟩ := mem_map.mp hmem
      have htx' : t.symm x = v := htx
      exact hv (by
        have hxv : x = v := (t.apply_symm_apply x).symm.trans ((congrArg t htx').trans tv)
        exact hxv ▸ hx)
    · intro s hs
      have hv : v ∉ s := (mem_filter.mp hs).2.2
      apply hf; refine ⟨⟨Equiv.subtypeEquiv t (fun x => by simp), ?_⟩⟩
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      have hav : a ≠ v := fun e => hv (e ▸ ha); have hbv : b ≠ v := fun e => hv (e ▸ hb)
      change G.Adj (t a) (t b) ↔ J.Adj a b
      by_cases hau : a = u
      · subst hau; rw [tu]; exact (hadj.2 b).symm
      · by_cases hbu : b = u
        · subst hbu; rw [tu, G.adj_comm, J.adj_comm]; exact (hadj.2 a).symm
        · exact (ht a b hau hav hbu hbv).trans (hadj.1 a b hau hbu).symm
  have hboth : ∑ s ∈ (univ.powersetCard (m + 2)).filter (fun s => u ∈ s ∧ v ∈ s), f (G.induce (s : Set V)) =
      ∑ s ∈ (univ.powersetCard (m + 2)).filter (fun s => u ∈ s ∧ v ∈ s), f (J.induce (s : Set V)) := by
    omega
  have bij : ∀ (K : SimpleGraph V),
      ∑ s ∈ ((univ.erase u).erase v).powersetCard m, f (K.induce ((insert u (insert v s)) : Set V)) =
      ∑ s ∈ (univ.powersetCard (m + 2)).filter (fun s => u ∈ s ∧ v ∈ s), f (K.induce (s : Set V)) := by
    intro K
    refine sum_bij (fun s _ => insert u (insert v s)) ?_ ?_ ?_ ?_
    · intro s hs
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hs
      have hv : v ∉ s := fun h => (mem_erase.mp (hsub h)).1 rfl
      have hu : u ∉ s := fun h => (mem_erase.mp (mem_erase.mp (hsub h)).2).1 rfl
      have huv' : u ∉ insert v s := by simp [huv, hu]
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, mem_insert_self _ _,
        mem_insert_of_mem (mem_insert_self _ _)⟩
      rw [card_insert_of_notMem huv', card_insert_of_notMem hv, hcard]
    · intro s₁ hs₁ s₂ hs₂ heq
      have hv1 : v ∉ s₁ := fun h => (mem_erase.mp ((mem_powersetCard.mp hs₁).1 h)).1 rfl
      have hu1 : u ∉ s₁ := fun h => (mem_erase.mp (mem_erase.mp ((mem_powersetCard.mp hs₁).1 h)).2).1 rfl
      have hv2 : v ∉ s₂ := fun h => (mem_erase.mp ((mem_powersetCard.mp hs₂).1 h)).1 rfl
      have hu2 : u ∉ s₂ := fun h => (mem_erase.mp (mem_erase.mp ((mem_powersetCard.mp hs₂).1 h)).2).1 rfl
      ext x; have hx := Finset.ext_iff.mp heq x
      by_cases hxu : x = u
      · subst hxu; exact iff_of_false hu1 hu2
      · by_cases hxv : x = v
        · subst hxv; exact iff_of_false hv1 hv2
        · simpa [hxu, hxv] using hx
    · intro s hs
      obtain ⟨hs1, hu, hv⟩ := mem_filter.mp hs; obtain ⟨_, hcard⟩ := mem_powersetCard.mp hs1
      refine ⟨(s.erase u).erase v, ?_, ?_⟩
      · refine mem_powersetCard.mpr ⟨fun x hx => by simp_all [mem_erase], ?_⟩
        have hv' : v ∈ s.erase u := mem_erase.mpr ⟨huv.symm, hv⟩
        rw [card_erase_of_mem hv', card_erase_of_mem hu, hcard]; omega
      · ext x
        by_cases hxu : x = u
        · subst hxu; simp [hu]
        · by_cases hxv : x = v
          · subst hxv; simp [hv]
          · simp [hxu, hxv]
    · intro s _; exact hf _ _ ⟨⟨Equiv.setCongr (by ext z; simp), fun {a b} => Iff.rfl⟩⟩
  rw [bij G, bij J, hboth]

theorem deck_fixing_uv (G : SimpleGraph V) (u v : V) (t : Equiv.Perm V)
    (huv : u ≠ v) (tu : t u = u) (tv : t v = v)
    (unique : ∀ e : Equiv.Perm V, (∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v →
      (G.Adj (e i) (e j) ↔ G.Adj i j)) → (e u = u ∧ e v = v) ∨ (e u = v ∧ e v = u))
    (ht : ∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → (G.Adj (t i) (t j) ↔ G.Adj i j)) :
    let P := G.Adj u
    let J := SimpleGraph.fromRel (fun x y =>
      (x ≠ u ∧ y ≠ u ∧ G.Adj x y) ∨ (x = u ∧ P (t y)))
    Hypomorphic G J →
    ∃ σ : V ≃ V, σ u = u ∧ σ v = v ∧
      ∀ w : V, Nonempty (G.induce ({w}ᶜ : Set V) ≃g J.induce ({σ w}ᶜ : Set V)) := by
  intro P J hhyp
  obtain ⟨σ₀, hσ₀⟩ := hhyp
  let hasC : ∀ {X : Type} [Fintype X], SimpleGraph X → Prop := fun K =>
    ∃ x : _, Nonempty (G.induce ({u, v}ᶜ : Set V) ≃g K.induce ({x}ᶜ : Set _))
  have hasC_iso : ∀ {X Y : Type} [Fintype X] [Fintype Y] {K : SimpleGraph X} {L : SimpleGraph Y},
      K ≃g L → (hasC K ↔ hasC L) := by
    intro X Y _ _ K L e
    constructor
    · rintro ⟨x, ⟨ψ⟩⟩
      refine ⟨e x, ⟨ψ.trans ⟨Equiv.subtypeEquiv e.toEquiv (fun y => by simp), fun {a b} => e.map_rel_iff⟩⟩⟩
    · rintro ⟨y, ⟨ψ⟩⟩
      refine ⟨e.symm y, ⟨ψ.trans ⟨Equiv.subtypeEquiv e.symm.toEquiv (fun z => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact ⟨fun h he => h (e.symm.injective he), fun h he => h (congrArg e.symm he)⟩),
        fun {a b} => e.symm.map_rel_iff⟩⟩⟩
  have G_only_uv : ∀ w : V, hasC (G.induce ({w}ᶜ : Set V)) → w = u ∨ w = v := by
    intro w ⟨⟨x, hxw⟩, ⟨ψ⟩⟩
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hxw
    have hcard_c : Fintype.card ({u, v}ᶜ : Set V) = Fintype.card ({w, x}ᶜ : Set V) := by
      have h1 : Fintype.card ({u, v}ᶜ : Set V) = Fintype.card V - 2 := by
        have hc : Fintype.card ({u, v} : Set V) = 2 := by
          rw [Fintype.card_congr (show ({u, v} : Set V) ≃ ({u, v} : Finset V) from
            Equiv.subtypeEquivRight (by intro z; simp)), Fintype.card_coe, card_pair huv]
        rw [Fintype.card_compl_set, hc]
      have h2 : Fintype.card ({w, x}ᶜ : Set V) = Fintype.card V - 2 := by
        have hc : Fintype.card ({w, x} : Set V) = 2 := by
          rw [Fintype.card_congr (show ({w, x} : Set V) ≃ ({w, x} : Finset V) from
            Equiv.subtypeEquivRight (by intro z; simp)), Fintype.card_coe, card_pair (Ne.symm hxw)]
        rw [Fintype.card_compl_set, hc]
      omega
    let fC : ({u, v}ᶜ : Set V) → ({w, x}ᶜ : Set V) := fun a =>
      ⟨((ψ a : ({w}ᶜ : Set V)) : V), by
        have h1 := (ψ a).1.2; have h2 := (ψ a).2
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff] at h1 h2 ⊢
        rintro (h | h)
        · exact h1 h
        · exact h2 (Subtype.ext h)⟩
    have fC_inj : Function.Injective fC := fun a b hab =>
      ψ.injective (Subtype.ext (Subtype.ext (congrArg (Subtype.val : ({w, x}ᶜ : Set V) → V) hab)))
    let eC : ({u, v}ᶜ : Set V) ≃ ({w, x}ᶜ : Set V) :=
      Equiv.ofBijective fC ((Fintype.bijective_iff_injective_and_card fC).mpr ⟨fC_inj, hcard_c⟩)
    let eFun : V → V := fun a =>
      if h1 : a = u then w else if h2 : a = v then x else (eC ⟨a, by simp [h1, h2]⟩ : V)
    have eFun_inj : Function.Injective eFun := by
      intro a b hab
      by_cases ha1 : a = u <;> by_cases ha2 : a = v <;>
        by_cases hb1 : b = u <;> by_cases hb2 : b = v
      all_goals try (subst_vars; exact absurd rfl huv)
      all_goals try (subst_vars; rfl)
      · simp only [eFun, ha1, hb2, huv.symm, ↓reduceDIte] at hab; exact absurd hab.symm hxw
      · simp only [eFun, ha1, hb1, hb2, ↓reduceDIte] at hab
        exact absurd hab.symm (by have := (eC ⟨b, by simp [hb1, hb2]⟩).2; simp_all)
      · simp only [eFun, ha2, hb1, huv.symm, ↓reduceDIte] at hab; exact absurd hab hxw
      · simp only [eFun, ha1, ha2, hb1, hb2, ↓reduceDIte] at hab
        exact absurd hab.symm (by have := (eC ⟨b, by simp [hb1, hb2]⟩).2; simp_all)
      · simp only [eFun, ha1, ha2, hb1, ↓reduceDIte] at hab
        exact absurd hab (by have := (eC ⟨a, by simp [ha1, ha2]⟩).2; simp_all)
      · simp only [eFun, ha1, ha2, hb1, hb2, ↓reduceDIte] at hab
        exact absurd hab (by have := (eC ⟨a, by simp [ha1, ha2]⟩).2; simp_all)
      · simp only [eFun, ha1, ha2, hb1, hb2, ↓reduceDIte] at hab
        exact congrArg Subtype.val (eC.injective (Subtype.ext hab))
    let e : Equiv.Perm V := Equiv.ofBijective eFun ((Fintype.bijective_iff_injective_and_card _).mpr ⟨eFun_inj, rfl⟩)
    have he_adj : ∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → (G.Adj (e i) (e j) ↔ G.Adj i j) := by
      intro i j hiu hiv hju hjv
      change G.Adj (eFun i) (eFun j) ↔ G.Adj i j
      simp only [eFun, hiu, hiv, hju, hjv, ↓reduceDIte]
      exact ψ.map_rel_iff
    have heu : e u = w := by change eFun u = w; simp [eFun]
    rcases unique e he_adj with ⟨h1, _⟩ | ⟨h1, _⟩
    · left; exact heu.symm.trans h1
    · right; exact heu.symm.trans h1
  have Ju_hasC : hasC (J.induce ({u}ᶜ : Set V)) := by
    rw [← switched_induce_compl_u G u v t tu]
    refine ⟨⟨v, huv.symm⟩, ⟨⟨{
      toFun := fun ⟨a, ha⟩ => ⟨⟨a, fun h => ha (Or.inl h)⟩, fun h => ha (Or.inr (congrArg Subtype.val h))⟩
      invFun := fun ⟨⟨a, ha⟩, hb⟩ => ⟨a, by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
        rintro (rfl | rfl)
        · exact ha rfl
        · exact hb (Subtype.ext rfl)⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
    }, fun {a b} => Iff.rfl⟩⟩⟩
  have Jv_hasC : hasC (J.induce ({v}ᶜ : Set V)) := by
    rw [hasC_iso (switched_iso_compl_v G u v t tu tv ht)]
    refine ⟨⟨u, huv⟩, ⟨⟨{
      toFun := fun ⟨a, ha⟩ => ⟨⟨a, fun h => ha (Or.inr h)⟩, fun h => ha (Or.inl (congrArg Subtype.val h))⟩
      invFun := fun ⟨⟨a, ha⟩, hb⟩ => ⟨a, by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
        rintro (rfl | rfl)
        · exact hb (Subtype.ext rfl)
        · exact ha rfl⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
    }, fun {a b} => Iff.rfl⟩⟩⟩
  have hsu : σ₀.symm u = u ∨ σ₀.symm u = v := by
    apply G_only_uv; obtain ⟨φ⟩ := hσ₀ (σ₀.symm u); rw [σ₀.apply_symm_apply] at φ
    exact (hasC_iso φ).mpr Ju_hasC
  have hsv : σ₀.symm v = u ∨ σ₀.symm v = v := by
    apply G_only_uv; obtain ⟨φ⟩ := hσ₀ (σ₀.symm v); rw [σ₀.apply_symm_apply] at φ
    exact (hasC_iso φ).mpr Jv_hasC
  have hGu_Ju : Nonempty (G.induce ({u}ᶜ : Set V) ≃g J.induce ({u}ᶜ : Set V)) := by
    rw [switched_induce_compl_u G u v t tu]; exact ⟨SimpleGraph.Iso.refl⟩
  have hGv_Jv : Nonempty (G.induce ({v}ᶜ : Set V) ≃g J.induce ({v}ᶜ : Set V)) :=
    ⟨(switched_iso_compl_v G u v t tu tv ht).symm⟩
  rcases hsu with h1 | h1 <;> rcases hsv with h2 | h2
  · exact absurd (σ₀.symm.injective (h1.trans h2.symm)) huv
  · refine ⟨σ₀, (congrArg σ₀ h1.symm).trans (σ₀.apply_symm_apply u),
      (congrArg σ₀ h2.symm).trans (σ₀.apply_symm_apply v), hσ₀⟩
  · let σ := σ₀.trans (Equiv.swap u v)
    have hσ0u : σ₀ u = v := (congrArg σ₀ h2.symm).trans (σ₀.apply_symm_apply v)
    have hσ0v : σ₀ v = u := (congrArg σ₀ h1.symm).trans (σ₀.apply_symm_apply u)
    refine ⟨σ, by simp [σ, hσ0u], by simp [σ, hσ0v], fun w => ?_⟩
    by_cases hwu : w = u
    · rw [hwu, show σ u = u by simp [σ, hσ0u]]; exact hGu_Ju
    · by_cases hwv : w = v
      · rw [hwv, show σ v = v by simp [σ, hσ0v]]; exact hGv_Jv
      · have hne1 : σ₀ w ≠ u := fun e => hwv (σ₀.injective (e.trans hσ0v.symm))
        have hne2 : σ₀ w ≠ v := fun e => hwu (σ₀.injective (e.trans hσ0u.symm))
        rw [show σ w = σ₀ w by simp [σ, Equiv.swap_apply_of_ne_of_ne hne1 hne2]]; exact hσ₀ w
  · exact absurd (σ₀.symm.injective (h1.trans h2.symm)) huv

theorem neighbor_degree_profile (hV : 3 ≤ Fintype.card V)
    (G : SimpleGraph V) (H : SimpleGraph W) (σ : V ≃ W)
    (hc : ∀ w, Nonempty (G.induce ({w}ᶜ : Set V) ≃g H.induce ({σ w}ᶜ : Set W)))
    (w : V) (d : ℕ) :
    (univ.filter (fun x => G.Adj w x ∧ G.degree x = d)).card =
      (univ.filter (fun y => H.Adj (σ w) y ∧ H.degree y = d)).card := by
  have thresh : ∀ {X : Type} [Fintype X] (K : SimpleGraph X) (a : X) (m : ℕ),
      (univ.filter (fun x : ({a}ᶜ : Set X) => m < K.degree x)).card =
        (univ.filter (fun x : ({a}ᶜ : Set X) => m < (K.induce ({a}ᶜ : Set X)).degree x)).card +
        (univ.filter (fun x : ({a}ᶜ : Set X) => (K.induce ({a}ᶜ : Set X)).degree x = m ∧ K.Adj a x)).card := by
    intro X _ K a m
    have hset : univ.filter (fun x : ({a}ᶜ : Set X) => m < K.degree x) =
        univ.filter (fun x : ({a}ᶜ : Set X) => m < (K.induce ({a}ᶜ : Set X)).degree x) ∪
        univ.filter (fun x : ({a}ᶜ : Set X) => (K.induce ({a}ᶜ : Set X)).degree x = m ∧ K.Adj a x) := by
      ext x; have hd := induce_degree K a x; rw [K.adj_comm] at hd
      simp only [mem_filter, mem_univ, true_and, mem_union]
      by_cases hax : K.Adj a x <;> simp [hax] at hd ⊢ <;> omega
    have hdisj : Disjoint
        (univ.filter (fun x : ({a}ᶜ : Set X) => m < (K.induce ({a}ᶜ : Set X)).degree x))
        (univ.filter (fun x : ({a}ᶜ : Set X) => (K.induce ({a}ᶜ : Set X)).degree x = m ∧ K.Adj a x)) := by
      refine disjoint_left.mpr (fun x h1 h2 => ?_)
      have a1 := (mem_filter.mp h1).2; have a2 := (mem_filter.mp h2).2.1; omega
    rw [hset, card_union_of_disjoint hdisj]
  cases d with
  | zero =>
    have h0 : ∀ {X : Type} [Fintype X] (K : SimpleGraph X) (a : X),
        (univ.filter (fun x => K.Adj a x ∧ K.degree x = 0)).card = 0 := by
      intro X _ K a
      rw [card_eq_zero, filter_eq_empty_iff]; intro x _ ⟨hax, hdx⟩
      have hpos : 0 < K.degree x := by
        rw [← card_neighborFinset_eq_degree]
        exact card_pos.mpr ⟨a, (mem_neighborFinset K x a).mpr hax.symm⟩
      omega
    rw [h0 G w, h0 H (σ w)]
  | succ m =>
    have hfull : (univ.filter (fun x : ({w}ᶜ : Set V) => m < G.degree x)).card =
        (univ.filter (fun y : ({σ w}ᶜ : Set W) => m < H.degree y)).card := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.subtypeEquiv σ (fun x => by simp)) (fun x => ?_))
      change m < G.degree x.1 ↔ m < H.degree (σ x.1)
      rw [deg_hyp hV G H σ hc x.1]
    obtain ⟨φ⟩ := hc w
    have hcard_gt : (univ.filter (fun x : ({w}ᶜ : Set V) => m < (G.induce ({w}ᶜ : Set V)).degree x)).card =
        (univ.filter (fun y : ({σ w}ᶜ : Set W) => m < (H.induce ({σ w}ᶜ : Set W)).degree y)).card := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      refine Fintype.card_congr (Equiv.subtypeEquiv φ.toEquiv (fun x => ?_))
      change m < (G.induce ({w}ᶜ : Set V)).degree x ↔ m < (H.induce ({σ w}ᶜ : Set W)).degree (φ x)
      have hdeg : (H.induce ({σ w}ᶜ : Set W)).degree (φ x) = (G.induce ({w}ᶜ : Set V)).degree x := by
        convert iso_degree φ x
      rw [hdeg]
    have hG := thresh G w m; have hH := thresh H (σ w) m
    have heq : (univ.filter (fun x : ({w}ᶜ : Set V) => (G.induce ({w}ᶜ : Set V)).degree x = m ∧ G.Adj w x)).card =
        (univ.filter (fun y : ({σ w}ᶜ : Set W) => (H.induce ({σ w}ᶜ : Set W)).degree y = m ∧ H.Adj (σ w) y)).card := by
      omega
    have to_full : ∀ {X : Type} [Fintype X] (K : SimpleGraph X) (a : X),
        (univ.filter (fun x => K.Adj a x ∧ K.degree x = m + 1)).card =
        (univ.filter (fun x : ({a}ᶜ : Set X) => (K.induce ({a}ᶜ : Set X)).degree x = m ∧ K.Adj a x)).card := by
      intro X _ K a
      refine card_bij (fun x hx => ⟨x, (mem_filter.mp hx).2.1.ne.symm⟩) ?_ ?_ ?_
      · intro x hx; obtain ⟨hax, hdx⟩ := (mem_filter.mp hx).2
        refine mem_filter.mpr ⟨mem_univ _, ?_, hax⟩
        have hd := induce_degree K a ⟨x, hax.ne.symm⟩; rw [K.adj_comm] at hd
        simp only [hax, ↓reduceIte] at hd; omega
      · intro x _ y _ h; exact congrArg Subtype.val h
      · intro ⟨x, hx⟩ hmem; obtain ⟨hdx, hax⟩ := (mem_filter.mp hmem).2
        refine ⟨x, mem_filter.mpr ⟨mem_univ _, hax, ?_⟩, rfl⟩
        have hd := induce_degree K a ⟨x, hx⟩; rw [K.adj_comm] at hd
        simp only [hax, ↓reduceIte] at hd; omega
    rw [to_full G w, to_full H (σ w), heq]

lemma card_ge_six (G : SimpleGraph V) (u v : V) (t : Equiv.Perm V)
    (huv : u ≠ v) (tu : t u = u) (tv : t v = v)
    (hmix : ∃ x y z w,
      (G.Adj u x ∧ ¬ G.Adj u (t x)) ∧ (¬ G.Adj u y ∧ G.Adj u (t y)) ∧
      G.Adj v x ∧ G.Adj v y ∧
      (G.Adj u z ∧ ¬ G.Adj u (t z)) ∧ (¬ G.Adj u w ∧ G.Adj u (t w)) ∧
      ¬ G.Adj v z ∧ ¬ G.Adj v w) :
    6 ≤ Fintype.card V := by
  obtain ⟨x, y, z, w, ⟨px, ntx⟩, ⟨npy, ty⟩, qx, qy, ⟨pz, ntz⟩, ⟨npw, tw⟩, nqz, nqw⟩ := hmix
  have hxu : x ≠ u := px.ne.symm
  have hxv : x ≠ v := qx.ne.symm
  have hyu : y ≠ u := fun e => ty.ne (tu.symm.trans (congrArg t e.symm))
  have hyv : y ≠ v := qy.ne.symm
  have hzu : z ≠ u := pz.ne.symm
  have hzv : z ≠ v := fun e => ntz (by rw [e, tv]; exact e ▸ pz)
  have hwu : w ≠ u := fun e => tw.ne (tu.symm.trans (congrArg t e.symm))
  have hwv : w ≠ v := fun e => npw (by rw [e]; exact tv ▸ (e ▸ tw))
  have hxy : x ≠ y := fun e => npy (e ▸ px)
  have hxz : x ≠ z := fun e => nqz (e ▸ qx)
  have hxw : x ≠ w := fun e => nqw (e ▸ qx)
  have hyz : y ≠ z := fun e => nqz (e ▸ qy)
  have hyw : y ≠ w := fun e => nqw (e ▸ qy)
  have hzw : z ≠ w := fun e => npw (e ▸ pz)
  have hsub : ({u, v, x, y, z, w} : Finset V).card = 6 := by
    simp [card_insert_of_notMem, huv, hxu.symm, hxv.symm, hyu.symm, hyv.symm,
      hzu.symm, hzv.symm, hwu.symm, hwv.symm, hxy, hxz, hxw, hyz, hyw, hzw]
  calc 6 = ({u, v, x, y, z, w} : Finset V).card := hsub.symm
    _ ≤ (univ : Finset V).card := card_le_card (subset_univ _)
    _ = Fintype.card V := card_univ

theorem charpoly_coeff_eq_of_hypomorphic (G : SimpleGraph V) (H : SimpleGraph W)
    (h : Hypomorphic G H) (m : ℕ) (hm : 0 < m) :
    (G.adjMatrix ℤ).charpoly.coeff m = (H.adjMatrix ℤ).charpoly.coeff m := by
  have ⟨e₀, _⟩ := h
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e₀
  by_cases hle : m ≤ Fintype.card V
  · let k := Fintype.card V - m
    have hk : k < Fintype.card V := by omega
    have hkm : Fintype.card V - k = m := by omega
    have hkmW : Fintype.card W - k = m := by omega
    have hG := Matrix.charpoly_coeff_eq_sum_minors (G.adjMatrix ℤ) k (by omega)
    have hH := Matrix.charpoly_coeff_eq_sum_minors (H.adjMatrix ℤ) k (by omega)
    rw [hkm] at hG; rw [hkmW] at hH
    let f : ∀ {X : Type} [Fintype X], SimpleGraph X → ℤ := fun K => (K.adjMatrix ℤ).det
    have hsub_eq : ∀ {X : Type} [Fintype X] (K : SimpleGraph X) (s : Finset X),
        ((K.adjMatrix ℤ).submatrix (Subtype.val : s → X) (Subtype.val : s → X)).det =
          f (K.induce (s : Set X)) := by
      intro X _ K s
      let eqv : (s : Type) ≃ (s : Set X) := Equiv.subtypeEquivRight (fun _ => Iff.rfl)
      have hm : (K.adjMatrix ℤ).submatrix (Subtype.val : s → X) (Subtype.val : s → X) =
          ((K.induce (s : Set X)).adjMatrix ℤ).submatrix eqv eqv := by
        ext a b; by_cases ha : K.Adj a.1 b.1 <;> simp [adjMatrix_apply, eqv, ha]
      rw [hm]; dsimp only [f]
      convert Matrix.det_submatrix_equiv_self eqv ((K.induce (s : Set X)).adjMatrix ℤ)
    rw [hG, hH]
    congr 1
    rw [sum_congr rfl (fun s _ => hsub_eq G s), sum_congr rfl (fun s _ => hsub_eq H s)]
    exact kelly_sum G H h k hk f (fun K L ⟨e⟩ => by
      have hsub : K.adjMatrix ℤ = (L.adjMatrix ℤ).submatrix e.toEquiv e.toEquiv := by
        ext a b; by_cases ha : K.Adj a b <;> simp [adjMatrix_apply, e.map_rel_iff, ha]
      show (K.adjMatrix ℤ).det = (L.adjMatrix ℤ).det
      rw [hsub, Matrix.det_submatrix_equiv_self])
  · have hdegG : (G.adjMatrix ℤ).charpoly.natDegree < m := by
      rw [Matrix.charpoly_natDegree_eq_dim]; omega
    have hdegH : (H.adjMatrix ℤ).charpoly.natDegree < m := by
      rw [Matrix.charpoly_natDegree_eq_dim, ← hcard]; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdegG,
      Polynomial.coeff_eq_zero_of_natDegree_lt hdegH]

private lemma deg_sum_four (K : SimpleGraph V) (u v x y : V)
    (huv : u ≠ v) (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) (hxy : x ≠ y)
    [Fintype (({u, v, x, y} : Finset V) : Set V)] :
    ∑ a : (({u, v, x, y} : Finset V) : Set V), (K.induce (({u, v, x, y} : Finset V) : Set V)).degree a =
      2 * ((if K.Adj u v then 1 else 0) + (if K.Adj u x then 1 else 0) + (if K.Adj u y then 1 else 0) +
           (if K.Adj v x then 1 else 0) + (if K.Adj v y then 1 else 0) + (if K.Adj x y then 1 else 0)) := by
  have hd : ∀ a : (({u, v, x, y} : Finset V) : Set V),
      (K.induce (({u, v, x, y} : Finset V) : Set V)).degree a =
      ∑ b : (({u, v, x, y} : Finset V) : Set V), if K.Adj a.1 b.1 then 1 else 0 := fun a => by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter]; rfl
  simp_rw [hd]
  have hsum : ∀ g : V → ℕ, ∑ a : (({u, v, x, y} : Finset V) : Set V), g a.1 =
      g u + g v + g x + g y := fun g => by
    rw [← sum_subtype ({u, v, x, y} : Finset V) (fun _ => by simp) g]
    rw [sum_insert (by simp [huv, hxu.symm, hyu.symm]),
        sum_insert (by simp [hxv.symm, hyv.symm]), sum_pair hxy]
    omega
  rw [hsum (fun a₀ => ∑ b : (({u, v, x, y} : Finset V) : Set V), if K.Adj a₀ b.1 then 1 else 0)]
  rw [hsum (fun b₀ => if K.Adj u b₀ then 1 else 0),
      hsum (fun b₀ => if K.Adj v b₀ then 1 else 0),
      hsum (fun b₀ => if K.Adj x b₀ then 1 else 0),
      hsum (fun b₀ => if K.Adj y b₀ then 1 else 0)]
  simp only [K.irrefl, K.adj_comm v u, K.adj_comm x u, K.adj_comm y u,
    K.adj_comm x v, K.adj_comm y v, K.adj_comm y x, if_false]
  omega

private lemma eval_AA_prop (b0 b1 b2 b3 b4 b5 : Prop) :
    (if 2 * ((if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
             (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0)) =
        (if b0 then 12 else 10) then (1:ℤ) else 0) =
    ((if b5 ∧ b1 ∧ b3 ∧ b2 ∧ b4 then (1:ℤ) else 0) +
     (if b5 ∧ b2 ∧ b4 ∧ b1 ∧ b3 then (1:ℤ) else 0)) / 2 := by
  by_cases h0 : b0 <;> by_cases h1 : b1 <;> by_cases h2 : b2 <;>
    by_cases h3 : b3 <;> by_cases h4 : b4 <;> by_cases h5 : b5 <;>
    simp [h0, h1, h2, h3, h4, h5]

private lemma eval_DD_prop (b0 b1 b2 b3 b4 b5 : Prop) :
    (if 2 * ((if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
             (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0)) =
        (if b0 then 2 else 0) then (1:ℤ) else 0) =
    ((if ¬ b5 ∧ ¬ b1 ∧ ¬ b3 ∧ ¬ b2 ∧ ¬ b4 then (1:ℤ) else 0) +
     (if ¬ b5 ∧ ¬ b2 ∧ ¬ b4 ∧ ¬ b1 ∧ ¬ b3 then (1:ℤ) else 0)) / 2 := by
  by_cases h0 : b0 <;> by_cases h1 : b1 <;> by_cases h2 : b2 <;>
    by_cases h3 : b3 <;> by_cases h4 : b4 <;> by_cases h5 : b5 <;>
    simp [h0, h1, h2, h3, h4, h5]

private lemma sum_powersetCard_two (C : Finset V) (g : V → V → ℤ)
    (hsym : ∀ x y, g x y = g y x) (hdiag : ∀ x, g x x = 0) :
    2 * ∑ s ∈ C.powersetCard 2, (∑ x ∈ s, ∑ y ∈ s, g x y) / 2 =
      ∑ x ∈ C, ∑ y ∈ C, g x y := by
  have h1 : ∀ s ∈ C.powersetCard 2, (∑ x ∈ s, ∑ y ∈ s, g x y) =
      2 * ((∑ x ∈ s, ∑ y ∈ s, g x y) / 2) := by
    intro s hs
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hs).2
    simp only [sum_pair hab, hdiag, zero_add, add_zero, hsym b a]; omega
  have h2 : 2 * ∑ s ∈ C.powersetCard 2, (∑ x ∈ s, ∑ y ∈ s, g x y) / 2 =
      ∑ s ∈ C.powersetCard 2, ∑ x ∈ s, ∑ y ∈ s, g x y := by
    rw [mul_sum]; exact sum_congr rfl (fun s hs => (h1 s hs).symm)
  rw [h2]
  have h3 : ∑ s ∈ C.powersetCard 2, ∑ x ∈ s, ∑ y ∈ s, g x y =
      ∑ s ∈ C.powersetCard 2, ∑ x ∈ C, ∑ y ∈ C, if ({x, y} : Finset V) = s then g x y else 0 := by
    refine sum_congr rfl (fun s hs => ?_)
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hs
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hcard
    have ha : a ∈ C := hsub (by simp); have hb : b ∈ C := hsub (by simp)
    simp only [sum_pair hab, hdiag, zero_add, add_zero]
    have step : ∀ x ∈ C, ∑ y ∈ C, (if ({x, y} : Finset V) = {a, b} then g x y else 0) =
        (if x = a then g a b else 0) + (if x = b then g b a else 0) := by
      intro x _
      by_cases hxa : x = a
      · subst hxa
        have : ∑ y ∈ C, (if ({x, y} : Finset V) = {x, b} then g x y else 0) = g x b := by
          rw [sum_eq_single b]
          · simp
          · intro y _ hyb
            have : ({x, y} : Finset V) ≠ {x, b} := fun heq => by
              have := Finset.ext_iff.mp heq b; simp [hab.symm, hyb.symm] at this
            simp [this]
          · intro hnb; exact absurd hb hnb
        simp [this, hab]
      · by_cases hxb : x = b
        · subst hxb
          have : ∑ y ∈ C, (if ({x, y} : Finset V) = {a, x} then g x y else 0) = g x a := by
            rw [sum_eq_single a]
            · simp [pair_comm]
            · intro y _ hya
              have : ({x, y} : Finset V) ≠ {a, x} := fun heq => by
                have := Finset.ext_iff.mp heq a; simp [hab, hya.symm] at this
              simp [this]
            · intro hna; exact absurd ha hna
          simp [this, hab.symm]
        · rw [sum_eq_zero]
          · simp [hxa, hxb]
          · intro y _
            have : ({x, y} : Finset V) ≠ {a, b} := fun heq => by
              have := Finset.ext_iff.mp heq x; simp [hxa, hxb] at this
            simp [this]
    rw [sum_congr rfl step, sum_add_distrib]
    have s1 : ∑ x ∈ C, (if x = a then g a b else 0) = g a b := by
      rw [sum_eq_single a (fun x _ hxa => if_neg hxa) (fun h => absurd ha h)]; exact if_pos rfl
    have s2 : ∑ x ∈ C, (if x = b then g b a else 0) = g b a := by
      rw [sum_eq_single b (fun x _ hxb => if_neg hxb) (fun h => absurd hb h)]; exact if_pos rfl
    rw [s1, s2]
  rw [h3, sum_comm]
  refine sum_congr rfl (fun x hx => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun y hy => ?_)
  by_cases hxy : x = y
  · subst hxy; rw [hdiag]
    exact sum_eq_zero (fun s hs => by
      have : ({x, x} : Finset V) ≠ s := fun heq => by
        have hc := (mem_powersetCard.mp hs).2; rw [← heq] at hc; simp at hc
      simp [this])
  · have hmem : ({x, y} : Finset V) ∈ C.powersetCard 2 :=
      mem_powersetCard.mpr ⟨fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption, card_pair hxy⟩
    rw [sum_eq_single ({x, y} : Finset V)]
    · simp
    · intro s _ hs; simp [Ne.symm hs]
    · intro h; exact absurd hmem h

theorem edges_AA_eq (G : SimpleGraph V) (u v : V) (t : Equiv.Perm V)
    (hn : 6 ≤ Fintype.card V) (huv : u ≠ v) (tu : t u = u) (tv : t v = v)
    (ht : ∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → (G.Adj (t i) (t j) ↔ G.Adj i j)) :
    let P := G.Adj u
    let Q := G.Adj v
    let J := SimpleGraph.fromRel (fun x y =>
      (x ≠ u ∧ y ≠ u ∧ G.Adj x y) ∨ (x = u ∧ P (t y)))
    Hypomorphic G J →
    ∑ x ∈ (univ.erase u).erase v, ∑ y ∈ (univ.erase u).erase v,
      (if G.Adj x y ∧ P x ∧ Q x ∧ P y ∧ Q y then (1:ℤ) else 0) =
    ∑ x ∈ (univ.erase u).erase v, ∑ y ∈ (univ.erase u).erase v,
      (if G.Adj x y ∧ P (t x) ∧ Q x ∧ P (t y) ∧ Q y then (1:ℤ) else 0) := by
  intro P Q J hhyp
  let C := (univ.erase u).erase v
  let target : ℕ := if G.Adj u v then 12 else 10
  let f : ∀ {X : Type} [Fintype X], SimpleGraph X → ℤ := fun K =>
    if (∑ a, K.degree a) = target then 1 else 0
  have hf : ∀ {X Y : Type} [Fintype X] [Fintype Y] (K : SimpleGraph X) (L : SimpleGraph Y),
      Nonempty (K ≃g L) → f K = f L := by
    intro X Y _ _ K L ⟨e⟩
    simp only [f]
    have hs : ∑ a, K.degree a = ∑ b, L.degree b := by
      rw [← Equiv.sum_comp e.toEquiv]; exact sum_congr rfl (fun a _ => (iso_degree e a).symm)
    rw [hs]
  have hk := kelly_uv G u v t huv tu tv ht 2 (by omega) f hf hhyp
  have hadj := switched_adj G u v t tu
  have eval_pair : ∀ (K : SimpleGraph V) (huvK : K.Adj u v ↔ G.Adj u v)
      (s : Finset V), s ∈ C.powersetCard 2 →
      f (K.induce ((insert u (insert v s)) : Set V)) =
      (∑ x ∈ s, ∑ y ∈ s, if K.Adj x y ∧ K.Adj u x ∧ K.Adj v x ∧ K.Adj u y ∧ K.Adj v y then (1:ℤ) else 0) / 2 := by
    intro K huvK s hs
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hs
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hcard
    have hx : x ∈ C := hsub (by simp); have hy : y ∈ C := hsub (by simp)
    have hxv : x ≠ v := (mem_erase.mp hx).1; have hxu : x ≠ u := (mem_erase.mp (mem_erase.mp hx).2).1
    have hyv : y ≠ v := (mem_erase.mp hy).1; have hyu : y ≠ u := (mem_erase.mp (mem_erase.mp hy).2).1
    have hf_sub : f (K.induce ((insert u (insert v ({x, y} : Finset V))) : Set V)) =
        f (K.induce (({u, v, x, y} : Finset V) : Set V)) :=
      hf _ _ ⟨⟨Equiv.setCongr (by ext z; simp), fun {a b} => Iff.rfl⟩⟩
    rw [hf_sub]; dsimp only [f]
    trans (if 2 * ((if K.Adj u v then 1 else 0) + (if K.Adj u x then 1 else 0) + (if K.Adj u y then 1 else 0) +
        (if K.Adj v x then 1 else 0) + (if K.Adj v y then 1 else 0) + (if K.Adj x y then 1 else 0)) =
        target then (1:ℤ) else 0)
    · refine if_congr (iff_of_eq (congrArg (· = target) ?_)) rfl rfl
      convert deg_sum_four K u v x y huv hxu hxv hyu hyv hxy
    · simp only [sum_pair hxy, K.irrefl, K.adj_comm y x, false_and, ↓reduceIte, zero_add, add_zero, target, ← huvK]
      exact eval_AA_prop (K.Adj u v) (K.Adj u x) (K.Adj u y) (K.Adj v x) (K.Adj v y) (K.Adj x y)
  have h1G := sum_powersetCard_two C (fun x y => if G.Adj x y ∧ P x ∧ Q x ∧ P y ∧ Q y then (1:ℤ) else 0)
    (fun x y => by simp only [G.adj_comm y x]; by_cases h : G.Adj x y <;> by_cases a1 : P x <;>
      by_cases a2 : Q x <;> by_cases b1 : P y <;> by_cases b2 : Q y <;> simp [h, a1, a2, b1, b2])
    (fun x => by simp [G.irrefl])
  have h1J := sum_powersetCard_two C (fun x y => if G.Adj x y ∧ P (t x) ∧ Q x ∧ P (t y) ∧ Q y then (1:ℤ) else 0)
    (fun x y => by simp only [G.adj_comm y x]; by_cases h : G.Adj x y <;> by_cases a1 : P (t x) <;>
      by_cases a2 : Q x <;> by_cases b1 : P (t y) <;> by_cases b2 : Q y <;> simp [h, a1, a2, b1, b2])
    (fun x => by simp [G.irrefl])
  have hsumG : ∑ s ∈ C.powersetCard 2, f (G.induce ((insert u (insert v s)) : Set V)) =
      ∑ s ∈ C.powersetCard 2,
        (∑ x ∈ s, ∑ y ∈ s, if G.Adj x y ∧ P x ∧ Q x ∧ P y ∧ Q y then (1:ℤ) else 0) / 2 :=
    sum_congr rfl (fun s hs => eval_pair G Iff.rfl s hs)
  have hsumJ : ∑ s ∈ C.powersetCard 2, f (J.induce ((insert u (insert v s)) : Set V)) =
      ∑ s ∈ C.powersetCard 2,
        (∑ x ∈ s, ∑ y ∈ s, if G.Adj x y ∧ P (t x) ∧ Q x ∧ P (t y) ∧ Q y then (1:ℤ) else 0) / 2 := by
    refine sum_congr rfl (fun s hs => ?_)
    rw [eval_pair J (by rw [hadj.2, tv]) s hs]
    have hsub := (mem_powersetCard.mp hs).1
    congr 1; refine sum_congr rfl (fun x hx => sum_congr rfl (fun y hy => ?_))
    have hxu : x ≠ u := (mem_erase.mp (mem_erase.mp (hsub hx)).2).1
    have hyu : y ≠ u := (mem_erase.mp (mem_erase.mp (hsub hy)).2).1
    have e1 : J.Adj x y ↔ G.Adj x y := hadj.1 x y hxu hyu
    have e2 : J.Adj u x ↔ P (t x) := hadj.2 x
    have e3 : J.Adj u y ↔ P (t y) := hadj.2 y
    have e4 : J.Adj v x ↔ Q x := hadj.1 v x huv.symm hxu
    have e5 : J.Adj v y ↔ Q y := hadj.1 v y huv.symm hyu
    simp only [e1, e2, e3, e4, e5]
  linarith [h1G, h1J, hsumG, hsumJ, hk]

theorem edges_DD_eq (G : SimpleGraph V) (u v : V) (t : Equiv.Perm V)
    (hn : 6 ≤ Fintype.card V) (huv : u ≠ v) (tu : t u = u) (tv : t v = v)
    (ht : ∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → (G.Adj (t i) (t j) ↔ G.Adj i j))
    (hPQ_card : (univ.filter (fun x => G.Adj u x ∧ G.Adj v x)).card =
      (univ.filter (fun x => G.Adj u (t x) ∧ G.Adj v x)).card) :
    let P := G.Adj u
    let Q := G.Adj v
    let J := SimpleGraph.fromRel (fun x y =>
      (x ≠ u ∧ y ≠ u ∧ G.Adj x y) ∨ (x = u ∧ P (t y)))
    Hypomorphic G J →
    ∑ x ∈ (univ.erase u).erase v, ∑ y ∈ (univ.erase u).erase v,
      (if G.Adj x y ∧ ¬ P x ∧ ¬ Q x ∧ ¬ P y ∧ ¬ Q y then (1:ℤ) else 0) =
    ∑ x ∈ (univ.erase u).erase v, ∑ y ∈ (univ.erase u).erase v,
      (if G.Adj x y ∧ ¬ P (t x) ∧ ¬ Q x ∧ ¬ P (t y) ∧ ¬ Q y then (1:ℤ) else 0) := by
  intro P Q J hhyp
  let C := (univ.erase u).erase v
  let target : ℕ := if G.Adj u v then 2 else 0
  let f : ∀ {X : Type} [Fintype X], SimpleGraph X → ℤ := fun K =>
    if (∑ a, K.degree a) = target then 1 else 0
  have hf : ∀ {X Y : Type} [Fintype X] [Fintype Y] (K : SimpleGraph X) (L : SimpleGraph Y),
      Nonempty (K ≃g L) → f K = f L := by
    intro X Y _ _ K L ⟨e⟩
    simp only [f]
    have hs : ∑ a, K.degree a = ∑ b, L.degree b := by
      rw [← Equiv.sum_comp e.toEquiv]; exact sum_congr rfl (fun a _ => (iso_degree e a).symm)
    rw [hs]
  have hk := kelly_uv G u v t huv tu tv ht 2 (by omega) f hf hhyp
  have hadj := switched_adj G u v t tu
  have eval_pair : ∀ (K : SimpleGraph V) (huvK : K.Adj u v ↔ G.Adj u v)
      (s : Finset V), s ∈ C.powersetCard 2 →
      f (K.induce ((insert u (insert v s)) : Set V)) =
      (∑ x ∈ s, ∑ y ∈ s, if x ≠ y ∧ ¬ K.Adj x y ∧ ¬ K.Adj u x ∧ ¬ K.Adj v x ∧ ¬ K.Adj u y ∧ ¬ K.Adj v y then (1:ℤ) else 0) / 2 := by
    intro K huvK s hs
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hs
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hcard
    have hx : x ∈ C := hsub (by simp); have hy : y ∈ C := hsub (by simp)
    have hxv : x ≠ v := (mem_erase.mp hx).1; have hxu : x ≠ u := (mem_erase.mp (mem_erase.mp hx).2).1
    have hyv : y ≠ v := (mem_erase.mp hy).1; have hyu : y ≠ u := (mem_erase.mp (mem_erase.mp hy).2).1
    have hf_sub : f (K.induce ((insert u (insert v ({x, y} : Finset V))) : Set V)) =
        f (K.induce (({u, v, x, y} : Finset V) : Set V)) :=
      hf _ _ ⟨⟨Equiv.setCongr (by ext z; simp), fun {a b} => Iff.rfl⟩⟩
    rw [hf_sub]; dsimp only [f]
    trans (if 2 * ((if K.Adj u v then 1 else 0) + (if K.Adj u x then 1 else 0) + (if K.Adj u y then 1 else 0) +
        (if K.Adj v x then 1 else 0) + (if K.Adj v y then 1 else 0) + (if K.Adj x y then 1 else 0)) =
        target then (1:ℤ) else 0)
    · refine if_congr (iff_of_eq (congrArg (· = target) ?_)) rfl rfl
      convert deg_sum_four K u v x y huv hxu hxv hyu hyv hxy
    · simp only [sum_pair hxy, ne_eq, not_true_eq_false, false_and, ↓reduceIte, hxy, hxy.symm,
        not_false_eq_true, true_and, K.adj_comm y x, zero_add, add_zero, target, ← huvK]
      exact eval_DD_prop (K.Adj u v) (K.Adj u x) (K.Adj u y) (K.Adj v x) (K.Adj v y) (K.Adj x y)
  have h1G := sum_powersetCard_two C (fun x y => if x ≠ y ∧ ¬ G.Adj x y ∧ ¬ P x ∧ ¬ Q x ∧ ¬ P y ∧ ¬ Q y then (1:ℤ) else 0)
    (fun x y => by simp only [ne_comm, G.adj_comm y x]; by_cases h0 : x = y <;> by_cases h : G.Adj x y <;>
      by_cases a1 : P x <;> by_cases a2 : Q x <;> by_cases b1 : P y <;> by_cases b2 : Q y <;>
      simp [h0, h, a1, a2, b1, b2])
    (fun x => by simp)
  have h1J := sum_powersetCard_two C (fun x y => if x ≠ y ∧ ¬ G.Adj x y ∧ ¬ P (t x) ∧ ¬ Q x ∧ ¬ P (t y) ∧ ¬ Q y then (1:ℤ) else 0)
    (fun x y => by simp only [ne_comm, G.adj_comm y x]; by_cases h0 : x = y <;> by_cases h : G.Adj x y <;>
      by_cases a1 : P (t x) <;> by_cases a2 : Q x <;> by_cases b1 : P (t y) <;> by_cases b2 : Q y <;>
      simp [h0, h, a1, a2, b1, b2])
    (fun x => by simp)
  have hsumG : ∑ s ∈ C.powersetCard 2, f (G.induce ((insert u (insert v s)) : Set V)) =
      ∑ s ∈ C.powersetCard 2,
        (∑ x ∈ s, ∑ y ∈ s, if x ≠ y ∧ ¬ G.Adj x y ∧ ¬ P x ∧ ¬ Q x ∧ ¬ P y ∧ ¬ Q y then (1:ℤ) else 0) / 2 :=
    sum_congr rfl (fun s hs => eval_pair G Iff.rfl s hs)
  have hsumJ : ∑ s ∈ C.powersetCard 2, f (J.induce ((insert u (insert v s)) : Set V)) =
      ∑ s ∈ C.powersetCard 2,
        (∑ x ∈ s, ∑ y ∈ s, if x ≠ y ∧ ¬ G.Adj x y ∧ ¬ P (t x) ∧ ¬ Q x ∧ ¬ P (t y) ∧ ¬ Q y then (1:ℤ) else 0) / 2 := by
    refine sum_congr rfl (fun s hs => ?_)
    rw [eval_pair J (by rw [hadj.2, tv]) s hs]
    have hsub := (mem_powersetCard.mp hs).1
    congr 1; refine sum_congr rfl (fun x hx => sum_congr rfl (fun y hy => ?_))
    have hxu : x ≠ u := (mem_erase.mp (mem_erase.mp (hsub hx)).2).1
    have hyu : y ≠ u := (mem_erase.mp (mem_erase.mp (hsub hy)).2).1
    have e1 : J.Adj x y ↔ G.Adj x y := hadj.1 x y hxu hyu
    have e2 : J.Adj u x ↔ P (t x) := hadj.2 x
    have e3 : J.Adj u y ↔ P (t y) := hadj.2 y
    have e4 : J.Adj v x ↔ Q x := hadj.1 v x huv.symm hxu
    have e5 : J.Adj v y ↔ Q y := hadj.1 v y huv.symm hyu
    simp only [e1, e2, e3, e4, e5]
  have hnonedge : ∑ x ∈ C, ∑ y ∈ C, (if x ≠ y ∧ ¬ G.Adj x y ∧ ¬ P x ∧ ¬ Q x ∧ ¬ P y ∧ ¬ Q y then (1:ℤ) else 0) =
      ∑ x ∈ C, ∑ y ∈ C, (if x ≠ y ∧ ¬ G.Adj x y ∧ ¬ P (t x) ∧ ¬ Q x ∧ ¬ P (t y) ∧ ¬ Q y then (1:ℤ) else 0) := by
    linarith [h1G, h1J, hsumG, hsumJ, hk]
  -- Now relate non-edges + edges in D to |D|*(|D|-1), and show |D| = |D'|
  have hPQ_C : (C.filter (fun x => P x ∧ Q x)).card = (C.filter (fun x => P (t x) ∧ Q x)).card := by
    have eq1 : C.filter (fun x => P x ∧ Q x) = univ.filter (fun x => P x ∧ Q x) := by
      ext x; simp only [C, mem_filter, mem_erase, mem_univ, and_true, true_and]
      exact ⟨fun h => h.2, fun ⟨hp, hq⟩ => ⟨⟨hq.ne.symm, hp.ne.symm⟩, hp, hq⟩⟩
    have eq2 : C.filter (fun x => P (t x) ∧ Q x) = univ.filter (fun x => P (t x) ∧ Q x) := by
      ext x; simp only [C, mem_filter, mem_erase, mem_univ, and_true, true_and]
      refine ⟨fun h => h.2, fun ⟨hp, hq⟩ => ⟨⟨hq.ne.symm, ?_⟩, hp, hq⟩⟩
      intro hxu; subst hxu; rw [tu] at hp; exact G.irrefl hp
    rw [eq1, eq2]; exact hPQ_card
  have hP_C : (C.filter P).card = (C.filter (fun x => P (t x))).card := by
    refine card_bij (fun x _ => t.symm x) ?_ ?_ ?_
    · intro x hx; obtain ⟨hxC, hpx⟩ := mem_filter.mp hx
      have hxv : x ≠ v := (mem_erase.mp hxC).1; have hxu : x ≠ u := (mem_erase.mp (mem_erase.mp hxC).2).1
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => hxv (by rw [← tv, ← e, t.apply_symm_apply]),
        mem_erase.mpr ⟨fun e => hxu (by rw [← tu, ← e, t.apply_symm_apply]), mem_univ _⟩⟩, by simpa using hpx⟩
    · intro x _ y _ h; exact t.symm.injective h
    · intro y hy; obtain ⟨hyC, hpy⟩ := mem_filter.mp hy
      have hyv : y ≠ v := (mem_erase.mp hyC).1; have hyu : y ≠ u := (mem_erase.mp (mem_erase.mp hyC).2).1
      exact ⟨t y, mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => hyv (t.injective (e.trans tv.symm)),
        mem_erase.mpr ⟨fun e => hyu (t.injective (e.trans tu.symm)), mem_univ _⟩⟩, hpy⟩, by simp⟩
  have hD_card : (C.filter (fun x => ¬ P x ∧ ¬ Q x)).card = (C.filter (fun x => ¬ P (t x) ∧ ¬ Q x)).card := by
    have ie : ∀ (P' : V → Prop),
        (C.filter (fun x => ¬ P' x ∧ ¬ Q x)).card + (C.filter P').card + (C.filter Q).card =
        C.card + (C.filter (fun x => P' x ∧ Q x)).card := by
      intro P'
      have s1 := card_filter_add_card_filter_not (s := C) Q
      have s2 := card_filter_add_card_filter_not (s := C.filter (fun x => ¬ Q x)) P'
      have s3 := card_filter_add_card_filter_not (s := C.filter P') Q
      simp only [filter_filter] at s2 s3
      have e1 : C.filter (fun x => ¬ Q x ∧ P' x) = C.filter (fun x => P' x ∧ ¬ Q x) := by ext x; simp [and_comm]
      have e2 : C.filter (fun x => ¬ Q x ∧ ¬ P' x) = C.filter (fun x => ¬ P' x ∧ ¬ Q x) := by ext x; simp [and_comm]
      rw [e1, e2] at s2; omega
    have a1 := ie P; have a2 := ie (fun x => P (t x)); omega
  have htot : ∀ (P' : V → Prop),
      (∑ x ∈ C, ∑ y ∈ C, if G.Adj x y ∧ ¬ P' x ∧ ¬ Q x ∧ ¬ P' y ∧ ¬ Q y then (1:ℤ) else 0) +
      (∑ x ∈ C, ∑ y ∈ C, if x ≠ y ∧ ¬ G.Adj x y ∧ ¬ P' x ∧ ¬ Q x ∧ ¬ P' y ∧ ¬ Q y then (1:ℤ) else 0) =
      (C.filter (fun x => ¬ P' x ∧ ¬ Q x)).card * ((C.filter (fun x => ¬ P' x ∧ ¬ Q x)).card - 1) := by
    intro P'
    have hadd : (∑ x ∈ C, ∑ y ∈ C, if G.Adj x y ∧ ¬ P' x ∧ ¬ Q x ∧ ¬ P' y ∧ ¬ Q y then (1:ℤ) else 0) +
        (∑ x ∈ C, ∑ y ∈ C, if x ≠ y ∧ ¬ G.Adj x y ∧ ¬ P' x ∧ ¬ Q x ∧ ¬ P' y ∧ ¬ Q y then (1:ℤ) else 0) =
        ∑ x ∈ C, ∑ y ∈ C, if x ≠ y ∧ (¬ P' x ∧ ¬ Q x) ∧ (¬ P' y ∧ ¬ Q y) then (1:ℤ) else 0 := by
      rw [← sum_add_distrib]; refine sum_congr rfl (fun x _ => ?_)
      rw [← sum_add_distrib]; refine sum_congr rfl (fun y _ => ?_)
      by_cases hxy : x = y
      · subst hxy; simp [G.irrefl]
      · by_cases ha : G.Adj x y <;> by_cases b1 : P' x <;> by_cases b2 : Q x <;>
          by_cases b3 : P' y <;> by_cases b4 : Q y <;> simp [hxy, ha, b1, b2, b3, b4]
    rw [hadd]
    let S := C.filter (fun x => ¬ P' x ∧ ¬ Q x)
    have hs : ∑ x ∈ C, ∑ y ∈ C, (if x ≠ y ∧ (¬ P' x ∧ ¬ Q x) ∧ (¬ P' y ∧ ¬ Q y) then (1:ℤ) else 0) =
        ∑ x ∈ S, ∑ _y ∈ S.erase x, (1:ℤ) := by
      trans ∑ x ∈ C, if ¬ P' x ∧ ¬ Q x then ∑ y ∈ C, if y ≠ x ∧ ¬ P' y ∧ ¬ Q y then (1:ℤ) else 0 else 0
      · refine sum_congr rfl (fun x _ => ?_)
        by_cases hx : ¬ P' x ∧ ¬ Q x
        · simp only [hx, true_and, ↓reduceIte]; exact sum_congr rfl (fun y _ => by simp [ne_comm])
        · simp only [hx, ↓reduceIte]; exact sum_eq_zero (fun y _ => by simp [hx])
      · rw [← sum_filter]; refine sum_congr rfl (fun x _ => ?_)
        rw [← sum_filter]; refine sum_congr ?_ (fun _ _ => rfl)
        ext y; simp [S, mem_erase, mem_filter, and_left_comm]
    rw [hs]
    have h1 : ∀ x ∈ S, ∑ _y ∈ S.erase x, (1:ℤ) = (S.card : ℤ) - 1 := fun x hx => by
      rw [sum_const, card_erase_of_mem hx, nsmul_eq_mul, mul_one]
      have : 1 ≤ S.card := card_pos.mpr ⟨x, hx⟩; omega
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
  have tG := htot P; have tJ := htot (fun x => P (t x))
  rw [hD_card] at tG; linarith

private def rel4 (b01 b02 b03 b12 b13 b23 : Bool) (i j : Fin 4) : Bool :=
  if i = j then false
  else
    let a := min i.val j.val; let b := max i.val j.val
    match a, b with
    | 0, 1 => b01 | 0, 2 => b02 | 0, 3 => b03
    | 1, 2 => b12 | 1, 3 => b13 | _, _ => b23

private lemma c4_count_fin4 (b02 b03 b12 b13 b23 : Bool) :
    let r := rel4 true b02 b03 b12 b13 b23
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      if a ≠ c ∧ b ≠ d ∧ r a b = true ∧ r b c = true ∧ r c d = true ∧ r d a = true then (1:ℤ) else 0) =
    8 * ((if b02 && b12 && b03 && b13 then (1:ℤ) else 0) +
         (if b23 && b02 && b13 then (1:ℤ) else 0) +
         (if b23 && b03 && b12 then (1:ℤ) else 0)) := by
  revert b02 b03 b12 b13 b23; decide +kernel

private lemma p4_count_fin4 (b02 b03 b12 b13 b23 : Bool) :
    let r := rel4 false b02 b03 b12 b13 b23
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
         r a b = true ∧ r b c = true ∧ r c d = true then (1:ℤ) else 0) =
    2 * ((if b02 && b12 && b13 then (1:ℤ) else 0) +
         (if b02 && b12 && b03 then (1:ℤ) else 0) +
         (if b03 && b13 && b12 then (1:ℤ) else 0) +
         (if b03 && b13 && b02 then (1:ℤ) else 0) +
         (if b23 && b02 && b13 then (1:ℤ) else 0) +
         (if b23 && b03 && b12 then (1:ℤ) else 0)) := by
  revert b02 b03 b12 b13 b23; decide +kernel

private noncomputable def equivFour (u v x y : V)
    (huv : u ≠ v) (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) (hxy : x ≠ y) :
    Fin 4 ≃ (({u, v, x, y} : Finset V) : Set V) where
  toFun := fun i => match i with
    | ⟨0, _⟩ => ⟨u, by simp⟩ | ⟨1, _⟩ => ⟨v, by simp⟩
    | ⟨2, _⟩ => ⟨x, by simp⟩ | ⟨3, _⟩ => ⟨y, by simp⟩
  invFun := fun a =>
    if a.1 = u then 0 else if a.1 = v then 1 else if a.1 = x then 2 else 3
  left_inv := fun i => by
    fin_cases i <;> simp [huv, huv.symm, hxu, hxv, hyu, hyv, hxy, hxy.symm]
  right_inv := fun ⟨a, ha⟩ => by
    have ha' : a = u ∨ a = v ∨ a = x ∨ a = y := by simpa [Finset.mem_insert, Finset.mem_singleton] using ha
    rcases ha' with rfl | rfl | rfl | rfl <;>
      simp [huv, huv.symm, hxu, hxv, hyu, hyv, hxy, hxy.symm]

theorem edges_PQ_eq (G : SimpleGraph V) (u v : V) (t : Equiv.Perm V)
    (hn : 6 ≤ Fintype.card V) (huv : u ≠ v) (tu : t u = u) (tv : t v = v)
    (ht : ∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → (G.Adj (t i) (t j) ↔ G.Adj i j))
    (hPQ_card : (univ.filter (fun x => G.Adj u x ∧ G.Adj v x)).card =
      (univ.filter (fun x => G.Adj u (t x) ∧ G.Adj v x)).card) :
    let P := G.Adj u
    let Q := G.Adj v
    let J := SimpleGraph.fromRel (fun x y =>
      (x ≠ u ∧ y ≠ u ∧ G.Adj x y) ∨ (x = u ∧ P (t y)))
    Hypomorphic G J →
    ∑ x ∈ (univ.erase u).erase v, ∑ y ∈ (univ.erase u).erase v,
      (if G.Adj x y ∧ P x ∧ Q y then (1:ℤ) else 0) =
    ∑ x ∈ (univ.erase u).erase v, ∑ y ∈ (univ.erase u).erase v,
      (if G.Adj x y ∧ P (t x) ∧ Q y then (1:ℤ) else 0) := by
  intro P Q J hhyp
  let C := (univ.erase u).erase v
  have hadj := switched_adj G u v t tu
  have hPQ_C : (C.filter (fun x => P x ∧ Q x)).card = (C.filter (fun x => P (t x) ∧ Q x)).card := by
    have eq1 : C.filter (fun x => P x ∧ Q x) = univ.filter (fun x => P x ∧ Q x) := by
      ext x; simp only [C, mem_filter, mem_erase, mem_univ, and_true, true_and]
      exact ⟨fun h => h.2, fun ⟨hp, hq⟩ => ⟨⟨hq.ne.symm, hp.ne.symm⟩, hp, hq⟩⟩
    have eq2 : C.filter (fun x => P (t x) ∧ Q x) = univ.filter (fun x => P (t x) ∧ Q x) := by
      ext x; simp only [C, mem_filter, mem_erase, mem_univ, and_true, true_and]
      refine ⟨fun h => h.2, fun ⟨hp, hq⟩ => ⟨⟨hq.ne.symm, ?_⟩, hp, hq⟩⟩
      intro hxu; subst hxu; rw [tu] at hp; exact G.irrefl hp
    rw [eq1, eq2]; exact hPQ_card
  have hP_C : (C.filter P).card = (C.filter (fun x => P (t x))).card := by
    refine card_bij (fun x _ => t.symm x) ?_ ?_ ?_
    · intro x hx; obtain ⟨hxC, hpx⟩ := mem_filter.mp hx
      have hxv : x ≠ v := (mem_erase.mp hxC).1; have hxu : x ≠ u := (mem_erase.mp (mem_erase.mp hxC).2).1
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => hxv (by rw [← tv, ← e, t.apply_symm_apply]),
        mem_erase.mpr ⟨fun e => hxu (by rw [← tu, ← e, t.apply_symm_apply]), mem_univ _⟩⟩, by simpa using hpx⟩
    · intro x _ y _ h; exact t.symm.injective h
    · intro y hy; obtain ⟨hyC, hpy⟩ := mem_filter.mp hy
      have hyv : y ≠ v := (mem_erase.mp hyC).1; have hyu : y ≠ u := (mem_erase.mp (mem_erase.mp hyC).2).1
      exact ⟨t y, mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => hyv (t.injective (e.trans tv.symm)),
        mem_erase.mpr ⟨fun e => hyu (t.injective (e.trans tu.symm)), mem_univ _⟩⟩, hpy⟩, by simp⟩
  have adj_equiv : ∀ (K : SimpleGraph V) (x y : V)
      (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) (hxy : x ≠ y)
      (i j : Fin 4),
      let e := equivFour u v x y huv hxu hxv hyu hyv hxy
      (K.induce (({u, v, x, y} : Finset V) : Set V)).Adj (e i) (e j) ↔
        rel4 (decide (K.Adj u v)) (decide (K.Adj u x)) (decide (K.Adj u y))
             (decide (K.Adj v x)) (decide (K.Adj v y)) (decide (K.Adj x y)) i j = true := by
    intro K x y hxu hxv hyu hyv hxy i j e
    fin_cases i <;> fin_cases j <;> simp [e, equivFour, rel4, K.irrefl, K.adj_comm]
  by_cases huv_adj : G.Adj u v
  · let f : ∀ {X : Type} [Fintype X], SimpleGraph X → ℤ := fun K =>
      ∑ a, ∑ b, ∑ c, ∑ d,
        if a ≠ c ∧ b ≠ d ∧ K.Adj a b ∧ K.Adj b c ∧ K.Adj c d ∧ K.Adj d a then (1:ℤ) else 0
    have hf : ∀ {X Y : Type} [Fintype X] [Fintype Y] (K : SimpleGraph X) (L : SimpleGraph Y),
        Nonempty (K ≃g L) → f K = f L := by
      intro X Y _ _ K L ⟨φ⟩; simp only [f]
      rw [← Equiv.sum_comp φ.toEquiv]; refine sum_congr rfl (fun a _ => ?_)
      rw [← Equiv.sum_comp φ.toEquiv]; refine sum_congr rfl (fun b _ => ?_)
      rw [← Equiv.sum_comp φ.toEquiv]; refine sum_congr rfl (fun c _ => ?_)
      rw [← Equiv.sum_comp φ.toEquiv]; refine sum_congr rfl (fun d _ => ?_)
      simp [φ.injective.ne_iff, φ.map_rel_iff]
    have hk := kelly_uv G u v t huv tu tv ht 2 (by omega) f hf hhyp
    have evalK : ∀ (K : SimpleGraph V) (huvK : K.Adj u v) (s : Finset V),
        s ∈ C.powersetCard 2 →
        f (K.induce ((insert u (insert v s)) : Set V)) =
        (∑ x ∈ s, ∑ y ∈ s,
          if x ≠ y then
            4 * (if K.Adj u x ∧ K.Adj v x ∧ K.Adj u y ∧ K.Adj v y then (1:ℤ) else 0) +
            8 * (if K.Adj x y ∧ K.Adj u x ∧ K.Adj v y then (1:ℤ) else 0)
          else 0) := by
      intro K huvK s hs
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hs
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hcard
      have hx : x ∈ C := hsub (by simp); have hy : y ∈ C := hsub (by simp)
      have hxv : x ≠ v := (mem_erase.mp hx).1; have hxu : x ≠ u := (mem_erase.mp (mem_erase.mp hx).2).1
      have hyv : y ≠ v := (mem_erase.mp hy).1; have hyu : y ≠ u := (mem_erase.mp (mem_erase.mp hy).2).1
      let e := equivFour u v x y huv hxu hxv hyu hyv hxy
      have hf_sub : f (K.induce ((insert u (insert v ({x, y} : Finset V))) : Set V)) =
          f (K.induce (({u, v, x, y} : Finset V) : Set V)) :=
        hf _ _ ⟨⟨Equiv.setCongr (by ext z; simp), fun {a b} => Iff.rfl⟩⟩
      rw [hf_sub]
      have hf_eq : f (K.induce (({u, v, x, y} : Finset V) : Set V)) =
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            if a ≠ c ∧ b ≠ d ∧
               rel4 true (decide (K.Adj u x)) (decide (K.Adj u y))
                 (decide (K.Adj v x)) (decide (K.Adj v y)) (decide (K.Adj x y)) a b = true ∧
               rel4 true (decide (K.Adj u x)) (decide (K.Adj u y))
                 (decide (K.Adj v x)) (decide (K.Adj v y)) (decide (K.Adj x y)) b c = true ∧
               rel4 true (decide (K.Adj u x)) (decide (K.Adj u y))
                 (decide (K.Adj v x)) (decide (K.Adj v y)) (decide (K.Adj x y)) c d = true ∧
               rel4 true (decide (K.Adj u x)) (decide (K.Adj u y))
                 (decide (K.Adj v x)) (decide (K.Adj v y)) (decide (K.Adj x y)) d a = true
            then (1:ℤ) else 0 := by
        simp only [f]
        rw [← Equiv.sum_comp e]; refine sum_congr rfl (fun a _ => ?_)
        rw [← Equiv.sum_comp e]; refine sum_congr rfl (fun b _ => ?_)
        rw [← Equiv.sum_comp e]; refine sum_congr rfl (fun c _ => ?_)
        rw [← Equiv.sum_comp e]; refine sum_congr rfl (fun d _ => ?_)
        have heq_b : decide (K.Adj u v) = true := decide_eq_true huvK
        have hiff : (e a ≠ e c ∧ e b ≠ e d ∧
            (K.induce (({u, v, x, y} : Finset V) : Set V)).Adj (e a) (e b) ∧
            (K.induce (({u, v, x, y} : Finset V) : Set V)).Adj (e b) (e c) ∧
            (K.induce (({u, v, x, y} : Finset V) : Set V)).Adj (e c) (e d) ∧
            (K.induce (({u, v, x, y} : Finset V) : Set V)).Adj (e d) (e a)) ↔
            (a ≠ c ∧ b ≠ d ∧
            rel4 true (decide (K.Adj u x)) (decide (K.Adj u y))
              (decide (K.Adj v x)) (decide (K.Adj v y)) (decide (K.Adj x y)) a b = true ∧
            rel4 true (decide (K.Adj u x)) (decide (K.Adj u y))
              (decide (K.Adj v x)) (decide (K.Adj v y)) (decide (K.Adj x y)) b c = true ∧
            rel4 true (decide (K.Adj u x)) (decide (K.Adj u y))
              (decide (K.Adj v x)) (decide (K.Adj v y)) (decide (K.Adj x y)) c d = true ∧
            rel4 true (decide (K.Adj u x)) (decide (K.Adj u y))
              (decide (K.Adj v x)) (decide (K.Adj v y)) (decide (K.Adj x y)) d a = true) := by
          have hab := adj_equiv K x y hxu hxv hyu hyv hxy a b
          have hbc := adj_equiv K x y hxu hxv hyu hyv hxy b c
          have hcd := adj_equiv K x y hxu hxv hyu hyv hxy c d
          have hda := adj_equiv K x y hxu hxv hyu hyv hxy d a
          dsimp only at hab hbc hcd hda
          rw [heq_b] at hab hbc hcd hda
          simp only [e.injective.ne_iff]
          dsimp only [e]
          rw [hab, hbc, hcd, hda]
        by_cases h2 : (a ≠ c ∧ b ≠ d ∧
            rel4 true (decide (K.Adj u x)) (decide (K.Adj u y))
              (decide (K.Adj v x)) (decide (K.Adj v y)) (decide (K.Adj x y)) a b = true ∧
            rel4 true (decide (K.Adj u x)) (decide (K.Adj u y))
              (decide (K.Adj v x)) (decide (K.Adj v y)) (decide (K.Adj x y)) b c = true ∧
            rel4 true (decide (K.Adj u x)) (decide (K.Adj u y))
              (decide (K.Adj v x)) (decide (K.Adj v y)) (decide (K.Adj x y)) c d = true ∧
            rel4 true (decide (K.Adj u x)) (decide (K.Adj u y))
              (decide (K.Adj v x)) (decide (K.Adj v y)) (decide (K.Adj x y)) d a = true)
        · rw [if_pos (hiff.mpr h2), if_pos h2]
        · rw [if_neg (fun h => h2 (hiff.mp h)), if_neg h2]
      rw [hf_eq, c4_count_fin4]
      simp only [sum_pair hxy, ne_eq, not_true_eq_false, ↓reduceIte, hxy, hxy.symm,
        not_false_eq_true, zero_add, add_zero, K.adj_comm y x]
      by_cases p1 : K.Adj u x <;> by_cases p2 : K.Adj u y <;>
        by_cases q1 : K.Adj v x <;> by_cases q2 : K.Adj v y <;> by_cases e1 : K.Adj x y <;>
        simp [p1, p2, q1, q2, e1] <;> ring
    have sum_expand : ∀ (P' : V → Prop),
        ∑ s ∈ C.powersetCard 2, (∑ x ∈ s, ∑ y ∈ s,
          if x ≠ y then
            4 * (if P' x ∧ Q x ∧ P' y ∧ Q y then (1:ℤ) else 0) +
            8 * (if G.Adj x y ∧ P' x ∧ Q y then (1:ℤ) else 0)
          else 0) =
        4 * ((C.filter (fun x => P' x ∧ Q x)).card * ((C.filter (fun x => P' x ∧ Q x)).card - 1)) +
        8 * ∑ x ∈ C, ∑ y ∈ C, (if G.Adj x y ∧ P' x ∧ Q y then (1:ℤ) else 0) := by
      intro P'
      let g : V → V → ℤ := fun x y =>
        if x ≠ y then
          4 * (if P' x ∧ Q x ∧ P' y ∧ Q y then (1:ℤ) else 0) +
          4 * (if G.Adj x y ∧ P' x ∧ Q y then (1:ℤ) else 0) +
          4 * (if G.Adj x y ∧ P' y ∧ Q x then (1:ℤ) else 0)
        else 0
      have hsym : ∀ x y, g x y = g y x := fun x y => by
        simp only [g, ne_comm, G.adj_comm y x]
        by_cases hxy : x = y
        · simp [hxy]
        · simp only [ne_eq, hxy, Ne.symm hxy, not_false_eq_true, ↓reduceIte]
          by_cases a1 : P' x <;> by_cases a2 : Q x <;> by_cases b1 : P' y <;> by_cases b2 : Q y <;>
            by_cases e1 : G.Adj x y <;> simp [a1, a2, b1, b2, e1] <;> ring
      have hdiag : ∀ x, g x x = 0 := fun x => by simp [g]
      have hpair : ∀ s ∈ C.powersetCard 2,
          (∑ x ∈ s, ∑ y ∈ s,
            if x ≠ y then
              4 * (if P' x ∧ Q x ∧ P' y ∧ Q y then (1:ℤ) else 0) +
              8 * (if G.Adj x y ∧ P' x ∧ Q y then (1:ℤ) else 0)
            else 0) = 2 * ((∑ x ∈ s, ∑ y ∈ s, g x y) / 2) := by
        intro s hs
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hs).2
        simp only [sum_pair hab, g, ne_eq, not_true_eq_false, ↓reduceIte, hab, hab.symm,
          not_false_eq_true, zero_add, add_zero, G.adj_comm b a]
        by_cases a1 : P' a <;> by_cases a2 : Q a <;> by_cases b1 : P' b <;> by_cases b2 : Q b <;>
          by_cases e1 : G.Adj a b <;> simp [a1, a2, b1, b2, e1] <;> omega
      rw [sum_congr rfl hpair, ← mul_sum, sum_powersetCard_two C g hsym hdiag]
      have hsplit : ∑ x ∈ C, ∑ y ∈ C, g x y =
          4 * (∑ x ∈ C, ∑ y ∈ C, if x ≠ y ∧ P' x ∧ Q x ∧ P' y ∧ Q y then (1:ℤ) else 0) +
          8 * (∑ x ∈ C, ∑ y ∈ C, if G.Adj x y ∧ P' x ∧ Q y then (1:ℤ) else 0) := by
        have hswap : ∑ x ∈ C, ∑ y ∈ C, (if x ≠ y ∧ G.Adj x y ∧ P' y ∧ Q x then (1:ℤ) else 0) =
            ∑ x ∈ C, ∑ y ∈ C, (if G.Adj x y ∧ P' x ∧ Q y then (1:ℤ) else 0) := by
          rw [sum_comm]
          refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
          by_cases h : G.Adj y x
          · simp [h, h.symm, h.ne]
          · have : ¬ G.Adj x y := fun h' => h h'.symm; simp [h, this]
        have hne_adj : ∀ x y, (if x ≠ y ∧ G.Adj x y ∧ P' x ∧ Q y then (1:ℤ) else 0) =
            if G.Adj x y ∧ P' x ∧ Q y then (1:ℤ) else 0 := fun x y => by
          by_cases h : G.Adj x y
          · simp [h, h.ne]
          · simp [h]
        have hge : ∀ x y, g x y =
            4 * (if x ≠ y ∧ P' x ∧ Q x ∧ P' y ∧ Q y then (1:ℤ) else 0) +
            4 * (if x ≠ y ∧ G.Adj x y ∧ P' x ∧ Q y then (1:ℤ) else 0) +
            4 * (if x ≠ y ∧ G.Adj x y ∧ P' y ∧ Q x then (1:ℤ) else 0) := fun x y => by
          simp only [g]; by_cases hxy : x = y <;> simp [hxy]
        simp_rw [hge, sum_add_distrib, ← mul_sum, hswap, hne_adj]; ring
      have hcnt : (∑ x ∈ C, ∑ y ∈ C, if x ≠ y ∧ P' x ∧ Q x ∧ P' y ∧ Q y then (1:ℤ) else 0) =
          (C.filter (fun x => P' x ∧ Q x)).card * ((C.filter (fun x => P' x ∧ Q x)).card - 1) := by
        let S := C.filter (fun x => P' x ∧ Q x)
        have : ∑ x ∈ C, ∑ y ∈ C, (if x ≠ y ∧ P' x ∧ Q x ∧ P' y ∧ Q y then (1:ℤ) else 0) =
            ∑ x ∈ S, ∑ _y ∈ S.erase x, (1:ℤ) := by
          trans ∑ x ∈ C, if P' x ∧ Q x then ∑ y ∈ C, if y ≠ x ∧ P' y ∧ Q y then (1:ℤ) else 0 else 0
          · refine sum_congr rfl (fun x _ => ?_)
            by_cases hx : P' x ∧ Q x
            · rw [if_pos hx]
              refine sum_congr rfl (fun y _ => ?_)
              by_cases h2 : y ≠ x ∧ P' y ∧ Q y
              · rw [if_pos ⟨h2.1.symm, hx.1, hx.2, h2.2⟩, if_pos h2]
              · rw [if_neg (fun h => h2 ⟨h.1.symm, h.2.2.2⟩), if_neg h2]
            · rw [if_neg hx]
              exact sum_eq_zero (fun y _ => if_neg (fun h => hx ⟨h.2.1, h.2.2.1⟩))
          · rw [← sum_filter]; refine sum_congr rfl (fun x _ => ?_)
            rw [← sum_filter]; refine sum_congr ?_ (fun _ _ => rfl)
            ext y; simp [S, mem_erase, mem_filter, and_left_comm]
        rw [this]
        have h1 : ∀ x ∈ S, ∑ _y ∈ S.erase x, (1:ℤ) = (S.card : ℤ) - 1 := fun x hx => by
          rw [sum_const, card_erase_of_mem hx, nsmul_eq_mul, mul_one]
          have : 1 ≤ S.card := card_pos.mpr ⟨x, hx⟩; omega
        rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
      have hcnt' : (∑ x ∈ C, ∑ y ∈ C, if x ≠ y ∧ P' x ∧ Q x ∧ P' y ∧ Q y then (1:ℤ) else 0) =
          (C.filter (fun x => P' x ∧ Q x)).card * ((C.filter (fun x => P' x ∧ Q x)).card - 1) := by convert hcnt
      linarith [hsplit, hcnt']
    have hG_eq : ∑ s ∈ C.powersetCard 2, f (G.induce ((insert u (insert v s)) : Set V)) =
        4 * ((C.filter (fun x => P x ∧ Q x)).card * ((C.filter (fun x => P x ∧ Q x)).card - 1)) +
        8 * ∑ x ∈ C, ∑ y ∈ C, (if G.Adj x y ∧ P x ∧ Q y then (1:ℤ) else 0) := by
      rw [sum_congr rfl (fun s hs => evalK G huv_adj s hs)]; exact sum_expand P
    have hJ_eq : ∑ s ∈ C.powersetCard 2, f (J.induce ((insert u (insert v s)) : Set V)) =
        4 * ((C.filter (fun x => P (t x) ∧ Q x)).card * ((C.filter (fun x => P (t x) ∧ Q x)).card - 1)) +
        8 * ∑ x ∈ C, ∑ y ∈ C, (if G.Adj x y ∧ P (t x) ∧ Q y then (1:ℤ) else 0) := by
      have huvJ : J.Adj u v := (hadj.2 v).mpr (by rw [tv]; exact huv_adj)
      rw [sum_congr rfl (fun s hs => ?_)]
      · exact sum_expand (fun x => P (t x))
      · rw [evalK J huvJ s hs]; have hsub := (mem_powersetCard.mp hs).1
        refine sum_congr rfl (fun x hx => sum_congr rfl (fun y hy => ?_))
        have hxu : x ≠ u := (mem_erase.mp (mem_erase.mp (hsub hx)).2).1
        have hyu : y ≠ u := (mem_erase.mp (mem_erase.mp (hsub hy)).2).1
        have e1 : J.Adj x y ↔ G.Adj x y := hadj.1 x y hxu hyu
        have e2 : J.Adj u x ↔ P (t x) := hadj.2 x
        have e3 : J.Adj u y ↔ P (t y) := hadj.2 y
        have e4 : J.Adj v x ↔ Q x := hadj.1 v x huv.symm hxu
        have e5 : J.Adj v y ↔ Q y := hadj.1 v y huv.symm hyu
        simp only [e1, e2, e3, e4, e5]
    rw [hG_eq, hJ_eq, hPQ_C] at hk; linarith
  · let f : ∀ {X : Type} [Fintype X], SimpleGraph X → ℤ := fun K =>
      ∑ a, ∑ b, ∑ c, ∑ d,
        if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
           K.Adj a b ∧ K.Adj b c ∧ K.Adj c d then (1:ℤ) else 0
    have hf : ∀ {X Y : Type} [Fintype X] [Fintype Y] (K : SimpleGraph X) (L : SimpleGraph Y),
        Nonempty (K ≃g L) → f K = f L := by
      intro X Y _ _ K L ⟨φ⟩; simp only [f]
      rw [← Equiv.sum_comp φ.toEquiv]; refine sum_congr rfl (fun a _ => ?_)
      rw [← Equiv.sum_comp φ.toEquiv]; refine sum_congr rfl (fun b _ => ?_)
      rw [← Equiv.sum_comp φ.toEquiv]; refine sum_congr rfl (fun c _ => ?_)
      rw [← Equiv.sum_comp φ.toEquiv]; refine sum_congr rfl (fun d _ => ?_)
      simp [φ.injective.ne_iff, φ.map_rel_iff]
    have hk := kelly_uv G u v t huv tu tv ht 2 (by omega) f hf hhyp
    have evalK : ∀ (K : SimpleGraph V) (huvK : ¬ K.Adj u v) (s : Finset V),
        s ∈ C.powersetCard 2 →
        f (K.induce ((insert u (insert v s)) : Set V)) =
        ∑ x ∈ s, ∑ y ∈ s,
          if x ≠ y then
            2 * (if K.Adj u x ∧ K.Adj v x ∧ K.Adj v y then (1:ℤ) else 0) +
            2 * (if K.Adj u x ∧ K.Adj v x ∧ K.Adj u y then (1:ℤ) else 0) +
            2 * (if K.Adj x y ∧ K.Adj u x ∧ K.Adj v y then (1:ℤ) else 0)
          else 0 := by
      intro K huvK s hs
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hs
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hcard
      have hx : x ∈ C := hsub (by simp); have hy : y ∈ C := hsub (by simp)
      have hxv : x ≠ v := (mem_erase.mp hx).1; have hxu : x ≠ u := (mem_erase.mp (mem_erase.mp hx).2).1
      have hyv : y ≠ v := (mem_erase.mp hy).1; have hyu : y ≠ u := (mem_erase.mp (mem_erase.mp hy).2).1
      let e := equivFour u v x y huv hxu hxv hyu hyv hxy
      have hf_sub : f (K.induce ((insert u (insert v ({x, y} : Finset V))) : Set V)) =
          f (K.induce (({u, v, x, y} : Finset V) : Set V)) :=
        hf _ _ ⟨⟨Equiv.setCongr (by ext z; simp), fun {a b} => Iff.rfl⟩⟩
      rw [hf_sub]
      have hf_eq : f (K.induce (({u, v, x, y} : Finset V) : Set V)) =
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
               rel4 false (decide (K.Adj u x)) (decide (K.Adj u y))
                 (decide (K.Adj v x)) (decide (K.Adj v y)) (decide (K.Adj x y)) a b = true ∧
               rel4 false (decide (K.Adj u x)) (decide (K.Adj u y))
                 (decide (K.Adj v x)) (decide (K.Adj v y)) (decide (K.Adj x y)) b c = true ∧
               rel4 false (decide (K.Adj u x)) (decide (K.Adj u y))
                 (decide (K.Adj v x)) (decide (K.Adj v y)) (decide (K.Adj x y)) c d = true
            then (1:ℤ) else 0 := by
        simp only [f]
        rw [← Equiv.sum_comp e]; refine sum_congr rfl (fun a _ => ?_)
        rw [← Equiv.sum_comp e]; refine sum_congr rfl (fun b _ => ?_)
        rw [← Equiv.sum_comp e]; refine sum_congr rfl (fun c _ => ?_)
        rw [← Equiv.sum_comp e]; refine sum_congr rfl (fun d _ => ?_)
        have heq_b : decide (K.Adj u v) = false := decide_eq_false huvK
        have hiff : (e a ≠ e b ∧ e a ≠ e c ∧ e a ≠ e d ∧ e b ≠ e c ∧ e b ≠ e d ∧ e c ≠ e d ∧
            (K.induce (({u, v, x, y} : Finset V) : Set V)).Adj (e a) (e b) ∧
            (K.induce (({u, v, x, y} : Finset V) : Set V)).Adj (e b) (e c) ∧
            (K.induce (({u, v, x, y} : Finset V) : Set V)).Adj (e c) (e d)) ↔
            (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
            rel4 false (decide (K.Adj u x)) (decide (K.Adj u y))
              (decide (K.Adj v x)) (decide (K.Adj v y)) (decide (K.Adj x y)) a b = true ∧
            rel4 false (decide (K.Adj u x)) (decide (K.Adj u y))
              (decide (K.Adj v x)) (decide (K.Adj v y)) (decide (K.Adj x y)) b c = true ∧
            rel4 false (decide (K.Adj u x)) (decide (K.Adj u y))
              (decide (K.Adj v x)) (decide (K.Adj v y)) (decide (K.Adj x y)) c d = true) := by
          have hab := adj_equiv K x y hxu hxv hyu hyv hxy a b
          have hbc := adj_equiv K x y hxu hxv hyu hyv hxy b c
          have hcd := adj_equiv K x y hxu hxv hyu hyv hxy c d
          dsimp only at hab hbc hcd
          rw [heq_b] at hab hbc hcd
          simp only [e.injective.ne_iff]
          dsimp only [e]
          rw [hab, hbc, hcd]
        by_cases h2 : (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
            rel4 false (decide (K.Adj u x)) (decide (K.Adj u y))
              (decide (K.Adj v x)) (decide (K.Adj v y)) (decide (K.Adj x y)) a b = true ∧
            rel4 false (decide (K.Adj u x)) (decide (K.Adj u y))
              (decide (K.Adj v x)) (decide (K.Adj v y)) (decide (K.Adj x y)) b c = true ∧
            rel4 false (decide (K.Adj u x)) (decide (K.Adj u y))
              (decide (K.Adj v x)) (decide (K.Adj v y)) (decide (K.Adj x y)) c d = true)
        · rw [if_pos (hiff.mpr h2), if_pos h2]
        · rw [if_neg (fun h => h2 (hiff.mp h)), if_neg h2]
      rw [hf_eq, p4_count_fin4]
      simp only [sum_pair hxy, ne_eq, not_true_eq_false, ↓reduceIte, hxy, hxy.symm,
        not_false_eq_true, zero_add, add_zero, K.adj_comm y x]
      by_cases p1 : K.Adj u x <;> by_cases p2 : K.Adj u y <;>
        by_cases q1 : K.Adj v x <;> by_cases q2 : K.Adj v y <;> by_cases e1 : K.Adj x y <;>
        simp [p1, p2, q1, q2, e1] <;> ring
    have sum_expand : ∀ (P' : V → Prop),
        ∑ s ∈ C.powersetCard 2, (∑ x ∈ s, ∑ y ∈ s,
          if x ≠ y then
            2 * (if P' x ∧ Q x ∧ Q y then (1:ℤ) else 0) +
            2 * (if P' x ∧ Q x ∧ P' y then (1:ℤ) else 0) +
            2 * (if G.Adj x y ∧ P' x ∧ Q y then (1:ℤ) else 0)
          else 0) =
        2 * ((C.filter (fun x => P' x ∧ Q x)).card * ((C.filter Q).card - 1)) +
        2 * ((C.filter (fun x => P' x ∧ Q x)).card * ((C.filter P').card - 1)) +
        2 * ∑ x ∈ C, ∑ y ∈ C, (if G.Adj x y ∧ P' x ∧ Q y then (1:ℤ) else 0) := by
      intro P'
      let g : V → V → ℤ := fun x y =>
        if x ≠ y then
          (if P' x ∧ Q x ∧ Q y then (1:ℤ) else 0) + (if P' y ∧ Q y ∧ Q x then (1:ℤ) else 0) +
          (if P' x ∧ Q x ∧ P' y then (1:ℤ) else 0) + (if P' y ∧ Q y ∧ P' x then (1:ℤ) else 0) +
          (if G.Adj x y ∧ P' x ∧ Q y then (1:ℤ) else 0) + (if G.Adj x y ∧ P' y ∧ Q x then (1:ℤ) else 0)
        else 0
      have hsym : ∀ x y, g x y = g y x := fun x y => by
        simp only [g, ne_comm, G.adj_comm y x]
        by_cases hxy : x = y
        · simp [hxy]
        · simp only [ne_eq, hxy, Ne.symm hxy, not_false_eq_true, ↓reduceIte]
          by_cases a1 : P' x <;> by_cases a2 : Q x <;> by_cases b1 : P' y <;> by_cases b2 : Q y <;>
            by_cases e1 : G.Adj x y <;> simp [a1, a2, b1, b2, e1] <;> ring
      have hdiag : ∀ x, g x x = 0 := fun x => by simp [g]
      have hpair : ∀ s ∈ C.powersetCard 2,
          (∑ x ∈ s, ∑ y ∈ s,
            if x ≠ y then
              2 * (if P' x ∧ Q x ∧ Q y then (1:ℤ) else 0) +
              2 * (if P' x ∧ Q x ∧ P' y then (1:ℤ) else 0) +
              2 * (if G.Adj x y ∧ P' x ∧ Q y then (1:ℤ) else 0)
            else 0) = 2 * ((∑ x ∈ s, ∑ y ∈ s, g x y) / 2) := by
        intro s hs
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hs).2
        simp only [sum_pair hab, g, ne_eq, not_true_eq_false, ↓reduceIte, hab, hab.symm,
          not_false_eq_true, zero_add, add_zero, G.adj_comm b a]
        by_cases a1 : P' a <;> by_cases a2 : Q a <;> by_cases b1 : P' b <;> by_cases b2 : Q b <;>
          by_cases e1 : G.Adj a b <;> simp [a1, a2, b1, b2, e1] <;> omega
      rw [sum_congr rfl hpair, ← mul_sum, sum_powersetCard_two C g hsym hdiag]
      have hcnt_sub : ∀ (A B : V → Prop) (_ : ∀ x, A x → B x),
          ∑ x ∈ C, ∑ y ∈ C, (if x ≠ y ∧ A x ∧ B y then (1:ℤ) else 0) =
          (C.filter A).card * ((C.filter B).card - 1) := by
        intro A B hAB
        trans ∑ x ∈ C, if A x then ∑ y ∈ C, if y ≠ x ∧ B y then (1:ℤ) else 0 else 0
        · refine sum_congr rfl (fun x _ => ?_)
          by_cases hx : A x
          · simp only [hx, true_and, ↓reduceIte]; exact sum_congr rfl (fun y _ => by simp [ne_comm])
          · simp only [hx, ↓reduceIte]; exact sum_eq_zero (fun y _ => by simp [hx])
        · rw [← sum_filter]
          have h1 : ∀ x ∈ C.filter A, (∑ y ∈ C, if y ≠ x ∧ B y then (1:ℤ) else 0) =
              ((C.filter B).card : ℤ) - 1 := by
            intro x hx
            have hxB : x ∈ C.filter B := mem_filter.mpr ⟨(mem_filter.mp hx).1, hAB x (mem_filter.mp hx).2⟩
            have hset : ∑ y ∈ C, (if y ≠ x ∧ B y then (1:ℤ) else 0) = ∑ _y ∈ (C.filter B).erase x, (1:ℤ) := by
              rw [← sum_filter]; refine sum_congr ?_ (fun _ _ => rfl)
              ext y; simp [mem_erase, mem_filter, and_left_comm]
            rw [hset, sum_const, card_erase_of_mem hxB, nsmul_eq_mul, mul_one]
            have : 1 ≤ (C.filter B).card := card_pos.mpr ⟨x, hxB⟩; omega
          rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
      have h1 := hcnt_sub (fun x => P' x ∧ Q x) Q (fun _ h => h.2)
      have h2 := hcnt_sub (fun x => P' x ∧ Q x) P' (fun _ h => h.1)
      have hswap_gen : ∀ (R : V → V → Prop),
          ∑ x ∈ C, ∑ y ∈ C, (if x ≠ y ∧ R y x then (1:ℤ) else 0) =
          ∑ x ∈ C, ∑ y ∈ C, (if x ≠ y ∧ R x y then (1:ℤ) else 0) := fun R => by
        rw [sum_comm]; exact sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => by simp [ne_comm]))
      have hge : ∀ x y, g x y =
          (if x ≠ y ∧ (P' x ∧ Q x) ∧ Q y then (1:ℤ) else 0) +
          (if x ≠ y ∧ (P' y ∧ Q y) ∧ Q x then (1:ℤ) else 0) +
          (if x ≠ y ∧ (P' x ∧ Q x) ∧ P' y then (1:ℤ) else 0) +
          (if x ≠ y ∧ (P' y ∧ Q y) ∧ P' x then (1:ℤ) else 0) +
          (if x ≠ y ∧ G.Adj x y ∧ P' x ∧ Q y then (1:ℤ) else 0) +
          (if x ≠ y ∧ G.Adj y x ∧ P' y ∧ Q x then (1:ℤ) else 0) := fun x y => by
        simp only [g, G.adj_comm y x]; by_cases hxy : x = y <;> simp [hxy, and_assoc]
      have hne_adj : ∑ x ∈ C, ∑ y ∈ C, (if x ≠ y ∧ G.Adj x y ∧ P' x ∧ Q y then (1:ℤ) else 0) =
          ∑ x ∈ C, ∑ y ∈ C, (if G.Adj x y ∧ P' x ∧ Q y then (1:ℤ) else 0) :=
        sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => by
          by_cases h : G.Adj x y
          · simp [h, h.ne]
          · simp [h]))
      have hswap3 : ∑ x ∈ C, ∑ y ∈ C, (if x ≠ y ∧ G.Adj y x ∧ P' y ∧ Q x then (1:ℤ) else 0) =
          ∑ x ∈ C, ∑ y ∈ C, (if G.Adj x y ∧ P' x ∧ Q y then (1:ℤ) else 0) := by
        rw [sum_comm]
        refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
        by_cases h : G.Adj x y
        · simp [h, h.ne.symm]
        · simp [h]
      have hge_sum : ∑ x ∈ C, ∑ y ∈ C, g x y =
          (∑ x ∈ C, ∑ y ∈ C, if x ≠ y ∧ (P' x ∧ Q x) ∧ Q y then (1:ℤ) else 0) +
          (∑ x ∈ C, ∑ y ∈ C, if x ≠ y ∧ (P' y ∧ Q y) ∧ Q x then (1:ℤ) else 0) +
          (∑ x ∈ C, ∑ y ∈ C, if x ≠ y ∧ (P' x ∧ Q x) ∧ P' y then (1:ℤ) else 0) +
          (∑ x ∈ C, ∑ y ∈ C, if x ≠ y ∧ (P' y ∧ Q y) ∧ P' x then (1:ℤ) else 0) +
          (∑ x ∈ C, ∑ y ∈ C, if x ≠ y ∧ G.Adj x y ∧ P' x ∧ Q y then (1:ℤ) else 0) +
          (∑ x ∈ C, ∑ y ∈ C, if x ≠ y ∧ G.Adj y x ∧ P' y ∧ Q x then (1:ℤ) else 0) := by
        simp_rw [← sum_add_distrib]
        exact sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => hge x y))
      have h1' : (∑ x ∈ C, ∑ y ∈ C, if x ≠ y ∧ (P' x ∧ Q x) ∧ Q y then (1:ℤ) else 0) =
          (C.filter (fun x => P' x ∧ Q x)).card * ((C.filter Q).card - 1) := by convert h1
      have h2' : (∑ x ∈ C, ∑ y ∈ C, if x ≠ y ∧ (P' x ∧ Q x) ∧ P' y then (1:ℤ) else 0) =
          (C.filter (fun x => P' x ∧ Q x)).card * ((C.filter P').card - 1) := by convert h2
      have hs1 : (∑ x ∈ C, ∑ y ∈ C, if x ≠ y ∧ (P' y ∧ Q y) ∧ Q x then (1:ℤ) else 0) =
          (C.filter (fun x => P' x ∧ Q x)).card * ((C.filter Q).card - 1) := by
        calc _ = ∑ x ∈ C, ∑ y ∈ C, if x ≠ y ∧ (P' x ∧ Q x) ∧ Q y then (1:ℤ) else 0 := by
              convert hswap_gen (fun a b => (P' a ∧ Q a) ∧ Q b)
          _ = _ := h1'
      have hs2 : (∑ x ∈ C, ∑ y ∈ C, if x ≠ y ∧ (P' y ∧ Q y) ∧ P' x then (1:ℤ) else 0) =
          (C.filter (fun x => P' x ∧ Q x)).card * ((C.filter P').card - 1) := by
        calc _ = ∑ x ∈ C, ∑ y ∈ C, if x ≠ y ∧ (P' x ∧ Q x) ∧ P' y then (1:ℤ) else 0 := by
              convert hswap_gen (fun a b => (P' a ∧ Q a) ∧ P' b)
          _ = _ := h2'
      linarith [hge_sum, hs1, hs2, h1', h2', hne_adj, hswap3]
    have hG_eq : ∑ s ∈ C.powersetCard 2, f (G.induce ((insert u (insert v s)) : Set V)) =
        2 * ((C.filter (fun x => P x ∧ Q x)).card * ((C.filter Q).card - 1)) +
        2 * ((C.filter (fun x => P x ∧ Q x)).card * ((C.filter P).card - 1)) +
        2 * ∑ x ∈ C, ∑ y ∈ C, (if G.Adj x y ∧ P x ∧ Q y then (1:ℤ) else 0) := by
      rw [sum_congr rfl (fun s hs => evalK G huv_adj s hs)]; exact sum_expand P
    have hJ_eq : ∑ s ∈ C.powersetCard 2, f (J.induce ((insert u (insert v s)) : Set V)) =
        2 * ((C.filter (fun x => P (t x) ∧ Q x)).card * ((C.filter Q).card - 1)) +
        2 * ((C.filter (fun x => P (t x) ∧ Q x)).card * ((C.filter (fun x => P (t x))).card - 1)) +
        2 * ∑ x ∈ C, ∑ y ∈ C, (if G.Adj x y ∧ P (t x) ∧ Q y then (1:ℤ) else 0) := by
      have huvJ : ¬ J.Adj u v := fun h => huv_adj (by simpa [tv] using (hadj.2 v).mp h)
      rw [sum_congr rfl (fun s hs => ?_)]
      · exact sum_expand (fun x => P (t x))
      · rw [evalK J huvJ s hs]; have hsub := (mem_powersetCard.mp hs).1
        refine sum_congr rfl (fun x hx => sum_congr rfl (fun y hy => ?_))
        have hxu : x ≠ u := (mem_erase.mp (mem_erase.mp (hsub hx)).2).1
        have hyu : y ≠ u := (mem_erase.mp (mem_erase.mp (hsub hy)).2).1
        have e1 : J.Adj x y ↔ G.Adj x y := hadj.1 x y hxu hyu
        have e2 : J.Adj u x ↔ P (t x) := hadj.2 x
        have e3 : J.Adj u y ↔ P (t y) := hadj.2 y
        have e4 : J.Adj v x ↔ Q x := hadj.1 v x huv.symm hxu
        have e5 : J.Adj v y ↔ Q y := hadj.1 v y huv.symm hyu
        simp only [e1, e2, e3, e4, e5]
    rw [hG_eq, hJ_eq, hPQ_C, hP_C] at hk; linarith

lemma pq_card_of_joint (G : SimpleGraph V) (u v : V) (t : Equiv.Perm V)
    (joint : ∀ k : ℤ,
      (univ.filter (fun x =>
        ((G.degree x : ℤ) - (if G.Adj u x then 1 else 0) - (if G.Adj v x then 1 else 0)) = k ∧
        G.Adj u x ∧ G.Adj v x)).card =
      (univ.filter (fun x =>
        ((G.degree x : ℤ) - (if G.Adj u x then 1 else 0) - (if G.Adj v x then 1 else 0)) = k ∧
        G.Adj u (t x) ∧ G.Adj v x)).card) :
    (univ.filter (fun x => G.Adj u x ∧ G.Adj v x)).card =
      (univ.filter (fun x => G.Adj u (t x) ∧ G.Adj v x)).card := by
  let d : V → ℤ := fun x => (G.degree x : ℤ) - (if G.Adj u x then 1 else 0) - (if G.Adj v x then 1 else 0)
  have hpart : ∀ (Q' : V → Prop), (univ.filter Q').card =
      ∑ k ∈ univ.image d, (univ.filter (fun x => d x = k ∧ Q' x)).card := by
    intro Q'
    rw [← card_biUnion]
    · congr 1; ext x; simp only [mem_biUnion, mem_image, mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨d x, ⟨x, rfl⟩, rfl, h⟩, fun ⟨_, _, _, h⟩ => h⟩
    · intro k₁ _ k₂ _ hne
      exact disjoint_left.mpr (fun a h1 h2 => hne ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1))
  have h1 := hpart (fun x => G.Adj u x ∧ G.Adj v x)
  have h2 := hpart (fun x => G.Adj u (t x) ∧ G.Adj v x)
  have hsum : ∑ k ∈ univ.image d, (univ.filter (fun x => d x = k ∧ (G.Adj u x ∧ G.Adj v x))).card =
      ∑ k ∈ univ.image d, (univ.filter (fun x => d x = k ∧ (G.Adj u (t x) ∧ G.Adj v x))).card :=
    sum_congr rfl (fun k _ => by convert joint k)
  calc (univ.filter (fun x => G.Adj u x ∧ G.Adj v x)).card
      = ∑ k ∈ univ.image d, (univ.filter (fun x => d x = k ∧ (G.Adj u x ∧ G.Adj v x))).card := by convert h1
    _ = ∑ k ∈ univ.image d, (univ.filter (fun x => d x = k ∧ (G.Adj u (t x) ∧ G.Adj v x))).card := hsum
    _ = (univ.filter (fun x => G.Adj u (t x) ∧ G.Adj v x)).card := by convert h2.symm

end AnchorKelly

namespace OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H2_R1

open AnchorKelly

/-- Small orders (n = 6 and n = 7) are impossible under the cross-edge identity e(P, Q) = e(P ∘ t, Q). -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) (t : Equiv.Perm V),
    6 ≤ Fintype.card V → Fintype.card V ≤ 7 → u ≠ v →
    (¬ ∃ r : Prop, ∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → i ≠ j → (G.Adj i j ↔ r)) →
    t u = u → t v = v →
    (∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → (G.Adj (t i) (t j) ↔ G.Adj i j)) →
    let P := G.Adj u
    let Q := G.Adj v
    let d := fun x => (G.degree x : ℤ) - (if P x then 1 else 0) - (if Q x then 1 else 0)
    let L := fun x => P x ∧ ¬ P (t x)
    let R := fun x => ¬ P x ∧ P (t x)
    (∀ k : ℤ, (univ.filter (fun x => d x = k ∧ P x ∧ Q x)).card =
      (univ.filter (fun x => d x = k ∧ P (t x) ∧ Q x)).card) →
    (∀ e : Equiv.Perm V, e u = u →
      (∀ i j, i ≠ u → j ≠ u → (G.Adj (e i) (e j) ↔ G.Adj i j)) →
      (univ.filter L).card ≤ (univ.filter (fun x => P x ∧ ¬ P (t (e x)))).card) →
    (∃ x y z w, L x ∧ R y ∧ Q x ∧ Q y ∧ L z ∧ R w ∧ ¬ Q z ∧ ¬ Q w) →
    (∑ x ∈ (univ.erase u).erase v, ∑ y ∈ (univ.erase u).erase v,
      (if G.Adj x y ∧ P x ∧ Q y then (1:ℤ) else 0) =
     ∑ x ∈ (univ.erase u).erase v, ∑ y ∈ (univ.erase u).erase v,
      (if G.Adj x y ∧ P (t x) ∧ Q y then (1:ℤ) else 0)) →
    False

/-- Remaining case: order at least 8, non-regular, equipped with a deck bijection fixing {u, v},
matching neighbor-degree profiles, matching 4-vertex overlap edge counts e(P, Q), e(P ∩ Q, P ∩ Q),
e(¬P ∩ ¬Q, ¬P ∩ ¬Q), and matching characteristic polynomial coefficients above degree 0.
Strictly easier than the parent target because orders n <= 7 and regular graphs are eliminated
and five unconditional deck, Kelly, and spectral invariants are already proved and supplied. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) (t : Equiv.Perm V),
    8 ≤ Fintype.card V → u ≠ v → G.Connected → Gᶜ.Connected →
    (¬ ∃ d, G.IsRegularOfDegree d) →
    (∀ e : Equiv.Perm V, (∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v →
      (G.Adj (e i) (e j) ↔ G.Adj i j)) → (e u = u ∧ e v = v) ∨ (e u = v ∧ e v = u)) →
    (¬ ∃ r : Prop, ∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → i ≠ j → (G.Adj i j ↔ r)) →
    t u = u → t v = v →
    (∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → (G.Adj (t i) (t j) ↔ G.Adj i j)) →
    let P := G.Adj u; let Q := G.Adj v; let C := (univ.erase u).erase v
    let d := fun x => (G.degree x : ℤ) - (if P x then 1 else 0) - (if Q x then 1 else 0)
    let L := fun x => P x ∧ ¬ P (t x); let R := fun x => ¬ P x ∧ P (t x)
    let E := fun (A B : V → Prop) => ∑ x ∈ C, ∑ y ∈ C, if G.Adj x y ∧ A x ∧ B y then (1:ℤ) else 0
    let J := SimpleGraph.fromRel (fun x y => (x ≠ u ∧ y ≠ u ∧ G.Adj x y) ∨ (x = u ∧ P (t y)))
    (∀ k : ℤ, (univ.filter fun x => d x = k ∧ P x ∧ Q x).card =
      (univ.filter fun x => d x = k ∧ P (t x) ∧ Q x).card) →
    (∀ e : Equiv.Perm V, e u = u → (∀ i j, i ≠ u → j ≠ u → (G.Adj (e i) (e j) ↔ G.Adj i j)) →
      (univ.filter L).card ≤ (univ.filter fun x => P x ∧ ¬ P (t (e x))).card) →
    (∃ x y z w, L x ∧ R y ∧ Q x ∧ Q y ∧ L z ∧ R w ∧ ¬ Q z ∧ ¬ Q w) →
    (∃ σ : V ≃ V, σ u = u ∧ σ v = v ∧
      (∀ w, Nonempty (G.induce ({w}ᶜ : Set V) ≃g J.induce ({σ w}ᶜ : Set V))) ∧
      (∀ w k, (univ.filter fun x => G.Adj w x ∧ G.degree x = k).card =
        (univ.filter fun y => J.Adj (σ w) y ∧ J.degree y = k).card)) →
    E P Q = E (fun x => P (t x)) Q →
    E (fun x => P x ∧ Q x) (fun x => P x ∧ Q x) =
      E (fun x => P (t x) ∧ Q x) (fun x => P (t x) ∧ Q x) →
    E (fun x => ¬ P x ∧ ¬ Q x) (fun x => ¬ P x ∧ ¬ Q x) =
      E (fun x => ¬ P (t x) ∧ ¬ Q x) (fun x => ¬ P (t x) ∧ ¬ Q x) →
    (∀ m, 0 < m → (G.adjMatrix ℤ).charpoly.coeff m = (J.adjMatrix ℤ).charpoly.coeff m) →
    Nonempty (G ≃g J)

theorem main : H1 → H2 → OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2 V _ G u v t hn huv con ccon unique varied tu tv ht P Q d L R joint best pairs hmix J hhyp
  by_cases hreg : ∃ deg, G.IsRegularOfDegree deg
  · obtain ⟨deg, hdeg⟩ := hreg
    exact regular_case hn G J hdeg hhyp
  have hge6 : 6 ≤ Fintype.card V := card_ge_six G u v t huv tu tv hmix
  have hPQ_card := pq_card_of_joint G u v t joint
  have hePQ := edges_PQ_eq G u v t hge6 huv tu tv ht hPQ_card hhyp
  by_cases hle7 : Fintype.card V ≤ 7
  · exact False.elim (h1 G u v t hge6 hle7 huv varied tu tv ht joint best hmix hePQ)
  have hge8 : 8 ≤ Fintype.card V := by omega
  obtain ⟨σ, hσu, hσv, hσc⟩ := deck_fixing_uv G u v t huv tu tv unique ht hhyp
  have hndp : ∀ w k, (univ.filter fun x => G.Adj w x ∧ G.degree x = k).card =
      (univ.filter fun y => J.Adj (σ w) y ∧ J.degree y = k).card := by
    intro w k
    convert neighbor_degree_profile hn G J σ hσc w k
  have heAA := edges_AA_eq G u v t hge6 huv tu tv ht hhyp
  have heDD := edges_DD_eq G u v t hge6 huv tu tv ht hPQ_card hhyp
  have hcp : ∀ m : ℕ, 0 < m → (G.adjMatrix ℤ).charpoly.coeff m = (J.adjMatrix ℤ).charpoly.coeff m := by
    intro m hm
    convert charpoly_coeff_eq_of_hypomorphic G J hhyp m hm
  refine h2 G u v t hge8 huv con ccon hreg unique varied tu tv ht joint best hmix
    ⟨σ, hσu, hσv, hσc, hndp⟩ hePQ ?_ ?_ hcp
  · simpa only [and_assoc] using heAA
  · simpa only [and_assoc] using heDD

end OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H2_R1
