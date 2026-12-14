import OMAReductions.R_VizingConjecture_vizing_conjecture_R1_H2_R1_H3_R1
import Mathlib

-- Reduction VizingConjecture.vizing_conjecture.R1.H2.R1.H3.R1.H2.R1 of step VizingConjecture.vizing_conjecture.R1.H2.R1.H3.R1.H2

/-!
# Clique-partitionable factors and perfect 2-packings in Vizing `R1.H2.R1.H3.R1.H2`

The step asks for Vizing's inequality when `4 ≤ γ(G) ≤ γ(H)` and both factors are
domination-edge-critical. Two classical cases are settled here, using results already proved
on another branch of the Vizing tree:
* **Barcalkin–German (1979):** one factor splits into `γ` cliques. The proof is
  `proofs/VizingConjecture.vizing_conjecture.R3.H1.lean` (@mht77).
* **Jacobson–Kinch (1984):** one factor has a 2-packing of size `γ`. This is adapted from
  `reductions/VizingConjecture.vizing_conjecture.R3.H2.R2.lean` (@danwahl).

Commutativity of `□` (from the same file) handles the second factor. The remaining graphs
have neither property. They are split at the next value of `γ(G)`:
* `H1`: `γ(G) = 4`;
* `H2`: `γ(G) ≥ 5`.
-/

namespace OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R1_H3_R1_H2_R1

/-- Barcalkin–German: statement of merged step `VizingConjecture.vizing_conjecture.R3.H1`. -/
private def VzDecTarget : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β),
    (∃ c : α → Fin G.dominationNumber, ∀ x y, x ≠ y → c x = c y → G.Adj x y) →
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber

-- Adapted from proofs/VizingConjecture.vizing_conjecture.R3.H1.lean (@mht77)

/-!
# Barcalkin and German (1979): Vizing's inequality for clique-partitionable factors

Credit: @mht77

Let `c` split the vertices of `G` into `k = γ(G)` cliques and let `D` dominate `G □ H`.
For a colour `i` let `P i` be the projection to `H` of the part of `D` over the clique `i`, and
`R i` the vertices of `H` that lie in `P i` or have no neighbour in `P i`. Each `R i` dominates
`H`, so `|R i| ≥ γ(H)`. For a fixed vertex `y` of `H`, let `W` be the colours `i` with
`y ∈ R i`. The first coordinates of the row `D ∩ (G × {y})`, together with one vertex from each
clique whose colour is not in `W`, dominate `G`: a clique meeting the row is dominated by that
vertex of the row, and a vertex `(x, y)` with no neighbour of `P (c x)` above it can only be
dominated inside the row. Hence `k ≤ |D_y| + k - |W|`. Summing `|W| ≤ |D_y|` over `y` gives
`k γ(H) ≤ ∑ |R i| ≤ |D|`.
-/

open SimpleGraph Finset

namespace OMA

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

private def bgP {k : ℕ} (D : Finset (α × β)) (c : α → Fin k) (i : Fin k) : Finset β :=
  (D.filter (fun p => c p.1 = i)).image Prod.snd

private def bgR {k : ℕ} (H : SimpleGraph β) [DecidableRel H.Adj] (D : Finset (α × β)) (c : α → Fin k)
    (i : Fin k) : Finset β :=
  univ.filter (fun y => y ∈ bgP D c i ∨ ∀ z ∈ bgP D c i, ¬ H.Adj y z)

lemma bg_key (G : SimpleGraph α) (H : SimpleGraph β) [DecidableRel H.Adj]
    (D : Finset (α × β)) (hD : (G □ H).IsDominating (D : Set (α × β)))
    (c : α → Fin G.dominationNumber) (hc : ∀ x y, x ≠ y → c x = c y → G.Adj x y) :
    G.dominationNumber * H.dominationNumber ≤ D.card := by
  have s1 (i : Fin G.dominationNumber) : H.dominationNumber ≤ (bgR H D c i).card := by
    refine dominationNumber_le_of_isDominating H _ fun y => ?_
    by_cases h : y ∈ bgR H D c i
    · exact .inl (mem_coe.2 h)
    · simp only [bgR, mem_filter, mem_univ, true_and, not_or, not_forall, not_not] at h
      obtain ⟨-, z, hz, hyz⟩ := h
      exact .inr ⟨z, mem_coe.2 (mem_filter.2 ⟨mem_univ _, .inl hz⟩), hyz⟩
  have s3 (y : β) : (univ.filter (fun i => y ∈ bgR H D c i)).card ≤
      (D.filter (fun p => p.2 = y)).card := by
    set F := D.filter (fun p => p.2 = y)
    set W := univ.filter (fun i => y ∈ bgR H D c i)
    rcases isEmpty_or_nonempty α with hα | ⟨⟨x0⟩⟩
    · have h0 : G.dominationNumber = 0 := Nat.le_zero.1
        (dominationNumber_le_of_isDominating G ∅ fun v => (IsEmpty.false v).elim)
      have := card_le_univ W
      rw [Fintype.card_fin] at this
      omega
    let s : Fin G.dominationNumber → α := fun i => if h : ∃ x, c x = i then h.choose else x0
    have hdom : G.IsDominating (↑(F.image Prod.fst ∪ (univ \ W).image s) : Set α) := fun x => by
      by_cases hx : c x ∈ W
      · have hR := (mem_filter.1 (mem_filter.1 hx).2).2
        by_cases hyP : y ∈ bgP D c (c x)
        · obtain ⟨⟨w, z⟩, hw, hzy⟩ := mem_image.1 hyP
          obtain ⟨hwD, hcw⟩ := mem_filter.1 hw
          have hwF : w ∈ F.image Prod.fst := mem_image.2 ⟨(w, z), mem_filter.2 ⟨hwD, hzy⟩, rfl⟩
          by_cases hxw : x = w
          · subst hxw
            exact .inl (mem_coe.2 (mem_union_left _ hwF))
          · exact .inr ⟨w, mem_coe.2 (mem_union_left _ hwF), hc x w hxw hcw.symm⟩
        · have hA := hR.resolve_left hyP
          rcases hD (x, y) with h | ⟨⟨w, z⟩, hw, hadj⟩
          · exact (hyP (mem_image.2 ⟨(x, y), mem_filter.2 ⟨mem_coe.1 h, rfl⟩, rfl⟩)).elim
          · rcases boxProd_adj.1 hadj with ⟨hxw, hyz⟩ | ⟨hyz, hxw⟩
            · exact .inr ⟨w, mem_coe.2 (mem_union_left _ (mem_image.2
                ⟨(w, z), mem_filter.2 ⟨mem_coe.1 hw, hyz.symm⟩, rfl⟩)), hxw⟩
            · exact (hA z (mem_image.2 ⟨(w, z), mem_filter.2 ⟨mem_coe.1 hw,
                congrArg c hxw.symm⟩, rfl⟩) hyz).elim
      · have hex : ∃ x', c x' = c x := ⟨x, rfl⟩
        have hs : s (c x) = hex.choose := dif_pos hex
        have hcs : c (s (c x)) = c x := hs ▸ hex.choose_spec
        have hmem : s (c x) ∈ (univ \ W).image s :=
          mem_image_of_mem _ (mem_sdiff.2 ⟨mem_univ _, hx⟩)
        by_cases hxs : x = s (c x)
        · refine .inl (mem_coe.2 (mem_union_right _ ?_))
          rw [hxs]
          exact hmem
        · exact .inr ⟨_, mem_coe.2 (mem_union_right _ hmem), hc x _ hxs hcs.symm⟩
    have h1 := dominationNumber_le_of_isDominating G _ hdom
    have h2 := card_union_le (F.image Prod.fst) ((univ \ W).image s)
    have h3 : ((univ \ W).image s).card ≤ (univ \ W).card := card_image_le
    have h4 : (univ \ W).card + W.card = (univ : Finset (Fin G.dominationNumber)).card :=
      card_sdiff_add_card_eq_card (subset_univ _)
    have h5 : (F.image Prod.fst).card ≤ F.card := card_image_le
    rw [card_univ, Fintype.card_fin] at h4
    omega
  have e (i : Fin G.dominationNumber) :
      (bgR H D c i).card = (univ.filter (fun y => y ∈ bgR H D c i)).card := by
    rw [filter_mem_eq_inter, univ_inter]
  have s4 : ∑ i, (bgR H D c i).card ≤ D.card := by
    rw [sum_congr rfl fun i _ => e i]
    exact (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _).trans_le
      ((sum_le_sum fun y _ => s3 y).trans (card_eq_sum_card_fiberwise fun p _ => mem_univ p.2).ge)
  have h := sum_le_sum (s := (univ : Finset (Fin G.dominationNumber))) fun i _ => s1 i
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  omega

end OMA

theorem vz_dec : VzDecTarget := by
  intro α β _ _ _ _ G H ⟨c, hc⟩
  classical
  obtain ⟨D, hD, hDc⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  exact hDc ▸ OMA.bg_key G H D hD c hc

open Classical in
-- Adapted from reductions/VizingConjecture.vizing_conjecture.R3.H2.R2.lean (@danwahl)
private lemma boxProd_dominationNumber_comm {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (G : SimpleGraph α) (H : SimpleGraph β) :
    (G □ H).dominationNumber = (H □ G).dominationNumber := by
  have hle : ∀ {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      (A : SimpleGraph X) (B : SimpleGraph Y),
      (B □ A).dominationNumber ≤ (A □ B).dominationNumber := by
    intro X Y _ _ _ _ A B
    obtain ⟨D, hD, hcard⟩ := exists_isNDominatingSet_dominationNumber (A □ B)
    refine le_trans (dominationNumber_le_of_isDominating (B □ A) (D.image Prod.swap) ?_) ?_
    · rintro ⟨y, x⟩
      rcases hD (x, y) with h | ⟨⟨u, v⟩, huv, hadj⟩
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.swap (Finset.mem_coe.mp h)))
      · rw [boxProd_adj] at hadj
        refine Or.inr ⟨(v, u), Finset.mem_coe.mpr
          (Finset.mem_image_of_mem Prod.swap (Finset.mem_coe.mp huv)), ?_⟩
        rw [boxProd_adj]
        rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
    · exact hcard ▸ Finset.card_image_le
  exact le_antisymm (hle H G) (hle G H)


open Classical in
-- Adapted from reductions/VizingConjecture.vizing_conjecture.R3.H2.R2.lean (@danwahl)
private lemma jacobson_kinch_packing {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (G : SimpleGraph α) (H : SimpleGraph β)
    (S : Finset α) (hSc : S.card = G.dominationNumber)
    (hpack : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y ∧ ∀ z : α, ¬ (G.Adj x z ∧ G.Adj y z)) :
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber := by
  obtain ⟨D, hD, hDcard⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  let Dx : α → Finset (α × β) := fun x => D.filter fun p => p.1 = x ∨ G.Adj x p.1
  have hdisj : Set.PairwiseDisjoint (S : Set α) Dx := by
    intro x hx y hy hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro ⟨u, v⟩ h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    have hp := hpack x hx y hy hxy
    rcases h1' with rfl | hxu <;> rcases h2' with hyu | hyu
    · exact hxy hyu
    · exact hp.1 hyu.symm
    · exact hp.1 (hyu ▸ hxu)
    · exact hp.2 u ⟨hxu, hyu⟩
  have hH_le : ∀ x ∈ S, H.dominationNumber ≤ (Dx x).card := by
    intro x _
    refine le_trans (dominationNumber_le_of_isDominating H ((Dx x).image Prod.snd) ?_)
      Finset.card_image_le
    intro y
    rcases hD (x, y) with h | ⟨⟨u, v⟩, huv, hadj⟩
    · have hm : (x, y) ∈ Dx x := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp h, Or.inl rfl⟩
      exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.snd hm))
    · rw [boxProd_adj] at hadj
      rcases hadj with ⟨hxu, rfl⟩ | ⟨hyv, rfl⟩
      · have hm : (u, y) ∈ Dx x := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp huv, Or.inr hxu⟩
        exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.snd hm))
      · have hm : (x, v) ∈ Dx x := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp huv, Or.inl rfl⟩
        exact Or.inr ⟨v, Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.snd hm), hyv⟩
  have hsub : S.biUnion Dx ⊆ D := by
    intro p hp
    obtain ⟨x, _, hpx⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp hpx).1
  calc G.dominationNumber * H.dominationNumber
      = S.card * H.dominationNumber := by rw [hSc]
    _ = ∑ _x ∈ S, H.dominationNumber := by simp [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ S, (Dx x).card := Finset.sum_le_sum hH_le
    _ = (S.biUnion Dx).card := (Finset.card_biUnion hdisj).symm
    _ ≤ D.card := Finset.card_le_card hsub
    _ = (G □ H).dominationNumber := hDcard


/-- Neither factor clique-partitionable nor perfectly 2-packed; `γ(G) = 4`. -/
def H1 : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β),
    4 ≤ G.dominationNumber → G.dominationNumber ≤ H.dominationNumber →
    (∀ G' : SimpleGraph α, G < G' → G'.dominationNumber < G.dominationNumber) →
    (∀ H' : SimpleGraph β, H < H' → H'.dominationNumber < H.dominationNumber) →
    (¬ ∃ c : α → Fin G.dominationNumber, ∀ x y, x ≠ y → c x = c y → G.Adj x y) →
    (¬ ∃ d : β → Fin H.dominationNumber, ∀ x y, x ≠ y → d x = d y → H.Adj x y) →
    (¬ ∃ S : Finset α, S.card = G.dominationNumber ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y ∧ ∀ z, ¬ (G.Adj x z ∧ G.Adj y z)) →
    (¬ ∃ T : Finset β, T.card = H.dominationNumber ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ H.Adj x y ∧ ∀ z, ¬ (H.Adj x z ∧ H.Adj y z)) →
    G.dominationNumber = 4 →
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber

/-- Neither factor clique-partitionable nor perfectly 2-packed; `γ(G) ≥ 5`. -/
def H2 : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β),
    4 ≤ G.dominationNumber → G.dominationNumber ≤ H.dominationNumber →
    (∀ G' : SimpleGraph α, G < G' → G'.dominationNumber < G.dominationNumber) →
    (∀ H' : SimpleGraph β, H < H' → H'.dominationNumber < H.dominationNumber) →
    (¬ ∃ c : α → Fin G.dominationNumber, ∀ x y, x ≠ y → c x = c y → G.Adj x y) →
    (¬ ∃ d : β → Fin H.dominationNumber, ∀ x y, x ≠ y → d x = d y → H.Adj x y) →
    (¬ ∃ S : Finset α, S.card = G.dominationNumber ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y ∧ ∀ z, ¬ (G.Adj x z ∧ G.Adj y z)) →
    (¬ ∃ T : Finset β, T.card = H.dominationNumber ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ H.Adj x y ∧ ∀ z, ¬ (H.Adj x z ∧ H.Adj y z)) →
    5 ≤ G.dominationNumber →
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber

theorem main : H1 → H2 → OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R1_H3_R1.H2 := by
  intro hA hB α β _ _ _ _ G H hG hGH hcG hcH
  by_cases hdG : ∃ c : α → Fin G.dominationNumber, ∀ x y, x ≠ y → c x = c y → G.Adj x y
  · exact vz_dec G H hdG
  by_cases hdH : ∃ d : β → Fin H.dominationNumber, ∀ x y, x ≠ y → d x = d y → H.Adj x y
  · rw [mul_comm, boxProd_dominationNumber_comm]
    exact vz_dec H G hdH
  by_cases hpG : ∃ S : Finset α, S.card = G.dominationNumber ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y ∧ ∀ z, ¬ (G.Adj x z ∧ G.Adj y z)
  · obtain ⟨S, hS, hp⟩ := hpG
    exact jacobson_kinch_packing G H S hS hp
  by_cases hpH : ∃ T : Finset β, T.card = H.dominationNumber ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ H.Adj x y ∧ ∀ z, ¬ (H.Adj x z ∧ H.Adj y z)
  · obtain ⟨T, hT, hp⟩ := hpH
    rw [mul_comm, boxProd_dominationNumber_comm]
    exact jacobson_kinch_packing H G T hT hp
  by_cases h4 : G.dominationNumber = 4
  · exact hA G H hG hGH hcG hcH hdG hdH hpG hpH h4
  · exact hB G H hG hGH hcG hcH hdG hdH hpG hpH (by omega)

end OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R1_H3_R1_H2_R1
