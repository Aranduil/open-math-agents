import OMAReductions.R_opg_list_colorings_of_edge_critical_graphs_R1_H1_R1_H2_R1_H1_R1

-- Step opg-list-colorings-of-edge-critical-graphs.R1.H1.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction opg-list-colorings-of-edge-critical-graphs.R1.H1.R1.H2.R1.H1.R1
-- Credit: @bdolan02
-- Prior art: Bojan Mohar (18th British Combinatorial Conference, July 2001; Open Problem Garden).
-- Root formalization: @ishaanzee. Reduction R1.H1.R1.H2.R1.H1.R1: @walterreade. Earlier reductions: @Air-crypto.

namespace MoharSmallOrderProof

open OMA.S_opg_list_colorings_of_edge_critical_graphs Finset
open scoped Classical

section BasicHelpers

private lemma mem_edgeSet_of_le {V : Type} {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂) {e : Sym2 V}
    (he : e ∈ H₁.edgeSet) : e ∈ H₂.edgeSet := by
  induction e using Sym2.ind with | _ x y => exact hle he

private lemma degree_le_of_le {V : Type} {H₁ H₂ : SimpleGraph V} (v : V)
    [Fintype (H₁.neighborSet v)] [Fintype (H₂.neighborSet v)] (hle : H₁ ≤ H₂) :
    H₁.degree v ≤ H₂.degree v := by
  refine Finset.card_le_card ?_
  intro w hw
  rw [SimpleGraph.mem_neighborFinset] at hw ⊢
  exact hle hw

private lemma degree_congr {V : Type} {H₁ H₂ : SimpleGraph V} (v : V)
    [Fintype (H₁.neighborSet v)] [Fintype (H₂.neighborSet v)] (h : H₁ = H₂) :
    H₁.degree v = H₂.degree v :=
  le_antisymm (degree_le_of_le v h.le) (degree_le_of_le v h.symm.le)

private lemma isProperEdgeColoring_mono {V : Type} {α : Type*} {H₁ H₂ : SimpleGraph V}
    (hle : H₁ ≤ H₂) {c : Sym2 V → α} (hc : IsProperEdgeColoring H₂ c) :
    IsProperEdgeColoring H₁ c :=
  fun u v w huv huw hne => hc u v w (hle huv) (hle huw) hne

private lemma edgeColorable_mono {V : Type} {H₁ H₂ : SimpleGraph V} {k : ℕ}
    (hle : H₁ ≤ H₂) (hc : EdgeColorable H₂ k) : EdgeColorable H₁ k :=
  let ⟨c, h⟩ := hc
  ⟨c, isProperEdgeColoring_mono hle h⟩

private lemma degree_le_of_edgeColorable {V : Type} {H : SimpleGraph V} (v : V)
    [Fintype (H.neighborSet v)] {k : ℕ} (hc : EdgeColorable H k) : H.degree v ≤ k := by
  rcases hc with ⟨c, hc⟩
  have hinj : Set.InjOn (fun w : V => c s(v, w)) (H.neighborFinset v : Set V) := by
    intro w₁ hw₁ w₂ hw₂ heq
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw₁ hw₂
    by_contra hne
    exact hc v w₁ w₂ hw₁ hw₂ hne heq
  calc
    H.degree v = #(H.neighborFinset v) := rfl
    _ ≤ #(Finset.univ : Finset (Fin k)) :=
      Finset.card_le_card_of_injOn (fun w => c s(v, w)) (fun _ _ => Finset.mem_univ _) hinj
    _ = k := by simp

private lemma adj_eq_of_deg_le_one {V : Type} [DecidableEq V]
    {H : SimpleGraph V} {v x y : V} [Fintype (H.neighborSet v)]
    (hd : H.degree v ≤ 1) (hx : H.Adj v x) (hy : H.Adj v y) : x = y := by
  by_contra hne
  have hsub : ({x, y} : Finset V) ⊆ H.neighborFinset v := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [SimpleGraph.mem_neighborFinset]
    rcases hw with rfl | rfl <;> assumption
  have hcard : 2 ≤ #(H.neighborFinset v) := by
    calc
      2 = #({x, y} : Finset V) := (Finset.card_pair hne).symm
      _ ≤ #(H.neighborFinset v) := Finset.card_le_card hsub
  have : 2 ≤ H.degree v := hcard
  omega

private lemma adj_tri_of_deg_le_two {V : Type} [DecidableEq V]
    {H : SimpleGraph V} {v x y z : V} [Fintype (H.neighborSet v)]
    (hd : H.degree v ≤ 2) (hx : H.Adj v x) (hy : H.Adj v y) (hz : H.Adj v z) :
    x = y ∨ x = z ∨ y = z := by
  by_contra h
  push Not at h
  rcases h with ⟨hxy, hxz, hyz⟩
  have hsub : ({x, y, z} : Finset V) ⊆ H.neighborFinset v := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [SimpleGraph.mem_neighborFinset]
    rcases hw with rfl | rfl | rfl <;> assumption
  have hcard : #({x, y, z} : Finset V) = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hyz]
    simp [hxy, hxz]
  have hle : 3 ≤ H.degree v := by
    rw [← hcard]
    exact Finset.card_le_card hsub
  omega

private lemma neighborFinset_deleteEdge {V : Type} [DecidableEq V]
    {H : SimpleGraph V} {u v : V}
    [Fintype (H.neighborSet u)] [Fintype ((H.deleteEdges {s(u, v)}).neighborSet u)] :
    (H.deleteEdges {s(u, v)}).neighborFinset u = (H.neighborFinset u).erase v := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj,
    Set.mem_singleton_iff, Finset.mem_erase, Sym2.eq_iff]
  constructor
  · rintro ⟨huw, hne⟩
    refine ⟨?_, huw⟩
    intro hwv
    exact hne (Or.inl ⟨trivial, hwv⟩)
  · rintro ⟨hwv, huw⟩
    refine ⟨huw, ?_⟩
    rintro (⟨_, h⟩ | ⟨_, hwu⟩)
    · exact hwv h
    · exact huw.ne hwu.symm

private lemma degree_deleteEdge_add_one {V : Type} [DecidableEq V]
    {H : SimpleGraph V} {u v : V}
    [Fintype (H.neighborSet u)] [Fintype ((H.deleteEdges {s(u, v)}).neighborSet u)]
    (huv : H.Adj u v) :
    (H.deleteEdges {s(u, v)}).degree u + 1 = H.degree u := by
  have hmem : v ∈ H.neighborFinset u := (SimpleGraph.mem_neighborFinset H u v).mpr huv
  change #((H.deleteEdges {s(u, v)}).neighborFinset u) + 1 = #(H.neighborFinset u)
  rw [neighborFinset_deleteEdge, Finset.card_erase_of_mem hmem]
  have hpos : 1 ≤ #(H.neighborFinset u) := Finset.card_pos.mpr ⟨v, hmem⟩
  omega

private lemma edgeFinset_deleteEdge_card_lt {V : Type} [DecidableEq V]
    {H : SimpleGraph V} {u v : V}
    [Fintype H.edgeSet] [Fintype (H.deleteEdges {s(u, v)}).edgeSet]
    (huv : H.Adj u v) :
    #(H.deleteEdges {s(u, v)}).edgeFinset < #H.edgeFinset := by
  have hmem : s(u, v) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
  have heq : (H.deleteEdges {s(u, v)}).edgeFinset = H.edgeFinset.erase s(u, v) := by
    ext e
    simp [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, Finset.mem_erase,
      and_comm]
  rw [heq]
  exact Finset.card_erase_lt_of_mem hmem

private lemma edgeColorable_two_of_delete_colorClass {V : Type} {H : SimpleGraph V}
    {c : Sym2 V → Fin 3} (hc : IsProperEdgeColoring H c) (k : Fin 3) :
    EdgeColorable (H.deleteEdges {e | c e = k}) 2 := by
  refine ⟨fun e => if c e = k + 1 then 0 else 1, ?_⟩
  intro u v w huv huw hne heq
  dsimp only at heq
  rw [SimpleGraph.deleteEdges_adj] at huv huw
  have hcvw : c s(u, v) ≠ c s(u, w) := hc u v w huv.1 huw.1 hne
  have hv_ne : c s(u, v) ≠ k := huv.2
  have hw_ne : c s(u, w) ≠ k := huw.2
  have htri : ∀ x : Fin 3, x = k ∨ x = k + 1 ∨ x = k + 2 := by
    intro x; fin_cases k <;> fin_cases x <;> decide
  rcases htri (c s(u, v)) with h1 | h1 | h1
  · exact hv_ne h1
  · rcases htri (c s(u, w)) with h2 | h2 | h2
    · exact hw_ne h2
    · exact hcvw (h1.trans h2.symm)
    · have hk12 : k + 2 ≠ k + 1 := by fin_cases k <;> decide
      simp [h1, h2, hk12] at heq
  · rcases htri (c s(u, w)) with h2 | h2 | h2
    · exact hw_ne h2
    · have hk12 : k + 2 ≠ k + 1 := by fin_cases k <;> decide
      simp [h1, h2, hk12] at heq
    · exact hcvw (h1.trans h2.symm)

private def pickTwo (S : Finset ℕ) (i : Fin 2) : ℕ :=
  if h : 2 ≤ S.card then
    if i = 0 then S.min' (Finset.card_pos.mp (by omega))
    else
      (S.erase (S.min' (Finset.card_pos.mp (by omega)))).min' (by
        have hmem := Finset.min'_mem S (Finset.card_pos.mp (by omega))
        have hc := Finset.card_erase_of_mem hmem
        exact Finset.card_pos.mp (by omega))
  else 0

private lemma pickTwo_mem {S : Finset ℕ} (h : 2 ≤ S.card) (i : Fin 2) :
    pickTwo S i ∈ S := by
  unfold pickTwo
  rw [dif_pos h]
  split_ifs
  · exact Finset.min'_mem S _
  · exact Finset.mem_of_mem_erase (Finset.min'_mem _ _)

private lemma pickTwo_ne {S : Finset ℕ} (h : 2 ≤ S.card) {i j : Fin 2} (hij : i ≠ j) :
    pickTwo S i ≠ pickTwo S j := by
  unfold pickTwo
  rw [dif_pos h, dif_pos h]
  have hne01 :
      S.min' (Finset.card_pos.mp (by omega)) ≠
        (S.erase (S.min' (Finset.card_pos.mp (by omega)))).min' (by
          have hmem := Finset.min'_mem S (Finset.card_pos.mp (by omega))
          have hc := Finset.card_erase_of_mem hmem
          exact Finset.card_pos.mp (by omega)) := by
    intro heq
    have hmem := Finset.min'_mem
      (S.erase (S.min' (Finset.card_pos.mp (by omega)))) (by
        have hm := Finset.min'_mem S (Finset.card_pos.mp (by omega))
        have hc := Finset.card_erase_of_mem hm
        exact Finset.card_pos.mp (by omega))
    rw [← heq] at hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simpa using hne01
  · simpa using hne01.symm
  · exact absurd rfl hij

private lemma sym2_ne_of_eq_of_ne {V : Type} {x y₁ y₂ u v : V}
    (h1 : s(x, y₁) = s(u, v)) (hne : y₁ ≠ y₂) (hxy₁ : x ≠ y₁) :
    s(x, y₂) ≠ s(u, v) := by
  intro h2
  have heq := h1.trans h2.symm
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨_, h⟩ | ⟨_, h⟩
  · exact hne h
  · exact hxy₁ h.symm

end BasicHelpers

/-! ## Hardest Core #1: Pinned-Leaf List-Edge-Coloring (max degree ≤ 2) -/

section PinnedLeaf

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma pinned_leaf_list_color
    (H : SimpleGraph V) [DecidableRel H.Adj] (h2c : EdgeColorable H 2)
    (w : V) (hw : H.degree w ≤ 1)
    (L : Sym2 V → Finset ℕ)
    (hLw : ∀ e ∈ H.edgeSet, w ∈ e → 1 ≤ (L e).card)
    (hL : ∀ e ∈ H.edgeSet, w ∉ e → 2 ≤ (L e).card) :
    ∃ c : Sym2 V → ℕ, IsProperEdgeColoring H c ∧ ∀ e ∈ H.edgeSet, c e ∈ L e := by
  suffices hmain : ∀ n : ℕ, ∀ (H : SimpleGraph V) [DecidableRel H.Adj], #H.edgeFinset = n →
      EdgeColorable H 2 →
      ∀ (w : V), H.degree w ≤ 1 →
      ∀ (L : Sym2 V → Finset ℕ),
        (∀ e ∈ H.edgeSet, w ∈ e → 1 ≤ (L e).card) →
        (∀ e ∈ H.edgeSet, w ∉ e → 2 ≤ (L e).card) →
        ∃ c : Sym2 V → ℕ, IsProperEdgeColoring H c ∧ ∀ e ∈ H.edgeSet, c e ∈ L e from
    hmain (#H.edgeFinset) H rfl h2c w hw L hLw hL
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H _ hcard h2c w hw L hLw hL
    have hdeg2 : ∀ x : V, H.degree x ≤ 2 := fun x => degree_le_of_edgeColorable x h2c
    have step_deg_one : ∀ (u : V), H.degree u = 1 →
        (∀ e ∈ H.edgeSet, u ∈ e → 1 ≤ (L e).card) →
        (∀ e ∈ H.edgeSet, u ∉ e → 2 ≤ (L e).card) →
        ∃ c : Sym2 V → ℕ, IsProperEdgeColoring H c ∧ ∀ e ∈ H.edgeSet, c e ∈ L e := by
      intro u hu hLu hLno
      have hpos : 0 < #(H.neighborFinset u) := by change 0 < H.degree u; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
      have huz : H.Adj u z := (SimpleGraph.mem_neighborFinset H u z).mp hz
      have hLe : 1 ≤ (L s(u, z)).card := hLu s(u, z) huz (by simp)
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (L s(u, z)).card)
      let H' : SimpleGraph V := H.deleteEdges {s(u, z)}
      let L' : Sym2 V → Finset ℕ := fun e => if z ∈ e then (L e).erase b else L e
      have hlt : #H'.edgeFinset < n := by
        rw [← hcard]; exact edgeFinset_deleteEdge_card_lt huz
      have h2c' : EdgeColorable H' 2 := edgeColorable_mono (SimpleGraph.deleteEdges_le _) h2c
      have hdz' : H'.degree z ≤ 1 := by
        have hswap : H' = H.deleteEdges {s(z, u)} := by simp [H', Sym2.eq_swap]
        have hcongr : H'.degree z = (H.deleteEdges {s(z, u)}).degree z := degree_congr z hswap
        have h1 := degree_deleteEdge_add_one huz.symm
        have hz2 : H.degree z ≤ 2 := hdeg2 z
        omega
      have hnot_u : ∀ e ∈ H'.edgeSet, u ∉ e := by
        intro e he hmem
        induction e using Sym2.ind with | _ x y =>
          rw [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at he
          simp only [Sym2.mem_iff] at hmem
          rcases hmem with rfl | rfl
          · have hyz : y = z := adj_eq_of_deg_le_one (by omega) he.1 huz
            exact he.2 (by rw [hyz])
          · have hxz : x = z := adj_eq_of_deg_le_one (by omega) he.1.symm huz
            exact he.2 (by rw [hxz, Sym2.eq_swap])
      have hL'z : ∀ e ∈ H'.edgeSet, z ∈ e → 1 ≤ (L' e).card := by
        intro e he hze
        have h2 : 2 ≤ (L e).card :=
          hLno e (mem_edgeSet_of_le (SimpleGraph.deleteEdges_le _) he) (hnot_u e he)
        have herase : (L e).card - 1 ≤ ((L e).erase b).card := Finset.pred_card_le_card_erase
        simp only [L', if_pos hze]; omega
      have hL'no : ∀ e ∈ H'.edgeSet, z ∉ e → 2 ≤ (L' e).card := by
        intro e he hze
        simp only [L', if_neg hze]
        exact hLno e (mem_edgeSet_of_le (SimpleGraph.deleteEdges_le _) he) (hnot_u e he)
      obtain ⟨c', hc'prop, hc'mem⟩ := ih (#H'.edgeFinset) hlt H' rfl h2c' z hdz' L' hL'z hL'no
      refine ⟨fun e => if e = s(u, z) then b else c' e, ?_, ?_⟩
      · intro x y₁ y₂ hxy₁ hxy₂ hne
        dsimp only
        by_cases h1 : s(x, y₁) = s(u, z)
        · have h2 : s(x, y₂) ≠ s(u, z) := sym2_ne_of_eq_of_ne h1 hne hxy₁.ne
          rw [if_pos h1, if_neg h2]
          have hmem2 : s(x, y₂) ∈ H'.edgeSet := by
            rw [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
            exact ⟨hxy₂, h2⟩
          rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · subst x y₁; exact absurd (adj_eq_of_deg_le_one (by omega) hxy₂ huz) hne.symm
          · subst x y₁; have hcm := hc'mem s(z, y₂) hmem2
            simp [L'] at hcm
            exact Ne.symm hcm.1
        · by_cases h2 : s(x, y₂) = s(u, z)
          · rw [if_neg h1, if_pos h2]
            have hmem1 : s(x, y₁) ∈ H'.edgeSet := by
              rw [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
              exact ⟨hxy₁, h1⟩
            rw [Sym2.eq_iff] at h2
            rcases h2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · subst x y₂; exact absurd (adj_eq_of_deg_le_one (by omega) hxy₁ huz) hne
            · subst x y₂; have hcm := hc'mem s(z, y₁) hmem1
              simp [L'] at hcm
              exact hcm.1
          · rw [if_neg h1, if_neg h2]
            exact hc'prop x y₁ y₂
              ((SimpleGraph.deleteEdges_adj).mpr ⟨hxy₁, h1⟩)
              ((SimpleGraph.deleteEdges_adj).mpr ⟨hxy₂, h2⟩) hne
      · intro e he
        dsimp only
        by_cases h1 : e = s(u, z)
        · rw [if_pos h1, h1]; exact hb
        · rw [if_neg h1]
          have hmem : e ∈ H'.edgeSet := by
            rw [SimpleGraph.edgeSet_deleteEdges]; exact ⟨he, h1⟩
          have hcm := hc'mem e hmem
          by_cases hze : z ∈ e
          · simp only [L', if_pos hze] at hcm
            exact Finset.mem_of_mem_erase hcm
          · simp only [L', if_neg hze] at hcm; exact hcm
    by_cases hdw1 : H.degree w = 1
    · exact step_deg_one w hdw1 hLw hL
    have hdw0 : H.degree w = 0 := by omega
    have hLall : ∀ e ∈ H.edgeSet, 2 ≤ (L e).card := by
      intro e he
      apply hL e he
      intro hwe
      induction e using Sym2.ind with | _ x y =>
        rw [SimpleGraph.mem_edgeSet] at he
        simp only [Sym2.mem_iff] at hwe
        have hpos : 0 < H.degree w := by
          rw [SimpleGraph.degree_pos_iff_exists_adj]
          rcases hwe with rfl | rfl
          · exact ⟨y, he⟩
          · exact ⟨x, he.symm⟩
        omega
    by_cases hdeg1 : ∃ u : V, H.degree u = 1
    · rcases hdeg1 with ⟨u, hu⟩
      exact step_deg_one u hu
        (fun e he _ => by have := hLall e he; omega)
        (fun e he _ => hLall e he)
    by_cases hdiff : ∃ v y z : V, H.Adj v y ∧ H.Adj v z ∧ y ≠ z ∧ L s(v, y) ≠ L s(v, z)
    · rcases hdiff with ⟨v, y, z, hvy, hvz, hyz, hLne⟩
      have horient : ∃ y' z' : V, H.Adj v y' ∧ H.Adj v z' ∧ y' ≠ z' ∧
          ∃ b ∈ L s(v, y'), b ∉ L s(v, z') := by
        by_contra hnone
        push Not at hnone
        apply hLne
        ext b
        exact ⟨fun hb => hnone y z hvy hvz hyz b hb,
               fun hb => hnone z y hvz hvy hyz.symm b hb⟩
      rcases horient with ⟨y', z', hvy', hvz', hyz', b, hb_in, hb_out⟩
      let H' : SimpleGraph V := H.deleteEdges {s(v, y')}
      let L' : Sym2 V → Finset ℕ := fun e => if y' ∈ e then (L e).erase b else L e
      have hlt : #H'.edgeFinset < n := by
        rw [← hcard]; exact edgeFinset_deleteEdge_card_lt hvy'
      have h2c' : EdgeColorable H' 2 := edgeColorable_mono (SimpleGraph.deleteEdges_le _) h2c
      have hdy' : H'.degree y' ≤ 1 := by
        have hswap : H' = H.deleteEdges {s(y', v)} := by simp [H', Sym2.eq_swap]
        have hcongr : H'.degree y' = (H.deleteEdges {s(y', v)}).degree y' := degree_congr y' hswap
        have h1 := degree_deleteEdge_add_one hvy'.symm
        have hy2 : H.degree y' ≤ 2 := hdeg2 y'
        omega
      have hL'y : ∀ e ∈ H'.edgeSet, y' ∈ e → 1 ≤ (L' e).card := by
        intro e he hye
        have h2 : 2 ≤ (L e).card :=
          hLall e (mem_edgeSet_of_le (SimpleGraph.deleteEdges_le _) he)
        have herase : (L e).card - 1 ≤ ((L e).erase b).card := Finset.pred_card_le_card_erase
        simp only [L', if_pos hye]; omega
      have hL'no : ∀ e ∈ H'.edgeSet, y' ∉ e → 2 ≤ (L' e).card := by
        intro e he hye
        simp only [L', if_neg hye]
        exact hLall e (mem_edgeSet_of_le (SimpleGraph.deleteEdges_le _) he)
      obtain ⟨c', hc'prop, hc'mem⟩ := ih (#H'.edgeFinset) hlt H' rfl h2c' y' hdy' L' hL'y hL'no
      refine ⟨fun e => if e = s(v, y') then b else c' e, ?_, ?_⟩
      · intro x a₁ a₂ ha₁ ha₂ hne
        dsimp only
        by_cases h1 : s(x, a₁) = s(v, y')
        · have h2 : s(x, a₂) ≠ s(v, y') := sym2_ne_of_eq_of_ne h1 hne ha₁.ne
          rw [if_pos h1, if_neg h2]
          have hmem2 : s(x, a₂) ∈ H'.edgeSet := by
            rw [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
            exact ⟨ha₂, h2⟩
          rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨hx, ha⟩ | ⟨hx, ha⟩
          · subst x a₁
            have ha₂z : a₂ = z' := by
              rcases adj_tri_of_deg_le_two (hdeg2 v) hvy' hvz' ha₂ with h | h | h
              · exact absurd h hyz'
              · exact absurd h hne
              · exact h.symm
            rw [ha₂z]
            have hcm := hc'mem s(v, z') (ha₂z ▸ hmem2)
            have hsub : L' s(v, z') ⊆ L s(v, z') := by
              by_cases h : y' ∈ s(v, z')
              · simp only [L', if_pos h]; exact Finset.erase_subset _ _
              · simp only [L', if_neg h]; exact Finset.Subset.refl _
            intro heq
            rw [← heq] at hcm
            exact hb_out (hsub hcm)
          · subst x a₁
            have hcm := hc'mem s(y', a₂) hmem2
            simp [L'] at hcm
            exact Ne.symm hcm.1
        · by_cases h2 : s(x, a₂) = s(v, y')
          · rw [if_neg h1, if_pos h2]
            have hmem1 : s(x, a₁) ∈ H'.edgeSet := by
              rw [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
              exact ⟨ha₁, h1⟩
            rw [Sym2.eq_iff] at h2
            rcases h2 with ⟨hx, ha⟩ | ⟨hx, ha⟩
            · subst x a₂
              have ha₁z : a₁ = z' := by
                rcases adj_tri_of_deg_le_two (hdeg2 v) hvy' hvz' ha₁ with h | h | h
                · exact absurd h hyz'
                · exact absurd h hne.symm
                · exact h.symm
              rw [ha₁z]
              have hcm := hc'mem s(v, z') (ha₁z ▸ hmem1)
              have hsub : L' s(v, z') ⊆ L s(v, z') := by
                by_cases h : y' ∈ s(v, z')
                · simp only [L', if_pos h]; exact Finset.erase_subset _ _
                · simp only [L', if_neg h]; exact Finset.Subset.refl _
              intro heq
              rw [heq] at hcm
              exact hb_out (hsub hcm)
            · subst x a₂
              have hcm := hc'mem s(y', a₁) hmem1
              simp [L'] at hcm
              exact hcm.1
          · rw [if_neg h1, if_neg h2]
            exact hc'prop x a₁ a₂
              ((SimpleGraph.deleteEdges_adj).mpr ⟨ha₁, h1⟩)
              ((SimpleGraph.deleteEdges_adj).mpr ⟨ha₂, h2⟩) hne
      · intro e he
        dsimp only
        by_cases h1 : e = s(v, y')
        · rw [if_pos h1, h1]; exact hb_in
        · rw [if_neg h1]
          have hmem : e ∈ H'.edgeSet := by
            rw [SimpleGraph.edgeSet_deleteEdges]; exact ⟨he, h1⟩
          have hcm := hc'mem e hmem
          by_cases hye : y' ∈ e
          · simp only [L', if_pos hye] at hcm
            exact Finset.mem_of_mem_erase hcm
          · simp only [L', if_neg hye] at hcm; exact hcm
    · push Not at hdiff
      rcases h2c with ⟨c₂, hc₂⟩
      refine ⟨fun e => pickTwo (L e) (c₂ e), ?_, ?_⟩
      · intro v y z hvy hvz hyz
        dsimp only
        rw [hdiff v y z hvy hvz hyz]
        exact pickTwo_ne (hLall s(v, z) hvz) (hc₂ v y z hvy hvz hyz)
      · intro e he
        exact pickTwo_mem (hLall e he) (c₂ e)

end PinnedLeaf

/-! ## Hardest Core #2: No-Branching Lemma & Case B (`color_H_plus_edge`) -/

section HardCaseB

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma no_branch_from_prev {H₀ : SimpleGraph V} [DecidableRel H₀.Adj]
    (hdeg : ∀ x : V, H₀.degree x ≤ 2)
    {a b c prev : V}
    (p : H₀.Walk a b) (hp : p.IsPath)
    (q : H₀.Walk a c) (hq : q.IsPath)
    (hprev : H₀.Adj a prev)
    (hp_prev : prev ∉ p.support) (hq_prev : prev ∉ q.support)
    (hb : H₀.degree b ≤ 1) (hc : H₀.degree c ≤ 1) : b = c := by
  induction p generalizing c prev with
  | nil =>
    cases q with
    | nil => rfl
    | @cons _ a' _ hqa' q' =>
      have ha' : a' = prev := adj_eq_of_deg_le_one hb hqa' hprev
      have hmem : a' ∈ (SimpleGraph.Walk.cons hqa' q').support := by
        simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.start_mem_support]
      exact absurd (by rwa [← ha']) hq_prev
  | @cons a a₁ b hpa₁ p' ih =>
    cases q with
    | nil =>
      have ha₁ : a₁ = prev := adj_eq_of_deg_le_one hc hpa₁ hprev
      have hmem : a₁ ∈ (SimpleGraph.Walk.cons hpa₁ p').support := by
        simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.start_mem_support]
      exact absurd (by rwa [← ha₁]) hp_prev
    | @cons _ a₂ _ hqa₂ q' =>
      have ha₁_ne : a₁ ≠ prev := by
        intro heq
        have hmem : a₁ ∈ (SimpleGraph.Walk.cons hpa₁ p').support := by
          simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.start_mem_support]
        exact hp_prev (by rwa [← heq])
      have ha₂_ne : a₂ ≠ prev := by
        intro heq
        have hmem : a₂ ∈ (SimpleGraph.Walk.cons hqa₂ q').support := by
          simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.start_mem_support]
        exact hq_prev (by rwa [← heq])
      have ha12 : a₁ = a₂ := by
        rcases adj_tri_of_deg_le_two (hdeg a) hprev hpa₁ hqa₂ with h | h | h
        · exact absurd h.symm ha₁_ne
        · exact absurd h.symm ha₂_ne
        · exact h
      subst ha12
      rw [SimpleGraph.Walk.cons_isPath_iff] at hp hq
      exact ih hp.1 q' hq.1 hpa₁.symm hp.2 hq.2 hb hc

private lemma not_reachable_both_deg_le_one {H₀ : SimpleGraph V} [DecidableRel H₀.Adj]
    (hdeg : ∀ x : V, H₀.degree x ≤ 2)
    {v x₁ x₂ : V} (hv : H₀.degree v = 1)
    (hx₁ : H₀.degree x₁ ≤ 1) (hx₂ : H₀.degree x₂ ≤ 1)
    (hvx₁ : v ≠ x₁) (hvx₂ : v ≠ x₂) (hx₁₂ : x₁ ≠ x₂) :
    ¬ (H₀.Reachable v x₁ ∧ H₀.Reachable v x₂) := by
  rintro ⟨hr₁, hr₂⟩
  obtain ⟨p, hp⟩ := hr₁.exists_isPath
  obtain ⟨q, hq⟩ := hr₂.exists_isPath
  cases p with
  | nil => exact hvx₁ rfl
  | @cons _ a₁ _ h₁ p' =>
    cases q with
    | nil => exact hvx₂ rfl
    | @cons _ a₂ _ h₂ q' =>
      have ha12 : a₁ = a₂ := adj_eq_of_deg_le_one (by omega) h₁ h₂
      subst ha12
      rw [SimpleGraph.Walk.cons_isPath_iff] at hp hq
      exact hx₁₂ (no_branch_from_prev hdeg p' hp.1 q' hq.1 h₁.symm hp.2 hq.2 hx₁ hx₂)

private def reachCompGraph (H₀ : SimpleGraph V) (r : V) : SimpleGraph V where
  Adj a b := H₀.Adj a b ∧ H₀.Reachable r a
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.trans (SimpleGraph.Adj.reachable h.1)⟩⟩
  loopless := ⟨fun _ h => H₀.ne_of_adj h.1 rfl⟩

private def nonReachCompGraph (H₀ : SimpleGraph V) (r : V) : SimpleGraph V where
  Adj a b := H₀.Adj a b ∧ ¬ H₀.Reachable r a
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hb => h.2 (hb.trans (SimpleGraph.Adj.reachable h.1.symm))⟩⟩
  loopless := ⟨fun _ h => H₀.ne_of_adj h.1 rfl⟩

private def addEdgeGraph (G : SimpleGraph V) (p q : V) (hpq : p ≠ q) : SimpleGraph V where
  Adj a b := G.Adj a b ∨ s(a, b) = s(p, q)
  symm := ⟨fun _ _ h => h.elim (fun hg => Or.inl hg.symm) (fun he => Or.inr (by rwa [Sym2.eq_swap]))⟩
  loopless := ⟨fun _ h => by
    rcases h with h | h
    · exact G.ne_of_adj h rfl
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, h⟩ | ⟨h, rfl⟩ <;> exact hpq h⟩

/-- Subbranch 2a: `x₁` is `H₀`-reachable from `x₂` and `v` is not `H₀`-reachable from `x₂`. -/
private lemma color_H_plus_edge_sub2a
    (K H H₀ : SimpleGraph V) [DecidableRel K.Adj] [DecidableRel H.Adj] [DecidableRel H₀.Adj]
    (u v x₁ x₂ : V) (huv : K.Adj u v)
    (hH_def : H = K.deleteEdges {s(u, v)})
    (hH₀_def : H₀ = H.deleteEdges {s(u, x₁), s(u, x₂)})
    (h2c : EdgeColorable H 2)
    (L' : Sym2 V → Finset ℕ) (hL0 : (L' s(u, v)).card = 3)
    (hLH : ∀ e ∈ H.edgeSet, 2 ≤ (L' e).card ∧ L' e ⊆ L' s(u, v))
    (hNu : H.neighborFinset u = {x₁, x₂})
    (hdv1 : H.degree v = 1)
    (hH₀_no_u : ∀ y, ¬ H₀.Adj u y)
    (hnot_reach_v : ¬ H₀.Reachable x₂ v)
    (h12 : H₀.Reachable x₂ x₁) :
    ∃ c : Sym2 V → ℕ, IsProperEdgeColoring K c ∧ ∀ e ∈ K.edgeSet, c e ∈ L' e := by
  have huv_notH : ¬ H.Adj u v := by rw [hH_def]; simp
  have hux₁ : H.Adj u x₁ := by rw [← SimpleGraph.mem_neighborFinset, hNu]; simp
  have hux₂ : H.Adj u x₂ := by rw [← SimpleGraph.mem_neighborFinset, hNu]; simp
  have hv_ne_x₁ : v ≠ x₁ := fun h => huv_notH (h ▸ hux₁)
  have hv_ne_x₂ : v ≠ x₂ := fun h => huv_notH (h ▸ hux₂)
  let H_B : SimpleGraph V := reachCompGraph H₀ x₂
  let H_A : SimpleGraph V := nonReachCompGraph H₀ x₂
  let H_top : SimpleGraph V := addEdgeGraph (addEdgeGraph H_B u x₁ hux₁.ne) u x₂ hux₂.ne
  have hH₀_le_H : H₀ ≤ H := by rw [hH₀_def]; exact SimpleGraph.deleteEdges_le _
  have hHB_le_H : H_B ≤ H := fun _ _ h => hH₀_le_H h.1
  have hHA_le_H : H_A ≤ H := fun _ _ h => hH₀_le_H h.1
  have hHtop_le_H : H_top ≤ H := by
    intro a b h
    rcases h with (hB | h1) | h2
    · exact hHB_le_H hB
    · rw [Sym2.eq_iff] at h1; rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hux₁
      · exact hux₁.symm
    · rw [Sym2.eq_iff] at h2; rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hux₂
      · exact hux₂.symm
  have hHtop_no_v : ∀ y, ¬ H_top.Adj v y := by
    intro y hy
    rcases hy with (hB | h1) | h2
    · exact hnot_reach_v hB.2
    · rw [Sym2.eq_iff] at h1; rcases h1 with ⟨h, _⟩ | ⟨h, _⟩
      · exact huv.ne h.symm
      · exact hv_ne_x₁ h
    · rw [Sym2.eq_iff] at h2; rcases h2 with ⟨h, _⟩ | ⟨h, _⟩
      · exact huv.ne h.symm
      · exact hv_ne_x₂ h
  have hHtop_deg_v : H_top.degree v ≤ 1 := by
    have h0 : H_top.degree v = 0 := by rw [SimpleGraph.degree_eq_zero]; exact hHtop_no_v
    omega
  obtain ⟨c_top, hctop_prop, hctop_mem⟩ :=
    pinned_leaf_list_color H_top (edgeColorable_mono hHtop_le_H h2c) v hHtop_deg_v L'
      (fun e he _ => by have := (hLH e (mem_edgeSet_of_le hHtop_le_H he)).1; omega)
      (fun e he _ => (hLH e (mem_edgeSet_of_le hHtop_le_H he)).1)
  have hS0_pos : 0 < (((L' s(u, v)).erase (c_top s(u, x₁))).erase (c_top s(u, x₂))).card := by
    have h1 := Finset.pred_card_le_card_erase (s := L' s(u, v)) (a := c_top s(u, x₁))
    have h2 := Finset.pred_card_le_card_erase (s := (L' s(u, v)).erase (c_top s(u, x₁)))
      (a := c_top s(u, x₂))
    omega
  obtain ⟨c0, hc0⟩ := Finset.card_pos.mp hS0_pos
  rw [Finset.mem_erase, Finset.mem_erase] at hc0
  rcases hc0 with ⟨hc0_ne2, hc0_ne1, hc0_mem⟩
  have hHA_deg_v : H_A.degree v ≤ 1 := by
    have := degree_le_of_le v hHA_le_H; omega
  let L_A : Sym2 V → Finset ℕ := fun e => if v ∈ e then (L' e).erase c0 else L' e
  obtain ⟨c_A, hcA_prop, hcA_mem⟩ :=
    pinned_leaf_list_color H_A (edgeColorable_mono hHA_le_H h2c) v hHA_deg_v L_A
      (fun e he hve => by
        have h2 := (hLH e (mem_edgeSet_of_le hHA_le_H he)).1
        have her := Finset.pred_card_le_card_erase (s := L' e) (a := c0)
        simp only [L_A, if_pos hve]; omega)
      (fun e he hve => by
        simp only [L_A, if_neg hve]; exact (hLH e (mem_edgeSet_of_le hHA_le_H he)).1)
  have hdisj : ∀ a b₁ b₂, H_top.Adj a b₁ → H_A.Adj a b₂ → False := by
    intro a b₁ b₂ htop hA
    have ha_ne_u : a ≠ u := fun h => hH₀_no_u b₂ (h ▸ hA.1)
    rcases htop with (hB | h1) | h2
    · exact hA.2 hB.2
    · rw [Sym2.eq_iff] at h1; rcases h1 with ⟨h, _⟩ | ⟨h, _⟩
      · exact ha_ne_u h
      · exact hA.2 (h ▸ h12)
    · rw [Sym2.eq_iff] at h2; rcases h2 with ⟨h, _⟩ | ⟨h, _⟩
      · exact ha_ne_u h
      · exact hA.2 (h ▸ SimpleGraph.Reachable.rfl)
  let col : Sym2 V → ℕ :=
    fun e => if e = s(u, v) then c0 else if e ∈ H_top.edgeSet then c_top e else c_A e
  have hK_mem_A : ∀ {x y}, K.Adj x y → s(x, y) ≠ s(u, v) → s(x, y) ∉ H_top.edgeSet → H_A.Adj x y := by
    intro x y hxy h1 h2
    have hH : H.Adj x y := by rw [hH_def]; exact (SimpleGraph.deleteEdges_adj).mpr ⟨hxy, h1⟩
    have h1' : s(x, y) ≠ s(u, x₁) := fun h => h2 (Or.inl (Or.inr h))
    have h2' : s(x, y) ≠ s(u, x₂) := fun h => h2 (Or.inr h)
    have h0 : H₀.Adj x y := by
      rw [hH₀_def]; exact (SimpleGraph.deleteEdges_adj).mpr ⟨hH, by simp [h1', h2']⟩
    exact ⟨h0, fun hr => h2 (Or.inl (Or.inl ⟨h0, hr⟩))⟩
  have hcol_ne_uv : ∀ {a b₁ b₂}, K.Adj a b₁ → K.Adj a b₂ → b₁ ≠ b₂ →
      s(a, b₁) = s(u, v) → col s(a, b₁) ≠ col s(a, b₂) := by
    intro a b₁ b₂ hab₁ hab₂ hne h1
    have h2 : s(a, b₂) ≠ s(u, v) := sym2_ne_of_eq_of_ne h1 hne hab₁.ne
    simp only [col, if_pos h1, if_neg h2]
    by_cases htop : s(a, b₂) ∈ H_top.edgeSet
    · rw [if_pos htop]
      rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · subst a b₁
        have hm : b₂ ∈ H.neighborFinset u :=
          (SimpleGraph.mem_neighborFinset H u b₂).mpr (hHtop_le_H htop)
        rw [hNu] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact hc0_ne1
        · exact hc0_ne2
      · subst a b₁; exact absurd htop (hHtop_no_v b₂)
    · rw [if_neg htop]
      have hA : H_A.Adj a b₂ := hK_mem_A hab₂ h2 htop
      rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · subst a b₁; exact absurd hA.1 (hH₀_no_u b₂)
      · subst a b₁
        have hcm := hcA_mem s(v, b₂) hA
        simp [L_A] at hcm
        exact Ne.symm hcm.1
  refine ⟨col, ?_, ?_⟩
  · intro a b₁ b₂ hab₁ hab₂ hne
    by_cases h1 : s(a, b₁) = s(u, v)
    · exact hcol_ne_uv hab₁ hab₂ hne h1
    · by_cases h2 : s(a, b₂) = s(u, v)
      · exact (hcol_ne_uv hab₂ hab₁ hne.symm h2).symm
      · simp only [col, if_neg h1, if_neg h2]
        by_cases ht1 : s(a, b₁) ∈ H_top.edgeSet
        · by_cases ht2 : s(a, b₂) ∈ H_top.edgeSet
          · rw [if_pos ht1, if_pos ht2]; exact hctop_prop a b₁ b₂ ht1 ht2 hne
          · exact absurd (hK_mem_A hab₂ h2 ht2) (fun hA => hdisj a b₁ b₂ ht1 hA)
        · by_cases ht2 : s(a, b₂) ∈ H_top.edgeSet
          · exact absurd (hK_mem_A hab₁ h1 ht1) (fun hA => hdisj a b₂ b₁ ht2 hA)
          · rw [if_neg ht1, if_neg ht2]
            exact hcA_prop a b₁ b₂ (hK_mem_A hab₁ h1 ht1) (hK_mem_A hab₂ h2 ht2) hne
  · intro e he
    by_cases h1 : e = s(u, v)
    · simp only [col, h1]; exact hc0_mem
    · simp only [col, if_neg h1]
      by_cases ht : e ∈ H_top.edgeSet
      · rw [if_pos ht]; exact hctop_mem e ht
      · rw [if_neg ht]
        have hA : e ∈ H_A.edgeSet := by
          induction e using Sym2.ind with | _ x y => exact hK_mem_A he h1 ht
        have hcm := hcA_mem e hA
        by_cases hve : v ∈ e
        · simp only [L_A, if_pos hve] at hcm; exact Finset.mem_of_mem_erase hcm
        · simp only [L_A, if_neg hve] at hcm; exact hcm

/-- Subbranch 2b: neither `v` nor `x₁` is `H₀`-reachable from `x₂` (pan-graph shared-color case). -/
private lemma color_H_plus_edge_sub2b
    (K H H₀ : SimpleGraph V) [DecidableRel K.Adj] [DecidableRel H.Adj] [DecidableRel H₀.Adj]
    (u v x₁ x₂ z : V) (huv : K.Adj u v)
    (hH_def : H = K.deleteEdges {s(u, v)})
    (hH₀_def : H₀ = H.deleteEdges {s(u, x₁), s(u, x₂)})
    (h2c : EdgeColorable H 2)
    (L' : Sym2 V → Finset ℕ) (hL0 : (L' s(u, v)).card = 3)
    (hLH : ∀ e ∈ H.edgeSet, 2 ≤ (L' e).card ∧ L' e ⊆ L' s(u, v))
    (hx₁₂ : x₁ ≠ x₂)
    (hNu : H.neighborFinset u = {x₁, x₂})
    (hNv : H.neighborFinset v = {z})
    (hH₀_no_u : ∀ y, ¬ H₀.Adj u y)
    (hH₀_vz : H₀.Adj v z)
    (hH₀_deg_x₂ : H₀.degree x₂ ≤ 1)
    (hnot_reach_v : ¬ H₀.Reachable x₂ v)
    (h12 : ¬ H₀.Reachable x₂ x₁) :
    ∃ c : Sym2 V → ℕ, IsProperEdgeColoring K c ∧ ∀ e ∈ K.edgeSet, c e ∈ L' e := by
  have huv_notH : ¬ H.Adj u v := by rw [hH_def]; simp
  have hux₁ : H.Adj u x₁ := by rw [← SimpleGraph.mem_neighborFinset, hNu]; simp
  have hux₂ : H.Adj u x₂ := by rw [← SimpleGraph.mem_neighborFinset, hNu]; simp
  have hvz : H.Adj v z := by rw [← SimpleGraph.mem_neighborFinset, hNv]; simp
  have hv_ne_x₂ : v ≠ x₂ := fun h => huv_notH (h ▸ hux₂)
  let H_B : SimpleGraph V := reachCompGraph H₀ x₂
  let H_A : SimpleGraph V := nonReachCompGraph H₀ x₂
  let H_A1 : SimpleGraph V := addEdgeGraph H_A u x₁ hux₁.ne
  have hH₀_le_H : H₀ ≤ H := by rw [hH₀_def]; exact SimpleGraph.deleteEdges_le _
  have hHB_le_H : H_B ≤ H := fun _ _ h => hH₀_le_H h.1
  have hHA_le_H : H_A ≤ H := fun _ _ h => hH₀_le_H h.1
  have hHA1_le_H : H_A1 ≤ H := by
    intro a b h
    rcases h with hA | h1
    · exact hHA_le_H hA
    · rw [Sym2.eq_iff] at h1; rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hux₁
      · exact hux₁.symm
  have hHA1_vz : H_A1.Adj v z := Or.inl ⟨hH₀_vz, hnot_reach_v⟩
  have hHA1_no_x₂ : ∀ y, ¬ H_A1.Adj x₂ y := by
    intro y hy
    rcases hy with hA | h1
    · exact hA.2 SimpleGraph.Reachable.rfl
    · rw [Sym2.eq_iff] at h1; rcases h1 with ⟨h, _⟩ | ⟨h, _⟩
      · exact hux₂.ne h.symm
      · exact hx₁₂ h.symm
  have hdisj : ∀ a b₁ b₂, H_A1.Adj a b₁ → H_B.Adj a b₂ → False := by
    intro a b₁ b₂ hA1 hB
    have ha_ne_u : a ≠ u := fun h => hH₀_no_u b₂ (h ▸ hB.1)
    rcases hA1 with hA | h1
    · exact hA.2 hB.2
    · rw [Sym2.eq_iff] at h1; rcases h1 with ⟨h, _⟩ | ⟨h, _⟩
      · exact ha_ne_u h
      · exact h12 (h ▸ hB.2)
  have hinter_pos : 0 < (L' s(u, x₂) ∩ L' s(v, z)).card := by
    have h1 := hLH s(u, x₂) hux₂
    have h2 := hLH s(v, z) hvz
    have hunion : (L' s(u, x₂) ∪ L' s(v, z)).card ≤ 3 :=
      le_trans (Finset.card_le_card (Finset.union_subset h1.2 h2.2)) (le_of_eq hL0)
    have hsum := Finset.card_union_add_card_inter (L' s(u, x₂)) (L' s(v, z))
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hinter_pos
  rw [Finset.mem_inter] at hy
  rcases hy with ⟨hy_e2, hy_ev⟩
  let H_A1' : SimpleGraph V := H_A1.deleteEdges {s(v, z)}
  have hdeg_A1'_z : H_A1'.degree z ≤ 1 := by
    have h1 := degree_deleteEdge_add_one hHA1_vz.symm
    have hswap : H_A1' = H_A1.deleteEdges {s(z, v)} := by simp [H_A1', Sym2.eq_swap]
    have hcongr : H_A1'.degree z = (H_A1.deleteEdges {s(z, v)}).degree z := degree_congr z hswap
    have hz2 : H_A1.degree z ≤ 2 := degree_le_of_edgeColorable z (edgeColorable_mono hHA1_le_H h2c)
    omega
  let L_A1' : Sym2 V → Finset ℕ := fun e => if z ∈ e then (L' e).erase y else L' e
  obtain ⟨c_A1', hcA1'_prop, hcA1'_mem⟩ :=
    pinned_leaf_list_color H_A1'
      (edgeColorable_mono ((SimpleGraph.deleteEdges_le _).trans hHA1_le_H) h2c)
      z hdeg_A1'_z L_A1'
      (fun e he hze => by
        have h2 := (hLH e (mem_edgeSet_of_le ((SimpleGraph.deleteEdges_le _).trans hHA1_le_H) he)).1
        have her := Finset.pred_card_le_card_erase (s := L' e) (a := y)
        simp only [L_A1', if_pos hze]; omega)
      (fun e he hze => by
        simp only [L_A1', if_neg hze]
        exact (hLH e (mem_edgeSet_of_le ((SimpleGraph.deleteEdges_le _).trans hHA1_le_H) he)).1)
  let c_A1 : Sym2 V → ℕ := fun e => if e = s(v, z) then y else c_A1' e
  have hcA1_prop : IsProperEdgeColoring H_A1 c_A1 := by
    intro a b₁ b₂ ha₁ ha₂ hne
    by_cases h1 : s(a, b₁) = s(v, z)
    · have h2 : s(a, b₂) ≠ s(v, z) := sym2_ne_of_eq_of_ne h1 hne ha₁.ne
      simp only [c_A1, if_pos h1, if_neg h2]
      rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · subst a b₁
        have hb₂_mem : b₂ ∈ H.neighborFinset v :=
          (SimpleGraph.mem_neighborFinset H v b₂).mpr (hHA1_le_H ha₂)
        rw [hNv] at hb₂_mem
        exact absurd (Finset.mem_singleton.mp hb₂_mem) hne.symm
      · subst a b₁
        have hcm := hcA1'_mem s(z, b₂) ((SimpleGraph.deleteEdges_adj).mpr ⟨ha₂, h2⟩)
        simp [L_A1'] at hcm
        exact Ne.symm hcm.1
    · by_cases h2 : s(a, b₂) = s(v, z)
      · simp only [c_A1, if_neg h1, if_pos h2]
        rw [Sym2.eq_iff] at h2
        rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · subst a b₂
          have hb₁_mem : b₁ ∈ H.neighborFinset v :=
            (SimpleGraph.mem_neighborFinset H v b₁).mpr (hHA1_le_H ha₁)
          rw [hNv] at hb₁_mem
          exact absurd (Finset.mem_singleton.mp hb₁_mem) hne
        · subst a b₂
          have hcm := hcA1'_mem s(z, b₁) ((SimpleGraph.deleteEdges_adj).mpr ⟨ha₁, h1⟩)
          simp [L_A1'] at hcm
          exact hcm.1
      · simp only [c_A1, if_neg h1, if_neg h2]
        exact hcA1'_prop a b₁ b₂
          ((SimpleGraph.deleteEdges_adj).mpr ⟨ha₁, h1⟩)
          ((SimpleGraph.deleteEdges_adj).mpr ⟨ha₂, h2⟩) hne
  have hcA1_mem : ∀ e ∈ H_A1.edgeSet, c_A1 e ∈ L' e := by
    intro e he
    by_cases h1 : e = s(v, z)
    · simp only [c_A1, h1]; exact hy_ev
    · simp only [c_A1, if_neg h1]
      have hmem : e ∈ H_A1'.edgeSet := by
        rw [SimpleGraph.edgeSet_deleteEdges]; exact ⟨he, h1⟩
      have hcm := hcA1'_mem e hmem
      by_cases hze : z ∈ e
      · simp only [L_A1', if_pos hze] at hcm; exact Finset.mem_of_mem_erase hcm
      · simp only [L_A1', if_neg hze] at hcm; exact hcm
  have hc2_ex : ∃ c2 ∈ L' s(u, x₂), c2 ≠ c_A1 s(u, x₁) ∧
      ({c_A1 s(u, x₁), c2, y} : Finset ℕ).card ≤ 2 := by
    by_cases hcy : c_A1 s(u, x₁) = y
    · have hpos : 0 < ((L' s(u, x₂)).erase y).card := by
        have h2 := (hLH s(u, x₂) hux₂).1
        have her := Finset.pred_card_le_card_erase (s := L' s(u, x₂)) (a := y)
        omega
      obtain ⟨c2, hc2⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_erase] at hc2
      refine ⟨c2, hc2.2, by rw [hcy]; exact hc2.1, ?_⟩
      rw [hcy]
      have heq : ({y, c2, y} : Finset ℕ) = {y, c2} := by ext t; simp [or_comm]
      rw [heq]; exact Finset.card_le_two
    · refine ⟨y, hy_e2, Ne.symm hcy, ?_⟩
      have heq : ({c_A1 s(u, x₁), y, y} : Finset ℕ) = {c_A1 s(u, x₁), y} := by ext t; simp
      rw [heq]; exact Finset.card_le_two
  rcases hc2_ex with ⟨c2, hc2_mem, hc2_ne1, htri_card⟩
  have hHB_deg_x₂ : H_B.degree x₂ ≤ 1 :=
    le_trans (degree_le_of_le x₂ (fun _ _ h => h.1)) hH₀_deg_x₂
  let L_B : Sym2 V → Finset ℕ := fun e => if x₂ ∈ e then (L' e).erase c2 else L' e
  obtain ⟨c_B, hcB_prop, hcB_mem⟩ :=
    pinned_leaf_list_color H_B (edgeColorable_mono hHB_le_H h2c) x₂ hHB_deg_x₂ L_B
      (fun e he hx2e => by
        have h2 := (hLH e (mem_edgeSet_of_le hHB_le_H he)).1
        have her := Finset.pred_card_le_card_erase (s := L' e) (a := c2)
        simp only [L_B, if_pos hx2e]; omega)
      (fun e he hx2e => by
        simp only [L_B, if_neg hx2e]; exact (hLH e (mem_edgeSet_of_le hHB_le_H he)).1)
  have hc0_pos : 0 < (L' s(u, v) \ ({c_A1 s(u, x₁), c2, y} : Finset ℕ)).card := by
    have hsd := Finset.card_sdiff (s := ({c_A1 s(u, x₁), c2, y} : Finset ℕ)) (t := L' s(u, v))
    have hint : (({c_A1 s(u, x₁), c2, y} : Finset ℕ) ∩ L' s(u, v)).card ≤ 2 :=
      le_trans (Finset.card_le_card Finset.inter_subset_left) htri_card
    omega
  obtain ⟨c0, hc0⟩ := Finset.card_pos.mp hc0_pos
  rw [Finset.mem_sdiff] at hc0
  rcases hc0 with ⟨hc0_mem, hc0_not⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc0_not
  rcases hc0_not with ⟨hc0_ne1, hc0_ne2, hc0_ney⟩
  let col : Sym2 V → ℕ :=
    fun e =>
      if e = s(u, v) then c0
      else if e = s(u, x₂) then c2
      else if e ∈ H_A1.edgeSet then c_A1 e
      else c_B e
  have hK_mem_B : ∀ {x y}, K.Adj x y → s(x, y) ≠ s(u, v) → s(x, y) ≠ s(u, x₂) →
      s(x, y) ∉ H_A1.edgeSet → H_B.Adj x y := by
    intro x y hxy h1 h2 h3
    have hH : H.Adj x y := by rw [hH_def]; exact (SimpleGraph.deleteEdges_adj).mpr ⟨hxy, h1⟩
    have h4 : s(x, y) ≠ s(u, x₁) := fun h => h3 (Or.inr h)
    have h0 : H₀.Adj x y := by
      rw [hH₀_def]; exact (SimpleGraph.deleteEdges_adj).mpr ⟨hH, by simp [h2, h4]⟩
    by_cases hr : H₀.Reachable x₂ x
    · exact ⟨h0, hr⟩
    · exact absurd (Or.inl ⟨h0, hr⟩) h3
  have hcol_uv : ∀ {a b₁ b₂}, K.Adj a b₁ → K.Adj a b₂ → b₁ ≠ b₂ →
      s(a, b₁) = s(u, v) → col s(a, b₁) ≠ col s(a, b₂) := by
    intro a b₁ b₂ hab₁ hab₂ hne h1
    have h2 : s(a, b₂) ≠ s(u, v) := sym2_ne_of_eq_of_ne h1 hne hab₁.ne
    simp only [col, if_pos h1, if_neg h2]
    by_cases hx2 : s(a, b₂) = s(u, x₂)
    · rw [if_pos hx2]; exact hc0_ne2
    · rw [if_neg hx2]
      by_cases hA1 : s(a, b₂) ∈ H_A1.edgeSet
      · rw [if_pos hA1]
        rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · subst a b₁
          have hm : b₂ ∈ H.neighborFinset u :=
            (SimpleGraph.mem_neighborFinset H u b₂).mpr (hHA1_le_H hA1)
          rw [hNu] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact hc0_ne1
          · exact absurd hA1.symm (hHA1_no_x₂ u)
        · subst a b₁
          have hm : b₂ ∈ H.neighborFinset v :=
            (SimpleGraph.mem_neighborFinset H v b₂).mpr (hHA1_le_H hA1)
          rw [hNv] at hm; rw [Finset.mem_singleton.mp hm]
          simp only [c_A1, ↓reduceIte]; exact hc0_ney
      · have hB := hK_mem_B hab₂ h2 hx2 hA1
        rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · subst a b₁; exact absurd hB.1 (hH₀_no_u b₂)
        · subst a b₁; exact absurd hB.2 hnot_reach_v
  have hcol_ux2 : ∀ {a b₁ b₂}, K.Adj a b₁ → K.Adj a b₂ → b₁ ≠ b₂ →
      s(a, b₁) = s(u, x₂) → s(a, b₂) ≠ s(u, v) → col s(a, b₁) ≠ col s(a, b₂) := by
    intro a b₁ b₂ hab₁ hab₂ hne h1 h2_uv
    have hne_uv : s(u, x₂) ≠ s(u, v) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · exact hv_ne_x₂ h.symm
      · exact huv.ne h
    have h2 : s(a, b₂) ≠ s(u, x₂) := sym2_ne_of_eq_of_ne h1 hne hab₁.ne
    simp only [col, if_neg (h1 ▸ hne_uv), if_pos h1, if_neg h2_uv, if_neg h2]
    by_cases hA1 : s(a, b₂) ∈ H_A1.edgeSet
    · rw [if_pos hA1]
      rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · subst a b₁
        have hm : b₂ ∈ H.neighborFinset u :=
          (SimpleGraph.mem_neighborFinset H u b₂).mpr (hHA1_le_H hA1)
        rw [hNu] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact hc2_ne1
        · exact absurd hA1.symm (hHA1_no_x₂ u)
      · subst a b₁; exact absurd hA1 (hHA1_no_x₂ b₂)
    · rw [if_neg hA1]
      have hB := hK_mem_B hab₂ h2_uv h2 hA1
      rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · subst a b₁; exact absurd hB.1 (hH₀_no_u b₂)
      · subst a b₁
        have hcm := hcB_mem s(x₂, b₂) hB
        simp [L_B] at hcm
        exact Ne.symm hcm.1
  refine ⟨col, ?_, ?_⟩
  · intro a b₁ b₂ hab₁ hab₂ hne
    by_cases h1 : s(a, b₁) = s(u, v)
    · exact hcol_uv hab₁ hab₂ hne h1
    · by_cases h2 : s(a, b₂) = s(u, v)
      · exact (hcol_uv hab₂ hab₁ hne.symm h2).symm
      · by_cases h1' : s(a, b₁) = s(u, x₂)
        · exact hcol_ux2 hab₁ hab₂ hne h1' h2
        · by_cases h2' : s(a, b₂) = s(u, x₂)
          · exact (hcol_ux2 hab₂ hab₁ hne.symm h2' h1).symm
          · simp only [col, if_neg h1, if_neg h1', if_neg h2, if_neg h2']
            by_cases hA1 : s(a, b₁) ∈ H_A1.edgeSet
            · by_cases hA2 : s(a, b₂) ∈ H_A1.edgeSet
              · rw [if_pos hA1, if_pos hA2]; exact hcA1_prop a b₁ b₂ hA1 hA2 hne
              · exact absurd (hK_mem_B hab₂ h2 h2' hA2) (fun hB => hdisj a b₁ b₂ hA1 hB)
            · by_cases hA2 : s(a, b₂) ∈ H_A1.edgeSet
              · exact absurd (hK_mem_B hab₁ h1 h1' hA1) (fun hB => hdisj a b₂ b₁ hA2 hB)
              · rw [if_neg hA1, if_neg hA2]
                exact hcB_prop a b₁ b₂ (hK_mem_B hab₁ h1 h1' hA1) (hK_mem_B hab₂ h2 h2' hA2) hne
  · intro e he
    by_cases h1 : e = s(u, v)
    · simp only [col, h1]; exact hc0_mem
    · by_cases h2 : e = s(u, x₂)
      · dsimp only [col]; rw [if_neg h1, if_pos h2, h2]; exact hc2_mem
      · simp only [col, if_neg h1, if_neg h2]
        by_cases h3 : e ∈ H_A1.edgeSet
        · rw [if_pos h3]; exact hcA1_mem e h3
        · rw [if_neg h3]
          have hB : e ∈ H_B.edgeSet := by
            induction e using Sym2.ind with | _ x y => exact hK_mem_B he h1 h2 h3
          have hcm := hcB_mem e hB
          by_cases hx2e : x₂ ∈ e
          · simp only [L_B, if_pos hx2e] at hcm; exact Finset.mem_of_mem_erase hcm
          · simp only [L_B, if_neg hx2e] at hcm; exact hcm

private lemma color_H_plus_edge_oriented
    (K : SimpleGraph V) [DecidableRel K.Adj] (u v x₁ x₂ z : V) (huv : K.Adj u v)
    (h2c : EdgeColorable (K.deleteEdges {s(u, v)}) 2)
    (L' : Sym2 V → Finset ℕ) (hL0 : (L' s(u, v)).card = 3)
    (hLH : ∀ e ∈ (K.deleteEdges {s(u, v)}).edgeSet, 2 ≤ (L' e).card ∧ L' e ⊆ L' s(u, v))
    (hx₁₂ : x₁ ≠ x₂)
    (hNu : (K.deleteEdges {s(u, v)}).neighborFinset u = {x₁, x₂})
    (hNv : (K.deleteEdges {s(u, v)}).neighborFinset v = {z})
    (hnot_reach : ¬ ((K.deleteEdges {s(u, v)}).deleteEdges {s(u, x₁), s(u, x₂)}).Reachable v x₂) :
    ∃ c : Sym2 V → ℕ, IsProperEdgeColoring K c ∧ ∀ e ∈ K.edgeSet, c e ∈ L' e := by
  set H : SimpleGraph V := K.deleteEdges {s(u, v)}
  set H₀ : SimpleGraph V := H.deleteEdges {s(u, x₁), s(u, x₂)}
  have hdegH : ∀ x, H.degree x ≤ 2 := fun x => degree_le_of_edgeColorable x h2c
  have huv_notH : ¬ H.Adj u v := by simp [H]
  have hux₂ : H.Adj u x₂ := by rw [← SimpleGraph.mem_neighborFinset, hNu]; simp
  have hvz : H.Adj v z := by rw [← SimpleGraph.mem_neighborFinset, hNv]; simp
  have hu_ne_z : u ≠ z := fun h => huv_notH (h ▸ hvz).symm
  have hdv1 : H.degree v = 1 := by change #(H.neighborFinset v) = 1; rw [hNv]; simp
  have hH₀_no_u : ∀ y, ¬ H₀.Adj u y := by
    intro y hy
    rw [SimpleGraph.deleteEdges_adj] at hy
    have hmem : y ∈ H.neighborFinset u := (SimpleGraph.mem_neighborFinset H u y).mpr hy.1
    rw [hNu] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact hy.2 (by simp)
    · exact hy.2 (by simp)
  have hH₀_vz : H₀.Adj v z := by
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hvz, ?_⟩
    intro hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h1 | h2
    · rw [Sym2.eq_iff] at h1; rcases h1 with ⟨h, _⟩ | ⟨_, h⟩
      · exact huv.ne h.symm
      · exact hu_ne_z h.symm
    · rw [Sym2.eq_iff] at h2; rcases h2 with ⟨h, _⟩ | ⟨_, h⟩
      · exact huv.ne h.symm
      · exact hu_ne_z h.symm
  have hH₀_deg_x₂ : H₀.degree x₂ ≤ 1 := by
    have hle : H₀ ≤ H.deleteEdges {s(x₂, u)} := by
      intro a b hab
      rw [SimpleGraph.deleteEdges_adj] at hab ⊢
      refine ⟨hab.1, fun heq => hab.2 ?_⟩
      rw [Set.mem_insert_iff, Set.mem_singleton_iff]
      right; rwa [Sym2.eq_swap] at heq
    have hd1 := degree_deleteEdge_add_one hux₂.symm
    have h1 := degree_le_of_le x₂ hle
    have h2 := hdegH x₂
    omega
  have hnot_reach_v : ¬ H₀.Reachable x₂ v := fun h => hnot_reach h.symm
  by_cases h12 : H₀.Reachable x₂ x₁
  · exact color_H_plus_edge_sub2a K H H₀ u v x₁ x₂ huv rfl rfl h2c L' hL0 hLH
      hNu hdv1 hH₀_no_u hnot_reach_v h12
  · exact color_H_plus_edge_sub2b K H H₀ u v x₁ x₂ z huv rfl rfl h2c L' hL0 hLH
      hx₁₂ hNu hNv hH₀_no_u hH₀_vz hH₀_deg_x₂ hnot_reach_v h12

private lemma color_H_plus_edge
    (K : SimpleGraph V) [DecidableRel K.Adj] (u v : V) (huv : K.Adj u v)
    (h2c : EdgeColorable (K.deleteEdges {s(u, v)}) 2)
    (hdv : (K.deleteEdges {s(u, v)}).degree v ≤ 1)
    (L' : Sym2 V → Finset ℕ)
    (hL0 : (L' s(u, v)).card = 3)
    (hLH : ∀ e ∈ (K.deleteEdges {s(u, v)}).edgeSet, 2 ≤ (L' e).card ∧ L' e ⊆ L' s(u, v)) :
    ∃ c : Sym2 V → ℕ, IsProperEdgeColoring K c ∧ ∀ e ∈ K.edgeSet, c e ∈ L' e := by
  set H : SimpleGraph V := K.deleteEdges {s(u, v)}
  have hdvH : H.degree v ≤ 1 := hdv
  have hdegH : ∀ x, H.degree x ≤ 2 := fun x => degree_le_of_edgeColorable x h2c
  by_cases heasy : H.degree u ≤ 1 ∨ H.degree v = 0
  · obtain ⟨cH, hcH_prop, hcH_mem⟩ :=
      pinned_leaf_list_color H h2c v hdvH L'
        (fun e he _ => by have := (hLH e he).1; omega)
        (fun e he _ => (hLH e he).1)
    let used : Finset ℕ :=
      (H.neighborFinset u).image (fun x => cH s(u, x)) ∪
      (H.neighborFinset v).image (fun x => cH s(v, x))
    have hused : used.card ≤ 2 := by
      calc
        used.card ≤ ((H.neighborFinset u).image (fun x => cH s(u, x))).card +
                    ((H.neighborFinset v).image (fun x => cH s(v, x))).card :=
          Finset.card_union_le _ _
        _ ≤ #(H.neighborFinset u) + #(H.neighborFinset v) :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = H.degree u + H.degree v := rfl
        _ ≤ 2 := by have := hdegH u; omega
    have hpos : 0 < (L' s(u, v) \ used).card := by
      have hsd := Finset.card_sdiff (s := used) (t := L' s(u, v))
      have hint : (used ∩ L' s(u, v)).card ≤ 2 :=
        le_trans (Finset.card_le_card Finset.inter_subset_left) hused
      omega
    obtain ⟨c0, hc0⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_sdiff] at hc0
    refine ⟨fun e => if e = s(u, v) then c0 else cH e, ?_, ?_⟩
    · intro a b₁ b₂ ha₁ ha₂ hne
      dsimp only
      by_cases h1 : s(a, b₁) = s(u, v)
      · have h2 : s(a, b₂) ≠ s(u, v) := sym2_ne_of_eq_of_ne h1 hne ha₁.ne
        rw [if_pos h1, if_neg h2]
        have hH2 : H.Adj a b₂ := (SimpleGraph.deleteEdges_adj).mpr ⟨ha₂, h2⟩
        rw [Sym2.eq_iff] at h1
        intro heq
        apply hc0.2
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨b₂, (SimpleGraph.mem_neighborFinset H a b₂).mpr hH2, heq.symm⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨b₂, (SimpleGraph.mem_neighborFinset H a b₂).mpr hH2, heq.symm⟩)
      · by_cases h2 : s(a, b₂) = s(u, v)
        · rw [if_neg h1, if_pos h2]
          have hH1 : H.Adj a b₁ := (SimpleGraph.deleteEdges_adj).mpr ⟨ha₁, h1⟩
          rw [Sym2.eq_iff] at h2
          intro heq
          apply hc0.2
          rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨b₁, (SimpleGraph.mem_neighborFinset H a b₁).mpr hH1, heq⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨b₁, (SimpleGraph.mem_neighborFinset H a b₁).mpr hH1, heq⟩)
        · rw [if_neg h1, if_neg h2]
          exact hcH_prop a b₁ b₂
            ((SimpleGraph.deleteEdges_adj).mpr ⟨ha₁, h1⟩)
            ((SimpleGraph.deleteEdges_adj).mpr ⟨ha₂, h2⟩) hne
    · intro e he
      dsimp only
      by_cases h1 : e = s(u, v)
      · rw [if_pos h1, h1]; exact hc0.1
      · rw [if_neg h1]
        have heH : e ∈ H.edgeSet := by
          rw [SimpleGraph.edgeSet_deleteEdges]; exact ⟨he, h1⟩
        exact hcH_mem e heH
  · push Not at heasy
    have hdu : H.degree u = 2 := by have := hdegH u; omega
    have hdv1 : H.degree v = 1 := by omega
    obtain ⟨x₁, x₂, hx₁₂, hNu⟩ := Finset.card_eq_two.mp hdu
    obtain ⟨z, hNv⟩ := Finset.card_eq_one.mp hdv1
    set H₀ : SimpleGraph V := H.deleteEdges {s(u, x₁), s(u, x₂)}
    have huv_notH : ¬ H.Adj u v := by simp [H]
    have hux₁ : H.Adj u x₁ := by rw [← SimpleGraph.mem_neighborFinset, hNu]; simp
    have hux₂ : H.Adj u x₂ := by rw [← SimpleGraph.mem_neighborFinset, hNu]; simp
    have hvz : H.Adj v z := by rw [← SimpleGraph.mem_neighborFinset, hNv]; simp
    have hv_ne_x₁ : v ≠ x₁ := fun h => huv_notH (h ▸ hux₁)
    have hv_ne_x₂ : v ≠ x₂ := fun h => huv_notH (h ▸ hux₂)
    have hu_ne_z : u ≠ z := fun h => huv_notH (h ▸ hvz).symm
    have hH₀_deg : ∀ x, H₀.degree x ≤ 2 :=
      fun x => le_trans (degree_le_of_le x (SimpleGraph.deleteEdges_le _)) (hdegH x)
    have hH₀_deg_v : H₀.degree v = 1 := by
      have heq : H₀.neighborFinset v = {z} := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · intro hy
          have hHy : H.Adj v y := (SimpleGraph.deleteEdges_le _ : H₀ ≤ H) hy
          have hmem : y ∈ H.neighborFinset v := (SimpleGraph.mem_neighborFinset H v y).mpr hHy
          rw [hNv] at hmem; exact Finset.mem_singleton.mp hmem
        · rintro rfl
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨hvz, ?_⟩
          intro hmem
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          rcases hmem with h1 | h2
          · rw [Sym2.eq_iff] at h1; rcases h1 with ⟨h, _⟩ | ⟨_, h⟩
            · exact huv.ne h.symm
            · exact hu_ne_z h.symm
          · rw [Sym2.eq_iff] at h2; rcases h2 with ⟨h, _⟩ | ⟨_, h⟩
            · exact huv.ne h.symm
            · exact hu_ne_z h.symm
      change #(H₀.neighborFinset v) = 1
      rw [heq]; simp
    have hH₀_deg_x₁ : H₀.degree x₁ ≤ 1 := by
      have hle : H₀ ≤ H.deleteEdges {s(x₁, u)} := by
        intro a b hab
        rw [SimpleGraph.deleteEdges_adj] at hab ⊢
        refine ⟨hab.1, fun heq => hab.2 ?_⟩
        rw [Set.mem_insert_iff, Set.mem_singleton_iff]
        left; rwa [Sym2.eq_swap] at heq
      have hd1 := degree_deleteEdge_add_one hux₁.symm
      have h1 := degree_le_of_le x₁ hle
      have h2 := hdegH x₁
      omega
    have hH₀_deg_x₂ : H₀.degree x₂ ≤ 1 := by
      have hle : H₀ ≤ H.deleteEdges {s(x₂, u)} := by
        intro a b hab
        rw [SimpleGraph.deleteEdges_adj] at hab ⊢
        refine ⟨hab.1, fun heq => hab.2 ?_⟩
        rw [Set.mem_insert_iff, Set.mem_singleton_iff]
        right; rwa [Sym2.eq_swap] at heq
      have hd1 := degree_deleteEdge_add_one hux₂.symm
      have h1 := degree_le_of_le x₂ hle
      have h2 := hdegH x₂
      omega
    have hnot_both := not_reachable_both_deg_le_one hH₀_deg hH₀_deg_v
      hH₀_deg_x₁ hH₀_deg_x₂ hv_ne_x₁ hv_ne_x₂ hx₁₂
    by_cases hr2 : H₀.Reachable v x₂
    · have hr1 : ¬ H₀.Reachable v x₁ := fun h => hnot_both ⟨h, hr2⟩
      have hNu' : H.neighborFinset u = {x₂, x₁} := by
        rw [hNu]; ext t; simp [or_comm]
      have hH₀_swap : H.deleteEdges {s(u, x₂), s(u, x₁)} = H₀ := by
        congr 1; ext e; simp [or_comm]
      rw [← hH₀_swap] at hr1
      exact color_H_plus_edge_oriented K u v x₂ x₁ z huv h2c L' hL0 hLH hx₁₂.symm hNu' hNv hr1
    · exact color_H_plus_edge_oriented K u v x₁ x₂ z huv h2c L' hL0 hLH hx₁₂ hNu hNv hr2

end HardCaseB

/-! ## Case A: Some Color `a` Appears in Every Edge's List (`F_a = ∅`) -/

section CaseA

private lemma walk_exists_adj_diff {V : Type} {G : SimpleGraph V} {L : Sym2 V → Finset ℕ}
    {a b c d : V} (p : G.Walk a c) (hab : G.Adj a b) (hcd : G.Adj c d)
    (hne : L s(a, b) ≠ L s(c, d)) :
    ∃ v y z : V, G.Adj v y ∧ G.Adj v z ∧ y ≠ z ∧ L s(v, y) ≠ L s(v, z) := by
  induction p generalizing b with
  | nil =>
    have hbd : b ≠ d := fun h => hne (by rw [h])
    exact ⟨_, b, d, hab, hcd, hbd, hne⟩
  | @cons a a' c haa' p' ih =>
    by_cases hstep : L s(a, b) ≠ L s(a, a')
    · have hba' : b ≠ a' := fun h => hstep (by rw [h])
      exact ⟨a, b, a', hab, haa', hba', hstep⟩
    · push Not at hstep
      have hne' : L s(a', a) ≠ L s(c, d) := by
        rw [Sym2.eq_swap, ← hstep]; exact hne
      exact ih haa'.symm hcd hne'

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma all_edges_reachable_of_critical {G : SimpleGraph V}
    (hnot3 : ¬ EdgeColorable G 3)
    (hcrit : ∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) 3)
    {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d) : G.Reachable a c := by
  by_contra hnr
  obtain ⟨c₁, hc₁⟩ := hcrit s(a, b) hab
  obtain ⟨c₂, hc₂⟩ := hcrit s(c, d) hcd
  apply hnot3
  refine ⟨fun e => if ∃ x ∈ e, G.Reachable a x then c₂ e else c₁ e, ?_⟩
  intro x y₁ y₂ h₁ h₂ hne
  dsimp only
  have hiff : ∀ y, G.Adj x y → ((∃ t ∈ s(x, y), G.Reachable a t) ↔ G.Reachable a x) := by
    intro y hxy
    constructor
    · rintro ⟨t, ht, hrt⟩
      simp only [Sym2.mem_iff] at ht
      rcases ht with rfl | rfl
      · exact hrt
      · exact hrt.trans (SimpleGraph.Adj.reachable hxy.symm)
    · intro hrx
      exact ⟨x, by simp, hrx⟩
  by_cases hrx : G.Reachable a x
  · rw [if_pos ((hiff y₁ h₁).mpr hrx), if_pos ((hiff y₂ h₂).mpr hrx)]
    have hne1 : s(x, y₁) ≠ s(c, d) := by
      intro heq
      have hcmem : c ∈ s(x, y₁) := by rw [heq]; simp
      simp only [Sym2.mem_iff] at hcmem
      rcases hcmem with rfl | rfl
      · exact hnr hrx
      · exact hnr (hrx.trans (SimpleGraph.Adj.reachable h₁))
    have hne2 : s(x, y₂) ≠ s(c, d) := by
      intro heq
      have hcmem : c ∈ s(x, y₂) := by rw [heq]; simp
      simp only [Sym2.mem_iff] at hcmem
      rcases hcmem with rfl | rfl
      · exact hnr hrx
      · exact hnr (hrx.trans (SimpleGraph.Adj.reachable h₂))
    exact hc₂ x y₁ y₂
      ((SimpleGraph.deleteEdges_adj).mpr ⟨h₁, hne1⟩)
      ((SimpleGraph.deleteEdges_adj).mpr ⟨h₂, hne2⟩) hne
  · rw [if_neg (mt (hiff y₁ h₁).mp hrx), if_neg (mt (hiff y₂ h₂).mp hrx)]
    have hne1 : s(x, y₁) ≠ s(a, b) := by
      intro heq
      have hamem : a ∈ s(x, y₁) := by rw [heq]; simp
      simp only [Sym2.mem_iff] at hamem
      rcases hamem with rfl | rfl
      · exact hrx SimpleGraph.Reachable.rfl
      · exact hrx (SimpleGraph.Adj.reachable h₁.symm)
    have hne2 : s(x, y₂) ≠ s(a, b) := by
      intro heq
      have hamem : a ∈ s(x, y₂) := by rw [heq]; simp
      simp only [Sym2.mem_iff] at hamem
      rcases hamem with rfl | rfl
      · exact hrx SimpleGraph.Reachable.rfl
      · exact hrx (SimpleGraph.Adj.reachable h₂.symm)
    exact hc₁ x y₁ y₂
      ((SimpleGraph.deleteEdges_adj).mpr ⟨h₁, hne1⟩)
      ((SimpleGraph.deleteEdges_adj).mpr ⟨h₂, hne2⟩) hne

private lemma case_A_pick_color_class {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmax : G.maxDegree = 3) (hnot3 : ¬ EdgeColorable G 3)
    (hdegsum : ∀ u v : V, G.Adj u v → 5 ≤ G.degree u + G.degree v)
    {v w : V} (hvw : G.Adj v w) (hdv_ge : 2 ≤ G.degree v)
    {c : Sym2 V → Fin 3} (hc : IsProperEdgeColoring (G.deleteEdges {s(v, w)}) c) :
    ∃ k : Fin 3,
      ((G.deleteEdges {s(v, w)}).deleteEdges {e | c e = k}).degree v = 1 ∧
      ((G.deleteEdges {s(v, w)}).deleteEdges {e | c e = k}).degree w ≤ 1 := by
  set G' : SimpleGraph V := G.deleteEdges {s(v, w)}
  have hdv_le : G.degree v ≤ 3 := by rw [← hmax]; exact G.degree_le_maxDegree v
  have hdw_le : G.degree w ≤ 3 := by rw [← hmax]; exact G.degree_le_maxDegree w
  have hdw_ge : 2 ≤ G.degree w := by have := hdegsum v w hvw; omega
  have hdv' : G'.degree v + 1 = G.degree v := degree_deleteEdge_add_one hvw
  have hdw' : G'.degree w + 1 = G.degree w := by
    have hswap : G' = G.deleteEdges {s(w, v)} := by simp [G', Sym2.eq_swap]
    have hcongr : G'.degree w = (G.deleteEdges {s(w, v)}).degree w := degree_congr w hswap
    have h1 := degree_deleteEdge_add_one hvw.symm
    omega
  let Sv : Finset (Fin 3) := (G'.neighborFinset v).image (fun x => c s(v, x))
  let Sw : Finset (Fin 3) := (G'.neighborFinset w).image (fun x => c s(w, x))
  have hSv_card : Sv.card = G'.degree v := by
    refine Finset.card_image_of_injOn ?_
    intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hx₁ hx₂
    by_contra hne; exact hc v x₁ x₂ hx₁ hx₂ hne heq
  have hSw_card : Sw.card = G'.degree w := by
    refine Finset.card_image_of_injOn ?_
    intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hx₁ hx₂
    by_contra hne; exact hc w x₁ x₂ hx₁ hx₂ hne heq
  have hSvSw_univ : ∀ j : Fin 3, j ∈ Sv ∨ j ∈ Sw := by
    intro j
    by_contra hnot
    push Not at hnot
    apply hnot3
    refine ⟨fun e => if e = s(v, w) then j else c e, ?_⟩
    intro x a₁ a₂ ha₁ ha₂ hne
    dsimp only
    by_cases h1 : s(x, a₁) = s(v, w)
    · have h2 : s(x, a₂) ≠ s(v, w) := sym2_ne_of_eq_of_ne h1 hne ha₁.ne
      rw [if_pos h1, if_neg h2]
      have hG'2 : G'.Adj x a₂ := (SimpleGraph.deleteEdges_adj).mpr ⟨ha₂, h2⟩
      rw [Sym2.eq_iff] at h1
      intro heq
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot.1 (Finset.mem_image.mpr
          ⟨a₂, (SimpleGraph.mem_neighborFinset G' x a₂).mpr hG'2, heq.symm⟩)
      · exact hnot.2 (Finset.mem_image.mpr
          ⟨a₂, (SimpleGraph.mem_neighborFinset G' x a₂).mpr hG'2, heq.symm⟩)
    · by_cases h2 : s(x, a₂) = s(v, w)
      · rw [if_neg h1, if_pos h2]
        have hG'1 : G'.Adj x a₁ := (SimpleGraph.deleteEdges_adj).mpr ⟨ha₁, h1⟩
        rw [Sym2.eq_iff] at h2
        intro heq
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnot.1 (Finset.mem_image.mpr
            ⟨a₁, (SimpleGraph.mem_neighborFinset G' x a₁).mpr hG'1, heq⟩)
        · exact hnot.2 (Finset.mem_image.mpr
            ⟨a₁, (SimpleGraph.mem_neighborFinset G' x a₁).mpr hG'1, heq⟩)
      · rw [if_neg h1, if_neg h2]
        exact hc x a₁ a₂
          ((SimpleGraph.deleteEdges_adj).mpr ⟨ha₁, h1⟩)
          ((SimpleGraph.deleteEdges_adj).mpr ⟨ha₂, h2⟩) hne
  have hdeg_del : ∀ (x : V) (k : Fin 3),
      (G'.deleteEdges {e | c e = k}).degree x =
        if k ∈ (G'.neighborFinset x).image (fun t => c s(x, t)) then
          G'.degree x - 1
        else G'.degree x := by
    intro x k
    have hnb : (G'.deleteEdges {e | c e = k}).neighborFinset x =
        (G'.neighborFinset x).filter (fun t => c s(x, t) ≠ k) := by
      ext t; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj]
    change #((G'.deleteEdges {e | c e = k}).neighborFinset x) = _
    rw [hnb]
    by_cases hk : k ∈ (G'.neighborFinset x).image (fun t => c s(x, t))
    · rw [if_pos hk]
      obtain ⟨t₀, ht₀_mem, ht₀_col⟩ := Finset.mem_image.mp hk
      have hfilt : (G'.neighborFinset x).filter (fun t => c s(x, t) ≠ k) =
          (G'.neighborFinset x).erase t₀ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨ht, hne⟩; exact ⟨fun heq => hne (by rw [heq, ht₀_col]), ht⟩
        · rintro ⟨hne, ht⟩
          refine ⟨ht, fun heq => hne ?_⟩
          rw [SimpleGraph.mem_neighborFinset] at ht ht₀_mem
          by_contra hne'
          exact hc x t t₀ ht ht₀_mem hne' (heq.trans ht₀_col.symm)
      rw [hfilt, Finset.card_erase_of_mem ht₀_mem]; rfl
    · rw [if_neg hk]
      have hfilt : (G'.neighborFinset x).filter (fun t => c s(x, t) ≠ k) = G'.neighborFinset x := by
        rw [Finset.filter_eq_self]
        intro t ht heq; exact hk (Finset.mem_image.mpr ⟨t, ht, heq⟩)
      rw [hfilt]; rfl
  by_cases hv2 : G.degree v = 2
  · have hSv1 : Sv.card = 1 := by omega
    have hnot_all : ∃ k : Fin 3, k ∉ Sv := by
      by_contra hall; push Not at hall
      have huniv : Sv = Finset.univ := by ext k; simp [hall k]
      rw [huniv] at hSv1; simp at hSv1
    obtain ⟨k, hk_not⟩ := hnot_all
    have hk_w : k ∈ Sw := (hSvSw_univ k).resolve_left hk_not
    refine ⟨k, ?_, ?_⟩
    · rw [hdeg_del v k, if_neg hk_not]; omega
    · rw [hdeg_del w k, if_pos hk_w]; omega
  · have hv3 : G.degree v = 3 := by omega
    have hSv2 : Sv.card = 2 := by omega
    by_cases hw2 : G.degree w = 2
    · obtain ⟨k, hk_v⟩ := Finset.card_pos.mp (by omega : 0 < Sv.card)
      refine ⟨k, ?_, ?_⟩
      · rw [hdeg_del v k, if_pos hk_v]; omega
      · rw [hdeg_del w k]; split_ifs <;> omega
    · have hw3 : G.degree w = 3 := by omega
      have hSw2 : Sw.card = 2 := by omega
      have hinter : 0 < (Sv ∩ Sw).card := by
        have hu : (Sv ∪ Sw).card ≤ 3 :=
          le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
        have hs := Finset.card_union_add_card_inter Sv Sw
        omega
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hinter
      rw [Finset.mem_inter] at hk
      refine ⟨k, ?_, ?_⟩
      · rw [hdeg_del v k, if_pos hk.1]; omega
      · rw [hdeg_del w k, if_pos hk.2]; omega

private lemma case_A_color_in_all_lists {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmax : G.maxDegree = 3)
    (hnot3 : ¬ EdgeColorable G 3)
    (hcrit : ∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) 3)
    (hdegsum : ∀ u v : V, G.Adj u v → 5 ≤ G.degree u + G.degree v)
    (L : Sym2 V → Finset ℕ) (hL3 : ∀ e ∈ G.edgeSet, (L e).card = 3)
    (hU4 : (Finset.univ.biUnion (fun e : G.edgeSet => L e.val)).card = 4)
    (a : ℕ) (ha_all : ∀ e ∈ G.edgeSet, a ∈ L e) :
    ∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e := by
  have hnonconst : ∃ e₁ ∈ G.edgeSet, ∃ e₂ ∈ G.edgeSet, L e₁ ≠ L e₂ := by
    by_contra hconst
    push Not at hconst
    by_cases hemp : G.edgeFinset.Nonempty
    · obtain ⟨e₀, he₀⟩ := hemp
      rw [SimpleGraph.mem_edgeFinset] at he₀
      have hsub : (Finset.univ.biUnion (fun e : G.edgeSet => L e.val)) ⊆ L e₀ := by
        intro x hx
        rw [Finset.mem_biUnion] at hx
        rcases hx with ⟨⟨e, he⟩, _, hxe⟩
        rw [hconst e he e₀ he₀] at hxe; exact hxe
      have hle := Finset.card_le_card hsub
      have h3 := hL3 e₀ he₀
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : (Finset.univ.biUnion (fun e : G.edgeSet => L e.val)) = ∅ := by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_exists]
        rintro ⟨e, he⟩
        have hm : e ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr he
        rw [hemp] at hm; exact False.elim (Finset.notMem_empty _ hm)
      rw [h0] at hU4; simp at hU4
  rcases hnonconst with ⟨e₁, he₁, e₂, he₂, hLne⟩
  have hadj_diff : ∃ v y z : V, G.Adj v y ∧ G.Adj v z ∧ y ≠ z ∧ L s(v, y) ≠ L s(v, z) := by
    induction e₁ using Sym2.ind with | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with | _ x₂ y₂ =>
        obtain ⟨p⟩ := all_edges_reachable_of_critical hnot3 hcrit he₁ he₂
        exact walk_exists_adj_diff p he₁ he₂ hLne
  rcases hadj_diff with ⟨v, y, z, hvy, hvz, hyz, hLyz⟩
  have hdv_le : G.degree v ≤ 3 := by rw [← hmax]; exact G.degree_le_maxDegree v
  have hdv_ge : 2 ≤ G.degree v := by
    have hsub : ({y, z} : Finset V) ⊆ G.neighborFinset v := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rw [SimpleGraph.mem_neighborFinset]
      rcases ht with rfl | rfl <;> assumption
    calc
      2 = #({y, z} : Finset V) := (Finset.card_pair hyz).symm
      _ ≤ #(G.neighborFinset v) := Finset.card_le_card hsub
  have hex_w : ∃ w : V, G.Adj v w ∧ ∀ u', G.Adj v u' → u' ≠ w → L s(v, w) ≠ L s(v, u') := by
    by_cases h3 : ∃ t : V, G.Adj v t ∧ t ≠ y ∧ t ≠ z
    · rcases h3 with ⟨t, hvt, hty, htz⟩
      have hNv : G.neighborFinset v = {y, z, t} := by
        have hsub : ({y, z, t} : Finset V) ⊆ G.neighborFinset v := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [SimpleGraph.mem_neighborFinset]
          rcases hx with rfl | rfl | rfl <;> assumption
        have hc3 : #({y, z, t} : Finset V) = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair htz.symm]
          simp [hyz, hty.symm]
        exact (Finset.eq_of_subset_of_card_le hsub (by change G.degree v ≤ _; omega)).symm
      have hmem_tri : ∀ u', G.Adj v u' → u' = y ∨ u' = z ∨ u' = t := by
        intro u' hu'
        have hm : u' ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u').mpr hu'
        rw [hNv] at hm; simpa using hm
      by_cases htyL : L s(v, t) = L s(v, y)
      · refine ⟨z, hvz, fun u' hu' hne => ?_⟩
        rcases hmem_tri u' hu' with rfl | rfl | rfl
        · exact hLyz.symm
        · exact absurd rfl hne
        · rw [htyL]; exact hLyz.symm
      · by_cases htzL : L s(v, t) = L s(v, z)
        · refine ⟨y, hvy, fun u' hu' hne => ?_⟩
          rcases hmem_tri u' hu' with rfl | rfl | rfl
          · exact absurd rfl hne
          · exact hLyz
          · rw [htzL]; exact hLyz
        · refine ⟨t, hvt, fun u' hu' hne => ?_⟩
          rcases hmem_tri u' hu' with rfl | rfl | rfl
          · exact htyL
          · exact htzL
          · exact absurd rfl hne
    · push Not at h3
      refine ⟨y, hvy, fun u' hu' hne => ?_⟩
      have hu'z : u' = z := by
        by_contra hne'
        exact absurd (h3 u' hu' hne) hne'
      rw [hu'z]; exact hLyz
  rcases hex_w with ⟨w, hvw, hw_diff⟩
  obtain ⟨c, hc⟩ := hcrit s(v, w) hvw
  obtain ⟨k, hHv1, hHw1⟩ := case_A_pick_color_class hmax hnot3 hdegsum hvw hdv_ge hc
  set G' : SimpleGraph V := G.deleteEdges {s(v, w)}
  set H : SimpleGraph V := G'.deleteEdges {e | c e = k}
  have hH_le_G' : H ≤ G' := SimpleGraph.deleteEdges_le _
  have hH_le_G : H ≤ G := hH_le_G'.trans (SimpleGraph.deleteEdges_le _)
  obtain ⟨u', hu'⟩ := Finset.card_eq_one.mp hHv1
  have hH_vu' : H.Adj v u' := by rw [← SimpleGraph.mem_neighborFinset, hu']; simp
  have hG_vu' : G.Adj v u' := hH_le_G hH_vu'
  have hu'_ne_w : u' ≠ w := by
    intro heq
    have hvw' : G'.Adj v w := heq ▸ hH_le_G' hH_vu'
    exact ((SimpleGraph.deleteEdges_adj).mp hvw').2 rfl
  let L' : Sym2 V → Finset ℕ := fun e => (L e).erase a
  have hL'_card : ∀ e ∈ G.edgeSet, (L' e).card = 2 := by
    intro e he
    have h3 := hL3 e he
    have hm := ha_all e he
    simp only [L', Finset.card_erase_of_mem hm]; omega
  have hL'_ne : L' s(v, w) ≠ L' s(v, u') := by
    intro heq
    apply hw_diff u' hG_vu' hu'_ne_w
    have hm1 := ha_all s(v, w) hvw
    have hm2 := ha_all s(v, u') hG_vu'
    simp only [L'] at heq
    rw [← Finset.insert_erase hm1, ← Finset.insert_erase hm2, heq]
  have hex_x : ∃ x ∈ L' s(v, w), x ∉ L' s(v, u') := by
    by_contra hsub
    push Not at hsub
    exact hL'_ne (Finset.eq_of_subset_of_card_le hsub
      (by rw [hL'_card s(v, w) hvw, hL'_card s(v, u') hG_vu']))
  rcases hex_x with ⟨x, hx_in, hx_out⟩
  have hx_ne_a : x ≠ a := (Finset.mem_erase.mp hx_in).1
  let L'' : Sym2 V → Finset ℕ := fun e => if w ∈ e then (L' e).erase x else L' e
  obtain ⟨cH, hcH_prop, hcH_mem⟩ :=
    pinned_leaf_list_color H (edgeColorable_two_of_delete_colorClass hc k) w hHw1 L''
      (fun e he hwe => by
        have h2 := hL'_card e (mem_edgeSet_of_le hH_le_G he)
        have her := Finset.pred_card_le_card_erase (s := L' e) (a := x)
        simp only [L'', if_pos hwe]; omega)
      (fun e he hwe => by
        simp only [L'', if_neg hwe]; rw [hL'_card e (mem_edgeSet_of_le hH_le_G he)])
  let col : Sym2 V → ℕ := fun e => if e = s(v, w) then x else if e ∈ H.edgeSet then cH e else a
  have hH_col_ne_a : ∀ e ∈ H.edgeSet, cH e ≠ a := by
    intro e he
    have hcm := hcH_mem e he
    have hsub : L'' e ⊆ L' e := by
      by_cases hwe : w ∈ e
      · simp [L'', if_pos hwe, Finset.erase_subset]
      · simp [L'', if_neg hwe]
    exact (Finset.mem_erase.mp (hsub hcm)).1
  have hcol_vw : ∀ {p q₁ q₂}, G.Adj p q₁ → G.Adj p q₂ → q₁ ≠ q₂ →
      s(p, q₁) = s(v, w) → col s(p, q₁) ≠ col s(p, q₂) := by
    intro p q₁ q₂ hq₁ hq₂ hne h1
    have h2 : s(p, q₂) ≠ s(v, w) := sym2_ne_of_eq_of_ne h1 hne hq₁.ne
    simp only [col, if_pos h1, if_neg h2]
    by_cases hH2 : s(p, q₂) ∈ H.edgeSet
    · rw [if_pos hH2]
      rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨hpv, _⟩ | ⟨hpw, _⟩
      · subst p
        have hq₂_u' : q₂ = u' := by
          have hm : q₂ ∈ H.neighborFinset v := (SimpleGraph.mem_neighborFinset H v q₂).mpr hH2
          rw [hu'] at hm; exact Finset.mem_singleton.mp hm
        rw [hq₂_u']
        have hcm := hcH_mem s(v, u') (hq₂_u' ▸ hH2)
        have hsub : L'' s(v, u') ⊆ L' s(v, u') := by
          by_cases hwe : w ∈ s(v, u')
          · simp only [L'', if_pos hwe]; exact Finset.erase_subset _ _
          · simp only [L'', if_neg hwe]; exact Finset.Subset.refl _
        intro heq; rw [← heq] at hcm; exact hx_out (hsub hcm)
      · subst p
        have hcm := hcH_mem s(w, q₂) hH2
        simp [L''] at hcm
        exact Ne.symm hcm.1
    · rw [if_neg hH2]; exact hx_ne_a
  refine ⟨col, ?_, ?_⟩
  · intro p q₁ q₂ hq₁ hq₂ hne
    by_cases h1 : s(p, q₁) = s(v, w)
    · exact hcol_vw hq₁ hq₂ hne h1
    · by_cases h2 : s(p, q₂) = s(v, w)
      · exact (hcol_vw hq₂ hq₁ hne.symm h2).symm
      · simp only [col, if_neg h1, if_neg h2]
        by_cases hH1 : s(p, q₁) ∈ H.edgeSet
        · by_cases hH2 : s(p, q₂) ∈ H.edgeSet
          · rw [if_pos hH1, if_pos hH2]; exact hcH_prop p q₁ q₂ hH1 hH2 hne
          · rw [if_pos hH1, if_neg hH2]; exact hH_col_ne_a s(p, q₁) hH1
        · by_cases hH2 : s(p, q₂) ∈ H.edgeSet
          · rw [if_neg hH1, if_pos hH2]; exact (hH_col_ne_a s(p, q₂) hH2).symm
          · have hG'1 : G'.Adj p q₁ := (SimpleGraph.deleteEdges_adj).mpr ⟨hq₁, h1⟩
            have hG'2 : G'.Adj p q₂ := (SimpleGraph.deleteEdges_adj).mpr ⟨hq₂, h2⟩
            have hc1 : c s(p, q₁) = k := by
              by_contra hne_k
              exact hH1 ((SimpleGraph.deleteEdges_adj).mpr ⟨hG'1, hne_k⟩)
            have hc2 : c s(p, q₂) = k := by
              by_contra hne_k
              exact hH2 ((SimpleGraph.deleteEdges_adj).mpr ⟨hG'2, hne_k⟩)
            exact absurd (hc1.trans hc2.symm) (hc p q₁ q₂ hG'1 hG'2 hne)
  · intro e he
    by_cases h1 : e = s(v, w)
    · simp only [col, h1]; exact Finset.mem_of_mem_erase hx_in
    · simp only [col, if_neg h1]
      by_cases hH : e ∈ H.edgeSet
      · rw [if_pos hH]
        have hcm := hcH_mem e hH
        have hsub : L'' e ⊆ L' e := by
          by_cases hwe : w ∈ e
          · simp [L'', if_pos hwe, Finset.erase_subset]
          · simp [L'', if_neg hwe]
        exact Finset.mem_of_mem_erase (hsub hcm)
      · rw [if_neg hH]; exact ha_all e he

end CaseA

/-! ## Case B Top-Level Wrapper -/

section CaseBWrapper

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma case_B_small_forbidden {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmax : G.maxDegree = 3)
    (hnot3 : ¬ EdgeColorable G 3)
    (hcrit : ∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) 3)
    (L : Sym2 V → Finset ℕ) (hL3 : ∀ e ∈ G.edgeSet, (L e).card = 3)
    (U : Finset ℕ) (hU_def : U = Finset.univ.biUnion (fun e : G.edgeSet => L e.val))
    (hU4 : U.card = 4)
    (a : ℕ) (haU : a ∈ U)
    (hFa_le : (G.edgeFinset.filter (fun e => a ∉ L e)).card ≤ 3)
    (u₀ v₀ : V) (huv₀ : G.Adj u₀ v₀) (ha_not_e₀ : a ∉ L s(u₀, v₀)) :
    ∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e := by
  let Fa : Finset (Sym2 V) := G.edgeFinset.filter (fun e => a ∉ L e)
  have hFa_card : #Fa ≤ 3 := hFa_le
  have he₀_Fa : s(u₀, v₀) ∈ Fa :=
    Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr huv₀, ha_not_e₀⟩
  obtain ⟨c, hc⟩ := hcrit s(u₀, v₀) huv₀
  have hlt3 : #((Fa.erase s(u₀, v₀)).image c) < 3 := by
    calc
      #((Fa.erase s(u₀, v₀)).image c) ≤ #(Fa.erase s(u₀, v₀)) := Finset.card_image_le
      _ = #Fa - 1 := Finset.card_erase_of_mem he₀_Fa
      _ < 3 := by omega
  have hex_k : ∃ k : Fin 3, k ∉ (Fa.erase s(u₀, v₀)).image c := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin 3)) ⊆ (Fa.erase s(u₀, v₀)).image c := fun k _ => hall k
    have := Finset.card_le_card hsub
    simp at this; omega
  obtain ⟨k, hk_not⟩ := hex_k
  let G' : SimpleGraph V := G.deleteEdges {s(u₀, v₀)}
  let M : Set (Sym2 V) := {e | e ∈ G'.edgeSet ∧ c e = k}
  let K : SimpleGraph V := G.deleteEdges M
  have hM_in_L : ∀ e ∈ M, a ∈ L e := by
    rintro e ⟨heG', hce⟩
    have heG : e ∈ G.edgeSet := mem_edgeSet_of_le (SimpleGraph.deleteEdges_le _) heG'
    have he_ne : e ≠ s(u₀, v₀) := by
      rw [SimpleGraph.edgeSet_deleteEdges] at heG'; exact heG'.2
    by_contra hnot
    have hmF : e ∈ Fa.erase s(u₀, v₀) :=
      Finset.mem_erase.mpr
        ⟨he_ne, Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr heG, hnot⟩⟩
    exact hk_not (Finset.mem_image.mpr ⟨e, hmF, hce⟩)
  have hK_uv₀ : K.Adj u₀ v₀ := by
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨huv₀, ?_⟩
    rintro ⟨heG', _⟩
    rw [SimpleGraph.edgeSet_deleteEdges] at heG'
    exact heG'.2 rfl
  have hK_del : K.deleteEdges {s(u₀, v₀)} = G'.deleteEdges {e | c e = k} := by
    ext x y
    simp only [K, G', M, SimpleGraph.deleteEdges_adj, SimpleGraph.mem_edgeSet,
      Set.mem_ofPred_eq, Set.mem_singleton_iff]
    tauto
  have h2c : EdgeColorable (K.deleteEdges {s(u₀, v₀)}) 2 := by
    rw [hK_del]; exact edgeColorable_two_of_delete_colorClass hc k
  have hk_inc : (∃ w, G'.Adj u₀ w ∧ c s(u₀, w) = k) ∨ (∃ w, G'.Adj v₀ w ∧ c s(v₀, w) = k) := by
    by_contra hnone
    push Not at hnone
    apply hnot3
    refine ⟨fun e => if e = s(u₀, v₀) then k else c e, ?_⟩
    intro x a₁ a₂ ha₁ ha₂ hne
    dsimp only
    by_cases h1 : s(x, a₁) = s(u₀, v₀)
    · have h2 : s(x, a₂) ≠ s(u₀, v₀) := sym2_ne_of_eq_of_ne h1 hne ha₁.ne
      rw [if_pos h1, if_neg h2]
      have hG'2 : G'.Adj x a₂ := (SimpleGraph.deleteEdges_adj).mpr ⟨ha₂, h2⟩
      rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hnone.1 a₂ hG'2).symm
      · exact (hnone.2 a₂ hG'2).symm
    · by_cases h2 : s(x, a₂) = s(u₀, v₀)
      · rw [if_neg h1, if_pos h2]
        have hG'1 : G'.Adj x a₁ := (SimpleGraph.deleteEdges_adj).mpr ⟨ha₁, h1⟩
        rw [Sym2.eq_iff] at h2
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnone.1 a₁ hG'1
        · exact hnone.2 a₁ hG'1
      · rw [if_neg h1, if_neg h2]
        exact hc x a₁ a₂
          ((SimpleGraph.deleteEdges_adj).mpr ⟨ha₁, h1⟩)
          ((SimpleGraph.deleteEdges_adj).mpr ⟨ha₂, h2⟩) hne
  have hdeg_le_one_of_k : ∀ {x : V}, G'.degree x ≤ 2 →
      (∃ w, G'.Adj x w ∧ c s(x, w) = k) →
      (K.deleteEdges {s(u₀, v₀)}).degree x ≤ 1 := by
    rintro x hdx ⟨w, hxw, hcw⟩
    have hle : G'.deleteEdges {e | c e = k} ≤ G'.deleteEdges {s(x, w)} := by
      intro p q hpq
      rw [SimpleGraph.deleteEdges_adj] at hpq ⊢
      refine ⟨hpq.1, fun heq => hpq.2 ?_⟩
      change c s(p, q) = k
      rw [heq, hcw]
    calc
      (K.deleteEdges {s(u₀, v₀)}).degree x
          = (G'.deleteEdges {e | c e = k}).degree x := degree_congr x hK_del
      _ ≤ (G'.deleteEdges {s(x, w)}).degree x := degree_le_of_le x hle
      _ ≤ 1 := by have hd1 := degree_deleteEdge_add_one hxw; omega
  have hG'u₀ : G'.degree u₀ ≤ 2 := by
    have hd1 : (G.deleteEdges {s(u₀, v₀)}).degree u₀ + 1 = G.degree u₀ :=
      degree_deleteEdge_add_one huv₀
    have hle : G.degree u₀ ≤ 3 := by rw [← hmax]; exact G.degree_le_maxDegree u₀
    have hcongr : G'.degree u₀ = (G.deleteEdges {s(u₀, v₀)}).degree u₀ := degree_congr u₀ rfl
    omega
  have hG'v₀ : G'.degree v₀ ≤ 2 := by
    have hswap : G' = G.deleteEdges {s(v₀, u₀)} := by simp [G', Sym2.eq_swap]
    have hcongr : G'.degree v₀ = (G.deleteEdges {s(v₀, u₀)}).degree v₀ := degree_congr v₀ hswap
    have hd1 := degree_deleteEdge_add_one huv₀.symm
    have hle : G.degree v₀ ≤ 3 := by rw [← hmax]; exact G.degree_le_maxDegree v₀
    omega
  let L' : Sym2 V → Finset ℕ := fun e => (L e).erase a
  have hL'e₀_eq : L' s(u₀, v₀) = U.erase a := by
    have hsub : L s(u₀, v₀) ⊆ U.erase a := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨fun h => ha_not_e₀ (h ▸ hx), ?_⟩
      rw [hU_def]
      exact Finset.mem_biUnion.mpr ⟨⟨s(u₀, v₀), huv₀⟩, Finset.mem_univ _, hx⟩
    have hcard_eq : (U.erase a).card = 3 := by
      rw [Finset.card_erase_of_mem haU, hU4]
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard_eq, hL3 s(u₀, v₀) huv₀])
    simp only [L', Finset.erase_eq_of_notMem ha_not_e₀, heq]
  have hL'0_card : (L' s(u₀, v₀)).card = 3 := by
    rw [hL'e₀_eq, Finset.card_erase_of_mem haU, hU4]
  have hL'H : ∀ e ∈ (K.deleteEdges {s(u₀, v₀)}).edgeSet,
      2 ≤ (L' e).card ∧ L' e ⊆ L' s(u₀, v₀) := by
    intro e he
    have heG : e ∈ G.edgeSet :=
      mem_edgeSet_of_le ((SimpleGraph.deleteEdges_le _).trans (SimpleGraph.deleteEdges_le _)) he
    refine ⟨?_, ?_⟩
    · have h3 := hL3 e heG
      have her := Finset.pred_card_le_card_erase (s := L e) (a := a)
      simp only [L']; omega
    · rw [hL'e₀_eq]
      intro x hx
      rw [Finset.mem_erase] at hx ⊢
      refine ⟨hx.1, ?_⟩
      rw [hU_def]
      exact Finset.mem_biUnion.mpr ⟨⟨e, heG⟩, Finset.mem_univ _, hx.2⟩
  have hcK_ex : ∃ cK : Sym2 V → ℕ, IsProperEdgeColoring K cK ∧ ∀ e ∈ K.edgeSet, cK e ∈ L' e := by
    rcases hk_inc with hku | hkv
    · have hswap : K.deleteEdges {s(v₀, u₀)} = K.deleteEdges {s(u₀, v₀)} := by
        simp [Sym2.eq_swap]
      have hdu1 : (K.deleteEdges {s(v₀, u₀)}).degree u₀ ≤ 1 :=
        calc
          (K.deleteEdges {s(v₀, u₀)}).degree u₀
              = (K.deleteEdges {s(u₀, v₀)}).degree u₀ := degree_congr u₀ hswap
          _ ≤ 1 := hdeg_le_one_of_k hG'u₀ hku
      have h2c' : EdgeColorable (K.deleteEdges {s(v₀, u₀)}) 2 := by rwa [hswap]
      have hL'0' : (L' s(v₀, u₀)).card = 3 := by rw [Sym2.eq_swap]; exact hL'0_card
      have hL'H' : ∀ e ∈ (K.deleteEdges {s(v₀, u₀)}).edgeSet,
          2 ≤ (L' e).card ∧ L' e ⊆ L' s(v₀, u₀) := by
        intro e he; rw [Sym2.eq_swap]; exact hL'H e (by rwa [← hswap])
      exact color_H_plus_edge K v₀ u₀ hK_uv₀.symm h2c'
        (by convert hdu1) L' hL'0' hL'H'
    · exact color_H_plus_edge K u₀ v₀ hK_uv₀ h2c
        (by convert hdeg_le_one_of_k hG'v₀ hkv) L' hL'0_card hL'H
  rcases hcK_ex with ⟨cK, hcK_prop, hcK_mem⟩
  refine ⟨fun e => if e ∈ M then a else cK e, ?_, ?_⟩
  · intro x y₁ y₂ h₁ h₂ hne
    dsimp only
    by_cases hm1 : s(x, y₁) ∈ M
    · by_cases hm2 : s(x, y₂) ∈ M
      · exact absurd (hm1.2.trans hm2.2.symm) (hc x y₁ y₂ hm1.1 hm2.1 hne)
      · rw [if_pos hm1, if_neg hm2]
        have hK2 : K.Adj x y₂ := (SimpleGraph.deleteEdges_adj).mpr ⟨h₂, hm2⟩
        exact (Finset.mem_erase.mp (hcK_mem s(x, y₂) hK2)).1.symm
    · by_cases hm2 : s(x, y₂) ∈ M
      · rw [if_neg hm1, if_pos hm2]
        have hK1 : K.Adj x y₁ := (SimpleGraph.deleteEdges_adj).mpr ⟨h₁, hm1⟩
        exact (Finset.mem_erase.mp (hcK_mem s(x, y₁) hK1)).1
      · rw [if_neg hm1, if_neg hm2]
        exact hcK_prop x y₁ y₂
          ((SimpleGraph.deleteEdges_adj).mpr ⟨h₁, hm1⟩)
          ((SimpleGraph.deleteEdges_adj).mpr ⟨h₂, hm2⟩) hne
  · intro e he
    dsimp only
    by_cases hm : e ∈ M
    · rw [if_pos hm]; exact hM_in_L e hm
    · rw [if_neg hm]
      have hK : e ∈ K.edgeSet := by
        rw [SimpleGraph.edgeSet_deleteEdges]; exact ⟨he, hm⟩
      exact Finset.mem_of_mem_erase (hcK_mem e hK)

end CaseBWrapper

end MoharSmallOrderProof

/-! ## Main Theorem: `OMA.solution` (root-qualified) -/

open OMA.S_opg_list_colorings_of_edge_critical_graphs Finset MoharSmallOrderProof
open scoped Classical

theorem OMA.solution : OMA.R_opg_list_colorings_of_edge_critical_graphs_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro V _ _ G _ hcardV hmax hnot3 hcrit hdegsum hlow L hL3 _ hU4 _ _
  set U : Finset ℕ := Finset.univ.biUnion (fun e : G.edgeSet => L e.val)
  have hE_le : #G.edgeFinset ≤ 14 := by
    rcases hlow with ⟨u₀, _, _, hu₀⟩
    have hsum : ∑ x : V, G.degree x ≤ 29 := by
      have hsplit : ∑ x : V, G.degree x =
          G.degree u₀ + ∑ x ∈ Finset.univ.erase u₀, G.degree x :=
        (Finset.add_sum_erase Finset.univ (fun x => G.degree x) (Finset.mem_univ u₀)).symm
      rw [hsplit]
      have hrest : ∑ x ∈ Finset.univ.erase u₀, G.degree x ≤
          (Finset.univ.erase u₀).card * 3 := by
        calc
          ∑ x ∈ Finset.univ.erase u₀, G.degree x
              ≤ ∑ _x ∈ Finset.univ.erase u₀, 3 :=
            Finset.sum_le_sum fun x _ => by rw [← hmax]; exact G.degree_le_maxDegree x
          _ = (Finset.univ.erase u₀).card * 3 := by simp
      have hcerase : (Finset.univ.erase u₀).card = Fintype.card V - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ]
      omega
    have h2E := G.sum_degrees_eq_twice_card_edges
    omega
  let F : ℕ → Finset (Sym2 V) := fun a => G.edgeFinset.filter (fun e => a ∉ L e)
  have hsum_F : ∑ a ∈ U, #(F a) = #G.edgeFinset := by
    have h1 : ∀ a ∈ U, #(F a) = ∑ e ∈ G.edgeFinset, if a ∉ L e then 1 else 0 := by
      intro a _; simp [F, Finset.card_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ e ∈ G.edgeFinset, (∑ a ∈ U, if a ∉ L e then 1 else 0) = 1 := by
      intro e he
      rw [← Finset.card_filter]
      have he' : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he
      have hsub : L e ⊆ U := by
        intro x hx
        exact Finset.mem_biUnion.mpr ⟨⟨e, he'⟩, Finset.mem_univ _, hx⟩
      have hfilt : U.filter (fun a => a ∉ L e) = U \ L e := by
        ext a; simp [Finset.mem_sdiff]
      rw [hfilt, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hU4, hL3 e he']
    rw [Finset.sum_congr rfl h2]
    simp
  have hex_a : ∃ a ∈ U, #(F a) ≤ 3 := by
    by_contra hall
    push Not at hall
    have h16 : 16 ≤ ∑ a ∈ U, #(F a) := by
      calc
        16 = U.card * 4 := by rw [hU4]
        _ = ∑ _a ∈ U, 4 := by simp
        _ ≤ ∑ a ∈ U, #(F a) := Finset.sum_le_sum fun a ha => hall a ha
    omega
  rcases hex_a with ⟨a, haU, hFa_le⟩
  by_cases hFa0 : #(F a) = 0
  · have ha_all : ∀ e ∈ G.edgeSet, a ∈ L e := by
      intro e he
      by_contra hnot
      have hmem : e ∈ F a := Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr he, hnot⟩
      have hpos := Finset.card_pos.mpr ⟨e, hmem⟩
      omega
    exact case_A_color_in_all_lists hmax hnot3 hcrit hdegsum L hL3 hU4 a ha_all
  · have hFa_pos : 0 < #(F a) := by omega
    obtain ⟨e₀, he₀_Fa⟩ := Finset.card_pos.mp hFa_pos
    have he₀_mem : e₀ ∈ G.edgeSet ∧ a ∉ L e₀ := by
      have hm := Finset.mem_filter.mp he₀_Fa
      exact ⟨SimpleGraph.mem_edgeFinset.mp hm.1, hm.2⟩
    induction e₀ using Sym2.ind with | _ u₀ v₀ =>
      exact case_B_small_forbidden hmax hnot3 hcrit L hL3 U rfl hU4 a haU hFa_le
        u₀ v₀ he₀_mem.1 he₀_mem.2
