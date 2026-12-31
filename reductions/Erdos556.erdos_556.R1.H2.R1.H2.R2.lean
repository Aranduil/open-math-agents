import OMAReductions.R_Erdos556_erdos_556_R1_H2_R1
import Mathlib

-- Reduction Erdos556.erdos_556.R1.H2.R1.H2.R2 of step Erdos556.erdos_556.R1.H2.R1.H2
-- Splits R_3(C_7) <= 25 into four independent sub-lemmas:
--   H1: D6 (C_7-free graph on S subset Fin 25 with min degree >= 6 in S is bipartite on S)
--   H2: Theorem P (no P_5 bipartite miss bound) + CorB14 (14-vertex 45-edge C_7-free is bipartite) + T13
--   H3: Lemma B (5-core with 7 <= |P| <= |Q| <= 12)
--   H4: G4 (5-core with |P| = 6 <= |Q| <= 12)

namespace OMA.R_Erdos556_erdos_556_R1_H2_R1_H2_R2

open SimpleGraph
open scoped SimpleGraph
open Classical

def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) (S : Finset (Fin 25)), ¬ cycleGraph 7 ⊑ G →
    (∀ v ∈ S, 6 ≤ (S.filter (G.Adj v)).card) →
    ∃ col : Fin 25 → Bool, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → col u ≠ col v

def H2 : Prop :=
  (∀ (G : SimpleGraph (Fin 25)) (U V : Finset (Fin 25)), Disjoint U V →
    (∀ u ∈ U, ∀ u' ∈ U, ¬ G.Adj u u') → (∀ v ∈ V, ∀ v' ∈ V, ¬ G.Adj v v') →
    (∀ w ∈ U ∪ V, 3 ≤ ((U ∪ V).filter (G.Adj w)).card) →
    ∀ x ∈ U, ∀ y ∈ V,
      (¬ ∃ b1 a1 b2 a2, b1 ∈ V ∧ a1 ∈ U ∧ b2 ∈ V ∧ a2 ∈ U ∧ a1 ≠ x ∧ a2 ≠ x ∧ a1 ≠ a2 ∧
        b1 ≠ y ∧ b2 ≠ y ∧ b1 ≠ b2 ∧ G.Adj x b1 ∧ G.Adj b1 a1 ∧ G.Adj a1 b2 ∧ G.Adj b2 a2 ∧
        G.Adj a2 y) →
      3 * (U.card + V.card) ≤ 19 + (U.card * V.card - ((U ×ˢ V).filter (fun p => G.Adj p.1 p.2)).card)) ∧
  (∀ (G : SimpleGraph (Fin 25)) (S : Finset (Fin 25)), ¬ cycleGraph 7 ⊑ G →
    S.card = 14 → 90 ≤ ∑ v ∈ S, (S.filter (G.Adj v)).card →
    ∃ col : Fin 25 → Bool, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → col u ≠ col v) ∧
  (∀ (R B Gr : SimpleGraph (Fin 25)), ¬ cycleGraph 7 ⊑ B → ¬ cycleGraph 7 ⊑ Gr →
    ∀ (S : Finset (Fin 25)), S.card = 13 →
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ Gr.Adj u v) →
    (∑ v ∈ S, (S.filter (R.Adj v)).card) ≤ 6 → False)

def H3 : Prop :=
  ∀ c : Fin 3 → SimpleGraph (Fin 25), (⊤ : SimpleGraph (Fin 25)).IsEdgeColouring c →
    (∀ i, ¬ cycleGraph 7 ⊑ c i) → ∀ i (P Q : Finset (Fin 25)) (L : List (Fin 25)),
    (Disjoint P Q ∧ P.card ≤ Q.card ∧ Q.card ≤ 12 ∧
      (∀ u ∈ P, ∀ u' ∈ P, ¬ (c i).Adj u u') ∧ (∀ v ∈ Q, ∀ v' ∈ Q, ¬ (c i).Adj v v') ∧
      (∀ w ∈ P ∪ Q, 5 ≤ ((P ∪ Q).filter ((c i).Adj w)).card) ∧
      P.card * Q.card + 3 ≤ ((P ×ˢ Q).filter (fun p => (c i).Adj p.1 p.2)).card +
        (P.card - 5) * (Q.card - 5) ∧
      100 ≤ (c i).edgeFinset.card ∧
      L.Nodup ∧ (∀ v, v ∈ L ↔ v ∉ P ∪ Q) ∧
      ∀ k (hk : k < L.length), (((P ∪ Q) ∪ (L.drop (k + 1)).toFinset).filter ((c i).Adj L[k])).card ≤ 5) →
    7 ≤ P.card → False

def H4 : Prop :=
  ∀ c : Fin 3 → SimpleGraph (Fin 25), (⊤ : SimpleGraph (Fin 25)).IsEdgeColouring c →
    (∀ i, ¬ cycleGraph 7 ⊑ c i) → ∀ i (P Q : Finset (Fin 25)) (L : List (Fin 25)),
    (Disjoint P Q ∧ P.card ≤ Q.card ∧ Q.card ≤ 12 ∧
      (∀ u ∈ P, ∀ u' ∈ P, ¬ (c i).Adj u u') ∧ (∀ v ∈ Q, ∀ v' ∈ Q, ¬ (c i).Adj v v') ∧
      (∀ w ∈ P ∪ Q, 5 ≤ ((P ∪ Q).filter ((c i).Adj w)).card) ∧
      P.card * Q.card + 3 ≤ ((P ×ˢ Q).filter (fun p => (c i).Adj p.1 p.2)).card +
        (P.card - 5) * (Q.card - 5) ∧
      100 ≤ (c i).edgeFinset.card ∧
      L.Nodup ∧ (∀ v, v ∈ L ↔ v ∉ P ∪ Q) ∧
      ∀ k (hk : k < L.length), (((P ∪ Q) ∪ (L.drop (k + 1)).toFinset).filter ((c i).Adj L[k])).card ≤ 5) →
    P.card = 6 → False

section Helpers

private lemma dS_eq_sum (G : SimpleGraph (Fin 25)) (S : Finset (Fin 25)) (v : Fin 25) :
    (S.filter (G.Adj v)).card = ∑ w ∈ S, if G.Adj v w then 1 else 0 := by
  rw [Finset.card_filter]

private lemma dS_union (G : SimpleGraph (Fin 25)) {A B : Finset (Fin 25)} (h : Disjoint A B) (v : Fin 25) :
    ((A ∪ B).filter (G.Adj v)).card = (A.filter (G.Adj v)).card + (B.filter (G.Adj v)).card := by
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]

private lemma dS_erase_self (G : SimpleGraph (Fin 25)) {S : Finset (Fin 25)} {v : Fin 25} :
    ((S.erase v).filter (G.Adj v)).card = (S.filter (G.Adj v)).card := by
  congr 1; ext w
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, h⟩, h'⟩ => ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨⟨(G.ne_of_adj h').symm, h⟩, h'⟩⟩

private lemma E2_erase (G : SimpleGraph (Fin 25)) {S : Finset (Fin 25)} {x : Fin 25} (hx : x ∈ S) :
    ∑ v ∈ S, (S.filter (G.Adj v)).card =
      (∑ v ∈ S.erase x, ((S.erase x).filter (G.Adj v)).card) + 2 * (S.filter (G.Adj x)).card := by
  set T := S.erase x
  have key : ∀ v ∈ T, (S.filter (G.Adj v)).card =
      (T.filter (G.Adj v)).card + (if G.Adj v x then 1 else 0) := by
    intro v _
    rw [dS_eq_sum, dS_eq_sum, ← Finset.add_sum_erase S _ hx]; ring
  have hsum : ∑ v ∈ T, (if G.Adj v x then 1 else 0) = (S.filter (G.Adj x)).card := by
    rw [dS_eq_sum, ← Finset.add_sum_erase S _ hx]
    simp only [SimpleGraph.irrefl, if_false, zero_add]
    exact Finset.sum_congr rfl fun v _ => by
      by_cases h : G.Adj v x
      · simp [h, h.symm]
      · have h' : ¬ G.Adj x v := fun e => h e.symm
        simp [h, h']
  rw [← Finset.add_sum_erase S _ hx, Finset.sum_congr rfl key, Finset.sum_add_distrib, hsum]; ring

private lemma E2_univ (G : SimpleGraph (Fin 25)) :
    (∑ v : Fin 25, ((Finset.univ : Finset (Fin 25)).filter (G.Adj v)).card) = 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← G.card_neighborFinset_eq_degree]
  congr 1; ext w; simp

private lemma sum_cross (G : SimpleGraph (Fin 25)) (A B : Finset (Fin 25)) :
    ∑ a ∈ A, (B.filter (G.Adj a)).card = ∑ b ∈ B, (A.filter (G.Adj b)).card := by
  simp only [dS_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases h : G.Adj a b
  · simp [h, h.symm]
  · have h' : ¬ G.Adj b a := fun e => h e.symm
    simp [h, h']

private lemma E2_cross (G : SimpleGraph (Fin 25)) (U W : Finset (Fin 25)) (hd : Disjoint U W)
    (hU : ∀ u ∈ U, ∀ u' ∈ U, ¬ G.Adj u u') (hW : ∀ v ∈ W, ∀ v' ∈ W, ¬ G.Adj v v') :
    ∑ v ∈ U ∪ W, ((U ∪ W).filter (G.Adj v)).card =
      2 * ((U ×ˢ W).filter (fun p => G.Adj p.1 p.2)).card := by
  have hU0 : ∀ u ∈ U, (U.filter (G.Adj u)).card = 0 := fun u hu => by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun w hw => hU u hu w hw
  have hW0 : ∀ v ∈ W, (W.filter (G.Adj v)).card = 0 := fun v hv => by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun w hw => hW v hv w hw
  have h1 : ∑ u ∈ U, (U.filter (G.Adj u)).card = 0 := Finset.sum_eq_zero hU0
  have h2 : ∑ v ∈ W, (W.filter (G.Adj v)).card = 0 := Finset.sum_eq_zero hW0
  rw [Finset.sum_union hd]
  simp only [dS_union G hd]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2, ← sum_cross G U W]
  have hprod : ((U ×ˢ W).filter (fun p => G.Adj p.1 p.2)).card = ∑ u ∈ U, (W.filter (G.Adj u)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun u _ => (dS_eq_sum G W u).symm
  rw [hprod]; omega

private lemma c7_of_7 (G : SimpleGraph (Fin 25)) {x0 x1 x2 x3 x4 x5 x6 : Fin 25}
    (hnd : [x0, x1, x2, x3, x4, x5, x6].Nodup)
    (h01 : G.Adj x0 x1) (h12 : G.Adj x1 x2) (h23 : G.Adj x2 x3) (h34 : G.Adj x3 x4)
    (h45 : G.Adj x4 x5) (h56 : G.Adj x5 x6) (h60 : G.Adj x6 x0) : cycleGraph 7 ⊑ G := by
  let f : Fin 7 → Fin 25 := ![x0, x1, x2, x3, x4, x5, x6]
  have hinj : Function.Injective f := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have hadj : ∀ i : Fin 7, G.Adj (f i) (f (i + 1)) := by
    intro i; fin_cases i <;> simp [f, h01, h12, h23, h34, h45, h56, h60]
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro i j hij
  rcases (cycleGraph_adj (n := 5)).mp hij with h | h
  · have hi : i = j + 1 := by rw [← h, add_sub_cancel]
    rw [hi]; exact (hadj j).symm
  · have hj : j = i + 1 := by rw [← h, add_sub_cancel]
    rw [hj]; exact hadj i

private lemma ext_bip (G : SimpleGraph (Fin 25)) {S : Finset (Fin 25)} {x : Fin 25} (hx : x ∈ S)
    (col : Fin 25 → Bool)
    (hc : ∀ u ∈ S.erase x, ∀ v ∈ S.erase x, G.Adj u v → col u ≠ col v)
    (hno : ¬ ∃ c : Fin 25 → Bool, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v) :
    ∃ u w, u ∈ S.erase x ∧ w ∈ S.erase x ∧ G.Adj x u ∧ G.Adj x w ∧ col u = true ∧ col w = false := by
  by_contra hcon
  have key : ∀ b : Bool, (∀ v ∈ S.erase x, G.Adj x v → col v ≠ b) → False := by
    intro b hb
    apply hno
    refine ⟨Function.update col x b, fun u hu v hv huv => ?_⟩
    by_cases hux : u = x
    · have hvx : v ≠ x := fun h => G.ne_of_adj huv (hux.trans h.symm)
      rw [hux, Function.update_self, Function.update_of_ne hvx]
      rw [hux] at huv
      exact (hb v (Finset.mem_erase.mpr ⟨hvx, hv⟩) huv).symm
    · by_cases hvx : v = x
      · rw [hvx, Function.update_self, Function.update_of_ne hux]
        rw [hvx] at huv
        exact hb u (Finset.mem_erase.mpr ⟨hux, hu⟩) huv.symm
      · rw [Function.update_of_ne hux, Function.update_of_ne hvx]
        exact hc u (Finset.mem_erase.mpr ⟨hux, hu⟩) v (Finset.mem_erase.mpr ⟨hvx, hv⟩) huv
  by_cases ht : ∃ u ∈ S.erase x, G.Adj x u ∧ col u = true
  · obtain ⟨u, hu, hxu, hcu⟩ := ht
    apply key false
    intro v hv hxv hcv
    exact hcon ⟨u, v, hu, hv, hxu, hxv, hcu, hcv⟩
  · apply key true
    intro v hv hxv hcv
    exact ht ⟨v, hv, hxv, hcv⟩

private lemma cover3 (R B H : SimpleGraph (Fin 25)) (S : Finset (Fin 25))
    (hcov : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R.Adj u v ∨ B.Adj u v ∨ H.Adj u v) :
    S.card * (S.card - 1) ≤
      (∑ v ∈ S, (S.filter (R.Adj v)).card) +
      (∑ v ∈ S, (S.filter (B.Adj v)).card) +
      (∑ v ∈ S, (S.filter (H.Adj v)).card) := by
  have hs : S.card * (S.card - 1) = ∑ _v ∈ S, (S.card - 1) := by
    rw [Finset.sum_const, smul_eq_mul]
  rw [hs, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v hv => ?_
  rw [← Finset.card_erase_of_mem hv]
  refine le_trans (Finset.card_le_card fun w hw => ?_)
    (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  rw [Finset.mem_erase] at hw
  rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
  rcases hcov v hv w hw.2 (Ne.symm hw.1) with h | h | h
  · exact Or.inl (Or.inl ⟨hw.2, h⟩)
  · exact Or.inl (Or.inr ⟨hw.2, h⟩)
  · exact Or.inr ⟨hw.2, h⟩

private lemma chain_append (G : SimpleGraph (Fin 25)) {L : List (Fin 25)} {S : Finset (Fin 25)}
    (hnd : L.Nodup) (hmem : ∀ v, v ∈ L ↔ v ∉ S)
    (hdeg : ∀ k (hk : k < L.length), ((S ∪ (L.drop (k + 1)).toFinset).filter (G.Adj L[k])).card ≤ 5)
    {z : Fin 25} (hz : z ∈ S) (hd : (S.filter (G.Adj z)).card ≤ 5) :
    (L ++ [z]).Nodup ∧ (∀ v, v ∈ L ++ [z] ↔ v ∉ S.erase z) ∧
      ∀ k (hk : k < (L ++ [z]).length),
        (((S.erase z) ∪ ((L ++ [z]).drop (k + 1)).toFinset).filter (G.Adj (L ++ [z])[k])).card ≤ 5 := by
  have hzL : z ∉ L := fun e => (hmem z).mp e hz
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_append]
    exact ⟨hnd, List.nodup_singleton z, fun a ha b hb e => by simp at hb; subst hb; exact hzL (e ▸ ha)⟩
  · intro v
    simp only [List.mem_append, List.mem_singleton, Finset.mem_erase, ne_eq, not_and, hmem v]
    by_cases hv : v = z
    · subst hv; simp [hz]
    · simp [hv]
  · intro k hk
    simp only [List.length_append, List.length_singleton] at hk
    by_cases hkL : k < L.length
    · have e1 : (L ++ [z])[k] = L[k] := List.getElem_append_left hkL
      have e2 : (L ++ [z]).drop (k + 1) = L.drop (k + 1) ++ [z] :=
        List.drop_append_of_le_length (by omega)
      have e3 : S.erase z ∪ (L.drop (k + 1) ++ [z]).toFinset = S ∪ (L.drop (k + 1)).toFinset := by
        ext w
        simp only [Finset.mem_union, Finset.mem_erase, List.mem_toFinset, List.mem_append,
          List.mem_singleton]
        constructor
        · rintro (⟨_, h⟩ | h | h)
          · exact Or.inl h
          · exact Or.inr h
          · exact Or.inl (h ▸ hz)
        · rintro (h | h)
          · by_cases hw : w = z
            · exact Or.inr (Or.inr hw)
            · exact Or.inl ⟨hw, h⟩
          · exact Or.inr (Or.inl h)
      rw [e1, e2, e3]; exact hdeg k hkL
    · have hk' : k = L.length := by omega
      subst hk'
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero,
        List.drop_of_length_le (by simp : (L ++ [z]).length ≤ L.length + 1),
        List.toFinset_nil, Finset.union_empty]
      rw [dS_erase_self G]; exact hd

private lemma phi_step (s : ℕ) (hs : 1 ≤ s) :
    (if s ≤ 4 then s * (s - 1) else 8 * s - 20) =
      (if s - 1 ≤ 4 then (s - 1) * (s - 1 - 1) else 8 * (s - 1) - 20) + 2 * min 4 (s - 1) := by
  rcases Nat.lt_or_ge s 6 with h | h
  · interval_cases s <;> simp
  · rw [if_neg (by omega), if_neg (by omega)]; omega

private lemma peel_core (G : SimpleGraph (Fin 25)) :
    ∀ n, ∀ (S : Finset (Fin 25)) (L : List (Fin 25)), S.card = n →
      (L.Nodup ∧ (∀ v, v ∈ L ↔ v ∉ S) ∧
        ∀ k (hk : k < L.length), ((S ∪ (L.drop (k + 1)).toFinset).filter (G.Adj L[k])).card ≤ 5) →
      ∃ (T : Finset (Fin 25)) (L' : List (Fin 25)), T ⊆ S ∧
        (L'.Nodup ∧ (∀ v, v ∈ L' ↔ v ∉ T) ∧
          ∀ k (hk : k < L'.length), ((T ∪ (L'.drop (k + 1)).toFinset).filter (G.Adj L'[k])).card ≤ 5) ∧
        (∀ w ∈ T, 5 ≤ (T.filter (G.Adj w)).card) ∧
        (∑ v ∈ S, (S.filter (G.Adj v)).card) + (if T.card ≤ 4 then T.card * (T.card - 1) else 8 * T.card - 20) ≤
          (∑ v ∈ T, (T.filter (G.Adj v)).card) + (if S.card ≤ 4 then S.card * (S.card - 1) else 8 * S.card - 20) ∧
        ((∃ v ∈ S, (S.filter (G.Adj v)).card ≤ 4) → T.card < S.card) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S L hSn ⟨hnd, hmem, hdeg⟩
  by_cases hall : ∀ w ∈ S, 5 ≤ (S.filter (G.Adj w)).card
  · refine ⟨S, L, Finset.Subset.rfl, ⟨hnd, hmem, hdeg⟩, hall, le_refl _, fun ⟨v, hv, hv4⟩ => ?_⟩
    have := hall v hv; omega
  · simp only [not_forall, not_le] at hall
    obtain ⟨v, hv, hv4⟩ := hall
    have hch' := chain_append G hnd hmem hdeg hv (by omega)
    have hcard : (S.erase v).card = n - 1 := by rw [Finset.card_erase_of_mem hv, hSn]
    have hn : 1 ≤ n := by have := Finset.card_pos.mpr ⟨v, hv⟩; omega
    obtain ⟨T, L', hT, hchT, hmin, hE, -⟩ := ih (n - 1) (by omega) (S.erase v) _ hcard hch'
    have hE2 := E2_erase G hv
    have hdv : (S.filter (G.Adj v)).card ≤ n - 1 := by
      rw [← dS_erase_self G, ← hcard]; exact Finset.card_filter_le _ _
    have hph := phi_step n hn
    refine ⟨T, L', hT.trans (Finset.erase_subset v S), hchT, hmin, ?_, fun _ => ?_⟩
    · rw [hSn, hph]
      rw [hcard] at hE
      have : (S.filter (G.Adj v)).card ≤ min 4 (n - 1) := le_min (by omega) hdv
      omega
    · have := Finset.card_le_card hT; omega

private lemma prod_id (p q : ℕ) (hp : 5 ≤ p) (hq : 5 ≤ q) :
    (p - 5) * (q - 5) + 5 * p + 5 * q = p * q + 25 := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le hq
  simp only [Nat.add_sub_cancel_left]; ring

private lemma g0_arith (a b X E Es d : ℕ) (ha : a ≤ 12) (hb : b ≤ 12) (hab : 14 ≤ a + b)
    (h1 : E = 2 * X) (h2 : X ≤ a * b) (h3 : Es = E + 2 * d) (h4 : d ≤ 5)
    (h5 : 10 * (a + b + 1) ≤ Es + 50) (h6 : 3 * (a + b) ≤ 19 + (a * b - X)) : False := by
  interval_cases a <;> interval_cases b <;> omega

private lemma fin3 : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2 := by decide

private lemma dS_le_erase (G : SimpleGraph (Fin 25)) (S : Finset (Fin 25)) {z : Fin 25} (hz : z ∈ S)
    (v : Fin 25) : (S.filter (G.Adj v)).card ≤ ((S.erase z).filter (G.Adj v)).card + 1 := by
  rw [dS_eq_sum, dS_eq_sum, ← Finset.add_sum_erase S _ hz]
  split_ifs <;> omega

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos556_erdos_556_R1_H2_R1.H2 := by
  intro hD6 ⟨hP, hCorB14, hT13⟩ hB hG4 c hc
  by_contra hno'
  have hno : ∀ i, ¬ cycleGraph 7 ⊑ c i := fun i h => hno' ⟨i, h⟩
  have cov : ∀ {u v : Fin 25}, u ≠ v → ∃ j, (c j).Adj u v := fun {u v} h => by
    have h1 : (⊤ : SimpleGraph (Fin 25)).Adj u v := (top_adj u v).mpr h
    rw [hc.1] at h1; exact iSup_adj.mp h1
  have a12 : ∀ (i : Fin 3) (S : Finset (Fin 25)), 13 ≤ S.card →
      (∀ u ∈ S, ∀ v ∈ S, ¬ (c i).Adj u v) → False := by
    intro i S hS hind
    obtain ⟨T, hT, hTcard13⟩ := Finset.exists_subset_card_eq hS
    refine hT13 (c i) (c (i + 1)) (c (i + 2)) (hno _) (hno _) T hTcard13 (fun u _ v _ huv => ?_) ?_
    · obtain ⟨j, hj⟩ := cov huv
      rcases fin3 i j with rfl | rfl | rfl
      · exact Or.inl hj
      · exact Or.inr (Or.inl hj)
      · exact Or.inr (Or.inr hj)
    · have : ∑ v ∈ T, (T.filter ((c i).Adj v)).card = 0 :=
        Finset.sum_eq_zero fun v hv => by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          exact fun w hw => hind v (hT hv) w (hT hw)
      omega
  have hpig : ∃ i, 200 ≤ ∑ v : Fin 25, ((Finset.univ : Finset (Fin 25)).filter ((c i).Adj v)).card := by
    have h := cover3 (c 0) (c 1) (c 2) (Finset.univ : Finset (Fin 25)) (fun u _ v _ huv => by
      obtain ⟨j, hj⟩ := cov huv
      fin_cases j
      · exact Or.inl hj
      · exact Or.inr (Or.inl hj)
      · exact Or.inr (Or.inr hj))
    simp only [Finset.card_univ, Fintype.card_fin] at h
    by_cases h0 : 200 ≤ ∑ v : Fin 25, ((Finset.univ : Finset (Fin 25)).filter ((c 0).Adj v)).card
    · exact ⟨0, h0⟩
    by_cases h1 : 200 ≤ ∑ v : Fin 25, ((Finset.univ : Finset (Fin 25)).filter ((c 1).Adj v)).card
    · exact ⟨1, h1⟩
    exact ⟨2, by omega⟩
  obtain ⟨i, hred⟩ := hpig
  by_cases hb0 : ∃ col : Fin 25 → Bool, ∀ u ∈ (Finset.univ : Finset (Fin 25)),
      ∀ v ∈ (Finset.univ : Finset (Fin 25)), (c i).Adj u v → col u ≠ col v
  · obtain ⟨col, hcol⟩ := hb0
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 25)))
      (fun v => col v = true)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    rcases Nat.lt_or_ge ((Finset.univ : Finset (Fin 25)).filter (fun v => col v = true)).card 13
      with h13 | h13
    · refine a12 i _ (by omega : 13 ≤ ((Finset.univ : Finset (Fin 25)).filter
        (fun v => ¬ col v = true)).card) (fun u hu v hv huv => ?_)
      rw [Finset.mem_filter, Bool.not_eq_true] at hu hv
      exact hcol u (Finset.mem_univ _) v (Finset.mem_univ _) huv (by rw [hu.2, hv.2])
    · refine a12 i _ h13 (fun u hu v hv huv => ?_)
      rw [Finset.mem_filter] at hu hv
      exact hcol u (Finset.mem_univ _) v (Finset.mem_univ _) huv (by rw [hu.2, hv.2])
  · have hdesc : ∀ k, ∀ (S : Finset (Fin 25)) (L : List (Fin 25)), S.card = k → 14 ≤ k →
        (L.Nodup ∧ (∀ v, v ∈ L ↔ v ∉ S) ∧
          ∀ j (hj : j < L.length), ((S ∪ (L.drop (j + 1)).toFinset).filter ((c i).Adj L[j])).card ≤ 5) →
        10 * k ≤ (∑ v ∈ S, (S.filter ((c i).Adj v)).card) + 50 →
        (¬ ∃ col : Fin 25 → Bool, ∀ u ∈ S, ∀ v ∈ S, (c i).Adj u v → col u ≠ col v) → False := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
      intro S L hSk hk14 ⟨hnd, hmem, hdeg⟩ hE hnb
      rcases Nat.lt_or_ge k 15 with hk | hk
      · have hk' : k = 14 := by omega
        subst hk'
        exact hnb (hCorB14 (c i) S (hno i) hSk (by omega))
      by_cases h6 : ∀ v ∈ S, 6 ≤ (S.filter ((c i).Adj v)).card
      · exact hnb (hD6 (c i) S (hno i) h6)
      simp only [not_forall, not_le] at h6
      obtain ⟨v, hv, hv5⟩ := h6
      obtain ⟨z, hz, hzmin⟩ := S.exists_min_image (fun w => (S.filter ((c i).Adj w)).card) ⟨v, hv⟩
      have hd : (S.filter ((c i).Adj z)).card ≤ 5 := by have := hzmin v hv; omega
      have hE2 := E2_erase (c i) hz
      have hS'card : (S.erase z).card = k - 1 := by rw [Finset.card_erase_of_mem hz, hSk]
      by_cases hb : ∃ col : Fin 25 → Bool, ∀ u ∈ S.erase z, ∀ v ∈ S.erase z, (c i).Adj u v → col u ≠ col v
      · obtain ⟨col, hcol⟩ := hb
        obtain ⟨x, y, hx, hy, hzx, hzy, hcx, hcy⟩ := ext_bip (c i) hz col hcol hnb
        set U := (S.erase z).filter (fun v => col v = true)
        set W := (S.erase z).filter (fun v => ¬ col v = true)
        have hUW : Disjoint U W := Finset.disjoint_filter_filter_not _ _ _
        have hUWS : U ∪ W = S.erase z := Finset.filter_union_filter_not_eq (fun v => col v = true) (S.erase z)
        have iU : ∀ u ∈ U, ∀ u' ∈ U, ¬ (c i).Adj u u' := by
          intro u hu u' hu' h; rw [Finset.mem_filter] at hu hu'
          exact hcol u hu.1 u' hu'.1 h (by rw [hu.2, hu'.2])
        have iW : ∀ u ∈ W, ∀ u' ∈ W, ¬ (c i).Adj u u' := by
          intro u hu u' hu' h; rw [Finset.mem_filter] at hu hu'
          rw [Bool.not_eq_true] at hu hu'; exact hcol u hu.1 u' hu'.1 h (by rw [hu.2, hu'.2])
        have hU12 : U.card ≤ 12 := by by_contra h; exact a12 i U (by omega) iU
        have hW12 : W.card ≤ 12 := by by_contra h; exact a12 i W (by omega) iW
        have hxU : x ∈ U := Finset.mem_filter.mpr ⟨hx, hcx⟩
        have hyW : y ∈ W := Finset.mem_filter.mpr ⟨hy, by rw [hcy]; decide⟩
        have hzS' : z ∉ S.erase z := Finset.notMem_erase z S
        have hab : U.card + W.card = (S.erase z).card := by rw [← hUWS, Finset.card_union_of_disjoint hUW]
        have hcrossE := E2_cross (c i) U W hUW iU iW
        rw [hUWS] at hcrossE
        have hcrossle : ((U ×ˢ W).filter (fun p => (c i).Adj p.1 p.2)).card ≤ U.card * W.card := by
          rw [← Finset.card_product]; exact Finset.card_filter_le _ _
        have hnoP : ¬ ∃ b1 a1 b2 a2, b1 ∈ W ∧ a1 ∈ U ∧ b2 ∈ W ∧ a2 ∈ U ∧ a1 ≠ x ∧ a2 ≠ x ∧ a1 ≠ a2 ∧
            b1 ≠ y ∧ b2 ≠ y ∧ b1 ≠ b2 ∧ (c i).Adj x b1 ∧ (c i).Adj b1 a1 ∧ (c i).Adj a1 b2 ∧ (c i).Adj b2 a2 ∧
            (c i).Adj a2 y := by
          rintro ⟨b1, a1, b2, a2, hb1, ha1, hb2, ha2, n1, n2, n3, n4, n5, n6, e1, e2, e3, e4, e5⟩
          have dUW : ∀ p ∈ U, ∀ q ∈ W, p ≠ q := fun p hp q hq e => Finset.disjoint_left.mp hUW hp (e ▸ hq)
          have zU : ∀ p ∈ U, z ≠ p := fun p hp e => hzS' (e ▸ (Finset.mem_filter.mp hp).1)
          have zW : ∀ p ∈ W, z ≠ p := fun p hp e => hzS' (e ▸ (Finset.mem_filter.mp hp).1)
          have hnd7 : [z, x, b1, a1, b2, a2, y].Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, and_true]
            exact ⟨⟨zU x hxU, zW b1 hb1, zU a1 ha1, zW b2 hb2, zU a2 ha2, zW y hyW⟩,
              ⟨dUW x hxU b1 hb1, Ne.symm n1, dUW x hxU b2 hb2, Ne.symm n2, dUW x hxU y hyW⟩,
              ⟨(dUW a1 ha1 b1 hb1).symm, n6, (dUW a2 ha2 b1 hb1).symm, n4⟩,
              ⟨dUW a1 ha1 b2 hb2, n3, dUW a1 ha1 y hyW⟩,
              ⟨(dUW a2 ha2 b2 hb2).symm, n5⟩, dUW a2 ha2 y hyW, not_false⟩
          exact hno i (c7_of_7 (c i) hnd7 hzx e1 e2 e3 e4 e5 hzy.symm)
        have hlow : ∃ v ∈ S.erase z, ((S.erase z).filter ((c i).Adj v)).card ≤ 2 := by
          by_contra hcon
          simp only [not_exists, not_and, not_le] at hcon
          have hPt := hP (c i) U W hUW iU iW (fun w hw => by
            rw [hUWS] at hw ⊢; have := hcon w hw; omega) x hxU y hyW hnoP
          exact g0_arith U.card W.card _ _ _ _ hU12 hW12 (by omega) hcrossE hcrossle hE2 hd
            (by omega) hPt
        obtain ⟨v0, hv0, hv02⟩ := hlow
        have hd3 : (S.filter ((c i).Adj z)).card ≤ 3 := by
          have h1 := hzmin v0 (Finset.mem_of_mem_erase hv0)
          have h2 := dS_le_erase (c i) S hz v0
          omega
        obtain ⟨T, L', hTS, ⟨hnd', hmem', hdeg'⟩, hT5, hphi, hlt⟩ :=
          peel_core (c i) (S.erase z).card (S.erase z) (L ++ [z]) rfl (chain_append (c i) hnd hmem hdeg hz hd)
        have hTlt := hlt ⟨v0, hv0, by omega⟩
        have hTne : T.Nonempty := by
          by_contra hT0
          rw [Finset.not_nonempty_iff_eq_empty] at hT0
          rw [hT0] at hphi
          have hphS : (if (S.erase z).card ≤ 4 then (S.erase z).card * ((S.erase z).card - 1)
              else 8 * (S.erase z).card - 20) = 8 * (S.erase z).card - 20 := if_neg (by omega)
          simp only [Finset.sum_empty, Finset.card_empty, Nat.zero_le, ↓reduceIte, hphS] at hphi
          omega
        set P0 := T.filter (fun v => col v = true)
        set Q0 := T.filter (fun v => ¬ col v = true)
        have hPQ : Disjoint P0 Q0 := Finset.disjoint_filter_filter_not _ _ _
        have hPQT : P0 ∪ Q0 = T := Finset.filter_union_filter_not_eq (fun v => col v = true) T
        have hP0U : P0 ⊆ U := fun w hw => by rw [Finset.mem_filter] at hw ⊢; exact ⟨hTS hw.1, hw.2⟩
        have hQ0W : Q0 ⊆ W := fun w hw => by rw [Finset.mem_filter] at hw ⊢; exact ⟨hTS hw.1, hw.2⟩
        have iP : ∀ u ∈ P0, ∀ u' ∈ P0, ¬ (c i).Adj u u' := fun u hu u' hu' => iU u (hP0U hu) u' (hP0U hu')
        have iQ : ∀ u ∈ Q0, ∀ u' ∈ Q0, ¬ (c i).Adj u u' := fun u hu u' hu' => iW u (hQ0W hu) u' (hQ0W hu')
        have hP12 : P0.card ≤ 12 := (Finset.card_le_card hP0U).trans hU12
        have hQ12 : Q0.card ≤ 12 := (Finset.card_le_card hQ0W).trans hW12
        have degP : ∀ w ∈ P0, (T.filter ((c i).Adj w)).card = (Q0.filter ((c i).Adj w)).card := by
          intro w hw; rw [← hPQT, dS_union (c i) hPQ]
          have : (P0.filter ((c i).Adj w)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun u hu => iP w hw u hu
          omega
        have degQ : ∀ w ∈ Q0, (T.filter ((c i).Adj w)).card = (P0.filter ((c i).Adj w)).card := by
          intro w hw; rw [← hPQT, dS_union (c i) hPQ]
          have : (Q0.filter ((c i).Adj w)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun u hu => iQ w hw u hu
          omega
        have hP5 : 5 ≤ P0.card ∧ 5 ≤ Q0.card := by
          obtain ⟨w, hw⟩ := hTne
          have hw' := hw; rw [← hPQT, Finset.mem_union] at hw'
          rcases hw' with hwP | hwQ
          · have h1 : 5 ≤ Q0.card := (hT5 w hw).trans ((degP w hwP).le.trans (Finset.card_filter_le _ _))
            obtain ⟨w', hw'⟩ := Finset.card_pos.mp (by omega : 0 < Q0.card)
            have hw'T : w' ∈ T := hPQT ▸ Finset.mem_union_right _ hw'
            exact ⟨(hT5 w' hw'T).trans ((degQ w' hw').le.trans (Finset.card_filter_le _ _)), h1⟩
          · have h1 : 5 ≤ P0.card := (hT5 w hw).trans ((degQ w hwQ).le.trans (Finset.card_filter_le _ _))
            obtain ⟨w', hw'⟩ := Finset.card_pos.mp (by omega : 0 < P0.card)
            have hw'T : w' ∈ T := hPQT ▸ Finset.mem_union_left _ hw'
            exact ⟨h1, (hT5 w' hw'T).trans ((degP w' hw').le.trans (Finset.card_filter_le _ _))⟩
        have hTcard : T.card = P0.card + Q0.card := by rw [← hPQT, Finset.card_union_of_disjoint hPQ]
        have hcrossT := E2_cross (c i) P0 Q0 hPQ iP iQ
        rw [hPQT] at hcrossT
        have hcrossT' := E2_cross (c i) Q0 P0 hPQ.symm iQ iP
        rw [Finset.union_comm, hPQT] at hcrossT'
        have hphT : (if T.card ≤ 4 then T.card * (T.card - 1) else 8 * T.card - 20) = 8 * T.card - 20 :=
          if_neg (by omega)
        have hphS : (if (S.erase z).card ≤ 4 then (S.erase z).card * ((S.erase z).card - 1)
            else 8 * (S.erase z).card - 20) = 8 * (S.erase z).card - 20 := if_neg (by omega)
        rw [hphT, hphS] at hphi
        have hcl : ((P0 ×ˢ Q0).filter (fun p => (c i).Adj p.1 p.2)).card ≤ P0.card * Q0.card := by
          rw [← Finset.card_product]; exact Finset.card_filter_le _ _
        have hid := prod_id P0.card Q0.card hP5.1 hP5.2
        have hid' := prod_id Q0.card P0.card hP5.2 hP5.1
        have hcount : P0.card * Q0.card + 3 ≤ ((P0 ×ˢ Q0).filter (fun p => (c i).Adj p.1 p.2)).card +
            (P0.card - 5) * (Q0.card - 5) := by omega
        have h100 : 100 ≤ (c i).edgeFinset.card := by have := E2_univ (c i); omega
        have hmin6 : 6 ≤ P0.card ∧ 6 ≤ Q0.card := by
          constructor
          · by_contra h
            have h5 : P0.card = 5 := by omega
            have hz0 : (P0.card - 5) * (Q0.card - 5) = 0 := by rw [h5]; simp
            omega
          · by_contra h
            have h5 : Q0.card = 5 := by omega
            have hz0 : (P0.card - 5) * (Q0.card - 5) = 0 := by rw [h5]; simp
            omega
        rcases Nat.le_total P0.card Q0.card with hle | hle
        · have cfg : Disjoint P0 Q0 ∧ P0.card ≤ Q0.card ∧ Q0.card ≤ 12 ∧
              (∀ u ∈ P0, ∀ u' ∈ P0, ¬ (c i).Adj u u') ∧ (∀ v ∈ Q0, ∀ v' ∈ Q0, ¬ (c i).Adj v v') ∧
              (∀ w ∈ P0 ∪ Q0, 5 ≤ ((P0 ∪ Q0).filter ((c i).Adj w)).card) ∧
              P0.card * Q0.card + 3 ≤ ((P0 ×ˢ Q0).filter (fun p => (c i).Adj p.1 p.2)).card +
                (P0.card - 5) * (Q0.card - 5) ∧
              100 ≤ (c i).edgeFinset.card ∧
              L'.Nodup ∧ (∀ v, v ∈ L' ↔ v ∉ P0 ∪ Q0) ∧
              ∀ k (hk : k < L'.length), (((P0 ∪ Q0) ∪ (L'.drop (k + 1)).toFinset).filter ((c i).Adj L'[k])).card ≤ 5 := by
            refine ⟨hPQ, hle, hQ12, iP, iQ, ?_, hcount, h100, hnd', ?_, ?_⟩
            · intro w hw; rw [hPQT] at hw ⊢; exact hT5 w hw
            · intro w; rw [hPQT]; exact hmem' w
            · intro j hj; rw [hPQT]; exact hdeg' j hj
          rcases Nat.lt_or_ge P0.card 7 with h7 | h7
          · exact hG4 c hc hno i P0 Q0 L' cfg (by omega)
          · exact hB c hc hno i P0 Q0 L' cfg h7
        · have hcount' : Q0.card * P0.card + 3 ≤ ((Q0 ×ˢ P0).filter (fun p => (c i).Adj p.1 p.2)).card +
              (Q0.card - 5) * (P0.card - 5) := by
            have : Q0.card * P0.card = P0.card * Q0.card := Nat.mul_comm _ _
            omega
          have hQPT : Q0 ∪ P0 = T := by rw [Finset.union_comm]; exact hPQT
          have cfg : Disjoint Q0 P0 ∧ Q0.card ≤ P0.card ∧ P0.card ≤ 12 ∧
              (∀ u ∈ Q0, ∀ u' ∈ Q0, ¬ (c i).Adj u u') ∧ (∀ v ∈ P0, ∀ v' ∈ P0, ¬ (c i).Adj v v') ∧
              (∀ w ∈ Q0 ∪ P0, 5 ≤ ((Q0 ∪ P0).filter ((c i).Adj w)).card) ∧
              Q0.card * P0.card + 3 ≤ ((Q0 ×ˢ P0).filter (fun p => (c i).Adj p.1 p.2)).card +
                (Q0.card - 5) * (P0.card - 5) ∧
              100 ≤ (c i).edgeFinset.card ∧
              L'.Nodup ∧ (∀ v, v ∈ L' ↔ v ∉ Q0 ∪ P0) ∧
              ∀ k (hk : k < L'.length), (((Q0 ∪ P0) ∪ (L'.drop (k + 1)).toFinset).filter ((c i).Adj L'[k])).card ≤ 5 := by
            refine ⟨hPQ.symm, hle, hP12, iQ, iP, ?_, hcount', h100, hnd', ?_, ?_⟩
            · intro w hw; rw [hQPT] at hw ⊢; exact hT5 w hw
            · intro w; rw [hQPT]; exact hmem' w
            · intro j hj; rw [hQPT]; exact hdeg' j hj
          rcases Nat.lt_or_ge Q0.card 7 with h7 | h7
          · exact hG4 c hc hno i Q0 P0 L' cfg (by omega)
          · exact hB c hc hno i Q0 P0 L' cfg h7
      · exact ih (k - 1) (by omega) (S.erase z) (L ++ [z]) hS'card (by omega)
          (chain_append (c i) hnd hmem hdeg hz hd) (by omega) hb
    exact hdesc 25 Finset.univ [] (by simp) (by norm_num)
      ⟨List.nodup_nil, fun v => by simp, fun j hj => by simp at hj⟩
      (le_trans (by norm_num : 10 * 25 ≤ 200 + 50) (Nat.add_le_add_right hred 50)) hb0

end OMA.R_Erdos556_erdos_556_R1_H2_R1_H2_R2
