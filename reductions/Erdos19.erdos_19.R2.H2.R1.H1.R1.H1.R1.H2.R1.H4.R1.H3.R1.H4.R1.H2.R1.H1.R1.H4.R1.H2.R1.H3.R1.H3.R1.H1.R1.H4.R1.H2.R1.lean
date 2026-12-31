import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
/-! Reduction P4.H3.R1.H3.R1.H1.R1.H4.R1.H2.R1: |S7| = 1, u0 = 1 via 2 cert leaves + absorb_one_block. -/

open private Point Block Space pairs large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadFrame.linear QuadFrame.maxSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

open private V I B S Paint Proper Triples Pairs PairDegree Entry Assign Valid remaining
  rdeg phi used tc pc ac td pd ti balScore csz cblk
  nb mem_nb nb_card pair2 ends mem_pair_ne mem_tc
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1

open private IsMatchIn IsMaxMatchIn extend_maximal_matching IsForestOn
  forest_insert_deg_le1 absorb_one_block not_self_nb
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1

open private u0MinProp good_blocks_ge isMatchIn_empty isMatchIn_insert_edge
  pairDegree_sdiff_one pairDegree_sdiff_two mem_biUnion_id block_no_pair_edge
  forest_of_card_le_four_no_tri_no_c4 forest_of_subset
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1

open Finset

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1

open E19K6 E19K6H1 E19K6H1_H4R1

def H1 : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x y : Point, x ≠ y ∧ pairDegree M x = 9 ∧ pairDegree M y = 9) →
    (∃ c7 : large L → Fin 7, Proper c7) →
    ∀ (c : Paint M 6), Proper c →
    (∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c') →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    (∀ D, Valid c D → phi M D ≤ phi M A → ∀ v : V, rdeg M D v ≤ 7) →
    (univ.filter fun v : V => rdeg M A v = 7).card = 1 →
    ∀ x0 : V, rdeg M A x0 = 7 → u0MinProp M c A x0 →
    (used c A x0).card = 1 →
    (∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 4) ∧
    (((univ : B) \ insert x0 (nb (remaining M A) x0)).filter fun w => 6 ≤ rdeg M A w).card ≤ 1

def H2 : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    (∃ x y : Point, x ≠ y ∧ pairDegree M x = 9 ∧ pairDegree M y = 9) →
    (∃ c7 : large L → Fin 7, Proper c7) →
    ∀ (c : Paint M 6), Proper c →
    (∀ c' : Paint M 6, Proper c' → balScore c ≤ balScore c') →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    (∀ D, Valid c D → phi M D ≤ phi M A → ∀ v : V, rdeg M D v ≤ 7) →
    (univ.filter fun v : V => rdeg M A v = 7).card = 1 →
    ∀ x0 : V, rdeg M A x0 = 7 → u0MinProp M c A x0 →
    (used c A x0).card = 1 →
    (∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 4) →
    (∀ w1 w2 w3 : V, w1 ∉ insert x0 (nb (remaining M A) x0) →
      w2 ∉ insert x0 (nb (remaining M A) x0) → w3 ∉ insert x0 (nb (remaining M A) x0) →
      w1 ≠ w2 → w1 ≠ w3 → w2 ≠ w3 →
      6 ≤ rdeg M A w1 → 5 ≤ rdeg M A w2 → 5 ≤ rdeg M A w3 →
      ({w1, w2} : B) ∈ remaining M A → ({w1, w3} : B) ∈ remaining M A →
      ({w2, w3} : B) ∈ remaining M A → False) ∧
    (∀ w1 w2 w3 w4 : V, w1 ∉ insert x0 (nb (remaining M A) x0) →
      w2 ∉ insert x0 (nb (remaining M A) x0) → w3 ∉ insert x0 (nb (remaining M A) x0) →
      w4 ∉ insert x0 (nb (remaining M A) x0) →
      w1 ≠ w2 → w1 ≠ w3 → w1 ≠ w4 → w2 ≠ w3 → w2 ≠ w4 → w3 ≠ w4 →
      5 ≤ rdeg M A w1 → 5 ≤ rdeg M A w2 → 5 ≤ rdeg M A w3 → 5 ≤ rdeg M A w4 →
      ({w1, w2} : B) ∈ remaining M A → ({w2, w3} : B) ∈ remaining M A →
      ({w3, w4} : B) ∈ remaining M A → ({w4, w1} : B) ∈ remaining M A →
      ({w1, w3} : B) ∉ remaining M A → ({w2, w4} : B) ∉ remaining M A → False)

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
  obtain ⟨hY4, hS6W_le1⟩ := h1 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0
  obtain ⟨hnotri, hnoc4⟩ := h2 L M hL hM htwo h7 c hc hbal A hA hmin hle7_all hS7eq1 x0 hrx0 hu0min hu0 hY4
  let E := remaining M A
  let F := (univ : Finset I) \ used c A x0
  let Y := nb E x0
  let W := (univ : B) \ insert x0 Y
  let S6W := W.filter fun w => 6 ≤ rdeg M A w
  let R_good := (Triples M).attach.filter fun b => c b ∈ F ∧ (b.1 ∩ Y).Nonempty ∧ Disjoint b.1 S6W
  have h2E : ∀ e ∈ E, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hle7 : ∀ v, rdeg M A v ≤ 7 := hle7_all A hA (le_refl _)
  have hle6_ne : ∀ v, v ≠ x0 → rdeg M A v ≤ 6 := fun v hv => by
    by_contra! hgt
    have hv7 : rdeg M A v = 7 := by have := hle7 v; omega
    have h2' : 2 ≤ (univ.filter fun u : V => rdeg M A u = 7).card :=
      (card_pair hv).symm ▸ card_le_card (fun z hz => by
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, hv7⟩
        · exact mem_filter.mpr ⟨mem_univ _, hrx0⟩)
    omega
  have hFc : F.card = 5 := by
    have := card_sdiff_add_card_eq_card (subset_univ (used c A x0))
    simp only [card_univ, Fintype.card_fin] at this
    change F.card + (used c A x0).card = 6 at this; omega
  have hRg_ge := good_blocks_ge hL hM hc hA hmin hrx0 (fun y hy => by have := hY4 y hy; omega)
  change F.card * 7 ≤ 4 * R_good.card + 5 * S6W.card at hRg_ge
  change S6W.card ≤ 1 at hS6W_le1
  have hRg_ne : R_good.Nonempty := card_pos.mp (by omega)
  obtain ⟨T, hT⟩ := hRg_ne
  obtain ⟨hcTF, hTYne, hTdisj⟩ := (mem_filter.mp hT).2
  set i0 := c T
  have hT_blk : T ∈ cblk c i0 := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
  have hi0_free : i0 ∉ used c A x0 := (mem_sdiff.mp hcTF).2
  have hx0_notT : x0 ∉ T.1 := fun hxT => hi0_free (mem_union_left _ (mem_tc.mpr ⟨T, hxT, rfl⟩))
  have hT4 : T.1.card ≤ 4 := QuadFrame.maxSize hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1)
  obtain ⟨y_in, hy_in⟩ := hTYne
  have hy_inT : y_in ∈ T.1 := (mem_inter.mp hy_in).1
  have hy_inY : y_in ∈ Y := (mem_inter.mp hy_in).2
  have hY7 : Y.card = 7 := by rw [nb_card h2E x0]; exact hrx0
  have hYout_ne : (Y \ T.1).Nonempty := card_pos.mp (by
    have h1 := card_le_card (inter_subset_left : T.1 ∩ Y ⊆ T.1)
    have h2' := card_sdiff_add_card_inter Y T.1
    rw [inter_comm] at h1; omega)
  obtain ⟨y_out, hy_out⟩ := hYout_ne
  have hy_outY : y_out ∈ Y := (mem_sdiff.mp hy_out).1
  have hy_out_notT : y_out ∉ T.1 := (mem_sdiff.mp hy_out).2
  have hyout_nex0 : y_out ≠ x0 := fun h => by
    have : x0 ∈ Y := h ▸ hy_outY
    exact not_self_nb h2E x0 this
  have hyin_ne_yout : y_in ≠ y_out := fun h => hy_out_notT (h ▸ hy_inT)
  let Mi0 : S := {{x0, y_in}}
  have hMi0 : IsMatchIn E univ Mi0 :=
    isMatchIn_insert_edge (isMatchIn_empty E univ) (mem_nb.mp hy_inY) (mem_univ _) (mem_univ _) (fun _ h => (notMem_empty _ h).elim)
  have hMi0_ok : ∀ e ∈ Mi0, ∀ v ∈ e, v ∈ T.1 ∨ i0 ∉ used c A v := fun e he v hv => by
    rw [mem_singleton.mp he] at hv
    rcases (show v = x0 ∨ v = y_in by simpa using hv) with rfl | rfl
    · exact Or.inr hi0_free
    · exact Or.inl hy_inT
  have hM0_ex : ∃ M0 : S, IsMatchIn E (univ \ T.1) M0 ∧ ({x0, y_out} : B) ∈ M0 ∧
      ∀ w ∈ S6W, w ∈ M0.biUnion id := by
    by_cases hS0 : S6W = ∅
    · refine ⟨{{x0, y_out}}, ?_, mem_singleton_self _, fun w hw => (hS0 ▸ hw |> notMem_empty w).elim⟩
      exact isMatchIn_insert_edge (isMatchIn_empty E (univ \ T.1)) (mem_nb.mp hy_outY)
        (mem_sdiff.mpr ⟨mem_univ _, hx0_notT⟩) (mem_sdiff.mpr ⟨mem_univ _, hy_out_notT⟩)
        (fun _ h => (notMem_empty _ h).elim)
    · have hS1 : S6W.card = 1 := le_antisymm hS6W_le1 (card_pos.mpr (nonempty_iff_ne_empty.mpr hS0))
      obtain ⟨w1, hw1_eq⟩ := card_eq_one.mp hS1
      have hw1S : w1 ∈ S6W := hw1_eq ▸ mem_singleton_self w1
      have hw1W : w1 ∈ W := (mem_filter.mp hw1S).1
      have hrw1 : 6 ≤ rdeg M A w1 := (mem_filter.mp hw1S).2
      have hw1_notT : w1 ∉ T.1 := disjoint_right.mp hTdisj hw1S
      have hw1_nex0 : w1 ≠ x0 := fun h => (mem_sdiff.mp hw1W).2 (h ▸ mem_insert_self _ _)
      have hw1_notY : w1 ∉ Y := fun h => (mem_sdiff.mp hw1W).2 (mem_insert_of_mem h)
      have hw1_ne_yout : w1 ≠ y_out := fun h => hw1_notY (h ▸ hy_outY)
      have hnb1 : (nb E w1).card = rdeg M A w1 := nb_card h2E w1
      have hrem1_pos : 0 < (nb E w1 \ insert y_out T.1).card := by
        have h1 : (insert y_out T.1).card ≤ 5 := by rw [card_insert_of_notMem hy_out_notT]; omega
        have h2' := card_sdiff_add_card_inter (nb E w1) (insert y_out T.1)
        have h3 := card_le_card (inter_subset_right : nb E w1 ∩ insert y_out T.1 ⊆ insert y_out T.1)
        omega
      obtain ⟨z1, hz1⟩ := card_pos.mp hrem1_pos
      have hz1_nb : z1 ∈ nb E w1 := (mem_sdiff.mp hz1).1
      have hz1_not : z1 ∉ insert y_out T.1 := (mem_sdiff.mp hz1).2
      have hz1_ne_yout : z1 ≠ y_out := fun h => hz1_not (h ▸ mem_insert_self _ _)
      have hz1_notT : z1 ∉ T.1 := fun h => hz1_not (mem_insert_of_mem h)
      have hz1_nex0 : z1 ≠ x0 := fun h => hw1_notY (mem_nb.mpr (Finset.pair_comm w1 x0 ▸ (h ▸ mem_nb.mp hz1_nb)))
      let M0a : S := {{x0, y_out}}
      have hM0a : IsMatchIn E (univ \ T.1) M0a :=
        isMatchIn_insert_edge (isMatchIn_empty E (univ \ T.1)) (mem_nb.mp hy_outY)
          (mem_sdiff.mpr ⟨mem_univ _, hx0_notT⟩) (mem_sdiff.mpr ⟨mem_univ _, hy_out_notT⟩)
          (fun _ h => (notMem_empty _ h).elim)
      refine ⟨insert ({w1, z1} : B) M0a, ?_, mem_insert_of_mem (mem_singleton_self _), fun w hw => ?_⟩
      · exact isMatchIn_insert_edge hM0a (mem_nb.mp hz1_nb)
          (mem_sdiff.mpr ⟨mem_univ _, hw1_notT⟩) (mem_sdiff.mpr ⟨mem_univ _, hz1_notT⟩)
          (fun f hf => by
            rw [mem_singleton.mp hf]
            exact ⟨by simp [hw1_nex0, hw1_ne_yout], by simp [hz1_nex0, hz1_ne_yout]⟩)
      · have hweq : w = w1 := mem_singleton.mp (hw1_eq ▸ hw)
        rw [hweq]; exact mem_biUnion_id.mpr ⟨{w1, z1}, mem_insert_self _ _, by simp⟩
  obtain ⟨M0, hM0, hxy_out_M0, hS6W_cov⟩ := hM0_ex
  obtain ⟨M6, hM0sub, hM6max⟩ := extend_maximal_matching E h2E (univ \ T.1) M0 hM0
  let E' := E \ (Mi0 ∪ M6)
  have h2E' : ∀ e ∈ E', e.card = 2 := fun e he => h2E e (mem_sdiff.mp he).1
  have hdeg_le5 : ∀ v : V, PairDegree E' v ≤ 5 := fun v => by
    by_cases hvx0 : v = x0
    · rw [hvx0]
      have h1 := pairDegree_sdiff_two (E := E) (F := Mi0 ∪ M6) (v := x0)
        (mem_nb.mp hy_inY) (mem_nb.mp hy_outY)
        (mem_union_left _ (mem_singleton_self _)) (mem_union_right _ (hM0sub hxy_out_M0))
        (by simp) (by simp) (fun h => by
          have : y_in ∈ ({x0, y_out} : B) := h ▸ (by simp : y_in ∈ ({x0, y_in} : B))
          rcases (show y_in = x0 ∨ y_in = y_out by simpa using this) with h' | h'
          · have : x0 ∈ Y := h' ▸ hy_inY
            exact not_self_nb h2E x0 this
          · exact hyin_ne_yout h')
      change PairDegree E' x0 + 2 ≤ rdeg M A x0 at h1; omega
    · by_cases hvY : v ∈ Y
      · have hle4 := hY4 v hvY
        have hle := card_le_card (filter_subset_filter (fun e => v ∈ e) (sdiff_subset : E' ⊆ E))
        change PairDegree E' v ≤ rdeg M A v at hle; omega
      · have hvW : v ∈ W := mem_sdiff.mpr ⟨mem_univ _, by simp [hvx0, hvY]⟩
        by_cases hv6 : 6 ≤ rdeg M A v
        · have hvS : v ∈ S6W := mem_filter.mpr ⟨hvW, hv6⟩
          obtain ⟨e, heM0, hve⟩ := mem_biUnion_id.mp (hS6W_cov v hvS)
          have h1 := pairDegree_sdiff_one (E := E) (F := Mi0 ∪ M6) (v := v)
            (hM0.1 heM0) (mem_union_right _ (hM0sub heM0)) hve
          have hle6 := hle6_ne v hvx0
          change PairDegree E' v + 1 ≤ rdeg M A v at h1; omega
        · have hle := card_le_card (filter_subset_filter (fun e => v ∈ e) (sdiff_subset : E' ⊆ E))
          change PairDegree E' v ≤ rdeg M A v at hle; omega
  let X5' := univ.filter fun v => PairDegree E' v = 5
  have hX5_sub : X5' ⊆ insert x0 W := fun v hv => by
    have hv5 : PairDegree E' v = 5 := (mem_filter.mp hv).2
    by_cases hvx0 : v = x0
    · exact hvx0 ▸ mem_insert_self _ _
    · by_cases hvY : v ∈ Y
      · have hle4 := hY4 v hvY
        have hle := card_le_card (filter_subset_filter (fun e => v ∈ e) (sdiff_subset : E' ⊆ E))
        change PairDegree E' v ≤ rdeg M A v at hle; omega
      · exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, by simp [hvx0, hvY]⟩)
  have hW4 : W.card = 4 := by
    have hsub : insert x0 Y ⊆ (univ : B) := subset_univ _
    have hc' := card_sdiff_add_card_eq_card hsub
    rw [card_insert_of_notMem (not_self_nb h2E x0), hY7, card_univ, Fintype.card_fin] at hc'
    change W.card + (7 + 1) = 12 at hc'; omega
  have hX5W_sub : X5' ∩ W ⊆ W := inter_subset_right
  have hforW : IsForestOn E' (X5' ∩ W) := by
    refine forest_of_card_le_four_no_tri_no_c4 h2E' ((card_le_card hX5W_sub).trans (le_of_eq hW4)) ?_ ?_
    · intro a ha b hb c' hc' hab hac hbc habE hacE hbcE
      have haW := (mem_inter.mp ha).2; have hbW := (mem_inter.mp hb).2; have hcW := (mem_inter.mp hc').2
      have ha5 : 5 ≤ rdeg M A a := by
        have h1 : PairDegree E' a = 5 := (mem_filter.mp (mem_inter.mp ha).1).2
        have h2' := card_le_card (filter_subset_filter (fun e => a ∈ e) (sdiff_subset : E' ⊆ E))
        change PairDegree E' a ≤ rdeg M A a at h2'; omega
      have hb5 : 5 ≤ rdeg M A b := by
        have h1 : PairDegree E' b = 5 := (mem_filter.mp (mem_inter.mp hb).1).2
        have h2' := card_le_card (filter_subset_filter (fun e => b ∈ e) (sdiff_subset : E' ⊆ E))
        change PairDegree E' b ≤ rdeg M A b at h2'; omega
      have hc5 : 5 ≤ rdeg M A c' := by
        have h1 : PairDegree E' c' = 5 := (mem_filter.mp (mem_inter.mp hc').1).2
        have h2' := card_le_card (filter_subset_filter (fun e => c' ∈ e) (sdiff_subset : E' ⊆ E))
        change PairDegree E' c' ≤ rdeg M A c' at h2'; omega
      have habR : ({a, b} : B) ∈ E := (mem_sdiff.mp habE).1
      have hacR : ({a, c'} : B) ∈ E := (mem_sdiff.mp hacE).1
      have hbcR : ({b, c'} : B) ∈ E := (mem_sdiff.mp hbcE).1
      have h6_of_M6 : ∀ v ∈ X5' ∩ W, v ∈ M6.biUnion id → 6 ≤ rdeg M A v := fun v hv hvM => by
        obtain ⟨e, heM6, hve⟩ := mem_biUnion_id.mp hvM
        have h1 := pairDegree_sdiff_one (E := E) (F := Mi0 ∪ M6) (v := v)
          (hM6max.1.1 heM6) (mem_union_right _ heM6) hve
        have hv5 : PairDegree E' v = 5 := (mem_filter.mp (mem_inter.mp hv).1).2
        change PairDegree E' v + 1 ≤ rdeg M A v at h1; omega
      have h_pair_cov : ∀ u v : V, u ∈ X5' ∩ W → v ∈ X5' ∩ W → ({u, v} : B) ∈ E →
          u ∉ T.1 → v ∉ T.1 → 6 ≤ rdeg M A u ∨ 6 ≤ rdeg M A v := fun u v hu hv huvE huT hvT => by
        have hnd := hM6max.2 {u, v} huvE (fun z hz => by
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact mem_sdiff.mpr ⟨mem_univ _, huT⟩
          · exact mem_sdiff.mpr ⟨mem_univ _, hvT⟩)
        rw [not_disjoint_iff] at hnd; obtain ⟨z, hzu, hzM⟩ := hnd
        simp only [mem_insert, mem_singleton] at hzu
        rcases hzu with hzu' | hzv'
        · exact Or.inl (h6_of_M6 u hu (hzu' ▸ hzM))
        · exact Or.inr (h6_of_M6 v hv (hzv' ▸ hzM))
      have h6_one : 6 ≤ rdeg M A a ∨ 6 ≤ rdeg M A b ∨ 6 ≤ rdeg M A c' := by
        by_cases haT : a ∈ T.1
        · have hbT : b ∉ T.1 := fun hbT => block_no_pair_edge hL hM haT hbT habR
          have hcT : c' ∉ T.1 := fun hcT => block_no_pair_edge hL hM haT hcT hacR
          rcases h_pair_cov b c' hb hc' hbcR hbT hcT with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        · by_cases hbT : b ∈ T.1
          · have hcT : c' ∉ T.1 := fun hcT => block_no_pair_edge hL hM hbT hcT hbcR
            rcases h_pair_cov a c' ha hc' hacR haT hcT with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
          · rcases h_pair_cov a b ha hb habR haT hbT with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
      rcases h6_one with ha6 | hb6 | hc6
      · exact hnotri a b c' (mem_sdiff.mp haW).2 (mem_sdiff.mp hbW).2 (mem_sdiff.mp hcW).2
          hab hac hbc ha6 hb5 hc5 habR hacR hbcR
      · exact hnotri b a c' (mem_sdiff.mp hbW).2 (mem_sdiff.mp haW).2 (mem_sdiff.mp hcW).2
          hab.symm hbc hac hb6 ha5 hc5 (Finset.pair_comm a b ▸ habR) hbcR hacR
      · exact hnotri c' a b (mem_sdiff.mp hcW).2 (mem_sdiff.mp haW).2 (mem_sdiff.mp hbW).2
          hac.symm hbc.symm hab hc6 ha5 hb5 (Finset.pair_comm a c' ▸ hacR) (Finset.pair_comm b c' ▸ hbcR) habR
    · intro a ha b hb c' hc' d hd hab hac had hbc hbd hcd habE hbcE hcdE hdaE hnoac hnobd
      have haW := (mem_inter.mp ha).2; have hbW := (mem_inter.mp hb).2
      have hcW := (mem_inter.mp hc').2; have hdW := (mem_inter.mp hd).2
      have hge5 : ∀ v ∈ X5' ∩ W, 5 ≤ rdeg M A v := fun v hv => by
        have h1 : PairDegree E' v = 5 := (mem_filter.mp (mem_inter.mp hv).1).2
        have h2' := card_le_card (filter_subset_filter (fun e => v ∈ e) (sdiff_subset : E' ⊆ E))
        change PairDegree E' v ≤ rdeg M A v at h2'; omega
      have hno_chord : ∀ u v : V, u ∈ X5' ∩ W → v ∈ X5' ∩ W → u ≠ v →
          ({u, v} : B) ∉ E' → (∃ z ∈ X5' ∩ W, z ≠ u ∧ z ≠ v ∧ ({u, z} : B) ∈ E ∧ ({v, z} : B) ∈ E) →
          ({u, v} : B) ∉ E := fun u v hu hv huv hnotE' ⟨z, hz, hzu, hzv, huzE, hvzE⟩ huvE => by
        have hmem_rem : ({u, v} : B) ∈ Mi0 ∪ M6 := by
          by_contra hnot; exact hnotE' (mem_sdiff.mpr ⟨huvE, hnot⟩)
        have hnotMi0 : ({u, v} : B) ∉ Mi0 := fun h => by
          have : x0 ∈ ({u, v} : B) := (mem_singleton.mp h) ▸ (by simp : x0 ∈ ({x0, y_in} : B))
          rcases (show x0 = u ∨ x0 = v by simpa using this) with rfl | rfl
          · exact (mem_sdiff.mp (mem_inter.mp hu).2).2 (mem_insert_self _ _)
          · exact (mem_sdiff.mp (mem_inter.mp hv).2).2 (mem_insert_self _ _)
        have hM6uv : ({u, v} : B) ∈ M6 := (mem_union.mp hmem_rem).resolve_left hnotMi0
        have hu6 : 6 ≤ rdeg M A u := by
          have h1 := pairDegree_sdiff_one (E := E) (F := Mi0 ∪ M6) (v := u) huvE (mem_union_right _ hM6uv) (by simp)
          have h5 : PairDegree E' u = 5 := (mem_filter.mp (mem_inter.mp hu).1).2
          change PairDegree E' u + 1 ≤ rdeg M A u at h1; omega
        exact hnotri u v z (mem_sdiff.mp (mem_inter.mp hu).2).2 (mem_sdiff.mp (mem_inter.mp hv).2).2
          (mem_sdiff.mp (mem_inter.mp hz).2).2 huv hzu.symm hzv.symm hu6 (hge5 v hv) (hge5 z hz) huvE huzE hvzE
      have hnoacE : ({a, c'} : B) ∉ E := hno_chord a c' ha hc' hac hnoac
        ⟨b, hb, hab.symm, hbc, (mem_sdiff.mp habE).1, Finset.pair_comm b c' ▸ (mem_sdiff.mp hbcE).1⟩
      have hnobdE : ({b, d} : B) ∉ E := hno_chord b d hb hd hbd hnobd
        ⟨c', hc', hbc.symm, hcd, (mem_sdiff.mp hbcE).1, Finset.pair_comm c' d ▸ (mem_sdiff.mp hcdE).1⟩
      exact hnoc4 a b c' d (mem_sdiff.mp haW).2 (mem_sdiff.mp hbW).2 (mem_sdiff.mp hcW).2 (mem_sdiff.mp hdW).2
        hab hac had hbc hbd hcd (hge5 a ha) (hge5 b hb) (hge5 c' hc') (hge5 d hd)
        (mem_sdiff.mp habE).1 (mem_sdiff.mp hbcE).1 (mem_sdiff.mp hcdE).1 (mem_sdiff.mp hdaE).1 hnoacE hnobdE
  have hfor : IsForestOn E' X5' := by
    have hsub : X5' ⊆ insert x0 (X5' ∩ W) := fun v hv => by
      rcases mem_insert.mp (hX5_sub hv) with rfl | hvW
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hv, hvW⟩)
    refine forest_of_subset hsub (forest_insert_deg_le1 h2E' hforW ?_)
    have hemp : nb E' x0 ∩ (X5' ∩ W) = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz => by
      have hzE : ({x0, z} : B) ∈ E := (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hz).1)).1
      exact (mem_sdiff.mp (mem_inter.mp (mem_inter.mp hz).2).2).2 (mem_insert_of_mem (mem_nb.mpr hzE))
    rw [hemp]; simp
  exact absorb_one_block hM hc hA hT_blk hMi0 hMi0_ok hM6max.1 hdeg_le5 hfor

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
