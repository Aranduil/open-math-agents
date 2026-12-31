import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/- Partial proof and split of `Erdos1182.erdos_1182.variants.small_values.R1.H1.R1.H2.R1.H1`:
proves the general triangle-free Ramsey and embedding toolkit (`exists_indep_three`,
`exists_indep_four`, `five_vert_c5`, `embed_of_indep_pred`) and fully discharges the
`n = 6` (mask `541065248`) and `n = 7` (masks `8757838336` and `33688088`) dense template
cases from scratch, splitting the remaining templates into `H1` (`n = 8`) and `H2` (`n = 9`). -/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R1_H1_R1

open SimpleGraph Finset

private lemma not_adj_of_tf {V : Type*} [DecidableEq V] {C : SimpleGraph V}
    (ht : C.CliqueFree 3) {u v w : V} (huv : C.Adj u v) (huw : C.Adj u w) : ¬ C.Adj v w := by
  intro hvw
  exact ht {u, v, w} (SimpleGraph.is3Clique_iff.mpr ⟨u, v, w, huv, huw, hvw, rfl⟩)


private lemma neighbor_indep {V : Type*} [Fintype V] [DecidableEq V] {C : SimpleGraph V} [DecidableRel C.Adj]
    (ht : C.CliqueFree 3) (v : V) : (∀ x ∈ (C.neighborFinset v), ∀ y ∈ (C.neighborFinset v), ¬ C.Adj x y) := by
  intro x hx y hy
  exact not_adj_of_tf ht ((C.mem_neighborFinset v x).mp hx) ((C.mem_neighborFinset v y).mp hy)

private lemma subset_indep {V : Type*} {C : SimpleGraph V} {I J : Finset V}
    (hJI : J ⊆ I) (hI : (∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y)) : (∀ x ∈ J, ∀ y ∈ J, ¬ C.Adj x y) :=
  fun x hx y hy => hI x (hJI hx) y (hJI hy)

private lemma indep_insert {V : Type*} [DecidableEq V] {C : SimpleGraph V} {I : Finset V} {v : V}
    (hI : (∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y)) (hv : ∀ x ∈ I, ¬ C.Adj v x) : (∀ x ∈ (insert v I), ∀ y ∈ (insert v I), ¬ C.Adj x y) := by
  intro x hx y hy
  simp only [Finset.mem_insert] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact C.loopless.irrefl _
  · exact hv y hy
  · exact fun h => hv x hx h.symm
  · exact hI x hx y hy

private lemma indep_of_large_deg_into {V : Type*} [DecidableEq V] {C : SimpleGraph V} [DecidableRel C.Adj]
    (ht : C.CliqueFree 3) {I R : Finset V}
    (hbig : ∀ w ∈ R, I.card < 2 * (I.filter (C.Adj w)).card) : (∀ x ∈ R, ∀ y ∈ R, ¬ C.Adj x y) := by
  intro u hu v hv huv
  have hdisj : Disjoint (I.filter (C.Adj u)) (I.filter (C.Adj v)) := by
    rw [Finset.disjoint_left]
    intro x hxu hxv
    exact not_adj_of_tf ht (Finset.mem_filter.mp hxu).2.symm (Finset.mem_filter.mp hxv).2.symm huv
  have hsub : I.filter (C.Adj u) ∪ I.filter (C.Adj v) ⊆ I :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard : (I.filter (C.Adj u)).card + (I.filter (C.Adj v)).card ≤ I.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  have hu' := hbig u hu
  have hv' := hbig v hv
  omega


private lemma embed_of_indep {n m : ℕ} (mask : ℕ) {C : SimpleGraph (Fin m)}
    (I : Finset (Fin m)) (hcard : n ≤ I.card) (hind : (∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y)) :
    (∃ e : Fin n ↪ Fin _, ∀ i j : Fin n, i ≠ j → (mask : ℕ).testBit ((min i j).val * n + (max i j).val) = false → ¬ C.Adj (e i) (e j)) := by
  obtain ⟨J, hJI, hJcard⟩ := Finset.exists_subset_card_eq hcard
  have heq : Fintype.card (Fin n) = Fintype.card J := by simp [hJcard]
  let iso : Fin n ≃ J := Fintype.equivOfCardEq heq
  refine ⟨iso.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
  intro i j _ _
  exact hind _ (hJI (iso i).property) _ (hJI (iso j).property)

/-- If `mask` has a vertex `a` with at least `d` true-bit neighbors, and `I` is an independent set
of size `n - 1` with `w ∉ I` having at most `d` neighbors in `I`, then `mask` embeds. -/
private lemma embed_of_indep_pred_ext {n m : ℕ} (_hn : 1 ≤ n) (mask : ℕ) {C : SimpleGraph (Fin m)}
    [DecidableRel C.Adj] (a : Fin n) (d : ℕ)
    (ha_deg : d ≤ (Finset.univ.filter (fun j : Fin n =>
      j ≠ a ∧ mask.testBit ((min a j).val * n + (max a j).val) = true)).card)
    (I : Finset (Fin m)) (hI : I.card = n - 1) (hind : (∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y))
    (w : Fin m) (hw : w ∉ I) (hdw : (I.filter (C.Adj w)).card ≤ d) :
    (∃ e : Fin n ↪ Fin _, ∀ i j : Fin n, i ≠ j → (mask : ℕ).testBit ((min i j).val * n + (max i j).val) = false → ¬ C.Adj (e i) (e j)) := by
  let S_allow := Finset.univ.filter (fun j : Fin n =>
    j ≠ a ∧ mask.testBit ((min a j).val * n + (max a j).val) = true)
  let Iw := I.filter (C.Adj w)
  have hIw_le : Iw.card ≤ S_allow.card := hdw.trans ha_deg
  obtain ⟨A1, hA1_sub, hA1_card⟩ := Finset.exists_subset_card_eq hIw_le
  have ha_not_A1 : a ∉ A1 := fun h => (Finset.mem_filter.mp (hA1_sub h)).2.1 rfl
  let A2 := (Finset.univ.erase a) \ A1
  let I2 := I \ Iw
  have hA1_sub_erase : A1 ⊆ Finset.univ.erase a := fun j hj =>
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp (hA1_sub hj)).2.1, Finset.mem_univ j⟩
  have hA2_card : A2.card = I2.card := by
    have h1 : A2.card = (Finset.univ.erase a).card - A1.card := Finset.card_sdiff_of_subset hA1_sub_erase
    have h2 : (Finset.univ.erase a).card = n - 1 := by simp
    have h3 : I2.card = I.card - Iw.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    omega
  let e1 : A1 ≃ Iw := Fintype.equivOfCardEq (by simp [hA1_card])
  let e2 : A2 ≃ I2 := Fintype.equivOfCardEq (by simp [hA2_card])
  let f : Fin n → Fin m := fun j =>
    if h1 : j = a then w
    else if h2 : j ∈ A1 then (e1 ⟨j, h2⟩).val
    else (e2 ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h1, Finset.mem_univ j⟩, h2⟩⟩).val
  have hf_mem_I : ∀ j : Fin n, j ≠ a → f j ∈ I := by
    intro j hj
    dsimp only [f]
    rw [dif_neg hj]
    split_ifs with h2
    · exact (Finset.mem_filter.mp (e1 ⟨j, h2⟩).property).1
    · exact (Finset.mem_sdiff.mp (e2 _).property).1
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_cases hi : i = a <;> by_cases hj : j = a
    · exact hi.trans hj.symm
    · exfalso; dsimp only [f] at hij; rw [dif_pos hi] at hij
      exact hw (hij ▸ hf_mem_I j hj)
    · exfalso; dsimp only [f] at hij; rw [dif_pos hj] at hij
      exact hw (hij.symm ▸ hf_mem_I i hi)
    · dsimp only [f] at hij; rw [dif_neg hi, dif_neg hj] at hij
      by_cases hi1 : i ∈ A1 <;> by_cases hj1 : j ∈ A1
      · rw [dif_pos hi1, dif_pos hj1] at hij
        have := e1.injective (Subtype.ext hij)
        exact congrArg Subtype.val this
      · exfalso; rw [dif_pos hi1, dif_neg hj1] at hij
        have hmem1 := (e1 ⟨i, hi1⟩).property
        have hmem2 := (e2 ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, hj1⟩⟩).property
        exact (Finset.mem_sdiff.mp hmem2).2 (hij ▸ hmem1)
      · exfalso; rw [dif_neg hi1, dif_pos hj1] at hij
        have hmem1 := (e2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, hi1⟩⟩).property
        have hmem2 := (e1 ⟨j, hj1⟩).property
        exact (Finset.mem_sdiff.mp hmem1).2 (hij.symm ▸ hmem2)
      · rw [dif_neg hi1, dif_neg hj1] at hij
        have := e2.injective (Subtype.ext hij)
        exact congrArg Subtype.val this
  refine ⟨⟨f, hf_inj⟩, ?_⟩
  intro i j hij hbit
  by_cases hi : i = a
  · subst hi
    have hj : j ≠ i := hij.symm
    change ¬ C.Adj (f i) (f j)
    dsimp only [f]; rw [dif_pos rfl, dif_neg hj]
    by_cases hj1 : j ∈ A1
    · exfalso
      have htrue := (Finset.mem_filter.mp (hA1_sub hj1)).2.2
      rw [hbit] at htrue; exact Bool.false_ne_true htrue
    · rw [dif_neg hj1]
      have hmem := (e2 ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, hj1⟩⟩).property
      intro hadj
      exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hmem).1, hadj⟩)
  · by_cases hj : j = a
    · subst hj
      change ¬ C.Adj (f i) (f j)
      dsimp only [f]; rw [dif_pos rfl, dif_neg hi]
      by_cases hi1 : i ∈ A1
      · exfalso
        have htrue := (Finset.mem_filter.mp (hA1_sub hi1)).2.2
        rw [min_comm, max_comm, hbit] at htrue; exact Bool.false_ne_true htrue
      · rw [dif_neg hi1]
        have hmem := (e2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, hi1⟩⟩).property
        intro hadj
        exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hmem).1, hadj.symm⟩)
    · exact hind _ (hf_mem_I i hi) _ (hf_mem_I j hj)

/-- Uniform `α ≥ n - 1` killer for any mask on `n` vertices with a vertex of allowed-degree `≥ (n-1)/2`. -/
private lemma embed_of_indep_pred {n : ℕ} (hn : 1 ≤ n) (mask : ℕ) {C : SimpleGraph (Fin (2 * n - 1))}
    [DecidableRel C.Adj] (ht : C.CliqueFree 3) (a : Fin n)
    (ha_deg : (n - 1) / 2 ≤ (Finset.univ.filter (fun j : Fin n =>
      j ≠ a ∧ mask.testBit ((min a j).val * n + (max a j).val) = true)).card)
    (I : Finset (Fin (2 * n - 1))) (hI : I.card = n - 1) (hind : (∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y)) :
    (∃ e : Fin n ↪ Fin _, ∀ i j : Fin n, i ≠ j → (mask : ℕ).testBit ((min i j).val * n + (max i j).val) = false → ¬ C.Adj (e i) (e j)) := by
  let R := Finset.univ \ I
  have hRcard : R.card = n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hI]
    omega
  by_cases hext : ∃ w ∈ R, (I.filter (C.Adj w)).card ≤ (n - 1) / 2
  · obtain ⟨w, hwR, hdw⟩ := hext
    exact embed_of_indep_pred_ext hn mask a ((n - 1) / 2) ha_deg I hI hind w
      (Finset.mem_sdiff.mp hwR).2 hdw
  · push Not at hext
    have hRind : (∀ x ∈ R, ∀ y ∈ R, ¬ C.Adj x y) := indep_of_large_deg_into ht (I := I) (fun w hw => by have := hext w hw; omega)
    exact embed_of_indep mask R (by omega) hRind

/-- R(3, 3) = 6 on any subset `S` with `6 ≤ S.card`. -/
private lemma exists_indep_three {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) [DecidableRel C.Adj] (ht : C.CliqueFree 3)
    (S : Finset V) (hS : 6 ≤ S.card) :
    ∃ J ⊆ S, J.card = 3 ∧ (∀ x ∈ J, ∀ y ∈ J, ¬ C.Adj x y) := by
  by_cases hhi : ∃ v ∈ S, 3 ≤ (S.filter (C.Adj v)).card
  · obtain ⟨v, _, hdv⟩ := hhi
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hdv
    refine ⟨J, hJsub.trans (Finset.filter_subset _ _), hJcard, ?_⟩
    intro x hx y hy
    exact not_adj_of_tf ht (Finset.mem_filter.mp (hJsub hx)).2 (Finset.mem_filter.mp (hJsub hy)).2
  · push Not at hhi
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    let N := S.filter (C.Adj x)
    let R := (S.erase x) \ N
    have hN_le : N.card ≤ 2 := Nat.le_of_lt_succ (hhi x hx)
    have hR_card : 3 ≤ R.card := by
      have hsub : N ⊆ S.erase x := fun y hy =>
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hy).2.ne', (Finset.mem_filter.mp hy).1⟩
      have h1 : R.card = (S.erase x).card - N.card := Finset.card_sdiff_of_subset hsub
      have h2 : (S.erase x).card = S.card - 1 := Finset.card_erase_of_mem hx
      omega
    obtain ⟨T, hTR, hTcard⟩ := Finset.exists_subset_card_eq hR_card
    have hx_not_adj_T : ∀ y ∈ T, ¬ C.Adj x y := fun y hy hadj =>
      (Finset.mem_sdiff.mp (hTR hy)).2 (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (hTR hy)).1, hadj⟩)
    have hx_not_T : x ∉ T := fun hxT => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hTR hxT)).1).1 rfl
    by_cases hind : (∀ x ∈ T, ∀ y ∈ T, ¬ C.Adj x y)
    · exact ⟨T, hTR.trans (Finset.sdiff_subset.trans (Finset.erase_subset _ _)), hTcard, hind⟩
    · push Not at hind
      obtain ⟨a, ha, b, hb, hab⟩ := hind
      have hrest : 1 ≤ ((T.erase a).erase b).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.ne.symm, hb⟩), Finset.card_erase_of_mem ha]
        omega
      obtain ⟨c, hc⟩ := Finset.card_pos.mp hrest
      have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
      have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      have hcT : c ∈ T := Finset.mem_of_mem_erase (Finset.mem_erase.mp hc).2
      have hno_both : ¬ C.Adj c a ∨ ¬ C.Adj c b := by
        by_contra! h
        exact not_adj_of_tf ht hab h.1.symm h.2.symm
      rcases hno_both with hna | hnb
      · refine ⟨{x, a, c}, ?_, ?_, ?_⟩
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hx
          · exact Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (hTR ha)).1
          · exact Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (hTR hcT)).1
        · have hxa : x ≠ a := fun h => hx_not_T (h ▸ ha)
          have hxc : x ≠ c := fun h => hx_not_T (h ▸ hcT)
          simp [Finset.card_insert_of_notMem, hxa, hxc, hca.symm]
        · exact indep_insert (indep_insert (fun p hp q hq => by simp at hp hq; subst hp hq; exact C.loopless.irrefl _)
            (fun p hp => by simp at hp; subst hp; exact fun h => hna h.symm))
            (fun p hp => by simp at hp; rcases hp with rfl | rfl <;> exact hx_not_adj_T _ ‹_›)
      · refine ⟨{x, b, c}, ?_, ?_, ?_⟩
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hx
          · exact Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (hTR hb)).1
          · exact Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (hTR hcT)).1
        · have hxb : x ≠ b := fun h => hx_not_T (h ▸ hb)
          have hxc : x ≠ c := fun h => hx_not_T (h ▸ hcT)
          simp [Finset.card_insert_of_notMem, hxb, hxc, hcb.symm]
        · exact indep_insert (indep_insert (fun p hp q hq => by simp at hp hq; subst hp hq; exact C.loopless.irrefl _)
            (fun p hp => by simp at hp; subst hp; exact fun h => hnb h.symm))
            (fun p hp => by simp at hp; rcases hp with rfl | rfl <;> exact hx_not_adj_T _ ‹_›)

/-- Handshaking lemma on an induced subset `S`: `∑ v ∈ S, (S.filter (C.Adj v)).card` is even. -/
private lemma even_sum_deg_subset {V : Type*} [DecidableEq V] (C : SimpleGraph V) [DecidableRel C.Adj]
    (S : Finset V) : Even (∑ v ∈ S, (S.filter (C.Adj v)).card) := by
  let H : SimpleGraph S := C.induce (S : Set V)
  have hdeg : ∀ v : S, H.degree v = (S.filter (C.Adj v.val)).card := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ => w.val) ?_ ?_ ?_
    · intro w hw
      have := (H.mem_neighborFinset v w).mp hw
      exact Finset.mem_filter.mpr ⟨w.property, this⟩
    · intro w1 _ w2 _ h; exact Subtype.ext h
    · intro u hu
      obtain ⟨huS, hadj⟩ := Finset.mem_filter.mp hu
      exact ⟨⟨u, huS⟩, (H.mem_neighborFinset v ⟨u, huS⟩).mpr hadj, rfl⟩
  have hsum : ∑ v ∈ S, (S.filter (C.Adj v)).card = ∑ v : S, H.degree v := by
    rw [← Finset.sum_attach S]
    exact Finset.sum_congr rfl fun v _ => (hdeg v).symm
  rw [hsum, H.sum_degrees_eq_twice_card_edges]
  exact even_two_mul _

/-- R(3, 4) = 9 on any subset `S` with `9 ≤ S.card`. -/
private lemma exists_indep_four {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) [DecidableRel C.Adj] (ht : C.CliqueFree 3)
    (S : Finset V) (hS : 9 ≤ S.card) :
    ∃ I ⊆ S, I.card = 4 ∧ (∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y) := by
  by_cases hhi : ∃ v ∈ S, 4 ≤ (S.filter (C.Adj v)).card
  · obtain ⟨v, _, hdv⟩ := hhi
    obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hdv
    refine ⟨I, hIsub.trans (Finset.filter_subset _ _), hIcard, ?_⟩
    intro x hx y hy
    exact not_adj_of_tf ht (Finset.mem_filter.mp (hIsub hx)).2 (Finset.mem_filter.mp (hIsub hy)).2
  · push Not at hhi
    have hlow : ∃ v ∈ S, (S.filter (C.Adj v)).card + 7 ≤ S.card := by
      by_cases h10 : 10 ≤ S.card
      · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        exact ⟨v, hv, by have := hhi v hv; omega⟩
      · have h9 : S.card = 9 := by omega
        by_contra! hall
        have hreg : ∀ v ∈ S, (S.filter (C.Adj v)).card = 3 := fun v hv => by
          have := hhi v hv; have := hall v hv; omega
        have hev := even_sum_deg_subset C S
        rw [Finset.sum_congr rfl hreg, Finset.sum_const, smul_eq_mul, h9] at hev
        norm_num at hev
    obtain ⟨v, hv, hdv⟩ := hlow
    let R := (S.erase v) \ S.filter (C.Adj v)
    have hRcard : 6 ≤ R.card := by
      have hsub : S.filter (C.Adj v) ⊆ S.erase v := fun y hy =>
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hy).2.ne', (Finset.mem_filter.mp hy).1⟩
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem hv]
      omega
    obtain ⟨J, hJR, hJcard, hJind⟩ := exists_indep_three C ht R hRcard
    have hvJ : v ∉ J := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hJR h)).1).1 rfl
    refine ⟨insert v J, Finset.insert_subset hv (hJR.trans (Finset.sdiff_subset.trans (Finset.erase_subset _ _))),
      by rw [Finset.card_insert_of_notMem hvJ, hJcard], ?_⟩
    exact indep_insert hJind fun y hy hadj =>
      (Finset.mem_sdiff.mp (hJR hy)).2 (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (hJR hy)).1, hadj⟩)

/-- A 5-vertex triangle-free subset `S` with no independent set of size 3 is a 5-cycle. -/
private lemma five_vert_c5 {V : Type*} [DecidableEq V] (C : SimpleGraph V) [DecidableRel C.Adj]
    (ht : C.CliqueFree 3) (S : Finset V) (hS : S.card = 5)
    (hno3 : ∀ J ⊆ S, J.card = 3 → ¬ (∀ x ∈ J, ∀ y ∈ J, ¬ C.Adj x y)) :
    ∃ h0 h1 h2 h3 h4 : V,
      h0 ∈ S ∧ h1 ∈ S ∧ h2 ∈ S ∧ h3 ∈ S ∧ h4 ∈ S ∧
      h0 ≠ h1 ∧ h0 ≠ h2 ∧ h0 ≠ h3 ∧ h0 ≠ h4 ∧ h1 ≠ h2 ∧ h1 ≠ h3 ∧ h1 ≠ h4 ∧
      h2 ≠ h3 ∧ h2 ≠ h4 ∧ h3 ≠ h4 ∧
      C.Adj h0 h1 ∧ C.Adj h1 h2 ∧ C.Adj h2 h3 ∧ C.Adj h3 h4 ∧ C.Adj h4 h0 := by
  have hdeg_le : ∀ u ∈ S, (S.filter (C.Adj u)).card ≤ 2 := by
    intro u hu
    by_contra! h3
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq h3
    exact hno3 J (hJsub.trans (Finset.filter_subset _ _)) hJcard
      (fun x hx y hy => not_adj_of_tf ht (Finset.mem_filter.mp (hJsub hx)).2 (Finset.mem_filter.mp (hJsub hy)).2)
  have hdeg_eq : ∀ u ∈ S, (S.filter (C.Adj u)).card = 2 := by
    intro u hu
    have hle := hdeg_le u hu
    by_contra hne
    have hle1 : (S.filter (C.Adj u)).card ≤ 1 := by omega
    let R := (S.erase u) \ S.filter (C.Adj u)
    have hRcard : 3 ≤ R.card := by
      have hsub : S.filter (C.Adj u) ⊆ S.erase u := fun y hy =>
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hy).2.ne', (Finset.mem_filter.mp hy).1⟩
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem hu, hS]
      omega
    obtain ⟨T, hTR, hTcard⟩ := Finset.exists_subset_card_eq hRcard
    obtain ⟨a, b, c, hab, hac, hbc, hTeq⟩ := Finset.card_eq_three.mp hTcard
    have haR : a ∈ R := hTR (hTeq ▸ by simp)
    have hbR : b ∈ R := hTR (hTeq ▸ by simp)
    have hcR : c ∈ R := hTR (hTeq ▸ by simp)
    have hnot_all : ¬ C.Adj a b ∨ ¬ C.Adj a c ∨ ¬ C.Adj b c := by
      by_contra! h
      exact not_adj_of_tf ht h.1 h.2.1 h.2.2
    have hpair : ∃ x ∈ R, ∃ y ∈ R, x ≠ y ∧ ¬ C.Adj x y := by
      rcases hnot_all with h | h | h
      · exact ⟨a, haR, b, hbR, hab, h⟩
      · exact ⟨a, haR, c, hcR, hac, h⟩
      · exact ⟨b, hbR, c, hcR, hbc, h⟩
    obtain ⟨x, hxR, y, hyR, hxy, hna⟩ := hpair
    have hxu : u ≠ x := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hxR).1).1.symm
    have hyu : u ≠ y := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hyR).1).1.symm
    have hxS : x ∈ S := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hxR).1
    have hyS : y ∈ S := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hyR).1
    have hux : ¬ C.Adj u x := fun h => (Finset.mem_sdiff.mp hxR).2 (Finset.mem_filter.mpr ⟨hxS, h⟩)
    have huy : ¬ C.Adj u y := fun h => (Finset.mem_sdiff.mp hyR).2 (Finset.mem_filter.mpr ⟨hyS, h⟩)
    refine hno3 {u, x, y} ?_ ?_ ?_
    · intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> assumption
    · simp [Finset.card_insert_of_notMem, hxu, hyu, hxy]
    · exact indep_insert (indep_insert (fun p hp q hq => by simp at hp hq; subst hp hq; exact C.loopless.irrefl _)
        (fun p hp => by simp at hp; subst hp; exact hna))
        (fun p hp => by simp at hp; rcases hp with rfl | rfl <;> assumption)
  obtain ⟨h0, hh0⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨h1, h4, h14, hN0⟩ := Finset.card_eq_two.mp (hdeg_eq h0 hh0)
  have hh1_mem : h1 ∈ S.filter (C.Adj h0) := hN0 ▸ by simp
  have hh4_mem : h4 ∈ S.filter (C.Adj h0) := hN0 ▸ by simp
  have hh1S : h1 ∈ S := (Finset.mem_filter.mp hh1_mem).1
  have hh4S : h4 ∈ S := (Finset.mem_filter.mp hh4_mem).1
  have h01 : C.Adj h0 h1 := (Finset.mem_filter.mp hh1_mem).2
  have h04 : C.Adj h0 h4 := (Finset.mem_filter.mp hh4_mem).2
  have hn14 : ¬ C.Adj h1 h4 := not_adj_of_tf ht h01 h04
  -- Neighbors of h1 in S: one is h0, the other is h2
  have h0_in_N1 : h0 ∈ S.filter (C.Adj h1) := Finset.mem_filter.mpr ⟨hh0, h01.symm⟩
  have hN1_rem : ((S.filter (C.Adj h1)).erase h0).card = 1 := by
    rw [Finset.card_erase_of_mem h0_in_N1, hdeg_eq h1 hh1S]
  obtain ⟨h2, hN1_eq⟩ := Finset.card_eq_one.mp hN1_rem
  have hh2_mem : h2 ∈ (S.filter (C.Adj h1)).erase h0 := hN1_eq ▸ by simp
  have h20 : h2 ≠ h0 := (Finset.mem_erase.mp hh2_mem).1
  have hh2S : h2 ∈ S := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hh2_mem)).1
  have h12 : C.Adj h1 h2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hh2_mem)).2
  have h24 : h2 ≠ h4 := fun h => hn14 (h ▸ h12)
  -- Remaining vertex h3 of S \ {h0, h1, h2, h4}
  let four : Finset V := {h0, h1, h2, h4}
  have hfour_sub : four ⊆ S := by
    intro z hz; simp only [four, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hfour_card : four.card = 4 := by
    simp [four, Finset.card_insert_of_notMem, h01.ne, h20.symm, h04.ne, h12.ne, h14, h24]
  have hrem_card : (S \ four).card = 1 := by
    rw [Finset.card_sdiff_of_subset hfour_sub, hS, hfour_card]
  obtain ⟨h3, hrem_eq⟩ := Finset.card_eq_one.mp hrem_card
  have hh3_mem : h3 ∈ S \ four := hrem_eq ▸ by simp
  have hh3S : h3 ∈ S := (Finset.mem_sdiff.mp hh3_mem).1
  have hh3_not : h3 ∉ four := (Finset.mem_sdiff.mp hh3_mem).2
  have h30 : h3 ≠ h0 := fun h => hh3_not (by simp [four, h])
  have h31 : h3 ≠ h1 := fun h => hh3_not (by simp [four, h])
  have h32 : h3 ≠ h2 := fun h => hh3_not (by simp [four, h])
  have h34 : h3 ≠ h4 := fun h => hh3_not (by simp [four, h])
  -- h3 has degree 2 in S, and cannot be adjacent to h0 (whose N is {h1, h4}) or h1 (whose N is {h0, h2})
  have hn03 : ¬ C.Adj h0 h3 := by
    intro h
    have : h3 ∈ S.filter (C.Adj h0) := Finset.mem_filter.mpr ⟨hh3S, h⟩
    rw [hN0] at this; simp [h31, h34] at this
  have hn13 : ¬ C.Adj h1 h3 := by
    intro h
    have hmem : h3 ∈ (S.filter (C.Adj h1)).erase h0 :=
      Finset.mem_erase.mpr ⟨h30, Finset.mem_filter.mpr ⟨hh3S, h⟩⟩
    rw [hN1_eq] at hmem; simp [h32] at hmem
  have hN3_sub : S.filter (C.Adj h3) ⊆ {h2, h4} := by
    intro z hz
    obtain ⟨hzS, h3z⟩ := Finset.mem_filter.mp hz
    have hz_in : z ∈ insert h3 four := by
      by_contra hnot
      have : z ∈ S \ four := Finset.mem_sdiff.mpr ⟨hzS, fun h => hnot (Finset.mem_insert_of_mem h)⟩
      rw [hrem_eq] at this; simp at this; exact hnot (this ▸ Finset.mem_insert_self _ _)
    simp only [four, Finset.mem_insert, Finset.mem_singleton] at hz_in ⊢
    rcases hz_in with rfl | rfl | rfl | rfl | rfl
    · exact absurd h3z (C.loopless.irrefl _)
    · exact absurd h3z.symm hn03
    · exact absurd h3z.symm hn13
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hN3_eq : S.filter (C.Adj h3) = {h2, h4} := by
    apply Finset.eq_of_subset_of_card_le hN3_sub
    rw [hdeg_eq h3 hh3S, Finset.card_pair h24]
  have h32_adj : C.Adj h3 h2 := (Finset.mem_filter.mp (by rw [hN3_eq]; simp : h2 ∈ S.filter (C.Adj h3))).2
  have h34_adj : C.Adj h3 h4 := (Finset.mem_filter.mp (by rw [hN3_eq]; simp : h4 ∈ S.filter (C.Adj h3))).2
  exact ⟨h0, h1, h2, h3, h4, hh0, hh1S, hh2S, hh3S, hh4S,
    h01.ne, h20.symm, h30.symm, h04.ne, h12.ne, h31.symm, h14, h32.symm, h24, h34,
    h01, h12, h32_adj.symm, h34_adj, h04.symm⟩

/- ### Case `n = 6`, `2n - 1 = 11`, mask `541065248` (`P_4 ⊔ 2 K_1`) -/

/-- Direct witness builder for `n = 6`, mask `541065248` (allowed edges: `(0,5), (3,4), (4,5)`). -/
private lemma embed_n6_of_six {C : SimpleGraph (Fin 11)}
    (v0 v1 v2 v3 v4 v5 : Fin 11)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4) (h05 : v0 ≠ v5)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h25 : v2 ≠ v5)
    (h34 : v3 ≠ v4) (h35 : v3 ≠ v5) (h45 : v4 ≠ v5)
    (na01 : ¬ C.Adj v0 v1) (na02 : ¬ C.Adj v0 v2) (na03 : ¬ C.Adj v0 v3) (na04 : ¬ C.Adj v0 v4)
    (na12 : ¬ C.Adj v1 v2) (na13 : ¬ C.Adj v1 v3) (na14 : ¬ C.Adj v1 v4) (na15 : ¬ C.Adj v1 v5)
    (na23 : ¬ C.Adj v2 v3) (na24 : ¬ C.Adj v2 v4) (na25 : ¬ C.Adj v2 v5)
    (na35 : ¬ C.Adj v3 v5) :
    (∃ e : Fin 6 ↪ Fin _, ∀ i j : Fin 6, i ≠ j → (541065248 : ℕ).testBit ((min i j).val * 6 + (max i j).val) = false → ¬ C.Adj (e i) (e j)) := by
  let f : Fin 6 → Fin 11 := ![v0, v1, v2, v3, v4, v5]
  have hfinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    all_goals first
      | exact absurd hij h01 | exact absurd hij h01.symm
      | exact absurd hij h02 | exact absurd hij h02.symm
      | exact absurd hij h03 | exact absurd hij h03.symm
      | exact absurd hij h04 | exact absurd hij h04.symm
      | exact absurd hij h05 | exact absurd hij h05.symm
      | exact absurd hij h12 | exact absurd hij h12.symm
      | exact absurd hij h13 | exact absurd hij h13.symm
      | exact absurd hij h14 | exact absurd hij h14.symm
      | exact absurd hij h15 | exact absurd hij h15.symm
      | exact absurd hij h23 | exact absurd hij h23.symm
      | exact absurd hij h24 | exact absurd hij h24.symm
      | exact absurd hij h25 | exact absurd hij h25.symm
      | exact absurd hij h34 | exact absurd hij h34.symm
      | exact absurd hij h35 | exact absurd hij h35.symm
      | exact absurd hij h45 | exact absurd hij h45.symm
  refine ⟨⟨f, hfinj⟩, ?_⟩
  intro i j hij hbit
  fin_cases i <;> fin_cases j <;> dsimp [f] at hbit ⊢
  all_goals first
    | exact absurd rfl hij
    | (exfalso; revert hbit; decide)
    | exact na01 | exact fun h => na01 h.symm
    | exact na02 | exact fun h => na02 h.symm
    | exact na03 | exact fun h => na03 h.symm
    | exact na04 | exact fun h => na04 h.symm
    | exact na12 | exact fun h => na12 h.symm
    | exact na13 | exact fun h => na13 h.symm
    | exact na14 | exact fun h => na14 h.symm
    | exact na15 | exact fun h => na15 h.symm
    | exact na23 | exact fun h => na23 h.symm
    | exact na24 | exact fun h => na24 h.symm
    | exact na25 | exact fun h => na25 h.symm
    | exact na35 | exact fun h => na35 h.symm

/-- Any 4-vertex triangle-free `Q` with `deg_Q ≤ 2` and `∑ deg_Q ≤ 6`, plus two isolated vertices
`u, v` outside `Q` (non-adjacent to each other and to `Q`), embeds `P_4 ⊔ 2 K_1`. -/
private lemma embed_n6_of_p4_subset {C : SimpleGraph (Fin 11)} [DecidableRel C.Adj]
    (ht : C.CliqueFree 3) (Q : Finset (Fin 11)) (hQ : Q.card = 4)
    (hdeg_le : ∀ x ∈ Q, (Q.filter (C.Adj x)).card ≤ 2)
    (hsum_le : ∑ x ∈ Q, (Q.filter (C.Adj x)).card ≤ 6)
    (u v : Fin 11) (huv_ne : u ≠ v) (huv_na : ¬ C.Adj u v)
    (huQ : u ∉ Q) (hvQ : v ∉ Q)
    (hu_na : ∀ x ∈ Q, ¬ C.Adj u x) (hv_na : ∀ x ∈ Q, ¬ C.Adj v x) :
    (∃ e : Fin 6 ↪ Fin _, ∀ i j : Fin 6, i ≠ j → (541065248 : ℕ).testBit ((min i j).val * 6 + (max i j).val) = false → ¬ C.Adj (e i) (e j)) := by
  have hlow : ∃ a ∈ Q, (Q.filter (C.Adj a)).card ≤ 1 := by
    by_contra! hall
    have : 8 ≤ ∑ x ∈ Q, (Q.filter (C.Adj x)).card :=
      calc 8 = ∑ _x ∈ Q, 2 := by simp [hQ]
        _ ≤ ∑ x ∈ Q, (Q.filter (C.Adj x)).card := Finset.sum_le_sum fun x hx => hall x hx
    omega
  obtain ⟨a, haQ, hda⟩ := hlow
  have hua : u ≠ a := fun h => huQ (h ▸ haQ)
  have hva : v ≠ a := fun h => hvQ (h ▸ haQ)
  by_cases hd0 : (Q.filter (C.Adj a)).card = 0
  · have ha_na : ∀ x ∈ Q, ¬ C.Adj a x := fun x hx hadj => by
      have : x ∈ Q.filter (C.Adj a) := Finset.mem_filter.mpr ⟨hx, hadj⟩
      rw [Finset.card_eq_zero.mp hd0] at this; exact absurd this (Finset.notMem_empty _)
    have hrem : (Q.erase a).card = 3 := by rw [Finset.card_erase_of_mem haQ, hQ]
    obtain ⟨b, c, d, hbc, hbd, hcd, heq⟩ := Finset.card_eq_three.mp hrem
    have hb_mem : b ∈ Q.erase a := heq ▸ by simp
    have hc_mem : c ∈ Q.erase a := heq ▸ by simp
    have hd_mem : d ∈ Q.erase a := heq ▸ by simp
    have hbQ : b ∈ Q := Finset.mem_of_mem_erase hb_mem
    have hcQ : c ∈ Q := Finset.mem_of_mem_erase hc_mem
    have hdQ : d ∈ Q := Finset.mem_of_mem_erase hd_mem
    have hba : b ≠ a := (Finset.mem_erase.mp hb_mem).1
    have hca : c ≠ a := (Finset.mem_erase.mp hc_mem).1
    have hda' : d ≠ a := (Finset.mem_erase.mp hd_mem).1
    have hnot_all : ¬ C.Adj b c ∨ ¬ C.Adj b d ∨ ¬ C.Adj c d := by
      by_contra! h; exact not_adj_of_tf ht h.1 h.2.1 h.2.2
    have hbuild : ∀ p q r : Fin 11, p ∈ Q → q ∈ Q → r ∈ Q →
        p ≠ q → p ≠ r → q ≠ r → p ≠ a → q ≠ a → r ≠ a → ¬ C.Adj p r →
        (∃ e : Fin 6 ↪ Fin _, ∀ i j : Fin 6, i ≠ j → (541065248 : ℕ).testBit ((min i j).val * 6 + (max i j).val) = false → ¬ C.Adj (e i) (e j)) := by
      intro p q r hpQ hqQ hrQ hpq hpr hqr hpa hqa hra hnpr
      exact embed_n6_of_six p u v a r q
        (fun h => huQ (h ▸ hpQ)) (fun h => hvQ (h ▸ hpQ)) hpa hpr hpq
        huv_ne (fun h => huQ (h ▸ haQ)) (fun h => huQ (h ▸ hrQ)) (fun h => huQ (h ▸ hqQ))
        (fun h => hvQ (h ▸ haQ)) (fun h => hvQ (h ▸ hrQ)) (fun h => hvQ (h ▸ hqQ))
        hra.symm hqa.symm hqr.symm
        (fun h => hu_na p hpQ h.symm) (fun h => hv_na p hpQ h.symm) (fun h => ha_na p hpQ h.symm) hnpr
        huv_na (hu_na a haQ) (hu_na r hrQ) (hu_na q hqQ)
        (hv_na a haQ) (hv_na r hrQ) (hv_na q hqQ)
        (ha_na q hqQ)
    rcases hnot_all with h | h | h
    · exact hbuild b d c hbQ hdQ hcQ hbd hbc hcd.symm hba hda' hca h
    · exact hbuild b c d hbQ hcQ hdQ hbc hbd hcd hba hca hda' h
    · exact hbuild c b d hcQ hbQ hdQ hbc.symm hcd hbd hca hba hda' h
  · have hd1 : (Q.filter (C.Adj a)).card = 1 := by omega
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hd1
    have hb_mem : b ∈ Q.filter (C.Adj a) := hb_eq ▸ by simp
    have hbQ : b ∈ Q := (Finset.mem_filter.mp hb_mem).1
    have hab : C.Adj a b := (Finset.mem_filter.mp hb_mem).2
    have hrem : ((Q.erase a).erase b).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.ne.symm, hbQ⟩), Finset.card_erase_of_mem haQ, hQ]
    obtain ⟨c, d, hcd, hcd_eq⟩ := Finset.card_eq_two.mp hrem
    have hc_mem : c ∈ (Q.erase a).erase b := hcd_eq ▸ by simp
    have hd_mem : d ∈ (Q.erase a).erase b := hcd_eq ▸ by simp
    have hcb : c ≠ b := (Finset.mem_erase.mp hc_mem).1
    have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_mem).2).1
    have hcQ : c ∈ Q := Finset.mem_of_mem_erase (Finset.mem_erase.mp hc_mem).2
    have hdb : d ≠ b := (Finset.mem_erase.mp hd_mem).1
    have hda' : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hd_mem).2).1
    have hdQ : d ∈ Q := Finset.mem_of_mem_erase (Finset.mem_erase.mp hd_mem).2
    have hnac : ¬ C.Adj a c := fun h => by
      have : c ∈ Q.filter (C.Adj a) := Finset.mem_filter.mpr ⟨hcQ, h⟩
      rw [hb_eq] at this; exact hcb (Finset.mem_singleton.mp this)
    have hnad : ¬ C.Adj a d := fun h => by
      have : d ∈ Q.filter (C.Adj a) := Finset.mem_filter.mpr ⟨hdQ, h⟩
      rw [hb_eq] at this; exact hdb (Finset.mem_singleton.mp this)
    have hnb : ¬ C.Adj b c ∨ ¬ C.Adj b d := by
      by_contra! h
      have h3 : ({a, c, d} : Finset (Fin 11)) ⊆ Q.filter (C.Adj b) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨haQ, hab.symm⟩
        · exact Finset.mem_filter.mpr ⟨hcQ, h.1⟩
        · exact Finset.mem_filter.mpr ⟨hdQ, h.2⟩
      have hcard3 : ({a, c, d} : Finset (Fin 11)).card = 3 := by
        simp [Finset.card_insert_of_notMem, hca.symm, hda'.symm, hcd]
      have := (Finset.card_le_card h3).trans (hdeg_le b hbQ)
      omega
    rcases hnb with hnbc | hnbd
    · exact embed_n6_of_six a u v c d b
        hua.symm hva.symm hca.symm hda'.symm hab.ne
        huv_ne (fun h => huQ (h ▸ hcQ)) (fun h => huQ (h ▸ hdQ)) (fun h => huQ (h ▸ hbQ))
        (fun h => hvQ (h ▸ hcQ)) (fun h => hvQ (h ▸ hdQ)) (fun h => hvQ (h ▸ hbQ))
        hcd hcb hdb
        (fun h => hu_na a haQ h.symm) (fun h => hv_na a haQ h.symm) hnac hnad
        huv_na (hu_na c hcQ) (hu_na d hdQ) (hu_na b hbQ)
        (hv_na c hcQ) (hv_na d hdQ) (hv_na b hbQ)
        (fun h => hnbc h.symm)
    · exact embed_n6_of_six a u v d c b
        hua.symm hva.symm hda'.symm hca.symm hab.ne
        huv_ne (fun h => huQ (h ▸ hdQ)) (fun h => huQ (h ▸ hcQ)) (fun h => huQ (h ▸ hbQ))
        (fun h => hvQ (h ▸ hdQ)) (fun h => hvQ (h ▸ hcQ)) (fun h => hvQ (h ▸ hbQ))
        hcd.symm hdb hcb
        (fun h => hu_na a haQ h.symm) (fun h => hv_na a haQ h.symm) hnad hnac
        huv_na (hu_na d hdQ) (hu_na c hcQ) (hu_na b hbQ)
        (hv_na d hdQ) (hv_na c hcQ) (hv_na b hbQ)
        (fun h => hnbd h.symm)

/-- Given independent `I` of size 4 and `u ≠ v` outside `I` with `deg_I(u) ≤ 1, deg_I(v) ≤ 1`,
embed `P_4 ⊔ 2 K_1`. -/
private lemma embed_n6_of_indep4_deg1 {C : SimpleGraph (Fin 11)} [DecidableRel C.Adj]
    (ht : C.CliqueFree 3) (I : Finset (Fin 11)) (hI : I.card = 4) (hind : (∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y))
    (u v : Fin 11) (huv : u ≠ v) (huI : u ∉ I) (hvI : v ∉ I)
    (hdu : (I.filter (C.Adj u)).card ≤ 1) (hdv : (I.filter (C.Adj v)).card ≤ 1) :
    (∃ e : Fin 6 ↪ Fin _, ∀ i j : Fin 6, i ≠ j → (541065248 : ℕ).testBit ((min i j).val * 6 + (max i j).val) = false → ¬ C.Adj (e i) (e j)) := by
  have ha_deg : (6 - 1) / 2 ≤ (Finset.univ.filter (fun j : Fin 6 =>
      j ≠ (5 : Fin 6) ∧ (541065248 : ℕ).testBit ((min (5 : Fin 6) j).val * 6 + (max (5 : Fin 6) j).val) = true)).card := by
    decide
  by_cases hu0 : (I.filter (C.Adj u)).card = 0
  · refine embed_of_indep_pred (by omega) 541065248 ht (5 : Fin 6) ha_deg (insert u I)
      (by rw [Finset.card_insert_of_notMem huI, hI]) (indep_insert hind fun x hx hadj => ?_)
    have : x ∈ I.filter (C.Adj u) := Finset.mem_filter.mpr ⟨hx, hadj⟩
    rw [Finset.card_eq_zero.mp hu0] at this; exact absurd this (Finset.notMem_empty _)
  by_cases hv0 : (I.filter (C.Adj v)).card = 0
  · refine embed_of_indep_pred (by omega) 541065248 ht (5 : Fin 6) ha_deg (insert v I)
      (by rw [Finset.card_insert_of_notMem hvI, hI]) (indep_insert hind fun x hx hadj => ?_)
    have : x ∈ I.filter (C.Adj v) := Finset.mem_filter.mpr ⟨hx, hadj⟩
    rw [Finset.card_eq_zero.mp hv0] at this; exact absurd this (Finset.notMem_empty _)
  have hdu1 : (I.filter (C.Adj u)).card = 1 := by omega
  have hdv1 : (I.filter (C.Adj v)).card = 1 := by omega
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hdu1
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hdv1
  have haI : a ∈ I := (Finset.mem_filter.mp (by rw [ha_eq]; simp : a ∈ I.filter (C.Adj u))).1
  have hua : C.Adj u a := (Finset.mem_filter.mp (by rw [ha_eq]; simp : a ∈ I.filter (C.Adj u))).2
  have hbI : b ∈ I := (Finset.mem_filter.mp (by rw [hb_eq]; simp : b ∈ I.filter (C.Adj v))).1
  have hvb : C.Adj v b := (Finset.mem_filter.mp (by rw [hb_eq]; simp : b ∈ I.filter (C.Adj v))).2
  have hnu : ∀ x ∈ I, x ≠ a → ¬ C.Adj u x := fun x hx hxa hadj => by
    have : x ∈ I.filter (C.Adj u) := Finset.mem_filter.mpr ⟨hx, hadj⟩
    rw [ha_eq] at this; exact hxa (Finset.mem_singleton.mp this)
  have hnv : ∀ x ∈ I, x ≠ b → ¬ C.Adj v x := fun x hx hxb hadj => by
    have : x ∈ I.filter (C.Adj v) := Finset.mem_filter.mpr ⟨hx, hadj⟩
    rw [hb_eq] at this; exact hxb (Finset.mem_singleton.mp this)
  by_cases hab : a = b
  · subst hab
    have hnuv : ¬ C.Adj u v := not_adj_of_tf ht hua.symm hvb.symm
    have hrem : (I.erase a).card = 3 := by rw [Finset.card_erase_of_mem haI, hI]
    obtain ⟨c, d, e, hcd, hce, hde, hrem_eq⟩ := Finset.card_eq_three.mp hrem
    have hc_m : c ∈ I.erase a := hrem_eq ▸ by simp
    have hd_m : d ∈ I.erase a := hrem_eq ▸ by simp
    have he_m : e ∈ I.erase a := hrem_eq ▸ by simp
    have hcI : c ∈ I := Finset.mem_of_mem_erase hc_m
    have hdI : d ∈ I := Finset.mem_of_mem_erase hd_m
    have heI : e ∈ I := Finset.mem_of_mem_erase he_m
    have hca : c ≠ a := (Finset.mem_erase.mp hc_m).1
    have hda : d ≠ a := (Finset.mem_erase.mp hd_m).1
    have hea : e ≠ a := (Finset.mem_erase.mp he_m).1
    exact embed_n6_of_six u c d e v a
      (fun h => huI (h ▸ hcI)) (fun h => huI (h ▸ hdI)) (fun h => huI (h ▸ heI)) huv (fun h => huI (h ▸ haI))
      hcd hce (fun h => hvI (h ▸ hcI)) hca
      hde (fun h => hvI (h ▸ hdI)) hda
      (fun h => hvI (h ▸ heI)) hea (fun h => hvI (h ▸ haI))
      (hnu c hcI hca) (hnu d hdI hda) (hnu e heI hea) hnuv
      (hind c hcI d hdI) (hind c hcI e heI) (fun h => hnv c hcI hca h.symm) (hind c hcI a haI)
      (hind d hdI e heI) (fun h => hnv d hdI hda h.symm) (hind d hdI a haI)
      (hind e heI a haI)
  · have hrem : ((I.erase a).erase b).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hab, hbI⟩), Finset.card_erase_of_mem haI, hI]
    obtain ⟨c, d, hcd, hrem_eq⟩ := Finset.card_eq_two.mp hrem
    have hc_m : c ∈ (I.erase a).erase b := hrem_eq ▸ by simp
    have hd_m : d ∈ (I.erase a).erase b := hrem_eq ▸ by simp
    have hcb : c ≠ b := (Finset.mem_erase.mp hc_m).1
    have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_m).2).1
    have hcI : c ∈ I := Finset.mem_of_mem_erase (Finset.mem_erase.mp hc_m).2
    have hdb : d ≠ b := (Finset.mem_erase.mp hd_m).1
    have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hd_m).2).1
    have hdI : d ∈ I := Finset.mem_of_mem_erase (Finset.mem_erase.mp hd_m).2
    exact embed_n6_of_six a c d b v u
      hca.symm hda.symm hab (fun h => hvI (h ▸ haI)) (fun h => huI (h ▸ haI))
      hcd hcb (fun h => hvI (h ▸ hcI)) (fun h => huI (h ▸ hcI))
      hdb (fun h => hvI (h ▸ hdI)) (fun h => huI (h ▸ hdI))
      (fun h => hvI (h ▸ hbI)) (fun h => huI (h ▸ hbI)) huv.symm
      (hind a haI c hcI) (hind a haI d hdI) (hind a haI b hbI) (fun h => hnv a haI hab h.symm)
      (hind c hcI d hdI) (hind c hcI b hbI) (fun h => hnv c hcI hcb h.symm) (fun h => hnu c hcI hca h.symm)
      (hind d hdI b hbI) (fun h => hnv d hdI hdb h.symm) (fun h => hnu d hdI hda h.symm)
      (fun h => hnu b hbI (Ne.symm hab) h.symm)

/-- Given independent `I` of size 4 and `u ≠ v` outside `I` with `deg_I(u) = 1`, `deg_I(v) = 2`,
and a common neighbor `a ∈ I`, embed `P_4 ⊔ 2 K_1`. -/
private lemma embed_n6_of_indep4_shared {C : SimpleGraph (Fin 11)} [DecidableRel C.Adj]
    (ht : C.CliqueFree 3) (I : Finset (Fin 11)) (hI : I.card = 4) (hind : (∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y))
    (u v a : Fin 11) (huv : u ≠ v) (huI : u ∉ I) (hvI : v ∉ I) (haI : a ∈ I)
    (hua : C.Adj u a) (hva : C.Adj v a)
    (hdu : (I.filter (C.Adj u)).card = 1) (hdv : (I.filter (C.Adj v)).card = 2) :
    (∃ e : Fin 6 ↪ Fin _, ∀ i j : Fin 6, i ≠ j → (541065248 : ℕ).testBit ((min i j).val * 6 + (max i j).val) = false → ¬ C.Adj (e i) (e j)) := by
  have hnuv : ¬ C.Adj u v := not_adj_of_tf ht hua.symm hva.symm
  have ha_u : I.filter (C.Adj u) = {a} := by
    apply (Finset.eq_of_subset_of_card_le _ (by rw [hdu]; simp)).symm
    intro z hz; rw [Finset.mem_singleton.mp hz]; exact Finset.mem_filter.mpr ⟨haI, hua⟩
  have hnu : ∀ x ∈ I, x ≠ a → ¬ C.Adj u x := fun x hx hxa hadj => by
    have : x ∈ I.filter (C.Adj u) := Finset.mem_filter.mpr ⟨hx, hadj⟩
    rw [ha_u] at this; exact hxa (Finset.mem_singleton.mp this)
  have ha_in_v : a ∈ I.filter (C.Adj v) := Finset.mem_filter.mpr ⟨haI, hva⟩
  have hv_rem : ((I.filter (C.Adj v)).erase a).card = 1 := by
    rw [Finset.card_erase_of_mem ha_in_v, hdv]
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hv_rem
  have hb_m : b ∈ (I.filter (C.Adj v)).erase a := hb_eq ▸ by simp
  have hba : b ≠ a := (Finset.mem_erase.mp hb_m).1
  have hbI : b ∈ I := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb_m)).1
  have hnv : ∀ x ∈ I, x ≠ a → x ≠ b → ¬ C.Adj v x := fun x hx hxa hxb hadj => by
    have : x ∈ (I.filter (C.Adj v)).erase a := Finset.mem_erase.mpr ⟨hxa, Finset.mem_filter.mpr ⟨hx, hadj⟩⟩
    rw [hb_eq] at this; exact hxb (Finset.mem_singleton.mp this)
  have hrem : ((I.erase a).erase b).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba, hbI⟩), Finset.card_erase_of_mem haI, hI]
  obtain ⟨c, d, hcd, hrem_eq⟩ := Finset.card_eq_two.mp hrem
  have hc_m : c ∈ (I.erase a).erase b := hrem_eq ▸ by simp
  have hd_m : d ∈ (I.erase a).erase b := hrem_eq ▸ by simp
  have hcb : c ≠ b := (Finset.mem_erase.mp hc_m).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_m).2).1
  have hcI : c ∈ I := Finset.mem_of_mem_erase (Finset.mem_erase.mp hc_m).2
  have hdb : d ≠ b := (Finset.mem_erase.mp hd_m).1
  have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hd_m).2).1
  have hdI : d ∈ I := Finset.mem_of_mem_erase (Finset.mem_erase.mp hd_m).2
  exact embed_n6_of_six b c d u a v
    hcb.symm hdb.symm (fun h => huI (h ▸ hbI)) hba (fun h => hvI (h ▸ hbI))
    hcd (fun h => huI (h ▸ hcI)) hca (fun h => hvI (h ▸ hcI))
    (fun h => huI (h ▸ hdI)) hda (fun h => hvI (h ▸ hdI))
    (fun h => huI (h ▸ haI)) huv (fun h => hvI (h ▸ haI))
    (hind b hbI c hcI) (hind b hbI d hdI) (fun h => hnu b hbI hba h.symm) (hind b hbI a haI)
    (hind c hcI d hdI) (fun h => hnu c hcI hca h.symm) (hind c hcI a haI) (fun h => hnv c hcI hca hcb h.symm)
    (fun h => hnu d hdI hda h.symm) (hind d hdI a haI) (fun h => hnv d hdI hda hdb h.symm)
    hnuv

/-- Full proof of `n = 6`, `2n - 1 = 11`, mask `541065248`. -/
private lemma case_n6 (C : SimpleGraph (Fin 11)) (ht : C.CliqueFree 3) :
    (∃ e : Fin 6 ↪ Fin _, ∀ i j : Fin 6, i ≠ j → (541065248 : ℕ).testBit ((min i j).val * 6 + (max i j).val) = false → ¬ C.Adj (e i) (e j)) := by
  classical
  have ha_deg : (6 - 1) / 2 ≤ (Finset.univ.filter (fun j : Fin 6 =>
      j ≠ (5 : Fin 6) ∧ (541065248 : ℕ).testBit ((min (5 : Fin 6) j).val * 6 + (max (5 : Fin 6) j).val) = true)).card := by
    decide
  by_cases hi5 : ∃ I : Finset (Fin 11), I.card = 5 ∧ (∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y)
  · obtain ⟨I, hI, hind⟩ := hi5
    exact embed_of_indep_pred (by omega) 541065248 ht (5 : Fin 6) ha_deg I hI hind
  replace hi5 : ∀ I : Finset (Fin 11), I.card = 5 → ¬ (∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y) :=
    fun I hI hind => hi5 ⟨I, hI, hind⟩
  have hdeg_le4 : ∀ v : Fin 11, C.degree v ≤ 4 := by
    intro v; by_contra! h5
    obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq
      (show 5 ≤ (C.neighborFinset v).card by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega)
    exact hi5 I hIcard (subset_indep hIsub (neighbor_indep ht v))
  have hdeg_ge2 : ∀ v : Fin 11, 2 ≤ C.degree v := by
    intro v; by_contra! h1
    let S := Finset.univ \ insert v (C.neighborFinset v)
    have hScard : 9 ≤ S.card := by
      have hvN : v ∉ C.neighborFinset v := by simp
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_insert_of_notMem hvN, SimpleGraph.card_neighborFinset_eq_degree]
      omega
    obtain ⟨I, hIS, hIcard, hIind⟩ := exists_indep_four C ht S hScard
    have hvI : v ∉ I := fun h => (Finset.mem_sdiff.mp (hIS h)).2 (Finset.mem_insert_self _ _)
    exact hi5 (insert v I) (by rw [Finset.card_insert_of_notMem hvI, hIcard])
      (indep_insert hIind fun y hy hadj =>
        (Finset.mem_sdiff.mp (hIS hy)).2 (Finset.mem_insert_of_mem ((C.mem_neighborFinset _ _).mpr hadj)))
  -- Helper: from a 5-subset S with no indep 3, nonadjacent to u ≠ v (with u ≁ v), embed P_4 ⊔ 2 K_1.
  have h_of_five : ∀ (S : Finset (Fin 11)), 5 ≤ S.card →
      ∀ (u v : Fin 11), u ≠ v → ¬ C.Adj u v → u ∉ S → v ∉ S →
      (∀ x ∈ S, ¬ C.Adj u x ∧ ¬ C.Adj v x) → (∃ e : Fin 6 ↪ Fin _, ∀ i j : Fin 6, i ≠ j → (541065248 : ℕ).testBit ((min i j).val * 6 + (max i j).val) = false → ¬ C.Adj (e i) (e j)) := by
    intro S hS5 u v huv hna_uv huS hvS hna_S
    obtain ⟨T, hTS, hT5⟩ := Finset.exists_subset_card_eq hS5
    have hno3 : ∀ J ⊆ T, J.card = 3 → ¬ (∀ x ∈ J, ∀ y ∈ J, ¬ C.Adj x y) := by
      intro J hJT hJ3 hJind
      have huJ : u ∉ J := fun h => huS (hTS (hJT h))
      have hvJ : v ∉ J := fun h => hvS (hTS (hJT h))
      have h1 : (∀ x ∈ (insert v J), ∀ y ∈ (insert v J), ¬ C.Adj x y) := indep_insert hJind fun x hx => (hna_S x (hTS (hJT hx))).2
      have h2 : (∀ x ∈ (insert u (insert v J)), ∀ y ∈ (insert u (insert v J)), ¬ C.Adj x y) := indep_insert h1 fun x hx => by
        simp at hx; rcases hx with rfl | hx
        · exact hna_uv
        · exact (hna_S x (hTS (hJT hx))).1
      exact hi5 (insert u (insert v J))
        (by rw [Finset.card_insert_of_notMem (by simp [huv, huJ]), Finset.card_insert_of_notMem hvJ, hJ3]) h2
    obtain ⟨h0, h1, h2, h3, h4, hh0, hh1, hh2, hh3, hh4,
      h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
      a01, a12, a23, a34, a40⟩ := five_vert_c5 C ht T hT5 hno3
    have na02 : ¬ C.Adj h0 h2 := not_adj_of_tf ht a01.symm a12
    have na13 : ¬ C.Adj h1 h3 := not_adj_of_tf ht a12.symm a23
    have na03 : ¬ C.Adj h0 h3 := not_adj_of_tf ht a40 a34.symm
    exact embed_n6_of_six h0 u v h3 h2 h1
      (fun h => huS (hTS (h ▸ hh0))) (fun h => hvS (hTS (h ▸ hh0))) h03 h02 h01
      huv (fun h => huS (hTS (h ▸ hh3))) (fun h => huS (hTS (h ▸ hh2))) (fun h => huS (hTS (h ▸ hh1)))
      (fun h => hvS (hTS (h ▸ hh3))) (fun h => hvS (hTS (h ▸ hh2))) (fun h => hvS (hTS (h ▸ hh1)))
      h23.symm h13.symm h12.symm
      (fun h => (hna_S h0 (hTS hh0)).1 h.symm) (fun h => (hna_S h0 (hTS hh0)).2 h.symm) na03 na02
      hna_uv (hna_S h3 (hTS hh3)).1 (hna_S h2 (hTS hh2)).1 (hna_S h1 (hTS hh1)).1
      (hna_S h3 (hTS hh3)).2 (hna_S h2 (hTS hh2)).2 (hna_S h1 (hTS hh1)).2
      (fun h => na13 h.symm)
  -- Case 1: some vertex v has degree 2
  by_cases hd2 : ∃ v : Fin 11, C.degree v = 2
  · obtain ⟨v, hv2⟩ := hd2
    let H := Finset.univ \ insert v (C.neighborFinset v)
    have hvN : v ∉ C.neighborFinset v := by simp
    have hHcard : H.card = 8 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_insert_of_notMem hvN, SimpleGraph.card_neighborFinset_eq_degree, hv2]
    have hvH : v ∉ H := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)
    have hv_na_H : ∀ x ∈ H, ¬ C.Adj v x := fun x hx hadj =>
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem ((C.mem_neighborFinset _ _).mpr hadj))
    have hH_no4 : ∀ J ⊆ H, J.card = 4 → ¬ (∀ x ∈ J, ∀ y ∈ J, ¬ C.Adj x y) := fun J hJH hJ4 hJind =>
      hi5 (insert v J) (by rw [Finset.card_insert_of_notMem (fun h => hvH (hJH h)), hJ4])
        (indep_insert hJind fun x hx => hv_na_H x (hJH hx))
    have hH_deg_le3 : ∀ u ∈ H, (H.filter (C.Adj u)).card ≤ 3 := by
      intro u hu; by_contra! h4
      obtain ⟨J, hJsub, hJ4⟩ := Finset.exists_subset_card_eq h4
      exact hH_no4 J (hJsub.trans (Finset.filter_subset _ _)) hJ4
        (fun x hx y hy => not_adj_of_tf ht (Finset.mem_filter.mp (hJsub hx)).2 (Finset.mem_filter.mp (hJsub hy)).2)
    by_cases hHlow : ∃ u ∈ H, (H.filter (C.Adj u)).card ≤ 2
    · obtain ⟨u, huH, hdu⟩ := hHlow
      let S := (H.erase u) \ H.filter (C.Adj u)
      have hS5 : 5 ≤ S.card := by
        have hsub : H.filter (C.Adj u) ⊆ H.erase u := fun y hy =>
          Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hy).2.ne', (Finset.mem_filter.mp hy).1⟩
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem huH, hHcard]; omega
      exact h_of_five S hS5 u v (fun h => hvH (h ▸ huH)) (fun h => hv_na_H u huH h.symm)
        (fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl)
        (fun h => hvH (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp h).1))
        (fun x hx => ⟨fun hadj => (Finset.mem_sdiff.mp hx).2
            (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hx).1, hadj⟩),
          hv_na_H x (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hx).1)⟩)
    · push Not at hHlow
      have hHreg : ∀ u ∈ H, (H.filter (C.Adj u)).card = 3 := fun u hu => by
        have := hH_deg_le3 u hu; have := hHlow u hu; omega
      obtain ⟨u, huH⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
      let Nu := H.filter (C.Adj u)
      let Q := (H.erase u) \ Nu
      have hNu_sub : Nu ⊆ H.erase u := fun y hy =>
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hy).2.ne', (Finset.mem_filter.mp hy).1⟩
      have hQcard : Q.card = 4 := by
        rw [Finset.card_sdiff_of_subset hNu_sub, Finset.card_erase_of_mem huH, hHcard, hHreg u huH]
      have hQ_sub : Q ⊆ H := Finset.sdiff_subset.trans (Finset.erase_subset _ _)
      have hQ_no3 : ∀ J ⊆ Q, J.card = 3 → ¬ (∀ x ∈ J, ∀ y ∈ J, ¬ C.Adj x y) := fun J hJQ hJ3 hJind =>
        hH_no4 (insert u J) (Finset.insert_subset huH (hJQ.trans hQ_sub))
          (by rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hJQ h)).1).1 rfl), hJ3])
          (indep_insert hJind fun x hx hadj => (Finset.mem_sdiff.mp (hJQ hx)).2 (Finset.mem_filter.mpr ⟨hQ_sub (hJQ hx), hadj⟩))
      have hQ_deg_le2 : ∀ x ∈ Q, (Q.filter (C.Adj x)).card ≤ 2 := by
        intro x hx; by_contra! h3
        obtain ⟨J, hJsub, hJ3⟩ := Finset.exists_subset_card_eq h3
        exact hQ_no3 J (hJsub.trans (Finset.filter_subset _ _)) hJ3
          (fun p hp q hq => not_adj_of_tf ht (Finset.mem_filter.mp (hJsub hp)).2 (Finset.mem_filter.mp (hJsub hq)).2)
      -- Every vertex in Nu has 3 neighbors in H: u, 0 in Nu (TF), so 2 in Q!
      have hNu_to_Q : ∀ y ∈ Nu, (Q.filter (C.Adj y)).card = 2 := by
        intro y hy
        have hyH : y ∈ H := (Finset.mem_filter.mp hy).1
        have huy : C.Adj u y := (Finset.mem_filter.mp hy).2
        have hpart : H.filter (C.Adj y) = insert u (Q.filter (C.Adj y)) := by
          ext z; simp only [Finset.mem_filter, Finset.mem_insert, Q, Nu, Finset.mem_sdiff, Finset.mem_erase]
          constructor
          · rintro ⟨hzH, hyz⟩
            by_cases hzu : z = u
            · exact Or.inl hzu
            · refine Or.inr ⟨⟨⟨hzu, hzH⟩, fun h => not_adj_of_tf ht huy h.2 hyz⟩, hyz⟩
          · rintro (rfl | ⟨⟨⟨_, hzH⟩, _⟩, hyz⟩)
            · exact ⟨huH, huy.symm⟩
            · exact ⟨hzH, hyz⟩
        have hu_not_Q : u ∉ Q.filter (C.Adj y) := fun h =>
          (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).1 rfl
        have hcard := congrArg Finset.card hpart
        rw [hHreg y hyH, Finset.card_insert_of_notMem hu_not_Q] at hcard
        omega
      -- For every x ∈ Q, H.filter (C.Adj x) is the disjoint union of Q.filter (C.Adj x) and Nu.filter (C.Adj x)
      have hQ_split : ∀ x ∈ Q, (Q.filter (C.Adj x)).card + (Nu.filter (C.Adj x)).card = 3 := by
        intro x hx
        have hxH : x ∈ H := hQ_sub hx
        have hx_not_Nu : ¬ C.Adj u x := fun hadj => (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxH, hadj⟩)
        have hdisj : Disjoint (Q.filter (C.Adj x)) (Nu.filter (C.Adj x)) := by
          rw [Finset.disjoint_left]
          intro z hzQ hzNu
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hzQ).1).2 (Finset.mem_filter.mp hzNu).1
        have hunion : Q.filter (C.Adj x) ∪ Nu.filter (C.Adj x) = H.filter (C.Adj x) := by
          ext z; simp only [Finset.mem_union, Finset.mem_filter, Q, Nu, Finset.mem_sdiff, Finset.mem_erase]
          constructor
          · rintro (⟨⟨⟨_, hzH⟩, _⟩, hxz⟩ | ⟨⟨hzH, _⟩, hxz⟩) <;> exact ⟨hzH, hxz⟩
          · rintro ⟨hzH, hxz⟩
            by_cases hzu : z = u
            · subst hzu; exact absurd hxz.symm hx_not_Nu
            · by_cases huz : C.Adj u z
              · exact Or.inr ⟨⟨hzH, huz⟩, hxz⟩
              · exact Or.inl ⟨⟨⟨hzu, hzH⟩, fun h => huz h.2⟩, hxz⟩
        rw [← Finset.card_union_of_disjoint hdisj, hunion, hHreg x hxH]
      have hswap : ∑ x ∈ Q, (Nu.filter (C.Adj x)).card = ∑ y ∈ Nu, (Q.filter (C.Adj y)).card := by
        simp only [Finset.card_filter]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by simp [SimpleGraph.adj_comm]
      have hsumQ : ∑ x ∈ Q, (Q.filter (C.Adj x)).card = 6 := by
        have h1 : ∑ x ∈ Q, ((Q.filter (C.Adj x)).card + (Nu.filter (C.Adj x)).card) = 12 := by
          rw [Finset.sum_congr rfl hQ_split, Finset.sum_const, smul_eq_mul, hQcard]
        rw [Finset.sum_add_distrib, hswap, Finset.sum_congr rfl hNu_to_Q, Finset.sum_const, smul_eq_mul, hHreg u huH] at h1
        omega
      exact embed_n6_of_p4_subset ht Q hQcard hQ_deg_le2 (by omega) u v
        (fun h => hvH (h ▸ huH)) (fun h => hv_na_H u huH h.symm)
        (fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl)
        (fun h => hvH (hQ_sub h))
        (fun x hx hadj => (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hQ_sub hx, hadj⟩))
        (fun x hx => hv_na_H x (hQ_sub hx))
  push Not at hd2
  -- Case 2: some vertex v has degree 3
  by_cases hd3 : ∃ v : Fin 11, C.degree v = 3
  · obtain ⟨v, hv3⟩ := hd3
    let H := Finset.univ \ insert v (C.neighborFinset v)
    have hvN : v ∉ C.neighborFinset v := by simp
    have hHcard : H.card = 7 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_insert_of_notMem hvN, SimpleGraph.card_neighborFinset_eq_degree, hv3]
    have hvH : v ∉ H := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)
    have hv_na_H : ∀ x ∈ H, ¬ C.Adj v x := fun x hx hadj =>
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem ((C.mem_neighborFinset _ _).mpr hadj))
    have hH_no4 : ∀ J ⊆ H, J.card = 4 → ¬ (∀ x ∈ J, ∀ y ∈ J, ¬ C.Adj x y) := fun J hJH hJ4 hJind =>
      hi5 (insert v J) (by rw [Finset.card_insert_of_notMem (fun h => hvH (hJH h)), hJ4])
        (indep_insert hJind fun x hx => hv_na_H x (hJH hx))
    have hH_deg_le3 : ∀ u ∈ H, (H.filter (C.Adj u)).card ≤ 3 := by
      intro u hu; by_contra! h4
      obtain ⟨J, hJsub, hJ4⟩ := Finset.exists_subset_card_eq h4
      exact hH_no4 J (hJsub.trans (Finset.filter_subset _ _)) hJ4
        (fun x hx y hy => not_adj_of_tf ht (Finset.mem_filter.mp (hJsub hx)).2 (Finset.mem_filter.mp (hJsub hy)).2)
    -- 7 * 3 = 21 is odd, so some w0 ∈ H has deg_H(w0) ≤ 2
    have hHlow : ∃ w0 ∈ H, (H.filter (C.Adj w0)).card ≤ 2 := by
      by_contra! hall
      have hreg : ∀ u ∈ H, (H.filter (C.Adj u)).card = 3 := fun u hu => by
        have := hH_deg_le3 u hu; have := hall u hu; omega
      have hev := even_sum_deg_subset C H
      rw [Finset.sum_congr rfl hreg, Finset.sum_const, smul_eq_mul, hHcard] at hev
      norm_num at hev
    obtain ⟨w0, hw0H, hdw0⟩ := hHlow
    by_cases hdw0_1 : (H.filter (C.Adj w0)).card ≤ 1
    · let S := (H.erase w0) \ H.filter (C.Adj w0)
      have hS5 : 5 ≤ S.card := by
        have hsub : H.filter (C.Adj w0) ⊆ H.erase w0 := fun y hy =>
          Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hy).2.ne', (Finset.mem_filter.mp hy).1⟩
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem hw0H, hHcard]; omega
      exact h_of_five S hS5 w0 v (fun h => hvH (h ▸ hw0H)) (fun h => hv_na_H w0 hw0H h.symm)
        (fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl)
        (fun h => hvH (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp h).1))
        (fun x hx => ⟨fun hadj => (Finset.mem_sdiff.mp hx).2
            (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hx).1, hadj⟩),
          hv_na_H x (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hx).1)⟩)
    · have hdw0_2 : (H.filter (C.Adj w0)).card = 2 := by omega
      let Nw0 := H.filter (C.Adj w0)
      let Q := (H.erase w0) \ Nw0
      have hNw0_sub : Nw0 ⊆ H.erase w0 := fun y hy =>
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hy).2.ne', (Finset.mem_filter.mp hy).1⟩
      have hQcard : Q.card = 4 := by
        rw [Finset.card_sdiff_of_subset hNw0_sub, Finset.card_erase_of_mem hw0H, hHcard, hdw0_2]
      have hQ_sub : Q ⊆ H := Finset.sdiff_subset.trans (Finset.erase_subset _ _)
      have hQ_no3 : ∀ J ⊆ Q, J.card = 3 → ¬ (∀ x ∈ J, ∀ y ∈ J, ¬ C.Adj x y) := fun J hJQ hJ3 hJind =>
        hH_no4 (insert w0 J) (Finset.insert_subset hw0H (hJQ.trans hQ_sub))
          (by rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hJQ h)).1).1 rfl), hJ3])
          (indep_insert hJind fun x hx hadj => (Finset.mem_sdiff.mp (hJQ hx)).2 (Finset.mem_filter.mpr ⟨hQ_sub (hJQ hx), hadj⟩))
      have hQ_deg_le2 : ∀ x ∈ Q, (Q.filter (C.Adj x)).card ≤ 2 := by
        intro x hx; by_contra! h3
        obtain ⟨J, hJsub, hJ3⟩ := Finset.exists_subset_card_eq h3
        exact hQ_no3 J (hJsub.trans (Finset.filter_subset _ _)) hJ3
          (fun p hp q hq => not_adj_of_tf ht (Finset.mem_filter.mp (hJsub hp)).2 (Finset.mem_filter.mp (hJsub hq)).2)
      by_cases hQsum : ∑ x ∈ Q, (Q.filter (C.Adj x)).card ≤ 6
      · exact embed_n6_of_p4_subset ht Q hQcard hQ_deg_le2 hQsum w0 v
          (fun h => hvH (h ▸ hw0H)) (fun h => hv_na_H w0 hw0H h.symm)
          (fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl)
          (fun h => hvH (hQ_sub h))
          (fun x hx hadj => (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hQ_sub hx, hadj⟩))
          (fun x hx => hv_na_H x (hQ_sub hx))
      · -- Every vertex in Q has deg_Q = 2, so Q is a 4-cycle q0 - q1 - q2 - q3 - q0!
        have hQreg : ∀ x ∈ Q, (Q.filter (C.Adj x)).card = 2 := by
          intro x hx; have hle := hQ_deg_le2 x hx
          by_contra hne
          have : ∑ y ∈ Q, (Q.filter (C.Adj y)).card ≤ 7 := by
            have := Finset.sum_le_sum (s := Q.erase x) (f := fun y => (Q.filter (C.Adj y)).card) (g := fun _ => 2)
              (fun y hy => hQ_deg_le2 y (Finset.mem_of_mem_erase hy))
            rw [← Finset.add_sum_erase _ _ hx]
            simp [Finset.card_erase_of_mem hx, hQcard] at this
            omega
          have hev := even_sum_deg_subset C Q
          obtain ⟨k, hk⟩ := hev; omega
        obtain ⟨w1, w2, hw12, hNw0_eq⟩ := Finset.card_eq_two.mp (show Nw0.card = 2 from hdw0_2)
        have hw1H : w1 ∈ H := (Finset.mem_filter.mp (by rw [hNw0_eq]; simp : w1 ∈ Nw0)).1
        have ha01 : C.Adj w0 w1 := (Finset.mem_filter.mp (by rw [hNw0_eq]; simp : w1 ∈ Nw0)).2
        have hw2H : w2 ∈ H := (Finset.mem_filter.mp (by rw [hNw0_eq]; simp : w2 ∈ Nw0)).1
        have ha02 : C.Adj w0 w2 := (Finset.mem_filter.mp (by rw [hNw0_eq]; simp : w2 ∈ Nw0)).2
        have hnw12 : ¬ C.Adj w1 w2 := not_adj_of_tf ht ha01 ha02
        -- Label the 4-cycle Q = {q0, q1, q2, q3} with q0 ~ q1, q0 ~ q3, q2 ~ q1, q2 ~ q3
        obtain ⟨q0, hq0Q⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
        obtain ⟨q1, q3, hq13, hNq0⟩ := Finset.card_eq_two.mp (hQreg q0 hq0Q)
        have hq1Q : q1 ∈ Q := (Finset.mem_filter.mp (by rw [hNq0]; simp : q1 ∈ Q.filter (C.Adj q0))).1
        have haq01 : C.Adj q0 q1 := (Finset.mem_filter.mp (by rw [hNq0]; simp : q1 ∈ Q.filter (C.Adj q0))).2
        have hq3Q : q3 ∈ Q := (Finset.mem_filter.mp (by rw [hNq0]; simp : q3 ∈ Q.filter (C.Adj q0))).1
        have haq03 : C.Adj q0 q3 := (Finset.mem_filter.mp (by rw [hNq0]; simp : q3 ∈ Q.filter (C.Adj q0))).2
        have hnq13 : ¬ C.Adj q1 q3 := not_adj_of_tf ht haq01 haq03
        have hremQ : (((Q.erase q0).erase q1).erase q3).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hq13.symm, Finset.mem_erase.mpr ⟨haq03.ne.symm, hq3Q⟩⟩),
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨haq01.ne.symm, hq1Q⟩), Finset.card_erase_of_mem hq0Q, hQcard]
        obtain ⟨q2, hq2_eq⟩ := Finset.card_eq_one.mp hremQ
        have hq2_m : q2 ∈ ((Q.erase q0).erase q1).erase q3 := hq2_eq ▸ by simp
        have hq23 : q2 ≠ q3 := (Finset.mem_erase.mp hq2_m).1
        have hq21 : q2 ≠ q1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq2_m).2).1
        have hq20 : q2 ≠ q0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hq2_m).2).2).1
        have hq2Q : q2 ∈ Q := Finset.mem_of_mem_erase (Finset.mem_erase.mp (Finset.mem_erase.mp hq2_m).2).2
        have hnq02 : ¬ C.Adj q0 q2 := fun h => by
          have : q2 ∈ Q.filter (C.Adj q0) := Finset.mem_filter.mpr ⟨hq2Q, h⟩
          rw [hNq0] at this; simp [hq21, hq23] at this
        have hQ_eq : Q = {q0, q1, q2, q3} := by
          apply Finset.eq_of_subset_of_card_le _ (by
            rw [hQcard]; simp [Finset.card_insert_of_notMem, haq01.ne, hq20.symm, haq03.ne, hq21.symm, hq13, hq23])
          intro z hz
          by_contra hnot
          have hz_m : z ∈ ((Q.erase q0).erase q1).erase q3 :=
            Finset.mem_erase.mpr ⟨fun h => hnot (by simp [h]),
              Finset.mem_erase.mpr ⟨fun h => hnot (by simp [h]),
                Finset.mem_erase.mpr ⟨fun h => hnot (by simp [h]), hz⟩⟩⟩
          rw [hq2_eq] at hz_m; exact hnot (by simp [Finset.mem_singleton.mp hz_m])
        have hNq2_sub : Q.filter (C.Adj q2) ⊆ {q1, q3} := by
          intro z hz
          obtain ⟨hzQ, h2z⟩ := Finset.mem_filter.mp hz
          rw [hQ_eq] at hzQ; simp at hzQ ⊢
          rcases hzQ with rfl | rfl | rfl | rfl
          · exact absurd h2z.symm hnq02
          · exact Or.inl rfl
          · exact absurd h2z (C.loopless.irrefl _)
          · exact Or.inr rfl
        have hNq2_eq : Q.filter (C.Adj q2) = {q1, q3} :=
          Finset.eq_of_subset_of_card_le hNq2_sub (by rw [hQreg q2 hq2Q, Finset.card_pair hq13])
        have haq21 : C.Adj q2 q1 := (Finset.mem_filter.mp (by rw [hNq2_eq]; simp : q1 ∈ Q.filter (C.Adj q2))).2
        have haq23 : C.Adj q2 q3 := (Finset.mem_filter.mp (by rw [hNq2_eq]; simp : q3 ∈ Q.filter (C.Adj q2))).2
        -- Check if any q ∈ Q has deg_H(q) = 2
        by_cases hq_low : ∃ q ∈ Q, (H.filter (C.Adj q)).card ≤ 2
        · obtain ⟨q, hqQ, hdq⟩ := hq_low
          have hqH : q ∈ H := hQ_sub hqQ
          have hq_not_w : ¬ C.Adj w1 q ∧ ¬ C.Adj w2 q := by
            have hsub : Q.filter (C.Adj q) ⊆ H.filter (C.Adj q) := Finset.filter_subset_filter _ hQ_sub
            have heq_f : Q.filter (C.Adj q) = H.filter (C.Adj q) :=
              Finset.eq_of_subset_of_card_le hsub (by rw [hQreg q hqQ]; omega)
            constructor
            · intro h; have : w1 ∈ Q.filter (C.Adj q) := heq_f ▸ Finset.mem_filter.mpr ⟨hw1H, h.symm⟩
              exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp this).1).2 (by rw [hNw0_eq]; simp)
            · intro h; have : w2 ∈ Q.filter (C.Adj q) := heq_f ▸ Finset.mem_filter.mpr ⟨hw2H, h.symm⟩
              exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp this).1).2 (by rw [hNw0_eq]; simp)
          -- Let Q' = (H.erase q) \ H.filter (C.Adj q), card = 4
          have hdq2 : (H.filter (C.Adj q)).card = 2 := by
            have := Finset.card_le_card (Finset.filter_subset_filter (C.Adj q) hQ_sub)
            rw [hQreg q hqQ] at this; omega
          let Q' := (H.erase q) \ H.filter (C.Adj q)
          have hQ'card : Q'.card = 4 := by
            have hsub : H.filter (C.Adj q) ⊆ H.erase q := fun y hy =>
              Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hy).2.ne', (Finset.mem_filter.mp hy).1⟩
            rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem hqH, hHcard, hdq2]
          have hQ'_sub : Q' ⊆ H := Finset.sdiff_subset.trans (Finset.erase_subset _ _)
          have hQ'_no3 : ∀ J ⊆ Q', J.card = 3 → ¬ (∀ x ∈ J, ∀ y ∈ J, ¬ C.Adj x y) := fun J hJQ' hJ3 hJind =>
            hH_no4 (insert q J) (Finset.insert_subset hqH (hJQ'.trans hQ'_sub))
              (by rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hJQ' h)).1).1 rfl), hJ3])
              (indep_insert hJind fun x hx hadj => (Finset.mem_sdiff.mp (hJQ' hx)).2 (Finset.mem_filter.mpr ⟨hQ'_sub (hJQ' hx), hadj⟩))
          have hQ'_deg_le2 : ∀ x ∈ Q', (Q'.filter (C.Adj x)).card ≤ 2 := by
            intro x hx; by_contra! h3
            obtain ⟨J, hJsub, hJ3⟩ := Finset.exists_subset_card_eq h3
            exact hQ'_no3 J (hJsub.trans (Finset.filter_subset _ _)) hJ3
              (fun p hp q' hq' => not_adj_of_tf ht (Finset.mem_filter.mp (hJsub hp)).2 (Finset.mem_filter.mp (hJsub hq')).2)
          -- Show ∑_{x ∈ Q'} deg_{Q'}(x) ≤ 6!
          have hQ'_sum : ∑ x ∈ Q', (Q'.filter (C.Adj x)).card ≤ 6 := by
            by_contra! hgt
            have hQ'reg : ∀ x ∈ Q', (Q'.filter (C.Adj x)).card = 2 := by
              intro x hx; have hle := hQ'_deg_le2 x hx
              by_contra hne
              have : ∑ y ∈ Q', (Q'.filter (C.Adj y)).card ≤ 7 := by
                have := Finset.sum_le_sum (s := Q'.erase x) (f := fun y => (Q'.filter (C.Adj y)).card) (g := fun _ => 2)
                  (fun y hy => hQ'_deg_le2 y (Finset.mem_of_mem_erase hy))
                rw [← Finset.add_sum_erase _ _ hx]
                simp [Finset.card_erase_of_mem hx, hQ'card] at this
                omega
              obtain ⟨k, hk⟩ := even_sum_deg_subset C Q'; omega
            -- Notice w1, w2 ∈ Q', and their neighbors in Q' are {w0, q_opp}, so BOTH w1 and w2 see q_opp!
            -- Hence neither w1 nor w2 can see either of the 2 neighbors of q in Q (since those 2 also see q_opp!).
            -- Thus {w1, w2} ∪ N_Q(q) is an independent set of size 4 in H! Contradiction!
            have hw1_Q' : w1 ∈ Q' := Finset.mem_sdiff.mpr
              ⟨Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hqQ).2 (by rw [hNw0_eq, ← h]; simp), hw1H⟩,
               fun h => hq_not_w.1 (Finset.mem_filter.mp h).2.symm⟩
            have hw2_Q' : w2 ∈ Q' := Finset.mem_sdiff.mpr
              ⟨Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hqQ).2 (by rw [hNw0_eq, ← h]; simp), hw2H⟩,
               fun h => hq_not_w.2 (Finset.mem_filter.mp h).2.symm⟩
            have hw0_Q' : w0 ∈ Q' := Finset.mem_sdiff.mpr
              ⟨Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp hqQ).1).1 h.symm, hw0H⟩,
               fun h => (Finset.mem_sdiff.mp hqQ).2 (Finset.mem_filter.mpr ⟨hqH, (Finset.mem_filter.mp h).2.symm⟩)⟩
            have hrem_Q' : (((Q'.erase w0).erase w1).erase w2).card = 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw12.symm, Finset.mem_erase.mpr ⟨ha02.ne.symm, hw2_Q'⟩⟩),
                Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha01.ne.symm, hw1_Q'⟩), Finset.card_erase_of_mem hw0_Q', hQ'card]
            obtain ⟨qopp, hqopp_eq⟩ := Finset.card_eq_one.mp hrem_Q'
            have hqopp_m : qopp ∈ ((Q'.erase w0).erase w1).erase w2 := hqopp_eq ▸ by simp
            have hqopp_w2 : qopp ≠ w2 := (Finset.mem_erase.mp hqopp_m).1
            have hqopp_w1 : qopp ≠ w1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hqopp_m).2).1
            have hqopp_w0 : qopp ≠ w0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hqopp_m).2).2).1
            have hqopp_Q' : qopp ∈ Q' := Finset.mem_of_mem_erase (Finset.mem_erase.mp (Finset.mem_erase.mp hqopp_m).2).2
            have hqopp_Q : qopp ∈ Q := by
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hqopp_w0, hQ'_sub hqopp_Q'⟩, fun h => ?_⟩
              rw [hNw0_eq] at h; simp [hqopp_w1, hqopp_w2] at h
            have hqopp_ne_q : qopp ≠ q := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hqopp_Q').1).1
            have hQ'_eq : Q' = {w0, w1, w2, qopp} := by
              apply Finset.eq_of_subset_of_card_le _ (by
                rw [hQ'card]; simp [Finset.card_insert_of_notMem, ha01.ne, ha02.ne, hqopp_w0.symm, hw12, hqopp_w1.symm, hqopp_w2.symm])
              intro z hz; by_contra hnot
              have hz_m : z ∈ ((Q'.erase w0).erase w1).erase w2 :=
                Finset.mem_erase.mpr ⟨fun h => hnot (by simp [h]),
                  Finset.mem_erase.mpr ⟨fun h => hnot (by simp [h]),
                    Finset.mem_erase.mpr ⟨fun h => hnot (by simp [h]), hz⟩⟩⟩
              rw [hqopp_eq] at hz_m; exact hnot (by simp [Finset.mem_singleton.mp hz_m])
            have hw1_qopp : C.Adj w1 qopp := by
              have hsub : Q'.filter (C.Adj w1) ⊆ {w0, qopp} := by
                intro z hz; obtain ⟨hzQ', h1z⟩ := Finset.mem_filter.mp hz
                rw [hQ'_eq] at hzQ'; simp at hzQ' ⊢
                rcases hzQ' with rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exact absurd h1z (C.loopless.irrefl _)
                · exact absurd h1z hnw12
                · exact Or.inr rfl
              have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hQ'reg w1 hw1_Q', Finset.card_pair hqopp_w0.symm])
              exact (Finset.mem_filter.mp (by rw [heq]; simp : qopp ∈ Q'.filter (C.Adj w1))).2
            have hw2_qopp : C.Adj w2 qopp := by
              have hsub : Q'.filter (C.Adj w2) ⊆ {w0, qopp} := by
                intro z hz; obtain ⟨hzQ', h2z⟩ := Finset.mem_filter.mp hz
                rw [hQ'_eq] at hzQ'; simp at hzQ' ⊢
                rcases hzQ' with rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exact absurd h2z.symm hnw12
                · exact absurd h2z (C.loopless.irrefl _)
                · exact Or.inr rfl
              have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hQ'reg w2 hw2_Q', Finset.card_pair hqopp_w0.symm])
              exact (Finset.mem_filter.mp (by rw [heq]; simp : qopp ∈ Q'.filter (C.Adj w2))).2
            -- In the 4-cycle Q, qopp is non-adjacent to q, so N_Q(q) = N_Q(qopp)!
            have hqopp_nq : ¬ C.Adj q qopp := fun h =>
              (Finset.mem_sdiff.mp hqopp_Q').2 (Finset.mem_filter.mpr ⟨hQ'_sub hqopp_Q', h⟩)
            have hN_eq : Q.filter (C.Adj q) = Q.filter (C.Adj qopp) := by
              have hsub : Q.filter (C.Adj q) ⊆ (Q.erase q).erase qopp := fun z hz => by
                obtain ⟨hzQ, hqz⟩ := Finset.mem_filter.mp hz
                exact Finset.mem_erase.mpr ⟨fun h => hqopp_nq (h ▸ hqz), Finset.mem_erase.mpr ⟨hqz.ne.symm, hzQ⟩⟩
              have hsub2 : Q.filter (C.Adj qopp) ⊆ (Q.erase q).erase qopp := fun z hz => by
                obtain ⟨hzQ, hqz⟩ := Finset.mem_filter.mp hz
                exact Finset.mem_erase.mpr ⟨hqz.ne.symm, Finset.mem_erase.mpr ⟨fun h => hqopp_nq (h ▸ hqz.symm), hzQ⟩⟩
              have hc : ((Q.erase q).erase qopp).card = 2 := by
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hqopp_ne_q, hqopp_Q⟩), Finset.card_erase_of_mem hqQ, hQcard]
              have e1 := Finset.eq_of_subset_of_card_le hsub (by rw [hQreg q hqQ, hc])
              have e2 := Finset.eq_of_subset_of_card_le hsub2 (by rw [hQreg qopp hqopp_Q, hc])
              exact e1.trans e2.symm
            -- So {w1, w2} ∪ Q.filter (C.Adj q) is an independent set of size 4 in H!
            obtain ⟨r1, r2, hr12, hr_eq⟩ := Finset.card_eq_two.mp (hQreg q hqQ)
            have hr1Q : r1 ∈ Q := (Finset.mem_filter.mp (by rw [hr_eq]; simp : r1 ∈ Q.filter (C.Adj q))).1
            have hr2Q : r2 ∈ Q := (Finset.mem_filter.mp (by rw [hr_eq]; simp : r2 ∈ Q.filter (C.Adj q))).1
            have hqr1 : C.Adj q r1 := (Finset.mem_filter.mp (by rw [hr_eq]; simp : r1 ∈ Q.filter (C.Adj q))).2
            have hqr2 : C.Adj q r2 := (Finset.mem_filter.mp (by rw [hr_eq]; simp : r2 ∈ Q.filter (C.Adj q))).2
            have hqopp_r1 : C.Adj qopp r1 := (Finset.mem_filter.mp (by rw [← hN_eq, hr_eq]; simp : r1 ∈ Q.filter (C.Adj qopp))).2
            have hqopp_r2 : C.Adj qopp r2 := (Finset.mem_filter.mp (by rw [← hN_eq, hr_eq]; simp : r2 ∈ Q.filter (C.Adj qopp))).2
            have hr1_ne_w1 : r1 ≠ w1 := fun h => (Finset.mem_sdiff.mp hr1Q).2 (by rw [hNw0_eq, h]; simp)
            have hr1_ne_w2 : r1 ≠ w2 := fun h => (Finset.mem_sdiff.mp hr1Q).2 (by rw [hNw0_eq, h]; simp)
            have hr2_ne_w1 : r2 ≠ w1 := fun h => (Finset.mem_sdiff.mp hr2Q).2 (by rw [hNw0_eq, h]; simp)
            have hr2_ne_w2 : r2 ≠ w2 := fun h => (Finset.mem_sdiff.mp hr2Q).2 (by rw [hNw0_eq, h]; simp)
            refine hH_no4 {w1, w2, r1, r2} ?_ ?_ ?_
            · intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl
              · exact hw1H
              · exact hw2H
              · exact hQ_sub hr1Q
              · exact hQ_sub hr2Q
            · simp [Finset.card_insert_of_notMem, hw12, hr1_ne_w1.symm, hr2_ne_w1.symm, hr1_ne_w2.symm, hr2_ne_w2.symm, hr12]
            · exact indep_insert (indep_insert (indep_insert
                (fun x hx y hy => by simp at hx hy; subst hx hy; exact C.loopless.irrefl _)
                (fun x hx => by simp at hx; subst hx; exact not_adj_of_tf ht hqr1 hqr2))
                (fun x hx => by simp at hx; rcases hx with rfl | rfl
                                · exact not_adj_of_tf ht hw2_qopp.symm hqopp_r1
                                · exact not_adj_of_tf ht hw2_qopp.symm hqopp_r2))
                (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl
                                · exact hnw12
                                · exact not_adj_of_tf ht hw1_qopp.symm hqopp_r1
                                · exact not_adj_of_tf ht hw1_qopp.symm hqopp_r2)
          exact embed_n6_of_p4_subset ht Q' hQ'card hQ'_deg_le2 hQ'_sum q v
            (fun h => hvH (h ▸ hqH)) (fun h => hv_na_H q hqH h.symm)
            (fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl)
            (fun h => hvH (hQ'_sub h))
            (fun x hx hadj => (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hQ'_sub hx, hadj⟩))
            (fun x hx => hv_na_H x (hQ'_sub hx))
        · push Not at hq_low
          -- Every q ∈ Q has deg_H(q) = 3, hence at most 1 neighbor in N(v)!
          have hq_Nv_le1 : ∀ q ∈ Q, ((C.neighborFinset v).filter (C.Adj q)).card ≤ 1 := by
            intro q hqQ
            have hdisj : Disjoint (H.filter (C.Adj q)) ((C.neighborFinset v).filter (C.Adj q)) := by
              rw [Finset.disjoint_left]; intro z hz1 hz2
              exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz1).1).2
                (Finset.mem_insert_of_mem (Finset.mem_filter.mp hz2).1)
            have hsub : H.filter (C.Adj q) ∪ (C.neighborFinset v).filter (C.Adj q) ⊆ C.neighborFinset q := by
              intro z hz; rw [Finset.mem_union] at hz
              rcases hz with hz | hz <;> exact (C.mem_neighborFinset q z).mpr (Finset.mem_filter.mp hz).2
            have hle := Finset.card_le_card hsub
            rw [Finset.card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree] at hle
            have h1 := hdeg_le4 q; have h2 := hq_low q hqQ; omega
          -- w1 cannot see both q0 and q1 (since q0 ~ q1), nor both q2 and q1, etc.:
          -- either w1 misses both q0, q2, OR w1 misses both q1, q3!
          have hpair : ∃ a b : Fin 11, a ∈ Q ∧ b ∈ Q ∧ a ≠ b ∧ ¬ C.Adj a b ∧ ¬ C.Adj w1 a ∧ ¬ C.Adj w1 b := by
            by_cases h1 : C.Adj w1 q0 ∨ C.Adj w1 q2
            · refine ⟨q1, q3, hq1Q, hq3Q, hq13, hnq13, ?_, ?_⟩
              · rcases h1 with h | h
                · exact not_adj_of_tf ht h.symm haq01
                · exact not_adj_of_tf ht h.symm haq21
              · rcases h1 with h | h
                · exact not_adj_of_tf ht h.symm haq03
                · exact not_adj_of_tf ht h.symm haq23
            · push Not at h1
              exact ⟨q0, q2, hq0Q, hq2Q, hq20.symm, hnq02, h1.1, h1.2⟩
          obtain ⟨a, b, haQ, hbQ, hab, hnab, hnw1a, hnw1b⟩ := hpair
          have hna0a : ¬ C.Adj w0 a := fun h => (Finset.mem_sdiff.mp haQ).2 (Finset.mem_filter.mpr ⟨hQ_sub haQ, h⟩)
          have hna0b : ¬ C.Adj w0 b := fun h => (Finset.mem_sdiff.mp hbQ).2 (Finset.mem_filter.mpr ⟨hQ_sub hbQ, h⟩)
          -- Pick x ∈ N(v) non-adjacent to both a and b (possible since |N(v)| = 3 and each sees ≤ 1 of N(v))
          have hex_x : ∃ x ∈ C.neighborFinset v, ¬ C.Adj x a ∧ ¬ C.Adj x b := by
            let bad := (C.neighborFinset v).filter (C.Adj a) ∪ (C.neighborFinset v).filter (C.Adj b)
            have hbad_le : bad.card ≤ 2 :=
              (Finset.card_union_le _ _).trans (by have := hq_Nv_le1 a haQ; have := hq_Nv_le1 b hbQ; omega)
            have hbad_sub : bad ⊆ C.neighborFinset v :=
              Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            have hpos : 0 < ((C.neighborFinset v) \ bad).card := by
              rw [Finset.card_sdiff_of_subset hbad_sub, SimpleGraph.card_neighborFinset_eq_degree, hv3]; omega
            obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
            have hxN : x ∈ C.neighborFinset v := (Finset.mem_sdiff.mp hx).1
            have hxnb : x ∉ bad := (Finset.mem_sdiff.mp hx).2
            exact ⟨x, hxN, fun h => hxnb (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxN, h.symm⟩)),
              fun h => hxnb (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxN, h.symm⟩))⟩
          obtain ⟨x, hxN, hnxa, hnxb⟩ := hex_x
          have hvx : C.Adj v x := (C.mem_neighborFinset v x).mp hxN
          have hx_not_H : x ∉ H := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem hxN)
          have hno_both : ¬ C.Adj x w0 ∨ ¬ C.Adj x w1 := by
            by_contra! h; exact not_adj_of_tf ht h.1 h.2 ha01
          have ha_ne_w0 : a ≠ w0 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp haQ).1).1
          have hb_ne_w0 : b ≠ w0 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hbQ).1).1
          have ha_ne_w1 : a ≠ w1 := fun h => (Finset.mem_sdiff.mp haQ).2 (by rw [hNw0_eq, h]; simp)
          have hb_ne_w1 : b ≠ w1 := fun h => (Finset.mem_sdiff.mp hbQ).2 (by rw [hNw0_eq, h]; simp)
          rcases hno_both with hnxw0 | hnxw1
          · exact embed_n6_of_six v a b w0 w1 x
              (fun h => hvH (h ▸ hQ_sub haQ)) (fun h => hvH (h ▸ hQ_sub hbQ))
              (fun h => hvH (h ▸ hw0H)) (fun h => hvH (h ▸ hw1H)) hvx.ne
              hab ha_ne_w0 ha_ne_w1 (fun h => hx_not_H (h ▸ hQ_sub haQ))
              hb_ne_w0 hb_ne_w1 (fun h => hx_not_H (h ▸ hQ_sub hbQ))
              ha01.ne (fun h => hx_not_H (h ▸ hw0H)) (fun h => hx_not_H (h ▸ hw1H))
              (hv_na_H a (hQ_sub haQ)) (hv_na_H b (hQ_sub hbQ)) (hv_na_H w0 hw0H) (hv_na_H w1 hw1H)
              hnab (fun h => hna0a h.symm) (fun h => hnw1a h.symm) (fun h => hnxa h.symm)
              (fun h => hna0b h.symm) (fun h => hnw1b h.symm) (fun h => hnxb h.symm)
              (fun h => hnxw0 h.symm)
          · exact embed_n6_of_six v a b w1 w0 x
              (fun h => hvH (h ▸ hQ_sub haQ)) (fun h => hvH (h ▸ hQ_sub hbQ))
              (fun h => hvH (h ▸ hw1H)) (fun h => hvH (h ▸ hw0H)) hvx.ne
              hab ha_ne_w1 ha_ne_w0 (fun h => hx_not_H (h ▸ hQ_sub haQ))
              hb_ne_w1 hb_ne_w0 (fun h => hx_not_H (h ▸ hQ_sub hbQ))
              ha01.ne.symm (fun h => hx_not_H (h ▸ hw1H)) (fun h => hx_not_H (h ▸ hw0H))
              (hv_na_H a (hQ_sub haQ)) (hv_na_H b (hQ_sub hbQ)) (hv_na_H w1 hw1H) (hv_na_H w0 hw0H)
              hnab (fun h => hnw1a h.symm) (fun h => hna0a h.symm) (fun h => hnxa h.symm)
              (fun h => hnw1b h.symm) (fun h => hna0b h.symm) (fun h => hnxb h.symm)
              (fun h => hnxw1 h.symm)
  push Not at hd3
  -- Case 3: C is 4-regular on 11 vertices!
  have hreg4 : ∀ v : Fin 11, C.degree v = 4 := fun v => by
    have := hdeg_ge2 v; have := hdeg_le4 v; have := hd2 v; have := hd3 v; omega
  let v0 : Fin 11 := 0
  let I := C.neighborFinset v0
  have hIcard : I.card = 4 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hreg4 v0]
  have hIind : (∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y) := neighbor_indep ht v0
  let R := Finset.univ \ insert v0 I
  have hv0I : v0 ∉ I := by simp [I]
  have hRcard : R.card = 6 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_insert_of_notMem hv0I, hIcard]
  have hI_deg_R : ∀ a ∈ I, (R.filter (C.Adj a)).card = 3 := by
    intro a haI
    have h0a : C.Adj v0 a := (C.mem_neighborFinset v0 a).mp haI
    have hpart : C.neighborFinset a = insert v0 (R.filter (C.Adj a)) := by
      ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_filter, R,
        Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · intro haz
        by_cases hz0 : z = v0
        · exact Or.inl hz0
        · exact Or.inr ⟨fun h => by simp [hz0] at h; exact hIind a haI z h haz, haz⟩
      · rintro (rfl | ⟨_, haz⟩)
        · exact h0a.symm
        · exact haz
    have hv0_not : v0 ∉ R.filter (C.Adj a) := fun h =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 (Finset.mem_insert_self _ _)
    have hc := congrArg Finset.card hpart
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg4 a, Finset.card_insert_of_notMem hv0_not] at hc
    omega
  have hsum_R : ∑ w ∈ R, (I.filter (C.Adj w)).card = 12 := by
    have hswap : ∑ w ∈ R, (I.filter (C.Adj w)).card = ∑ a ∈ I, (R.filter (C.Adj a)).card := by
      simp only [Finset.card_filter]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w _ => by simp [SimpleGraph.adj_comm]
    rw [hswap, Finset.sum_congr rfl hI_deg_R, Finset.sum_const, smul_eq_mul, hIcard]
  have hR_ge1 : ∀ w ∈ R, 1 ≤ (I.filter (C.Adj w)).card := by
    intro w hw; by_contra! h0
    have hw0 : (I.filter (C.Adj w)).card = 0 := by omega
    have hwI : w ∉ I := fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem h)
    refine hi5 (insert w I) (by rw [Finset.card_insert_of_notMem hwI, hIcard])
      (indep_insert hIind fun x hx hadj => ?_)
    have : x ∈ I.filter (C.Adj w) := Finset.mem_filter.mpr ⟨hx, hadj⟩
    rw [Finset.card_eq_zero.mp hw0] at this; exact absurd this (Finset.notMem_empty _)
  have hR_split : ∀ w ∈ R, (I.filter (C.Adj w)).card + (R.filter (C.Adj w)).card = 4 := by
    intro w hw
    have hw0 : w ≠ v0 := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ Finset.mem_insert_self _ _)
    have hnw0 : ¬ C.Adj w v0 := fun h =>
      (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem ((C.mem_neighborFinset v0 w).mpr h.symm))
    have hdisj : Disjoint (I.filter (C.Adj w)) (R.filter (C.Adj w)) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz2).1).2
        (Finset.mem_insert_of_mem (Finset.mem_filter.mp hz1).1)
    have hunion : I.filter (C.Adj w) ∪ R.filter (C.Adj w) = C.neighborFinset w := by
      ext z; simp only [Finset.mem_union, Finset.mem_filter, SimpleGraph.mem_neighborFinset, R,
        Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro (⟨_, hwz⟩ | ⟨_, hwz⟩) <;> exact hwz
      · intro hwz
        by_cases hzI : z ∈ I
        · exact Or.inl ⟨hzI, hwz⟩
        · refine Or.inr ⟨fun h => ?_, hwz⟩
          rcases h with rfl | h
          · exact hnw0 hwz
          · exact hzI h
    rw [← Finset.card_union_of_disjoint hdisj, hunion, SimpleGraph.card_neighborFinset_eq_degree, hreg4 w]
  -- If 2 distinct vertices in R have deg_I ≤ 1, done!
  by_cases htwo : ∃ u ∈ R, ∃ v ∈ R, u ≠ v ∧ (I.filter (C.Adj u)).card ≤ 1 ∧ (I.filter (C.Adj v)).card ≤ 1
  · obtain ⟨u, huR, v, hvR, huv, hdu, hdv⟩ := htwo
    exact embed_n6_of_indep4_deg1 ht I hIcard hIind u v huv
      (fun h => (Finset.mem_sdiff.mp huR).2 (Finset.mem_insert_of_mem h))
      (fun h => (Finset.mem_sdiff.mp hvR).2 (Finset.mem_insert_of_mem h)) hdu hdv
  push Not at htwo
  by_cases hone : ∃ u ∈ R, (I.filter (C.Adj u)).card = 1
  · obtain ⟨u, huR, hdu1⟩ := hone
    have hge2 : ∀ w ∈ R.erase u, 2 ≤ (I.filter (C.Adj w)).card := fun w hw => by
      have hwR := Finset.mem_of_mem_erase hw
      have hwu := (Finset.mem_erase.mp hw).1
      have := htwo u huR w hwR hwu.symm (by omega)
      omega
    have hsum_rest : ∑ w ∈ R.erase u, (I.filter (C.Adj w)).card = 11 := by
      have := Finset.add_sum_erase R (fun w => (I.filter (C.Adj w)).card) huR
      omega
    -- Exactly one v ∈ R.erase u has deg_I(v) = 3, and all others have deg_I = 2!
    have hex_v : ∃ v ∈ R.erase u, 3 ≤ (I.filter (C.Adj v)).card := by
      by_contra! hall
      have : ∑ w ∈ R.erase u, (I.filter (C.Adj w)).card ≤ 10 :=
        calc ∑ w ∈ R.erase u, (I.filter (C.Adj w)).card
            ≤ ∑ _w ∈ R.erase u, 2 := Finset.sum_le_sum fun w hw => by have := hall w hw; omega
          _ = 10 := by simp [Finset.card_erase_of_mem huR, hRcard]
      omega
    obtain ⟨v, hvRu, hdv3⟩ := hex_v
    have hvR : v ∈ R := Finset.mem_of_mem_erase hvRu
    have hvu : v ≠ u := (Finset.mem_erase.mp hvRu).1
    have hrest_eq2 : ∀ w ∈ (R.erase u).erase v, (I.filter (C.Adj w)).card = 2 := by
      intro w hw
      have hle : (I.filter (C.Adj w)).card ≤ 2 := by
        by_contra! h3
        have h1 := Finset.add_sum_erase (R.erase u) (fun z => (I.filter (C.Adj z)).card) hvRu
        have h2 := Finset.add_sum_erase ((R.erase u).erase v) (fun z => (I.filter (C.Adj z)).card) hw
        have h3' : 6 ≤ ∑ z ∈ ((R.erase u).erase v).erase w, (I.filter (C.Adj z)).card :=
          calc 6 = ∑ _z ∈ ((R.erase u).erase v).erase w, 2 := by
                simp [Finset.card_erase_of_mem hw, Finset.card_erase_of_mem hvRu, Finset.card_erase_of_mem huR, hRcard]
            _ ≤ _ := Finset.sum_le_sum fun z hz => hge2 z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
        omega
      have := hge2 w (Finset.mem_of_mem_erase hw)
      omega
    have hdv_eq3 : (I.filter (C.Adj v)).card = 3 := by
      have h1 := Finset.add_sum_erase (R.erase u) (fun z => (I.filter (C.Adj z)).card) hvRu
      have h2 : ∑ z ∈ (R.erase u).erase v, (I.filter (C.Adj z)).card = 8 := by
        rw [Finset.sum_congr rfl hrest_eq2, Finset.sum_const, smul_eq_mul,
          Finset.card_erase_of_mem hvRu, Finset.card_erase_of_mem huR, hRcard]
      omega
    -- v has deg_R(v) = 1, and its unique neighbor in R must be u!
    have huv_adj : C.Adj u v := by
      have hdvR : (R.filter (C.Adj v)).card = 1 := by have := hR_split v hvR; omega
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hdvR
      have hzR : z ∈ R := (Finset.mem_filter.mp (by rw [hz_eq]; simp : z ∈ R.filter (C.Adj v))).1
      have hvz : C.Adj v z := (Finset.mem_filter.mp (by rw [hz_eq]; simp : z ∈ R.filter (C.Adj v))).2
      have hdisj : Disjoint (I.filter (C.Adj v)) (I.filter (C.Adj z)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact not_adj_of_tf ht (Finset.mem_filter.mp hx1).2.symm (Finset.mem_filter.mp hx2).2.symm hvz
      have hle := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _) :
        I.filter (C.Adj v) ∪ I.filter (C.Adj z) ⊆ I)
      rw [Finset.card_union_of_disjoint hdisj, hdv_eq3, hIcard] at hle
      have hzu : z = u := by
        by_contra hne
        have := hge2 z (Finset.mem_erase.mpr ⟨hne, hzR⟩); omega
      exact hzu ▸ hvz.symm
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hdu1
    have haI : a ∈ I := (Finset.mem_filter.mp (by rw [ha_eq]; simp : a ∈ I.filter (C.Adj u))).1
    have hua : C.Adj u a := (Finset.mem_filter.mp (by rw [ha_eq]; simp : a ∈ I.filter (C.Adj u))).2
    -- a has 3 neighbors in R; none of the 3 neighbors of u in R (which include v!) can see a.
    -- So a must see some w ∈ R \ insert u (R.filter (C.Adj u)), hence w ≠ u and w ≠ v, so deg_I(w) = 2!
    have hex_w : ∃ w ∈ (R.erase u).erase v, C.Adj w a := by
      have hcard_a : (R.filter (C.Adj a)).card = 3 := hI_deg_R a haI
      have h_in : u ∈ R.filter (C.Adj a) := Finset.mem_filter.mpr ⟨huR, hua.symm⟩
      have h_sub : (R.filter (C.Adj a)).erase u ⊆ (R.erase u).erase v := by
        intro z hz
        have hzu : z ≠ u := (Finset.mem_erase.mp hz).1
        have hzR : z ∈ R := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz)).1
        have haz : C.Adj a z := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz)).2
        have hzv : z ≠ v := fun h => not_adj_of_tf ht hua.symm (h ▸ haz) huv_adj
        exact Finset.mem_erase.mpr ⟨hzv, Finset.mem_erase.mpr ⟨hzu, hzR⟩⟩
      have hpos : 0 < ((R.filter (C.Adj a)).erase u).card := by
        rw [Finset.card_erase_of_mem h_in, hcard_a]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      exact ⟨w, h_sub hw, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).2.symm⟩
    obtain ⟨w, hw_mem, hwa⟩ := hex_w
    have hwR : w ∈ R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw_mem)
    have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw_mem)).1
    exact embed_n6_of_indep4_shared ht I hIcard hIind u w a hwu.symm
      (fun h => (Finset.mem_sdiff.mp huR).2 (Finset.mem_insert_of_mem h))
      (fun h => (Finset.mem_sdiff.mp hwR).2 (Finset.mem_insert_of_mem h))
      haI hua hwa hdu1 (hrest_eq2 w hw_mem)
  · -- Every w ∈ R has deg_I(w) = 2 and deg_R(w) = 2!
    push Not at hone
    have hall_ge2 : ∀ w ∈ R, 2 ≤ (I.filter (C.Adj w)).card := fun w hw => by
      have := hR_ge1 w hw; have := hone w hw; omega
    have hall_eq2 : ∀ w ∈ R, (I.filter (C.Adj w)).card = 2 := by
      intro w hw; have hge := hall_ge2 w hw
      by_contra hne
      have h1 := Finset.add_sum_erase R (fun z => (I.filter (C.Adj z)).card) hw
      have h2 : 10 ≤ ∑ z ∈ R.erase w, (I.filter (C.Adj z)).card :=
        calc 10 = ∑ _z ∈ R.erase w, 2 := by simp [Finset.card_erase_of_mem hw, hRcard]
          _ ≤ _ := Finset.sum_le_sum fun z hz => hall_ge2 z (Finset.mem_of_mem_erase hz)
      omega
    have hRreg2 : ∀ w ∈ R, (R.filter (C.Adj w)).card = 2 := fun w hw => by
      have := hR_split w hw; have := hall_eq2 w hw; omega
    -- If x, y ∈ R are adjacent, N_I(y) = I \ N_I(x)!
    have hcomp : ∀ x ∈ R, ∀ y ∈ R, C.Adj x y → I.filter (C.Adj y) = I \ I.filter (C.Adj x) := by
      intro x hx y hy hxy
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨hzI, hyz⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_sdiff.mpr ⟨hzI, fun h => not_adj_of_tf ht (Finset.mem_filter.mp h).2.symm hyz.symm hxy⟩
      · rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hIcard, hall_eq2 x hx, hall_eq2 y hy]
    obtain ⟨w0, hw0R⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
    obtain ⟨w1, w2, hw12, hNw0⟩ := Finset.card_eq_two.mp (hRreg2 w0 hw0R)
    have hw1R : w1 ∈ R := (Finset.mem_filter.mp (by rw [hNw0]; simp : w1 ∈ R.filter (C.Adj w0))).1
    have ha01 : C.Adj w0 w1 := (Finset.mem_filter.mp (by rw [hNw0]; simp : w1 ∈ R.filter (C.Adj w0))).2
    have hw2R : w2 ∈ R := (Finset.mem_filter.mp (by rw [hNw0]; simp : w2 ∈ R.filter (C.Adj w0))).1
    have ha02 : C.Adj w0 w2 := (Finset.mem_filter.mp (by rw [hNw0]; simp : w2 ∈ R.filter (C.Adj w0))).2
    have hnw12 : ¬ C.Adj w1 w2 := not_adj_of_tf ht ha01 ha02
    have hN1_eq : I.filter (C.Adj w1) = I \ I.filter (C.Adj w0) := hcomp w0 hw0R w1 hw1R ha01
    have hN2_eq : I.filter (C.Adj w2) = I \ I.filter (C.Adj w0) := hcomp w0 hw0R w2 hw2R ha02
    -- w1 has another neighbor w3 ≠ w0 in R
    have h0_in_N1 : w0 ∈ R.filter (C.Adj w1) := Finset.mem_filter.mpr ⟨hw0R, ha01.symm⟩
    have hN1_rem : ((R.filter (C.Adj w1)).erase w0).card = 1 := by
      rw [Finset.card_erase_of_mem h0_in_N1, hRreg2 w1 hw1R]
    obtain ⟨w3, hw3_eq⟩ := Finset.card_eq_one.mp hN1_rem
    have hw3_m : w3 ∈ (R.filter (C.Adj w1)).erase w0 := hw3_eq ▸ by simp
    have hw30 : w3 ≠ w0 := (Finset.mem_erase.mp hw3_m).1
    have hw3R : w3 ∈ R := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw3_m)).1
    have ha13 : C.Adj w1 w3 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw3_m)).2
    have hw32 : w3 ≠ w2 := fun h => hnw12 (h ▸ ha13)
    have hN3_eq : I.filter (C.Adj w3) = I.filter (C.Adj w0) := by
      rw [hcomp w1 hw1R w3 hw3R ha13, hN1_eq, Finset.sdiff_sdiff_eq_self (Finset.filter_subset _ _)]
    -- w3 has another neighbor w4 ≠ w1 in R; we also check if w4 = w2 (impossible since remaining 2 verts need deg 2!)
    have h1_in_N3 : w1 ∈ R.filter (C.Adj w3) := Finset.mem_filter.mpr ⟨hw1R, ha13.symm⟩
    have hN3_rem : ((R.filter (C.Adj w3)).erase w1).card = 1 := by
      rw [Finset.card_erase_of_mem h1_in_N3, hRreg2 w3 hw3R]
    obtain ⟨w4, hw4_eq⟩ := Finset.card_eq_one.mp hN3_rem
    have hw4_m : w4 ∈ (R.filter (C.Adj w3)).erase w1 := hw4_eq ▸ by simp
    have hw41 : w4 ≠ w1 := (Finset.mem_erase.mp hw4_m).1
    have hw4R : w4 ∈ R := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw4_m)).1
    have ha34 : C.Adj w3 w4 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw4_m)).2
    have hw40 : w4 ≠ w0 := fun h => not_adj_of_tf ht ha01.symm ha13 (h ▸ ha34.symm)
    have hw42 : w4 ≠ w2 := by
      intro heq; subst heq
      -- Then {w0, w1, w4, w3} is a C_4 of degree-2 vertices in R, leaving 2 vertices that can have deg_R ≤ 1!
      let C4 : Finset (Fin 11) := {w0, w1, w4, w3}
      have hC4_sub : C4 ⊆ R := by
        intro z hz; simp only [C4, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      have hC4_card : C4.card = 4 := by
        simp [C4, Finset.card_insert_of_notMem, ha01.ne, ha02.ne, hw30.symm, hw12, ha13.ne, hw32.symm]
      have hrem2 : (R \ C4).card = 2 := by rw [Finset.card_sdiff_of_subset hC4_sub, hRcard, hC4_card]
      obtain ⟨z1, hz1⟩ := Finset.card_pos.mp (by omega : 0 < (R \ C4).card)
      have hz1R : z1 ∈ R := (Finset.mem_sdiff.mp hz1).1
      have hz1_not : z1 ∉ C4 := (Finset.mem_sdiff.mp hz1).2
      have hN_z1_sub : R.filter (C.Adj z1) ⊆ (R \ C4).erase z1 := by
        intro y hy
        obtain ⟨hyR, hz1y⟩ := Finset.mem_filter.mp hy
        refine Finset.mem_erase.mpr ⟨hz1y.ne.symm, Finset.mem_sdiff.mpr ⟨hyR, fun hyC4 => ?_⟩⟩
        simp only [C4, Finset.mem_insert, Finset.mem_singleton] at hyC4
        rcases hyC4 with hy' | hy' | hy' | hy'
        · rw [hy'] at hz1y
          have : z1 ∈ R.filter (C.Adj w0) := Finset.mem_filter.mpr ⟨hz1R, hz1y.symm⟩
          rw [hNw0] at this; simp at this; rcases this with rfl | rfl <;> exact hz1_not (by simp [C4])
        · rw [hy'] at hz1y
          have : z1 ∈ (R.filter (C.Adj w1)).erase w0 :=
            Finset.mem_erase.mpr ⟨fun h => hz1_not (by simp [C4, h]), Finset.mem_filter.mpr ⟨hz1R, hz1y.symm⟩⟩
          rw [hw3_eq] at this; exact hz1_not (by simp [C4, Finset.mem_singleton.mp this])
        · rw [hy'] at hz1y
          have hN2_sub : ({w0, w3} : Finset (Fin 11)) ⊆ R.filter (C.Adj w4) := by
            intro t ht'; simp at ht'; rcases ht' with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hw0R, ha02.symm⟩
            · exact Finset.mem_filter.mpr ⟨hw3R, ha34.symm⟩
          have hN2_eq' := Finset.eq_of_subset_of_card_le hN2_sub (by rw [hRreg2 w4 hw2R, Finset.card_pair hw30.symm])
          have : z1 ∈ R.filter (C.Adj w4) := Finset.mem_filter.mpr ⟨hz1R, hz1y.symm⟩
          rw [← hN2_eq'] at this; simp at this; rcases this with rfl | rfl <;> exact hz1_not (by simp [C4])
        · rw [hy'] at hz1y
          have : z1 ∈ (R.filter (C.Adj w3)).erase w1 :=
            Finset.mem_erase.mpr ⟨fun h => hz1_not (by simp [C4, h]), Finset.mem_filter.mpr ⟨hz1R, hz1y.symm⟩⟩
          rw [hw4_eq] at this; exact hz1_not (by simp [C4, Finset.mem_singleton.mp this])
      have hle := Finset.card_le_card hN_z1_sub
      rw [hRreg2 z1 hz1R, Finset.card_erase_of_mem hz1, hrem2] at hle
      omega
    have hN4_eq : I.filter (C.Adj w4) = I \ I.filter (C.Adj w0) := by
      rw [hcomp w3 hw3R w4 hw4R ha34, hN3_eq]
    -- Now {w1, w2, w4} ∪ I.filter (C.Adj w0) is an independent set of size 5!
    have hS_ne : (I \ I.filter (C.Adj w0)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hIcard, hall_eq2 w0 hw0R]
      omega
    obtain ⟨s0, hs0⟩ := hS_ne
    have h1s0 : C.Adj w1 s0 := (Finset.mem_filter.mp (hN1_eq ▸ hs0)).2
    have h2s0 : C.Adj w2 s0 := (Finset.mem_filter.mp (hN2_eq ▸ hs0)).2
    have h4s0 : C.Adj w4 s0 := (Finset.mem_filter.mp (hN4_eq ▸ hs0)).2
    have hnw14 : ¬ C.Adj w1 w4 := not_adj_of_tf ht h1s0.symm h4s0.symm
    have hnw24 : ¬ C.Adj w2 w4 := not_adj_of_tf ht h2s0.symm h4s0.symm
    let I0 := I.filter (C.Adj w0)
    have hI0_card : I0.card = 2 := hall_eq2 w0 hw0R
    have hI0_ind : (∀ x ∈ I0, ∀ y ∈ I0, ¬ C.Adj x y) := subset_indep (Finset.filter_subset _ _) hIind
    have hnot_I0 : ∀ w ∈ ({w1, w2, w4} : Finset (Fin 11)), ∀ x ∈ I0, ¬ C.Adj w x := by
      intro w hw x hx hadj
      simp at hw
      have hx_in : x ∈ I.filter (C.Adj w) := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hadj⟩
      rcases hw with rfl | rfl | rfl
      · rw [hN1_eq] at hx_in; exact (Finset.mem_sdiff.mp hx_in).2 hx
      · rw [hN2_eq] at hx_in; exact (Finset.mem_sdiff.mp hx_in).2 hx
      · rw [hN4_eq] at hx_in; exact (Finset.mem_sdiff.mp hx_in).2 hx
    have hw1_not : w1 ∉ I0 := fun h => (Finset.mem_sdiff.mp hw1R).2 (Finset.mem_insert_of_mem (Finset.mem_filter.mp h).1)
    have hw2_not : w2 ∉ I0 := fun h => (Finset.mem_sdiff.mp hw2R).2 (Finset.mem_insert_of_mem (Finset.mem_filter.mp h).1)
    have hw4_not : w4 ∉ I0 := fun h => (Finset.mem_sdiff.mp hw4R).2 (Finset.mem_insert_of_mem (Finset.mem_filter.mp h).1)
    exfalso
    refine hi5 (insert w1 (insert w2 (insert w4 I0))) ?_ ?_
    · rw [Finset.card_insert_of_notMem (by simp [hw12, hw41.symm, hw1_not]),
          Finset.card_insert_of_notMem (by simp [hw42.symm, hw2_not]),
          Finset.card_insert_of_notMem hw4_not, hI0_card]
    · refine indep_insert (indep_insert (indep_insert hI0_ind ?_) ?_) ?_
      · exact fun x hx => hnot_I0 w4 (by simp) x hx
      · intro x hx; simp at hx; rcases hx with rfl | hx
        · exact hnw24
        · exact hnot_I0 w2 (by simp) x hx
      · intro x hx; simp at hx; rcases hx with rfl | rfl | hx
        · exact hnw12
        · exact hnw14
        · exact hnot_I0 w1 (by simp) x hx

/- ### Part 3: Full proofs of `n = 7` (`2n - 1 = 13`), masks `8757838336` (`7a`) and `33688088` (`7b`) -/

/-- Direct embedding helper for `7a` (mask `8757838336`):
allowed edges are `(1,2), (2,3), (3,4), (3,6), (4,5)`, with `0` isolated. -/
private lemma embed_n7a_of_seven {C : SimpleGraph (Fin 13)}
    (v0 v1 v2 v3 v4 v5 v6 : Fin 13)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4) (h05 : v0 ≠ v5) (h06 : v0 ≠ v6)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5) (h16 : v1 ≠ v6)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h25 : v2 ≠ v5) (h26 : v2 ≠ v6)
    (h34 : v3 ≠ v4) (h35 : v3 ≠ v5) (h36 : v3 ≠ v6)
    (h45 : v4 ≠ v5) (h46 : v4 ≠ v6) (h56 : v5 ≠ v6)
    (na01 : ¬ C.Adj v0 v1) (na02 : ¬ C.Adj v0 v2) (na03 : ¬ C.Adj v0 v3)
    (na04 : ¬ C.Adj v0 v4) (na05 : ¬ C.Adj v0 v5) (na06 : ¬ C.Adj v0 v6)
    (na13 : ¬ C.Adj v1 v3) (na14 : ¬ C.Adj v1 v4) (na15 : ¬ C.Adj v1 v5) (na16 : ¬ C.Adj v1 v6)
    (na24 : ¬ C.Adj v2 v4) (na25 : ¬ C.Adj v2 v5) (na26 : ¬ C.Adj v2 v6)
    (na35 : ¬ C.Adj v3 v5) (na46 : ¬ C.Adj v4 v6) (na56 : ¬ C.Adj v5 v6) :
    (∃ e : Fin 7 ↪ Fin _, ∀ i j : Fin 7, i ≠ j → (8757838336 : ℕ).testBit ((min i j).val * 7 + (max i j).val) = false → ¬ C.Adj (e i) (e j)) := by
  let f : Fin 7 → Fin 13 := ![v0, v1, v2, v3, v4, v5, v6]
  have hfinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    all_goals first
      | exact absurd hij h01 | exact absurd hij h01.symm
      | exact absurd hij h02 | exact absurd hij h02.symm
      | exact absurd hij h03 | exact absurd hij h03.symm
      | exact absurd hij h04 | exact absurd hij h04.symm
      | exact absurd hij h05 | exact absurd hij h05.symm
      | exact absurd hij h06 | exact absurd hij h06.symm
      | exact absurd hij h12 | exact absurd hij h12.symm
      | exact absurd hij h13 | exact absurd hij h13.symm
      | exact absurd hij h14 | exact absurd hij h14.symm
      | exact absurd hij h15 | exact absurd hij h15.symm
      | exact absurd hij h16 | exact absurd hij h16.symm
      | exact absurd hij h23 | exact absurd hij h23.symm
      | exact absurd hij h24 | exact absurd hij h24.symm
      | exact absurd hij h25 | exact absurd hij h25.symm
      | exact absurd hij h26 | exact absurd hij h26.symm
      | exact absurd hij h34 | exact absurd hij h34.symm
      | exact absurd hij h35 | exact absurd hij h35.symm
      | exact absurd hij h36 | exact absurd hij h36.symm
      | exact absurd hij h45 | exact absurd hij h45.symm
      | exact absurd hij h46 | exact absurd hij h46.symm
      | exact absurd hij h56 | exact absurd hij h56.symm
  refine ⟨⟨f, hfinj⟩, ?_⟩
  intro i j hij hbit
  fin_cases i <;> fin_cases j <;> dsimp [f] at hbit ⊢
  all_goals first
    | exact absurd rfl hij
    | (exfalso; revert hbit; decide)
    | exact na01 | exact fun h => na01 h.symm
    | exact na02 | exact fun h => na02 h.symm
    | exact na03 | exact fun h => na03 h.symm
    | exact na04 | exact fun h => na04 h.symm
    | exact na05 | exact fun h => na05 h.symm
    | exact na06 | exact fun h => na06 h.symm
    | exact na13 | exact fun h => na13 h.symm
    | exact na14 | exact fun h => na14 h.symm
    | exact na15 | exact fun h => na15 h.symm
    | exact na16 | exact fun h => na16 h.symm
    | exact na24 | exact fun h => na24 h.symm
    | exact na25 | exact fun h => na25 h.symm
    | exact na26 | exact fun h => na26 h.symm
    | exact na35 | exact fun h => na35 h.symm
    | exact na46 | exact fun h => na46 h.symm
    | exact na56 | exact fun h => na56 h.symm

/-- Direct embedding helper for `7b` (mask `33688088`):
allowed edges are `(0,3), (0,4), (1,2), (1,4), (2,3), (3,4)`, with `5, 6` isolated. -/
private lemma embed_n7b_of_seven {C : SimpleGraph (Fin 13)}
    (v0 v1 v2 v3 v4 v5 v6 : Fin 13)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4) (h05 : v0 ≠ v5) (h06 : v0 ≠ v6)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5) (h16 : v1 ≠ v6)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h25 : v2 ≠ v5) (h26 : v2 ≠ v6)
    (h34 : v3 ≠ v4) (h35 : v3 ≠ v5) (h36 : v3 ≠ v6)
    (h45 : v4 ≠ v5) (h46 : v4 ≠ v6) (h56 : v5 ≠ v6)
    (na01 : ¬ C.Adj v0 v1) (na02 : ¬ C.Adj v0 v2) (na05 : ¬ C.Adj v0 v5) (na06 : ¬ C.Adj v0 v6)
    (na13 : ¬ C.Adj v1 v3) (na15 : ¬ C.Adj v1 v5) (na16 : ¬ C.Adj v1 v6)
    (na24 : ¬ C.Adj v2 v4) (na25 : ¬ C.Adj v2 v5) (na26 : ¬ C.Adj v2 v6)
    (na35 : ¬ C.Adj v3 v5) (na36 : ¬ C.Adj v3 v6)
    (na45 : ¬ C.Adj v4 v5) (na46 : ¬ C.Adj v4 v6) (na56 : ¬ C.Adj v5 v6) :
    (∃ e : Fin 7 ↪ Fin _, ∀ i j : Fin 7, i ≠ j → (33688088 : ℕ).testBit ((min i j).val * 7 + (max i j).val) = false → ¬ C.Adj (e i) (e j)) := by
  let f : Fin 7 → Fin 13 := ![v0, v1, v2, v3, v4, v5, v6]
  have hfinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    all_goals first
      | exact absurd hij h01 | exact absurd hij h01.symm
      | exact absurd hij h02 | exact absurd hij h02.symm
      | exact absurd hij h03 | exact absurd hij h03.symm
      | exact absurd hij h04 | exact absurd hij h04.symm
      | exact absurd hij h05 | exact absurd hij h05.symm
      | exact absurd hij h06 | exact absurd hij h06.symm
      | exact absurd hij h12 | exact absurd hij h12.symm
      | exact absurd hij h13 | exact absurd hij h13.symm
      | exact absurd hij h14 | exact absurd hij h14.symm
      | exact absurd hij h15 | exact absurd hij h15.symm
      | exact absurd hij h16 | exact absurd hij h16.symm
      | exact absurd hij h23 | exact absurd hij h23.symm
      | exact absurd hij h24 | exact absurd hij h24.symm
      | exact absurd hij h25 | exact absurd hij h25.symm
      | exact absurd hij h26 | exact absurd hij h26.symm
      | exact absurd hij h34 | exact absurd hij h34.symm
      | exact absurd hij h35 | exact absurd hij h35.symm
      | exact absurd hij h36 | exact absurd hij h36.symm
      | exact absurd hij h45 | exact absurd hij h45.symm
      | exact absurd hij h46 | exact absurd hij h46.symm
      | exact absurd hij h56 | exact absurd hij h56.symm
  refine ⟨⟨f, hfinj⟩, ?_⟩
  intro i j hij hbit
  fin_cases i <;> fin_cases j <;> dsimp [f] at hbit ⊢
  all_goals first
    | exact absurd rfl hij
    | (exfalso; revert hbit; decide)
    | exact na01 | exact fun h => na01 h.symm
    | exact na02 | exact fun h => na02 h.symm
    | exact na05 | exact fun h => na05 h.symm
    | exact na06 | exact fun h => na06 h.symm
    | exact na13 | exact fun h => na13 h.symm
    | exact na15 | exact fun h => na15 h.symm
    | exact na16 | exact fun h => na16 h.symm
    | exact na24 | exact fun h => na24 h.symm
    | exact na25 | exact fun h => na25 h.symm
    | exact na26 | exact fun h => na26 h.symm
    | exact na35 | exact fun h => na35 h.symm
    | exact na36 | exact fun h => na36 h.symm
    | exact na45 | exact fun h => na45 h.symm
    | exact na46 | exact fun h => na46 h.symm
    | exact na56 | exact fun h => na56 h.symm

/-- Shared `α(C) ≤ 4` structure lemma on `Fin 13`:
if `C` is triangle-free with no independent set of size 5, then `C` is 4-regular and there exist
non-adjacent `a ≠ b`, a vertex `u ∈ N(b) \ N(a)`, and a 5-cycle `h0 - h1 - h2 - h3 - h4 - h0`
disjoint from `N[a] ∪ N[b]`. -/
private lemma exists_c5_pair_of_no_indep5 (C : SimpleGraph (Fin 13)) [DecidableRel C.Adj]
    (ht : C.CliqueFree 3) (hi5 : ∀ I : Finset (Fin 13), I.card = 5 → ¬ (∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y)) :
    ∃ a b u h0 h1 h2 h3 h4 : Fin 13,
      a ≠ b ∧ ¬ C.Adj a b ∧ C.Adj b u ∧ ¬ C.Adj a u ∧
      h0 ≠ h1 ∧ h0 ≠ h2 ∧ h0 ≠ h3 ∧ h0 ≠ h4 ∧
      h1 ≠ h2 ∧ h1 ≠ h3 ∧ h1 ≠ h4 ∧ h2 ≠ h3 ∧ h2 ≠ h4 ∧ h3 ≠ h4 ∧
      C.Adj h0 h1 ∧ C.Adj h1 h2 ∧ C.Adj h2 h3 ∧ C.Adj h3 h4 ∧ C.Adj h4 h0 ∧
      ¬ C.Adj h0 h2 ∧ ¬ C.Adj h0 h3 ∧ ¬ C.Adj h1 h3 ∧ ¬ C.Adj h1 h4 ∧ ¬ C.Adj h2 h4 ∧
      (∀ x ∈ ({h0, h1, h2, h3, h4} : Finset (Fin 13)),
        x ≠ a ∧ x ≠ b ∧ x ≠ u ∧ ¬ C.Adj a x ∧ ¬ C.Adj b x) := by
  have hdeg_le4 : ∀ v : Fin 13, C.degree v ≤ 4 := by
    intro v; by_contra! h5
    obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq
      (show 5 ≤ (C.neighborFinset v).card by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega)
    exact hi5 I hIcard (subset_indep hIsub (neighbor_indep ht v))
  have hdeg_ge4 : ∀ v : Fin 13, 4 ≤ C.degree v := by
    intro v; by_contra! h3
    let S := Finset.univ \ insert v (C.neighborFinset v)
    have hScard : 9 ≤ S.card := by
      have hvN : v ∉ C.neighborFinset v := by simp
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_insert_of_notMem hvN, SimpleGraph.card_neighborFinset_eq_degree]
      omega
    obtain ⟨I, hIS, hIcard, hIind⟩ := exists_indep_four C ht S hScard
    have hvI : v ∉ I := fun h => (Finset.mem_sdiff.mp (hIS h)).2 (Finset.mem_insert_self _ _)
    exact hi5 (insert v I) (by rw [Finset.card_insert_of_notMem hvI, hIcard])
      (indep_insert hIind fun y hy hadj =>
        (Finset.mem_sdiff.mp (hIS hy)).2 (Finset.mem_insert_of_mem ((C.mem_neighborFinset _ _).mpr hadj)))
  have hreg4 : ∀ v : Fin 13, C.degree v = 4 := fun v => le_antisymm (hdeg_le4 v) (hdeg_ge4 v)
  -- Double count common neighbors over ordered non-adjacent pairs P
  let P : Finset (Fin 13 × Fin 13) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1 ≠ p.2 ∧ ¬ C.Adj p.1 p.2)
  have hP_card : P.card = 104 := by
    have h1 : P.card = ∑ a : Fin 13, (Finset.univ.filter (fun b : Fin 13 => a ≠ b ∧ ¬ C.Adj a b)).card := by
      simp only [P, Finset.card_filter, Finset.sum_product]
    rw [h1]
    have h2 : ∀ a : Fin 13, (Finset.univ.filter (fun b : Fin 13 => a ≠ b ∧ ¬ C.Adj a b)).card = 8 := by
      intro a
      have heq : Finset.univ.filter (fun b : Fin 13 => a ≠ b ∧ ¬ C.Adj a b) =
          Finset.univ \ insert a (C.neighborFinset a) := by
        ext b; simp [SimpleGraph.mem_neighborFinset, eq_comm]
      rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree, hreg4 a]
    simp [h2]
  have hsum_comm : ∑ p ∈ P, (C.neighborFinset p.1 ∩ C.neighborFinset p.2).card = 156 := by
    have hstep1 : ∑ p ∈ P, (C.neighborFinset p.1 ∩ C.neighborFinset p.2).card =
        ∑ p ∈ P, ∑ x : Fin 13, if C.Adj p.1 x ∧ C.Adj p.2 x then 1 else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.card_filter]
      congr 1; ext x; simp [SimpleGraph.mem_neighborFinset]
    rw [hstep1, Finset.sum_comm]
    have hstep2 : ∀ x : Fin 13, (∑ p ∈ P, if C.Adj p.1 x ∧ C.Adj p.2 x then 1 else 0) = 12 := by
      intro x
      have hfilt : (∑ p ∈ P, if C.Adj p.1 x ∧ C.Adj p.2 x then 1 else 0) =
          (P.filter (fun p => C.Adj p.1 x ∧ C.Adj p.2 x)).card := by
        rw [Finset.card_filter]
      rw [hfilt]
      have heq : P.filter (fun p => C.Adj p.1 x ∧ C.Adj p.2 x) =
          (C.neighborFinset x ×ˢ C.neighborFinset x).filter (fun p => p.1 ≠ p.2) := by
        ext ⟨a, b⟩
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨⟨hab, _⟩, hax, hbx⟩; exact ⟨⟨hax.symm, hbx.symm⟩, hab⟩
        · rintro ⟨⟨hxa, hxb⟩, hab⟩; exact ⟨⟨hab, not_adj_of_tf ht hxa hxb⟩, hxa.symm, hxb.symm⟩
      rw [heq]
      have hprod : ((C.neighborFinset x ×ˢ C.neighborFinset x).filter (fun p => p.1 ≠ p.2)).card =
          ∑ a ∈ C.neighborFinset x, ((C.neighborFinset x).erase a).card := by
        simp only [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.card_filter]
        congr 1; ext b; simp [eq_comm, and_comm]
      rw [hprod]
      have hcard_er : ∀ a ∈ C.neighborFinset x, ((C.neighborFinset x).erase a).card = 3 := by
        intro a ha; rw [Finset.card_erase_of_mem ha, SimpleGraph.card_neighborFinset_eq_degree, hreg4 x]
      rw [Finset.sum_congr rfl hcard_er, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, hreg4 x]
      rfl
    simp [hstep2]
  have hex_pair : ∃ p ∈ P, 2 ≤ (C.neighborFinset p.1 ∩ C.neighborFinset p.2).card := by
    by_contra! hle1
    have hsum_le : ∑ p ∈ P, (C.neighborFinset p.1 ∩ C.neighborFinset p.2).card ≤ 104 := by
      calc ∑ p ∈ P, (C.neighborFinset p.1 ∩ C.neighborFinset p.2).card
          ≤ ∑ _p ∈ P, 1 := Finset.sum_le_sum fun p hp => Nat.le_of_lt_succ (hle1 p hp)
        _ = 104 := by simp [hP_card]
    omega
  obtain ⟨⟨a, b⟩, habP, hc2⟩ := hex_pair
  have hab : a ≠ b := (Finset.mem_filter.mp habP).2.1
  have hnab : ¬ C.Adj a b := (Finset.mem_filter.mp habP).2.2
  let Na := C.neighborFinset a
  let Nb := C.neighborFinset b
  let U := insert a Na ∪ insert b Nb
  let H := Finset.univ \ U
  have ha_not_Nb : a ∉ Nb := fun h => hnab ((C.mem_neighborFinset b a).mp h).symm
  have hb_not_Na : b ∉ Na := fun h => hnab ((C.mem_neighborFinset a b).mp h)
  have hU_eq : U = insert a (insert b (Na ∪ Nb)) := by
    ext z; simp [U]; tauto
  have hU_card : U.card = 10 - (Na ∩ Nb).card := by
    have ha_not : a ∉ insert b (Na ∪ Nb) := by simp [hab, ha_not_Nb, Na]
    have hb_not : b ∉ Na ∪ Nb := by simp [hb_not_Na, Nb]
    rw [hU_eq, Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hb_not]
    have hun := Finset.card_union_add_card_inter Na Nb
    have hNa4 : Na.card = 4 := by simpa [Na, SimpleGraph.card_neighborFinset_eq_degree] using hreg4 a
    have hNb4 : Nb.card = 4 := by simpa [Nb, SimpleGraph.card_neighborFinset_eq_degree] using hreg4 b
    omega
  have hH_card_ge5 : 5 ≤ H.card := by
    have hc2' : 2 ≤ (Na ∩ Nb).card := hc2
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hU_card]
    have hle4 : (Na ∩ Nb).card ≤ 4 :=
      (Finset.card_le_card Finset.inter_subset_left).trans (by simpa [Na, SimpleGraph.card_neighborFinset_eq_degree] using hdeg_le4 a)
    omega
  have hH_no3 : ∀ J ⊆ H, J.card = 3 → ¬ (∀ x ∈ J, ∀ y ∈ J, ¬ C.Adj x y) := by
    intro J hJH hJ3 hJind
    have haJ : a ∉ J := fun h => (Finset.mem_sdiff.mp (hJH h)).2 (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    have hbJ : b ∉ J := fun h => (Finset.mem_sdiff.mp (hJH h)).2 (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    refine hi5 (insert a (insert b J)) ?_ ?_
    · rw [Finset.card_insert_of_notMem (by simp [hab, haJ]), Finset.card_insert_of_notMem hbJ, hJ3]
    · refine indep_insert (indep_insert hJind fun x hx hadj =>
          (Finset.mem_sdiff.mp (hJH hx)).2 (Finset.mem_union_right _ (Finset.mem_insert_of_mem ((C.mem_neighborFinset _ _).mpr hadj)))) ?_
      intro x hx; simp at hx; rcases hx with rfl | hx
      · exact hnab
      · intro hadj
        exact (Finset.mem_sdiff.mp (hJH hx)).2 (Finset.mem_union_left _ (Finset.mem_insert_of_mem ((C.mem_neighborFinset _ _).mpr hadj)))
  have hH_card_eq5 : H.card = 5 := by
    by_contra hne
    obtain ⟨J, hJH, hJ3, hJind⟩ := exists_indep_three C ht H (by omega)
    exact hH_no3 J hJH hJ3 hJind
  have hc_eq2 : (Na ∩ Nb).card = 2 := by
    have := Finset.card_sdiff_of_subset (Finset.subset_univ U)
    rw [Finset.card_univ, Fintype.card_fin, hU_card] at this
    have hle4 : (Na ∩ Nb).card ≤ 4 :=
      (Finset.card_le_card Finset.inter_subset_left).trans (by simpa [Na, SimpleGraph.card_neighborFinset_eq_degree] using hdeg_le4 a)
    change H.card = _ at this
    omega
  have hNb_diff_pos : 0 < (Nb \ Na).card := by
    have h1 : (Nb \ Na).card = Nb.card - (Na ∩ Nb).card := by
      rw [← Finset.card_sdiff_add_card_inter Nb Na, Finset.inter_comm]; omega
    have hNb4 : Nb.card = 4 := by simpa [Nb, SimpleGraph.card_neighborFinset_eq_degree] using hreg4 b
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hNb_diff_pos
  have huNb : u ∈ Nb := (Finset.mem_sdiff.mp hu).1
  have hu_not_Na : u ∉ Na := (Finset.mem_sdiff.mp hu).2
  have hbu : C.Adj b u := (C.mem_neighborFinset b u).mp huNb
  have hnau : ¬ C.Adj a u := fun h => hu_not_Na ((C.mem_neighborFinset a u).mpr h)
  obtain ⟨h0, h1, h2, h3, h4, hh0, hh1, hh2, hh3, hh4,
    h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
    a01, a12, a23, a34, a40⟩ :=
    five_vert_c5 C ht H hH_card_eq5 hH_no3
  have na02 : ¬ C.Adj h0 h2 := not_adj_of_tf ht a01.symm a12
  have na03 : ¬ C.Adj h0 h3 := not_adj_of_tf ht a40 a34.symm
  have na13 : ¬ C.Adj h1 h3 := not_adj_of_tf ht a12.symm a23
  have na14 : ¬ C.Adj h1 h4 := not_adj_of_tf ht a01 a40.symm
  have na24 : ¬ C.Adj h2 h4 := not_adj_of_tf ht a23.symm a34
  refine ⟨a, b, u, h0, h1, h2, h3, h4, hab, hnab, hbu, hnau,
    h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
    a01, a12, a23, a34, a40, na02, na03, na13, na14, na24, ?_⟩
  intro x hx
  have hxH : x ∈ H := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hx_not_U : x ∉ U := (Finset.mem_sdiff.mp hxH).2
  refine ⟨fun h => hx_not_U (Finset.mem_union_left _ (h ▸ Finset.mem_insert_self _ _)),
    fun h => hx_not_U (Finset.mem_union_right _ (h ▸ Finset.mem_insert_self _ _)),
    fun h => hx_not_U (Finset.mem_union_right _ (Finset.mem_insert_of_mem (h ▸ huNb))),
    fun h => hx_not_U (Finset.mem_union_left _ (Finset.mem_insert_of_mem ((C.mem_neighborFinset _ _).mpr h))),
    fun h => hx_not_U (Finset.mem_union_right _ (Finset.mem_insert_of_mem ((C.mem_neighborFinset _ _).mpr h)))⟩

/-- Helper for `7a`: given an independent set `I` of size 5, `no_indep_6`, and `w ∉ I` with `deg_I(w) = 1`,
embed `7a` (mask `8757838336`). -/
private lemma embed_n7a_of_indep5_deg1 {C : SimpleGraph (Fin 13)} [DecidableRel C.Adj]
    (ht : C.CliqueFree 3) (hi6 : ∀ J : Finset (Fin 13), J.card = 6 → ¬ (∀ x ∈ J, ∀ y ∈ J, ¬ C.Adj x y))
    (I : Finset (Fin 13)) (hI : I.card = 5) (hind : (∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y))
    (w : Fin 13) (hwI : w ∉ I) (hdw : (I.filter (C.Adj w)).card = 1) :
    (∃ e : Fin 7 ↪ Fin _, ∀ i j : Fin 7, i ≠ j → (8757838336 : ℕ).testBit ((min i j).val * 7 + (max i j).val) = false → ¬ C.Adj (e i) (e j)) := by
  let R := Finset.univ \ I
  have hRcard : R.card = 8 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hI]
  let Rhi := R.filter (fun z => 3 ≤ (I.filter (C.Adj z)).card)
  have hRhi_ind : (∀ x ∈ Rhi, ∀ y ∈ Rhi, ¬ C.Adj x y) := indep_of_large_deg_into ht (I := I)
    (fun z hz => by have := (Finset.mem_filter.mp hz).2; omega)
  have hRhi_le5 : Rhi.card ≤ 5 := by
    by_contra! h6
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq h6
    exact hi6 J hJcard (subset_indep hJsub hRhi_ind)
  let Rlo := R.filter (fun z => (I.filter (C.Adj z)).card ≤ 2)
  have hRlo_ge3 : 3 ≤ Rlo.card := by
    have hpart : Rhi.card + Rlo.card = R.card := by
      have h := Finset.card_filter_add_card_filter_not (s := R) (p := fun z => 3 ≤ (I.filter (C.Adj z)).card)
      have h2 : R.filter (fun z => ¬ 3 ≤ (I.filter (C.Adj z)).card) = Rlo := by
        ext z; simp [Rlo]; omega
      rw [h2] at h; exact h
    omega
  have hw_Rlo : w ∈ Rlo := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwI⟩, by omega⟩
  have hrem_pos : 0 < (Rlo.erase w).card := by rw [Finset.card_erase_of_mem hw_Rlo]; omega
  obtain ⟨v, hv_m⟩ := Finset.card_pos.mp hrem_pos
  have hvw : v ≠ w := (Finset.mem_erase.mp hv_m).1
  have hv_Rlo : v ∈ Rlo := Finset.mem_of_mem_erase hv_m
  have hvI : v ∉ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv_Rlo).1).2
  have hdv : (I.filter (C.Adj v)).card ≤ 2 := (Finset.mem_filter.mp hv_Rlo).2
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hdw
  have ha_m : a ∈ I.filter (C.Adj w) := ha_eq ▸ by simp
  have haI : a ∈ I := (Finset.mem_filter.mp ha_m).1
  have hwa : C.Adj w a := (Finset.mem_filter.mp ha_m).2
  have hnw : ∀ x ∈ I, x ≠ a → ¬ C.Adj w x := fun x hx hxa hadj => by
    have : x ∈ I.filter (C.Adj w) := Finset.mem_filter.mpr ⟨hx, hadj⟩
    rw [ha_eq] at this; exact hxa (Finset.mem_singleton.mp this)
  -- Pick two distinct vertices b, c ∈ I.erase a covering (I.erase a).filter (C.Adj v)
  let Nv' := (I.erase a).filter (C.Adj v)
  have hNv'_sub : Nv' ⊆ I.erase a := Finset.filter_subset _ _
  have hNv'_le2 : Nv'.card ≤ 2 :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))).trans hdv
  have hIa_card : (I.erase a).card = 4 := by rw [Finset.card_erase_of_mem haI, hI]
  have hpad : ∃ B ⊆ I.erase a, B.card = 2 ∧ Nv' ⊆ B := by
    have hrem : 2 - Nv'.card ≤ ((I.erase a) \ Nv').card := by
      rw [Finset.card_sdiff_of_subset hNv'_sub, hIa_card]; omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrem
    have hdisj : Disjoint Nv' T := Finset.disjoint_sdiff.mono_right hTsub
    refine ⟨Nv' ∪ T, Finset.union_subset hNv'_sub (hTsub.trans Finset.sdiff_subset), ?_, Finset.subset_union_left⟩
    rw [Finset.card_union_of_disjoint hdisj, hTcard]; omega
  obtain ⟨B, hBsub, hB2, hNv'B⟩ := hpad
  obtain ⟨b, c, hbc, rfl⟩ := Finset.card_eq_two.mp hB2
  have hb_m : b ∈ I.erase a := hBsub (by simp)
  have hc_m : c ∈ I.erase a := hBsub (by simp)
  have hba : b ≠ a := (Finset.mem_erase.mp hb_m).1
  have hbI : b ∈ I := Finset.mem_of_mem_erase hb_m
  have hca : c ≠ a := (Finset.mem_erase.mp hc_m).1
  have hcI : c ∈ I := Finset.mem_of_mem_erase hc_m
  have hrem2 : (((I.erase a).erase b).erase c).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbc.symm, hc_m⟩),
        Finset.card_erase_of_mem hb_m, hIa_card]
  obtain ⟨d, e, hde, hde_eq⟩ := Finset.card_eq_two.mp hrem2
  have hd_m : d ∈ ((I.erase a).erase b).erase c := hde_eq ▸ by simp
  have he_m : e ∈ ((I.erase a).erase b).erase c := hde_eq ▸ by simp
  have hdc : d ≠ c := (Finset.mem_erase.mp hd_m).1
  have hdb : d ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hd_m).2).1
  have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd_m).2).2).1
  have hdI : d ∈ I := Finset.mem_of_mem_erase (Finset.mem_erase.mp (Finset.mem_erase.mp hd_m).2).2
  have hec : e ≠ c := (Finset.mem_erase.mp he_m).1
  have heb : e ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp he_m).2).1
  have hea : e ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp he_m).2).2).1
  have heI : e ∈ I := Finset.mem_of_mem_erase (Finset.mem_erase.mp (Finset.mem_erase.mp he_m).2).2
  have hnvd : ¬ C.Adj v d := fun hadj => by
    have : d ∈ ({b, c} : Finset (Fin 13)) := hNv'B (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hda, hdI⟩, hadj⟩)
    simp [hdb, hdc] at this
  have hnve : ¬ C.Adj v e := fun hadj => by
    have : e ∈ ({b, c} : Finset (Fin 13)) := hNv'B (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hea, heI⟩, hadj⟩)
    simp [heb, hec] at this
  have hna : ∀ x ∈ I, x ≠ w := fun x hx h => hwI (h ▸ hx)
  have hnv_ne : ∀ x ∈ I, x ≠ v := fun x hx h => hvI (h ▸ hx)
  by_cases hvw_adj : C.Adj w v
  · have hnva : ¬ C.Adj v a := not_adj_of_tf ht hvw_adj hwa
    -- Map: 0->d, 1->a, 2->w, 3->v, 4->b, 5->e, 6->c
    exact embed_n7a_of_seven d a w v b e c
      hda (hna d hdI) (hnv_ne d hdI) hdb hde hdc
      (hna a haI) (hnv_ne a haI) hba.symm hea.symm hca.symm
      hvw.symm (hna b hbI).symm (hna e heI).symm (hna c hcI).symm
      (hnv_ne b hbI).symm (hnv_ne e heI).symm (hnv_ne c hcI).symm
      heb.symm hbc hec
      (hind d hdI a haI) (fun h => hnw d hdI hda h.symm) (fun h => hnvd h.symm)
      (hind d hdI b hbI) (hind d hdI e heI) (hind d hdI c hcI)
      (fun h => hnva h.symm) (hind a haI b hbI) (hind a haI e heI) (hind a haI c hcI)
      (hnw b hbI hba) (hnw e heI hea) (hnw c hcI hca)
      hnve (hind b hbI c hcI) (hind e heI c hcI)
  · by_cases hva : C.Adj v a
    · -- Then |Nv'| ≤ 1, so we can pick a vertex in {b, c} non-adjacent to v!
      have hNv'_le1 : Nv'.card ≤ 1 := by
        have ha_in : a ∈ I.filter (C.Adj v) := Finset.mem_filter.mpr ⟨haI, hva⟩
        have hsub : Nv' ⊆ (I.filter (C.Adj v)).erase a := fun z hz =>
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hz).1).1,
            Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem ha_in] at this; omega
      have hnot_both : ¬ C.Adj v b ∨ ¬ C.Adj v c := by
        by_contra! h
        have hsub : ({b, c} : Finset (Fin 13)) ⊆ Nv' := by
          intro z hz; simp at hz; rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hb_m, h.1⟩
          · exact Finset.mem_filter.mpr ⟨hc_m, h.2⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hbc] at this; omega
      rcases hnot_both with hnvb | hnvc
      · -- Only edges: (w,a), (v,a), (v,c). Map: 0->b, 1->d, 2->w, 3->a, 4->v, 5->c, 6->e
        exact embed_n7a_of_seven b d w a v c e
          hdb.symm (hna b hbI) hba (hnv_ne b hbI) hbc heb.symm
          (hna d hdI) hda (hnv_ne d hdI) hdc hde
          (hna a haI).symm hvw.symm (hna c hcI).symm (hna e heI).symm
          (hnv_ne a haI) hca.symm hea.symm
          (hnv_ne c hcI).symm (hnv_ne e heI).symm hec.symm
          (hind b hbI d hdI) (fun h => hnw b hbI hba h.symm) (hind b hbI a haI)
          (fun h => hnvb h.symm) (hind b hbI c hcI) (hind b hbI e heI)
          (hind d hdI a haI) (fun h => hnvd h.symm) (hind d hdI c hcI) (hind d hdI e heI)
          hvw_adj (hnw c hcI hca) (hnw e heI hea)
          (hind a haI c hcI) hnve (hind c hcI e heI)
      · -- Only edges: (w,a), (v,a), (v,b). Map: 0->c, 1->d, 2->w, 3->a, 4->v, 5->b, 6->e
        exact embed_n7a_of_seven c d w a v b e
          hdc.symm (hna c hcI) hca (hnv_ne c hcI) hbc.symm hec.symm
          (hna d hdI) hda (hnv_ne d hdI) hdb hde
          (hna a haI).symm hvw.symm (hna b hbI).symm (hna e heI).symm
          (hnv_ne a haI) hba.symm hea.symm
          (hnv_ne b hbI).symm (hnv_ne e heI).symm heb.symm
          (hind c hcI d hdI) (fun h => hnw c hcI hca h.symm) (hind c hcI a haI)
          (fun h => hnvc h.symm) (hind c hcI b hbI) (hind c hcI e heI)
          (hind d hdI a haI) (fun h => hnvd h.symm) (hind d hdI b hbI) (hind d hdI e heI)
          hvw_adj (hnw b hbI hba) (hnw e heI hea)
          (hind a haI b hbI) hnve (hind b hbI e heI)
    · -- ¬ C.Adj w v and ¬ C.Adj v a: only edges (w,a), (v,b), (v,c).
      -- Map: 0->d, 1->w, 2->a, 3->b, 4->v, 5->c, 6->e
      exact embed_n7a_of_seven d w a b v c e
        (hna d hdI) hda hdb (hnv_ne d hdI) hdc hde
        (hna a haI).symm (hna b hbI).symm hvw.symm (hna c hcI).symm (hna e heI).symm
        hba.symm (hnv_ne a haI) hca.symm hea.symm
        (hnv_ne b hbI) hbc heb.symm
        (hnv_ne c hcI).symm (hnv_ne e heI).symm hec.symm
        (fun h => hnw d hdI hda h.symm) (hind d hdI a haI) (hind d hdI b hbI)
        (fun h => hnvd h.symm) (hind d hdI c hcI) (hind d hdI e heI)
        (hnw b hbI hba) hvw_adj (hnw c hcI hca) (hnw e heI hea)
        (fun h => hva h.symm) (hind a haI c hcI) (hind a haI e heI)
        (hind b hbI c hcI) hnve (hind c hcI e heI)

/-- Full proof of `n = 7`, `2n - 1 = 13`, mask `8757838336` (`7a`). -/
private lemma case_n7a (C : SimpleGraph (Fin 13)) (ht : C.CliqueFree 3) :
    (∃ e : Fin 7 ↪ Fin _, ∀ i j : Fin 7, i ≠ j → (8757838336 : ℕ).testBit ((min i j).val * 7 + (max i j).val) = false → ¬ C.Adj (e i) (e j)) := by
  classical
  have ha_deg : (7 - 1) / 2 ≤ (Finset.univ.filter (fun j : Fin 7 =>
      j ≠ (3 : Fin 7) ∧ (8757838336 : ℕ).testBit ((min (3 : Fin 7) j).val * 7 + (max (3 : Fin 7) j).val) = true)).card := by
    decide
  by_cases hi6 : ∃ I : Finset (Fin 13), I.card = 6 ∧ (∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y)
  · obtain ⟨I, hI, hind⟩ := hi6
    exact embed_of_indep_pred (by omega) 8757838336 ht (3 : Fin 7) ha_deg I hI hind
  replace hi6 : ∀ I : Finset (Fin 13), I.card = 6 → ¬ (∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y) :=
    fun I hI hind => hi6 ⟨I, hI, hind⟩
  by_cases hi5 : ∃ I : Finset (Fin 13), I.card = 5 ∧ (∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y)
  · obtain ⟨I, hI, hind⟩ := hi5
    let R := Finset.univ \ I
    have hRcard : R.card = 8 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hI]
    let Rhi := R.filter (fun z => 3 ≤ (I.filter (C.Adj z)).card)
    have hRhi_ind : (∀ x ∈ Rhi, ∀ y ∈ Rhi, ¬ C.Adj x y) := indep_of_large_deg_into ht (I := I)
      (fun z hz => by have := (Finset.mem_filter.mp hz).2; omega)
    have hRhi_le5 : Rhi.card ≤ 5 := by
      by_contra! h6
      obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq h6
      exact hi6 J hJcard (subset_indep hJsub hRhi_ind)
    let Rlo := R.filter (fun z => (I.filter (C.Adj z)).card ≤ 2)
    have hRpart : Rhi.card + Rlo.card = 8 := by
      have h := Finset.card_filter_add_card_filter_not (s := R) (p := fun z => 3 ≤ (I.filter (C.Adj z)).card)
      have h2 : R.filter (fun z => ¬ 3 ≤ (I.filter (C.Adj z)).card) = Rlo := by
        ext z; simp [Rlo]; omega
      rw [h2, hRcard] at h; exact h
    have hRlo_ge3 : 3 ≤ Rlo.card := by omega
    have hR_ge1 : ∀ w ∈ R, 1 ≤ (I.filter (C.Adj w)).card := by
      intro w hw; by_contra! h0
      have hzero : (I.filter (C.Adj w)).card = 0 := by omega
      have hwI : w ∉ I := (Finset.mem_sdiff.mp hw).2
      exact hi6 (insert w I) (by rw [Finset.card_insert_of_notMem hwI, hI])
        (indep_insert hind fun x hx hadj => by
          have : x ∈ I.filter (C.Adj w) := Finset.mem_filter.mpr ⟨hx, hadj⟩
          rw [Finset.card_eq_zero.mp hzero] at this; exact Finset.notMem_empty _ this)
    by_cases hdeg1 : ∃ w ∈ Rlo, (I.filter (C.Adj w)).card = 1
    · obtain ⟨w, hwRlo, hdw1⟩ := hdeg1
      exact embed_n7a_of_indep5_deg1 ht hi6 I hI hind w (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwRlo).1).2 hdw1
    push Not at hdeg1
    have hRlo_eq2 : ∀ w ∈ Rlo, (I.filter (C.Adj w)).card = 2 := fun w hw => by
      have h1 := hR_ge1 w (Finset.mem_filter.mp hw).1
      have h2 := (Finset.mem_filter.mp hw).2
      have h3 := hdeg1 w hw; omega
    -- Check if two vertices in Rlo have overlap 1 in I
    by_cases hov1 : ∃ u ∈ Rlo, ∃ v ∈ Rlo, (I.filter (C.Adj u) ∩ I.filter (C.Adj v)).card = 1
    · obtain ⟨u, huRlo, v, hvRlo, hov⟩ := hov1
      have huI : u ∉ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp huRlo).1).2
      have hvI : v ∉ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvRlo).1).2
      have huv : u ≠ v := fun h => by
        subst h; rw [Finset.inter_self, hRlo_eq2 u huRlo] at hov; omega
      obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hov
      have ha_m : a ∈ I.filter (C.Adj u) ∩ I.filter (C.Adj v) := ha_eq ▸ by simp
      have haI : a ∈ I := (Finset.mem_filter.mp (Finset.mem_inter.mp ha_m).1).1
      have hua : C.Adj u a := (Finset.mem_filter.mp (Finset.mem_inter.mp ha_m).1).2
      have hva : C.Adj v a := (Finset.mem_filter.mp (Finset.mem_inter.mp ha_m).2).2
      have hnuv : ¬ C.Adj u v := not_adj_of_tf ht hua.symm hva.symm
      have hu_rem : ((I.filter (C.Adj u)).erase a).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_inter.mp ha_m).1, hRlo_eq2 u huRlo]
      obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hu_rem
      have hb_m : b ∈ (I.filter (C.Adj u)).erase a := hb_eq ▸ by simp
      have hba : b ≠ a := (Finset.mem_erase.mp hb_m).1
      have hbI : b ∈ I := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb_m)).1
      have hv_rem : ((I.filter (C.Adj v)).erase a).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_inter.mp ha_m).2, hRlo_eq2 v hvRlo]
      obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hv_rem
      have hc_m : c ∈ (I.filter (C.Adj v)).erase a := hc_eq ▸ by simp
      have hca : c ≠ a := (Finset.mem_erase.mp hc_m).1
      have hcI : c ∈ I := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hc_m)).1
      have hbc : b ≠ c := fun h => by
        subst h
        have : b ∈ I.filter (C.Adj u) ∩ I.filter (C.Adj v) :=
          Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hb_m, Finset.mem_of_mem_erase hc_m⟩
        rw [ha_eq] at this; exact hba (Finset.mem_singleton.mp this)
      have hrem2 : (((I.erase a).erase b).erase c).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hca, hcI⟩⟩),
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba, hbI⟩), Finset.card_erase_of_mem haI, hI]
      obtain ⟨d, e, hde, hde_eq⟩ := Finset.card_eq_two.mp hrem2
      have hd_m : d ∈ ((I.erase a).erase b).erase c := hde_eq ▸ by simp
      have he_m : e ∈ ((I.erase a).erase b).erase c := hde_eq ▸ by simp
      have hdc : d ≠ c := (Finset.mem_erase.mp hd_m).1
      have hdb : d ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hd_m).2).1
      have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd_m).2).2).1
      have hdI : d ∈ I := Finset.mem_of_mem_erase (Finset.mem_erase.mp (Finset.mem_erase.mp hd_m).2).2
      have hec : e ≠ c := (Finset.mem_erase.mp he_m).1
      have heb : e ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp he_m).2).1
      have hea : e ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp he_m).2).2).1
      have heI : e ∈ I := Finset.mem_of_mem_erase (Finset.mem_erase.mp (Finset.mem_erase.mp he_m).2).2
      have hnu : ∀ x ∈ I, x ≠ a → x ≠ b → ¬ C.Adj u x := fun x hx hxa hxb hadj => by
        have : x ∈ (I.filter (C.Adj u)).erase a := Finset.mem_erase.mpr ⟨hxa, Finset.mem_filter.mpr ⟨hx, hadj⟩⟩
        rw [hb_eq] at this; exact hxb (Finset.mem_singleton.mp this)
      have hnv : ∀ x ∈ I, x ≠ a → x ≠ c → ¬ C.Adj v x := fun x hx hxa hxc hadj => by
        have : x ∈ (I.filter (C.Adj v)).erase a := Finset.mem_erase.mpr ⟨hxa, Finset.mem_filter.mpr ⟨hx, hadj⟩⟩
        rw [hc_eq] at this; exact hxc (Finset.mem_singleton.mp this)
      -- P_5: b - u - a - v - c, plus isolated d, e. Map: 0->d, 1->b, 2->u, 3->a, 4->v, 5->c, 6->e
      exact embed_n7a_of_seven d b u a v c e
        hdb (fun h => huI (h ▸ hdI)) hda (fun h => hvI (h ▸ hdI)) hdc hde
        (fun h => huI (h ▸ hbI)) hba (fun h => hvI (h ▸ hbI)) hbc heb.symm
        (fun h => huI (h.symm ▸ haI)) huv (fun h => huI (h.symm ▸ hcI)) (fun h => huI (h.symm ▸ heI))
        (fun h => hvI (h ▸ haI)) hca.symm hea.symm
        (fun h => hvI (h.symm ▸ hcI)) (fun h => hvI (h.symm ▸ heI)) hec.symm
        (hind d hdI b hbI) (fun h => hnu d hdI hda hdb h.symm) (hind d hdI a haI)
        (fun h => hnv d hdI hda hdc h.symm) (hind d hdI c hcI) (hind d hdI e heI)
        (hind b hbI a haI) (fun h => hnv b hbI hba hbc h.symm) (hind b hbI c hcI) (hind b hbI e heI)
        hnuv (hnu c hcI hca hbc.symm) (hnu e heI hea heb)
        (hind a haI c hcI) (hnv e heI hea hec) (hind c hcI e heI)
    push Not at hov1
    -- Every two vertices in Rlo have equal or disjoint 2-sets in I!
    have hdisj_or_eq : ∀ u ∈ Rlo, ∀ v ∈ Rlo,
        I.filter (C.Adj u) = I.filter (C.Adj v) ∨ Disjoint (I.filter (C.Adj u)) (I.filter (C.Adj v)) := by
      intro u hu v hv
      have hle : (I.filter (C.Adj u) ∩ I.filter (C.Adj v)).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_left).trans (by rw [hRlo_eq2 u hu])
      have hne1 := hov1 u hu v hv
      by_cases h0 : (I.filter (C.Adj u) ∩ I.filter (C.Adj v)).card = 0
      · exact Or.inr (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0))
      · have h2 : (I.filter (C.Adj u) ∩ I.filter (C.Adj v)).card = 2 := by omega
        have e1 : I.filter (C.Adj u) ∩ I.filter (C.Adj v) = I.filter (C.Adj u) :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hRlo_eq2 u hu, h2])
        have e2 : I.filter (C.Adj u) ∩ I.filter (C.Adj v) = I.filter (C.Adj v) :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hRlo_eq2 v hv, h2])
        exact Or.inl (e1.symm.trans e2)
    -- Pick u0 ∈ Rlo, let S1 = N_I(u0) (card 2). Not all of Rlo can have N_I = S1 (else indep 6!).
    obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < Rlo.card)
    let S1 := I.filter (C.Adj u0)
    have hS1_card : S1.card = 2 := hRlo_eq2 u0 hu0
    have hS1_sub : S1 ⊆ I := Finset.filter_subset _ _
    let A := Rlo.filter (fun z => I.filter (C.Adj z) = S1)
    have hA_le2 : A.card ≤ 2 := by
      by_contra! h3
      have hA_ind : (∀ x ∈ A, ∀ y ∈ A, ¬ C.Adj x y) := by
        obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < S1.card)
        intro p hp q hq
        have hp' : x0 ∈ I.filter (C.Adj p) := (Finset.mem_filter.mp hp).2.symm ▸ hx0
        have hq' : x0 ∈ I.filter (C.Adj q) := (Finset.mem_filter.mp hq).2.symm ▸ hx0
        exact not_adj_of_tf ht (Finset.mem_filter.mp hp').2.symm (Finset.mem_filter.mp hq').2.symm
      have hdisj : Disjoint A (I \ S1) := by
        rw [Finset.disjoint_left]; intro z hzA hzI
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hzA).1).1).2 (Finset.mem_sdiff.mp hzI).1
      have hun_card : 6 ≤ (A ∪ (I \ S1)).card := by
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hS1_sub, hI, hS1_card]; omega
      have hun_ind : (∀ x ∈ (A ∪ (I \ S1)), ∀ y ∈ (A ∪ (I \ S1)), ¬ C.Adj x y) := by
        intro p hp q hq
        rw [Finset.mem_union] at hp hq
        rcases hp with hp | hp <;> rcases hq with hq | hq
        · exact hA_ind p hp q hq
        · intro hadj
          have : q ∈ I.filter (C.Adj p) := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hq).1, hadj⟩
          rw [(Finset.mem_filter.mp hp).2] at this
          exact (Finset.mem_sdiff.mp hq).2 this
        · intro hadj
          have : p ∈ I.filter (C.Adj q) := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, hadj.symm⟩
          rw [(Finset.mem_filter.mp hq).2] at this
          exact (Finset.mem_sdiff.mp hp).2 this
        · exact hind p (Finset.mem_sdiff.mp hp).1 q (Finset.mem_sdiff.mp hq).1
      obtain ⟨J, hJsub, hJ6⟩ := Finset.exists_subset_card_eq hun_card
      exact hi6 J hJ6 (subset_indep hJsub hun_ind)
    have hrem_Rlo : 0 < (Rlo \ A).card := by
      have hA_sub : A ⊆ Rlo := Finset.filter_subset _ _
      rw [Finset.card_sdiff_of_subset hA_sub]; omega
    obtain ⟨v0, hv0_m⟩ := Finset.card_pos.mp hrem_Rlo
    have hv0 : v0 ∈ Rlo := (Finset.mem_sdiff.mp hv0_m).1
    have hv0_ne : I.filter (C.Adj v0) ≠ S1 := fun h => (Finset.mem_sdiff.mp hv0_m).2 (Finset.mem_filter.mpr ⟨hv0, h⟩)
    let S2 := I.filter (C.Adj v0)
    have hS2_card : S2.card = 2 := hRlo_eq2 v0 hv0
    have hS2_sub : S2 ⊆ I := Finset.filter_subset _ _
    have hS12_disj : Disjoint S1 S2 := by
      rcases hdisj_or_eq u0 hu0 v0 hv0 with h | h
      · exact absurd h.symm hv0_ne
      · exact h
    let B := Rlo.filter (fun z => I.filter (C.Adj z) = S2)
    have hB_le2 : B.card ≤ 2 := by
      by_contra! h3
      have hB_ind : (∀ x ∈ B, ∀ y ∈ B, ¬ C.Adj x y) := by
        obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < S2.card)
        intro p hp q hq
        have hp' : x0 ∈ I.filter (C.Adj p) := (Finset.mem_filter.mp hp).2.symm ▸ hx0
        have hq' : x0 ∈ I.filter (C.Adj q) := (Finset.mem_filter.mp hq).2.symm ▸ hx0
        exact not_adj_of_tf ht (Finset.mem_filter.mp hp').2.symm (Finset.mem_filter.mp hq').2.symm
      have hdisj : Disjoint B (I \ S2) := by
        rw [Finset.disjoint_left]; intro z hzB hzI
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hzB).1).1).2 (Finset.mem_sdiff.mp hzI).1
      have hun_card : 6 ≤ (B ∪ (I \ S2)).card := by
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hS2_sub, hI, hS2_card]; omega
      have hun_ind : (∀ x ∈ (B ∪ (I \ S2)), ∀ y ∈ (B ∪ (I \ S2)), ¬ C.Adj x y) := by
        intro p hp q hq
        rw [Finset.mem_union] at hp hq
        rcases hp with hp | hp <;> rcases hq with hq | hq
        · exact hB_ind p hp q hq
        · intro hadj
          have : q ∈ I.filter (C.Adj p) := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hq).1, hadj⟩
          rw [(Finset.mem_filter.mp hp).2] at this
          exact (Finset.mem_sdiff.mp hq).2 this
        · intro hadj
          have : p ∈ I.filter (C.Adj q) := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, hadj.symm⟩
          rw [(Finset.mem_filter.mp hq).2] at this
          exact (Finset.mem_sdiff.mp hp).2 this
        · exact hind p (Finset.mem_sdiff.mp hp).1 q (Finset.mem_sdiff.mp hq).1
      obtain ⟨J, hJsub, hJ6⟩ := Finset.exists_subset_card_eq hun_card
      exact hi6 J hJ6 (subset_indep hJsub hun_ind)
    -- Every z ∈ Rlo lies in A ∪ B (cannot have a 3rd disjoint 2-set in a 5-element set I!)
    have hRlo_eq_AB : Rlo = A ∪ B := by
      ext z; constructor
      · intro hz
        rw [Finset.mem_union]
        rcases hdisj_or_eq z hz u0 hu0 with h1 | hd1
        · exact Or.inl (Finset.mem_filter.mpr ⟨hz, h1⟩)
        · rcases hdisj_or_eq z hz v0 hv0 with h2 | hd2
          · exact Or.inr (Finset.mem_filter.mpr ⟨hz, h2⟩)
          · exfalso
            have hle : (I.filter (C.Adj z) ∪ (S1 ∪ S2)).card ≤ I.card :=
              Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.union_subset hS1_sub hS2_sub))
            rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd1, hd2⟩),
                Finset.card_union_of_disjoint hS12_disj, hRlo_eq2 z hz, hS1_card, hS2_card, hI] at hle
            omega
      · intro hz; rw [Finset.mem_union] at hz
        rcases hz with hz | hz <;> exact (Finset.mem_filter.mp hz).1
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro z hzA hzB
      have e1 : I.filter (C.Adj z) = S1 := (Finset.mem_filter.mp hzA).2
      have e2 : I.filter (C.Adj z) = S2 := (Finset.mem_filter.mp hzB).2
      exact hv0_ne (e2.symm.trans e1)
    have hRlo_card_AB : Rlo.card = A.card + B.card := by
      rw [hRlo_eq_AB, Finset.card_union_of_disjoint hAB_disj]
    -- Helper: given a 2-element class X with 2-set SX and a witness y with disjoint 2-set SY,
    -- if some w ∈ Rhi is adjacent to y, then I' = X ∪ (I \ SX) has deg_{I'}(w) = 1 -> embeds 7a!
    have hswap : ∀ (X : Finset (Fin 13)) (SX SY : Finset (Fin 13)) (y : Fin 13),
        X ⊆ Rlo → X.card = 2 → SX ⊆ I → SX.card = 2 → SY ⊆ I → SY.card = 2 → Disjoint SX SY →
        (∀ x ∈ X, I.filter (C.Adj x) = SX) →
        y ∈ Rlo → I.filter (C.Adj y) = SY →
        (∃ w ∈ Rhi, C.Adj y w) → (∃ e : Fin 7 ↪ Fin _, ∀ i j : Fin 7, i ≠ j → (8757838336 : ℕ).testBit ((min i j).val * 7 + (max i j).val) = false → ¬ C.Adj (e i) (e j)) := by
      intro X SX SY y hXR hX2 hSX hSX2 hSY hSY2 hSXSY hX_eq hyR hy_eq ⟨w, hwRhi, hyw⟩
      -- Form I' = X ∪ (I \ SX), independent of size 5
      have hX_ind : (∀ x ∈ X, ∀ y ∈ X, ¬ C.Adj x y) := by
        obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < SX.card)
        intro p hp q hq
        have hp' : x0 ∈ I.filter (C.Adj p) := (hX_eq p hp).symm ▸ hx0
        have hq' : x0 ∈ I.filter (C.Adj q) := (hX_eq q hq).symm ▸ hx0
        exact not_adj_of_tf ht (Finset.mem_filter.mp hp').2.symm (Finset.mem_filter.mp hq').2.symm
      have hdisj_XI : Disjoint X (I \ SX) := by
        rw [Finset.disjoint_left]; intro z hzX hzI
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hXR hzX)).1).2 (Finset.mem_sdiff.mp hzI).1
      let I' := X ∪ (I \ SX)
      have hI'_card : I'.card = 5 := by
        rw [Finset.card_union_of_disjoint hdisj_XI, Finset.card_sdiff_of_subset hSX, hX2, hI, hSX2]
      have hI'_ind : (∀ x ∈ I', ∀ y ∈ I', ¬ C.Adj x y) := by
        intro p hp q hq
        rw [Finset.mem_union] at hp hq
        rcases hp with hp | hp <;> rcases hq with hq | hq
        · exact hX_ind p hp q hq
        · intro hadj
          have : q ∈ I.filter (C.Adj p) := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hq).1, hadj⟩
          rw [hX_eq p hp] at this; exact (Finset.mem_sdiff.mp hq).2 this
        · intro hadj
          have : p ∈ I.filter (C.Adj q) := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, hadj.symm⟩
          rw [hX_eq q hq] at this; exact (Finset.mem_sdiff.mp hp).2 this
        · exact hind p (Finset.mem_sdiff.mp hp).1 q (Finset.mem_sdiff.mp hq).1
      -- w ∈ Rhi is adjacent to y (which sees all of SY), so w sees NO vertex of SY!
      have hw_no_SY : Disjoint (I.filter (C.Adj w)) SY := by
        rw [Finset.disjoint_left]; intro z hzw hzSY
        have hyz : C.Adj y z := (Finset.mem_filter.mp (hy_eq.symm ▸ hzSY)).2
        exact not_adj_of_tf ht hyw hyz (Finset.mem_filter.mp hzw).2
      -- Since |N_I(w)| ≥ 3 and N_I(w) ⊆ I \ SY (card 3), we get N_I(w) = I \ SY!
      have hw_sub : I.filter (C.Adj w) ⊆ I \ SY := fun z hz =>
        Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hz).1, Finset.disjoint_left.mp hw_no_SY hz⟩
      have hw_eq : I.filter (C.Adj w) = I \ SY :=
        Finset.eq_of_subset_of_card_le hw_sub (by
          rw [Finset.card_sdiff_of_subset hSY, hI, hSY2]; exact (Finset.mem_filter.mp hwRhi).2)
      -- In particular SX ⊆ I \ SY = N_I(w), so w sees SX and hence misses all of X!
      have hSX_in_w : SX ⊆ I.filter (C.Adj w) := by
        rw [hw_eq]; intro z hz; exact Finset.mem_sdiff.mpr ⟨hSX hz, Finset.disjoint_left.mp hSXSY hz⟩
      have hw_no_X : ∀ x ∈ X, ¬ C.Adj w x := by
        intro x hx hwx
        obtain ⟨s0, hs0⟩ := Finset.card_pos.mp (by omega : 0 < SX.card)
        have hws0 : C.Adj w s0 := (Finset.mem_filter.mp (hSX_in_w hs0)).2
        have hxs0 : C.Adj x s0 := (Finset.mem_filter.mp ((hX_eq x hx).symm ▸ hs0)).2
        exact not_adj_of_tf ht hws0.symm hxs0.symm hwx
      -- Thus I'.filter (C.Adj w) = (I \ SX) \ SY (card 1)!
      have hw_I'_eq : I'.filter (C.Adj w) = (I \ SX) \ SY := by
        ext z; simp only [I', Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨hzX | ⟨hzI, hznSX⟩, hwz⟩
          · exact absurd hwz (hw_no_X z hzX)
          · have : z ∈ I \ SY := hw_eq ▸ Finset.mem_filter.mpr ⟨hzI, hwz⟩
            exact ⟨⟨hzI, hznSX⟩, (Finset.mem_sdiff.mp this).2⟩
        · rintro ⟨⟨hzI, hznSX⟩, hznSY⟩
          have : z ∈ I.filter (C.Adj w) := hw_eq.symm ▸ Finset.mem_sdiff.mpr ⟨hzI, hznSY⟩
          exact ⟨Or.inr ⟨hzI, hznSX⟩, (Finset.mem_filter.mp this).2⟩
      have hw_not_I' : w ∉ I' := by
        intro h; rw [Finset.mem_union] at h
        rcases h with h | h
        · have h1 := (Finset.mem_filter.mp (hXR h)).2
          have h2 := (Finset.mem_filter.mp hwRhi).2; omega
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwRhi).1).2 (Finset.mem_sdiff.mp h).1
      have hw_deg1 : (I'.filter (C.Adj w)).card = 1 := by
        rw [hw_I'_eq, Finset.card_sdiff_of_subset (fun z hz => Finset.mem_sdiff.mpr ⟨hSY hz, Finset.disjoint_right.mp hSXSY hz⟩),
            Finset.card_sdiff_of_subset hSX, hI, hSX2, hSY2]
      exact embed_n7a_of_indep5_deg1 ht hi6 I' hI'_card hI'_ind w hw_not_I' hw_deg1
    -- Now case split on whether |A| = 2 or |B| = 2 (at least one holds since |A| + |B| = |Rlo| ≥ 3)!
    have hAB_ge3 : 3 ≤ A.card + B.card := by omega
    by_cases hA2 : A.card = 2
    · by_cases hv_adj : ∃ w ∈ Rhi, C.Adj v0 w
      · exact hswap A S1 S2 v0 (Finset.filter_subset _ _) hA2 hS1_sub hS1_card hS2_sub hS2_card hS12_disj
          (fun x hx => (Finset.mem_filter.mp hx).2) hv0 rfl hv_adj
      · push Not at hv_adj
        by_cases hB1 : B.card = 1
        · -- Then |Rlo| = 3, |Rhi| = 5, and insert v0 Rhi is indep of size 6!
          have hRhi5 : Rhi.card = 5 := by omega
          have hv0_not_Rhi : v0 ∉ Rhi := fun h => by
            have h1 := (Finset.mem_filter.mp hv0).2
            have h2 := (Finset.mem_filter.mp h).2; omega
          exact False.elim (hi6 (insert v0 Rhi) (by rw [Finset.card_insert_of_notMem hv0_not_Rhi, hRhi5])
            (indep_insert hRhi_ind hv_adj))
        · -- |B| = 2, |Rlo| = 4, |Rhi| = 4!
          have hB2 : B.card = 2 := by omega
          have hRhi4 : Rhi.card = 4 := by omega
          by_cases hu_adj : ∃ x ∈ A, ∃ w ∈ Rhi, C.Adj x w
          · obtain ⟨x, hxA, w, hwRhi, hxw⟩ := hu_adj
            exact hswap B S2 S1 x (Finset.filter_subset _ _) hB2 hS2_sub hS2_card hS1_sub hS1_card hS12_disj.symm
              (fun z hz => (Finset.mem_filter.mp hz).2) (Finset.mem_filter.mp hxA).1 (Finset.mem_filter.mp hxA).2 ⟨w, hwRhi, hxw⟩
          · push Not at hu_adj
            -- A ∪ Rhi is an independent set of size 2 + 4 = 6!
            have hA_ind : (∀ x ∈ A, ∀ y ∈ A, ¬ C.Adj x y) := by
              obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < S1.card)
              intro p hp q hq
              have hp' : x0 ∈ I.filter (C.Adj p) := (Finset.mem_filter.mp hp).2.symm ▸ hx0
              have hq' : x0 ∈ I.filter (C.Adj q) := (Finset.mem_filter.mp hq).2.symm ▸ hx0
              exact not_adj_of_tf ht (Finset.mem_filter.mp hp').2.symm (Finset.mem_filter.mp hq').2.symm
            have hdisj_AR : Disjoint A Rhi := by
              rw [Finset.disjoint_left]; intro z hzA hzR
              have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hzA).1).2
              have h2 := (Finset.mem_filter.mp hzR).2; omega
            exfalso
            refine hi6 (A ∪ Rhi) (by rw [Finset.card_union_of_disjoint hdisj_AR, hA2, hRhi4]) ?_
            intro p hp q hq
            rw [Finset.mem_union] at hp hq
            rcases hp with hp | hp <;> rcases hq with hq | hq
            · exact hA_ind p hp q hq
            · exact hu_adj p hp q hq
            · exact fun h => hu_adj q hq p hp h.symm
            · exact hRhi_ind p hp q hq
    · -- |A| = 1, |B| = 2, |Rlo| = 3, |Rhi| = 5!
      have hB2 : B.card = 2 := by omega
      have hA1 : A.card = 1 := by
        have hu0A : u0 ∈ A := Finset.mem_filter.mpr ⟨hu0, rfl⟩
        have := Finset.card_pos.mpr ⟨u0, hu0A⟩; omega
      have hRhi5 : Rhi.card = 5 := by omega
      by_cases hu_adj : ∃ w ∈ Rhi, C.Adj u0 w
      · exact hswap B S2 S1 u0 (Finset.filter_subset _ _) hB2 hS2_sub hS2_card hS1_sub hS1_card hS12_disj.symm
          (fun z hz => (Finset.mem_filter.mp hz).2) hu0 rfl hu_adj
      · push Not at hu_adj
        have hu0_not_Rhi : u0 ∉ Rhi := fun h => by
          have h1 := (Finset.mem_filter.mp hu0).2
          have h2 := (Finset.mem_filter.mp h).2; omega
        exact False.elim (hi6 (insert u0 Rhi) (by rw [Finset.card_insert_of_notMem hu0_not_Rhi, hRhi5])
          (indep_insert hRhi_ind hu_adj))
  · -- α(C) ≤ 4: use the shared 4-regular C_5 lemma!
    replace hi5 : ∀ I : Finset (Fin 13), I.card = 5 → ¬ (∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y) :=
      fun I hI hind => hi5 ⟨I, hI, hind⟩
    obtain ⟨a, b, u, h0, h1, h2, h3, h4, hab, hnab, hbu, hnau,
      h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
      a01, a12, a23, a34, a40, na02, na03, na13, na14, na24, hHprop⟩ :=
      exists_c5_pair_of_no_indep5 C ht hi5
    -- Helper: given a cyclic rotation (c0, c1, c2, c3, c4) of the C_5 with ¬u~c1, ¬u~c3, ¬u~c4, embed 7a!
    have hrot : ∀ c0 c1 c3 c4 : Fin 13,
        c0 ∈ ({h0, h1, h2, h3, h4} : Finset (Fin 13)) →
        c1 ∈ ({h0, h1, h2, h3, h4} : Finset (Fin 13)) →
        c3 ∈ ({h0, h1, h2, h3, h4} : Finset (Fin 13)) →
        c4 ∈ ({h0, h1, h2, h3, h4} : Finset (Fin 13)) →
        c0 ≠ c1 → c0 ≠ c3 → c0 ≠ c4 → c1 ≠ c3 → c1 ≠ c4 → c3 ≠ c4 →
        ¬ C.Adj c3 c0 → ¬ C.Adj c3 c1 → ¬ C.Adj c4 c1 →
        ¬ C.Adj u c1 → ¬ C.Adj u c3 → ¬ C.Adj u c4 →
        (∃ e : Fin 7 ↪ Fin _, ∀ i j : Fin 7, i ≠ j → (8757838336 : ℕ).testBit ((min i j).val * 7 + (max i j).val) = false → ¬ C.Adj (e i) (e j)) := by
      intro c0 c1 c3 c4 hc0 hc1 hc3 hc4 n01 n03 n04 n13 n14 n34 na30 na31 na41 nu1 nu3 nu4
      obtain ⟨c0a, c0b, c0u, nac0a, nac0b⟩ := hHprop c0 hc0
      obtain ⟨c1a, c1b, c1u, nac1a, nac1b⟩ := hHprop c1 hc1
      obtain ⟨c3a, c3b, c3u, nac3a, nac3b⟩ := hHprop c3 hc3
      obtain ⟨c4a, c4b, c4u, nac4a, nac4b⟩ := hHprop c4 hc4
      have hua : a ≠ u := fun h => hnab (h ▸ hbu.symm)
      -- Map: 0->a, 1->c3, 2->c4, 3->c0, 4->u, 5->b, 6->c1
      exact embed_n7a_of_seven a c3 c4 c0 u b c1
        c3a.symm c4a.symm c0a.symm hua hab c1a.symm
        n34 n03.symm c3u c3b n13.symm
        n04.symm c4u c4b n14.symm
        c0u c0b n01
        hbu.ne.symm c1u.symm c1b.symm
        nac3a nac4a nac0a hnau hnab nac1a
        na30 (fun h => nu3 h.symm) (fun h => nac3b h.symm) na31
        (fun h => nu4 h.symm) (fun h => nac4b h.symm) na41
        (fun h => nac0b h.symm) nu1 nac1b
    -- Any independent subset N_H(u) of the 5-cycle misses {c1, c3, c4} for some cyclic rotation!
    by_cases hu0 : C.Adj u h0
    · have hnu1 : ¬ C.Adj u h1 := not_adj_of_tf ht hu0.symm a01
      have hnu4 : ¬ C.Adj u h4 := not_adj_of_tf ht hu0.symm a40.symm
      by_cases hu2 : C.Adj u h2
      · have hnu3 : ¬ C.Adj u h3 := not_adj_of_tf ht hu2.symm a23
        exact hrot h0 h1 h3 h4 (by simp) (by simp) (by simp) (by simp)
          h01 h03 h04 h13 h14 h34 (fun h => na03 h.symm) (fun h => na13 h.symm) (fun h => na14 h.symm)
          hnu1 hnu3 hnu4
      · -- u misses h1, h2, h4 -> rotate to c0=h3, c1=h4, c2=h0, c3=h1, c4=h2!
        exact hrot h3 h4 h1 h2 (by simp) (by simp) (by simp) (by simp)
          h34 h13.symm h23.symm h14.symm h24.symm h12 na13 na14 na24
          hnu4 hnu1 hu2
    · by_cases hu1 : C.Adj u h1
      · have hnu2 : ¬ C.Adj u h2 := not_adj_of_tf ht hu1.symm a12
        by_cases hu3 : C.Adj u h3
        · have hnu4 : ¬ C.Adj u h4 := not_adj_of_tf ht hu3.symm a34
          -- c0=h1, c1=h2, c2=h3, c3=h4, c4=h0
          exact hrot h1 h2 h4 h0 (by simp) (by simp) (by simp) (by simp)
            h12 h14 h01.symm h24 h02.symm h04.symm (fun h => na14 h.symm) (fun h => na24 h.symm) na02
            hnu2 hnu4 hu0
        · -- u misses h0, h2, h3 -> c0=h4, c1=h0, c2=h1, c3=h2, c4=h3
          exact hrot h4 h0 h2 h3 (by simp) (by simp) (by simp) (by simp)
            h04.symm h24.symm h34.symm h02 h03 h23 na24 (fun h => na02 h.symm) (fun h => na03 h.symm)
            hu0 hnu2 hu3
      · by_cases hu2 : C.Adj u h2
        · have hnu3 : ¬ C.Adj u h3 := not_adj_of_tf ht hu2.symm a23
          -- u misses h0, h1, h3 -> c0=h2, c1=h3, c2=h4, c3=h0, c4=h1
          exact hrot h2 h3 h0 h1 (by simp) (by simp) (by simp) (by simp)
            h23 h02.symm h12.symm h03.symm h13.symm h01 na02 na03 na13
            hnu3 hu0 hu1
        · -- u misses h0, h1, h2 -> c0=h3, c1=h4, c2=h0, c3=h1, c4=h2? Wait: u might see h4!
          -- Check: u misses h0, h1, h2! So c0=h3, c1=h4 fails if u~h4; use c0=h4, c1=h0, c2=h1, c3=h2, c4=h3?
          -- Better: by_cases hu3 : C.Adj u h3!
          by_cases hu3 : C.Adj u h3
          · have hnu4 : ¬ C.Adj u h4 := not_adj_of_tf ht hu3.symm a34
            -- u misses h0, h1, h2, h4 -> c0=h3, c1=h4, c2=h0, c3=h1, c4=h2
            exact hrot h3 h4 h1 h2 (by simp) (by simp) (by simp) (by simp)
              h34 h13.symm h23.symm h14.symm h24.symm h12 na13 na14 na24
              hnu4 hu1 hu2
          · -- u misses h0, h1, h2, h3 -> c0=h4, c1=h0, c2=h1, c3=h2, c4=h3
            exact hrot h4 h0 h2 h3 (by simp) (by simp) (by simp) (by simp)
              h04.symm h24.symm h34.symm h02 h03 h23 na24 (fun h => na02 h.symm) (fun h => na03 h.symm)
              hu0 hu2 hu3

/-- Full proof of `n = 7`, `2n - 1 = 13`, mask `33688088` (`7b`). -/
private lemma case_n7b (C : SimpleGraph (Fin 13)) (ht : C.CliqueFree 3) :
    (∃ e : Fin 7 ↪ Fin _, ∀ i j : Fin 7, i ≠ j → (33688088 : ℕ).testBit ((min i j).val * 7 + (max i j).val) = false → ¬ C.Adj (e i) (e j)) := by
  classical
  have ha_deg : (7 - 1) / 2 ≤ (Finset.univ.filter (fun j : Fin 7 =>
      j ≠ (4 : Fin 7) ∧ (33688088 : ℕ).testBit ((min (4 : Fin 7) j).val * 7 + (max (4 : Fin 7) j).val) = true)).card := by
    decide
  by_cases hi6 : ∃ I : Finset (Fin 13), I.card = 6 ∧ (∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y)
  · obtain ⟨I, hI, hind⟩ := hi6
    exact embed_of_indep_pred (by omega) 33688088 ht (4 : Fin 7) ha_deg I hI hind
  replace hi6 : ∀ I : Finset (Fin 13), I.card = 6 → ¬ (∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y) :=
    fun I hI hind => hi6 ⟨I, hI, hind⟩
  by_cases hi5 : ∃ I : Finset (Fin 13), I.card = 5 ∧ (∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y)
  · obtain ⟨I, hI, hind⟩ := hi5
    let R := Finset.univ \ I
    have hRcard : R.card = 8 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hI]
    let Rhi := R.filter (fun z => 3 ≤ (I.filter (C.Adj z)).card)
    have hRhi_ind : (∀ x ∈ Rhi, ∀ y ∈ Rhi, ¬ C.Adj x y) := indep_of_large_deg_into ht (I := I)
      (fun z hz => by have := (Finset.mem_filter.mp hz).2; omega)
    have hRhi_le5 : Rhi.card ≤ 5 := by
      by_contra! h6
      obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq h6
      exact hi6 J hJcard (subset_indep hJsub hRhi_ind)
    let Rlo := R.filter (fun z => (I.filter (C.Adj z)).card ≤ 2)
    have hRlo_ge3 : 3 ≤ Rlo.card := by
      have h := Finset.card_filter_add_card_filter_not (s := R) (p := fun z => 3 ≤ (I.filter (C.Adj z)).card)
      have h2 : R.filter (fun z => ¬ 3 ≤ (I.filter (C.Adj z)).card) = Rlo := by
        ext z; simp [Rlo]; omega
      rw [h2, hRcard] at h
      change Rhi.card + Rlo.card = 8 at h
      omega
    have hR_ge1 : ∀ w ∈ R, 1 ≤ (I.filter (C.Adj w)).card := by
      intro w hw; by_contra! h0
      have hzero : (I.filter (C.Adj w)).card = 0 := by omega
      have hwI : w ∉ I := (Finset.mem_sdiff.mp hw).2
      exact hi6 (insert w I) (by rw [Finset.card_insert_of_notMem hwI, hI])
        (indep_insert hind fun x hx hadj => by
          have : x ∈ I.filter (C.Adj w) := Finset.mem_filter.mpr ⟨hx, hadj⟩
          rw [Finset.card_eq_zero.mp hzero] at this; exact Finset.notMem_empty _ this)
    by_cases hdeg1 : ∃ w ∈ Rlo, (I.filter (C.Adj w)).card = 1
    · obtain ⟨w, hwRlo, hdw⟩ := hdeg1
      have hwI : w ∉ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwRlo).1).2
      have hrem_pos : 0 < (Rlo.erase w).card := by rw [Finset.card_erase_of_mem hwRlo]; omega
      obtain ⟨v, hv_m⟩ := Finset.card_pos.mp hrem_pos
      have hvw : v ≠ w := (Finset.mem_erase.mp hv_m).1
      have hvRlo : v ∈ Rlo := Finset.mem_of_mem_erase hv_m
      have hvI : v ∉ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvRlo).1).2
      have hdv : (I.filter (C.Adj v)).card ≤ 2 := (Finset.mem_filter.mp hvRlo).2
      obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hdw
      have ha_m : a ∈ I.filter (C.Adj w) := ha_eq ▸ by simp
      have haI : a ∈ I := (Finset.mem_filter.mp ha_m).1
      have hwa : C.Adj w a := (Finset.mem_filter.mp ha_m).2
      have hnw : ∀ x ∈ I, x ≠ a → ¬ C.Adj w x := fun x hx hxa hadj => by
        have : x ∈ I.filter (C.Adj w) := Finset.mem_filter.mpr ⟨hx, hadj⟩
        rw [ha_eq] at this; exact hxa (Finset.mem_singleton.mp this)
      let Nv' := (I.erase a).filter (C.Adj v)
      have hNv'_sub : Nv' ⊆ I.erase a := Finset.filter_subset _ _
      have hNv'_le2 : Nv'.card ≤ 2 :=
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))).trans hdv
      have hIa_card : (I.erase a).card = 4 := by rw [Finset.card_erase_of_mem haI, hI]
      have hpad : ∃ B ⊆ I.erase a, B.card = 2 ∧ Nv' ⊆ B := by
        have hrem : 2 - Nv'.card ≤ ((I.erase a) \ Nv').card := by
          rw [Finset.card_sdiff_of_subset hNv'_sub, hIa_card]; omega
        obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrem
        have hdisj : Disjoint Nv' T := Finset.disjoint_sdiff.mono_right hTsub
        refine ⟨Nv' ∪ T, Finset.union_subset hNv'_sub (hTsub.trans Finset.sdiff_subset), ?_, Finset.subset_union_left⟩
        rw [Finset.card_union_of_disjoint hdisj, hTcard]; omega
      obtain ⟨B, hBsub, hB2, hNv'B⟩ := hpad
      obtain ⟨b, c, hbc, rfl⟩ := Finset.card_eq_two.mp hB2
      have hb_m : b ∈ I.erase a := hBsub (by simp)
      have hc_m : c ∈ I.erase a := hBsub (by simp)
      have hba : b ≠ a := (Finset.mem_erase.mp hb_m).1
      have hbI : b ∈ I := Finset.mem_of_mem_erase hb_m
      have hca : c ≠ a := (Finset.mem_erase.mp hc_m).1
      have hcI : c ∈ I := Finset.mem_of_mem_erase hc_m
      have hrem2 : (((I.erase a).erase b).erase c).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbc.symm, hc_m⟩),
            Finset.card_erase_of_mem hb_m, hIa_card]
      obtain ⟨d, e, hde, hde_eq⟩ := Finset.card_eq_two.mp hrem2
      have hd_m : d ∈ ((I.erase a).erase b).erase c := hde_eq ▸ by simp
      have he_m : e ∈ ((I.erase a).erase b).erase c := hde_eq ▸ by simp
      have hdc : d ≠ c := (Finset.mem_erase.mp hd_m).1
      have hdb : d ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hd_m).2).1
      have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd_m).2).2).1
      have hdI : d ∈ I := Finset.mem_of_mem_erase (Finset.mem_erase.mp (Finset.mem_erase.mp hd_m).2).2
      have hec : e ≠ c := (Finset.mem_erase.mp he_m).1
      have heb : e ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp he_m).2).1
      have hea : e ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp he_m).2).2).1
      have heI : e ∈ I := Finset.mem_of_mem_erase (Finset.mem_erase.mp (Finset.mem_erase.mp he_m).2).2
      have hnvd : ¬ C.Adj v d := fun hadj => by
        have : d ∈ ({b, c} : Finset (Fin 13)) := hNv'B (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hda, hdI⟩, hadj⟩)
        simp [hdb, hdc] at this
      have hnve : ¬ C.Adj v e := fun hadj => by
        have : e ∈ ({b, c} : Finset (Fin 13)) := hNv'B (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hea, heI⟩, hadj⟩)
        simp [heb, hec] at this
      have hna : ∀ x ∈ I, x ≠ w := fun x hx h => hwI (h ▸ hx)
      have hnv_ne : ∀ x ∈ I, x ≠ v := fun x hx h => hvI (h ▸ hx)
      -- Notice: if w~v, ¬v~a so edges ⊆ {(w,v),(w,a),(v,b),(v,c)};
      -- if ¬w~v and ¬v~a, edges ⊆ {(w,a),(v,b),(v,c)} (SAME map works!).
      -- Only if ¬w~v and v~a, edges ⊆ {(w,a),(v,a),(v,b)} or {(w,a),(v,a),(v,c)}!
      by_cases hva : C.Adj v a
      · have hnuv : ¬ C.Adj w v := not_adj_of_tf ht hwa.symm hva.symm
        have hNv'_le1 : Nv'.card ≤ 1 := by
          have ha_in : a ∈ I.filter (C.Adj v) := Finset.mem_filter.mpr ⟨haI, hva⟩
          have hsub : Nv' ⊆ (I.filter (C.Adj v)).erase a := fun z hz =>
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hz).1).1,
              Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩⟩
          have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem ha_in] at this; omega
        have hnot_both : ¬ C.Adj v b ∨ ¬ C.Adj v c := by
          by_contra! h
          have hsub : ({b, c} : Finset (Fin 13)) ⊆ Nv' := by
            intro z hz; simp at hz; rcases hz with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hb_m, h.1⟩
            · exact Finset.mem_filter.mpr ⟨hc_m, h.2⟩
          have := Finset.card_le_card hsub
          rw [Finset.card_pair hbc] at this; omega
        rcases hnot_both with hnvb | hnvc
        · -- Edges ⊆ {(w,a),(v,a),(v,c)}. Map in 7b: 0->w, 3->a, 4->v, 1->c, 2->b, 5->d, 6->e
          exact embed_n7b_of_seven w c b a v d e
            (hna c hcI).symm (hna b hbI).symm (hna a haI).symm hvw.symm (hna d hdI).symm (hna e heI).symm
            hbc.symm hca (hnv_ne c hcI) hdc.symm hec.symm
            hba (hnv_ne b hbI) hdb.symm heb.symm
            (hnv_ne a haI) hda.symm hea.symm
            (hnv_ne d hdI).symm (hnv_ne e heI).symm hde
            (hnw c hcI hca) (hnw b hbI hba) (hnw d hdI hda) (hnw e heI hea)
            (hind c hcI a haI) (hind c hcI d hdI) (hind c hcI e heI)
            (fun h => hnvb h.symm) (hind b hbI d hdI) (hind b hbI e heI)
            (hind a haI d hdI) (hind a haI e heI)
            hnvd hnve (hind d hdI e heI)
        · -- Edges ⊆ {(w,a),(v,a),(v,b)}. Map in 7b: 0->w, 3->a, 4->v, 1->b, 2->c, 5->d, 6->e
          exact embed_n7b_of_seven w b c a v d e
            (hna b hbI).symm (hna c hcI).symm (hna a haI).symm hvw.symm (hna d hdI).symm (hna e heI).symm
            hbc hba (hnv_ne b hbI) hdb.symm heb.symm
            hca (hnv_ne c hcI) hdc.symm hec.symm
            (hnv_ne a haI) hda.symm hea.symm
            (hnv_ne d hdI).symm (hnv_ne e heI).symm hde
            (hnw b hbI hba) (hnw c hcI hca) (hnw d hdI hda) (hnw e heI hea)
            (hind b hbI a haI) (hind b hbI d hdI) (hind b hbI e heI)
            (fun h => hnvc h.symm) (hind c hcI d hdI) (hind c hcI e heI)
            (hind a haI d hdI) (hind a haI e heI)
            hnvd hnve (hind d hdI e heI)
      · -- ¬ C.Adj v a: edges ⊆ {(w,v),(w,a),(v,b),(v,c)}.
        -- Map in 7b: 0->b, 1->w, 2->a, 3->c, 4->v, 5->d, 6->e
        exact embed_n7b_of_seven b w a c v d e
          (hna b hbI) hba hbc (hnv_ne b hbI) hdb.symm heb.symm
          (hna a haI).symm (hna c hcI).symm hvw.symm (hna d hdI).symm (hna e heI).symm
          hca.symm (hnv_ne a haI) hda.symm hea.symm
          (hnv_ne c hcI) hdc.symm hec.symm
          (hnv_ne d hdI).symm (hnv_ne e heI).symm hde
          (fun h => hnw b hbI hba h.symm) (hind b hbI a haI) (hind b hbI d hdI) (hind b hbI e heI)
          (hnw c hcI hca) (hnw d hdI hda) (hnw e heI hea)
          (fun h => hva h.symm) (hind a haI d hdI) (hind a haI e heI)
          (hind c hcI d hdI) (hind c hcI e heI)
          hnvd hnve (hind d hdI e heI)
    · -- All vertices in Rlo have deg_I = 2. Pick 3 of them; by pigeonhole (2+2+2 > 5), two share a neighbor!
      push Not at hdeg1
      have hRlo_eq2 : ∀ w ∈ Rlo, (I.filter (C.Adj w)).card = 2 := fun w hw => by
        have h1 := hR_ge1 w (Finset.mem_filter.mp hw).1
        have h2 := (Finset.mem_filter.mp hw).2
        have h3 := hdeg1 w hw; omega
      obtain ⟨T, hTsub, hT3⟩ := Finset.exists_subset_card_eq hRlo_ge3
      have hpair : ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ (I.filter (C.Adj u) ∩ I.filter (C.Adj v)).Nonempty := by
        by_contra! hall
        have hsum_card : (T.biUnion (fun w => I.filter (C.Adj w))).card = ∑ w ∈ T, (I.filter (C.Adj w)).card := by
          apply Finset.card_biUnion
          intro x hx y hy hxy
          exact Finset.disjoint_iff_inter_eq_empty.mpr (hall x hx y hy hxy)
        have hle : (T.biUnion (fun w => I.filter (C.Adj w))).card ≤ I.card :=
          Finset.card_le_card (Finset.biUnion_subset.mpr fun w _ => Finset.filter_subset _ _)
        have hsum_eq : ∑ w ∈ T, (I.filter (C.Adj w)).card = 6 := by
          rw [Finset.sum_congr rfl fun w hw => hRlo_eq2 w (hTsub hw), Finset.sum_const, hT3]; rfl
        omega
      obtain ⟨u, huT, v, hvT, huv, a, ha_m⟩ := hpair
      have huRlo : u ∈ Rlo := hTsub huT
      have hvRlo : v ∈ Rlo := hTsub hvT
      have huI : u ∉ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp huRlo).1).2
      have hvI : v ∉ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvRlo).1).2
      have haI : a ∈ I := (Finset.mem_filter.mp (Finset.mem_inter.mp ha_m).1).1
      have hua : C.Adj u a := (Finset.mem_filter.mp (Finset.mem_inter.mp ha_m).1).2
      have hva : C.Adj v a := (Finset.mem_filter.mp (Finset.mem_inter.mp ha_m).2).2
      have hnuv : ¬ C.Adj u v := not_adj_of_tf ht hua.symm hva.symm
      have hu_rem : ((I.filter (C.Adj u)).erase a).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_inter.mp ha_m).1, hRlo_eq2 u huRlo]
      obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hu_rem
      have hb_m : b ∈ (I.filter (C.Adj u)).erase a := hb_eq ▸ by simp
      have hba : b ≠ a := (Finset.mem_erase.mp hb_m).1
      have hbI : b ∈ I := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb_m)).1
      have hv_rem : ((I.filter (C.Adj v)).erase a).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_inter.mp ha_m).2, hRlo_eq2 v hvRlo]
      obtain ⟨b', hb'_eq⟩ := Finset.card_eq_one.mp hv_rem
      have hb'_m : b' ∈ (I.filter (C.Adj v)).erase a := hb'_eq ▸ by simp
      have hb'a : b' ≠ a := (Finset.mem_erase.mp hb'_m).1
      have hb'I : b' ∈ I := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb'_m)).1
      have hnu : ∀ x ∈ I, x ≠ a → x ≠ b → ¬ C.Adj u x := fun x hx hxa hxb hadj => by
        have : x ∈ (I.filter (C.Adj u)).erase a := Finset.mem_erase.mpr ⟨hxa, Finset.mem_filter.mpr ⟨hx, hadj⟩⟩
        rw [hb_eq] at this; exact hxb (Finset.mem_singleton.mp this)
      have hnv : ∀ x ∈ I, x ≠ a → x ≠ b' → ¬ C.Adj v x := fun x hx hxa hxb' hadj => by
        have : x ∈ (I.filter (C.Adj v)).erase a := Finset.mem_erase.mpr ⟨hxa, Finset.mem_filter.mpr ⟨hx, hadj⟩⟩
        rw [hb'_eq] at this; exact hxb' (Finset.mem_singleton.mp this)
      -- Pick c ∈ (I.erase a).erase b such that b' ∈ {b, c}
      have hex_c : ∃ c ∈ (I.erase a).erase b, b' = b ∨ b' = c := by
        by_cases hbb' : b' = b
        · have hpos : 0 < ((I.erase a).erase b).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba, hbI⟩), Finset.card_erase_of_mem haI, hI]; omega
          obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
          exact ⟨c, hc, Or.inl hbb'⟩
        · exact ⟨b', Finset.mem_erase.mpr ⟨hbb', Finset.mem_erase.mpr ⟨hb'a, hb'I⟩⟩, Or.inr rfl⟩
      obtain ⟨c, hc_m, hb'_in⟩ := hex_c
      have hcb : c ≠ b := (Finset.mem_erase.mp hc_m).1
      have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_m).2).1
      have hcI : c ∈ I := Finset.mem_of_mem_erase (Finset.mem_erase.mp hc_m).2
      have hrem2 : (((I.erase a).erase b).erase c).card = 2 := by
        rw [Finset.card_erase_of_mem hc_m,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba, hbI⟩), Finset.card_erase_of_mem haI, hI]
      obtain ⟨d, e, hde, hde_eq⟩ := Finset.card_eq_two.mp hrem2
      have hd_m : d ∈ ((I.erase a).erase b).erase c := hde_eq ▸ by simp
      have he_m : e ∈ ((I.erase a).erase b).erase c := hde_eq ▸ by simp
      have hdc : d ≠ c := (Finset.mem_erase.mp hd_m).1
      have hdb : d ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hd_m).2).1
      have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd_m).2).2).1
      have hdI : d ∈ I := Finset.mem_of_mem_erase (Finset.mem_erase.mp (Finset.mem_erase.mp hd_m).2).2
      have hec : e ≠ c := (Finset.mem_erase.mp he_m).1
      have heb : e ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp he_m).2).1
      have hea : e ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp he_m).2).2).1
      have heI : e ∈ I := Finset.mem_of_mem_erase (Finset.mem_erase.mp (Finset.mem_erase.mp he_m).2).2
      have hnvd : ¬ C.Adj v d := hnv d hdI hda (by rcases hb'_in with rfl | rfl <;> assumption)
      have hnve : ¬ C.Adj v e := hnv e heI hea (by rcases hb'_in with rfl | rfl <;> assumption)
      -- Notice in 7b, pair (1, 3) has adj=0, N(1)={2, 4}, N(3)={0, 2, 4}!
      -- Map: 0->c, 1->u, 2->b, 3->v, 4->a, 5->d, 6->e!
      -- Check: u (1) only sees {b (2), a (4)}, v (3) only sees {a (4), b (2), c (0)}! BOTH b'=b and b'=c work at once!
      exact embed_n7b_of_seven c u b v a d e
        (fun h => huI (h ▸ hcI)) hcb (fun h => hvI (h ▸ hcI)) hca hdc.symm hec.symm
        (fun h => huI (h.symm ▸ hbI)) huv (fun h => huI (h.symm ▸ haI)) (fun h => huI (h.symm ▸ hdI)) (fun h => huI (h.symm ▸ heI))
        (fun h => hvI (h ▸ hbI)) hba hdb.symm heb.symm
        (fun h => hvI (h.symm ▸ haI)) (fun h => hvI (h.symm ▸ hdI)) (fun h => hvI (h.symm ▸ heI))
        hda.symm hea.symm hde
        (fun h => hnu c hcI hca hcb h.symm) (hind c hcI b hbI) (hind c hcI d hdI) (hind c hcI e heI)
        hnuv (hnu d hdI hda hdb) (hnu e heI hea heb)
        (hind b hbI a haI) (hind b hbI d hdI) (hind b hbI e heI)
        hnvd hnve (hind a haI d hdI) (hind a haI e heI) (hind d hdI e heI)
  · -- α(C) ≤ 4: 5-cycle + {a, b} maps directly into 7b (0-3-2-1-4-0 + isolated 5, 6)!
    replace hi5 : ∀ I : Finset (Fin 13), I.card = 5 → ¬ (∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y) :=
      fun I hI hind => hi5 ⟨I, hI, hind⟩
    obtain ⟨a, b, _u, h0, h1, h2, h3, h4, hab, hnab, _hbu, _hnau,
      h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
      _a01, _a12, _a23, _a34, _a40, na02, na03, na13, na14, na24, hHprop⟩ :=
      exists_c5_pair_of_no_indep5 C ht hi5
    obtain ⟨h0a, h0b, _, nah0a, nah0b⟩ := hHprop h0 (by simp)
    obtain ⟨h1a, h1b, _, nah1a, nah1b⟩ := hHprop h1 (by simp)
    obtain ⟨h2a, h2b, _, nah2a, nah2b⟩ := hHprop h2 (by simp)
    obtain ⟨h3a, h3b, _, nah3a, nah3b⟩ := hHprop h3 (by simp)
    obtain ⟨h4a, h4b, _, nah4a, nah4b⟩ := hHprop h4 (by simp)
    -- Map: 0->h0, 1->h3, 2->h2, 3->h1, 4->h4, 5->a, 6->b
    exact embed_n7b_of_seven h0 h3 h2 h1 h4 a b
      h03 h02 h01 h04 h0a h0b
      h23.symm h13.symm h34 h3a h3b
      h12.symm h24 h2a h2b
      h14 h1a h1b
      h4a h4b hab
      na03 na02 (fun h => nah0a h.symm) (fun h => nah0b h.symm)
      (fun h => na13 h.symm) (fun h => nah3a h.symm) (fun h => nah3b h.symm)
      na24 (fun h => nah2a h.symm) (fun h => nah2b h.symm)
      (fun h => nah1a h.symm) (fun h => nah1b h.symm)
      (fun h => nah4a h.symm) (fun h => nah4b h.symm) hnab

/-- Remaining dense templates for `n = 8` (`2n - 1 = 15`). -/
def H1 : Prop := ∀ m ∈ ([36169948434793600, 70781333153792] : List ℕ),
  ∀ C : SimpleGraph (Fin 15), C.CliqueFree 3 →
    ∃ e : Fin 8 ↪ Fin 15,
      ∀ i j, i ≠ j → m.testBit ((min i j).val * 8 + (max i j).val) = false → ¬ C.Adj (e i) (e j)

/-- Remaining dense template for `n = 9` (`2n - 1 = 17`). -/
def H2 : Prop := ∀ C : SimpleGraph (Fin 17), C.CliqueFree 3 →
  ∃ e : Fin 9 ↪ Fin 17,
    ∀ i j, i ≠ j → (2251801971660822 : ℕ).testBit ((min i j).val * 9 + (max i j).val) = false → ¬ C.Adj (e i) (e j)

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 k
  dsimp only
  intro m hm C ht
  fin_cases k
  · have hm' : m = 541065248 := by simpa using hm
    subst hm'
    exact case_n6 C ht
  · have hm' : m = 8757838336 ∨ m = 33688088 := by simpa using hm
    rcases hm' with rfl | rfl
    · exact case_n7a C ht
    · exact case_n7b C ht
  · exact h1 m hm C ht
  · have hm' : m = 2251801971660822 := by simpa using hm
    subst hm'
    exact h2 C ht

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R1_H1_R1
