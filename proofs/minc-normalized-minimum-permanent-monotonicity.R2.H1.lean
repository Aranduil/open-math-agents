import OMAReductions.R_minc_normalized_minimum_permanent_monotonicity_R2

-- Step minc-normalized-minimum-permanent-monotonicity.R2.H1: hypothesis H1 of reduction minc-normalized-minimum-permanent-monotonicity.R2
-- Credit: @PythonProgrammer77

namespace OMA.MincR2H1

open Finset Real MeasureTheory Filter Topology Polynomial
open OMA.S_minc_normalized_minimum_permanent_monotonicity

/-! ### Section 1: Polymorphic weighted matching polynomial and uniform tree bounds -/

private def pairsOn {α : Type*} [DecidableEq α] (V : Finset α) : Finset (Sym2 α) :=
  V.offDiag.image (fun p => s(p.1, p.2))

private lemma mem_pairsOn {α : Type*} [DecidableEq α] {V : Finset α} {e : Sym2 α} :
    e ∈ pairsOn V ↔ ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ V := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [pairsOn, mem_image, mem_offDiag, Sym2.eq_iff, Sym2.mk_isDiag_iff,
      Sym2.mem_iff]
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
      · exact ⟨hxy, fun z hz => hz.elim (fun h => h ▸ hx) (fun h => h ▸ hy)⟩
      · exact ⟨Ne.symm hxy, fun z hz => hz.elim (fun h => h ▸ hy) (fun h => h ▸ hx)⟩
    · rintro ⟨hab, hmem⟩
      exact ⟨(a, b), ⟨hmem a (Or.inl rfl), hmem b (Or.inr rfl), hab⟩, Or.inl ⟨rfl, rfl⟩⟩

private def IsMatching {α : Type*} (E : Finset (Sym2 α)) : Prop :=
  ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → ∀ x, x ∈ e₁ → x ∉ e₂

private noncomputable def matchings {α : Type*} [DecidableEq α] (V : Finset α) :
    Finset (Finset (Sym2 α)) := by
  classical
  exact (pairsOn V).powerset.filter IsMatching

private lemma mem_matchings {α : Type*} [DecidableEq α] {V : Finset α} {E : Finset (Sym2 α)} :
    E ∈ matchings V ↔ (∀ e ∈ E, ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ V) ∧ IsMatching E := by
  classical
  simp only [matchings, mem_filter, mem_powerset, subset_iff, mem_pairsOn]

private lemma empty_mem_matchings {α : Type*} [DecidableEq α] (V : Finset α) :
    (∅ : Finset (Sym2 α)) ∈ matchings V := by
  rw [mem_matchings]
  exact ⟨fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _)⟩

private lemma matchings_empty {α : Type*} [DecidableEq α] :
    matchings (∅ : Finset α) = {∅} := by
  ext E
  rw [mem_matchings, mem_singleton]
  constructor
  · rintro ⟨h1, _⟩
    rw [eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.ind with
    | _ a b => exact notMem_empty a ((h1 _ he).2 a (by simp))
  · rintro rfl
    exact ⟨fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _)⟩

private lemma covered_card_eq {α : Type*} [DecidableEq α] {V : Finset α} {E : Finset (Sym2 α)}
    (hE : E ∈ matchings V) :
    (by classical exact (V.filter (fun x => ∃ e ∈ E, x ∈ e)).card) = 2 * E.card := by
  classical
  rw [mem_matchings] at hE
  obtain ⟨hV, hM⟩ := hE
  induction E using Finset.induction_on with
  | empty => simp
  | @insert e E' he ih =>
    have hV' : ∀ e' ∈ E', ¬ e'.IsDiag ∧ ∀ x ∈ e', x ∈ V :=
      fun e' he' => hV e' (mem_insert_of_mem he')
    have hM' : IsMatching E' :=
      fun e₁ h₁ e₂ h₂ hne x hx => hM e₁ (mem_insert_of_mem h₁) e₂ (mem_insert_of_mem h₂) hne x hx
    have ih' := ih hV' hM'
    obtain ⟨he_nd, he_V⟩ := hV e (mem_insert_self e E')
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using he_nd
      have haV : a ∈ V := he_V a (by simp)
      have hbV : b ∈ V := he_V b (by simp)
      have hdisj_a : ¬ ∃ e' ∈ E', a ∈ e' := by
        rintro ⟨e', he', ha'⟩
        exact hM s(a, b) (mem_insert_self _ _) e' (mem_insert_of_mem he')
          (fun h => he (h ▸ he')) a (by simp) ha'
      have hdisj_b : ¬ ∃ e' ∈ E', b ∈ e' := by
        rintro ⟨e', he', hb'⟩
        exact hM s(a, b) (mem_insert_self _ _) e' (mem_insert_of_mem he')
          (fun h => he (h ▸ he')) b (by simp) hb'
      have hset : V.filter (fun x => ∃ e' ∈ insert s(a, b) E', x ∈ e') =
          insert a (insert b (V.filter (fun x => ∃ e' ∈ E', x ∈ e'))) := by
        ext x
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨hxV, ⟨e', rfl | he', hxe⟩⟩
          · rcases Sym2.mem_iff.mp hxe with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨hxV, e', he', hxe⟩)
        · rintro (hxa | hxb | ⟨hxV, e', he', hxe⟩)
          · subst hxa; exact ⟨haV, s(x, b), Or.inl rfl, by simp⟩
          · subst hxb; exact ⟨hbV, s(a, x), Or.inl rfl, by simp⟩
          · exact ⟨hxV, e', Or.inr he', hxe⟩
      rw [hset, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem he, ih']
      · ring
      · simp [hdisj_b]
      · simp [hab, hdisj_a]

private lemma two_mul_card_le {α : Type*} [DecidableEq α] {V : Finset α} {E : Finset (Sym2 α)}
    (hE : E ∈ matchings V) : 2 * E.card ≤ V.card := by
  classical
  rw [← covered_card_eq hE]
  exact card_filter_le V _

private noncomputable def mu {α R : Type*} [DecidableEq α] [CommRing R]
    (V : Finset α) (w : Sym2 α → R) (z : R) : R :=
  ∑ E ∈ matchings V, (-1 : R) ^ E.card * (∏ e ∈ E, w e) * z ^ (V.card - 2 * E.card)

private lemma mu_empty {α R : Type*} [DecidableEq α] [CommRing R] (w : Sym2 α → R) (z : R) :
    mu (∅ : Finset α) w z = 1 := by
  simp [mu, matchings_empty]

private lemma matchings_filter_not_mem_vertex {α : Type*} [DecidableEq α] {V : Finset α} {u : α} :
    (by classical exact (matchings V).filter (fun E => ∀ e ∈ E, u ∉ e)) =
      matchings (V.erase u) := by
  classical
  ext E
  simp only [mem_filter, mem_matchings, mem_erase]
  constructor
  · rintro ⟨⟨hV, hM⟩, hu⟩
    refine ⟨fun e he => ⟨(hV e he).1, fun x hx => ⟨?_, (hV e he).2 x hx⟩⟩, hM⟩
    rintro rfl; exact hu e he hx
  · rintro ⟨hV, hM⟩
    exact ⟨⟨fun e he => ⟨(hV e he).1, fun x hx => ((hV e he).2 x hx).2⟩, hM⟩,
      fun e he hu => ((hV e he).2 u hu).1 rfl⟩

private lemma insert_mem_matchings_iff {α : Type*} [DecidableEq α] {V : Finset α}
    {u v : α} (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v) {E' : Finset (Sym2 α)}
    (hE' : E' ∈ matchings ((V.erase u).erase v)) :
    insert s(u, v) E' ∈ matchings V ∧ s(u, v) ∉ E' := by
  rw [mem_matchings] at hE' ⊢
  obtain ⟨hV', hM'⟩ := hE'
  have hnot_u : ∀ e ∈ E', u ∉ e := by
    intro e he hu'; have := (hV' e he).2 u hu'; simp at this
  have hnot_v : ∀ e ∈ E', v ∉ e := by
    intro e he hv'; have := (hV' e he).2 v hv'; simp at this
  have hnot_in : s(u, v) ∉ E' := fun h => hnot_u s(u, v) h (by simp)
  refine ⟨⟨?_, ?_⟩, hnot_in⟩
  · intro e he
    rcases mem_insert.mp he with rfl | he'
    · refine ⟨by simpa [Sym2.mk_isDiag_iff] using huv, fun x hx => ?_⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
    · exact ⟨(hV' e he').1, fun x hx => mem_of_mem_erase (mem_of_mem_erase ((hV' e he').2 x hx))⟩
  · intro e₁ h₁ e₂ h₂ hne x hx₁ hx₂
    rcases mem_insert.mp h₁ with rfl | h₁' <;> rcases mem_insert.mp h₂ with rfl | h₂'
    · exact hne rfl
    · rcases Sym2.mem_iff.mp hx₁ with rfl | rfl
      · exact hnot_u e₂ h₂' hx₂
      · exact hnot_v e₂ h₂' hx₂
    · rcases Sym2.mem_iff.mp hx₂ with rfl | rfl
      · exact hnot_u e₁ h₁' hx₁
      · exact hnot_v e₁ h₁' hx₁
    · exact hM' e₁ h₁' e₂ h₂' hne x hx₁ hx₂

private lemma matchings_filter_mem_edge {α : Type*} [DecidableEq α] {V : Finset α}
    {u v : α} (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v) :
    (by classical exact (matchings V).filter (fun E => s(u, v) ∈ E)) =
      (matchings ((V.erase u).erase v)).image (insert s(u, v)) := by
  classical
  ext E
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨hE, huvE⟩
    refine ⟨E.erase s(u, v), ?_, insert_erase huvE⟩
    rw [mem_matchings] at hE ⊢
    obtain ⟨hV, hM⟩ := hE
    refine ⟨fun e he => ⟨(hV e (mem_of_mem_erase he)).1, fun x hx => ?_⟩,
      fun e₁ h₁ e₂ h₂ hne x hx₁ =>
        hM e₁ (mem_of_mem_erase h₁) e₂ (mem_of_mem_erase h₂) hne x hx₁⟩
    have hne : e ≠ s(u, v) := ne_of_mem_erase he
    have hxu : x ≠ u := fun h => hM s(u, v) huvE e (mem_of_mem_erase he) hne.symm x
      (by simp [h]) hx
    have hxv : x ≠ v := fun h => hM s(u, v) huvE e (mem_of_mem_erase he) hne.symm x
      (by simp [h]) hx
    exact mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxu, (hV e (mem_of_mem_erase he)).2 x hx⟩⟩
  · rintro ⟨E', hE', rfl⟩
    exact ⟨(insert_mem_matchings_iff hu hv huv hE').1, mem_insert_self _ _⟩

private lemma mu_eq_vertex_del {α R : Type*} [DecidableEq α] [CommRing R]
    {V : Finset α} (w : Sym2 α → R) (z : R) {u : α} (hu : u ∈ V) :
    mu V w z = z * mu (V.erase u) w z -
      ∑ v ∈ V.erase u, w s(u, v) * mu ((V.erase u).erase v) w z := by
  classical
  unfold mu
  rw [← Finset.sum_filter_add_sum_filter_not (matchings V) (fun E => ∀ e ∈ E, u ∉ e)]
  have h1 : ∑ E ∈ (matchings V).filter (fun E => ∀ e ∈ E, u ∉ e),
      (-1 : R) ^ E.card * (∏ e ∈ E, w e) * z ^ (V.card - 2 * E.card) =
      z * ∑ E ∈ matchings (V.erase u),
        (-1 : R) ^ E.card * (∏ e ∈ E, w e) * z ^ ((V.erase u).card - 2 * E.card) := by
    rw [matchings_filter_not_mem_vertex, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun E hE => ?_)
    have hle : 2 * E.card ≤ (V.erase u).card := two_mul_card_le hE
    have hcard : V.card = (V.erase u).card + 1 := (card_erase_add_one hu).symm
    have hexp : V.card - 2 * E.card = ((V.erase u).card - 2 * E.card) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  have hfilt : (matchings V).filter (fun E => ¬ ∀ e ∈ E, u ∉ e) =
      (V.erase u).biUnion (fun v => (matchings ((V.erase u).erase v)).image (insert s(u, v))) := by
    ext E
    simp only [mem_filter, not_forall, not_not, mem_biUnion, mem_erase]
    constructor
    · rintro ⟨hE, e, heE, hue⟩
      have hV := (mem_matchings.mp hE).1 e heE
      set v := Sym2.Mem.other hue
      have hspec : s(u, v) = e := Sym2.other_spec hue
      have huv : u ≠ v := by
        intro h; apply hV.1; rw [← hspec, h]; exact Sym2.mk_isDiag_iff.mpr rfl
      have hvV : v ∈ V := hV.2 v (by rw [← hspec]; simp)
      refine ⟨v, ⟨huv.symm, hvV⟩, ?_⟩
      rw [← matchings_filter_mem_edge hu hvV huv]
      exact mem_filter.mpr ⟨hE, hspec.symm ▸ heE⟩
    · rintro ⟨v, ⟨hvu, hvV⟩, hE⟩
      rw [← matchings_filter_mem_edge hu hvV hvu.symm] at hE
      rcases mem_filter.mp hE with ⟨hEm, huvE⟩
      exact ⟨hEm, s(u, v), huvE, by simp⟩
  have hdisj : ((V.erase u : Set α)).PairwiseDisjoint
      (fun v => (matchings ((V.erase u).erase v)).image (insert s(u, v))) := by
    intro v₁ hv₁ v₂ hv₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro E h₁ h₂
    dsimp only at h₁ h₂
    simp only [mem_coe, mem_erase] at hv₁ hv₂
    rw [← matchings_filter_mem_edge hu hv₁.2 hv₁.1.symm] at h₁
    rw [← matchings_filter_mem_edge hu hv₂.2 hv₂.1.symm] at h₂
    have hM := (mem_matchings.mp (mem_filter.mp h₁).1).2
    have h1m := (mem_filter.mp h₁).2
    have h2m := (mem_filter.mp h₂).2
    have heq : s(u, v₁) = s(u, v₂) := by
      by_contra hne_e
      exact hM s(u, v₁) h1m s(u, v₂) h2m hne_e u (by simp) (by simp)
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne rfl
    · exact hv₁.1 rfl
  have h2 : ∑ E ∈ (matchings V).filter (fun E => ¬ ∀ e ∈ E, u ∉ e),
      (-1 : R) ^ E.card * (∏ e ∈ E, w e) * z ^ (V.card - 2 * E.card) =
      - ∑ v ∈ V.erase u, w s(u, v) *
        ∑ E' ∈ matchings ((V.erase u).erase v),
          (-1 : R) ^ E'.card * (∏ e ∈ E', w e) *
            z ^ (((V.erase u).erase v).card - 2 * E'.card) := by
    rw [hfilt, Finset.sum_biUnion hdisj, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    have hv_ne : v ≠ u := (mem_erase.mp hv).1
    have hvV : v ∈ V := (mem_erase.mp hv).2
    rw [Finset.sum_image]
    · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun E' hE' => ?_)
      have hnot := (insert_mem_matchings_iff hu hvV hv_ne.symm hE').2
      have hc1 : V.card = (V.erase u).card + 1 := (card_erase_add_one hu).symm
      have hc2 : (V.erase u).card = ((V.erase u).erase v).card + 1 :=
        (card_erase_add_one hv).symm
      have hcard_ins : (insert s(u, v) E').card = E'.card + 1 := card_insert_of_notMem hnot
      have hexp : V.card - 2 * (E'.card + 1) = ((V.erase u).erase v).card - 2 * E'.card := by
        omega
      rw [hcard_ins, hexp, Finset.prod_insert hnot, pow_succ]
      ring
    · intro E₁ h₁ E₂ h₂ hEq
      have hn1 := (insert_mem_matchings_iff hu hvV hv_ne.symm h₁).2
      have hn2 := (insert_mem_matchings_iff hu hvV hv_ne.symm h₂).2
      have := congrArg (fun S => S.erase s(u, v)) hEq
      simpa [erase_insert hn1, erase_insert hn2] using this
  rw [h1, h2]
  ring

private lemma mu_eq_edge_del {α R : Type*} [DecidableEq α] [CommRing R]
    {V : Finset α} (w w' : Sym2 α → R) (z : R) {u v : α} (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v)
    (hw0 : w' s(u, v) = 0) (hw_eq : ∀ e, e ≠ s(u, v) → w' e = w e) :
    mu V w z = mu V w' z - w s(u, v) * mu ((V.erase u).erase v) w' z := by
  classical
  unfold mu
  rw [← Finset.sum_filter_add_sum_filter_not (matchings V) (fun E => s(u, v) ∉ E)]
  have h1 : ∑ E ∈ (matchings V).filter (fun E => s(u, v) ∉ E),
      (-1 : R) ^ E.card * (∏ e ∈ E, w e) * z ^ (V.card - 2 * E.card) =
      ∑ E ∈ matchings V, (-1 : R) ^ E.card * (∏ e ∈ E, w' e) * z ^ (V.card - 2 * E.card) := by
    rw [← Finset.sum_filter_add_sum_filter_not (matchings V) (fun E => s(u, v) ∉ E)]
    have hzero : ∑ E ∈ (matchings V).filter (fun E => ¬ s(u, v) ∉ E),
        (-1 : R) ^ E.card * (∏ e ∈ E, w' e) * z ^ (V.card - 2 * E.card) = 0 := by
      refine Finset.sum_eq_zero (fun E hE => ?_)
      have hmem : s(u, v) ∈ E := by simpa using (mem_filter.mp hE).2
      have hprod : ∏ e ∈ E, w' e = 0 := Finset.prod_eq_zero hmem hw0
      rw [hprod]; ring
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl (fun E hE => ?_)
    have hnot : s(u, v) ∉ E := (mem_filter.mp hE).2
    have hprod : ∏ e ∈ E, w e = ∏ e ∈ E, w' e :=
      Finset.prod_congr rfl (fun e he => (hw_eq e (fun h => hnot (h ▸ he))).symm)
    rw [hprod]
  have h2 : ∑ E ∈ (matchings V).filter (fun E => ¬ s(u, v) ∉ E),
      (-1 : R) ^ E.card * (∏ e ∈ E, w e) * z ^ (V.card - 2 * E.card) =
      - w s(u, v) * ∑ E' ∈ matchings ((V.erase u).erase v),
        (-1 : R) ^ E'.card * (∏ e ∈ E', w' e) *
          z ^ (((V.erase u).erase v).card - 2 * E'.card) := by
    have hfilt : (matchings V).filter (fun E => ¬ s(u, v) ∉ E) =
        (matchings ((V.erase u).erase v)).image (insert s(u, v)) := by
      simpa [not_not] using matchings_filter_mem_edge hu hv huv
    rw [hfilt, Finset.sum_image]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun E' hE' => ?_)
      have hnot := (insert_mem_matchings_iff hu hv huv hE').2
      have hcard_ins : (insert s(u, v) E').card = E'.card + 1 := card_insert_of_notMem hnot
      have hc1 : V.card = (V.erase u).card + 1 := (card_erase_add_one hu).symm
      have hc2 : (V.erase u).card = ((V.erase u).erase v).card + 1 :=
        (card_erase_add_one (mem_erase.mpr ⟨huv.symm, hv⟩)).symm
      have hexp : V.card - 2 * (E'.card + 1) = ((V.erase u).erase v).card - 2 * E'.card := by
        omega
      have hprod : ∏ e ∈ E', w e = ∏ e ∈ E', w' e :=
        Finset.prod_congr rfl (fun e he => (hw_eq e (fun h => hnot (h ▸ he))).symm)
      rw [hcard_ins, hexp, Finset.prod_insert hnot, hprod, pow_succ]
      ring
    · intro E₁ h₁ E₂ h₂ hEq
      have hn1 := (insert_mem_matchings_iff hu hv huv h₁).2
      have hn2 := (insert_mem_matchings_iff hu hv huv h₂).2
      have := congrArg (fun S => S.erase s(u, v)) hEq
      simpa [erase_insert hn1, erase_insert hn2] using this
  rw [h1, h2]
  ring

private lemma uniform_tree_bounds {α : Type*} [DecidableEq α]
    (d : ℕ) (hd : 2 ≤ d) (w : Sym2 α → ℝ) (z r t : ℝ)
    (hr : 0 < r) (ht0 : 0 ≤ t)
    (hfp : z - ((d : ℝ) - 1) * t * r = 1 / r)
    (h1mt : 0 < 1 - t * r ^ 2)
    (hw_vals : ∀ e, w e = 0 ∨ w e = t)
    (hdeg : ∀ U : Finset α, ∀ u ∈ U,
      (U.erase u |>.filter (fun v => w s(u, v) ≠ 0)).card ≤ d) :
    ∀ (m : ℕ) (H : Finset α), H.card ≤ m →
      0 < mu H w z ∧
      (∀ u ∈ H,
        (H.erase u |>.filter (fun v => w s(u, v) ≠ 0)).card ≤ d - 1 →
        mu (H.erase u) w z / mu H w z ≤ r) := by
  classical
  intro m
  induction m with
  | zero =>
    intro H hcard
    have hH : H = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hH
    exact ⟨by simp [mu_empty], fun u hu => absurd hu (notMem_empty _)⟩
  | succ m ih =>
    intro H hcard
    by_cases hH : H = ∅
    · subst hH
      exact ⟨by simp [mu_empty], fun u hu => absurd hu (notMem_empty _)⟩
    · have hstep : ∀ u ∈ H,
          0 < mu (H.erase u) w z ∧
          mu H w z / mu (H.erase u) w z ≥
            z - (((H.erase u).filter (fun v => w s(u, v) ≠ 0)).card : ℝ) * t * r := by
        intro u hu
        have hcard' : (H.erase u).card ≤ m := by
          have := card_erase_add_one hu; omega
        obtain ⟨hpos', hbd'⟩ := ih (H.erase u) hcard'
        refine ⟨hpos', ?_⟩
        rw [mu_eq_vertex_del w z hu, sub_div, mul_div_cancel_right₀ _ hpos'.ne', Finset.sum_div]
        have hsum_le :
            ∑ v ∈ H.erase u, w s(u, v) * mu ((H.erase u).erase v) w z / mu (H.erase u) w z ≤
            (((H.erase u).filter (fun v => w s(u, v) ≠ 0)).card : ℝ) * (t * r) := by
          calc ∑ v ∈ H.erase u, w s(u, v) * mu ((H.erase u).erase v) w z / mu (H.erase u) w z
              ≤ ∑ v ∈ H.erase u, if w s(u, v) ≠ 0 then t * r else 0 := by
                refine Finset.sum_le_sum (fun v hv => ?_)
                rw [mul_div_assoc]
                by_cases hw0 : w s(u, v) = 0
                · simp [hw0]
                · have hwt : w s(u, v) = t := (hw_vals s(u, v)).resolve_left hw0
                  have hdegv : (((H.erase u).erase v).filter (fun y => w s(v, y) ≠ 0)).card ≤ d - 1 := by
                    have htot := hdeg H v (mem_of_mem_erase hv)
                    have hu_in : u ∈ (H.erase v).filter (fun y => w s(v, y) ≠ 0) := by
                      rw [mem_filter, mem_erase]
                      exact ⟨⟨(mem_erase.mp hv).1.symm, hu⟩, by rwa [Sym2.eq_swap]⟩
                    have hsub : ((H.erase u).erase v).filter (fun y => w s(v, y) ≠ 0) ⊆
                        ((H.erase v).filter (fun y => w s(v, y) ≠ 0)).erase u := by
                      intro y hy
                      simp only [mem_filter, mem_erase] at hy ⊢
                      exact ⟨hy.1.2.1, ⟨hy.1.1, hy.1.2.2⟩, hy.2⟩
                    have hle := card_le_card hsub
                    have hc := card_erase_add_one hu_in
                    omega
                  rw [if_pos hw0, hwt]
                  exact mul_le_mul_of_nonneg_left (hbd' v hv hdegv) ht0
            _ = _ := by
                rw [Finset.sum_ite]; simp [Finset.sum_const, nsmul_eq_mul]
        linarith
      obtain ⟨u0, hu0⟩ := Finset.nonempty_iff_ne_empty.mpr hH
      have hposH : 0 < mu H w z := by
        obtain ⟨hpos', hge⟩ := hstep u0 hu0
        have hd_le : (((H.erase u0).filter (fun v => w s(u0, v) ≠ 0)).card : ℝ) ≤ (d : ℝ) := by
          exact_mod_cast hdeg H u0 hu0
        have htr : 0 ≤ t * r := mul_nonneg ht0 hr.le
        have hlb : z - (d : ℝ) * t * r ≤ mu H w z / mu (H.erase u0) w z := by nlinarith
        have hlb_pos : 0 < z - (d : ℝ) * t * r := by
          have : z - (d : ℝ) * t * r = (z - ((d : ℝ) - 1) * t * r) - t * r := by ring
          rw [this, hfp]
          have : 1 / r - t * r = (1 - t * r ^ 2) / r := by field_simp
          rw [this]
          exact div_pos h1mt hr
        exact (div_pos_iff_of_pos_right hpos').mp (lt_of_lt_of_le hlb_pos hlb)
      refine ⟨hposH, fun u hu hdu => ?_⟩
      obtain ⟨hpos', hge⟩ := hstep u hu
      have hdu_r : (((H.erase u).filter (fun v => w s(u, v) ≠ 0)).card : ℝ) ≤ (d : ℝ) - 1 := by
        have : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [← this]; exact_mod_cast hdu
      have htr : 0 ≤ t * r := mul_nonneg ht0 hr.le
      have hlb : 1 / r ≤ mu H w z / mu (H.erase u) w z := by rw [← hfp]; nlinarith
      rw [div_le_iff₀ hposH]
      have hmul := mul_le_mul_of_nonneg_right ((le_div_iff₀ hpos').mp hlb) hr.le
      have hsimp : 1 / r * mu (H.erase u) w z * r = mu (H.erase u) w z := by
        have := hr.ne'; field_simp
      linarith

private def matWeight {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) : Sym2 (Fin n ⊕ Fin n) → ℝ :=
  Sym2.lift ⟨fun u v =>
    match u, v with
    | Sum.inl i, Sum.inr j => 1 - (M i j : ℝ)
    | Sum.inr j, Sum.inl i => 1 - (M i j : ℝ)
    | _, _ => 0,
    by intro u v; cases u <;> cases v <;> rfl⟩

private lemma matWeight_inl_inr {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) (i j : Fin n) :
    matWeight M s(Sum.inl i, Sum.inr j) = 1 - (M i j : ℝ) := rfl

private lemma matWeight_inl_inl {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) (i j : Fin n) :
    matWeight M s(Sum.inl i, Sum.inl j) = 0 := rfl

private lemma matWeight_inr_inr {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) (i j : Fin n) :
    matWeight M s(Sum.inr i, Sum.inr j) = 0 := rfl

private lemma matWeight_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ}
    (h01 : ∀ i j, M i j ≤ 1) (e : Sym2 (Fin n ⊕ Fin n)) : 0 ≤ matWeight M e := by
  induction e using Sym2.ind with
  | _ u v =>
    cases u with
    | inl i =>
      cases v with
      | inl j => simp [matWeight_inl_inl]
      | inr j =>
        rw [matWeight_inl_inr]
        have : (M i j : ℝ) ≤ 1 := by exact_mod_cast h01 i j
        linarith
    | inr i =>
      cases v with
      | inl j =>
        rw [Sym2.eq_swap, matWeight_inl_inr]
        have : (M j i : ℝ) ≤ 1 := by exact_mod_cast h01 j i
        linarith
      | inr j => simp [matWeight_inr_inr]

private lemma matWeight_vals {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ}
    (h01 : ∀ i j, M i j ≤ 1) (e : Sym2 (Fin n ⊕ Fin n)) :
    matWeight M e = 0 ∨ matWeight M e = 1 := by
  induction e using Sym2.ind with
  | _ u v =>
    cases u with
    | inl i =>
      cases v with
      | inl j => left; exact matWeight_inl_inl M i j
      | inr j =>
        rw [matWeight_inl_inr]
        have := h01 i j
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with h0 | h1
        · right; simp [h0]
        · left; simp [h1]
    | inr i =>
      cases v with
      | inl j =>
        rw [Sym2.eq_swap, matWeight_inl_inr]
        have := h01 j i
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with h0 | h1
        · right; simp [h0]
        · left; simp [h1]
      | inr j => left; exact matWeight_inr_inr M i j

private lemma matWeight_deg_eq {n l d : ℕ} (hn : n = l + d) {M : Matrix (Fin n) (Fin n) ℕ}
    (hM : M ∈ regular n l) (u : Fin n ⊕ Fin n) :
    ((Finset.univ : Finset (Fin n ⊕ Fin n)).erase u |>.filter
      (fun v => matWeight M s(u, v) ≠ 0)).card = d := by
  classical
  cases u with
  | inl i =>
    have hfilt : ((Finset.univ : Finset (Fin n ⊕ Fin n)).erase (Sum.inl i)).filter
          (fun v => matWeight M s(Sum.inl i, v) ≠ 0) =
        (Finset.univ.filter (fun j : Fin n => M i j = 0)).image Sum.inr := by
      ext v
      simp only [mem_filter, mem_erase, mem_univ, mem_image, true_and]
      cases v with
      | inl j => simp [matWeight_inl_inl]
      | inr j =>
        simp only [Sum.inr.injEq, exists_eq_right, matWeight_inl_inr, ne_eq, reduceCtorEq,
          not_false_eq_true, true_and]
        have h01 := hM.1 i j
        constructor
        · intro h; by_contra hne; have : M i j = 1 := by omega
          exact h (by simp [this])
        · intro h0; simp [h0]
    rw [hfilt, Finset.card_image_of_injective _ Sum.inr_injective]
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun j => M i j = 0)
    have h1 : Finset.univ.filter (fun j : Fin n => ¬ M i j = 0) =
        Finset.univ.filter (fun j : Fin n => M i j = 1) := by
      ext j; simp only [mem_filter, mem_univ, true_and]; have := hM.1 i j; omega
    have hsum1 : (Finset.univ.filter (fun j : Fin n => M i j = 1)).card = l := by
      rw [← hM.2.1 i]
      have : ∑ j : Fin n, M i j = ∑ j ∈ Finset.univ.filter (fun j => M i j = 1), 1 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => M i j = 1)]
        have h0 : ∑ j ∈ Finset.univ.filter (fun j => ¬ M i j = 1), M i j = 0 :=
          Finset.sum_eq_zero (fun j hj => by have := hM.1 i j; have := (mem_filter.mp hj).2; omega)
        rw [h0, add_zero]
        exact Finset.sum_congr rfl (fun j hj => (mem_filter.mp hj).2)
      rw [this, Finset.sum_const, smul_eq_mul, mul_one]
    rw [h1, hsum1, Finset.card_univ, Fintype.card_fin] at hpart
    omega
  | inr j =>
    have hfilt : ((Finset.univ : Finset (Fin n ⊕ Fin n)).erase (Sum.inr j)).filter
          (fun v => matWeight M s(Sum.inr j, v) ≠ 0) =
        (Finset.univ.filter (fun i : Fin n => M i j = 0)).image Sum.inl := by
      ext v
      simp only [mem_filter, mem_erase, mem_univ, mem_image, true_and]
      cases v with
      | inr i => simp [matWeight_inr_inr]
      | inl i =>
        simp only [Sum.inl.injEq, exists_eq_right, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
        rw [Sym2.eq_swap, matWeight_inl_inr]
        have h01 := hM.1 i j
        constructor
        · intro h; by_contra hne; have : M i j = 1 := by omega
          exact h (by simp [this])
        · intro h0; simp [h0]
    rw [hfilt, Finset.card_image_of_injective _ Sum.inl_injective]
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i => M i j = 0)
    have h1 : Finset.univ.filter (fun i : Fin n => ¬ M i j = 0) =
        Finset.univ.filter (fun i : Fin n => M i j = 1) := by
      ext i; simp only [mem_filter, mem_univ, true_and]; have := hM.1 i j; omega
    have hsum1 : (Finset.univ.filter (fun i : Fin n => M i j = 1)).card = l := by
      rw [← hM.2.2 j]
      have : ∑ i : Fin n, M i j = ∑ i ∈ Finset.univ.filter (fun i => M i j = 1), 1 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => M i j = 1)]
        have h0 : ∑ i ∈ Finset.univ.filter (fun i => ¬ M i j = 1), M i j = 0 :=
          Finset.sum_eq_zero (fun i hi => by have := hM.1 i j; have := (mem_filter.mp hi).2; omega)
        rw [h0, add_zero]
        exact Finset.sum_congr rfl (fun i hi => (mem_filter.mp hi).2)
      rw [this, Finset.sum_const, smul_eq_mul, mul_one]
    rw [h1, hsum1, Finset.card_univ, Fintype.card_fin] at hpart
    omega

private lemma rook_sum_eq_mu {n l : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (∑ σ : Equiv.Perm (Fin n), ∑ S : Finset (Fin n),
      ((∏ i ∈ S, ((M (σ i) i : ℝ) - 1)) / (n - S.card).factorial / (l : ℝ) ^ n) *
        (Real.exp (-x) * x ^ (n - S.card))) =
    (Real.exp (-x) / (l : ℝ) ^ n) *
      mu (Finset.univ : Finset (Fin n ⊕ Fin n)) (matWeight M) (Real.sqrt x) := by
  classical
  let toM : Equiv.Perm (Fin n) × Finset (Fin n) → Finset (Sym2 (Fin n ⊕ Fin n)) :=
    fun p => p.2.image (fun j => s(Sum.inl (p.1 j), Sum.inr j))
  have htoM_card : ∀ p, (toM p).card = p.2.card := by
    intro ⟨σ, S⟩
    refine Finset.card_image_of_injective S (fun j₁ j₂ h => ?_)
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Sum.inr.inj h2
    · exact absurd h1 (by simp)
  have htoM_mem : ∀ p, toM p ∈ matchings (Finset.univ : Finset (Fin n ⊕ Fin n)) := by
    intro ⟨σ, S⟩
    rw [mem_matchings]
    refine ⟨?_, ?_⟩
    · intro e he
      rcases mem_image.mp he with ⟨j, _, rfl⟩
      exact ⟨by simp [Sym2.mk_isDiag_iff], fun x _ => mem_univ x⟩
    · intro e₁ h₁ e₂ h₂ hne x hx₁ hx₂
      rcases mem_image.mp h₁ with ⟨j₁, _, rfl⟩
      rcases mem_image.mp h₂ with ⟨j₂, _, rfl⟩
      rcases Sym2.mem_iff.mp hx₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hx₂ with h | h
      · have := σ.injective (Sum.inl.inj h)
        exact hne (by subst this; rfl)
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · have := Sum.inr.inj h
        exact hne (by subst this; rfl)
  have htoM_prod : ∀ p : Equiv.Perm (Fin n) × Finset (Fin n),
      ∏ j ∈ p.2, ((M (p.1 j) j : ℝ) - 1) =
        (-1 : ℝ) ^ (toM p).card * ∏ e ∈ toM p, matWeight M e := by
    intro ⟨σ, S⟩
    rw [htoM_card, Finset.prod_image]
    · calc ∏ j ∈ S, ((M (σ j) j : ℝ) - 1)
          = ∏ j ∈ S, ((-1 : ℝ) * (1 - (M (σ j) j : ℝ))) :=
            Finset.prod_congr rfl (fun j _ => by ring)
        _ = (-1 : ℝ) ^ S.card * ∏ j ∈ S, matWeight M s(Sum.inl (σ j), Sum.inr j) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]
            rfl
    · intro j₁ _ j₂ _ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Sum.inr.inj h2
      · exact absurd h1 (by simp)
  rw [← Fintype.sum_prod_type']
  have hmaps : ∀ p ∈ (Finset.univ : Finset (Equiv.Perm (Fin n) × Finset (Fin n))),
      toM p ∈ matchings (Finset.univ : Finset (Fin n ⊕ Fin n)) := fun p _ => htoM_mem p
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  unfold mu
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun E hE => ?_)
  have hcard_univ : (Finset.univ : Finset (Fin n ⊕ Fin n)).card = 2 * n := by
    simp [Fintype.card_sum]; ring
  have hsqrt_pow : (Real.sqrt x) ^ ((Finset.univ : Finset (Fin n ⊕ Fin n)).card - 2 * E.card) =
      x ^ (n - E.card) := by
    rw [hcard_univ]
    have hle : E.card ≤ n := by
      have := two_mul_card_le hE; rw [hcard_univ] at this; omega
    have hexp : 2 * n - 2 * E.card = 2 * (n - E.card) := by omega
    rw [hexp, pow_mul, Real.sq_sqrt hx]
  rw [hsqrt_pow]
  by_cases hbip : ∀ e ∈ E, ∃ i j : Fin n, e = s(Sum.inl i, Sum.inr j)
  · have hterm_eq : ∀ p ∈ Finset.univ.filter (fun p => toM p = E),
        ((∏ i ∈ p.2, ((M (p.1 i) i : ℝ) - 1)) / (n - p.2.card).factorial / (l : ℝ) ^ n) *
          (Real.exp (-x) * x ^ (n - p.2.card)) =
        (((-1 : ℝ) ^ E.card * (∏ e ∈ E, matWeight M e)) / (n - E.card).factorial / (l : ℝ) ^ n) *
          (Real.exp (-x) * x ^ (n - E.card)) := by
      intro p hp
      have hpE : toM p = E := (mem_filter.mp hp).2
      have hpc : p.2.card = E.card := by rw [← htoM_card, hpE]
      rw [htoM_prod, hpE, hpc]
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
    have hfiber_card : (Finset.univ.filter (fun p : Equiv.Perm (Fin n) × Finset (Fin n) =>
        toM p = E)).card = (n - E.card).factorial := by
      let S₀ : Finset (Fin n) := Finset.univ.filter (fun j => ∃ i, s(Sum.inl i, Sum.inr j) ∈ E)
      let L₀ : Finset (Fin n) := Finset.univ.filter (fun i => ∃ j, s(Sum.inl i, Sum.inr j) ∈ E)
      have hM := (mem_matchings.mp hE).2
      have huniq_i : ∀ j i₁ i₂, s(Sum.inl i₁, Sum.inr j) ∈ E → s(Sum.inl i₂, Sum.inr j) ∈ E →
          i₁ = i₂ := by
        intro j i₁ i₂ h₁ h₂
        by_contra hne
        have hene : s(Sum.inl i₁, Sum.inr j) ≠ s(Sum.inl i₂, Sum.inr j) := by
          intro h; rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hne (Sum.inl.inj h1)
          · exact absurd h1 (by simp)
        exact hM _ h₁ _ h₂ hene (Sum.inr j) (by simp) (by simp)
      have huniq_j : ∀ i j₁ j₂, s(Sum.inl i, Sum.inr j₁) ∈ E → s(Sum.inl i, Sum.inr j₂) ∈ E →
          j₁ = j₂ := by
        intro i j₁ j₂ h₁ h₂
        by_contra hne
        have hene : s(Sum.inl i, Sum.inr j₁) ≠ s(Sum.inl i, Sum.inr j₂) := by
          intro h; rw [Sym2.eq_iff] at h
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hne (Sum.inr.inj h2)
          · exact absurd h1 (by simp)
        exact hM _ h₁ _ h₂ hene (Sum.inl i) (by simp) (by simp)
      have hS₀_card : S₀.card = E.card := by
        refine Finset.card_bij (fun j hj => s(Sum.inl (Classical.choose (mem_filter.mp hj).2), Sum.inr j))
          (fun j hj => Classical.choose_spec (mem_filter.mp hj).2) ?_ ?_
        · intro j₁ _ j₂ _ h
          rw [Sym2.eq_iff] at h
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Sum.inr.inj h2
          · exact absurd h1 (by simp)
        · intro e he
          obtain ⟨i, j, rfl⟩ := hbip e he
          have hjS : j ∈ S₀ := mem_filter.mpr ⟨mem_univ j, i, he⟩
          refine ⟨j, hjS, ?_⟩
          have hi := huniq_i j (Classical.choose (mem_filter.mp hjS).2) i
            (Classical.choose_spec (mem_filter.mp hjS).2) he
          rw [hi]
      have hL₀_card : L₀.card = E.card := by
        refine Finset.card_bij (fun i hi => s(Sum.inl i, Sum.inr (Classical.choose (mem_filter.mp hi).2)))
          (fun i hi => Classical.choose_spec (mem_filter.mp hi).2) ?_ ?_
        · intro i₁ _ i₂ _ h
          rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Sum.inl.inj h1
          · exact absurd h1 (by simp)
        · intro e he
          obtain ⟨i, j, rfl⟩ := hbip e he
          have hiL : i ∈ L₀ := mem_filter.mpr ⟨mem_univ i, j, he⟩
          refine ⟨i, hiL, ?_⟩
          have hj := huniq_j i (Classical.choose (mem_filter.mp hiL).2) j
            (Classical.choose_spec (mem_filter.mp hiL).2) he
          rw [hj]
      let f₀ : ∀ j : Fin n, j ∈ S₀ → Fin n := fun j hj => Classical.choose (mem_filter.mp hj).2
      have hf₀_mem : ∀ j (hj : j ∈ S₀), s(Sum.inl (f₀ j hj), Sum.inr j) ∈ E :=
        fun j hj => Classical.choose_spec (mem_filter.mp hj).2
      have hf₀_in_L₀ : ∀ j (hj : j ∈ S₀), f₀ j hj ∈ L₀ :=
        fun j hj => mem_filter.mpr ⟨mem_univ _, j, hf₀_mem j hj⟩
      let g₀ : ∀ i : Fin n, i ∈ L₀ → Fin n := fun i hi => Classical.choose (mem_filter.mp hi).2
      have hg₀_mem : ∀ i (hi : i ∈ L₀), s(Sum.inl i, Sum.inr (g₀ i hi)) ∈ E :=
        fun i hi => Classical.choose_spec (mem_filter.mp hi).2
      have hg₀_in_S₀ : ∀ i (hi : i ∈ L₀), g₀ i hi ∈ S₀ :=
        fun i hi => mem_filter.mpr ⟨mem_univ _, i, hg₀_mem i hi⟩
      have hcard_compl : Fintype.card {j : Fin n // j ∉ S₀} = n - E.card := by
        rw [← hS₀_card]
        have := Fintype.card_subtype_compl (fun j : Fin n => j ∈ S₀)
        simp only [Fintype.card_fin, Fintype.card_coe] at this; exact this
      have hcard_complL : Fintype.card {i : Fin n // i ∉ L₀} = n - E.card := by
        rw [← hL₀_card]
        have := Fintype.card_subtype_compl (fun i : Fin n => i ∈ L₀)
        simp only [Fintype.card_fin, Fintype.card_coe] at this; exact this
      let e_compl : {j : Fin n // j ∉ S₀} ≃ {i : Fin n // i ∉ L₀} :=
        Fintype.equivOfCardEq (hcard_compl.trans hcard_complL.symm)
      let mkPerm : Equiv.Perm {j : Fin n // j ∉ S₀} → Equiv.Perm (Fin n) := fun ρ =>
        { toFun := fun j => if hj : j ∈ S₀ then f₀ j hj else (e_compl (ρ ⟨j, hj⟩)).1
          invFun := fun i => if hi : i ∈ L₀ then g₀ i hi else (ρ.symm (e_compl.symm ⟨i, hi⟩)).1
          left_inv := fun j => by
            by_cases hj : j ∈ S₀
            · simp only [hj, ↓reduceDIte, hf₀_in_L₀ j hj]
              exact huniq_j (f₀ j hj) (g₀ (f₀ j hj) (hf₀_in_L₀ j hj)) j
                (hg₀_mem _ (hf₀_in_L₀ j hj)) (hf₀_mem j hj)
            · have hnotL : (e_compl (ρ ⟨j, hj⟩)).1 ∉ L₀ := (e_compl (ρ ⟨j, hj⟩)).2
              simp only [hj, ↓reduceDIte, hnotL, Subtype.coe_eta, Equiv.symm_apply_apply]
          right_inv := fun i => by
            by_cases hi : i ∈ L₀
            · simp only [hi, ↓reduceDIte, hg₀_in_S₀ i hi]
              exact huniq_i (g₀ i hi) (f₀ (g₀ i hi) (hg₀_in_S₀ i hi)) i
                (hf₀_mem _ (hg₀_in_S₀ i hi)) (hg₀_mem i hi)
            · have hnotS : (ρ.symm (e_compl.symm ⟨i, hi⟩)).1 ∉ S₀ :=
                (ρ.symm (e_compl.symm ⟨i, hi⟩)).2
              simp only [hi, ↓reduceDIte, hnotS, Subtype.coe_eta, Equiv.apply_symm_apply] }
      have hcard_eq : (Finset.univ.filter (fun p : Equiv.Perm (Fin n) × Finset (Fin n) =>
          toM p = E)).card = Fintype.card (Equiv.Perm {j : Fin n // j ∉ S₀}) := by
        rw [← Finset.card_univ]
        refine (Finset.card_bij (fun ρ _ => (mkPerm ρ, S₀)) ?_ ?_ ?_).symm
        · intro ρ _
          rw [mem_filter]
          refine ⟨mem_univ _, ?_⟩
          ext e; simp only [toM, mem_image]
          constructor
          · rintro ⟨j, hj, rfl⟩
            have : mkPerm ρ j = f₀ j hj := by simp [mkPerm, hj]
            rw [this]; exact hf₀_mem j hj
          · intro he
            obtain ⟨i, j, rfl⟩ := hbip e he
            have hj : j ∈ S₀ := mem_filter.mpr ⟨mem_univ j, i, he⟩
            refine ⟨j, hj, ?_⟩
            have : mkPerm ρ j = f₀ j hj := by simp [mkPerm, hj]
            rw [this, huniq_i j (f₀ j hj) i (hf₀_mem j hj) he]
        · intro ρ₁ _ ρ₂ _ h
          have hp : mkPerm ρ₁ = mkPerm ρ₂ := congrArg Prod.fst h
          apply Equiv.ext; rintro ⟨j, hj⟩
          have hj_eq : mkPerm ρ₁ j = mkPerm ρ₂ j := congrArg (fun σ => σ j) hp
          simp only [mkPerm, Equiv.coe_fn_mk, hj, ↓reduceDIte] at hj_eq
          exact e_compl.injective (Subtype.ext hj_eq)
        · intro ⟨σ, S⟩ hp
          have htoE : toM (σ, S) = E := (mem_filter.mp hp).2
          have hS_eq : S = S₀ := by
            ext j; simp only [S₀, mem_filter, mem_univ, true_and]
            constructor
            · intro hj; exact ⟨σ j, htoE ▸ mem_image_of_mem _ hj⟩
            · rintro ⟨i, hiE⟩; rw [← htoE] at hiE
              rcases mem_image.mp hiE with ⟨j', hj', hEq⟩
              rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact Sum.inr.inj h2 ▸ hj'
              · exact absurd h1 (by simp)
          subst hS_eq
          have hσ_on_S : ∀ j (hj : j ∈ S₀), σ j = f₀ j hj := fun j hj =>
            huniq_i j (σ j) (f₀ j hj) (htoE ▸ mem_image_of_mem _ hj) (hf₀_mem j hj)
          have hσ_off_S : ∀ j, j ∉ S₀ → σ j ∉ L₀ := by
            intro j hj hL
            have hj' := hg₀_in_S₀ (σ j) hL
            have hEq : σ (g₀ (σ j) hL) = σ j := by
              rw [hσ_on_S _ hj']
              exact huniq_i (g₀ (σ j) hL) _ (σ j) (hf₀_mem _ hj') (hg₀_mem _ hL)
            exact hj (σ.injective hEq ▸ hj')
          have hσsymm_off_L : ∀ i, i ∉ L₀ → σ.symm i ∉ S₀ := by
            intro i hi hS
            have := hσ_on_S (σ.symm i) hS
            rw [Equiv.apply_symm_apply] at this
            exact hi (this ▸ hf₀_in_L₀ _ hS)
          let ρ : Equiv.Perm {j : Fin n // j ∉ S₀} :=
            { toFun := fun x => e_compl.symm ⟨σ x.1, hσ_off_S x.1 x.2⟩
              invFun := fun y => ⟨σ.symm (e_compl y).1, hσsymm_off_L _ (e_compl y).2⟩
              left_inv := fun x => by ext; simp [Equiv.apply_symm_apply]
              right_inv := fun y => by apply e_compl.injective; ext; simp [Equiv.apply_symm_apply] }
          refine ⟨ρ, mem_univ ρ, Prod.ext ?_ rfl⟩
          ext j
          by_cases hj : j ∈ S₀
          · simp [mkPerm, hj, hσ_on_S j hj]
          · simp [mkPerm, hj, ρ]
      rw [hcard_eq, Fintype.card_perm, hcard_compl]
    rw [hfiber_card]
    have hfac_ne : ((n - E.card).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp
  · have hprod0 : ∏ e ∈ E, matWeight M e = 0 := by
      push Not at hbip
      obtain ⟨e, heE, hnot⟩ := hbip
      refine Finset.prod_eq_zero heE ?_
      induction e using Sym2.ind with
      | _ u v =>
        cases u with
        | inl i =>
          cases v with
          | inl j => exact matWeight_inl_inl M i j
          | inr j => exact absurd rfl (hnot i j)
        | inr i =>
          cases v with
          | inl j => exact absurd Sym2.eq_swap (hnot j i)
          | inr j => exact matWeight_inr_inr M i j
    have hfilt_empty : Finset.univ.filter (fun p : Equiv.Perm (Fin n) × Finset (Fin n) =>
        toM p = E) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro p hp
      have hpE : toM p = E := (mem_filter.mp hp).2
      apply hbip
      intro e he; rw [← hpE] at he
      rcases mem_image.mp he with ⟨j, _, rfl⟩
      exact ⟨p.1 j, j, rfl⟩
    rw [hfilt_empty, hprod0]
    simp

/-! ### Section 2: Heilmann-Lieb real-rootedness and [0, 4(d-1)] root support -/

private lemma heilmann_lieb_im {α : Type*} [DecidableEq α]
    (w : Sym2 α → ℝ) (hw : ∀ e, 0 ≤ w e) (z : ℂ) (hz : 0 < z.im) :
    ∀ (m : ℕ) (V : Finset α), V.card ≤ m →
      mu V (fun e => (w e : ℂ)) z ≠ 0 ∧
      ∀ u ∈ V, (mu (V.erase u) (fun e => (w e : ℂ)) z / mu V (fun e => (w e : ℂ)) z).im < 0 := by
  intro m
  induction m with
  | zero =>
    intro V hcard
    have hV : V = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hV
    exact ⟨by simp [mu_empty], fun u hu => absurd hu (notMem_empty _)⟩
  | succ m ih =>
    intro V hcard
    by_cases hV : V = ∅
    · subst hV
      exact ⟨by simp [mu_empty], fun u hu => absurd hu (notMem_empty _)⟩
    · have hquot : ∀ u ∈ V,
          mu (V.erase u) (fun e => (w e : ℂ)) z ≠ 0 ∧
          0 < (mu V (fun e => (w e : ℂ)) z / mu (V.erase u) (fun e => (w e : ℂ)) z).im := by
        intro u hu
        have hcard' : (V.erase u).card ≤ m := by
          have := card_erase_add_one hu; omega
        obtain ⟨hne', him'⟩ := ih (V.erase u) hcard'
        refine ⟨hne', ?_⟩
        rw [mu_eq_vertex_del (fun e => (w e : ℂ)) z hu, sub_div,
          mul_div_cancel_right₀ _ hne', Finset.sum_div]
        simp only [Complex.sub_im, Complex.im_sum]
        have hsum_nonpos : ∑ v ∈ V.erase u,
            ((w s(u, v) : ℂ) * mu ((V.erase u).erase v) (fun e => (w e : ℂ)) z /
              mu (V.erase u) (fun e => (w e : ℂ)) z).im ≤ 0 := by
          refine Finset.sum_nonpos (fun v hv => ?_)
          rw [mul_div_assoc, Complex.mul_im]
          simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          exact mul_nonpos_of_nonneg_of_nonpos (hw _) (him' v hv).le
        linarith
      obtain ⟨u0, hu0⟩ := Finset.nonempty_iff_ne_empty.mpr hV
      have hneV : mu V (fun e => (w e : ℂ)) z ≠ 0 := by
        obtain ⟨hne', hpos⟩ := hquot u0 hu0
        intro h0
        rw [h0, zero_div, Complex.zero_im] at hpos
        linarith
      refine ⟨hneV, fun u hu => ?_⟩
      obtain ⟨hne', hpos⟩ := hquot u hu
      have hinv : mu (V.erase u) (fun e => (w e : ℂ)) z / mu V (fun e => (w e : ℂ)) z =
          (mu V (fun e => (w e : ℂ)) z / mu (V.erase u) (fun e => (w e : ℂ)) z)⁻¹ := by
        rw [inv_div]
      rw [hinv, Complex.inv_im]
      have hns : 0 < Complex.normSq
          (mu V (fun e => (w e : ℂ)) z / mu (V.erase u) (fun e => (w e : ℂ)) z) :=
        Complex.normSq_pos.mpr (div_ne_zero hneV hne')
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hpos) hns

private lemma mu_complex_conj {α : Type*} [DecidableEq α] (V : Finset α)
    (w : Sym2 α → ℝ) (z : ℂ) :
    mu V (fun e => (w e : ℂ)) (starRingEnd ℂ z) =
      starRingEnd ℂ (mu V (fun e => (w e : ℂ)) z) := by
  unfold mu
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_prod, Complex.conj_ofReal]

private lemma mu_complex_ne_zero_of_im_ne_zero {α : Type*} [DecidableEq α] (V : Finset α)
    (w : Sym2 α → ℝ) (hw : ∀ e, 0 ≤ w e) (z : ℂ) (hz : z.im ≠ 0) :
    mu V (fun e => (w e : ℂ)) z ≠ 0 := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · have hpos' : 0 < (starRingEnd ℂ z).im := by simp; linarith
    have hne := (heilmann_lieb_im w hw (starRingEnd ℂ z) hpos' V.card V le_rfl).1
    rw [mu_complex_conj] at hne
    intro h0; exact hne (by rw [h0, map_zero])
  · exact (heilmann_lieb_im w hw z hpos V.card V le_rfl).1

private noncomputable def matchingPoly {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) : Polynomial ℝ :=
  ∑ E ∈ matchings (Finset.univ : Finset (Fin n ⊕ Fin n)),
    Polynomial.C ((-1 : ℝ) ^ E.card * ∏ e ∈ E, matWeight M e) * Polynomial.X ^ (n - E.card)

private lemma matchingPoly_eval_sq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) (z : ℝ) :
    (matchingPoly M).eval (z ^ 2) =
      mu (Finset.univ : Finset (Fin n ⊕ Fin n)) (matWeight M) z := by
  unfold matchingPoly mu
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl (fun E hE => ?_)
  have hcard : (Finset.univ : Finset (Fin n ⊕ Fin n)).card = 2 * n := by
    simp [Fintype.card_sum]; ring
  have hle : E.card ≤ n := by
    have := two_mul_card_le hE; rw [hcard] at this; omega
  have hexp : (Finset.univ : Finset (Fin n ⊕ Fin n)).card - 2 * E.card = 2 * (n - E.card) := by
    rw [hcard]; omega
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    ← pow_mul, ← hexp]

private lemma matchingPoly_eval_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (matchingPoly M).eval x =
      mu (Finset.univ : Finset (Fin n ⊕ Fin n)) (matWeight M) (Real.sqrt x) := by
  rw [← Real.sq_sqrt hx, matchingPoly_eval_sq, Real.sq_sqrt hx]

private lemma matchingPoly_aeval_complex_sq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) (z : ℂ) :
    Polynomial.aeval (z ^ 2) (matchingPoly M) =
      mu (Finset.univ : Finset (Fin n ⊕ Fin n)) (fun e => (matWeight M e : ℂ)) z := by
  unfold matchingPoly mu
  rw [map_sum]
  refine Finset.sum_congr rfl (fun E hE => ?_)
  have hcard : (Finset.univ : Finset (Fin n ⊕ Fin n)).card = 2 * n := by
    simp [Fintype.card_sum]; ring
  have hle : E.card ≤ n := by
    have := two_mul_card_le hE; rw [hcard] at this; omega
  have hexp : (Finset.univ : Finset (Fin n ⊕ Fin n)).card - 2 * E.card = 2 * (n - E.card) := by
    rw [hcard]; omega
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, ← pow_mul, ← hexp]
  simp only [Complex.coe_algebraMap]
  push_cast
  ring

private lemma matchingPoly_coeff_top {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) :
    (matchingPoly M).coeff n = 1 ∧ ∀ m, n < m → (matchingPoly M).coeff m = 0 := by
  unfold matchingPoly
  have hterm : ∀ m (E : Finset (Sym2 (Fin n ⊕ Fin n))),
      (Polynomial.C ((-1 : ℝ) ^ E.card * ∏ e ∈ E, matWeight M e) * Polynomial.X ^ (n - E.card)).coeff m =
        if m = n - E.card then (-1 : ℝ) ^ E.card * ∏ e ∈ E, matWeight M e else 0 := by
    intro m E
    rw [Polynomial.coeff_C_mul_X_pow]
  constructor
  · rw [Polynomial.finsetSum_coeff]
    have hempty := empty_mem_matchings (Finset.univ : Finset (Fin n ⊕ Fin n))
    rw [← Finset.add_sum_erase _ _ hempty]
    have h0 : (Polynomial.C ((-1 : ℝ) ^ (∅ : Finset (Sym2 (Fin n ⊕ Fin n))).card *
        ∏ e ∈ (∅ : Finset (Sym2 (Fin n ⊕ Fin n))), matWeight M e) *
        Polynomial.X ^ (n - (∅ : Finset (Sym2 (Fin n ⊕ Fin n))).card)).coeff n = 1 := by
      simp
    have hrest : ∑ E ∈ (matchings (Finset.univ : Finset (Fin n ⊕ Fin n))).erase ∅,
        (Polynomial.C ((-1 : ℝ) ^ E.card * ∏ e ∈ E, matWeight M e) *
          Polynomial.X ^ (n - E.card)).coeff n = 0 := by
      refine Finset.sum_eq_zero (fun E hE => ?_)
      rw [hterm]
      have hne : E ≠ ∅ := (mem_erase.mp hE).1
      have hpos : 0 < E.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      by_cases hn0 : n = 0
      · subst hn0
        have h2 := two_mul_card_le (mem_erase.mp hE).2
        rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at h2
        omega
      · have : n ≠ n - E.card := by omega
        simp [this]
    rw [h0, hrest, add_zero]
  · intro m hm
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero (fun E _ => ?_)
    rw [hterm]
    have : m ≠ n - E.card := by omega
    simp [this]

private lemma matchingPoly_monic_natDegree {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) :
    (matchingPoly M).Monic ∧ (matchingPoly M).natDegree = n := by
  obtain ⟨htop, hgt⟩ := matchingPoly_coeff_top M
  have hdeg : (matchingPoly M).natDegree = n := by
    refine le_antisymm ?_ ?_
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      exact hgt
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [htop]; exact one_ne_zero)
  refine ⟨?_, hdeg⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, htop]

private lemma matchingPoly_pos_of_gt_four_mul {n l d : ℕ} (hn : n = l + d) (hd : 2 ≤ d)
    {M : Matrix (Fin n) (Fin n) ℕ} (hM : M ∈ regular n l) {x : ℝ}
    (hx : 4 * ((d : ℝ) - 1) < x) : 0 < (matchingPoly M).eval x := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hx_pos : 0 < x := by linarith
  have hdisc_pos : 0 < x - 4 * ((d : ℝ) - 1) := by linarith
  have hpos_aux : ∀ (u delta : ℝ), 0 < u → u ^ 2 = x → 0 < delta →
      delta ^ 2 = x - 4 * ((d : ℝ) - 1) →
      0 < mu (Finset.univ : Finset (Fin n ⊕ Fin n)) (matWeight M) u := by
    intro u delta hu_pos hu_sq hdelta_pos hdelta_sq
    have hdelta_lt_u : delta < u := by nlinarith
    have hr0_pos : 0 < (u - delta) / (2 * ((d : ℝ) - 1)) := div_pos (by linarith) (by linarith)
    have hfp : u - ((d : ℝ) - 1) * 1 * ((u - delta) / (2 * ((d : ℝ) - 1))) =
        1 / ((u - delta) / (2 * ((d : ℝ) - 1))) := by
      have h1 : u - delta ≠ 0 := by linarith
      have h2 : (d : ℝ) - 1 ≠ 0 := hd1_pos.ne'
      field_simp
      nlinarith
    have h1mr : 0 < 1 - 1 * ((u - delta) / (2 * ((d : ℝ) - 1))) ^ 2 := by
      have h2 : (d : ℝ) - 1 ≠ 0 := hd1_pos.ne'
      have hu_gt2 : 2 < u := by nlinarith
      have hprod : (u - delta) * (u + delta) = 4 * ((d : ℝ) - 1) := by nlinarith
      have hr0_lt1 : (u - delta) / (2 * ((d : ℝ) - 1)) < 1 := by
        rw [div_lt_one (by linarith)]
        nlinarith
      nlinarith
    have hdeg_all : ∀ U : Finset (Fin n ⊕ Fin n), ∀ v ∈ U,
        ((U.erase v).filter (fun y => matWeight M s(v, y) ≠ 0)).card ≤ d := by
      intro U v _
      have hsub : (U.erase v).filter (fun y => matWeight M s(v, y) ≠ 0) ⊆
          ((Finset.univ : Finset (Fin n ⊕ Fin n)).erase v).filter
            (fun y => matWeight M s(v, y) ≠ 0) := by
        intro y hy
        simp only [mem_filter, mem_erase, mem_univ, and_true] at hy ⊢
        exact ⟨hy.1.1, hy.2⟩
      exact (card_le_card hsub).trans (matWeight_deg_eq hn hM v).le
    exact (uniform_tree_bounds d hd (matWeight M) u ((u - delta) / (2 * ((d : ℝ) - 1))) 1
      hr0_pos zero_le_one hfp h1mr (matWeight_vals hM.1) hdeg_all _ Finset.univ le_rfl).1
  rw [matchingPoly_eval_nonneg M hx_pos.le]
  exact hpos_aux (Real.sqrt x) (Real.sqrt (x - 4 * ((d : ℝ) - 1)))
    (Real.sqrt_pos.mpr hx_pos) (Real.sq_sqrt hx_pos.le)
    (Real.sqrt_pos.mpr hdisc_pos) (Real.sq_sqrt hdisc_pos.le)

private lemma natDegree_multiset_prod_X_sub_C' (ms : Multiset ℂ) :
    (ms.map (fun x => Polynomial.X - Polynomial.C x)).prod.natDegree = ms.card := by
  induction ms using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have hm1 : (Polynomial.X - Polynomial.C a).Monic := Polynomial.monic_X_sub_C a
    have hm2 : (s.map (fun x => Polynomial.X - Polynomial.C x)).prod.Monic :=
      Polynomial.monic_multiset_prod_of_monic _ _ (fun x _ => Polynomial.monic_X_sub_C x)
    rw [hm1.natDegree_mul hm2, Polynomial.natDegree_X_sub_C, ih]
    omega

private lemma exists_roots_matchingPoly {n l d : ℕ} (hn : n = l + d) (hd : 2 ≤ d)
    {M : Matrix (Fin n) (Fin n) ℕ} (hM : M ∈ regular n l) :
    ∃ roots : Fin n → ℝ,
      matchingPoly M = ∏ i : Fin n, (Polynomial.X - Polynomial.C (roots i)) ∧
      ∀ i, 0 ≤ roots i ∧ roots i ≤ 4 * ((d : ℝ) - 1) := by
  obtain ⟨hmonic, hdeg⟩ := matchingPoly_monic_natDegree M
  let Pc : Polynomial ℂ := (matchingPoly M).map (algebraMap ℝ ℂ)
  have hmonic_c : Pc.Monic := hmonic.map _
  have hdeg_c : Pc.natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hdeg]
  have hsplits : Pc.Splits := IsAlgClosed.splits Pc
  rw [Polynomial.splits_iff_exists_multiset] at hsplits
  obtain ⟨ms, hms⟩ := hsplits
  rw [hmonic_c.leadingCoeff, map_one, one_mul] at hms
  have hms_card : ms.card = n := by
    have h1 := congrArg Polynomial.natDegree hms
    rw [hdeg_c, natDegree_multiset_prod_X_sub_C'] at h1
    exact h1.symm
  have hroot_prop : ∀ r ∈ ms, r.im = 0 ∧ 0 ≤ r.re ∧ r.re ≤ 4 * ((d : ℝ) - 1) := by
    intro r hr
    have hPr0 : Pc.eval r = 0 := by
      rw [hms, Polynomial.eval_multiset_prod]
      refine Multiset.prod_eq_zero ?_
      exact Multiset.mem_map.mpr ⟨Polynomial.X - Polynomial.C r,
        Multiset.mem_map.mpr ⟨r, hr, rfl⟩, by simp⟩
    have haeval0 : Polynomial.aeval r (matchingPoly M) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      exact hPr0
    have hsq_ex : ∃ z : ℂ, z ^ 2 = r := by
      have hdeg2 : (Polynomial.X ^ 2 - Polynomial.C r : Polynomial ℂ).degree ≠ 0 := by
        rw [Polynomial.degree_X_pow_sub_C (by norm_num : 0 < 2)]; decide
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg2
      refine ⟨z, ?_⟩
      simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C] at hz
      exact sub_eq_zero.mp hz
    obtain ⟨z, rfl⟩ := hsq_ex
    have hmu0 : mu (Finset.univ : Finset (Fin n ⊕ Fin n)) (fun e => (matWeight M e : ℂ)) z = 0 := by
      rwa [matchingPoly_aeval_complex_sq] at haeval0
    have hzim : z.im = 0 := by
      by_contra hne
      exact mu_complex_ne_zero_of_im_ne_zero _ (matWeight M) (matWeight_nonneg hM.1) z hne hmu0
    have hsq_im : (z ^ 2).im = 0 := by simp [sq, Complex.mul_im, hzim]
    have hsq_re : (z ^ 2).re = z.re ^ 2 := by simp [sq, Complex.mul_re, hzim]
    have hre_nn : 0 ≤ (z ^ 2).re := by rw [hsq_re]; exact sq_nonneg _
    have hre_le : (z ^ 2).re ≤ 4 * ((d : ℝ) - 1) := by
      by_contra hgt
      push Not at hgt
      have hval0 : (matchingPoly M).eval ((z ^ 2).re) = 0 := by
        have hcz : z ^ 2 = ((z ^ 2).re : ℂ) := Complex.ext rfl (by simp [hsq_im])
        rw [hcz] at haeval0
        have hmap : Polynomial.aeval ((z ^ 2).re : ℂ) (matchingPoly M) =
            (((matchingPoly M).eval ((z ^ 2).re) : ℝ) : ℂ) := by
          rw [Polynomial.aeval_def, ← Complex.coe_algebraMap, Polynomial.eval₂_at_apply]
        rw [hmap] at haeval0
        exact_mod_cast haeval0
      have hpos := matchingPoly_pos_of_gt_four_mul hn hd hM hgt
      linarith
    exact ⟨hsq_im, hre_nn, hre_le⟩
  have hlen : ms.toList.length = n := by rw [Multiset.length_toList, hms_card]
  let roots : Fin n → ℝ := fun i => (ms.toList.get (i.cast hlen.symm)).re
  refine ⟨roots, ?_, ?_⟩
  · apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
    change Pc = _
    rw [hms, Polynomial.map_prod]
    have hms_eq : ms = (Finset.univ.val).map (fun i : Fin n => (roots i : ℂ)) := by
      have h1 : ms = (ms.toList : Multiset ℂ) := (Multiset.coe_toList ms).symm
      rw [h1]
      have h2 : ms.toList = (List.finRange n).map (fun i : Fin n => (roots i : ℂ)) := by
        refine List.ext_get ?_ ?_
        · simp [hlen]
        · intro k hk1 hk2
          simp only [List.get_eq_getElem, List.getElem_map, List.getElem_finRange]
          have hmem : ms.toList[k] ∈ ms := by
            rw [← Multiset.mem_toList]; exact List.getElem_mem hk1
          have him0 := (hroot_prop _ hmem).1
          apply Complex.ext
          · simp [roots]
          · simpa using him0
      rw [h2]
      simp [Finset.univ, Fintype.elems]
    rw [hms_eq, Multiset.map_map]
    simp [Finset.prod_eq_multiset_prod]
  · intro i
    have hmem : ms.toList.get (i.cast hlen.symm) ∈ ms := by
      rw [← Multiset.mem_toList]; exact List.get_mem _ _
    exact ⟨(hroot_prop _ hmem).2.1, (hroot_prop _ hmem).2.2⟩

/-! ### Section 3: Exact 1st, 2nd, 3rd matching counts and root power sums -/

private lemma prod_X_sub_C_newton {ι : Type*} [DecidableEq ι] (s : Finset ι) (r : ι → ℝ) :
    let P := ∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))
    let e1 := ∑ i ∈ s, r i
    let p2 := ∑ i ∈ s, (r i) ^ 2
    let p3 := ∑ i ∈ s, (r i) ^ 3
    P.coeff s.card = 1 ∧
    (∀ k, s.card < k → P.coeff k = 0) ∧
    (1 ≤ s.card → P.coeff (s.card - 1) = -e1) ∧
    (2 ≤ s.card → 2 * P.coeff (s.card - 2) = e1 ^ 2 - p2) ∧
    (3 ≤ s.card → 6 * P.coeff (s.card - 3) = -(e1 ^ 3 - 3 * e1 * p2 + 2 * p3)) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun k hk => by
        simp only [Finset.card_empty] at hk
        simp [Polynomial.coeff_one, hk.ne'],
      fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩
  | @insert a s ha ih =>
    dsimp only at ih ⊢
    obtain ⟨htop, hgt, hc1, hc2, hc3⟩ := ih
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    set P := ∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))
    set e1 := ∑ i ∈ s, r i
    set p2 := ∑ i ∈ s, (r i) ^ 2
    set p3 := ∑ i ∈ s, (r i) ^ 3
    have hmul : ∀ m, ((Polynomial.X - Polynomial.C (r a)) * P).coeff m =
        (if m = 0 then 0 else P.coeff (m - 1)) - r a * P.coeff m := by
      intro m
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases m with
      | zero => simp
      | succ k => simp [Polynomial.coeff_X_mul]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hmul (s.card + 1)]
      simp [htop, hgt (s.card + 1) (Nat.lt_succ_self _)]
    · intro k hk
      rw [hmul k]
      have hk0 : k ≠ 0 := by omega
      have hk1 : s.card < k - 1 := by omega
      have hk2 : s.card < k := by omega
      simp [hk0, hgt _ hk1, hgt _ hk2]
    · intro _
      rw [Nat.add_sub_cancel, hmul s.card]
      cases hs : s.card with
      | zero =>
        have hse : s = ∅ := card_eq_zero.mp hs
        subst hse
        simp [P, e1]
      | succ m =>
        have hm1 : 1 ≤ s.card := by omega
        have h1 := hc1 hm1
        rw [hs] at htop h1
        rw [Nat.add_sub_cancel] at h1
        simp [htop, h1]; ring
    · intro h2
      have hcard : s.card + 1 - 2 = s.card - 1 := by omega
      rw [hcard, hmul (s.card - 1)]
      have hs1 : 1 ≤ s.card := by omega
      have h1 := hc1 hs1
      by_cases hs2 : 2 ≤ s.card
      · have h2' := hc2 hs2
        have hne : s.card - 1 ≠ 0 := by omega
        have hsub : s.card - 1 - 1 = s.card - 2 := by omega
        rw [if_neg hne, hsub, h1]
        linarith [h2']
      · have hs_eq : s.card = 1 := by omega
        obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hs_eq
        simp [P, e1, p2]
        ring
    · intro h3
      have hcard : s.card + 1 - 3 = s.card - 2 := by omega
      rw [hcard, hmul (s.card - 2)]
      have hs2 : 2 ≤ s.card := by omega
      have h1 := hc1 (by omega)
      have h2' := hc2 hs2
      by_cases hs3 : 3 ≤ s.card
      · have h3' := hc3 hs3
        have hne : s.card - 2 ≠ 0 := by omega
        have hsub : s.card - 2 - 1 = s.card - 3 := by omega
        rw [if_neg hne, hsub]
        have hident : 6 * (P.coeff (s.card - 3) - r a * P.coeff (s.card - 2)) =
            6 * P.coeff (s.card - 3) - 3 * r a * (2 * P.coeff (s.card - 2)) := by ring
        rw [hident, h3', h2']
        ring
      · have hs_eq : s.card = 2 := by omega
        obtain ⟨b, c, hbc, rfl⟩ := Finset.card_eq_two.mp hs_eq
        have hne0 : (({b, c} : Finset ι).card - 2) = 0 := by rw [card_pair hbc]
        rw [hne0, if_pos rfl]
        have hP0 : P.coeff 0 = r b * r c := by
          dsimp only [P]
          rw [Finset.prod_pair hbc, Polynomial.coeff_zero_eq_eval_zero]
          simp
        have hE1 : e1 = r b + r c := Finset.sum_pair hbc
        have hP2 : p2 = (r b) ^ 2 + (r c) ^ 2 := Finset.sum_pair hbc
        have hP3 : p3 = (r b) ^ 3 + (r c) ^ 3 := Finset.sum_pair hbc
        rw [hP0, hE1, hP2, hP3]
        ring

private lemma matchingPoly_coeff_eq_signed_count {n l : ℕ} {M : Matrix (Fin n) (Fin n) ℕ}
    (hM : M ∈ regular n l) (r : ℕ) (hr : r ≤ n) :
    let E0 : Finset (Sym2 (Fin n ⊕ Fin n)) :=
      (Finset.univ.filter (fun p : Fin n × Fin n => M p.1 p.2 = 0)).image
        (fun p => s(Sum.inl p.1, Sum.inr p.2))
    (matchingPoly M).coeff (n - r) =
      (-1 : ℝ) ^ r *
        (((matchings (Finset.univ : Finset (Fin n ⊕ Fin n))).filter
          (fun E => E.card = r ∧ E ⊆ E0)).card : ℝ) := by
  classical
  intro E0
  have hmem_E0 : ∀ e, e ∈ E0 ↔ matWeight M e = 1 := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [E0, mem_image, mem_filter, mem_univ, true_and]
      cases u with
      | inl i =>
        cases v with
        | inl j =>
          simp only [matWeight_inl_inl, zero_ne_one, iff_false]
          rintro ⟨⟨a, b⟩, _, h⟩
          rw [Sym2.eq_iff] at h
          rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp at h2
        | inr j =>
          rw [matWeight_inl_inr]
          constructor
          · rintro ⟨⟨a, b⟩, hab, hEq⟩
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
            · have := Sum.inl.inj h1; have := Sum.inr.inj h2; subst_vars; simp [hab]
            · simp at h1
          · intro h1
            have h0 : M i j = 0 := by
              have : (M i j : ℝ) = 0 := by linarith
              exact_mod_cast this
            exact ⟨(i, j), h0, rfl⟩
      | inr j =>
        cases v with
        | inl i =>
          rw [Sym2.eq_swap, matWeight_inl_inr]
          constructor
          · rintro ⟨⟨a, b⟩, hab, hEq⟩
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
            · have := Sum.inl.inj h1; have := Sum.inr.inj h2; subst_vars; simp [hab]
            · simp at h1
          · intro h1
            have h0 : M i j = 0 := by
              have : (M i j : ℝ) = 0 := by linarith
              exact_mod_cast this
            exact ⟨(i, j), h0, rfl⟩
        | inr i =>
          simp only [matWeight_inr_inr, zero_ne_one, iff_false]
          rintro ⟨⟨a, b⟩, _, h⟩
          rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
  have hprod_eq : ∀ E : Finset (Sym2 (Fin n ⊕ Fin n)),
      ∏ e ∈ E, matWeight M e = if E ⊆ E0 then 1 else 0 := by
    intro E
    split_ifs with hsub
    · exact Finset.prod_eq_one (fun e he => (hmem_E0 e).mp (hsub he))
    · rw [Finset.not_subset] at hsub
      obtain ⟨e, heE, he0⟩ := hsub
      have hw0 : matWeight M e = 0 :=
        (matWeight_vals hM.1 e).resolve_right (fun h1 => he0 ((hmem_E0 e).mpr h1))
      exact Finset.prod_eq_zero heE hw0
  unfold matchingPoly
  rw [Polynomial.finsetSum_coeff]
  have hrew : ∑ E ∈ matchings (Finset.univ : Finset (Fin n ⊕ Fin n)),
      (Polynomial.C ((-1 : ℝ) ^ E.card * ∏ e ∈ E, matWeight M e) *
        Polynomial.X ^ (n - E.card)).coeff (n - r) =
      ∑ E ∈ matchings (Finset.univ : Finset (Fin n ⊕ Fin n)),
        if E.card = r ∧ E ⊆ E0 then (-1 : ℝ) ^ r else 0 := by
    refine Finset.sum_congr rfl (fun E hE => ?_)
    rw [Polynomial.coeff_C_mul_X_pow, hprod_eq]
    have hle : E.card ≤ n := by
      have := two_mul_card_le hE
      rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this
      omega
    have hiff : n - r = n - E.card ↔ E.card = r := by omega
    by_cases h1 : E.card = r
    · rw [if_pos (hiff.mpr h1), h1]
      by_cases h2 : E ⊆ E0 <;> simp [h2]
    · rw [if_neg (fun h => h1 (hiff.mp h)), if_neg (fun h => h1 h.1)]
  rw [hrew, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma regular_zero_row_col {n l d : ℕ} (hn : n = l + d) {M : Matrix (Fin n) (Fin n) ℕ}
    (hM : M ∈ regular n l) :
    (∀ i : Fin n, (Finset.univ.filter (fun j : Fin n => M i j = 0)).card = d) ∧
    (∀ j : Fin n, (Finset.univ.filter (fun i : Fin n => M i j = 0)).card = d) := by
  classical
  constructor
  · intro i
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun j => M i j = 0)
    have h1 : Finset.univ.filter (fun j : Fin n => ¬ M i j = 0) =
        Finset.univ.filter (fun j : Fin n => M i j = 1) := by
      ext j; simp only [mem_filter, mem_univ, true_and]; have := hM.1 i j; omega
    have hsum1 : (Finset.univ.filter (fun j : Fin n => M i j = 1)).card = l := by
      rw [← hM.2.1 i]
      have : ∑ j : Fin n, M i j = ∑ j ∈ Finset.univ.filter (fun j => M i j = 1), 1 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => M i j = 1)]
        have h0 : ∑ j ∈ Finset.univ.filter (fun j => ¬ M i j = 1), M i j = 0 :=
          Finset.sum_eq_zero (fun j hj => by have := hM.1 i j; have := (mem_filter.mp hj).2; omega)
        rw [h0, add_zero]
        exact Finset.sum_congr rfl (fun j hj => (mem_filter.mp hj).2)
      rw [this, Finset.sum_const, smul_eq_mul, mul_one]
    rw [h1, hsum1, Finset.card_univ, Fintype.card_fin] at hpart
    omega
  · intro j
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i => M i j = 0)
    have h1 : Finset.univ.filter (fun i : Fin n => ¬ M i j = 0) =
        Finset.univ.filter (fun i : Fin n => M i j = 1) := by
      ext i; simp only [mem_filter, mem_univ, true_and]; have := hM.1 i j; omega
    have hsum1 : (Finset.univ.filter (fun i : Fin n => M i j = 1)).card = l := by
      rw [← hM.2.2 j]
      have : ∑ i : Fin n, M i j = ∑ i ∈ Finset.univ.filter (fun i => M i j = 1), 1 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => M i j = 1)]
        have h0 : ∑ i ∈ Finset.univ.filter (fun i => ¬ M i j = 1), M i j = 0 :=
          Finset.sum_eq_zero (fun i hi => by have := hM.1 i j; have := (mem_filter.mp hi).2; omega)
        rw [h0, add_zero]
        exact Finset.sum_congr rfl (fun i hi => (mem_filter.mp hi).2)
      rw [this, Finset.sum_const, smul_eq_mul, mul_one]
    rw [h1, hsum1, Finset.card_univ, Fintype.card_fin] at hpart
    omega

private lemma bip_edge_inj {n : ℕ} :
    Function.Injective (fun p : Fin n × Fin n => s(Sum.inl p.1, Sum.inr p.2)) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
  · simp at h1

private lemma bip_edge_disj_iff {n : ℕ} (p q : Fin n × Fin n) :
    (∀ x, x ∈ s(Sum.inl p.1, Sum.inr p.2) → x ∉ s(Sum.inl q.1, Sum.inr q.2)) ↔
      p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
  rcases p with ⟨i₁, j₁⟩; rcases q with ⟨i₂, j₂⟩
  simp only [Sym2.mem_iff]
  constructor
  · intro h
    exact ⟨fun he => h (Sum.inl i₁) (Or.inl rfl) (Or.inl (by rw [he])),
      fun he => h (Sum.inr j₁) (Or.inr rfl) (Or.inr (by rw [he]))⟩
  · rintro ⟨hi, hj⟩ x (rfl | rfl) (h | h)
    · exact hi (Sum.inl.inj h)
    · simp at h
    · simp at h
    · exact hj (Sum.inr.inj h)

private lemma zeroPairs_card {n l d : ℕ} (hn : n = l + d) {M : Matrix (Fin n) (Fin n) ℕ}
    (hM : M ∈ regular n l) :
    (Finset.univ.filter (fun p : Fin n × Fin n => M p.1 p.2 = 0)).card = d * n := by
  classical
  have hrow0 := (regular_zero_row_col hn hM).1
  have h1 : Finset.univ.filter (fun p : Fin n × Fin n => M p.1 p.2 = 0) =
      Finset.univ.biUnion (fun i : Fin n =>
        (Finset.univ.filter (fun j : Fin n => M i j = 0)).image (fun j => (i, j))) := by
    ext ⟨i, j⟩; simp
  rw [h1, Finset.card_biUnion]
  · simp only [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      hrow0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  · intro i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p h₁ h₂
    rcases mem_image.mp h₁ with ⟨_, _, rfl⟩
    rcases mem_image.mp h₂ with ⟨_, _, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm

private lemma matching_count_m1 {n l d : ℕ} (hn : n = l + d) {M : Matrix (Fin n) (Fin n) ℕ}
    (hM : M ∈ regular n l) :
    let E0 : Finset (Sym2 (Fin n ⊕ Fin n)) :=
      (Finset.univ.filter (fun p : Fin n × Fin n => M p.1 p.2 = 0)).image
        (fun p => s(Sum.inl p.1, Sum.inr p.2))
    (((matchings (Finset.univ : Finset (Fin n ⊕ Fin n))).filter
      (fun E => E.card = 1 ∧ E ⊆ E0)).card : ℤ) = (d : ℤ) * n := by
  classical
  intro E0
  have hE0_card : E0.card = d * n := by
    rw [Finset.card_image_of_injective _ bip_edge_inj, zeroPairs_card hn hM]
  have hm1_nat : ((matchings (Finset.univ : Finset (Fin n ⊕ Fin n))).filter
      (fun E => E.card = 1 ∧ E ⊆ E0)).card = d * n := by
    rw [← hE0_card]
    refine (Finset.card_bij (fun e _ => ({e} : Finset (Sym2 (Fin n ⊕ Fin n)))) ?_ ?_ ?_).symm
    · intro e he
      rcases mem_image.mp he with ⟨⟨i, j⟩, _, rfl⟩
      rw [mem_filter, mem_matchings]
      refine ⟨⟨?_, ?_⟩, card_singleton _, singleton_subset_iff.mpr he⟩
      · intro e' he'; rw [mem_singleton.mp he']
        exact ⟨by simp [Sym2.mk_isDiag_iff], fun _ _ => mem_univ _⟩
      · intro e₁ h₁ e₂ h₂ hne; rw [mem_singleton.mp h₁, mem_singleton.mp h₂] at hne
        exact absurd rfl hne
    · intro e₁ _ e₂ _ h; exact singleton_injective h
    · intro E hE
      obtain ⟨_, hc1, hsub⟩ := mem_filter.mp hE
      obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hc1
      exact ⟨e, hsub (mem_singleton_self e), rfl⟩
  exact_mod_cast hm1_nat

private lemma matching_count_m2 {n l d : ℕ} (hn : n = l + d) {M : Matrix (Fin n) (Fin n) ℕ}
    (hM : M ∈ regular n l) :
    let P0 : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => M p.1 p.2 = 0)
    let D2 : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
      (P0 ×ˢ P0).filter (fun q => q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2)
    let E0 : Finset (Sym2 (Fin n ⊕ Fin n)) := P0.image (fun p => s(Sum.inl p.1, Sum.inr p.2))
    D2.card = 2 * ((matchings (Finset.univ : Finset (Fin n ⊕ Fin n))).filter
      (fun E => E.card = 2 ∧ E ⊆ E0)).card ∧
    (D2.card : ℤ) = (d : ℤ) * n * ((d : ℤ) * n - 2 * d + 1) := by
  classical
  intro P0 D2 E0
  obtain ⟨hrow0, hcol0⟩ := regular_zero_row_col hn hM
  have hP0_card : P0.card = d * n := zeroPairs_card hn hM
  constructor
  · let toSet : (Fin n × Fin n) × (Fin n × Fin n) → Finset (Sym2 (Fin n ⊕ Fin n)) :=
      fun q => {s(Sum.inl q.1.1, Sum.inr q.1.2), s(Sum.inl q.2.1, Sum.inr q.2.2)}
    have hmaps : ∀ q ∈ D2, toSet q ∈ (matchings (Finset.univ : Finset (Fin n ⊕ Fin n))).filter
        (fun E => E.card = 2 ∧ E ⊆ E0) := by
      intro ⟨p₁, p₂⟩ hq
      rcases mem_filter.mp hq with ⟨hp12, hne1, hne2⟩
      rcases mem_product.mp hp12 with ⟨hp1, hp2⟩
      have hene : s(Sum.inl p₁.1, Sum.inr p₁.2) ≠ s(Sum.inl p₂.1, Sum.inr p₂.2) :=
        fun h => hne1 (Prod.mk.inj (bip_edge_inj h)).1
      rw [mem_filter, mem_matchings]
      refine ⟨⟨?_, ?_⟩, card_pair hene, ?_⟩
      · intro e he
        rcases mem_insert.mp he with rfl | he'
        · exact ⟨by simp [Sym2.mk_isDiag_iff], fun _ _ => mem_univ _⟩
        · rw [mem_singleton.mp he']; exact ⟨by simp [Sym2.mk_isDiag_iff], fun _ _ => mem_univ _⟩
      · intro e₁ h₁ e₂ h₂ hne x hx₁ hx₂
        rcases mem_insert.mp h₁ with rfl | h₁' <;> rcases mem_insert.mp h₂ with rfl | h₂'
        · exact hne rfl
        · rw [mem_singleton.mp h₂'] at hx₂; exact (bip_edge_disj_iff p₁ p₂).mpr ⟨hne1, hne2⟩ x hx₁ hx₂
        · rw [mem_singleton.mp h₁'] at hx₁
          exact (bip_edge_disj_iff p₂ p₁).mpr ⟨hne1.symm, hne2.symm⟩ x hx₁ hx₂
        · rw [mem_singleton.mp h₁', mem_singleton.mp h₂'] at hne; exact hne rfl
      · intro e he
        rcases mem_insert.mp he with rfl | he'
        · exact mem_image_of_mem _ hp1
        · rw [mem_singleton.mp he']; exact mem_image_of_mem _ hp2
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ E ∈ (matchings (Finset.univ : Finset (Fin n ⊕ Fin n))).filter
        (fun E => E.card = 2 ∧ E ⊆ E0),
        (∑ _ ∈ D2.filter (fun q => toSet q = E), 1) = 2 := by
      intro E hE
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      obtain ⟨hEm, hc2, hsub⟩ := mem_filter.mp hE
      obtain ⟨e₁, e₂, hene, rfl⟩ := Finset.card_eq_two.mp hc2
      obtain ⟨p₁, hp₁, rfl⟩ := mem_image.mp (hsub (mem_insert_self _ _))
      obtain ⟨p₂, hp₂, rfl⟩ := mem_image.mp (hsub (mem_insert_of_mem (mem_singleton_self _)))
      have hd12 : p₁.1 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2 :=
        (bip_edge_disj_iff p₁ p₂).mp ((mem_matchings.mp hEm).2 _ (mem_insert_self _ _) _
          (mem_insert_of_mem (mem_singleton_self _)) hene)
      have hset : D2.filter (fun q => toSet q = {s(Sum.inl p₁.1, Sum.inr p₁.2),
          s(Sum.inl p₂.1, Sum.inr p₂.2)}) = {(p₁, p₂), (p₂, p₁)} := by
        ext ⟨q₁, q₂⟩
        simp only [mem_filter, mem_insert, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hqD, hEq⟩
          have hq1_mem : s(Sum.inl q₁.1, Sum.inr q₁.2) ∈
              ({s(Sum.inl p₁.1, Sum.inr p₁.2), s(Sum.inl p₂.1, Sum.inr p₂.2)} : Finset _) :=
            hEq ▸ mem_insert_self _ _
          have hq2_mem : s(Sum.inl q₂.1, Sum.inr q₂.2) ∈
              ({s(Sum.inl p₁.1, Sum.inr p₁.2), s(Sum.inl p₂.1, Sum.inr p₂.2)} : Finset _) :=
            hEq ▸ mem_insert_of_mem (mem_singleton_self _)
          have hqne : q₁ ≠ q₂ := fun h => (mem_filter.mp hqD).2.1 (congrArg Prod.fst h)
          rcases mem_insert.mp hq1_mem with h1 | h1
          · have hq1 := bip_edge_inj h1
            rcases mem_insert.mp hq2_mem with h2 | h2
            · exact absurd (hq1.trans (bip_edge_inj h2).symm) hqne
            · exact Or.inl ⟨hq1, bip_edge_inj (mem_singleton.mp h2)⟩
          · have hq1 := bip_edge_inj (mem_singleton.mp h1)
            rcases mem_insert.mp hq2_mem with h2 | h2
            · exact Or.inr ⟨hq1, bip_edge_inj h2⟩
            · exact absurd (hq1.trans (bip_edge_inj (mem_singleton.mp h2)).symm) hqne
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp₁, hp₂⟩, hd12⟩, rfl⟩
          · exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp₂, hp₁⟩, hd12.1.symm, hd12.2.symm⟩,
              Finset.pair_comm _ _⟩
      rw [hset, card_pair (fun h => hd12.1 (congrArg Prod.fst (Prod.mk.inj h).1))]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  · have hdisj1_card : ∀ p₁ ∈ P0,
        ((P0.filter (fun p₂ => p₁.1 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2)).card : ℤ) = (d : ℤ) * n - 2 * d + 1 := by
      intro ⟨i₁, j₁⟩ hp₁
      let A := P0.filter (fun p => p.1 = i₁)
      let B := P0.filter (fun p => p.2 = j₁)
      have hA_card : A.card = d := by
        have hA : A = (Finset.univ.filter (fun j : Fin n => M i₁ j = 0)).image (fun j => (i₁, j)) := by
          ext ⟨i, j⟩; simp only [A, P0, mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨hM0, rfl⟩; exact ⟨j, hM0, rfl, rfl⟩
          · rintro ⟨j', hM0, rfl, rfl⟩; exact ⟨hM0, rfl⟩
        rw [hA, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hrow0 i₁]
      have hB_card : B.card = d := by
        have hB : B = (Finset.univ.filter (fun i : Fin n => M i j₁ = 0)).image (fun i => (i, j₁)) := by
          ext ⟨i, j⟩; simp only [B, P0, mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨hM0, rfl⟩; exact ⟨i, hM0, rfl, rfl⟩
          · rintro ⟨i', hM0, rfl, rfl⟩; exact ⟨hM0, rfl⟩
        rw [hB, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hcol0 j₁]
      have hAB_card : (A ∩ B).card = 1 := by
        have hAB : A ∩ B = {(i₁, j₁)} := by
          ext ⟨i, j⟩; simp only [A, B, mem_inter, mem_filter, mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩; exact ⟨rfl, rfl⟩
          · rintro ⟨rfl, rfl⟩; exact ⟨⟨hp₁, rfl⟩, ⟨hp₁, rfl⟩⟩
        rw [hAB, card_singleton]
      have hcompl : (P0.filter (fun p => i₁ ≠ p.1 ∧ j₁ ≠ p.2)).card + (A ∪ B).card = P0.card := by
        have h1 := Finset.card_filter_add_card_filter_not (s := P0) (p := fun p => i₁ ≠ p.1 ∧ j₁ ≠ p.2)
        have h2 : P0.filter (fun p => ¬ (i₁ ≠ p.1 ∧ j₁ ≠ p.2)) = A ∪ B := by
          ext ⟨i, j⟩; simp only [A, B, mem_filter, mem_union]; tauto
        rw [h2] at h1; exact h1
      have hunion := Finset.card_union_add_card_inter A B
      dsimp only
      omega
    have h1 : D2 = P0.biUnion (fun p₁ => (P0.filter (fun p₂ => p₁.1 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2)).image
        (fun p₂ => (p₁, p₂))) := by
      ext ⟨p₁, p₂⟩; simp [D2, mem_filter, mem_product, mem_biUnion, mem_image]; tauto
    rw [h1, Finset.card_biUnion]
    · push_cast
      have hterm : ∀ p₁ ∈ P0,
          (((P0.filter (fun p₂ => p₁.1 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2)).image (fun p₂ => (p₁, p₂))).card : ℤ) =
          (d : ℤ) * n - 2 * d + 1 := by
        intro p₁ hp₁
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
        exact hdisj1_card p₁ hp₁
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hP0_card]
      push_cast; ring
    · intro p₁ _ p₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro q h₁ h₂
      rcases mem_image.mp h₁ with ⟨_, _, rfl⟩
      rcases mem_image.mp h₂ with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm

private lemma card_six_ordered_triples {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({((a, b), c), ((a, c), b), ((b, a), c), ((b, c), a), ((c, a), b), ((c, b), a)} :
      Finset ((α × α) × α)).card = 6 := by
  rw [card_insert_of_notMem (by simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm])]
  rw [card_insert_of_notMem (by simp [hab, hac, hbc, hac.symm, hbc.symm])]
  rw [card_insert_of_notMem (by simp [hbc, hac.symm, hbc.symm])]
  rw [card_insert_of_notMem (by simp [hab, hac.symm, hbc, hbc.symm])]
  rw [card_insert_of_notMem (by simp [hab])]
  rw [card_singleton]

private lemma finset_triple_perm {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, c, b} : Finset α) = {a, b, c} ∧
    ({b, a, c} : Finset α) = {a, b, c} ∧
    ({b, c, a} : Finset α) = {a, b, c} ∧
    ({c, a, b} : Finset α) = {a, b, c} ∧
    ({c, b, a} : Finset α) = {a, b, c} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (ext x; simp only [mem_insert, mem_singleton]; tauto)

private lemma matching_count_m3_eq_D3 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) :
    let P0 : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => M p.1 p.2 = 0)
    let D2 : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
      (P0 ×ˢ P0).filter (fun q => q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2)
    let D3 : Finset (((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n)) :=
      (D2 ×ˢ P0).filter (fun t => t.1.1.1 ≠ t.2.1 ∧ t.1.1.2 ≠ t.2.2 ∧
        t.1.2.1 ≠ t.2.1 ∧ t.1.2.2 ≠ t.2.2)
    let E0 : Finset (Sym2 (Fin n ⊕ Fin n)) := P0.image (fun p => s(Sum.inl p.1, Sum.inr p.2))
    D3.card = 6 * ((matchings (Finset.univ : Finset (Fin n ⊕ Fin n))).filter
      (fun E => E.card = 3 ∧ E ⊆ E0)).card := by
  classical
  intro P0 D2 D3 E0
  let toSet3 : ((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n) →
      Finset (Sym2 (Fin n ⊕ Fin n)) := fun t =>
    {s(Sum.inl t.1.1.1, Sum.inr t.1.1.2), s(Sum.inl t.1.2.1, Sum.inr t.1.2.2),
     s(Sum.inl t.2.1, Sum.inr t.2.2)}
  have hmaps3 : ∀ t ∈ D3, toSet3 t ∈ (matchings (Finset.univ : Finset (Fin n ⊕ Fin n))).filter
      (fun E => E.card = 3 ∧ E ⊆ E0) := by
    intro ⟨⟨p₁, p₂⟩, p₃⟩ ht
    rcases mem_filter.mp ht with ⟨htp, h13a, h13b, h23a, h23b⟩
    rcases mem_product.mp htp with ⟨hp12D, hp3⟩
    rcases mem_filter.mp hp12D with ⟨hp12P, h12a, h12b⟩
    rcases mem_product.mp hp12P with ⟨hp1, hp2⟩
    have he12 : s(Sum.inl p₁.1, Sum.inr p₁.2) ≠ s(Sum.inl p₂.1, Sum.inr p₂.2) :=
      fun h => h12a (Prod.mk.inj (bip_edge_inj h)).1
    have he13 : s(Sum.inl p₁.1, Sum.inr p₁.2) ≠ s(Sum.inl p₃.1, Sum.inr p₃.2) :=
      fun h => h13a (Prod.mk.inj (bip_edge_inj h)).1
    have he23 : s(Sum.inl p₂.1, Sum.inr p₂.2) ≠ s(Sum.inl p₃.1, Sum.inr p₃.2) :=
      fun h => h23a (Prod.mk.inj (bip_edge_inj h)).1
    rw [mem_filter, mem_matchings]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro e he
      simp only [toSet3, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> exact ⟨by simp [Sym2.mk_isDiag_iff], fun _ _ => mem_univ _⟩
    · intro e₁ h₁ e₂ h₂ hne x hx₁ hx₂
      simp only [toSet3, mem_insert, mem_singleton] at h₁ h₂
      rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl
      · exact hne rfl
      · exact (bip_edge_disj_iff p₁ p₂).mpr ⟨h12a, h12b⟩ x hx₁ hx₂
      · exact (bip_edge_disj_iff p₁ p₃).mpr ⟨h13a, h13b⟩ x hx₁ hx₂
      · exact (bip_edge_disj_iff p₂ p₁).mpr ⟨h12a.symm, h12b.symm⟩ x hx₁ hx₂
      · exact hne rfl
      · exact (bip_edge_disj_iff p₂ p₃).mpr ⟨h23a, h23b⟩ x hx₁ hx₂
      · exact (bip_edge_disj_iff p₃ p₁).mpr ⟨h13a.symm, h13b.symm⟩ x hx₁ hx₂
      · exact (bip_edge_disj_iff p₃ p₂).mpr ⟨h23a.symm, h23b.symm⟩ x hx₁ hx₂
      · exact hne rfl
    · dsimp only [toSet3]
      rw [card_insert_of_notMem, card_pair he23]
      simp [he12, he13]
    · intro e he
      simp only [toSet3, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact mem_image_of_mem _ hp1
      · exact mem_image_of_mem _ hp2
      · exact mem_image_of_mem _ hp3
  rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps3]
  have hfib3 : ∀ E ∈ (matchings (Finset.univ : Finset (Fin n ⊕ Fin n))).filter
      (fun E => E.card = 3 ∧ E ⊆ E0),
      (∑ _ ∈ D3.filter (fun t => toSet3 t = E), 1) = 6 := by
    intro E hE
    rw [Finset.sum_const, smul_eq_mul, mul_one]
    obtain ⟨hEm, hc3, hsub⟩ := mem_filter.mp hE
    obtain ⟨e₁, e₂, e₃, he12, he13, he23, rfl⟩ := Finset.card_eq_three.mp hc3
    have he1_in : e₁ ∈ E0 := hsub (by simp)
    have he2_in : e₂ ∈ E0 := hsub (by simp)
    have he3_in : e₃ ∈ E0 := hsub (by simp)
    obtain ⟨p₁, hp₁, rfl⟩ := mem_image.mp he1_in
    obtain ⟨p₂, hp₂, rfl⟩ := mem_image.mp he2_in
    obtain ⟨p₃, hp₃, rfl⟩ := mem_image.mp he3_in
    have hd12 : p₁.1 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2 :=
      (bip_edge_disj_iff p₁ p₂).mp ((mem_matchings.mp hEm).2 _ (by simp) _ (by simp) he12)
    have hd13 : p₁.1 ≠ p₃.1 ∧ p₁.2 ≠ p₃.2 :=
      (bip_edge_disj_iff p₁ p₃).mp ((mem_matchings.mp hEm).2 _ (by simp) _ (by simp) he13)
    have hd23 : p₂.1 ≠ p₃.1 ∧ p₂.2 ≠ p₃.2 :=
      (bip_edge_disj_iff p₂ p₃).mp ((mem_matchings.mp hEm).2 _ (by simp) _ (by simp) he23)
    have hset : D3.filter (fun t => toSet3 t =
          {s(Sum.inl p₁.1, Sum.inr p₁.2), s(Sum.inl p₂.1, Sum.inr p₂.2),
           s(Sum.inl p₃.1, Sum.inr p₃.2)}) =
        {((p₁, p₂), p₃), ((p₁, p₃), p₂), ((p₂, p₁), p₃),
         ((p₂, p₃), p₁), ((p₃, p₁), p₂), ((p₃, p₂), p₁)} := by
      ext ⟨⟨q₁, q₂⟩, q₃⟩
      constructor
      · intro h
        rcases mem_filter.mp h with ⟨htD, hEq⟩
        have hne12 : q₁ ≠ q₂ := fun h' =>
          (mem_filter.mp (mem_product.mp (mem_filter.mp htD).1).1).2.1 (congrArg Prod.fst h')
        have hne13 : q₁ ≠ q₃ := fun h' => (mem_filter.mp htD).2.1 (congrArg Prod.fst h')
        have hne23 : q₂ ≠ q₃ := fun h' => (mem_filter.mp htD).2.2.2.1 (congrArg Prod.fst h')
        have hmem_of : ∀ q : Fin n × Fin n, s(Sum.inl q.1, Sum.inr q.2) ∈ toSet3 ((q₁, q₂), q₃) →
            q = p₁ ∨ q = p₂ ∨ q = p₃ := by
          intro q hq
          rw [hEq] at hq
          simp only [mem_insert, mem_singleton] at hq
          rcases hq with h' | h' | h'
          · exact Or.inl (bip_edge_inj h')
          · exact Or.inr (Or.inl (bip_edge_inj h'))
          · exact Or.inr (Or.inr (bip_edge_inj h'))
        have hm1 := hmem_of q₁ (by simp [toSet3])
        have hm2 := hmem_of q₂ (by simp [toSet3])
        have hm3 := hmem_of q₃ (by simp [toSet3])
        simp only [mem_insert, mem_singleton, Prod.mk.injEq]
        rcases hm1 with rfl | rfl | rfl
        · rcases hm2 with h2 | rfl | rfl
          · exact absurd h2.symm hne12
          · rcases hm3 with h3 | h3 | rfl
            · exact absurd h3.symm hne13
            · exact absurd h3.symm hne23
            · exact Or.inl ⟨⟨rfl, rfl⟩, rfl⟩
          · rcases hm3 with h3 | rfl | h3
            · exact absurd h3.symm hne13
            · exact Or.inr (Or.inl ⟨⟨rfl, rfl⟩, rfl⟩)
            · exact absurd h3.symm hne23
        · rcases hm2 with rfl | h2 | rfl
          · rcases hm3 with h3 | h3 | rfl
            · exact absurd h3.symm hne23
            · exact absurd h3.symm hne13
            · exact Or.inr (Or.inr (Or.inl ⟨⟨rfl, rfl⟩, rfl⟩))
          · exact absurd h2.symm hne12
          · rcases hm3 with rfl | h3 | h3
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨rfl, rfl⟩, rfl⟩)))
            · exact absurd h3.symm hne13
            · exact absurd h3.symm hne23
        · rcases hm2 with rfl | rfl | h2
          · rcases hm3 with h3 | rfl | h3
            · exact absurd h3.symm hne23
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨rfl, rfl⟩, rfl⟩))))
            · exact absurd h3.symm hne13
          · rcases hm3 with rfl | h3 | h3
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨rfl, rfl⟩, rfl⟩))))
            · exact absurd h3.symm hne23
            · exact absurd h3.symm hne13
          · exact absurd h2.symm hne12
      · intro h
        simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h
        rw [mem_filter]
        rcases h with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ |
                      ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
        · exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp₁, hp₂⟩, hd12⟩, hp₃⟩,
            hd13.1, hd13.2, hd23.1, hd23.2⟩, rfl⟩
        · exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp₁, hp₃⟩, hd13⟩, hp₂⟩,
            hd12.1, hd12.2, hd23.1.symm, hd23.2.symm⟩, (finset_triple_perm _ _ _).1⟩
        · exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp₂, hp₁⟩, hd12.1.symm, hd12.2.symm⟩, hp₃⟩,
            hd23.1, hd23.2, hd13.1, hd13.2⟩, (finset_triple_perm _ _ _).2.1⟩
        · exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp₂, hp₃⟩, hd23⟩, hp₁⟩,
            hd12.1.symm, hd12.2.symm, hd13.1.symm, hd13.2.symm⟩, (finset_triple_perm _ _ _).2.2.1⟩
        · exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp₃, hp₁⟩, hd13.1.symm, hd13.2.symm⟩, hp₂⟩,
            hd23.1.symm, hd23.2.symm, hd12.1, hd12.2⟩, (finset_triple_perm _ _ _).2.2.2.1⟩
        · exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp₃, hp₂⟩, hd23.1.symm, hd23.2.symm⟩, hp₁⟩,
            hd13.1.symm, hd13.2.symm, hd12.1.symm, hd12.2.symm⟩, (finset_triple_perm _ _ _).2.2.2.2⟩
    have hp12 : p₁ ≠ p₂ := fun h => hd12.1 (congrArg Prod.fst h)
    have hp13 : p₁ ≠ p₃ := fun h => hd13.1 (congrArg Prod.fst h)
    have hp23 : p₂ ≠ p₃ := fun h => hd23.1 (congrArg Prod.fst h)
    rw [hset]
    exact card_six_ordered_triples hp12 hp13 hp23
  rw [Finset.sum_congr rfl hfib3, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma matching_count_D3_val {n l d : ℕ} (hn : n = l + d) {M : Matrix (Fin n) (Fin n) ℕ}
    (hM : M ∈ regular n l) :
    let P0 : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => M p.1 p.2 = 0)
    let D2 : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
      (P0 ×ˢ P0).filter (fun q => q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2)
    let D3 : Finset (((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n)) :=
      (D2 ×ˢ P0).filter (fun t => t.1.1.1 ≠ t.2.1 ∧ t.1.1.2 ≠ t.2.2 ∧
        t.1.2.1 ≠ t.2.1 ∧ t.1.2.2 ≠ t.2.2)
    (D3.card : ℤ) = (D2.card : ℤ) * ((d : ℤ) * n - 4 * d + 2) +
      2 * (d : ℤ) * n * ((d : ℤ) - 1) ^ 2 := by
  classical
  intro P0 D2 D3
  obtain ⟨hrow0, hcol0⟩ := regular_zero_row_col hn hM
  have hP0_card : P0.card = d * n := zeroPairs_card hn hM
  have hdisj2_card : ∀ q ∈ D2,
      ((P0.filter (fun p₃ => q.1.1 ≠ p₃.1 ∧ q.1.2 ≠ p₃.2 ∧ q.2.1 ≠ p₃.1 ∧ q.2.2 ≠ p₃.2)).card : ℤ) =
        ((d : ℤ) * n - 4 * d + 2) +
        (if M q.1.1 q.2.2 = 0 then 1 else 0) +
        (if M q.2.1 q.1.2 = 0 then 1 else 0) := by
    intro ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩ hq
    rcases mem_filter.mp hq with ⟨hp12, hi12, hj12⟩
    rcases mem_product.mp hp12 with ⟨hp1, hp2⟩
    let A := P0.filter (fun p => p.1 = i₁ ∨ p.1 = i₂)
    let B := P0.filter (fun p => p.2 = j₁ ∨ p.2 = j₂)
    have hA_card : A.card = 2 * d := by
      have hA : A = P0.filter (fun p => p.1 = i₁) ∪ P0.filter (fun p => p.1 = i₂) := by
        ext p; simp [A, mem_union, mem_filter]; tauto
      have hdis : Disjoint (P0.filter (fun p => p.1 = i₁)) (P0.filter (fun p => p.1 = i₂)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact hi12 ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      have hc : ∀ i : Fin n, (P0.filter (fun p => p.1 = i)).card = d := fun i => by
        have h : P0.filter (fun p => p.1 = i) =
            (Finset.univ.filter (fun j : Fin n => M i j = 0)).image (fun j => (i, j)) := by
          ext ⟨a, b⟩; simp only [P0, mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨hM0, rfl⟩; exact ⟨b, hM0, rfl, rfl⟩
          · rintro ⟨b', hM0, rfl, rfl⟩; exact ⟨hM0, rfl⟩
        rw [h, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hrow0 i]
      rw [hA, Finset.card_union_of_disjoint hdis, hc i₁, hc i₂]; omega
    have hB_card : B.card = 2 * d := by
      have hB : B = P0.filter (fun p => p.2 = j₁) ∪ P0.filter (fun p => p.2 = j₂) := by
        ext p; simp [B, mem_union, mem_filter]; tauto
      have hdis : Disjoint (P0.filter (fun p => p.2 = j₁)) (P0.filter (fun p => p.2 = j₂)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact hj12 ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      have hc : ∀ j : Fin n, (P0.filter (fun p => p.2 = j)).card = d := fun j => by
        have h : P0.filter (fun p => p.2 = j) =
            (Finset.univ.filter (fun i : Fin n => M i j = 0)).image (fun i => (i, j)) := by
          ext ⟨a, b⟩; simp only [P0, mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨hM0, rfl⟩; exact ⟨a, hM0, rfl, rfl⟩
          · rintro ⟨a', hM0, rfl, rfl⟩; exact ⟨hM0, rfl⟩
        rw [h, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hcol0 j]
      rw [hB, Finset.card_union_of_disjoint hdis, hc j₁, hc j₂]; omega
    have hAB_card : ((A ∩ B).card : ℤ) = 2 + (if M i₁ j₂ = 0 then 1 else 0) +
        (if M i₂ j₁ = 0 then 1 else 0) := by
      let S4 : Finset (Fin n × Fin n) := {(i₁, j₁), (i₂, j₂), (i₁, j₂), (i₂, j₁)}
      have hAB_eq : A ∩ B = S4.filter (fun p => M p.1 p.2 = 0) := by
        ext ⟨i, j⟩
        simp only [A, B, S4, P0, mem_inter, mem_filter, mem_univ, true_and, mem_insert,
          mem_singleton, Prod.mk.injEq]
        tauto
      rw [hAB_eq]
      have hM11 : M i₁ j₁ = 0 := (mem_filter.mp hp1).2
      have hM22 : M i₂ j₂ = 0 := (mem_filter.mp hp2).2
      dsimp only [S4]
      rw [Finset.filter_insert, if_pos hM11, Finset.filter_insert, if_pos hM22,
        Finset.filter_insert, Finset.filter_singleton]
      have hnot1 : (i₁, j₁) ∉ insert (i₂, j₂) (if M i₁ j₂ = 0 then insert (i₁, j₂)
          (if M i₂ j₁ = 0 then {(i₂, j₁)} else (∅ : Finset (Fin n × Fin n)))
          else if M i₂ j₁ = 0 then {(i₂, j₁)} else (∅ : Finset (Fin n × Fin n))) := by
        split_ifs <;> simp [hi12, hj12]
      have hnot2 : (i₂, j₂) ∉ (if M i₁ j₂ = 0 then insert (i₁, j₂)
          (if M i₂ j₁ = 0 then {(i₂, j₁)} else (∅ : Finset (Fin n × Fin n)))
          else if M i₂ j₁ = 0 then {(i₂, j₁)} else (∅ : Finset (Fin n × Fin n))) := by
        split_ifs <;> simp [hi12.symm, hj12.symm]
      rw [card_insert_of_notMem hnot1, card_insert_of_notMem hnot2]
      split_ifs with h12 h21
      · rw [card_insert_of_notMem (by simp [hi12]), card_singleton]; norm_num
      · simp
      · simp
      · simp
    have hcompl : (P0.filter (fun p => i₁ ≠ p.1 ∧ j₁ ≠ p.2 ∧ i₂ ≠ p.1 ∧ j₂ ≠ p.2)).card +
        (A ∪ B).card = P0.card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := P0)
        (p := fun p => i₁ ≠ p.1 ∧ j₁ ≠ p.2 ∧ i₂ ≠ p.1 ∧ j₂ ≠ p.2)
      have h2 : P0.filter (fun p => ¬ (i₁ ≠ p.1 ∧ j₁ ≠ p.2 ∧ i₂ ≠ p.1 ∧ j₂ ≠ p.2)) = A ∪ B := by
        ext ⟨i, j⟩; simp only [A, B, mem_filter, mem_union]; tauto
      rw [h2] at h1; exact h1
    have hunion := Finset.card_union_add_card_inter A B
    have hP0_z : (P0.card : ℤ) = (d : ℤ) * n := by exact_mod_cast hP0_card
    have hA_z : (A.card : ℤ) = 2 * d := by exact_mod_cast hA_card
    have hB_z : (B.card : ℤ) = 2 * d := by exact_mod_cast hB_card
    dsimp only
    omega
  have hcross1 : ∑ q ∈ D2, (if M q.1.1 q.2.2 = 0 then (1 : ℤ) else 0) =
      (d : ℤ) * n * ((d : ℤ) - 1) ^ 2 := by
    have h1 : (∑ q ∈ D2, if M q.1.1 q.2.2 = 0 then (1 : ℤ) else 0) =
        ((D2.filter (fun q => M q.1.1 q.2.2 = 0)).card : ℤ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1]
    let S := P0.biUnion (fun p =>
      (((Finset.univ.filter (fun j₁ : Fin n => M p.1 j₁ = 0)).erase p.2) ×ˢ
       ((Finset.univ.filter (fun i₂ : Fin n => M i₂ p.2 = 0)).erase p.1)).image
        (fun x => ((p.1, x.1), (x.2, p.2))))
    have hSeq : D2.filter (fun q => M q.1.1 q.2.2 = 0) = S := by
      ext ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩
      simp only [S, D2, P0, mem_filter, mem_product, mem_biUnion, mem_image, mem_erase,
        mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, hi, hj⟩, h12⟩
        exact ⟨(i₁, j₂), h12, (j₁, i₂), ⟨⟨hj, h1⟩, ⟨hi.symm, h2⟩⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      · rintro ⟨⟨a, b⟩, hab, ⟨j', i'⟩, ⟨⟨hj', h1'⟩, ⟨hi', h2'⟩⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        exact ⟨⟨⟨h1', h2'⟩, hi'.symm, hj'⟩, hab⟩
    rw [hSeq, Finset.card_biUnion]
    · push_cast
      have hterm : ∀ p ∈ P0,
          (((((Finset.univ.filter (fun j₁ : Fin n => M p.1 j₁ = 0)).erase p.2) ×ˢ
             ((Finset.univ.filter (fun i₂ : Fin n => M i₂ p.2 = 0)).erase p.1)).image
            (fun x => ((p.1, x.1), (x.2, p.2)))).card : ℤ) = ((d : ℤ) - 1) ^ 2 := by
        intro ⟨i, j⟩ hp
        have hMij : M i j = 0 := (mem_filter.mp hp).2
        rw [Finset.card_image_of_injective _ (fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by
          have := Prod.mk.inj h
          exact Prod.ext (Prod.mk.inj this.1).2 (Prod.mk.inj this.2).1)]
        rw [Finset.card_product]
        have hj_in : j ∈ Finset.univ.filter (fun j₁ : Fin n => M i j₁ = 0) :=
          mem_filter.mpr ⟨mem_univ j, hMij⟩
        have hi_in : i ∈ Finset.univ.filter (fun i₂ : Fin n => M i₂ j = 0) :=
          mem_filter.mpr ⟨mem_univ i, hMij⟩
        have hc1 : ((Finset.univ.filter (fun j₁ : Fin n => M i j₁ = 0)).erase j).card + 1 = d := by
          rw [card_erase_add_one hj_in, hrow0 i]
        have hc2 : ((Finset.univ.filter (fun i₂ : Fin n => M i₂ j = 0)).erase i).card + 1 = d := by
          rw [card_erase_add_one hi_in, hcol0 j]
        have hz1 : (((Finset.univ.filter (fun j₁ : Fin n => M i j₁ = 0)).erase j).card : ℤ) =
            (d : ℤ) - 1 := by omega
        have hz2 : (((Finset.univ.filter (fun i₂ : Fin n => M i₂ j = 0)).erase i).card : ℤ) =
            (d : ℤ) - 1 := by omega
        push_cast; rw [hz1, hz2]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hP0_card]
      push_cast; ring
    · intro p₁ _ p₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro q h₁ h₂
      rcases mem_image.mp h₁ with ⟨_, _, rfl⟩
      rcases mem_image.mp h₂ with ⟨_, _, hEq⟩
      have hfst := (Prod.mk.inj (Prod.mk.inj hEq).1).1
      have hsnd := (Prod.mk.inj (Prod.mk.inj hEq).2).2
      exact hne (Prod.ext hfst.symm hsnd.symm)
  have hcross2 : ∑ q ∈ D2, (if M q.2.1 q.1.2 = 0 then (1 : ℤ) else 0) =
      (d : ℤ) * n * ((d : ℤ) - 1) ^ 2 := by
    rw [← hcross1]
    refine Finset.sum_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_ ?_
    · intro ⟨p₁, p₂⟩ hq
      rcases mem_filter.mp hq with ⟨hp12, hi, hj⟩
      rcases mem_product.mp hp12 with ⟨hp1, hp2⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hp2, hp1⟩, hi.symm, hj.symm⟩
    · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
      have := Prod.mk.inj h; exact Prod.ext this.2 this.1
    · intro ⟨p₁, p₂⟩ hq
      rcases mem_filter.mp hq with ⟨hp12, hi, hj⟩
      rcases mem_product.mp hp12 with ⟨hp1, hp2⟩
      exact ⟨(p₂, p₁), mem_filter.mpr ⟨mem_product.mpr ⟨hp2, hp1⟩, hi.symm, hj.symm⟩, rfl⟩
    · intro ⟨p₁, p₂⟩ _; rfl
  have h1 : D3 = D2.biUnion (fun q =>
      (P0.filter (fun p₃ => q.1.1 ≠ p₃.1 ∧ q.1.2 ≠ p₃.2 ∧ q.2.1 ≠ p₃.1 ∧ q.2.2 ≠ p₃.2)).image
        (fun p₃ => (q, p₃))) := by
    ext ⟨q, p₃⟩; simp [D3, mem_filter, mem_product, mem_biUnion, mem_image]; tauto
  rw [h1, Finset.card_biUnion]
  · push_cast
    have hterm : ∀ q ∈ D2,
        (((P0.filter (fun p₃ => q.1.1 ≠ p₃.1 ∧ q.1.2 ≠ p₃.2 ∧ q.2.1 ≠ p₃.1 ∧ q.2.2 ≠ p₃.2)).image
          (fun p₃ => (q, p₃))).card : ℤ) =
        ((d : ℤ) * n - 4 * d + 2) + (if M q.1.1 q.2.2 = 0 then 1 else 0) +
          (if M q.2.1 q.1.2 = 0 then 1 else 0) := by
      intro q hq
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      exact hdisj2_card q hq
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, hcross1, hcross2]
    ring
  · intro q₁ _ q₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro t h₁ h₂
    rcases mem_image.mp h₁ with ⟨_, _, rfl⟩
    rcases mem_image.mp h₂ with ⟨_, _, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm

private lemma matching_counts_exact {n l d : ℕ} (hn : n = l + d) {M : Matrix (Fin n) (Fin n) ℕ}
    (hM : M ∈ regular n l) :
    let E0 : Finset (Sym2 (Fin n ⊕ Fin n)) :=
      (Finset.univ.filter (fun p : Fin n × Fin n => M p.1 p.2 = 0)).image
        (fun p => s(Sum.inl p.1, Sum.inr p.2))
    let m1 : ℤ := (((matchings (Finset.univ : Finset (Fin n ⊕ Fin n))).filter
      (fun E => E.card = 1 ∧ E ⊆ E0)).card : ℤ)
    let m2 : ℤ := (((matchings (Finset.univ : Finset (Fin n ⊕ Fin n))).filter
      (fun E => E.card = 2 ∧ E ⊆ E0)).card : ℤ)
    let m3 : ℤ := (((matchings (Finset.univ : Finset (Fin n ⊕ Fin n))).filter
      (fun E => E.card = 3 ∧ E ⊆ E0)).card : ℤ)
    m1 = (d : ℤ) * n ∧
    2 * m2 = (d : ℤ) * n * ((d : ℤ) * n - 2 * d + 1) ∧
    6 * m3 = 2 * m2 * ((d : ℤ) * n - 4 * d + 2) + 2 * (d : ℤ) * n * ((d : ℤ) - 1) ^ 2 := by
  intro E0 m1 m2 m3
  obtain ⟨hD2_eq, hD2_val⟩ := matching_count_m2 hn hM
  have hD3_eq := matching_count_m3_eq_D3 M
  have hD3_val := matching_count_D3_val hn hM
  dsimp only at hD3_eq hD3_val
  refine ⟨matching_count_m1 hn hM, ?_, ?_⟩
  · have h2 : (((Finset.univ.filter (fun p : Fin n × Fin n => M p.1 p.2 = 0) ×ˢ
        Finset.univ.filter (fun p : Fin n × Fin n => M p.1 p.2 = 0)).filter
        (fun q => q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2)).card : ℤ) = 2 * m2 := by
      dsimp only [m2]; exact_mod_cast hD2_eq
    linarith
  · have h2 : (((Finset.univ.filter (fun p : Fin n × Fin n => M p.1 p.2 = 0) ×ˢ
        Finset.univ.filter (fun p : Fin n × Fin n => M p.1 p.2 = 0)).filter
        (fun q => q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2)).card : ℤ) = 2 * m2 := by
      dsimp only [m2]; exact_mod_cast hD2_eq
    have h3 : ((((Finset.univ.filter (fun p : Fin n × Fin n => M p.1 p.2 = 0) ×ˢ
        Finset.univ.filter (fun p : Fin n × Fin n => M p.1 p.2 = 0)).filter
        (fun q => q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2) ×ˢ
        Finset.univ.filter (fun p : Fin n × Fin n => M p.1 p.2 = 0)).filter
        (fun t => t.1.1.1 ≠ t.2.1 ∧ t.1.1.2 ≠ t.2.2 ∧
          t.1.2.1 ≠ t.2.1 ∧ t.1.2.2 ≠ t.2.2)).card : ℤ) = 6 * m3 := by
      dsimp only [m3]; exact_mod_cast hD3_eq
    rw [h3, h2] at hD3_val
    exact hD3_val

private lemma roots_power_sums {n l d : ℕ} (hn : n = l + d) (hn3 : 3 ≤ n) (_hd : 2 ≤ d)
    {M : Matrix (Fin n) (Fin n) ℕ} (hM : M ∈ regular n l)
    {roots : Fin n → ℝ}
    (hpoly : matchingPoly M = ∏ i : Fin n, (Polynomial.X - Polynomial.C (roots i))) :
    (∑ i : Fin n, roots i) = (d : ℝ) * n ∧
    (∑ i : Fin n, (roots i) ^ 2) = (d : ℝ) * (2 * d - 1) * n ∧
    (∑ i : Fin n, (roots i) ^ 3) = (d : ℝ) * (5 * (d : ℝ) ^ 2 - 6 * d + 2) * n := by
  have hnewt := prod_X_sub_C_newton (Finset.univ : Finset (Fin n)) roots
  dsimp only at hnewt
  rw [← hpoly, Finset.card_univ, Fintype.card_fin] at hnewt
  obtain ⟨_, _, hc1, hc2, hc3⟩ := hnewt
  have h1 := hc1 (by omega)
  have h2 := hc2 (by omega)
  have h3 := hc3 hn3
  have hm1_c := matchingPoly_coeff_eq_signed_count hM 1 (by omega)
  have hm2_c := matchingPoly_coeff_eq_signed_count hM 2 (by omega)
  have hm3_c := matchingPoly_coeff_eq_signed_count hM 3 hn3
  dsimp only at hm1_c hm2_c hm3_c
  obtain ⟨hm1, hm2, hm3⟩ := matching_counts_exact hn hM
  let E0 : Finset (Sym2 (Fin n ⊕ Fin n)) :=
    (Finset.univ.filter (fun p : Fin n × Fin n => M p.1 p.2 = 0)).image
      (fun p => s(Sum.inl p.1, Sum.inr p.2))
  set c1 : ℝ := (((matchings (Finset.univ : Finset (Fin n ⊕ Fin n))).filter
      (fun E => E.card = 1 ∧ E ⊆ E0)).card : ℝ)
  set c2 : ℝ := (((matchings (Finset.univ : Finset (Fin n ⊕ Fin n))).filter
      (fun E => E.card = 2 ∧ E ⊆ E0)).card : ℝ)
  set c3 : ℝ := (((matchings (Finset.univ : Finset (Fin n ⊕ Fin n))).filter
      (fun E => E.card = 3 ∧ E ⊆ E0)).card : ℝ)
  have hm1_r : c1 = (d : ℝ) * n := by
    have := congrArg (Int.cast (R := ℝ)) hm1; push_cast at this; exact this
  have hm2_r : 2 * c2 = (d : ℝ) * n * ((d : ℝ) * n - 2 * d + 1) := by
    have := congrArg (Int.cast (R := ℝ)) hm2; push_cast at this; exact this
  have hm3_r : 6 * c3 = 2 * c2 * ((d : ℝ) * n - 4 * d + 2) +
      2 * (d : ℝ) * n * ((d : ℝ) - 1) ^ 2 := by
    have := congrArg (Int.cast (R := ℝ)) hm3; push_cast at this; exact this
  change (matchingPoly M).coeff (n - 1) = (-1 : ℝ) ^ 1 * c1 at hm1_c
  change (matchingPoly M).coeff (n - 2) = (-1 : ℝ) ^ 2 * c2 at hm2_c
  change (matchingPoly M).coeff (n - 3) = (-1 : ℝ) ^ 3 * c3 at hm3_c
  clear_value c1 c2 c3
  set S1 : ℝ := ∑ i : Fin n, roots i
  set S2 : ℝ := ∑ i : Fin n, (roots i) ^ 2
  set S3 : ℝ := ∑ i : Fin n, (roots i) ^ 3
  clear_value S1 S2 S3
  rw [hm1_c, hm1_r] at h1
  rw [hm2_c] at h2
  rw [hm3_c] at h3
  have hs1 : S1 = (d : ℝ) * n := by norm_num at h1; linarith
  have hs2 : S2 = (d : ℝ) * (2 * d - 1) * n := by
    norm_num at h2
    rw [hs1] at h2
    linarith [h2, hm2_r]
  have hs3 : S3 = (d : ℝ) * (5 * (d : ℝ) ^ 2 - 6 * d + 2) * n := by
    norm_num at h3
    rw [hs1, hs2] at h3
    rw [hm2_r] at hm3_r
    linarith [h3, hm3_r]
  exact ⟨hs1, hs2, hs3⟩

private lemma log_one_add_le_cubic {s : ℝ} (hs : -1 < s) :
    Real.log (1 + s) ≤ s - s ^ 2 / 2 + s ^ 3 / 3 := by
  let f : ℝ → ℝ := fun t => t - t ^ 2 / 2 + t ^ 3 / 3 - Real.log (1 + t)
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ t > -1, HasDerivAt f (t ^ 3 / (1 + t)) t := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith
    have hd1 : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2 + x ^ 3 / 3) (1 - t + t ^ 2) t := by
      have ha : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
      have hb : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
        simpa using ((hasDerivAt_pow 2 t).div_const 2)
      have hc : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (t ^ 2) t := by
        simpa using ((hasDerivAt_pow 3 t).div_const 3)
      exact (ha.sub hb).add hc
    have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
      have := (hasDerivAt_id t).const_add 1
      simpa using this.log h1t.ne'
    refine (hd1.sub hd2).congr_deriv ?_
    have hne : 1 + t ≠ 0 := h1t.ne'
    field_simp; ring
  have hge : 0 ≤ f s := by
    rcases le_or_gt 0 s with hnn | hneg
    · have hmono : MonotoneOn f (Set.Icc 0 s) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s) ?_ ?_ ?_
        · exact fun t ht => (hderiv t (by linarith [ht.1])).continuousAt.continuousWithinAt
        · intro t ht; rw [interior_Icc] at ht
          exact (hderiv t (by linarith [ht.1])).differentiableAt.differentiableWithinAt
        · intro t ht; rw [interior_Icc] at ht
          rw [(hderiv t (by linarith [ht.1])).deriv]
          exact div_nonneg (pow_nonneg ht.1.le 3) (by linarith [ht.1])
      rw [← hf0]
      exact hmono (Set.left_mem_Icc.mpr hnn) (Set.right_mem_Icc.mpr hnn) hnn
    · have hanti : AntitoneOn f (Set.Icc s 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc s 0) ?_ ?_ ?_
        · exact fun t ht => (hderiv t (by linarith [ht.1])).continuousAt.continuousWithinAt
        · intro t ht; rw [interior_Icc] at ht
          exact (hderiv t (by linarith [ht.1])).differentiableAt.differentiableWithinAt
        · intro t ht; rw [interior_Icc] at ht
          rw [(hderiv t (by linarith [ht.1])).deriv]
          have ht0 : t ≤ 0 := ht.2.le
          have ht3 : t ^ 3 ≤ 0 := by nlinarith [sq_nonneg t]
          exact div_nonpos_of_nonpos_of_nonneg ht3 (by linarith [ht.1])
      rw [← hf0]
      exact hanti (Set.left_mem_Icc.mpr hneg.le) (Set.right_mem_Icc.mpr hneg.le) hneg.le
  dsimp only [f] at hge
  linarith

private lemma matchingPoly_ub_above_support {n l d : ℕ} (hn : n = l + d) (hn3 : 3 ≤ n) (hd : 2 ≤ d)
    {M : Matrix (Fin n) (Fin n) ℕ} (hM : M ∈ regular n l) {x : ℝ}
    (hx : 4 * ((d : ℝ) - 1) < x) :
    (matchingPoly M).eval x ≤
      Real.exp ((n : ℝ) * (Real.log (x - d) -
        (d : ℝ) * ((d : ℝ) - 1) / (2 * (x - d) ^ 2) -
        (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) / (3 * (x - d) ^ 3))) := by
  obtain ⟨roots, hpoly, hsupp⟩ := exists_roots_matchingPoly hn hd hM
  obtain ⟨hs1, hs2, hs3⟩ := roots_power_sums hn hn3 hd hM hpoly
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hxd_pos : 0 < x - d := by linarith
  have hterm_pos : ∀ i : Fin n, 0 < x - roots i := fun i => by linarith [(hsupp i).2]
  have hval : (matchingPoly M).eval x = ∏ i : Fin n, (x - roots i) := by
    rw [hpoly, Polynomial.eval_prod]
    exact Finset.prod_congr rfl (fun i _ => by simp)
  have hval_pos : 0 < (matchingPoly M).eval x := by
    rw [hval]; exact Finset.prod_pos (fun i _ => hterm_pos i)
  rw [← Real.exp_log hval_pos]
  apply Real.exp_le_exp.mpr
  rw [hval, Real.log_prod (fun i _ => (hterm_pos i).ne')]
  have hle_sum : ∑ i : Fin n, Real.log (x - roots i) ≤
      ∑ i : Fin n, (Real.log (x - d) - (roots i - d) / (x - d) -
        (roots i - d) ^ 2 / (2 * (x - d) ^ 2) - (roots i - d) ^ 3 / (3 * (x - d) ^ 3)) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hsplit : x - roots i = (x - d) * (1 + (-(roots i - d) / (x - d))) := by
      field_simp; ring
    have hs_gt : -1 < -(roots i - d) / (x - d) := by
      have : 0 < 1 + -(roots i - d) / (x - d) := by
        have h1 : 1 + -(roots i - d) / (x - d) = (x - roots i) / (x - d) := by field_simp; ring
        rw [h1]; exact div_pos (hterm_pos i) hxd_pos
      linarith
    rw [hsplit, Real.log_mul hxd_pos.ne' (by linarith)]
    have hcub := log_one_add_le_cubic hs_gt
    have hrew : -(roots i - d) / (x - d) - (-(roots i - d) / (x - d)) ^ 2 / 2 +
        (-(roots i - d) / (x - d)) ^ 3 / 3 =
        -((roots i - d) / (x - d)) - (roots i - d) ^ 2 / (2 * (x - d) ^ 2) -
        (roots i - d) ^ 3 / (3 * (x - d) ^ 3) := by
      have hne : x - (d : ℝ) ≠ 0 := hxd_pos.ne'
      field_simp; ring
    linarith [hcub, hrew]
  have hcent1 : ∑ i : Fin n, (roots i - (d : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, hs1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring
  have hcent2 : ∑ i : Fin n, (roots i - (d : ℝ)) ^ 2 = (n : ℝ) * ((d : ℝ) * ((d : ℝ) - 1)) := by
    have : ∀ i : Fin n, (roots i - (d : ℝ)) ^ 2 =
        (roots i) ^ 2 - 2 * d * roots i + (d : ℝ) ^ 2 := fun i => by ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hs1, hs2]; ring
  have hcent3 : ∑ i : Fin n, (roots i - (d : ℝ)) ^ 3 =
      (n : ℝ) * ((d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2)) := by
    have : ∀ i : Fin n, (roots i - (d : ℝ)) ^ 3 =
        (roots i) ^ 3 - 3 * d * (roots i) ^ 2 + 3 * (d : ℝ) ^ 2 * roots i - (d : ℝ) ^ 3 :=
      fun i => by ring
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hs1, hs2, hs3]; ring
  have hsum_eval : ∑ i : Fin n, (Real.log (x - d) - (roots i - d) / (x - d) -
      (roots i - d) ^ 2 / (2 * (x - d) ^ 2) - (roots i - d) ^ 3 / (3 * (x - d) ^ 3)) =
      (n : ℝ) * (Real.log (x - d) -
        (d : ℝ) * ((d : ℝ) - 1) / (2 * (x - d) ^ 2) -
        (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) / (3 * (x - d) ^ 3)) := by
    simp_rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [hcent1, hcent2, hcent3]; ring
  linarith

private lemma matchingPoly_abs_ub_of_cubic {n l d : ℕ} (hn : n = l + d) (hn3 : 3 ≤ n) (hd : 2 ≤ d)
    {M : Matrix (Fin n) (Fin n) ℕ} (hM : M ∈ regular n l)
    {x t₀ s c0 c1 c2 c3 : ℝ} (_hx0 : 0 ≤ x) (_hxM : x ≤ 4 * ((d : ℝ) - 1))
    (hcub : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → x / (4 * ((d : ℝ) - 1)) ≠ u →
      Real.log |x / (4 * ((d : ℝ) - 1)) - u| - s * (x / (4 * ((d : ℝ) - 1)) - t₀) ≤
        c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3) :
    |(matchingPoly M).eval x| ≤
      Real.exp ((n : ℝ) * (Real.log (4 * ((d : ℝ) - 1)) +
        c0 + c1 * ((d : ℝ) / (4 * ((d : ℝ) - 1))) +
        c2 * ((d : ℝ) * (2 * d - 1) / (4 * ((d : ℝ) - 1)) ^ 2) +
        c3 * ((d : ℝ) * (5 * (d : ℝ) ^ 2 - 6 * d + 2) / (4 * ((d : ℝ) - 1)) ^ 3) +
        s * (x / (4 * ((d : ℝ) - 1)) - t₀))) := by
  obtain ⟨roots, hpoly, hsupp⟩ := exists_roots_matchingPoly hn hd hM
  obtain ⟨hs1, hs2, hs3⟩ := roots_power_sums hn hn3 hd hM hpoly
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set R : ℝ := 4 * ((d : ℝ) - 1)
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hval : |(matchingPoly M).eval x| = ∏ i : Fin n, |x - roots i| := by
    rw [hpoly, Polynomial.eval_prod, Finset.abs_prod]
    exact Finset.prod_congr rfl (fun i _ => by simp)
  rw [hval]
  by_cases hzero : ∃ i : Fin n, x = roots i
  · obtain ⟨i₀, hi₀⟩ := hzero
    have hprod0 : ∏ i : Fin n, |x - roots i| = 0 :=
      Finset.prod_eq_zero (mem_univ i₀) (by simp [hi₀])
    rw [hprod0]
    exact (Real.exp_pos _).le
  · push Not at hzero
    have hpos : ∀ i : Fin n, 0 < |x - roots i| := fun i => abs_pos.mpr (sub_ne_zero.mpr (hzero i))
    have hprod_pos : 0 < ∏ i : Fin n, |x - roots i| := Finset.prod_pos (fun i _ => hpos i)
    rw [← Real.exp_log hprod_pos]
    apply Real.exp_le_exp.mpr
    rw [Real.log_prod (fun i _ => (hpos i).ne')]
    have hstep : ∀ i : Fin n, Real.log |x - roots i| ≤
        Real.log R + c0 + c1 * (roots i / R) + c2 * (roots i / R) ^ 2 +
        c3 * (roots i / R) ^ 3 + s * (x / R - t₀) := by
      intro i
      have hu0 : 0 ≤ roots i / R := div_nonneg (hsupp i).1 hR_pos.le
      have hu1 : roots i / R ≤ 1 := (div_le_one hR_pos).mpr (hsupp i).2
      have hne : x / R ≠ roots i / R := fun h => hzero i (by
        have := congrArg (· * R) h; field_simp [hR_pos.ne'] at this; exact this)
      have hfac : |x - roots i| = R * |x / R - roots i / R| := by
        rw [← abs_of_pos hR_pos, ← abs_mul]
        congr 1
        rw [abs_of_pos hR_pos]
        field_simp [hR_pos.ne']
      rw [hfac, Real.log_mul hR_pos.ne' (abs_pos.mpr (sub_ne_zero.mpr hne)).ne']
      linarith [hcub (roots i / R) hu0 hu1 hne]
    calc ∑ i : Fin n, Real.log |x - roots i|
        ≤ ∑ i : Fin n, (Real.log R + c0 + c1 * (roots i / R) + c2 * (roots i / R) ^ 2 +
            c3 * (roots i / R) ^ 3 + s * (x / R - t₀)) := Finset.sum_le_sum (fun i _ => hstep i)
      _ = (n : ℝ) * (Real.log R + c0 + c1 * ((d : ℝ) / R) +
            c2 * ((d : ℝ) * (2 * d - 1) / R ^ 2) +
            c3 * ((d : ℝ) * (5 * (d : ℝ) ^ 2 - 6 * d + 2) / R ^ 3) +
            s * (x / R - t₀)) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, div_pow, ← Finset.sum_div,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hs1, hs2, hs3]
          ring

/-! ### Section 4: Exact Bethe lower bound and RHS integral lower bounds -/

private lemma hasDerivAt_mu_scale {α : Type*} [DecidableEq α] (V : Finset α)
    (w : Sym2 α → ℝ) (z t : ℝ) :
    HasDerivAt (fun s : ℝ => mu V (fun e => s * w e) z)
      (- ∑ e ∈ pairsOn V, w e * mu (V.filter (fun x => x ∉ e)) (fun e' => t * w e') z) t := by
  classical
  have hrew : (fun s : ℝ => mu V (fun e => s * w e) z) =
      fun s : ℝ => ∑ E ∈ matchings V,
        ((-1 : ℝ) ^ E.card * (∏ e ∈ E, w e) * z ^ (V.card - 2 * E.card)) * s ^ E.card := by
    funext s
    unfold mu
    refine Finset.sum_congr rfl (fun E _ => ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    ring
  rw [hrew]
  have hd_term : ∀ E ∈ matchings V,
      HasDerivAt
        (fun s : ℝ => ((-1 : ℝ) ^ E.card * (∏ e ∈ E, w e) * z ^ (V.card - 2 * E.card)) * s ^ E.card)
        (((-1 : ℝ) ^ E.card * (∏ e ∈ E, w e) * z ^ (V.card - 2 * E.card)) *
          ((E.card : ℝ) * t ^ (E.card - 1))) t := fun E _ =>
    (hasDerivAt_pow E.card t).const_mul _
  refine (HasDerivAt.fun_sum hd_term).congr_deriv ?_
  have hprod_deriv : ∀ E ∈ matchings V,
      (((-1 : ℝ) ^ E.card * (∏ e ∈ E, w e) * z ^ (V.card - 2 * E.card)) *
          ((E.card : ℝ) * t ^ (E.card - 1))) =
      ∑ e ∈ E, (-1 : ℝ) ^ E.card * w e * (∏ e' ∈ E.erase e, (t * w e')) *
          z ^ (V.card - 2 * E.card) := by
    intro E _
    have hterm : ∀ e ∈ E,
        (-1 : ℝ) ^ E.card * w e * (∏ e' ∈ E.erase e, (t * w e')) * z ^ (V.card - 2 * E.card) =
        (-1 : ℝ) ^ E.card * (∏ e' ∈ E, w e') * z ^ (V.card - 2 * E.card) * t ^ (E.card - 1) := by
      intro e he
      rw [Finset.prod_mul_distrib, Finset.prod_const, card_erase_of_mem he]
      have hpe : w e * ∏ e' ∈ E.erase e, w e' = ∏ e' ∈ E, w e' := Finset.mul_prod_erase E w he
      calc (-1 : ℝ) ^ E.card * w e * (t ^ (E.card - 1) * ∏ e' ∈ E.erase e, w e') *
            z ^ (V.card - 2 * E.card)
          = (-1 : ℝ) ^ E.card * (w e * ∏ e' ∈ E.erase e, w e') *
            z ^ (V.card - 2 * E.card) * t ^ (E.card - 1) := by ring
        _ = _ := by rw [hpe]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hprod_deriv]
  have hswap :
      ∑ E ∈ matchings V, ∑ e ∈ E,
        (-1 : ℝ) ^ E.card * w e * (∏ e' ∈ E.erase e, (t * w e')) * z ^ (V.card - 2 * E.card) =
      ∑ e ∈ pairsOn V, w e *
        ∑ E ∈ (matchings V).filter (fun E => e ∈ E),
          (-1 : ℝ) ^ E.card * (∏ e' ∈ E.erase e, (t * w e')) * z ^ (V.card - 2 * E.card) := by
    have h1 : ∀ E ∈ matchings V,
        ∑ e ∈ E, (-1 : ℝ) ^ E.card * w e * (∏ e' ∈ E.erase e, (t * w e')) * z ^ (V.card - 2 * E.card) =
        ∑ e ∈ pairsOn V, if e ∈ E then
          (-1 : ℝ) ^ E.card * w e * (∏ e' ∈ E.erase e, (t * w e')) * z ^ (V.card - 2 * E.card)
        else 0 := by
      intro E hE
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext e
      simp only [mem_filter, iff_and_self]
      intro he; rw [mem_pairsOn]; exact (mem_matchings.mp hE).1 e he
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun E _ => by ring)
  rw [hswap, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun e he => ?_)
  have he_pair := mem_pairsOn.mp he
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he_pair.1
    have hu : u ∈ V := he_pair.2 u (by simp)
    have hv : v ∈ V := he_pair.2 v (by simp)
    have hfiltV : V.filter (fun x => x ∉ s(u, v)) = (V.erase u).erase v := by
      ext x; simp only [mem_filter, Sym2.mem_iff, not_or, mem_erase]; tauto
    rw [hfiltV, matchings_filter_mem_edge hu hv huv, Finset.sum_image]
    · unfold mu
      rw [← mul_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl (fun E' hE' => ?_)
      have hnot := (insert_mem_matchings_iff hu hv huv hE').2
      have hcard_ins : (insert s(u, v) E').card = E'.card + 1 := card_insert_of_notMem hnot
      have hc1 : V.card = (V.erase u).card + 1 := (card_erase_add_one hu).symm
      have hc2 : (V.erase u).card = ((V.erase u).erase v).card + 1 :=
        (card_erase_add_one (mem_erase.mpr ⟨huv.symm, hv⟩)).symm
      have hexp : V.card - 2 * (E'.card + 1) = ((V.erase u).erase v).card - 2 * E'.card := by omega
      rw [hcard_ins, hexp, erase_insert hnot, pow_succ]
      ring
    · intro E₁ h₁ E₂ h₂ hEq
      have hn1 := (insert_mem_matchings_iff hu hv huv h₁).2
      have hn2 := (insert_mem_matchings_iff hu hv huv h₂).2
      have := congrArg (fun S => S.erase s(u, v)) hEq
      simpa [erase_insert hn1, erase_insert hn2] using this

private lemma bethe_R_ident {d : ℕ} (hd : 2 ≤ d) {s t z : ℝ} (hs : (d : ℝ) - 1 < s)
    (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hz_pos : 0 < z) (hz_sq : z ^ 2 = (s + (d : ℝ) - 1) ^ 2 / s) :
    let disc := z ^ 2 - 4 * ((d : ℝ) - 1) * t
    let R := 2 / (z + Real.sqrt disc)
    0 < disc ∧ 0 < R ∧
    z - ((d : ℝ) - 1) * t * R = 1 / R ∧
    0 < 1 - t * R ^ 2 ∧
    (d : ℝ) - z * R = ((d : ℝ) - 1) * (1 - t * R ^ 2) ∧
    0 < 2 - z * R ∧
    2 - z * R = Real.sqrt disc * R := by
  intro disc R
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hs_pos : 0 < s := by linarith
  have hdisc_at1 : z ^ 2 - 4 * ((d : ℝ) - 1) = (s - ((d : ℝ) - 1)) ^ 2 / s := by
    rw [hz_sq]; field_simp; ring
  have hdisc_pos : 0 < disc := by
    dsimp only [disc]
    have h1 : 0 < (s - ((d : ℝ) - 1)) ^ 2 / s := div_pos (sq_pos_of_pos (by linarith)) hs_pos
    have h2 : 4 * ((d : ℝ) - 1) * t ≤ 4 * ((d : ℝ) - 1) := by nlinarith
    linarith
  have hsq_pos : 0 < Real.sqrt disc := Real.sqrt_pos.mpr hdisc_pos
  have hsq_sq : (Real.sqrt disc) ^ 2 = disc := Real.sq_sqrt hdisc_pos.le
  have hden_pos : 0 < z + Real.sqrt disc := by linarith
  have hR_pos : 0 < R := div_pos two_pos hden_pos
  have hfp : z - ((d : ℝ) - 1) * t * R = 1 / R := by
    dsimp only [R]
    have hden_ne : z + Real.sqrt disc ≠ 0 := hden_pos.ne'
    field_simp
    have hdisc_def : (Real.sqrt disc) ^ 2 = z ^ 2 - 4 * ((d : ℝ) - 1) * t := hsq_sq
    nlinarith
  have hR_lt1 : R < 1 := by
    dsimp only [R]
    rw [div_lt_one hden_pos]
    have hz_gt2 : 2 < z := by
      have : 4 < z ^ 2 := by
        have h1 : 0 < (s - ((d : ℝ) - 1)) ^ 2 / s := div_pos (sq_pos_of_pos (by linarith)) hs_pos
        linarith [hdisc_at1]
      nlinarith
    linarith
  have h1mt : 0 < 1 - t * R ^ 2 := by nlinarith
  have hdzR : (d : ℝ) - z * R = ((d : ℝ) - 1) * (1 - t * R ^ 2) := by
    have hzR : z * R = 1 + ((d : ℝ) - 1) * t * R ^ 2 := by
      have := congrArg (· * R) hfp
      have hne : R ≠ 0 := hR_pos.ne'
      field_simp at this
      linarith
    linarith
  have h2zR : 2 - z * R = Real.sqrt disc * R := by
    dsimp only [R]
    have hden_ne : z + Real.sqrt disc ≠ 0 := hden_pos.ne'
    field_simp; ring
  have h2zR_pos : 0 < 2 - z * R := by rw [h2zR]; exact mul_pos hsq_pos hR_pos
  exact ⟨hdisc_pos, hR_pos, hfp, h1mt, hdzR, h2zR_pos, h2zR⟩

private lemma bethe_edge_bound {n l d : ℕ} (hn : n = l + d) (hd : 2 ≤ d)
    {M : Matrix (Fin n) (Fin n) ℕ} (hM : M ∈ regular n l) {z r t : ℝ}
    (hr_pos : 0 < r) (ht0 : 0 ≤ t) (hfp : z - ((d : ℝ) - 1) * t * r = 1 / r)
    (h1mt : 0 < 1 - t * r ^ 2) :
    ∀ e ∈ pairsOn (Finset.univ : Finset (Fin n ⊕ Fin n)),
      matWeight M e * mu ((Finset.univ : Finset (Fin n ⊕ Fin n)).filter (fun x => x ∉ e))
        (fun e' => t * matWeight M e') z ≤
      (if matWeight M e = 1 then
        r ^ 2 / (1 - t * r ^ 2) * mu (Finset.univ : Finset (Fin n ⊕ Fin n)) (fun e' => t * matWeight M e') z
      else 0) := by
  classical
  have hw_vals : ∀ e, t * matWeight M e = 0 ∨ t * matWeight M e = t := by
    intro e; rcases matWeight_vals hM.1 e with h0 | h1
    · left; simp [h0]
    · right; simp [h1]
  have hdeg_all : ∀ U : Finset (Fin n ⊕ Fin n), ∀ v ∈ U,
      ((U.erase v).filter (fun y => t * matWeight M s(v, y) ≠ 0)).card ≤ d := by
    intro U v _
    have hsub : (U.erase v).filter (fun y => t * matWeight M s(v, y) ≠ 0) ⊆
        ((Finset.univ : Finset (Fin n ⊕ Fin n)).erase v).filter
          (fun y => matWeight M s(v, y) ≠ 0) := by
      intro y hy
      simp only [mem_filter, mem_erase, mem_univ, and_true] at hy ⊢
      exact ⟨hy.1.1, fun h0 => hy.2 (by simp [h0])⟩
    exact (card_le_card hsub).trans (matWeight_deg_eq hn hM v).le
  intro e he
  rcases matWeight_vals hM.1 e with hw0 | hw1
  · simp [hw0]
  · rw [if_pos hw1, hw1, one_mul]
    have he_pair := mem_pairsOn.mp he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he_pair.1
      have hfiltV : (Finset.univ : Finset (Fin n ⊕ Fin n)).filter (fun x => x ∉ s(u, v)) =
          ((Finset.univ : Finset (Fin n ⊕ Fin n)).erase u).erase v := by
        ext x; simp only [mem_filter, mem_univ, true_and, Sym2.mem_iff, not_or, mem_erase]; tauto
      rw [hfiltV]
      let w' : Sym2 (Fin n ⊕ Fin n) → ℝ := fun e' =>
        if e' = s(u, v) then 0 else t * matWeight M e'
      have hw'_vals : ∀ e', w' e' = 0 ∨ w' e' = t := by
        intro e'; dsimp only [w']; split_ifs
        · left; rfl
        · exact hw_vals e'
      have hw'_deg : ∀ U : Finset (Fin n ⊕ Fin n), ∀ x ∈ U,
          ((U.erase x).filter (fun y => w' s(x, y) ≠ 0)).card ≤ d := by
        intro U x hx
        have hsub : (U.erase x).filter (fun y => w' s(x, y) ≠ 0) ⊆
            (U.erase x).filter (fun y => t * matWeight M s(x, y) ≠ 0) := by
          intro y hy; simp only [mem_filter, w'] at hy ⊢
          refine ⟨hy.1, ?_⟩
          split_ifs at hy with heq
          · exact absurd rfl hy.2
          · exact hy.2
        exact (card_le_card hsub).trans (hdeg_all U x hx)
      have htb_univ := uniform_tree_bounds d hd w' z r t
        hr_pos ht0 hfp h1mt hw'_vals hw'_deg _ Finset.univ le_rfl
      have htb_u := uniform_tree_bounds d hd w' z r t
        hr_pos ht0 hfp h1mt hw'_vals hw'_deg _ ((Finset.univ : Finset (Fin n ⊕ Fin n)).erase u) le_rfl
      have hdeg_u_w' : (((Finset.univ : Finset (Fin n ⊕ Fin n)).erase u).filter
          (fun y => w' s(u, y) ≠ 0)).card ≤ d - 1 := by
        have hsub : ((Finset.univ : Finset (Fin n ⊕ Fin n)).erase u).filter
              (fun y => w' s(u, y) ≠ 0) ⊆
            (((Finset.univ : Finset (Fin n ⊕ Fin n)).erase u).filter
              (fun y => matWeight M s(u, y) ≠ 0)).erase v := by
          intro y hy
          simp only [mem_filter, mem_erase, mem_univ, and_true, w'] at hy ⊢
          have hyv : y ≠ v := by intro h; subst h; simp at hy
          refine ⟨hyv, hy.1, ?_⟩
          split_ifs at hy with heq
          · exact absurd rfl hy.2
          · intro h0; exact hy.2 (by simp [h0])
        have hv_in : v ∈ ((Finset.univ : Finset (Fin n ⊕ Fin n)).erase u).filter
            (fun y => matWeight M s(u, y) ≠ 0) := by
          rw [mem_filter, mem_erase]; exact ⟨⟨huv.symm, mem_univ v⟩, by rw [hw1]; exact one_ne_zero⟩
        have hc := card_erase_add_one hv_in
        have hd_eq := matWeight_deg_eq hn hM u
        have := card_le_card hsub
        omega
      have hdeg_v_w' : ((((Finset.univ : Finset (Fin n ⊕ Fin n)).erase u).erase v).filter
          (fun y => w' s(v, y) ≠ 0)).card ≤ d - 1 := by
        have hsub : (((Finset.univ : Finset (Fin n ⊕ Fin n)).erase u).erase v).filter
              (fun y => w' s(v, y) ≠ 0) ⊆
            (((Finset.univ : Finset (Fin n ⊕ Fin n)).erase v).filter
              (fun y => matWeight M s(v, y) ≠ 0)).erase u := by
          intro y hy
          simp only [mem_filter, mem_erase, mem_univ, and_true, w'] at hy ⊢
          refine ⟨hy.1.2, hy.1.1, ?_⟩
          split_ifs at hy with heq
          · exact absurd rfl hy.2
          · intro h0; exact hy.2 (by simp [h0])
        have hu_in : u ∈ ((Finset.univ : Finset (Fin n ⊕ Fin n)).erase v).filter
            (fun y => matWeight M s(v, y) ≠ 0) := by
          rw [mem_filter, mem_erase]
          exact ⟨⟨huv, mem_univ u⟩, by rw [Sym2.eq_swap, hw1]; exact one_ne_zero⟩
        have hc := card_erase_add_one hu_in
        have hd_eq := matWeight_deg_eq hn hM v
        have := card_le_card hsub
        omega
      have hr1 := htb_univ.2 u (mem_univ u) hdeg_u_w'
      have hr2 := htb_u.2 v (mem_erase.mpr ⟨huv.symm, mem_univ v⟩) hdeg_v_w'
      have hpos_univ' := htb_univ.1
      have hpos_u' := htb_u.1
      have hmu_uv_eq : mu (((Finset.univ : Finset (Fin n ⊕ Fin n)).erase u).erase v)
          (fun e' => t * matWeight M e') z =
          mu (((Finset.univ : Finset (Fin n ⊕ Fin n)).erase u).erase v) w' z := by
        unfold mu
        refine Finset.sum_congr rfl (fun E hE => ?_)
        congr 1; congr 1
        refine Finset.prod_congr rfl (fun e' he' => ?_)
        dsimp only [w']
        rw [if_neg]
        intro hEq; subst hEq
        have hu_in := (mem_matchings.mp hE).1 s(u, v) he' |>.2 u (by simp)
        simp at hu_in
      have hdel := mu_eq_edge_del (fun e' => t * matWeight M e') w' z
        (mem_univ u) (mem_univ v) huv (by simp [w']) (fun e' hne => by simp [w', hne])
      have hmu_uv_le : mu (((Finset.univ : Finset (Fin n ⊕ Fin n)).erase u).erase v) w' z ≤
          r ^ 2 * mu (Finset.univ : Finset (Fin n ⊕ Fin n)) w' z := by
        have h1 := (div_le_iff₀ hpos_univ').mp hr1
        have h2 := (div_le_iff₀ hpos_u').mp hr2
        nlinarith
      rw [hmu_uv_eq, hdel, hw1, mul_one, div_mul_eq_mul_div, le_div_iff₀ h1mt]
      nlinarith

private lemma bethe_cnt_edges {n l d : ℕ} (hn : n = l + d) {M : Matrix (Fin n) (Fin n) ℕ}
    (hM : M ∈ regular n l) :
    ((pairsOn (Finset.univ : Finset (Fin n ⊕ Fin n))).filter
      (fun e => matWeight M e = 1)).card = d * n := by
  classical
  have hEq : (pairsOn (Finset.univ : Finset (Fin n ⊕ Fin n))).filter
      (fun e => matWeight M e = 1) =
      (Finset.univ.filter (fun p : Fin n × Fin n => M p.1 p.2 = 0)).image
        (fun p => s(Sum.inl p.1, Sum.inr p.2)) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_filter, mem_pairsOn, mem_univ, implies_true, and_true,
        mem_image, Sym2.mk_isDiag_iff]
      cases u with
      | inl i =>
        cases v with
        | inl j =>
          simp only [matWeight_inl_inl, zero_ne_one, and_false, false_iff, not_exists]
          rintro ⟨a, b⟩ ⟨_, h⟩; rw [Sym2.eq_iff] at h
          rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp at h2
        | inr j =>
          rw [matWeight_inl_inr]
          constructor
          · rintro ⟨_, h1⟩
            have h0r : (M i j : ℝ) = 0 := by linarith
            have h0 : M i j = 0 := by exact_mod_cast h0r
            exact ⟨(i, j), ⟨trivial, h0⟩, rfl⟩
          · rintro ⟨⟨a, b⟩, ⟨_, hab⟩, hEq⟩
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
            · have := Sum.inl.inj h1; have := Sum.inr.inj h2; subst_vars; simp [hab]
            · simp at h1
      | inr j =>
        cases v with
        | inl i =>
          rw [Sym2.eq_swap, matWeight_inl_inr]
          constructor
          · rintro ⟨_, h1⟩
            have h0r : (M i j : ℝ) = 0 := by linarith
            have h0 : M i j = 0 := by exact_mod_cast h0r
            exact ⟨(i, j), ⟨trivial, h0⟩, rfl⟩
          · rintro ⟨⟨a, b⟩, ⟨_, hab⟩, hEq⟩
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
            · have := Sum.inl.inj h1; have := Sum.inr.inj h2; subst_vars; simp [hab]
            · simp at h1
        | inr i =>
          simp only [matWeight_inr_inr, zero_ne_one, and_false, false_iff, not_exists]
          rintro ⟨a, b⟩ ⟨_, h⟩; rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
  rw [hEq, Finset.card_image_of_injective _ bip_edge_inj, zeroPairs_card hn hM]

private lemma bethe_lower_bound {n l d : ℕ} (hn : n = l + d) (hd : 2 ≤ d)
    {M : Matrix (Fin n) (Fin n) ℕ} (hM : M ∈ regular n l) {s : ℝ} (hs : (d : ℝ) - 1 < s) :
    (s ^ (d - 1) / (s - 1) ^ (d - 2)) ^ n ≤
      (matchingPoly M).eval ((s + (d : ℝ) - 1) ^ 2 / s) := by
  classical
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hs_pos : 0 < s := by linarith
  have hs1_pos : 0 < s - 1 := by linarith
  have hx_pos : 0 < (s + (d : ℝ) - 1) ^ 2 / s := div_pos (sq_pos_of_pos (by linarith)) hs_pos
  set z := Real.sqrt ((s + (d : ℝ) - 1) ^ 2 / s)
  have hz_pos : 0 < z := Real.sqrt_pos.mpr hx_pos
  have hz_sq : z ^ 2 = (s + (d : ℝ) - 1) ^ 2 / s := Real.sq_sqrt hx_pos.le
  rw [matchingPoly_eval_nonneg M hx_pos.le]
  let R : ℝ → ℝ := fun t => 2 / (z + Real.sqrt (z ^ 2 - 4 * ((d : ℝ) - 1) * t))
  let F : ℝ → ℝ := fun t => mu (Finset.univ : Finset (Fin n ⊕ Fin n)) (fun e => t * matWeight M e) z
  let H : ℝ → ℝ := fun t => R t ^ (2 * n) * ((d : ℝ) - z * R t) ^ (n * (d - 2)) * F t
  have hH_mono : MonotoneOn H (Set.Icc 0 1) := by
    have hderiv_H : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∃ H' : ℝ, HasDerivAt H H' t ∧ 0 ≤ H' := by
      intro t ht
      obtain ⟨hdisc_pos, hR_pos, hfp, h1mt, hdzR, h2zR_pos, h2zR⟩ :=
        bethe_R_ident hd hs ht.1 ht.2 hz_pos hz_sq
      have hsq_pos : 0 < Real.sqrt (z ^ 2 - 4 * ((d : ℝ) - 1) * t) := Real.sqrt_pos.mpr hdisc_pos
      have hden_pos : 0 < z + Real.sqrt (z ^ 2 - 4 * ((d : ℝ) - 1) * t) := by linarith
      -- Derivative of R at t: R'(t) = (d - 1) * R(t)^3 / (2 - z * R(t))
      have hd_disc : HasDerivAt (fun u : ℝ => z ^ 2 - 4 * ((d : ℝ) - 1) * u)
          (- (4 * ((d : ℝ) - 1))) t :=
        (((hasDerivAt_id t).const_mul (4 * ((d : ℝ) - 1))).const_sub (z ^ 2)).congr_deriv (by ring)
      have hd_sqrt : HasDerivAt (fun u : ℝ => Real.sqrt (z ^ 2 - 4 * ((d : ℝ) - 1) * u))
          (- (4 * ((d : ℝ) - 1)) / (2 * Real.sqrt (z ^ 2 - 4 * ((d : ℝ) - 1) * t))) t :=
        hd_disc.sqrt hdisc_pos.ne'
      have hd_den : HasDerivAt (fun u : ℝ => z + Real.sqrt (z ^ 2 - 4 * ((d : ℝ) - 1) * u))
          (- (4 * ((d : ℝ) - 1)) / (2 * Real.sqrt (z ^ 2 - 4 * ((d : ℝ) - 1) * t))) t :=
        hd_sqrt.const_add z
      have hR_deriv_val :
          -2 * (- (4 * ((d : ℝ) - 1)) / (2 * Real.sqrt (z ^ 2 - 4 * ((d : ℝ) - 1) * t))) /
            (z + Real.sqrt (z ^ 2 - 4 * ((d : ℝ) - 1) * t)) ^ 2 =
          ((d : ℝ) - 1) * R t ^ 3 / (2 - z * R t) := by
        rw [h2zR]
        dsimp only [R]
        have hne1 : Real.sqrt (z ^ 2 - 4 * ((d : ℝ) - 1) * t) ≠ 0 := hsq_pos.ne'
        have hne2 : z + Real.sqrt (z ^ 2 - 4 * ((d : ℝ) - 1) * t) ≠ 0 := hden_pos.ne'
        field_simp; ring
      have hd_R : HasDerivAt R (((d : ℝ) - 1) * R t ^ 3 / (2 - z * R t)) t := by
        have h1 := (hasDerivAt_const t (2 : ℝ)).div hd_den hden_pos.ne'
        refine h1.congr_deriv ?_
        simp only [zero_mul, zero_sub]
        rw [← neg_mul, hR_deriv_val]
      set R' := ((d : ℝ) - 1) * R t ^ 3 / (2 - z * R t)
      have hd_Rpow : HasDerivAt (fun u : ℝ => R u ^ (2 * n))
          ((2 * n : ℝ) * R t ^ (2 * n - 1) * R') t :=
        (hd_R.pow (2 * n)).congr_deriv (by push_cast; ring)
      have hd_dzR : HasDerivAt (fun u : ℝ => (d : ℝ) - z * R u) (-z * R') t :=
        ((hd_R.const_mul z).const_sub (d : ℝ)).congr_deriv (by ring)
      have hd_Dpow : HasDerivAt (fun u : ℝ => ((d : ℝ) - z * R u) ^ (n * (d - 2)))
          (((n * (d - 2) : ℕ) : ℝ) * ((d : ℝ) - z * R t) ^ (n * (d - 2) - 1) * (-z * R')) t :=
        hd_dzR.pow (n * (d - 2))
      have hd_F : HasDerivAt F
          (- ∑ e ∈ pairsOn (Finset.univ : Finset (Fin n ⊕ Fin n)),
            matWeight M e * mu ((Finset.univ : Finset (Fin n ⊕ Fin n)).filter (fun x => x ∉ e))
              (fun e' => t * matWeight M e') z) t :=
        hasDerivAt_mu_scale _ (matWeight M) z t
      set F' := - ∑ e ∈ pairsOn (Finset.univ : Finset (Fin n ⊕ Fin n)),
        matWeight M e * mu ((Finset.univ : Finset (Fin n ⊕ Fin n)).filter (fun x => x ∉ e))
          (fun e' => t * matWeight M e') z
      have hd_H : HasDerivAt H
          (((((2 * n : ℝ) * R t ^ (2 * n - 1) * R') * ((d : ℝ) - z * R t) ^ (n * (d - 2)) +
            R t ^ (2 * n) * (((n * (d - 2) : ℕ) : ℝ) * ((d : ℝ) - z * R t) ^ (n * (d - 2) - 1) *
              (-z * R'))) * F t) +
            (R t ^ (2 * n) * ((d : ℝ) - z * R t) ^ (n * (d - 2))) * F') t :=
        (hd_Rpow.mul hd_Dpow).mul hd_F
      refine ⟨_, hd_H, ?_⟩
      -- Show F t > 0 and F' / F t ≥ -(d * n) * R t ^ 2 / (1 - t * R t ^ 2)
      have hw_vals : ∀ e, t * matWeight M e = 0 ∨ t * matWeight M e = t := by
        intro e; rcases matWeight_vals hM.1 e with h0 | h1
        · left; simp [h0]
        · right; simp [h1]
      have hdeg_all : ∀ U : Finset (Fin n ⊕ Fin n), ∀ v ∈ U,
          ((U.erase v).filter (fun y => t * matWeight M s(v, y) ≠ 0)).card ≤ d := by
        intro U v _
        have hsub : (U.erase v).filter (fun y => t * matWeight M s(v, y) ≠ 0) ⊆
            ((Finset.univ : Finset (Fin n ⊕ Fin n)).erase v).filter
              (fun y => matWeight M s(v, y) ≠ 0) := by
          intro y hy
          simp only [mem_filter, mem_erase, mem_univ, and_true] at hy ⊢
          exact ⟨hy.1.1, fun h0 => hy.2 (by simp [h0])⟩
        exact (card_le_card hsub).trans (matWeight_deg_eq hn hM v).le
      have hF_pos : 0 < F t :=
        (uniform_tree_bounds d hd (fun e => t * matWeight M e) z (R t) t
          hR_pos ht.1 hfp h1mt hw_vals hdeg_all _ Finset.univ le_rfl).1
      have hedge_bd := bethe_edge_bound hn hd hM hR_pos ht.1 hfp h1mt
      have hcnt_edges := bethe_cnt_edges hn hM
      have hF'_ge : -((d : ℝ) * n * (R t ^ 2 / (1 - t * R t ^ 2)) * F t) ≤ F' := by
        dsimp only [F']
        rw [neg_le_neg_iff]
        calc ∑ e ∈ pairsOn (Finset.univ : Finset (Fin n ⊕ Fin n)),
              matWeight M e * mu ((Finset.univ : Finset (Fin n ⊕ Fin n)).filter (fun x => x ∉ e))
                (fun e' => t * matWeight M e') z
            ≤ ∑ e ∈ pairsOn (Finset.univ : Finset (Fin n ⊕ Fin n)),
              if matWeight M e = 1 then R t ^ 2 / (1 - t * R t ^ 2) * F t else 0 :=
              Finset.sum_le_sum hedge_bd
          _ = ((d : ℝ) * n) * (R t ^ 2 / (1 - t * R t ^ 2) * F t) := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
                nsmul_eq_mul, hcnt_edges]; push_cast; ring
          _ = _ := by ring
      -- Exact algebraic identity for the logarithmic derivative!
      have hD_pos : 0 < (d : ℝ) - z * R t := by rw [hdzR]; exact mul_pos (by linarith) h1mt
      have hlog_id : (2 * (n : ℝ) * (R' / R t) - (n : ℝ) * ((d : ℝ) - 2) * (z * R' / ((d : ℝ) - z * R t))) =
          (d : ℝ) * n * (R t ^ 2 / (1 - t * R t ^ 2)) := by
        have hzR : z * R t = 1 + ((d : ℝ) - 1) * t * R t ^ 2 := by
          have h1 : R t ≠ 0 := hR_pos.ne'
          have h2 := congrArg (· * R t) hfp
          change (z - ((d : ℝ) - 1) * t * R t) * R t = (1 / R t) * R t at h2
          rw [one_div_mul_cancel h1] at h2
          linarith
        have hstep_alg : ∀ (r : ℝ), r ≠ 0 → 2 - z * r ≠ 0 → (d : ℝ) - 1 ≠ 0 → 1 - t * r ^ 2 ≠ 0 →
            z * r = 1 + ((d : ℝ) - 1) * t * r ^ 2 →
            (d : ℝ) - z * r = ((d : ℝ) - 1) * (1 - t * r ^ 2) →
            2 * (n : ℝ) * ((((d : ℝ) - 1) * r ^ 3 / (2 - z * r)) / r) -
              (n : ℝ) * ((d : ℝ) - 2) * (z * (((d : ℝ) - 1) * r ^ 3 / (2 - z * r)) / ((d : ℝ) - z * r)) =
            (d : ℝ) * n * (r ^ 2 / (1 - t * r ^ 2)) := by
          intro r hr h2zr hd1 h1tr hzreq hdzreq
          rw [hdzreq]
          have hnum_id : 2 * ((d : ℝ) - 1) * (1 - t * r ^ 2) - z * r * ((d : ℝ) - 2) =
              (d : ℝ) * (2 - z * r) := by linarith [hzreq]
          have hden_ne : (2 - z * r) * (1 - t * r ^ 2) ≠ 0 := mul_ne_zero h2zr h1tr
          have hlhs : 2 * (n : ℝ) * ((((d : ℝ) - 1) * r ^ 3 / (2 - z * r)) / r) -
              (n : ℝ) * ((d : ℝ) - 2) * (z * (((d : ℝ) - 1) * r ^ 3 / (2 - z * r)) /
                (((d : ℝ) - 1) * (1 - t * r ^ 2))) =
              (n : ℝ) * r ^ 2 * (2 * ((d : ℝ) - 1) * (1 - t * r ^ 2) - z * r * ((d : ℝ) - 2)) /
                ((2 - z * r) * (1 - t * r ^ 2)) := by
            rw [eq_div_iff hden_ne, sub_mul]
            have hA : 2 * (n : ℝ) * (((d : ℝ) - 1) * r ^ 3 / (2 - z * r) / r) *
                ((2 - z * r) * (1 - t * r ^ 2)) =
                2 * (n : ℝ) * ((d : ℝ) - 1) * r ^ 2 * (1 - t * r ^ 2) := by
              have hr3 : r ^ 3 / r = r ^ 2 := by rw [pow_succ, mul_div_cancel_right₀ _ hr]
              calc 2 * (n : ℝ) * (((d : ℝ) - 1) * r ^ 3 / (2 - z * r) / r) *
                    ((2 - z * r) * (1 - t * r ^ 2))
                  = 2 * (n : ℝ) * ((d : ℝ) - 1) * (r ^ 3 / r) *
                    (((2 - z * r) / (2 - z * r)) * (1 - t * r ^ 2)) := by ring
                _ = 2 * (n : ℝ) * ((d : ℝ) - 1) * r ^ 2 * (1 - t * r ^ 2) := by
                    rw [hr3, div_self h2zr, one_mul]
            have hB : (n : ℝ) * ((d : ℝ) - 2) *
                (z * (((d : ℝ) - 1) * r ^ 3 / (2 - z * r)) / (((d : ℝ) - 1) * (1 - t * r ^ 2))) *
                ((2 - z * r) * (1 - t * r ^ 2)) =
                (n : ℝ) * ((d : ℝ) - 2) * z * r ^ 3 := by
              have hB1 : z * (((d : ℝ) - 1) * r ^ 3 / (2 - z * r)) /
                  (((d : ℝ) - 1) * (1 - t * r ^ 2)) =
                  z * r ^ 3 / ((2 - z * r) * (1 - t * r ^ 2)) := by
                rw [div_eq_div_iff (mul_ne_zero hd1 h1tr) hden_ne]
                have h2 : z * (((d : ℝ) - 1) * r ^ 3 / (2 - z * r)) *
                    ((2 - z * r) * (1 - t * r ^ 2)) =
                    z * ((d : ℝ) - 1) * r ^ 3 * ((2 - z * r) / (2 - z * r)) * (1 - t * r ^ 2) := by
                  ring
                rw [h2, div_self h2zr]; ring
              rw [hB1, mul_assoc, div_mul_cancel₀ _ hden_ne]; ring
            rw [hA, hB]; ring
          rw [hlhs, hnum_id]
          calc (n : ℝ) * r ^ 2 * ((d : ℝ) * (2 - z * r)) / ((2 - z * r) * (1 - t * r ^ 2))
              = ((2 - z * r) * ((d : ℝ) * n * r ^ 2)) / ((2 - z * r) * (1 - t * r ^ 2)) := by ring
            _ = (d : ℝ) * n * r ^ 2 / (1 - t * r ^ 2) := mul_div_mul_left _ _ h2zr
            _ = (d : ℝ) * n * (r ^ 2 / (1 - t * r ^ 2)) := by ring
        exact hstep_alg (R t) hR_pos.ne' h2zR_pos.ne' (by linarith) h1mt.ne' hzR hdzR
      -- Multiply hlog_id by R(t)^(2n) * (d - z*R(t))^(n*(d-2)) * F(t) ≥ 0!
      have hpow_fac :
          (((2 * n : ℝ) * R t ^ (2 * n - 1) * R') * ((d : ℝ) - z * R t) ^ (n * (d - 2)) +
            R t ^ (2 * n) * (((n * (d - 2) : ℕ) : ℝ) * ((d : ℝ) - z * R t) ^ (n * (d - 2) - 1) *
              (-z * R'))) =
          R t ^ (2 * n) * ((d : ℝ) - z * R t) ^ (n * (d - 2)) *
            (2 * (n : ℝ) * (R' / R t) - (n : ℝ) * ((d : ℝ) - 2) * (z * R' / ((d : ℝ) - z * R t))) := by
        have hR_split : ∀ m : ℕ, (m : ℝ) * R t ^ (m - 1) = (m : ℝ) * (R t ^ m / R t) := by
          intro m; cases m with
          | zero => simp
          | succ k => rw [Nat.add_sub_cancel, pow_succ, mul_div_cancel_right₀ _ hR_pos.ne']
        have hD_split : ∀ m : ℕ, (m : ℝ) * ((d : ℝ) - z * R t) ^ (m - 1) =
            (m : ℝ) * (((d : ℝ) - z * R t) ^ m / ((d : ℝ) - z * R t)) := by
          intro m; cases m with
          | zero => simp
          | succ k => rw [Nat.add_sub_cancel, pow_succ, mul_div_cancel_right₀ _ hD_pos.ne']
        have hcast2n : (2 * n : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; rfl
        have hcast_d2 : (((n * (d - 2) : ℕ) : ℝ)) = (n : ℝ) * ((d : ℝ) - 2) := by
          rw [Nat.cast_mul, Nat.cast_sub hd]; norm_num
        rw [hcast2n, hR_split (2 * n), hD_split (n * (d - 2)), hcast_d2]
        push_cast; ring
      rw [hpow_fac, hlog_id]
      have hpref_nn : 0 ≤ R t ^ (2 * n) * ((d : ℝ) - z * R t) ^ (n * (d - 2)) :=
        mul_nonneg (pow_nonneg hR_pos.le _) (pow_nonneg hD_pos.le _)
      have hadd : 0 ≤ (d : ℝ) * n * (R t ^ 2 / (1 - t * R t ^ 2)) * F t + F' := by linarith [hF'_ge]
      calc (0 : ℝ) ≤ R t ^ (2 * n) * ((d : ℝ) - z * R t) ^ (n * (d - 2)) *
            ((d : ℝ) * n * (R t ^ 2 / (1 - t * R t ^ 2)) * F t + F') := mul_nonneg hpref_nn hadd
        _ = R t ^ (2 * n) * ((d : ℝ) - z * R t) ^ (n * (d - 2)) *
            ((d : ℝ) * n * (R t ^ 2 / (1 - t * R t ^ 2))) * F t +
            R t ^ (2 * n) * ((d : ℝ) - z * R t) ^ (n * (d - 2)) * F' := by ring
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact fun t ht => (hderiv_H t ht).choose_spec.1.continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Icc] at ht
      exact (hderiv_H t (Set.Ioo_subset_Icc_self ht)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      obtain ⟨H', hH', hnn⟩ := hderiv_H t (Set.Ioo_subset_Icc_self ht)
      rw [hH'.deriv]; exact hnn
  have hle := hH_mono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  -- Evaluate H 0 and H 1
  have hR0 : R 0 = 1 / z := by
    dsimp only [R]; simp [Real.sqrt_sq hz_pos.le]; field_simp; ring
  have hF0 : F 0 = z ^ (2 * n) := by
    dsimp only [F]; unfold mu
    have hempty := empty_mem_matchings (Finset.univ : Finset (Fin n ⊕ Fin n))
    rw [← Finset.add_sum_erase _ _ hempty]
    have hrest : ∑ E ∈ (matchings (Finset.univ : Finset (Fin n ⊕ Fin n))).erase ∅,
        (-1 : ℝ) ^ E.card * (∏ e ∈ E, (0 : ℝ) * matWeight M e) *
          z ^ ((Finset.univ : Finset (Fin n ⊕ Fin n)).card - 2 * E.card) = 0 := by
      refine Finset.sum_eq_zero (fun E hE => ?_)
      obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp hE).1
      rw [Finset.prod_eq_zero he (by simp)]; ring
    rw [hrest, add_zero]
    have hcard : (Finset.univ : Finset (Fin n ⊕ Fin n)).card = 2 * n := by
      simp [Fintype.card_sum]; ring
    simp [hcard]
  have hH0 : H 0 = ((d : ℝ) - 1) ^ (n * (d - 2)) := by
    dsimp only [H]; rw [hR0, hF0]
    have h1 : z * (1 / z) = 1 := by field_simp [hz_pos.ne']
    have h2 : (1 / z) ^ (2 * n) * z ^ (2 * n) = 1 := by
      rw [← mul_pow, one_div_mul_cancel hz_pos.ne', one_pow]
    rw [h1]
    calc (1 / z) ^ (2 * n) * ((d : ℝ) - 1) ^ (n * (d - 2)) * z ^ (2 * n)
        = ((1 / z) ^ (2 * n) * z ^ (2 * n)) * ((d : ℝ) - 1) ^ (n * (d - 2)) := by ring
      _ = ((d : ℝ) - 1) ^ (n * (d - 2)) := by rw [h2, one_mul]
  have hR1 : R 1 = 1 / Real.sqrt s := by
    dsimp only [R]
    have hdisc1 : z ^ 2 - 4 * ((d : ℝ) - 1) * 1 = ((s - ((d : ℝ) - 1)) / Real.sqrt s) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hs_pos.le, hz_sq]; field_simp; ring
    have hsq1 : Real.sqrt (z ^ 2 - 4 * ((d : ℝ) - 1) * 1) = (s - ((d : ℝ) - 1)) / Real.sqrt s := by
      rw [hdisc1, Real.sqrt_sq (div_nonneg (by linarith) (Real.sqrt_nonneg s))]
    have hz_eq : z = (s + (d : ℝ) - 1) / Real.sqrt s := by
      have : (s + (d : ℝ) - 1) ^ 2 / s = ((s + (d : ℝ) - 1) / Real.sqrt s) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hs_pos.le]
      dsimp only [z]; rw [this, Real.sqrt_sq (div_nonneg (by linarith) (Real.sqrt_nonneg s))]
    rw [hsq1, hz_eq]
    have hsq_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
    have hsum : (s + (d : ℝ) - 1) / Real.sqrt s + (s - ((d : ℝ) - 1)) / Real.sqrt s =
        2 * s / Real.sqrt s := by
      rw [← add_div]; congr 1; ring
    rw [hsum, div_div_eq_mul_div, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [div_eq_iff hs_pos.ne']
    calc Real.sqrt s = 1 / Real.sqrt s * (Real.sqrt s * Real.sqrt s) := by
          field_simp [hsq_ne]
      _ = 1 / Real.sqrt s * s := by rw [Real.mul_self_sqrt hs_pos.le]
  have hF1 : F 1 = mu (Finset.univ : Finset (Fin n ⊕ Fin n)) (matWeight M) z := by
    dsimp only [F]; congr 1; ext e; exact one_mul _
  have hH1 : H 1 = ((d : ℝ) - 1) ^ (n * (d - 2)) *
      ((s - 1) ^ (d - 2) / s ^ (d - 1)) ^ n *
      mu (Finset.univ : Finset (Fin n ⊕ Fin n)) (matWeight M) z := by
    dsimp only [H]; rw [hR1, hF1]
    refine congrArg (· * mu (Finset.univ : Finset (Fin n ⊕ Fin n)) (matWeight M) z) ?_
    have hz_eq : z = (s + (d : ℝ) - 1) / Real.sqrt s := by
      have : (s + (d : ℝ) - 1) ^ 2 / s = ((s + (d : ℝ) - 1) / Real.sqrt s) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hs_pos.le]
      dsimp only [z]; rw [this, Real.sqrt_sq (div_nonneg (by linarith) (Real.sqrt_nonneg s))]
    have hdz1 : (d : ℝ) - z * (1 / Real.sqrt s) = ((d : ℝ) - 1) * ((s - 1) / s) := by
      rw [hz_eq]
      have hsq_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
      field_simp
      rw [Real.sq_sqrt hs_pos.le]; ring
    have hR1_pow : (1 / Real.sqrt s) ^ (2 * n) = (1 / s) ^ n := by
      rw [pow_mul, div_pow, one_pow, Real.sq_sqrt hs_pos.le]
    have hpow_rhs : (((s - 1) / s) ^ (n * (d - 2))) = (((s - 1) / s) ^ (d - 2)) ^ n := by
      rw [mul_comm, pow_mul]
    rw [hdz1, hR1_pow, mul_pow, hpow_rhs]
    have hexp_s : (1 / s) ^ n * (((s - 1) / s) ^ (d - 2)) ^ n =
        ((s - 1) ^ (d - 2) / s ^ (d - 1)) ^ n := by
      rw [← mul_pow]
      congr 1
      rw [div_pow]
      have hdm : d - 1 = (d - 2) + 1 := by omega
      rw [hdm, pow_succ]
      field_simp [hs_pos.ne']
    calc (1 / s) ^ n * (((d : ℝ) - 1) ^ (n * (d - 2)) * (((s - 1) / s) ^ (d - 2)) ^ n)
        = ((d : ℝ) - 1) ^ (n * (d - 2)) *
          ((1 / s) ^ n * (((s - 1) / s) ^ (d - 2)) ^ n) := by ring
      _ = ((d : ℝ) - 1) ^ (n * (d - 2)) * ((s - 1) ^ (d - 2) / s ^ (d - 1)) ^ n := by rw [hexp_s]
  rw [hH0, hH1] at hle
  have hd1_pos : (0 : ℝ) < ((d : ℝ) - 1) ^ (n * (d - 2)) := pow_pos (by linarith) _
  have hcancel : 1 ≤ ((s - 1) ^ (d - 2) / s ^ (d - 1)) ^ n *
      mu (Finset.univ : Finset (Fin n ⊕ Fin n)) (matWeight M) z := by
    have : ((d : ℝ) - 1) ^ (n * (d - 2)) * 1 ≤
        ((d : ℝ) - 1) ^ (n * (d - 2)) *
        (((s - 1) ^ (d - 2) / s ^ (d - 1)) ^ n *
          mu (Finset.univ : Finset (Fin n ⊕ Fin n)) (matWeight M) z) := by
      linarith
    exact le_of_mul_le_mul_left this hd1_pos
  have hpos_rat : 0 < (s ^ (d - 1) / (s - 1) ^ (d - 2)) ^ n :=
    pow_pos (div_pos (pow_pos hs_pos _) (pow_pos hs1_pos _)) _
  have hmul_inv : (s ^ (d - 1) / (s - 1) ^ (d - 2)) ^ n *
      ((s - 1) ^ (d - 2) / s ^ (d - 1)) ^ n = 1 := by
    rw [← mul_pow]
    have : s ^ (d - 1) / (s - 1) ^ (d - 2) * ((s - 1) ^ (d - 2) / s ^ (d - 1)) = 1 := by
      field_simp [hs_pos.ne', hs1_pos.ne']
    rw [this, one_pow]
  have hstep := mul_le_mul_of_nonneg_left hcancel hpos_rat.le
  rw [mul_one, ← mul_assoc, hmul_inv, one_mul] at hstep
  exact hstep

private noncomputable def betheExp (b n k : ℕ) (s : ℝ) : ℝ :=
  -(s + (b : ℝ) - 1) ^ 2 / s +
    (n : ℝ) * (((b : ℝ) - 1) * Real.log s - ((b : ℝ) - 2) * Real.log (s - 1) -
      Real.log ((k : ℝ) + 1))

private lemma betheExp_le_w_B {n k b : ℕ} (hn : n = k + b + 1) (hb : 2 ≤ b)
    {B : Matrix (Fin n) (Fin n) ℕ} (hB : B ∈ regular n (k + 1)) {s : ℝ}
    (hs : (b : ℝ) - 1 < s) :
    Real.exp (betheExp b n k s) ≤
      (Real.exp (-((s + (b : ℝ) - 1) ^ 2 / s)) / ((k + 1 : ℕ) : ℝ) ^ n) *
        (matchingPoly B).eval ((s + (b : ℝ) - 1) ^ 2 / s) := by
  have hb_r : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hs_pos : 0 < s := by linarith
  have hs1_pos : 0 < s - 1 := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hbethe := bethe_lower_bound (by omega : n = (k + 1) + b) hb hB hs
  have hexp_eq : Real.exp (betheExp b n k s) =
      (Real.exp (-((s + (b : ℝ) - 1) ^ 2 / s)) / ((k + 1 : ℕ) : ℝ) ^ n) *
        (s ^ (b - 1) / (s - 1) ^ (b - 2)) ^ n := by
    unfold betheExp
    rw [neg_div, Real.exp_add, Real.exp_nat_mul, Real.exp_sub, Real.exp_sub,
      mul_comm ((b : ℝ) - 1), mul_comm ((b : ℝ) - 2),
      Real.exp_mul, Real.exp_mul, Real.exp_log hs_pos, Real.exp_log hs1_pos,
      Real.exp_log hk1_pos]
    have h1 : s ^ ((b : ℝ) - 1) = s ^ (b - 1) := by
      rw [← Real.rpow_natCast, Nat.cast_sub (by omega), Nat.cast_one]
    have h2 : (s - 1) ^ ((b : ℝ) - 2) = (s - 1) ^ (b - 2) := by
      rw [← Real.rpow_natCast, Nat.cast_sub hb]; norm_num
    rw [h1, h2, div_pow]
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
    rw [hcast]
    ring
  rw [hexp_eq]
  exact mul_le_mul_of_nonneg_left hbethe (by positivity)

private lemma log_one_add_ge_sub_half_sq {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 2 / 2 ≤ Real.log (1 + t) := by
  let f : ℝ → ℝ := fun x => Real.log (1 + x) - (x - x ^ 2 / 2)
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ x ≥ 0, HasDerivAt f (x ^ 2 / (1 + x)) x := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith
    have hd1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log h1x.ne'
    have hd2 : HasDerivAt (fun y : ℝ => y - y ^ 2 / 2) (1 - x) x := by
      have ha : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
      have hb : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
        simpa using (hasDerivAt_pow 2 x).div_const 2
      exact ha.sub hb
    refine (hd1.sub hd2).congr_deriv ?_
    have hne : 1 + x ≠ 0 := h1x.ne'
    field_simp; ring
  have hmono : MonotoneOn f (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
    · exact fun x hx => (hderiv x hx.1).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Icc] at hx
      exact (hderiv x hx.1.le).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      rw [(hderiv x hx.1.le).deriv]
      exact div_nonneg (sq_nonneg x) (by linarith [hx.1])
  have hge := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  rw [hf0] at hge
  dsimp only [f] at hge
  linarith

private lemma log_div_sub_one_ge_inv {s : ℝ} (hs : 1 < s) :
    1 / s ≤ Real.log (s / (s - 1)) := by
  have hs_pos : 0 < s := by linarith
  have hs1_pos : 0 < s - 1 := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hs1_pos hs_pos)
  have hinv : Real.log ((s - 1) / s) = -Real.log (s / (s - 1)) := by
    rw [Real.log_div hs1_pos.ne' hs_pos.ne', Real.log_div hs_pos.ne' hs1_pos.ne']; ring
  have hsub : (s - 1) / s - 1 = -(1 / s) := by field_simp [hs_pos.ne']; ring
  linarith

private lemma betheExp_plus_n_ge_neg_half_sq {n k b : ℕ} (hn : n = k + b + 1) (hb : 2 ≤ b)
    (h4 : 4 * b + 4 ≤ n) (hb2 : b = 2 → 19 ≤ n) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 9 / 5) :
    -(u ^ 2 / 2) ≤ betheExp b n k (((k : ℝ) + 2) + u * Real.sqrt n) + (n : ℝ) := by
  have hb_r : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hn_r : (n : ℝ) = (k : ℝ) + (b : ℝ) + 1 := by exact_mod_cast hn
  have h4_r : 4 * (b : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast h4
  have hk1_ge : 3 * (b : ℝ) + 3 ≤ (k : ℝ) + 1 := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set K : ℝ := (k : ℝ) + 1
  set δ : ℝ := u * Real.sqrt n
  have hδ_nn : 0 ≤ δ := mul_nonneg hu0 (Real.sqrt_nonneg _)
  have hδ_sq : δ ^ 2 = u ^ 2 * (n : ℝ) := by
    dsimp only [δ]; rw [mul_pow, Real.sq_sqrt hn_pos.le]
  set s : ℝ := K + 1 + δ
  have hs_gt1 : 1 < s := by dsimp only [s]; linarith
  have hs_pos : 0 < s := by linarith
  have hs1_pos : 0 < s - 1 := by linarith
  -- Rewrite log bracket: (b-1)*log s - (b-2)*log(s-1) - log K = log(1 + δ/K) + (b-1)*log(s/(s-1))
  have hlog_rew : ((b : ℝ) - 1) * Real.log s - ((b : ℝ) - 2) * Real.log (s - 1) - Real.log K =
      Real.log (1 + δ / K) + ((b : ℝ) - 1) * Real.log (s / (s - 1)) := by
    have hs1_eq : s - 1 = K * (1 + δ / K) := by
      dsimp only [s]; field_simp [hk1_pos.ne']; ring
    have h1dK : 0 < 1 + δ / K := by positivity
    rw [Real.log_div hs_pos.ne' hs1_pos.ne', hs1_eq, Real.log_mul hk1_pos.ne' h1dK.ne']
    ring
  have h1 : δ / K - (δ / K) ^ 2 / 2 ≤ Real.log (1 + δ / K) :=
    log_one_add_ge_sub_half_sq (div_nonneg hδ_nn hk1_pos.le)
  have h2 : 1 / s ≤ Real.log (s / (s - 1)) := log_div_sub_one_ge_inv hs_gt1
  have hbethe_ge :
      (n : ℝ) - (s + (b : ℝ) - 1) ^ 2 / s +
        (n : ℝ) * (δ / K - (δ / K) ^ 2 / 2 + ((b : ℝ) - 1) / s) ≤
      betheExp b n k s + (n : ℝ) := by
    unfold betheExp
    change _ ≤ -(s + (b : ℝ) - 1) ^ 2 / s +
      (n : ℝ) * (((b : ℝ) - 1) * Real.log s - ((b : ℝ) - 2) * Real.log (s - 1) - Real.log K) + (n : ℝ)
    rw [hlog_rew]
    have hb1_nn : (0 : ℝ) ≤ (b : ℝ) - 1 := by linarith
    have hsum : δ / K - (δ / K) ^ 2 / 2 + ((b : ℝ) - 1) / s ≤
        Real.log (1 + δ / K) + ((b : ℝ) - 1) * Real.log (s / (s - 1)) := by
      have := mul_le_mul_of_nonneg_left h2 hb1_nn
      rw [mul_one_div] at this
      linarith
    have := mul_le_mul_of_nonneg_left hsum hn_pos.le
    rw [neg_div]
    linarith
  have hsb_eq : s + (b : ℝ) - 1 = (n : ℝ) + δ := by dsimp only [s, K]; linarith
  have halg : (n : ℝ) - (s + (b : ℝ) - 1) ^ 2 / s +
      (n : ℝ) * (δ / K - (δ / K) ^ 2 / 2 + ((b : ℝ) - 1) / s) =
      ((n : ℝ) * δ + (b : ℝ) * δ ^ 2) / (K * s) - (n : ℝ) * δ ^ 2 / (2 * K ^ 2) := by
    rw [hsb_eq]
    have hne1 : s ≠ 0 := hs_pos.ne'
    have hne2 : K ≠ 0 := hk1_pos.ne'
    have hn_eq : (n : ℝ) = K + (b : ℝ) := by dsimp only [K]; linarith
    have hs_eq : s = K + 1 + δ := rfl
    field_simp
    rw [hn_eq, hs_eq]; ring
  suffices hgoal : -(δ ^ 2 / (2 * (n : ℝ))) ≤
      ((n : ℝ) * δ + (b : ℝ) * δ ^ 2) / (K * s) - (n : ℝ) * δ ^ 2 / (2 * K ^ 2) by
    have hu2 : -(u ^ 2 / 2) = -(δ ^ 2 / (2 * (n : ℝ))) := by
      rw [hδ_sq]; field_simp [hn_pos.ne']
    have hs_def : ((k : ℝ) + 2) + u * Real.sqrt n = s := by dsimp only [s, K, δ]; ring
    rw [hs_def, hu2]
    linarith [hbethe_ge, halg]
  -- Reduce to polynomial inequality after clearing 2 * n * K^2 * s > 0
  have hden : 0 < 2 * (n : ℝ) * K ^ 2 * s := by positivity
  rw [← sub_nonneg]
  have hdiff : ((n : ℝ) * δ + (b : ℝ) * δ ^ 2) / (K * s) - (n : ℝ) * δ ^ 2 / (2 * K ^ 2) -
      (-(δ ^ 2 / (2 * (n : ℝ)))) =
      (δ * (2 * (n : ℝ) ^ 2 * K + (b : ℝ) * (((b : ℝ) - 2) * K - (b : ℝ)) * δ -
        (b : ℝ) * (2 * K + (b : ℝ)) * δ ^ 2)) / (2 * (n : ℝ) * K ^ 2 * s) := by
    have hne1 : s ≠ 0 := hs_pos.ne'
    have hne2 : K ≠ 0 := hk1_pos.ne'
    have hne3 : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hn_eq : (n : ℝ) = K + (b : ℝ) := by dsimp only [K]; linarith
    have hs_eq : s = K + 1 + δ := rfl
    field_simp
    rw [hn_eq, hs_eq]; ring
  rw [hdiff]
  refine div_nonneg (mul_nonneg hδ_nn ?_) hden.le
  -- Show 2*n^2*K + b*((b-2)*K - b)*δ - b*(2*K + b)*δ^2 ≥ 0
  have hu2_le : u ^ 2 ≤ 81 / 25 := by nlinarith
  have hterm3 : (b : ℝ) * (2 * K + (b : ℝ)) * δ ^ 2 ≤ (b : ℝ) * (2 * K + (b : ℝ)) * ((81 / 25) * (n : ℝ)) := by
    rw [hδ_sq]
    have hnn : 0 ≤ (b : ℝ) * (2 * K + (b : ℝ)) := by positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu2_le hn_pos.le) hnn
  have hsurplus : (b : ℝ) * (2 * K + (b : ℝ)) * ((81 / 25) * (n : ℝ)) + 8 * K * (n : ℝ) ≤
      2 * (n : ℝ) ^ 2 * K := by
    have h1 : (b : ℝ) ≤ K / 3 := by linarith
    have h2 : 2 * K + (b : ℝ) ≤ 7 / 3 * K := by linarith
    have h3 : (b : ℝ) * (2 * K + (b : ℝ)) * (81 / 25) ≤ (189 / 25) * (b : ℝ) * K := by
      have h3a := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (b : ℝ))
      linarith
    have h4a : 4 * (b : ℝ) + 4 ≤ (n : ℝ) := h4_r
    have h4 : (8 * (b : ℝ) + 8) * K ≤ 2 * (n : ℝ) * K :=
      mul_le_mul_of_nonneg_right (by linarith) hk1_pos.le
    have h5 : (b : ℝ) * (2 * K + (b : ℝ)) * (81 / 25) + 8 * K ≤ 2 * (n : ℝ) * K := by
      have hbK_nn : 0 ≤ (b : ℝ) * K := by positivity
      linarith
    have h6 := mul_le_mul_of_nonneg_right h5 hn_pos.le
    linarith
  by_cases hb3 : 3 ≤ b
  · have hb3_r : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb3
    have hmid : 0 ≤ (b : ℝ) * (((b : ℝ) - 2) * K - (b : ℝ)) * δ := by
      have h1 : (1 : ℝ) ≤ (b : ℝ) - 2 := by linarith
      have h2 : K ≤ ((b : ℝ) - 2) * K := by simpa using mul_le_mul_of_nonneg_right h1 hk1_pos.le
      have h3 : 0 ≤ ((b : ℝ) - 2) * K - (b : ℝ) := by linarith
      exact mul_nonneg (mul_nonneg (by linarith) h3) hδ_nn
    have h8Kn_nn : 0 ≤ 8 * K * (n : ℝ) := by positivity
    linarith
  · have hb_eq2 : b = 2 := by omega
    have hn19 : (19 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hb2 hb_eq2
    have hb2_r : (b : ℝ) = 2 := by exact_mod_cast hb_eq2
    have hK16 : 16 ≤ K := by dsimp only [K]; linarith
    have hδ_le : δ ≤ 9 / 5 * (n : ℝ) := by
      have hsq_le : Real.sqrt n ≤ (n : ℝ) := by
        rw [Real.sqrt_le_left hn_pos.le]
        have h1n : (1 : ℝ) ≤ (n : ℝ) := by linarith
        simpa [sq] using mul_le_mul_of_nonneg_right h1n hn_pos.le
      dsimp only [δ]
      exact (mul_le_mul_of_nonneg_right hu1 (Real.sqrt_nonneg n)).trans
        (mul_le_mul_of_nonneg_left hsq_le (by norm_num))
    rw [hb2_r] at hsurplus hterm3 ⊢
    have h8Kn : 8 * 16 * (n : ℝ) ≤ 8 * K * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
    linarith

private lemma betheExp_concaveOn {b n k : ℕ} (hb : 2 ≤ b) :
    ConcaveOn ℝ (Set.Ici (2 * ((b : ℝ) - 1))) (betheExp b n k) := by
  have hb_r : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  let f' : ℝ → ℝ := fun s =>
    -(1 - ((b : ℝ) - 1) ^ 2 / s ^ 2) + (n : ℝ) * (((b : ℝ) - 1) / s - ((b : ℝ) - 2) / (s - 1))
  have hd1 : ∀ s ∈ Set.Ici (2 * ((b : ℝ) - 1)), HasDerivAt (betheExp b n k) (f' s) s := by
    intro s hs
    have hs_ge : 2 * ((b : ℝ) - 1) ≤ s := hs
    have hs_pos : 0 < s := by linarith
    have hs1_pos : 0 < s - 1 := by linarith
    have hq : HasDerivAt (fun x : ℝ => -(x + (b : ℝ) - 1) ^ 2 / x)
        (-(1 - ((b : ℝ) - 1) ^ 2 / s ^ 2)) s := by
      have hnum : HasDerivAt (fun x : ℝ => -((x + (b : ℝ) - 1) ^ 2))
          (-(2 * (s + (b : ℝ) - 1))) s :=
        ((((hasDerivAt_id s).add_const (b : ℝ)).sub_const 1).pow 2).neg.congr_deriv
          (by simp only [id_eq]; ring)
      have hdiv := hnum.div (hasDerivAt_id s) hs_pos.ne'
      refine hdiv.congr_deriv ?_
      have hne : s ≠ 0 := hs_pos.ne'
      simp only [id_eq]; field_simp; ring
    have hl1 : HasDerivAt (fun x : ℝ => ((b : ℝ) - 1) * Real.log x) (((b : ℝ) - 1) / s) s := by
      have := (Real.hasDerivAt_log hs_pos.ne').const_mul ((b : ℝ) - 1)
      refine this.congr_deriv ?_; ring
    have hl2 : HasDerivAt (fun x : ℝ => ((b : ℝ) - 2) * Real.log (x - 1))
        (((b : ℝ) - 2) / (s - 1)) s := by
      have h1 : HasDerivAt (fun x : ℝ => x - 1) 1 s := (hasDerivAt_id s).sub_const 1
      have h2 := (h1.log hs1_pos.ne').const_mul ((b : ℝ) - 2)
      refine h2.congr_deriv ?_; ring
    have hlog := ((hl1.sub hl2).sub (hasDerivAt_const s (Real.log ((k : ℝ) + 1)))).const_mul (n : ℝ)
    have hcomb := hq.add hlog
    refine hcomb.congr_deriv ?_
    dsimp only [f']; ring
  have hf'_anti : AntitoneOn f' (Set.Ici (2 * ((b : ℝ) - 1))) := by
    have hd2 : ∀ s ∈ Set.Ici (2 * ((b : ℝ) - 1)),
        HasDerivAt f' (-2 * ((b : ℝ) - 1) ^ 2 / s ^ 3 -
          (n : ℝ) * (s ^ 2 - 2 * ((b : ℝ) - 1) * s + ((b : ℝ) - 1)) / (s ^ 2 * (s - 1) ^ 2)) s := by
      intro s hs
      have hs_ge : 2 * ((b : ℝ) - 1) ≤ s := hs
      have hs_pos : 0 < s := by linarith
      have hs1_pos : 0 < s - 1 := by linarith
      have h1 : HasDerivAt (fun x : ℝ => -(1 - ((b : ℝ) - 1) ^ 2 / x ^ 2))
          (-2 * ((b : ℝ) - 1) ^ 2 / s ^ 3) s := by
        have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
          simpa using hasDerivAt_pow 2 s
        have hdiv := (hasDerivAt_const s (((b : ℝ) - 1) ^ 2)).div hp (pow_ne_zero 2 hs_pos.ne')
        have hsub := ((hasDerivAt_const s (1 : ℝ)).sub hdiv).neg
        refine hsub.congr_deriv ?_
        have hne : s ≠ 0 := hs_pos.ne'
        field_simp; ring
      have h2 : HasDerivAt (fun x : ℝ => ((b : ℝ) - 1) / x) (-(((b : ℝ) - 1) / s ^ 2)) s := by
        have := (hasDerivAt_const s ((b : ℝ) - 1)).div (hasDerivAt_id s) hs_pos.ne'
        refine this.congr_deriv ?_; simp only [id_eq]; ring
      have h3 : HasDerivAt (fun x : ℝ => ((b : ℝ) - 2) / (x - 1))
          (-(((b : ℝ) - 2) / (s - 1) ^ 2)) s := by
        have := (hasDerivAt_const s ((b : ℝ) - 2)).div ((hasDerivAt_id s).sub_const 1) hs1_pos.ne'
        refine this.congr_deriv ?_; simp only [id_eq]; ring
      refine (h1.add ((h2.sub h3).const_mul (n : ℝ))).congr_deriv ?_
      have hne1 : s ≠ 0 := hs_pos.ne'
      have hne2 : s - 1 ≠ 0 := hs1_pos.ne'
      field_simp; ring
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
    · exact fun s hs => (hd2 s hs).continuousAt.continuousWithinAt
    · intro s hs; rw [interior_Ici] at hs
      exact (hd2 s (Set.Ioi_subset_Ici_self hs)).differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Ici] at hs
      rw [(hd2 s (Set.Ioi_subset_Ici_self hs)).deriv]
      have hs_ge : 2 * ((b : ℝ) - 1) ≤ s := Set.Ioi_subset_Ici_self hs
      have hs_pos : 0 < s := by linarith
      have hs1_pos : 0 < s - 1 := by linarith
      have hq1 : 0 ≤ 2 * ((b : ℝ) - 1) ^ 2 / s ^ 3 := by positivity
      have hq1_eq : -2 * ((b : ℝ) - 1) ^ 2 / s ^ 3 = -(2 * ((b : ℝ) - 1) ^ 2 / s ^ 3) := by ring
      have hquad : 0 ≤ s ^ 2 - 2 * ((b : ℝ) - 1) * s + ((b : ℝ) - 1) := by nlinarith
      have hq2 : 0 ≤ (n : ℝ) * (s ^ 2 - 2 * ((b : ℝ) - 1) * s + ((b : ℝ) - 1)) /
          (s ^ 2 * (s - 1) ^ 2) := by positivity
      linarith
  exact AntitoneOn.concaveOn_of_deriv (convex_Ici _)
    (fun s hs => (hd1 s hs).continuousAt.continuousWithinAt)
    (fun s hs => by rw [interior_Ici] at hs; exact (hd1 s (Set.Ioi_subset_Ici_self hs)).differentiableAt.differentiableWithinAt)
    (fun x hx y hy hxy => by
      rw [interior_Ici] at hx hy
      rw [(hd1 x (Set.Ioi_subset_Ici_self hx)).deriv, (hd1 y (Set.Ioi_subset_Ici_self hy)).deriv]
      exact hf'_anti (Set.Ioi_subset_Ici_self hx) (Set.Ioi_subset_Ici_self hy) hxy)

private lemma integral_exp_ge_jensen_chord {g : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hg_cont : ContinuousOn g (Set.Icc u v))
    (hg_conc : ConcaveOn ℝ (Set.Icc u v) g) :
    (v - u) * Real.exp ((g u + g v) / 2) ≤ ∫ s in u..v, Real.exp (g s) := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  have hlen_pos : 0 < v - u := by linarith
  set m : ℝ := (g u + g v) / 2
  set slope : ℝ := (g v - g u) / (v - u)
  let L : ℝ → ℝ := fun s => g u + slope * (s - u)
  have hchord : ∀ s ∈ Set.Icc u v, L s ≤ g s := by
    intro s hs
    have h1 : 0 ≤ (v - s) / (v - u) := div_nonneg (by linarith [hs.2]) hlen_pos.le
    have h2 : 0 ≤ (s - u) / (v - u) := div_nonneg (by linarith [hs.1]) hlen_pos.le
    have hsum : (v - s) / (v - u) + (s - u) / (v - u) = 1 := by
      field_simp [hlen_pos.ne']; ring
    have hcomb := hg_conc.2 (Set.left_mem_Icc.mpr huv) (Set.right_mem_Icc.mpr huv) h1 h2 hsum
    have hx_eq : ((v - s) / (v - u)) • u + ((s - u) / (v - u)) • v = s := by
      simp only [smul_eq_mul]; field_simp [hlen_pos.ne']; ring
    have hL_eq : ((v - s) / (v - u)) • g u + ((s - u) / (v - u)) • g v = L s := by
      simp only [smul_eq_mul, L, slope]; field_simp [hlen_pos.ne']; ring
    rw [hx_eq, hL_eq] at hcomb
    exact hcomb
  have htan : ∀ s ∈ Set.Icc u v, Real.exp m * (1 + (L s - m)) ≤ Real.exp (g s) := by
    intro s hs
    have h1 : 1 + (L s - m) ≤ Real.exp (L s - m) := by linarith [Real.add_one_le_exp (L s - m)]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos m).le
    rw [← Real.exp_add, add_sub_cancel] at h2
    exact h2.trans (Real.exp_le_exp.mpr (hchord s hs))
  have hint_tan : ∫ s in u..v, Real.exp m * (1 + (L s - m)) = (v - u) * Real.exp m := by
    have hF : ∀ s ∈ Set.uIcc u v,
        HasDerivAt (fun x : ℝ => Real.exp m * ((x - u) + slope / 2 * (x - u) ^ 2 +
          (g u - m) * (x - u)))
          (Real.exp m * (1 + (L s - m))) s := by
      intro s _
      have hd1 : HasDerivAt (fun x : ℝ => x - u) 1 s := (hasDerivAt_id s).sub_const u
      have hd2 : HasDerivAt (fun x : ℝ => slope / 2 * (x - u) ^ 2) (slope * (s - u)) s := by
        have := (hd1.pow 2).const_mul (slope / 2)
        refine this.congr_deriv ?_; ring
      have hd3 : HasDerivAt (fun x : ℝ => (g u - m) * (x - u)) (g u - m) s := by
        simpa using hd1.const_mul (g u - m)
      refine ((hd1.add hd2).add hd3).const_mul (Real.exp m) |>.congr_deriv ?_
      dsimp only [L]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous (fun s => Real.exp m * (1 + (L s - m)))).intervalIntegrable u v)]
    dsimp only [m, slope]
    field_simp [hlen_pos.ne']; ring
  rw [← hint_tan]
  refine intervalIntegral.integral_mono_on huv
    ((by fun_prop : Continuous (fun s => Real.exp m * (1 + (L s - m)))).intervalIntegrable u v)
    ((Real.continuous_exp.comp_continuousOn hg_cont).intervalIntegrable_of_Icc huv) htan

private lemma rhs_integral_ge_s_interval {n k b : ℕ} (hn : n = k + b + 1) (hb : 2 ≤ b)
    {B : Matrix (Fin n) (Fin n) ℕ} (hB : B ∈ regular n (k + 1))
    {s₁ s₂ : ℝ} (hs1 : 4 * (b : ℝ) / 3 + 1 ≤ s₁) (hs12 : s₁ ≤ s₂) :
    let wB := fun x : ℝ =>
      ∑ σ : Equiv.Perm (Fin n), ∑ S : Finset (Fin n),
      ((∏ i ∈ S, ((B (σ i) i : ℝ) - 1)) / (n - S.card).factorial / ((k + 1 : ℕ) : ℝ) ^ n) *
        (Real.exp (-x) * x ^ (n - S.card))
    let a := 7 * (b : ℝ) / 3
    let c := (b : ℝ) - 1
    (∫ s in s₁..s₂, Real.exp (betheExp b n k s) * (1 - ((b : ℝ) - 1) ^ 2 / s ^ 2)) ≤
      ∫ x in Set.Ioi (a ^ 2 / (a - c)), wB x := by
  intro wB a c
  have hb_r : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  let f : ℝ → ℝ := fun s => (s + (b : ℝ) - 1) ^ 2 / s
  let f' : ℝ → ℝ := fun s => 1 - ((b : ℝ) - 1) ^ 2 / s ^ 2
  have hs_gt_b1 : ∀ s ∈ Set.uIcc s₁ s₂, (b : ℝ) - 1 < s := by
    intro s hs; rw [Set.uIcc_of_le hs12] at hs; linarith [hs.1]
  have hf_deriv : ∀ s ∈ Set.uIcc s₁ s₂, HasDerivAt f (f' s) s := by
    intro s hs
    have hs_pos : 0 < s := by linarith [hs_gt_b1 s hs]
    have h2 : HasDerivAt (fun x : ℝ => (x + (b : ℝ) - 1) ^ 2) (2 * (s + (b : ℝ) - 1)) s :=
      ((((hasDerivAt_id s).add_const (b : ℝ)).sub_const 1).pow 2).congr_deriv
        (by simp only [id_eq]; ring)
    refine (h2.div (hasDerivAt_id s) hs_pos.ne').congr_deriv ?_
    dsimp only [f']; simp only [id_eq]; field_simp [hs_pos.ne']; ring
  have hf'_cont : ContinuousOn f' (Set.uIcc s₁ s₂) := by
    intro s hs
    have hs_pos : 0 < s := by linarith [hs_gt_b1 s hs]
    exact (ContinuousAt.sub continuousAt_const
      (ContinuousAt.div continuousAt_const (continuousAt_id.pow 2) (pow_ne_zero 2 hs_pos.ne'))).continuousWithinAt
  have hrook := OMA.R_minc_normalized_minimum_permanent_monotonicity_R2.rook_integral B (k + 1)
  have hwB_cont : Continuous wB := hrook.1
  have hwB_int : IntegrableOn wB (Set.Ioi 0) volume := hrook.2.1
  have hsubst := intervalIntegral.integral_comp_mul_deriv hf_deriv hf'_cont hwB_cont
  have hf_mono : ∀ s₁' s₂', (b : ℝ) - 1 < s₁' → s₁' ≤ s₂' → f s₁' ≤ f s₂' := by
    intro u v hu huv
    dsimp only [f]
    have hu_pos : 0 < u := by linarith
    have hv_pos : 0 < v := by linarith
    rw [div_le_div_iff₀ hu_pos hv_pos]
    have hid : (v + (b : ℝ) - 1) ^ 2 * u - (u + (b : ℝ) - 1) ^ 2 * v =
        (v - u) * (u * v - ((b : ℝ) - 1) ^ 2) := by ring
    have huv_prod : ((b : ℝ) - 1) ^ 2 < u * v := by nlinarith
    nlinarith
  have hxB_eq : f (4 * (b : ℝ) / 3 + 1) = a ^ 2 / (a - c) := by
    dsimp only [f, a, c]
    have h1 : 4 * (b : ℝ) / 3 + 1 ≠ 0 := by linarith
    have h2 : 7 * (b : ℝ) / 3 - ((b : ℝ) - 1) ≠ 0 := by linarith
    rw [div_eq_div_iff h1 h2]; ring
  have hxB_pos : 0 < a ^ 2 / (a - c) := by
    dsimp only [a, c]; exact div_pos (sq_pos_of_pos (by linarith)) (by linarith)
  have hfs1_ge : a ^ 2 / (a - c) ≤ f s₁ := by
    rw [← hxB_eq]; exact hf_mono _ _ (by linarith) hs1
  have hfs12 : f s₁ ≤ f s₂ := hf_mono _ _ (by linarith) hs12
  have hwB_nn_Ioi : ∀ x ∈ Set.Ioi (a ^ 2 / (a - c)), 0 ≤ wB x := by
    intro x hx
    have hx_gt : 4 * ((b : ℝ) - 1) < x := by
      have hx_b : 4 * ((b : ℝ) - 1) < a ^ 2 / (a - c) := by
        dsimp only [a, c]
        rw [lt_div_iff₀ (by linarith)]
        nlinarith
      linarith [hx.out]
    have hx_nn : 0 ≤ x := by linarith
    dsimp only [wB]
    rw [rook_sum_eq_mu B x hx_nn, ← matchingPoly_eval_nonneg B hx_nn]
    exact mul_nonneg (by positivity)
      (matchingPoly_pos_of_gt_four_mul (by omega : n = (k + 1) + b) hb hB hx_gt).le
  have hstep1 : (∫ s in s₁..s₂, Real.exp (betheExp b n k s) * f' s) ≤
      ∫ s in s₁..s₂, (wB ∘ f) s * f' s := by
    refine intervalIntegral.integral_mono_on hs12 ?_ ?_ ?_
    · have hcont_e : ContinuousOn (fun s => Real.exp (betheExp b n k s)) (Set.Icc s₁ s₂) := by
        refine Real.continuous_exp.comp_continuousOn ?_
        intro s hs
        have hs_pos : 0 < s := by linarith [hs.1]
        have hs1_pos : 0 < s - 1 := by linarith [hs.1]
        have hd1 : ContinuousAt (fun x : ℝ => -(x + (b : ℝ) - 1) ^ 2 / x) s := by fun_prop (disch := positivity)
        have hd2 : ContinuousAt (fun x : ℝ => ((b : ℝ) - 1) * Real.log x -
            ((b : ℝ) - 2) * Real.log (x - 1) - Real.log ((k : ℝ) + 1)) s :=
          ContinuousAt.sub (ContinuousAt.sub (continuousAt_const.mul (Real.continuousAt_log hs_pos.ne'))
            (continuousAt_const.mul (ContinuousAt.log (continuousAt_id.sub continuousAt_const) hs1_pos.ne')))
            continuousAt_const
        exact (hd1.add (continuousAt_const.mul hd2)).continuousWithinAt
      exact (hcont_e.mul (by rw [← Set.uIcc_of_le hs12]; exact hf'_cont)).intervalIntegrable_of_Icc hs12
    · have hcf : ContinuousOn f (Set.Icc s₁ s₂) := fun s hs =>
        (hf_deriv s (by rw [Set.uIcc_of_le hs12]; exact hs)).continuousAt.continuousWithinAt
      exact ((hwB_cont.comp_continuousOn hcf).mul
        (by rw [← Set.uIcc_of_le hs12]; exact hf'_cont)).intervalIntegrable_of_Icc hs12
    · intro s hs
      have hgt : (b : ℝ) - 1 < s := by linarith [hs.1]
      have hf'_nn : 0 ≤ f' s := by
        dsimp only [f']
        have h1 : ((b : ℝ) - 1) ^ 2 ≤ s ^ 2 := by nlinarith
        have h2 : ((b : ℝ) - 1) ^ 2 / s ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos (by linarith))).mpr h1
        linarith
      have hfx_nn : 0 ≤ f s := div_nonneg (sq_nonneg _) (by linarith)
      have hw_ge : Real.exp (betheExp b n k s) ≤ (wB ∘ f) s := by
        simp only [Function.comp_apply, wB]
        rw [rook_sum_eq_mu B (f s) hfx_nn, ← matchingPoly_eval_nonneg B hfx_nn]
        exact betheExp_le_w_B hn hb hB hgt
      exact mul_le_mul_of_nonneg_right hw_ge hf'_nn
  rw [hsubst, intervalIntegral.integral_of_le hfs12] at hstep1
  have hsub_set : Set.Ioc (f s₁) (f s₂) ⊆ Set.Ioi (a ^ 2 / (a - c)) :=
    fun x hx => lt_of_le_of_lt hfs1_ge hx.1
  have hint_Ioi : IntegrableOn wB (Set.Ioi (a ^ 2 / (a - c))) volume :=
    hwB_int.mono_set (fun x hx => lt_trans hxB_pos hx)
  exact hstep1.trans (MeasureTheory.setIntegral_mono_set hint_Ioi
    (ae_restrict_of_forall_mem measurableSet_Ioi hwB_nn_Ioi)
    (Eventually.of_forall hsub_set))

private lemma exp_neg_ge_alt5 {t : ℝ} (ht : 0 ≤ t) :
    1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 ≤ Real.exp (-t) := by
  let P : ℝ → ℝ := fun x => 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120
  let F : ℝ → ℝ := fun x => Real.exp x * P x
  have hF0 : F 0 = 1 := by simp [F, P]
  have hdF : ∀ x : ℝ, HasDerivAt F (-(Real.exp x * x ^ 5 / 120)) x := by
    intro x
    have hP : HasDerivAt P (-1 + x - x ^ 2 / 2 + x ^ 3 / 6 - x ^ 4 / 24) x := by
      have h0 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := hasDerivAt_const x 1
      have h1 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
      have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x :=
        ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
      have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 6) (x ^ 2 / 2) x :=
        ((hasDerivAt_pow 3 x).div_const 6).congr_deriv (by ring)
      have h4 : HasDerivAt (fun y : ℝ => y ^ 4 / 24) (x ^ 3 / 6) x :=
        ((hasDerivAt_pow 4 x).div_const 24).congr_deriv (by ring)
      have h5 : HasDerivAt (fun y : ℝ => y ^ 5 / 120) (x ^ 4 / 24) x :=
        ((hasDerivAt_pow 5 x).div_const 120).congr_deriv (by ring)
      exact (((((h0.sub h1).add h2).sub h3).add h4).sub h5).congr_deriv (by ring)
    exact ((Real.hasDerivAt_exp x).mul hP).congr_deriv (by dsimp only [P]; ring)
  have hanti : AntitoneOn F (Set.Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) ?_ ?_ ?_
    · exact fun x _ => (hdF x).continuousAt.continuousWithinAt
    · exact fun x _ => (hdF x).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx; rw [(hdF x).deriv]
      have hxnn : 0 ≤ x := hx.1.le
      have hpos : 0 ≤ Real.exp x * x ^ 5 / 120 := by positivity
      linarith
  have hFt : F t ≤ F 0 := hanti (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  rw [hF0] at hFt
  have hmul := mul_le_mul_of_nonneg_left hFt (Real.exp_pos (-t)).le
  dsimp only [F] at hmul
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_one] at hmul
  exact hmul

private lemma exp_neg_ge_alt7 {t : ℝ} (ht : 0 ≤ t) :
    1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 + t ^ 6 / 720 - t ^ 7 / 5040 ≤
      Real.exp (-t) := by
  let P : ℝ → ℝ := fun x =>
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720 - x ^ 7 / 5040
  let F : ℝ → ℝ := fun x => Real.exp x * P x
  have hF0 : F 0 = 1 := by simp [F, P]
  have hdF : ∀ x : ℝ, HasDerivAt F (-(Real.exp x * x ^ 7 / 5040)) x := by
    intro x
    have hP : HasDerivAt P (-1 + x - x ^ 2 / 2 + x ^ 3 / 6 - x ^ 4 / 24 + x ^ 5 / 120 - x ^ 6 / 720) x := by
      have h0 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := hasDerivAt_const x 1
      have h1 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
      have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x :=
        ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
      have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 6) (x ^ 2 / 2) x :=
        ((hasDerivAt_pow 3 x).div_const 6).congr_deriv (by ring)
      have h4 : HasDerivAt (fun y : ℝ => y ^ 4 / 24) (x ^ 3 / 6) x :=
        ((hasDerivAt_pow 4 x).div_const 24).congr_deriv (by ring)
      have h5 : HasDerivAt (fun y : ℝ => y ^ 5 / 120) (x ^ 4 / 24) x :=
        ((hasDerivAt_pow 5 x).div_const 120).congr_deriv (by ring)
      have h6 : HasDerivAt (fun y : ℝ => y ^ 6 / 720) (x ^ 5 / 120) x :=
        ((hasDerivAt_pow 6 x).div_const 720).congr_deriv (by ring)
      have h7 : HasDerivAt (fun y : ℝ => y ^ 7 / 5040) (x ^ 6 / 720) x :=
        ((hasDerivAt_pow 7 x).div_const 5040).congr_deriv (by ring)
      exact (((((((h0.sub h1).add h2).sub h3).add h4).sub h5).add h6).sub h7).congr_deriv (by ring)
    exact ((Real.hasDerivAt_exp x).mul hP).congr_deriv (by dsimp only [P]; ring)
  have hanti : AntitoneOn F (Set.Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) ?_ ?_ ?_
    · exact fun x _ => (hdF x).continuousAt.continuousWithinAt
    · exact fun x _ => (hdF x).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx; rw [(hdF x).deriv]
      have hxnn : 0 ≤ x := hx.1.le
      have hpos : 0 ≤ Real.exp x * x ^ 7 / 5040 := by positivity
      linarith
  have hFt : F t ≤ F 0 := hanti (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  rw [hF0] at hFt
  have hmul := mul_le_mul_of_nonneg_left hFt (Real.exp_pos (-t)).le
  dsimp only [F] at hmul
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_one] at hmul
  exact hmul

private lemma rhs_universal_lb {n k b : ℕ} (hn : n = k + b + 1) (hb : 2 ≤ b)
    (h4 : 4 * b + 4 ≤ n) (hb2 : b = 2 → 19 ≤ n)
    {B : Matrix (Fin n) (Fin n) ℕ} (hB : B ∈ regular n (k + 1)) :
    let wB := fun x : ℝ =>
      ∑ σ : Equiv.Perm (Fin n), ∑ S : Finset (Fin n),
      ((∏ i ∈ S, ((B (σ i) i : ℝ) - 1)) / (n - S.card).factorial / ((k + 1 : ℕ) : ℝ) ^ n) *
        (Real.exp (-x) * x ^ (n - S.card))
    let a := 7 * (b : ℝ) / 3
    let c := (b : ℝ) - 1
    (88 / 100 : ℝ) * Real.sqrt n * Real.exp (-(n : ℝ)) ≤
      ∫ x in Set.Ioi (a ^ 2 / (a - c)), wB x := by
  intro wB a c
  have hb_r : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hn_r : (n : ℝ) = (k : ℝ) + (b : ℝ) + 1 := by exact_mod_cast hn
  have h4_r : 4 * (b : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast h4
  have hk2_ge : 3 * (b : ℝ) + 4 ≤ (k : ℝ) + 2 := by linarith
  have hs0_ge : 4 * (b : ℝ) / 3 + 1 ≤ (k : ℝ) + 2 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  set s0 : ℝ := (k : ℝ) + 2
  set s1 : ℝ := s0 + (9 / 5 : ℝ) * Real.sqrt n
  have hs01 : s0 ≤ s1 := by dsimp only [s1]; linarith
  have hmain := rhs_integral_ge_s_interval hn hb hB hs0_ge hs01
  -- Lower bound Jacobian on [s0, s1] by 8/9: (b-1)/s <= (b-1)/(3b+4) < 1/3 => 1 - (b-1)^2/s^2 >= 8/9!
  have hjac_ge : ∀ s ∈ Set.Icc s0 s1, (8 / 9 : ℝ) ≤ 1 - ((b : ℝ) - 1) ^ 2 / s ^ 2 := by
    intro s hs
    have hs_ge : 3 * ((b : ℝ) - 1) ≤ s := by linarith [hs.1]
    have hs_pos : 0 < s := by linarith
    have hdiv : ((b : ℝ) - 1) ^ 2 / s ^ 2 ≤ 1 / 9 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hs_pos) (by norm_num)]
      nlinarith
    linarith
  -- Step function lower bound on 5 subintervals of [0, 9/5] (each width 9/25 = 0.36)
  have hstep_int : ∀ (u₀ u₁ c_lb : ℝ), 0 ≤ u₀ → u₀ ≤ u₁ → u₁ ≤ 9 / 5 →
      c_lb ≤ Real.exp (-(u₁ ^ 2 / 2)) →
      (8 / 9 : ℝ) * (u₁ - u₀) * Real.sqrt n * c_lb * Real.exp (-(n : ℝ)) ≤
      ∫ s in (s0 + u₀ * Real.sqrt n)..(s0 + u₁ * Real.sqrt n),
        Real.exp (betheExp b n k s) * (1 - ((b : ℝ) - 1) ^ 2 / s ^ 2) := by
    intro u₀ u₁ c_lb hu0 hu01 hu1 hc_lb
    have hle_end : s0 + u₀ * Real.sqrt n ≤ s0 + u₁ * Real.sqrt n := by nlinarith
    have hconst : (8 / 9 : ℝ) * (u₁ - u₀) * Real.sqrt n * c_lb * Real.exp (-(n : ℝ)) =
        ∫ _ in (s0 + u₀ * Real.sqrt n)..(s0 + u₁ * Real.sqrt n),
          (Real.exp (-(n : ℝ)) * c_lb) * (8 / 9 : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hconst]
    refine intervalIntegral.integral_mono_on hle_end intervalIntegrable_const ?_ ?_
    · have hcont : ContinuousOn
          (fun s => Real.exp (betheExp b n k s) * (1 - ((b : ℝ) - 1) ^ 2 / s ^ 2))
          (Set.Icc (s0 + u₀ * Real.sqrt n) (s0 + u₁ * Real.sqrt n)) := by
        intro s hs
        have hs_pos : 0 < s := by linarith [hs.1, mul_nonneg hu0 hsq_pos.le]
        have hs1_pos : 0 < s - 1 := by linarith [hs.1, mul_nonneg hu0 hsq_pos.le]
        have hc1 : ContinuousAt (fun x : ℝ => -(x + (b : ℝ) - 1) ^ 2 / x) s := by fun_prop (disch := positivity)
        have hc2 : ContinuousAt (fun x : ℝ => ((b : ℝ) - 1) * Real.log x -
            ((b : ℝ) - 2) * Real.log (x - 1) - Real.log ((k : ℝ) + 1)) s :=
          ContinuousAt.sub (ContinuousAt.sub (continuousAt_const.mul (Real.continuousAt_log hs_pos.ne'))
            (continuousAt_const.mul (ContinuousAt.log (continuousAt_id.sub continuousAt_const) hs1_pos.ne')))
            continuousAt_const
        have hc3 : ContinuousAt (fun x : ℝ => 1 - ((b : ℝ) - 1) ^ 2 / x ^ 2) s := by fun_prop (disch := positivity)
        exact ((Real.continuous_exp.continuousAt.comp (hc1.add (continuousAt_const.mul hc2))).mul hc3).continuousWithinAt
      exact hcont.intervalIntegrable_of_Icc hle_end
    · intro s hs
      set u := (s - s0) / Real.sqrt n
      have hu_nn : 0 ≤ u := div_nonneg (by linarith [hs.1, mul_nonneg hu0 hsq_pos.le]) hsq_pos.le
      have hu_le1 : u ≤ u₁ := (div_le_iff₀ hsq_pos).mpr (by linarith [hs.2])
      have hs_eq : s0 + u * Real.sqrt n = s := by
        dsimp only [u]; rw [div_mul_cancel₀ _ hsq_pos.ne']; ring
      have hge := betheExp_plus_n_ge_neg_half_sq hn hb h4 hb2 hu_nn (hu_le1.trans hu1)
      rw [show (k : ℝ) + 2 + u * Real.sqrt n = s from hs_eq] at hge
      have hexp_ge : Real.exp (-(n : ℝ)) * c_lb ≤ Real.exp (betheExp b n k s) := by
        have h1 : Real.exp (-(n : ℝ)) * c_lb ≤ Real.exp (-(n : ℝ)) * Real.exp (-(u₁ ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hc_lb (Real.exp_pos _).le
        rw [← Real.exp_add] at h1
        have hu2 : u ^ 2 ≤ u₁ ^ 2 := by nlinarith
        exact h1.trans (Real.exp_le_exp.mpr (by linarith))
      have hjac := hjac_ge s ⟨by linarith [hs.1, mul_nonneg hu0 hsq_pos.le],
        by dsimp only [s1]; linarith [hs.2, mul_le_mul_of_nonneg_right hu1 hsq_pos.le]⟩
      have hpos_lhs : 0 ≤ Real.exp (betheExp b n k s) := (Real.exp_pos _).le
      nlinarith [hexp_ge, hjac, hpos_lhs]
  -- Evaluate 5 steps with explicit rational lower bounds from exp_neg_ge_alt7!
  have hc1 : (93 / 100 : ℝ) ≤ Real.exp (-((9 / 25 : ℝ) ^ 2 / 2)) := by
    refine le_trans ?_ (exp_neg_ge_alt7 (by norm_num : (0 : ℝ) ≤ (9 / 25) ^ 2 / 2))
    norm_num
  have hc2 : (77 / 100 : ℝ) ≤ Real.exp (-((18 / 25 : ℝ) ^ 2 / 2)) := by
    refine le_trans ?_ (exp_neg_ge_alt7 (by norm_num : (0 : ℝ) ≤ (18 / 25) ^ 2 / 2))
    norm_num
  have hc3 : (55 / 100 : ℝ) ≤ Real.exp (-((27 / 25 : ℝ) ^ 2 / 2)) := by
    refine le_trans ?_ (exp_neg_ge_alt7 (by norm_num : (0 : ℝ) ≤ (27 / 25) ^ 2 / 2))
    norm_num
  have hc4 : (35 / 100 : ℝ) ≤ Real.exp (-((36 / 25 : ℝ) ^ 2 / 2)) := by
    refine le_trans ?_ (exp_neg_ge_alt7 (by norm_num : (0 : ℝ) ≤ (36 / 25) ^ 2 / 2))
    norm_num
  have hc5 : (19 / 100 : ℝ) ≤ Real.exp (-((9 / 5 : ℝ) ^ 2 / 2)) := by
    refine le_trans ?_ (exp_neg_ge_alt7 (by norm_num : (0 : ℝ) ≤ (9 / 5) ^ 2 / 2))
    norm_num
  -- Split integral over [s0, s1] into the 5 pieces!
  let g_int : ℝ → ℝ := fun s => Real.exp (betheExp b n k s) * (1 - ((b : ℝ) - 1) ^ 2 / s ^ 2)
  have hg_cont_all : ContinuousOn g_int (Set.Icc s0 s1) := by
    intro s hs
    have hs_pos : 0 < s := by linarith [hs.1]
    have hs1_pos : 0 < s - 1 := by linarith [hs.1]
    have hc1' : ContinuousAt (fun x : ℝ => -(x + (b : ℝ) - 1) ^ 2 / x) s := by fun_prop (disch := positivity)
    have hc2' : ContinuousAt (fun x : ℝ => ((b : ℝ) - 1) * Real.log x -
        ((b : ℝ) - 2) * Real.log (x - 1) - Real.log ((k : ℝ) + 1)) s :=
      ContinuousAt.sub (ContinuousAt.sub (continuousAt_const.mul (Real.continuousAt_log hs_pos.ne'))
        (continuousAt_const.mul (ContinuousAt.log (continuousAt_id.sub continuousAt_const) hs1_pos.ne')))
        continuousAt_const
    have hc3' : ContinuousAt (fun x : ℝ => 1 - ((b : ℝ) - 1) ^ 2 / x ^ 2) s := by fun_prop (disch := positivity)
    exact ((Real.continuous_exp.continuousAt.comp (hc1'.add (continuousAt_const.mul hc2'))).mul hc3').continuousWithinAt
  have hint_sub : ∀ u₀ u₁, 0 ≤ u₀ → u₀ ≤ u₁ → u₁ ≤ 9 / 5 →
      IntervalIntegrable g_int volume (s0 + u₀ * Real.sqrt n) (s0 + u₁ * Real.sqrt n) := by
    intro u₀ u₁ hu0 hu01 hu1
    have hle : s0 + u₀ * Real.sqrt n ≤ s0 + u₁ * Real.sqrt n := by nlinarith
    exact (hg_cont_all.mono (Set.Icc_subset_Icc (by nlinarith)
      (by dsimp only [s1]; nlinarith))).intervalIntegrable_of_Icc hle
  have hsplit : ∫ s in s0..s1, g_int s =
      (∫ s in (s0 + 0 * Real.sqrt n)..(s0 + (9 / 25 : ℝ) * Real.sqrt n), g_int s) +
      (∫ s in (s0 + (9 / 25 : ℝ) * Real.sqrt n)..(s0 + (18 / 25 : ℝ) * Real.sqrt n), g_int s) +
      (∫ s in (s0 + (18 / 25 : ℝ) * Real.sqrt n)..(s0 + (27 / 25 : ℝ) * Real.sqrt n), g_int s) +
      (∫ s in (s0 + (27 / 25 : ℝ) * Real.sqrt n)..(s0 + (36 / 25 : ℝ) * Real.sqrt n), g_int s) +
      (∫ s in (s0 + (36 / 25 : ℝ) * Real.sqrt n)..(s0 + (9 / 5 : ℝ) * Real.sqrt n), g_int s) := by
    have h0 : s0 + 0 * Real.sqrt n = s0 := by ring
    have ha1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub 0 (9/25) (by norm_num) (by norm_num) (by norm_num))
      (hint_sub (9/25) (18/25) (by norm_num) (by norm_num) (by norm_num))
    have ha2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub 0 (18/25) (by norm_num) (by norm_num) (by norm_num))
      (hint_sub (18/25) (27/25) (by norm_num) (by norm_num) (by norm_num))
    have ha3 := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub 0 (27/25) (by norm_num) (by norm_num) (by norm_num))
      (hint_sub (27/25) (36/25) (by norm_num) (by norm_num) (by norm_num))
    have ha4 := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub 0 (36/25) (by norm_num) (by norm_num) (by norm_num))
      (hint_sub (36/25) (9/5) (by norm_num) (by norm_num) (by norm_num))
    have hcomb : ∫ s in (s0 + 0 * Real.sqrt n)..(s0 + (9 / 5 : ℝ) * Real.sqrt n), g_int s =
        (∫ s in (s0 + 0 * Real.sqrt n)..(s0 + (9 / 25 : ℝ) * Real.sqrt n), g_int s) +
        (∫ s in (s0 + (9 / 25 : ℝ) * Real.sqrt n)..(s0 + (18 / 25 : ℝ) * Real.sqrt n), g_int s) +
        (∫ s in (s0 + (18 / 25 : ℝ) * Real.sqrt n)..(s0 + (27 / 25 : ℝ) * Real.sqrt n), g_int s) +
        (∫ s in (s0 + (27 / 25 : ℝ) * Real.sqrt n)..(s0 + (36 / 25 : ℝ) * Real.sqrt n), g_int s) +
        (∫ s in (s0 + (36 / 25 : ℝ) * Real.sqrt n)..(s0 + (9 / 5 : ℝ) * Real.sqrt n), g_int s) := by
      linarith [ha1, ha2, ha3, ha4]
    change ∫ s in s0..(s0 + (9 / 5 : ℝ) * Real.sqrt n), g_int s = _
    rw [← h0]
    simpa only [h0] using hcomb
  have hi1 := hstep_int 0 (9/25) (93/100) (by norm_num) (by norm_num) (by norm_num) hc1
  have hi2 := hstep_int (9/25) (18/25) (77/100) (by norm_num) (by norm_num) (by norm_num) hc2
  have hi3 := hstep_int (18/25) (27/25) (55/100) (by norm_num) (by norm_num) (by norm_num) hc3
  have hi4 := hstep_int (27/25) (36/25) (35/100) (by norm_num) (by norm_num) (by norm_num) hc4
  have hi5 := hstep_int (36/25) (9/5) (19/100) (by norm_num) (by norm_num) (by norm_num) hc5
  have hsum_ge : (88 / 100 : ℝ) * Real.sqrt n * Real.exp (-(n : ℝ)) ≤ ∫ s in s0..s1, g_int s := by
    rw [hsplit]
    have hcoeff : (88 / 100 : ℝ) ≤ (8 / 9) * (9 / 25) * (93 / 100 + 77 / 100 + 55 / 100 + 35 / 100 + 19 / 100) := by
      norm_num
    have hpos_se : 0 ≤ Real.sqrt n * Real.exp (-(n : ℝ)) := mul_nonneg hsq_pos.le (Real.exp_pos _).le
    nlinarith [hi1, hi2, hi3, hi4, hi5, hcoeff, hpos_se]
  exact hsum_ge.trans hmain

/-! ### Section 5: Fixed-point integer arithmetic and soundness -/

private def S : Int := 1000000

private lemma S_pos_int : (0 : Int) < S := by decide
private lemma S_pos_real : (0 : ℝ) < (S : ℝ) := by norm_num [S]

private def mulLo (a b : Int) : Int := (a * b) / S
private def mulHi (a b : Int) : Int := (a * b + S - 1) / S
private def divLo (a b : Int) : Int := (a * S) / b
private def divHi (a b : Int) : Int := (a * S + b - 1) / b

private lemma int_ediv_le {a b : Int} (hb : 0 < b) :
    ((a / b : Int) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have h1 : (a / b) * b ≤ a := Int.ediv_mul_le a hb.ne'
  have h1r : ((a / b : Int) : ℝ) * (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast h1
  have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  exact (le_div_iff₀ hbr).mpr h1r

private lemma le_int_ediv_ceil {a b : Int} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : Int) : ℝ) := by
  have hmod := Int.mul_ediv_add_emod (a + b - 1) b
  have hlt := Int.add_one_le_of_lt (Int.emod_lt_of_pos (a + b - 1) hb)
  have h1 : a ≤ b * ((a + b - 1) / b) := by linarith
  have h1r : (a : ℝ) ≤ (b : ℝ) * (((a + b - 1) / b : Int) : ℝ) := by exact_mod_cast h1
  have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  exact (div_le_iff₀ hbr).mpr (by linarith)

private lemma mulLo_sound (a b : Int) :
    ((mulLo a b : Int) : ℝ) / S ≤ ((a : ℝ) / S) * ((b : ℝ) / S) := by
  unfold mulLo
  have h := int_ediv_le (a := a * b) S_pos_int
  have hS := S_pos_real
  have hdiv := div_le_div_of_nonneg_right h hS.le
  push_cast at hdiv
  calc ((a * b / S : Int) : ℝ) / (S : ℝ)
      ≤ ((a : ℝ) * (b : ℝ) / (S : ℝ)) / (S : ℝ) := hdiv
    _ = ((a : ℝ) / S) * ((b : ℝ) / S) := by ring

private lemma mulHi_sound (a b : Int) :
    ((a : ℝ) / S) * ((b : ℝ) / S) ≤ ((mulHi a b : Int) : ℝ) / S := by
  unfold mulHi
  have h := le_int_ediv_ceil (a := a * b) S_pos_int
  have hS := S_pos_real
  have hdiv := div_le_div_of_nonneg_right h hS.le
  push_cast at hdiv
  calc ((a : ℝ) / S) * ((b : ℝ) / S)
      = ((a : ℝ) * (b : ℝ) / (S : ℝ)) / (S : ℝ) := by ring
    _ ≤ (((a * b + S - 1) / S : Int) : ℝ) / (S : ℝ) := hdiv

private lemma divLo_sound {a b : Int} (hb : 0 < b) :
    ((divLo a b : Int) : ℝ) / S ≤ (a : ℝ) / (b : ℝ) := by
  unfold divLo
  have h := int_ediv_le (a := a * S) hb
  have hS := S_pos_real
  have hdiv := div_le_div_of_nonneg_right h hS.le
  push_cast at hdiv
  calc (((a * S) / b : Int) : ℝ) / (S : ℝ)
      ≤ ((a : ℝ) * (S : ℝ) / (b : ℝ)) / (S : ℝ) := hdiv
    _ = (a : ℝ) / (b : ℝ) := by field_simp [hS.ne']

private lemma divHi_sound {a b : Int} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((divHi a b : Int) : ℝ) / S := by
  unfold divHi
  have h := le_int_ediv_ceil (a := a * S) hb
  have hS := S_pos_real
  have hdiv := div_le_div_of_nonneg_right h hS.le
  push_cast at hdiv
  calc (a : ℝ) / (b : ℝ)
      = ((a : ℝ) * (S : ℝ) / (b : ℝ)) / (S : ℝ) := by field_simp [hS.ne']
    _ ≤ (((a * S + b - 1) / b : Int) : ℝ) / (S : ℝ) := hdiv

private def expLoSmall (x : Int) : Int :=
  let t1 := x
  let t2 := (t1 * x) / (2 * S)
  let t3 := (t2 * x) / (3 * S)
  let t4 := (t3 * x) / (4 * S)
  let t5 := (t4 * x) / (5 * S)
  let t6 := (t5 * x) / (6 * S)
  S + t1 + t2 + t3 + t4 + t5 + t6

private def expNegLoSmall (x : Int) : Int :=
  let x2 := (x * x) / S
  let x2h := (x * x + S - 1) / S
  let x3h := (x2h * x + S - 1) / S
  let x4 := (x2 * x2) / S
  let x5h := (x3h * x2h + S - 1) / S
  S - x + x2 / 2 - (x3h + 5) / 6 + x4 / 24 - (x5h + 119) / 120

private def expHiSmall (x : Int) : Int := divHi S (expNegLoSmall x)

private def expLoNonneg : Nat → Int → Int
  | 0, x => expLoSmall x
  | fuel + 1, x =>
    if x ≤ S / 2 then expLoSmall x
    else
      let h := expLoNonneg fuel (x / 2)
      mulLo h h

private def expHiNonneg : Nat → Int → Int
  | 0, x => expHiSmall x
  | fuel + 1, x =>
    if x ≤ S / 2 then expHiSmall x
    else
      let h := expHiNonneg fuel ((x + 1) / 2)
      mulHi h h

private def expLo (x : Int) : Int :=
  if 0 ≤ x then expLoNonneg 6 x
  else if -x ≤ 32 * S then divLo S (expHiNonneg 6 (-x))
  else 0

private def expHi (x : Int) : Int :=
  if 0 ≤ x then expHiNonneg 6 x else divHi S (expLoNonneg 6 (-x))

private def expHiNonpos (x : Int) : Option Int :=
  if x < -20 * S then some 1
  else if x ≤ 0 then some (divHi S (expLoNonneg 6 (-x)))
  else none

private def log2Aux : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, n, acc => if n ≤ 1 then acc else log2Aux fuel (n / 2) (acc + 1)

private def fastLogEst (p q : Int) : Int :=
  let r : Nat := ((p * 65536) / q).toNat
  let r1 := max 1 r
  let k : Nat := log2Aux 28 r1 0
  let pow2 : Int := (2 ^ k : Nat)
  let t : Int := ((r1 : Int) - pow2) * S / pow2
  let log1pt : Int := (2 * t * S) / (2 * S + t)
  ((k : Int) - 16) * 693147 + log1pt

private def newtonLog (p q : Int) : Int :=
  let L0 := fastLogEst p q
  let e0 := expLo L0
  let L1 := if e0 ≤ 0 then L0 else L0 + ((p * S - q * e0) * S) / (q * e0)
  let e1 := expLo L1
  if e1 ≤ 0 then L1 else L1 + ((p * S - q * e1) * S) / (q * e1)

private def logLoCert (p q : Int) : Int :=
  let L := newtonLog p q - 10
  if L ≤ 32 * S && q * expHi L ≤ p * S then L
  else
    let L2 := L - 500
    if L2 ≤ 32 * S && q * expHi L2 ≤ p * S then L2 else divLo (p - q) p

private def logHiCert (p q : Int) : Int :=
  let U := newtonLog p q + 10
  if p * S ≤ q * expLo U then U
  else
    let U2 := U + 500
    if p * S ≤ q * expLo U2 then U2 else divHi (p - q) q

private lemma expLoSmall_sound {x : Int} (hx : 0 ≤ x) :
    S ≤ expLoSmall x ∧ ((expLoSmall x : Int) : ℝ) / S ≤ Real.exp ((x : ℝ) / S) := by
  unfold expLoSmall
  set t1 : Int := x
  set t2 : Int := (t1 * x) / (2 * S)
  set t3 : Int := (t2 * x) / (3 * S)
  set t4 : Int := (t3 * x) / (4 * S)
  set t5 : Int := (t4 * x) / (5 * S)
  set t6 : Int := (t5 * x) / (6 * S)
  have ht1_nn : 0 ≤ t1 := hx
  have ht2_nn : 0 ≤ t2 := Int.ediv_nonneg (mul_nonneg ht1_nn hx) (by decide)
  have ht3_nn : 0 ≤ t3 := Int.ediv_nonneg (mul_nonneg ht2_nn hx) (by decide)
  have ht4_nn : 0 ≤ t4 := Int.ediv_nonneg (mul_nonneg ht3_nn hx) (by decide)
  have ht5_nn : 0 ≤ t5 := Int.ediv_nonneg (mul_nonneg ht4_nn hx) (by decide)
  have ht6_nn : 0 ≤ t6 := Int.ediv_nonneg (mul_nonneg ht5_nn hx) (by decide)
  refine ⟨by change S ≤ S + t1 + t2 + t3 + t4 + t5 + t6; omega, ?_⟩
  set r : ℝ := (x : ℝ) / S
  have hr_nn : 0 ≤ r := div_nonneg (by exact_mod_cast hx) S_pos_real.le
  have hS := S_pos_real
  have h1 : (t1 : ℝ) / S = r := rfl
  have hstep : ∀ (a : Int) (k : Int) (hk : 0 < k) (B : ℝ),
      (a : ℝ) / S ≤ B → (((a * x) / (k * S) : Int) : ℝ) / S ≤ B * r / (k : ℝ) := by
    intro a k hk B ha
    have hkS : 0 < k * S := mul_pos hk S_pos_int
    have hdiv := div_le_div_of_nonneg_right (int_ediv_le (a := a * x) hkS) hS.le
    push_cast at hdiv
    have hkr : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hrew : ((a : ℝ) * (x : ℝ) / ((k : ℝ) * (S : ℝ))) / (S : ℝ) =
        ((a : ℝ) / S) * r / (k : ℝ) := by dsimp only [r]; field_simp [hS.ne', hkr.ne']
    rw [hrew] at hdiv
    exact hdiv.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha hr_nn) hkr.le)
  have h2 : (t2 : ℝ) / S ≤ r ^ 2 / 2 := by
    have := hstep t1 2 (by norm_num) r h1.le
    norm_num at this; convert this using 1; ring
  have h3 : (t3 : ℝ) / S ≤ r ^ 3 / 6 := by
    have := hstep t2 3 (by norm_num) (r ^ 2 / 2) h2
    norm_num at this; convert this using 1; ring
  have h4 : (t4 : ℝ) / S ≤ r ^ 4 / 24 := by
    have := hstep t3 4 (by norm_num) (r ^ 3 / 6) h3
    norm_num at this; convert this using 1; ring
  have h5 : (t5 : ℝ) / S ≤ r ^ 5 / 120 := by
    have := hstep t4 5 (by norm_num) (r ^ 4 / 24) h4
    norm_num at this; convert this using 1; ring
  have h6 : (t6 : ℝ) / S ≤ r ^ 6 / 720 := by
    have := hstep t5 6 (by norm_num) (r ^ 5 / 120) h5
    norm_num at this; convert this using 1; ring
  have hexp := Real.sum_le_exp_of_nonneg hr_nn 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    Nat.cast_mul, pow_zero, pow_one, div_one, zero_add] at hexp
  have hexp' : 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 + r ^ 6 / 720 ≤ Real.exp r := by
    norm_num at hexp ⊢; linarith
  have hsum : ((S + t1 + t2 + t3 + t4 + t5 + t6 : Int) : ℝ) / S =
      1 + (t1 : ℝ) / S + (t2 : ℝ) / S + (t3 : ℝ) / S + (t4 : ℝ) / S + (t5 : ℝ) / S + (t6 : ℝ) / S := by
    push_cast; field_simp [hS.ne']
  rw [hsum]
  linarith [h1, h2, h3, h4, h5, h6, hexp']

private lemma expNegLoSmall_sound {x : Int} (hx0 : 0 ≤ x) (hx1 : x ≤ S / 2) :
    0 < expNegLoSmall x ∧ ((expNegLoSmall x : Int) : ℝ) / S ≤ Real.exp (-((x : ℝ) / S)) := by
  unfold expNegLoSmall
  set x2 : Int := (x * x) / S
  set x2h : Int := (x * x + S - 1) / S
  set x3h : Int := (x2h * x + S - 1) / S
  set x4 : Int := (x2 * x2) / S
  set x5h : Int := (x3h * x2h + S - 1) / S
  have hx_ub : x ≤ 500000 := by simpa [S] using hx1
  have hx2_nn : 0 ≤ x2 := Int.ediv_nonneg (mul_nonneg hx0 hx0) S_pos_int.le
  have hx4_nn : 0 ≤ x4 := Int.ediv_nonneg (mul_nonneg hx2_nn hx2_nn) S_pos_int.le
  have hx2h_nn : 0 ≤ x2h := Int.ediv_nonneg (by nlinarith [S_pos_int]) S_pos_int.le
  have hx3h_nn : 0 ≤ x3h := Int.ediv_nonneg (by nlinarith [S_pos_int]) S_pos_int.le
  have hx2h_ub : x2h ≤ 250000 := by
    dsimp only [x2h]
    have h1 : x * x + S - 1 < 250001 * S := by dsimp only [S]; nlinarith
    have := Int.ediv_lt_of_lt_mul S_pos_int h1
    omega
  have hx3h_ub : x3h ≤ 125000 := by
    dsimp only [x3h]
    have h1 : x2h * x + S - 1 < 125001 * S := by dsimp only [S]; nlinarith
    have := Int.ediv_lt_of_lt_mul S_pos_int h1
    omega
  have hx5h_ub : x5h ≤ 31250 := by
    dsimp only [x5h]
    have h1 : x3h * x2h + S - 1 < 31251 * S := by dsimp only [S]; nlinarith
    have := Int.ediv_lt_of_lt_mul S_pos_int h1
    omega
  have hpos : 0 < S - x + x2 / 2 - (x3h + 5) / 6 + x4 / 24 - (x5h + 119) / 120 := by
    have : S = 1000000 := rfl
    omega
  refine ⟨hpos, ?_⟩
  set r : ℝ := (x : ℝ) / S
  have hr_nn : 0 ≤ r := div_nonneg (by exact_mod_cast hx0) S_pos_real.le
  have hS := S_pos_real
  have hx2_le : (x2 : ℝ) / S ≤ r ^ 2 := by
    simpa [x2, mulLo, r, sq] using mulLo_sound x x
  have hx2h_ge : r ^ 2 ≤ (x2h : ℝ) / S := by
    simpa [x2h, mulHi, r, sq] using mulHi_sound x x
  have hx3h_ge : r ^ 3 ≤ (x3h : ℝ) / S := by
    have h1 : r ^ 2 * r ≤ ((x2h : ℝ) / S) * r := mul_le_mul_of_nonneg_right hx2h_ge hr_nn
    have h2 := mulHi_sound x2h x
    calc r ^ 3 = r ^ 2 * r := by ring
      _ ≤ ((x2h : ℝ) / S) * r := h1
      _ ≤ (x3h : ℝ) / S := h2
  have hx4_le : (x4 : ℝ) / S ≤ r ^ 4 := by
    have h1 := mulLo_sound x2 x2
    have h2 : ((x2 : ℝ) / S) * ((x2 : ℝ) / S) ≤ r ^ 2 * r ^ 2 :=
      mul_le_mul hx2_le hx2_le (div_nonneg (by exact_mod_cast hx2_nn) hS.le) (sq_nonneg r)
    calc (x4 : ℝ) / S ≤ ((x2 : ℝ) / S) * ((x2 : ℝ) / S) := h1
      _ ≤ r ^ 2 * r ^ 2 := h2
      _ = r ^ 4 := by ring
  have hx5h_ge : r ^ 5 ≤ (x5h : ℝ) / S := by
    have h1 : r ^ 3 * r ^ 2 ≤ ((x3h : ℝ) / S) * ((x2h : ℝ) / S) :=
      mul_le_mul hx3h_ge hx2h_ge (sq_nonneg r) (div_nonneg (by exact_mod_cast hx3h_nn) hS.le)
    have h2 := mulHi_sound x3h x2h
    calc r ^ 5 = r ^ 3 * r ^ 2 := by ring
      _ ≤ ((x3h : ℝ) / S) * ((x2h : ℝ) / S) := h1
      _ ≤ (x5h : ℝ) / S := h2
  have hd2 : ((x2 / 2 : Int) : ℝ) / S ≤ r ^ 2 / 2 := by
    have := div_le_div_of_nonneg_right (int_ediv_le (a := x2) (b := 2) (by norm_num)) hS.le
    push_cast at this; rw [div_right_comm] at this; linarith
  have hd3 : r ^ 3 / 6 ≤ (((x3h + 5) / 6 : Int) : ℝ) / S := by
    have h := le_int_ediv_ceil (a := x3h) (b := 6) (by norm_num)
    have heq : x3h + 6 - 1 = x3h + 5 := by omega
    rw [heq] at h
    have h' : (x3h : ℝ) / 6 ≤ (((x3h + 5) / 6 : Int) : ℝ) := by push_cast at h ⊢; exact h
    have := div_le_div_of_nonneg_right h' hS.le
    rw [div_right_comm] at this; linarith
  have hd4 : ((x4 / 24 : Int) : ℝ) / S ≤ r ^ 4 / 24 := by
    have := div_le_div_of_nonneg_right (int_ediv_le (a := x4) (b := 24) (by norm_num)) hS.le
    push_cast at this; rw [div_right_comm] at this; linarith
  have hd5 : r ^ 5 / 120 ≤ (((x5h + 119) / 120 : Int) : ℝ) / S := by
    have h := le_int_ediv_ceil (a := x5h) (b := 120) (by norm_num)
    have heq : x5h + 120 - 1 = x5h + 119 := by omega
    rw [heq] at h
    have h' : (x5h : ℝ) / 120 ≤ (((x5h + 119) / 120 : Int) : ℝ) := by push_cast at h ⊢; exact h
    have := div_le_div_of_nonneg_right h' hS.le
    rw [div_right_comm] at this; linarith
  have hsum : ((S - x + x2 / 2 - (x3h + 5) / 6 + x4 / 24 - (x5h + 119) / 120 : Int) : ℝ) / S =
      1 - r + ((x2 / 2 : Int) : ℝ) / S - (((x3h + 5) / 6 : Int) : ℝ) / S +
      ((x4 / 24 : Int) : ℝ) / S - (((x5h + 119) / 120 : Int) : ℝ) / S := by
    dsimp only [r]; push_cast; field_simp [hS.ne']
  rw [hsum]
  linarith [exp_neg_ge_alt5 hr_nn]

private lemma expHiSmall_sound {x : Int} (hx0 : 0 ≤ x) (hx1 : x ≤ S / 2) :
    0 < expHiSmall x ∧ Real.exp ((x : ℝ) / S) ≤ ((expHiSmall x : Int) : ℝ) / S := by
  obtain ⟨hd_pos, hd_le⟩ := expNegLoSmall_sound hx0 hx1
  unfold expHiSmall
  have hd_pos_r : (0 : ℝ) < (expNegLoSmall x : ℝ) := by exact_mod_cast hd_pos
  have hdiv := divHi_sound (a := S) hd_pos
  have hpos_int : 0 < divHi S (expNegLoSmall x) := by
    unfold divHi
    have hSS : (0 : Int) < S * S := by decide
    have hge := Int.le_ediv_of_mul_le hd_pos (by omega : 1 * expNegLoSmall x ≤ S * S + expNegLoSmall x - 1)
    omega
  refine ⟨hpos_int, ?_⟩
  have hexp_le : Real.exp ((x : ℝ) / S) ≤ (S : ℝ) / (expNegLoSmall x : ℝ) := by
    have h1 : ((expNegLoSmall x : Int) : ℝ) / S ≤ (Real.exp ((x : ℝ) / S))⁻¹ := by
      rw [← Real.exp_neg]; exact hd_le
    have h2 : ((expNegLoSmall x : Int) : ℝ) / S * Real.exp ((x : ℝ) / S) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos ((x : ℝ) / S)).le
      rwa [inv_mul_cancel₀ (Real.exp_pos _).ne'] at this
    rw [le_div_iff₀ hd_pos_r]
    have := mul_le_mul_of_nonneg_right h2 S_pos_real.le
    have hrew : (expNegLoSmall x : ℝ) / (S : ℝ) * Real.exp ((x : ℝ) / S) * (S : ℝ) =
        Real.exp ((x : ℝ) / S) * (expNegLoSmall x : ℝ) := by field_simp [S_pos_real.ne']
    linarith
  exact hexp_le.trans hdiv

private lemma expLoNonneg_sound (fuel : Nat) :
    ∀ (x : Int), 0 ≤ x →
      S ≤ expLoNonneg fuel x ∧ ((expLoNonneg fuel x : Int) : ℝ) / S ≤ Real.exp ((x : ℝ) / S) := by
  induction fuel with
  | zero => intro x hx; exact expLoSmall_sound hx
  | succ fuel ih =>
    intro x hx
    unfold expLoNonneg
    split_ifs with hle
    · exact expLoSmall_sound hx
    · have hhalf_nn : 0 ≤ x / 2 := Int.ediv_nonneg hx (by norm_num)
      obtain ⟨hS_le, hexp_le⟩ := ih (x / 2) hhalf_nn
      set h := expLoNonneg fuel (x / 2)
      have hmul_ge : S ≤ mulLo h h := by
        unfold mulLo
        exact Int.le_ediv_of_mul_le S_pos_int (by nlinarith [S_pos_int])
      refine ⟨hmul_ge, ?_⟩
      have h_nn : (0 : ℝ) ≤ (h : ℝ) / S :=
        div_nonneg (by have : (0 : Int) ≤ h := S_pos_int.le.trans hS_le; exact_mod_cast this) S_pos_real.le
      have h2x : (2 * (x / 2) : Int) ≤ x := by omega
      have h2xr : 2 * (((x / 2 : Int) : ℝ) / S) ≤ (x : ℝ) / S := by
        have : (2 : ℝ) * ((x / 2 : Int) : ℝ) ≤ (x : ℝ) := by exact_mod_cast h2x
        exact (div_le_div_of_nonneg_right this S_pos_real.le).trans_eq' (by ring)
      calc ((mulLo h h : Int) : ℝ) / S
          ≤ ((h : ℝ) / S) * ((h : ℝ) / S) := mulLo_sound h h
        _ ≤ Real.exp (((x / 2 : Int) : ℝ) / S) * Real.exp (((x / 2 : Int) : ℝ) / S) :=
            mul_le_mul hexp_le hexp_le h_nn (Real.exp_pos _).le
        _ = Real.exp (2 * (((x / 2 : Int) : ℝ) / S)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp ((x : ℝ) / S) := Real.exp_le_exp.mpr h2xr

private lemma expHiNonneg_sound (fuel : Nat) :
    ∀ (x : Int), 0 ≤ x → x ≤ ((2 : Int) ^ fuel) * (S / 2) →
      0 < expHiNonneg fuel x ∧ Real.exp ((x : ℝ) / S) ≤ ((expHiNonneg fuel x : Int) : ℝ) / S := by
  induction fuel with
  | zero =>
    intro x hx0 hx1
    simp only [pow_zero, one_mul] at hx1
    exact expHiSmall_sound hx0 hx1
  | succ fuel ih =>
    intro x hx0 hx1
    unfold expHiNonneg
    split_ifs with hle
    · exact expHiSmall_sound hx0 hle
    · have hhalf_nn : 0 ≤ (x + 1) / 2 := Int.ediv_nonneg (by omega) (by norm_num)
      have hhalf_hi : (x + 1) / 2 ≤ ((2 : Int) ^ fuel) * (S / 2) := by
        have hpow : (2 : Int) ^ (fuel + 1) * (S / 2) = 2 * ((2 : Int) ^ fuel * (S / 2)) := by
          rw [pow_succ]; ring
        rw [hpow] at hx1
        omega
      obtain ⟨hh_pos, hexp_le⟩ := ih ((x + 1) / 2) hhalf_nn hhalf_hi
      set h := expHiNonneg fuel ((x + 1) / 2)
      have hmul_pos : 0 < mulHi h h := by
        unfold mulHi
        have h1 : 1 * S ≤ h * h + S - 1 := by nlinarith
        have := Int.le_ediv_of_mul_le S_pos_int h1
        omega
      refine ⟨hmul_pos, ?_⟩
      have hx2 : x ≤ 2 * ((x + 1) / 2) := by omega
      have hx2r : (x : ℝ) / S ≤ 2 * ((((x + 1) / 2 : Int) : ℝ) / S) := by
        have : (x : ℝ) ≤ 2 * (((x + 1) / 2 : Int) : ℝ) := by exact_mod_cast hx2
        exact (div_le_div_of_nonneg_right this S_pos_real.le).trans_eq (by ring)
      calc Real.exp ((x : ℝ) / S)
          ≤ Real.exp (2 * ((((x + 1) / 2 : Int) : ℝ) / S)) := Real.exp_le_exp.mpr hx2r
        _ = Real.exp ((((x + 1) / 2 : Int) : ℝ) / S) * Real.exp ((((x + 1) / 2 : Int) : ℝ) / S) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ ((h : ℝ) / S) * ((h : ℝ) / S) :=
            mul_le_mul hexp_le hexp_le (Real.exp_pos _).le
              (div_nonneg (by exact_mod_cast hh_pos.le) S_pos_real.le)
        _ ≤ ((mulHi h h : Int) : ℝ) / S := mulHi_sound h h

private lemma expLo_sound (x : Int) :
    0 ≤ expLo x ∧ ((expLo x : Int) : ℝ) / S ≤ Real.exp ((x : ℝ) / S) := by
  unfold expLo
  split_ifs with h0 h32
  · obtain ⟨hS, he⟩ := expLoNonneg_sound 6 x h0
    exact ⟨S_pos_int.le.trans hS, he⟩
  · have hnx0 : 0 ≤ -x := by omega
    have hnx32 : -x ≤ ((2 : Int) ^ 6) * (S / 2) := by
      have : ((2 : Int) ^ 6) * (S / 2) = 32 * S := by decide
      omega
    obtain ⟨hd_pos, hd_ge⟩ := expHiNonneg_sound 6 (-x) hnx0 hnx32
    have hnn : 0 ≤ divLo S (expHiNonneg 6 (-x)) :=
      Int.ediv_nonneg (by decide) hd_pos.le
    refine ⟨hnn, ?_⟩
    have hdiv := divLo_sound (a := S) hd_pos
    have hd_pos_r : (0 : ℝ) < (expHiNonneg 6 (-x) : ℝ) := by exact_mod_cast hd_pos
    have hinv : (S : ℝ) / (expHiNonneg 6 (-x) : ℝ) ≤ Real.exp ((x : ℝ) / S) := by
      have h1 : Real.exp (-((x : ℝ) / S)) ≤ (expHiNonneg 6 (-x) : ℝ) / S := by
        simpa [neg_div] using hd_ge
      rw [Real.exp_neg] at h1
      have h2 : 1 ≤ Real.exp ((x : ℝ) / S) * ((expHiNonneg 6 (-x) : ℝ) / S) := by
        have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos ((x : ℝ) / S)).le
        rwa [mul_inv_cancel₀ (Real.exp_pos _).ne'] at this
      rw [div_le_iff₀ hd_pos_r]
      have := mul_le_mul_of_nonneg_right h2 S_pos_real.le
      have hrew : Real.exp ((x : ℝ) / S) * ((expHiNonneg 6 (-x) : ℝ) / (S : ℝ)) * (S : ℝ) =
          Real.exp ((x : ℝ) / S) * (expHiNonneg 6 (-x) : ℝ) := by field_simp [S_pos_real.ne']
      linarith
    exact hdiv.trans hinv
  · exact ⟨le_rfl, by simp [(Real.exp_pos _).le]⟩

private lemma expHi_sound {x : Int} (hx : x ≤ 32 * S) :
    0 < expHi x ∧ Real.exp ((x : ℝ) / S) ≤ ((expHi x : Int) : ℝ) / S := by
  unfold expHi
  split_ifs with h0
  · have hx' : x ≤ ((2 : Int) ^ 6) * (S / 2) := by
      have : ((2 : Int) ^ 6) * (S / 2) = 32 * S := by decide
      omega
    exact expHiNonneg_sound 6 x h0 hx'
  · have hnx0 : 0 ≤ -x := by omega
    obtain ⟨hS_le, hexp_le⟩ := expLoNonneg_sound 6 (-x) hnx0
    have hd_pos : 0 < expLoNonneg 6 (-x) := S_pos_int.trans_le hS_le
    have hpos_int : 0 < divHi S (expLoNonneg 6 (-x)) := by
      unfold divHi
      have h1 : 1 * expLoNonneg 6 (-x) ≤ S * S + expLoNonneg 6 (-x) - 1 := by
        have : (0 : Int) < S * S := by decide
        omega
      have := Int.le_ediv_of_mul_le hd_pos h1
      omega
    refine ⟨hpos_int, ?_⟩
    have hd_pos_r : (0 : ℝ) < (expLoNonneg 6 (-x) : ℝ) := by exact_mod_cast hd_pos
    have hinv : Real.exp ((x : ℝ) / S) ≤ (S : ℝ) / (expLoNonneg 6 (-x) : ℝ) := by
      have h1 : (expLoNonneg 6 (-x) : ℝ) / S ≤ Real.exp (-((x : ℝ) / S)) := by
        simpa [neg_div] using hexp_le
      rw [Real.exp_neg] at h1
      have h2 : (expLoNonneg 6 (-x) : ℝ) / S * Real.exp ((x : ℝ) / S) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos ((x : ℝ) / S)).le
        rwa [inv_mul_cancel₀ (Real.exp_pos _).ne'] at this
      rw [le_div_iff₀ hd_pos_r]
      have := mul_le_mul_of_nonneg_right h2 S_pos_real.le
      have hrew : (expLoNonneg 6 (-x) : ℝ) / (S : ℝ) * Real.exp ((x : ℝ) / S) * (S : ℝ) =
          Real.exp ((x : ℝ) / S) * (expLoNonneg 6 (-x) : ℝ) := by field_simp [S_pos_real.ne']
      linarith
    exact hinv.trans (divHi_sound hd_pos)

private lemma expHiNonpos_sound {x y : Int} (h : expHiNonpos x = some y) :
    0 ≤ y ∧ Real.exp ((x : ℝ) / S) ≤ (y : ℝ) / S := by
  unfold expHiNonpos at h
  split_ifs at h with h20 h0
  · injection h with hy; subst hy
    refine ⟨by norm_num, ?_⟩
    have hx20 : (x : ℝ) / S ≤ -20 := by
      have : (x : ℝ) ≤ -20 * (S : ℝ) := by exact_mod_cast h20.le
      exact (div_le_iff₀ S_pos_real).mpr this
    have hexp20 : (1000000 : ℝ) ≤ Real.exp 20 := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        Nat.cast_mul, pow_zero, pow_one, div_one, zero_add] at hsum
      have he2 : (6 : ℝ) ≤ Real.exp 2 := by norm_num at hsum ⊢; linarith
      have he20 : Real.exp 20 = (Real.exp 2) ^ 10 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [he20]
      calc (1000000 : ℝ) ≤ (6 : ℝ) ^ 10 := by norm_num
        _ ≤ (Real.exp 2) ^ 10 := pow_le_pow_left₀ (by norm_num) he2 10
    calc Real.exp ((x : ℝ) / S) ≤ Real.exp (-20) := Real.exp_le_exp.mpr hx20
      _ = (Real.exp 20)⁻¹ := Real.exp_neg 20
      _ ≤ (1000000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp20
      _ = ((1 : Int) : ℝ) / S := by norm_num [S]
  · injection h with hy; subst hy
    have hnx0 : 0 ≤ -x := by omega
    obtain ⟨hS_le, hexp_le⟩ := expLoNonneg_sound 6 (-x) hnx0
    have hd_pos : 0 < expLoNonneg 6 (-x) := S_pos_int.trans_le hS_le
    have hpos_int : 0 ≤ divHi S (expLoNonneg 6 (-x)) := by
      unfold divHi
      have hSS : (0 : Int) < S * S := by decide
      exact Int.ediv_nonneg (by omega) hd_pos.le
    refine ⟨hpos_int, ?_⟩
    have hd_pos_r : (0 : ℝ) < (expLoNonneg 6 (-x) : ℝ) := by exact_mod_cast hd_pos
    have hinv : Real.exp ((x : ℝ) / S) ≤ (S : ℝ) / (expLoNonneg 6 (-x) : ℝ) := by
      have h1 : (expLoNonneg 6 (-x) : ℝ) / S ≤ Real.exp (-((x : ℝ) / S)) := by
        simpa [neg_div] using hexp_le
      rw [Real.exp_neg] at h1
      have h2 : (expLoNonneg 6 (-x) : ℝ) / S * Real.exp ((x : ℝ) / S) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos ((x : ℝ) / S)).le
        rwa [inv_mul_cancel₀ (Real.exp_pos _).ne'] at this
      rw [le_div_iff₀ hd_pos_r]
      have := mul_le_mul_of_nonneg_right h2 S_pos_real.le
      have hrew : (expLoNonneg 6 (-x) : ℝ) / (S : ℝ) * Real.exp ((x : ℝ) / S) * (S : ℝ) =
          Real.exp ((x : ℝ) / S) * (expLoNonneg 6 (-x) : ℝ) := by field_simp [S_pos_real.ne']
      linarith
    exact hinv.trans (divHi_sound hd_pos)

private lemma logLoCert_sound {p q : Int} (hp : 0 < p) (hq : 0 < q) :
    ((logLoCert p q : Int) : ℝ) / S ≤ Real.log ((p : ℝ) / q) := by
  have hpr : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hcert : ∀ L : Int, L ≤ 32 * S → q * expHi L ≤ p * S →
      (L : ℝ) / S ≤ Real.log ((p : ℝ) / q) := by
    intro L hL hmul
    have he := (expHi_sound hL).2
    have hmulr : (q : ℝ) * (expHi L : ℝ) ≤ (p : ℝ) * S := by exact_mod_cast hmul
    have hdiv : (expHi L : ℝ) / S ≤ (p : ℝ) / q := by
      rw [div_le_div_iff₀ S_pos_real hqr]; linarith
    have hexp_le : Real.exp ((L : ℝ) / S) ≤ (p : ℝ) / q := he.trans hdiv
    rw [← Real.log_exp ((L : ℝ) / S)]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  unfold logLoCert
  dsimp only
  split_ifs with h1 h2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact hcert _ h1.1 h1.2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    exact hcert _ h2.1 h2.2
  · have hd := divLo_sound (a := p - q) hp
    have hlog := Real.log_le_sub_one_of_pos (div_pos hqr hpr)
    have hinv : Real.log ((q : ℝ) / p) = -Real.log ((p : ℝ) / q) := by
      rw [Real.log_div hqr.ne' hpr.ne', Real.log_div hpr.ne' hqr.ne']; ring
    have hrew : ((p - q : Int) : ℝ) / (p : ℝ) = 1 - (q : ℝ) / p := by
      push_cast; field_simp [hpr.ne']
    linarith [hd, hlog, hinv, hrew]

private lemma logHiCert_sound {p q : Int} (hp : 0 < p) (hq : 0 < q) :
    Real.log ((p : ℝ) / q) ≤ ((logHiCert p q : Int) : ℝ) / S := by
  have hpr : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hcert : ∀ U : Int, p * S ≤ q * expLo U →
      Real.log ((p : ℝ) / q) ≤ (U : ℝ) / S := by
    intro U hmul
    have he := (expLo_sound U).2
    have hmulr : (p : ℝ) * S ≤ (q : ℝ) * (expLo U : ℝ) := by exact_mod_cast hmul
    have hdiv : (p : ℝ) / q ≤ (expLo U : ℝ) / S := by
      rw [div_le_div_iff₀ hqr S_pos_real]; linarith
    have hle_exp : (p : ℝ) / q ≤ Real.exp ((U : ℝ) / S) := hdiv.trans he
    rw [← Real.log_exp ((U : ℝ) / S)]
    exact Real.log_le_log (div_pos hpr hqr) hle_exp
  unfold logHiCert
  dsimp only
  split_ifs with h1 h2
  · exact hcert _ h1
  · exact hcert _ h2
  · have hd := divHi_sound (a := p - q) hq
    have hlog := Real.log_le_sub_one_of_pos (div_pos hpr hqr)
    have hrew : ((p - q : Int) : ℝ) / (q : ℝ) = (p : ℝ) / q - 1 := by
      push_cast; field_simp [hqr.ne']
    linarith [hd, hlog, hrew]

/-! ### Section 6: Universal 24-piece rational cubic majorant and trapezoidal bound -/

private def cubicPieces : List (Int × Int × Int × Int × Int × Int) :=
  [ (0, -269, -3062, 9535, -12381, 6277),
    (1, 387, -2643, 5573, -4363, 1394),
    (2, 164, -2144, 1489, 3827, -3255),
    (3, 35, -1802, -1933, 11046, -7441),
    (4, -33, -1551, -5021, 17756, -11363),
    (5, 31, -1355, -6096, 18221, -11000),
    (6, 101, -1154, -6767, 17684, -10047),
    (7, 149, -981, -6821, 15898, -8437),
    (8, 164, -822, -6635, 13926, -6871),
    (9, 120, -780, -4875, 7481, -1730),
    (10, 72, -740, -3277, 1204, 3459),
    (11, 40, -706, -1831, -4825, 8560),
    (12, 62, -635, -1333, -6786, 9662),
    (13, 95, -575, -758, -8508, 10361),
    (14, 128, -520, -315, -9235, 10074),
    (15, 154, -466, 9, -9380, 9359),
    (16, 172, -402, 118, -8841, 8238),
    (17, 180, -341, 110, -7944, 6987),
    (18, 172, -284, -7, -6744, 5652),
    (19, 146, -229, -264, -5089, 4017),
    (20, 118, -178, -491, -3572, 2453),
    (21, 83, -118, -769, -1971, 782),
    (22, 102, -81, -1053, -337, -1010),
    (23, 198, -28, -1253, 668, -2055) ]

private def D : Int := 768

private def checkBranch (c0 c1 c2 c3 q E sig tk shift2400 u0 u1 : Int) : Bool :=
  let K1 : Int := 2400000
  let A0 := K1 * c0 - 2400 * (q - S) - 100 * E * sig * tk - S * shift2400
  let A1 := K1 * c1 + 2400 * E * sig
  let A2 := K1 * c2
  let A3 := K1 * c3
  let h := u1 - u0
  let B0 := A0 * D * D * D + A1 * u0 * D * D + A2 * u0 * u0 * D + A3 * u0 * u0 * u0
  let B1 := (A1 * D * D + 2 * A2 * u0 * D + 3 * A3 * u0 * u0) * h
  let B2 := (A2 * D + 3 * A3 * u0) * h * h
  let B3 := A3 * h * h * h
  min B0 (B0 + B1) + min 0 B2 + min 0 B3 ≥ 0

private def checkSingle (j sNum c0 c1 c2 c3 u0 u1 : Int) : Bool :=
  let sig0 : Int := if u1 ≤ j * 32 then 1 else -1
  let sig1 : Int := if u1 ≤ (j + 1) * 32 then 1 else -1
  let um2 := u0 + u1
  let d0 := Int.natAbs (64 * j - um2)
  let d1 := Int.natAbs (64 * (j + 1) - um2)
  let h2 := (u1 - u0).toNat
  let tryCand (p den : Int) : Bool :=
    let p' := max 1 p
    let q := fastLogEst p' den
    let E := expHi (-q)
    (-q) ≤ 32 * S &&
    checkBranch c0 c1 c2 c3 q E sig0 j 0 u0 u1 &&
    checkBranch c0 c1 c2 c3 q E sig1 (j + 1) (-sNum) u0 u1
  tryCand (max (h2 / 2) d0) (2 * D) ||
  tryCand (max (h2 / 2) d1) (2 * D) ||
  tryCand (max (h2 / 2) ((d0 + d1) / 2)) (2 * D) ||
  (sNum != 0 && tryCand 100 (Int.natAbs sNum))

private def verifyInterval : Nat → Int → Int → Int → Int → Int → Int → Int → Int → Bool
  | 0, j, s, c0, c1, c2, c3, u0, u1 => checkSingle j s c0 c1 c2 c3 u0 u1
  | fuel + 1, j, s, c0, c1, c2, c3, u0, u1 =>
    if checkSingle j s c0 c1 c2 c3 u0 u1 then true
    else
      let um := (u0 + u1) / 2
      verifyInterval fuel j s c0 c1 c2 c3 u0 um &&
      verifyInterval fuel j s c0 c1 c2 c3 um u1

private def verifyPieceLoop (j s c0 c1 c2 c3 : Int) : Nat → Bool
  | 0 => true
  | m + 1 => verifyInterval 4 j s c0 c1 c2 c3 (m * 32) ((m + 1) * 32) &&
             verifyPieceLoop j s c0 c1 c2 c3 m

private def verifyCubicList (ps : List (Int × Int × Int × Int × Int × Int)) : Bool :=
  ps.all fun (j, s, c0, c1, c2, c3) => verifyPieceLoop j s c0 c1 c2 c3 24

private theorem cubic_chunk_0 : verifyCubicList (cubicPieces.take 8) = true := by decide
private theorem cubic_chunk_1 : verifyCubicList ((cubicPieces.drop 8).take 8) = true := by decide
private theorem cubic_chunk_2 : verifyCubicList (cubicPieces.drop 16) = true := by decide

private theorem verifyCubicAll_true : verifyCubicList cubicPieces = true := by
  have hsplit : cubicPieces =
      cubicPieces.take 8 ++ (cubicPieces.drop 8).take 8 ++ cubicPieces.drop 16 := by decide
  rw [hsplit]
  simp only [verifyCubicList, List.all_append, Bool.and_eq_true]
  exact ⟨⟨cubic_chunk_0, cubic_chunk_1⟩, cubic_chunk_2⟩

private def isSequential (k : Int) : List (Int × Int × Int × Int × Int × Int) → Bool
  | [] => k == 24
  | (j, _, _, _, _, _) :: rest => j == k && isSequential (k + 1) rest

private theorem cubicPieces_isSequential : isSequential 0 cubicPieces = true := by decide

private lemma checkBranch_sound {c0 c1 c2 c3 q E sig tk shift2400 u0 u1 : Int}
    (hchk : checkBranch c0 c1 c2 c3 q E sig tk shift2400 u0 u1 = true)
    {u : ℝ} (hu0 : (u0 : ℝ) / D ≤ u) (hu1 : u ≤ (u1 : ℝ) / D) :
    ((q : ℝ) / S - 1) + ((E : ℝ) / S) * (sig : ℝ) * ((tk : ℝ) / 24 - u) +
      (shift2400 : ℝ) / 2400 ≤
      ((c0 : ℝ) + c1 * u + c2 * u ^ 2 + c3 * u ^ 3) / 1000 := by
  unfold checkBranch at hchk
  simp only [ge_iff_le, decide_eq_true_eq] at hchk
  set K1 : Int := 2400000
  set A0 : Int := K1 * c0 - 2400 * (q - S) - 100 * E * sig * tk - S * shift2400
  set A1 : Int := K1 * c1 + 2400 * E * sig
  set A2 : Int := K1 * c2
  set A3 : Int := K1 * c3
  set h : Int := u1 - u0
  set B0 : Int := A0 * D * D * D + A1 * u0 * D * D + A2 * u0 * u0 * D + A3 * u0 * u0 * u0
  set B1 : Int := (A1 * D * D + 2 * A2 * u0 * D + 3 * A3 * u0 * u0) * h
  set B2 : Int := (A2 * D + 3 * A3 * u0) * h * h
  set B3 : Int := A3 * h * h * h
  have hD_pos : (0 : ℝ) < (D : ℝ) := by norm_num [D]
  have hD3_pos : (0 : ℝ) < (D : ℝ) ^ 3 := pow_pos hD_pos 3
  have h2400S_pos : (0 : ℝ) < 2400 * (S : ℝ) := by norm_num [S]
  have hpoly_nn : (0 : ℝ) ≤ (A0 : ℝ) + (A1 : ℝ) * u + (A2 : ℝ) * u ^ 2 + (A3 : ℝ) * u ^ 3 := by
    have hD3_eq : (D : ℝ) ^ 3 * ((A0 : ℝ) + (A1 : ℝ) * u + (A2 : ℝ) * u ^ 2 + (A3 : ℝ) * u ^ 3) ≥ 0 := by
      have hchk_r : (0 : ℝ) ≤ min (B0 : ℝ) ((B0 : ℝ) + (B1 : ℝ)) + min 0 (B2 : ℝ) + min 0 (B3 : ℝ) := by
        exact_mod_cast hchk
      by_cases heq : u0 = u1
      · have hu_eq : u = (u0 : ℝ) / D := le_antisymm (by rw [← heq] at hu1; exact hu1) hu0
        have hh0 : (h : ℝ) = 0 := by dsimp only [h]; rw [heq]; simp
        have hB10 : (B1 : ℝ) = 0 := by dsimp only [B1]; push_cast; rw [hh0]; ring
        have hB20 : (B2 : ℝ) = 0 := by dsimp only [B2]; push_cast; rw [hh0]; ring
        have hB30 : (B3 : ℝ) = 0 := by dsimp only [B3]; push_cast; rw [hh0]; ring
        have hB0_nn : (0 : ℝ) ≤ (B0 : ℝ) := by
          rw [hB10, hB20, hB30] at hchk_r
          simp only [add_zero, min_self] at hchk_r
          exact hchk_r
        have hval : (D : ℝ) ^ 3 * ((A0 : ℝ) + (A1 : ℝ) * u + (A2 : ℝ) * u ^ 2 + (A3 : ℝ) * u ^ 3) = (B0 : ℝ) := by
          rw [hu_eq]; dsimp only [B0]; push_cast; field_simp [hD_pos.ne']
        linarith
      · have hu01_lt : (u0 : ℝ) < (u1 : ℝ) := by
          have hle : (u0 : ℝ) ≤ (u1 : ℝ) := by
            have := hu0.trans hu1; exact (div_le_div_iff_of_pos_right hD_pos).mp this
          exact lt_of_le_of_ne hle (by exact_mod_cast heq)
        have hh_pos : (0 : ℝ) < (h : ℝ) := by dsimp only [h]; push_cast; linarith
        set w : ℝ := (u * (D : ℝ) - (u0 : ℝ)) / (h : ℝ)
        have hw0 : 0 ≤ w := div_nonneg (by have := (div_le_iff₀ hD_pos).mp hu0; linarith) hh_pos.le
        have hw1 : w ≤ 1 := (div_le_one hh_pos).mpr (by
          have := (le_div_iff₀ hD_pos).mp hu1; dsimp only [h]; push_cast; linarith)
        have hu_rew : u = ((u0 : ℝ) + w * (h : ℝ)) / (D : ℝ) := by
          dsimp only [w]; field_simp [hD_pos.ne', hh_pos.ne']; ring
        have hident : (D : ℝ) ^ 3 * ((A0 : ℝ) + (A1 : ℝ) * u + (A2 : ℝ) * u ^ 2 + (A3 : ℝ) * u ^ 3) =
            (B0 : ℝ) + (B1 : ℝ) * w + (B2 : ℝ) * w ^ 2 + (B3 : ℝ) * w ^ 3 := by
          rw [hu_rew]; dsimp only [B0, B1, B2, B3]; push_cast; field_simp [hD_pos.ne']; ring
        rw [hident]
        have hlin : min (B0 : ℝ) ((B0 : ℝ) + (B1 : ℝ)) ≤ (B0 : ℝ) + (B1 : ℝ) * w := by
          have h1 := min_le_left (B0 : ℝ) ((B0 : ℝ) + (B1 : ℝ))
          have h2 := min_le_right (B0 : ℝ) ((B0 : ℝ) + (B1 : ℝ))
          have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - w)
          have := mul_le_mul_of_nonneg_left h2 hw0
          linarith
        have hq2 : min 0 (B2 : ℝ) ≤ (B2 : ℝ) * w ^ 2 := by
          have hw2_0 : 0 ≤ w ^ 2 := sq_nonneg w
          have hw2_1 : w ^ 2 ≤ 1 := by nlinarith
          rcases le_total 0 (B2 : ℝ) with hb | hb
          · rw [min_eq_left hb]; exact mul_nonneg hb hw2_0
          · rw [min_eq_right hb]; nlinarith
        have hq3 : min 0 (B3 : ℝ) ≤ (B3 : ℝ) * w ^ 3 := by
          have hw3_0 : 0 ≤ w ^ 3 := pow_nonneg hw0 3
          have hw3_1 : w ^ 3 ≤ 1 := by nlinarith [sq_nonneg w]
          rcases le_total 0 (B3 : ℝ) with hb | hb
          · rw [min_eq_left hb]; exact mul_nonneg hb hw3_0
          · rw [min_eq_right hb]; nlinarith
        linarith
    exact nonneg_of_mul_nonneg_right hD3_eq hD3_pos
  have hscaled : (2400 * (S : ℝ)) *
      (((c0 : ℝ) + c1 * u + c2 * u ^ 2 + c3 * u ^ 3) / 1000 -
        (((q : ℝ) / S - 1) + ((E : ℝ) / S) * (sig : ℝ) * ((tk : ℝ) / 24 - u) +
          (shift2400 : ℝ) / 2400)) =
      (A0 : ℝ) + (A1 : ℝ) * u + (A2 : ℝ) * u ^ 2 + (A3 : ℝ) * u ^ 3 := by
    dsimp only [A0, A1, A2, A3, K1]
    push_cast
    have hSval : (S : ℝ) = 1000000 := by norm_num [S]
    rw [hSval]; ring
  have hdiff_nn : 0 ≤ ((c0 : ℝ) + c1 * u + c2 * u ^ 2 + c3 * u ^ 3) / 1000 -
      (((q : ℝ) / S - 1) + ((E : ℝ) / S) * (sig : ℝ) * ((tk : ℝ) / 24 - u) +
        (shift2400 : ℝ) / 2400) :=
    nonneg_of_mul_nonneg_right (by linarith) h2400S_pos
  linarith

private lemma checkSingle_sound {j sNum c0 c1 c2 c3 u0 u1 : Int}
    (hchk : checkSingle j sNum c0 c1 c2 c3 u0 u1 = true)
    (hno_cross : ∀ k : Int, u1 ≤ k * 32 ∨ k * 32 ≤ u0)
    {t u : ℝ} (ht0 : (j : ℝ) / 24 ≤ t) (ht1 : t ≤ ((j : ℝ) + 1) / 24)
    (hu0 : (u0 : ℝ) / D ≤ u) (hu1 : u ≤ (u1 : ℝ) / D) (hne : t ≠ u) :
    Real.log |t - u| - ((sNum : ℝ) / 100) * (t - (j : ℝ) / 24) ≤
      ((c0 : ℝ) + c1 * u + c2 * u ^ 2 + c3 * u ^ 3) / 1000 := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by norm_num [D]
  have habs_sig : ∀ (k : Int),
      |((k : ℝ) / 24) - u| = (((if u1 ≤ k * 32 then (1 : Int) else -1) : Int) : ℝ) * ((k : ℝ) / 24 - u) := by
    intro k
    split_ifs with hle
    · have huk : u ≤ (k : ℝ) / 24 := by
        have h1 : (u1 : ℝ) / D ≤ (k : ℝ) / 24 := by
          have : (u1 : ℝ) ≤ (k : ℝ) * 32 := by exact_mod_cast hle
          have hD : (D : ℝ) = 768 := by norm_num [D]
          rw [hD]; linarith
        exact hu1.trans h1
      simp [abs_of_nonneg (by linarith : 0 ≤ (k : ℝ) / 24 - u)]
    · have hku : (k : ℝ) / 24 ≤ u := by
        have hk0 : k * 32 ≤ u0 := (hno_cross k).resolve_left hle
        have h1 : (k : ℝ) / 24 ≤ (u0 : ℝ) / D := by
          have : (k : ℝ) * 32 ≤ (u0 : ℝ) := by exact_mod_cast hk0
          have hD : (D : ℝ) = 768 := by norm_num [D]
          rw [hD]; linarith
        exact h1.trans hu0
      simp [abs_of_nonpos (by linarith : (k : ℝ) / 24 - u ≤ 0)]
  have htry : ∀ (p den : Int),
      let p' := max 1 p
      let q := fastLogEst p' den
      let E := expHi (-q)
      ((-q) ≤ 32 * S &&
        checkBranch c0 c1 c2 c3 q E (if u1 ≤ j * 32 then 1 else -1) j 0 u0 u1 &&
        checkBranch c0 c1 c2 c3 q E (if u1 ≤ (j + 1) * 32 then 1 else -1) (j + 1) (-sNum) u0 u1) = true →
      Real.log |t - u| - ((sNum : ℝ) / 100) * (t - (j : ℝ) / 24) ≤
        ((c0 : ℝ) + c1 * u + c2 * u ^ 2 + c3 * u ^ 3) / 1000 := by
    intro p den
    dsimp only
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨⟨hq32, hb0⟩, hb1⟩
    set q := fastLogEst (max 1 p) den
    set E := expHi (-q)
    have hE_ge : Real.exp (-((q : ℝ) / S)) ≤ (E : ℝ) / S := by
      have := (expHi_sound hq32).2
      simpa [neg_div] using this
    have hbr0 := checkBranch_sound hb0 hu0 hu1
    have hbr1 := checkBranch_sound hb1 hu0 hu1
    rw [mul_assoc, ← habs_sig j] at hbr0
    have hsig1_eq : ((((j + 1 : Int) : ℝ) / 24) - u) = (((j : ℝ) + 1) / 24 - u) := by push_cast; ring
    have hbr1' : ((q : ℝ) / S - 1) + ((E : ℝ) / S) * |((j : ℝ) + 1) / 24 - u| -
        ((sNum : ℝ) / 100) / 24 ≤
        ((c0 : ℝ) + c1 * u + c2 * u ^ 2 + c3 * u ^ 3) / 1000 := by
      have h1 := habs_sig (j + 1)
      rw [mul_assoc, ← h1] at hbr1
      rw [hsig1_eq] at hbr1
      push_cast at hbr1
      linarith
    set lam : ℝ := 24 * (t - (j : ℝ) / 24)
    have hlam0 : 0 ≤ lam := by dsimp only [lam]; linarith
    have hlam1 : lam ≤ 1 := by dsimp only [lam]; linarith
    have ht_conv : t - u = (1 - lam) * ((j : ℝ) / 24 - u) + lam * (((j : ℝ) + 1) / 24 - u) := by
      dsimp only [lam]; ring
    have habs_conv : |t - u| ≤ (1 - lam) * |(j : ℝ) / 24 - u| + lam * |((j : ℝ) + 1) / 24 - u| := by
      rw [ht_conv]
      calc |(1 - lam) * ((j : ℝ) / 24 - u) + lam * (((j : ℝ) + 1) / 24 - u)|
          ≤ |(1 - lam) * ((j : ℝ) / 24 - u)| + |lam * (((j : ℝ) + 1) / 24 - u)| := abs_add_le _ _
        _ = (1 - lam) * |(j : ℝ) / 24 - u| + lam * |((j : ℝ) + 1) / 24 - u| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hlam0]
    have htu_pos : 0 < |t - u| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hlog_lin : Real.log |t - u| ≤ (q : ℝ) / S - 1 + |t - u| * Real.exp (-((q : ℝ) / S)) := by
      have h1 := Real.log_le_sub_one_of_pos (mul_pos htu_pos (Real.exp_pos (-((q : ℝ) / S))))
      rw [Real.log_mul htu_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
      linarith
    have hE_nn : (0 : ℝ) ≤ (E : ℝ) / S := (Real.exp_pos _).le.trans hE_ge
    have hstep1 : Real.log |t - u| ≤ (q : ℝ) / S - 1 + ((E : ℝ) / S) * |t - u| := by
      have := mul_le_mul_of_nonneg_left hE_ge htu_pos.le
      linarith
    have hstep2 : Real.log |t - u| - ((sNum : ℝ) / 100) * (t - (j : ℝ) / 24) ≤
        (1 - lam) * (((q : ℝ) / S - 1) + ((E : ℝ) / S) * |(j : ℝ) / 24 - u|) +
        lam * (((q : ℝ) / S - 1) + ((E : ℝ) / S) * |((j : ℝ) + 1) / 24 - u| -
          ((sNum : ℝ) / 100) / 24) := by
      have h1 := mul_le_mul_of_nonneg_left habs_conv hE_nn
      have h2 : ((sNum : ℝ) / 100) * (t - (j : ℝ) / 24) = lam * (((sNum : ℝ) / 100) / 24) := by
        dsimp only [lam]; ring
      linarith
    have hcomb0 := mul_le_mul_of_nonneg_left (by simpa using hbr0) (by linarith : 0 ≤ 1 - lam)
    have hcomb1 := mul_le_mul_of_nonneg_left hbr1' hlam0
    linarith
  unfold checkSingle at hchk
  simp only [Bool.or_eq_true] at hchk
  rcases hchk with ((h1 | h2) | h3) | h4
  · exact htry _ _ h1
  · exact htry _ _ h2
  · exact htry _ _ h3
  · exact htry _ _ (Bool.and_eq_true _ _ |>.mp h4).2

private lemma verifyInterval_sound (fuel : Nat) :
    ∀ {j sNum c0 c1 c2 c3 u0 u1 : Int}, u0 ≤ u1 →
      verifyInterval fuel j sNum c0 c1 c2 c3 u0 u1 = true →
      (∀ k : Int, u1 ≤ k * 32 ∨ k * 32 ≤ u0) →
      ∀ {t u : ℝ}, (j : ℝ) / 24 ≤ t → t ≤ ((j : ℝ) + 1) / 24 →
        (u0 : ℝ) / D ≤ u → u ≤ (u1 : ℝ) / D → t ≠ u →
        Real.log |t - u| - ((sNum : ℝ) / 100) * (t - (j : ℝ) / 24) ≤
          ((c0 : ℝ) + c1 * u + c2 * u ^ 2 + c3 * u ^ 3) / 1000 := by
  induction fuel with
  | zero =>
    intro j sNum c0 c1 c2 c3 u0 u1 _ hchk hnc t u ht0 ht1 hu0 hu1 hne
    exact checkSingle_sound hchk hnc ht0 ht1 hu0 hu1 hne
  | succ fuel ih =>
    intro j sNum c0 c1 c2 c3 u0 u1 hu01 hchk hnc t u ht0 ht1 hu0 hu1 hne
    unfold verifyInterval at hchk
    split_ifs at hchk with hsing
    · exact checkSingle_sound hsing hnc ht0 ht1 hu0 hu1 hne
    · simp only [Bool.and_eq_true] at hchk
      set um := (u0 + u1) / 2
      have hum1 : u0 ≤ um := by dsimp only [um]; omega
      have hum2 : um ≤ u1 := by dsimp only [um]; omega
      rcases le_total u ((um : ℝ) / D) with hle | hge
      · exact ih hum1 hchk.1 (fun k => (hnc k).imp (fun h => hum2.trans h) id) ht0 ht1 hu0 hle hne
      · exact ih hum2 hchk.2 (fun k => (hnc k).imp id (fun h => h.trans hum1)) ht0 ht1 hge hu1 hne

private lemma verifyPieceLoop_sound (j sNum c0 c1 c2 c3 : Int) :
    ∀ (m : Nat), 0 < m → verifyPieceLoop j sNum c0 c1 c2 c3 m = true →
      ∀ {t u : ℝ}, (j : ℝ) / 24 ≤ t → t ≤ ((j : ℝ) + 1) / 24 →
        0 ≤ u → u ≤ ((m : Int) * 32 : ℝ) / D → t ≠ u →
        Real.log |t - u| - ((sNum : ℝ) / 100) * (t - (j : ℝ) / 24) ≤
          ((c0 : ℝ) + c1 * u + c2 * u ^ 2 + c3 * u ^ 3) / 1000 := by
  intro m
  induction m with
  | zero => intro h0; omega
  | succ m ih =>
    intro _ hchk t u ht0 ht1 hu0 hu1 hne
    unfold verifyPieceLoop at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases le_total u (((m : Int) * 32 : ℝ) / D) with hle | hge
    · by_cases hm0 : m = 0
      · subst hm0
        have hu_l : (((0 : Nat) : Int) * 32 : ℝ) / D ≤ u := by simpa using hu0
        have hu_r : u ≤ ((((0 + 1 : Nat) : Int) * 32 : ℝ) / D) := by simpa using hu1
        exact verifyInterval_sound 4 (by norm_num) hchk.1 (fun k => by omega) ht0 ht1
          (by simpa using hu_l) (by simpa using hu_r) hne
      · exact ih (by omega) hchk.2 ht0 ht1 hu0 hle hne
    · have hu_l : (((m : Int) * 32 : Int) : ℝ) / D ≤ u := by exact_mod_cast hge
      have hu_r : u ≤ ((((m + 1 : Nat) : Int) * 32 : Int) : ℝ) / D := by
        push_cast at hu1 ⊢; exact hu1
      exact verifyInterval_sound 4 (by omega) hchk.1 (fun k => by omega) ht0 ht1 hu_l hu_r hne

private lemma cubicPieces_sound {j sNum c0 c1 c2 c3 : Int}
    (hmem : (j, sNum, c0, c1, c2, c3) ∈ cubicPieces)
    {t u : ℝ} (ht0 : (j : ℝ) / 24 ≤ t) (ht1 : t ≤ ((j : ℝ) + 1) / 24)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hne : t ≠ u) :
    Real.log |t - u| - ((sNum : ℝ) / 100) * (t - (j : ℝ) / 24) ≤
      ((c0 : ℝ) + c1 * u + c2 * u ^ 2 + c3 * u ^ 3) / 1000 := by
  have hall := List.all_eq_true.mp verifyCubicAll_true _ hmem
  have hu1' : u ≤ (((24 : Nat) : Int) * 32 : ℝ) / D := by
    have : ((((24 : Nat) : Int) * 32 : ℝ) / D) = 1 := by norm_num [D]
    linarith
  exact verifyPieceLoop_sound j sNum c0 c1 c2 c3 24 (by norm_num) hall ht0 ht1 hu0 hu1' hne

private lemma trapezoid_exp_linear {a c α β : ℝ} (hac : a ≤ c) :
    ∫ x in a..c, Real.exp (α + β * x) ≤
      (c - a) / 2 * (Real.exp (α + β * a) + Real.exp (α + β * c)) := by
  rcases eq_or_lt_of_le hac with rfl | hlt
  · simp
  have hlen : 0 < c - a := by linarith
  have hconv : ConvexOn ℝ Set.univ Real.exp := convexOn_exp
  have hpt : ∀ x ∈ Set.Icc a c, Real.exp (α + β * x) ≤
      ((c - x) / (c - a)) * Real.exp (α + β * a) + ((x - a) / (c - a)) * Real.exp (α + β * c) := by
    intro x hx
    have h1 : 0 ≤ (c - x) / (c - a) := div_nonneg (by linarith [hx.2]) hlen.le
    have h2 : 0 ≤ (x - a) / (c - a) := div_nonneg (by linarith [hx.1]) hlen.le
    have hsum : (c - x) / (c - a) + (x - a) / (c - a) = 1 := by field_simp [hlen.ne']; ring
    have hcomb := hconv.2 (Set.mem_univ (α + β * a)) (Set.mem_univ (α + β * c)) h1 h2 hsum
    have harg : ((c - x) / (c - a)) • (α + β * a) + ((x - a) / (c - a)) • (α + β * c) = α + β * x := by
      simp only [smul_eq_mul]; field_simp [hlen.ne']; ring
    rw [harg] at hcomb
    simpa only [smul_eq_mul] using hcomb
  have hint_rhs : ∫ x in a..c,
      (((c - x) / (c - a)) * Real.exp (α + β * a) + ((x - a) / (c - a)) * Real.exp (α + β * c)) =
      (c - a) / 2 * (Real.exp (α + β * a) + Real.exp (α + β * c)) := by
    let F : ℝ → ℝ := fun x =>
      (-(c - x) ^ 2 / (2 * (c - a))) * Real.exp (α + β * a) +
      ((x - a) ^ 2 / (2 * (c - a))) * Real.exp (α + β * c)
    have hF : ∀ x ∈ Set.uIcc a c, HasDerivAt F
        (((c - x) / (c - a)) * Real.exp (α + β * a) + ((x - a) / (c - a)) * Real.exp (α + β * c)) x := by
      intro x _
      have hd1 : HasDerivAt (fun y : ℝ => -(c - y) ^ 2 / (2 * (c - a))) ((c - x) / (c - a)) x := by
        have ha : HasDerivAt (fun y : ℝ => c - y) (-1) x := ((hasDerivAt_id x).const_sub c).congr_deriv (by ring)
        exact (((ha.pow 2).neg).div_const (2 * (c - a))).congr_deriv (by
          field_simp [hlen.ne']; ring)
      have hd2 : HasDerivAt (fun y : ℝ => (y - a) ^ 2 / (2 * (c - a))) ((x - a) / (c - a)) x := by
        have hb : HasDerivAt (fun y : ℝ => y - a) 1 x := (hasDerivAt_id x).sub_const a
        exact ((hb.pow 2).div_const (2 * (c - a))).congr_deriv (by
          field_simp [hlen.ne']; ring)
      exact (hd1.mul_const _).add (hd2.mul_const _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous _).intervalIntegrable a c)]
    dsimp only [F]
    field_simp [hlen.ne']; ring
  rw [← hint_rhs]
  exact intervalIntegral.integral_mono_on hac
    ((by fun_prop : Continuous (fun x => Real.exp (α + β * x))).intervalIntegrable a c)
    ((by fun_prop : Continuous _).intervalIntegrable a c) hpt

/-! ### Section 7: Final regime verification (b >= 64 and 2 <= b <= 63) -/

private noncomputable def qDotMuReal (c0 c1 c2 c3 : Int) (d : ℕ) : ℝ :=
  ((c0 : ℝ) + c1 * ((d : ℝ) / (4 * ((d : ℝ) - 1))) +
    c2 * ((d : ℝ) * (2 * (d : ℝ) - 1) / (4 * ((d : ℝ) - 1)) ^ 2) +
    c3 * ((d : ℝ) * (5 * (d : ℝ) ^ 2 - 6 * (d : ℝ) + 2) / (4 * ((d : ℝ) - 1)) ^ 3)) / 1000

private def qDotMuHi (c0 c1 c2 c3 d : Int) : Int :=
  let M := 4 * (d - 1)
  let num := c0 * M * M * M + c1 * d * M * M + c2 * d * (2 * d - 1) * M +
    c3 * d * (5 * d * d - 6 * d + 2)
  let den := 1000 * M * M * M
  (num * S + den - 1) / den

private lemma qDotMuHi_sound {c0 c1 c2 c3 : Int} {d : ℕ} (hd : 2 ≤ d) :
    qDotMuReal c0 c1 c2 c3 d ≤ ((qDotMuHi c0 c1 c2 c3 (d : Int) : Int) : ℝ) / S := by
  unfold qDotMuReal qDotMuHi
  set di : Int := (d : Int)
  have hdi : 2 ≤ di := by dsimp only [di]; exact_mod_cast hd
  set M : Int := 4 * (di - 1)
  have hM_pos : 0 < M := by dsimp only [M]; omega
  set num : Int := c0 * M * M * M + c1 * di * M * M + c2 * di * (2 * di - 1) * M +
    c3 * di * (5 * di * di - 6 * di + 2)
  set den : Int := 1000 * M * M * M
  have hden_pos : 0 < den := by dsimp only [den]; positivity
  have hdiv := div_le_div_of_nonneg_right (le_int_ediv_ceil (a := num * S) hden_pos) S_pos_real.le
  have hMr : (M : ℝ) = 4 * ((d : ℝ) - 1) := by dsimp only [M, di]; push_cast; ring
  have hMr_ne : (M : ℝ) ≠ 0 := by exact_mod_cast hM_pos.ne'
  have hdenr_ne : (den : ℝ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  have heq : ((c0 : ℝ) + c1 * ((d : ℝ) / (4 * ((d : ℝ) - 1))) +
      c2 * ((d : ℝ) * (2 * (d : ℝ) - 1) / (4 * ((d : ℝ) - 1)) ^ 2) +
      c3 * ((d : ℝ) * (5 * (d : ℝ) ^ 2 - 6 * (d : ℝ) + 2) / (4 * ((d : ℝ) - 1)) ^ 3)) / 1000 =
      ((num * S : Int) : ℝ) / (den : ℝ) / (S : ℝ) := by
    rw [← hMr]
    dsimp only [num, den, di]
    push_cast
    field_simp [hMr_ne, S_pos_real.ne']
  rw [heq]
  exact hdiv

private lemma piece_abs_w_integral_le {n l d : ℕ} (hn : n = l + d) (hn3 : 3 ≤ n) (hd : 2 ≤ d)
    (hl : 0 < l) {M : Matrix (Fin n) (Fin n) ℕ} (hM : M ∈ regular n l)
    {j sNum c0 c1 c2 c3 : Int} (hmem : (j, sNum, c0, c1, c2, c3) ∈ cubicPieces)
    (hj0 : 0 ≤ j) (hj24 : j < 24) :
    let wM := fun x : ℝ =>
      ∑ σ : Equiv.Perm (Fin n), ∑ S : Finset (Fin n),
      ((∏ i ∈ S, ((M (σ i) i : ℝ) - 1)) / (n - S.card).factorial / (l : ℝ) ^ n) *
        (Real.exp (-x) * x ^ (n - S.card))
    let R : ℝ := 4 * ((d : ℝ) - 1)
    ∫ x in ((j : ℝ) * R / 24)..(((j : ℝ) + 1) * R / 24), |wM x| ≤
      (R / 48) *
        (Real.exp (-((j : ℝ) * R / 24) + (n : ℝ) * (Real.log (R / l) + qDotMuReal c0 c1 c2 c3 d)) +
         Real.exp (-(((j : ℝ) + 1) * R / 24) +
           (n : ℝ) * (Real.log (R / l) + qDotMuReal c0 c1 c2 c3 d + ((sNum : ℝ) / 100) / 24))) := by
  intro wM R
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hl_r : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hj0_r : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj0
  have hj24_r : (j : ℝ) + 1 ≤ 24 := by
    have : j + 1 ≤ 24 := by omega
    exact_mod_cast this
  set a0 : ℝ := (j : ℝ) * R / 24
  set a1 : ℝ := ((j : ℝ) + 1) * R / 24
  have ha01 : a0 ≤ a1 := by dsimp only [a0, a1]; linarith
  set α : ℝ := (n : ℝ) * (Real.log (R / l) + qDotMuReal c0 c1 c2 c3 d - ((sNum : ℝ) / 100) * ((j : ℝ) / 24))
  set β : ℝ := -1 + (n : ℝ) * ((sNum : ℝ) / 100) / R
  have hpt : ∀ x ∈ Set.Icc a0 a1, |wM x| ≤ Real.exp (α + β * x) := by
    intro x hx
    have hx0 : 0 ≤ x := le_trans (by dsimp only [a0]; positivity) hx.1
    have hxR : x ≤ R := le_trans hx.2 (by dsimp only [a1]; nlinarith)
    have ht0 : (j : ℝ) / 24 ≤ x / R := (le_div_iff₀ hR_pos).mpr (by dsimp only [a0] at hx; linarith [hx.1])
    have ht1 : x / R ≤ ((j : ℝ) + 1) / 24 := (div_le_iff₀ hR_pos).mpr (by dsimp only [a1] at hx; linarith [hx.2])
    have hw_eq : |wM x| = (Real.exp (-x) / (l : ℝ) ^ n) * |(matchingPoly M).eval x| := by
      dsimp only [wM]
      rw [rook_sum_eq_mu M x hx0, ← matchingPoly_eval_nonneg M hx0, abs_mul,
        abs_of_pos (div_pos (Real.exp_pos (-x)) (pow_pos hl_r n))]
    rw [hw_eq]
    have hcub := matchingPoly_abs_ub_of_cubic hn hn3 hd hM (t₀ := (j : ℝ) / 24)
      (s := (sNum : ℝ) / 100) (c0 := (c0 : ℝ) / 1000) (c1 := (c1 : ℝ) / 1000)
      (c2 := (c2 : ℝ) / 1000) (c3 := (c3 : ℝ) / 1000) hx0 hxR (fun u hu0 hu1 hne => by
        have h := cubicPieces_sound hmem ht0 ht1 hu0 hu1 hne
        linarith)
    have hln : (l : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log (l : ℝ)) := by
      rw [Real.exp_nat_mul, Real.exp_log hl_r]
    have hmul := mul_le_mul_of_nonneg_left hcub (div_pos (Real.exp_pos (-x)) (pow_pos hl_r n)).le
    refine hmul.trans_eq ?_
    rw [hln, div_mul_eq_mul_div, ← Real.exp_add, ← Real.exp_sub]
    congr 1
    dsimp only [α, β, qDotMuReal]
    rw [Real.log_div hR_pos.ne' hl_r.ne']
    dsimp only [R]
    field_simp [hR_pos.ne']
    ring
  have hcont_w : Continuous (fun x => |wM x|) :=
    (OMA.R_minc_normalized_minimum_permanent_monotonicity_R2.rook_integral M l).1.abs
  have hint_le := intervalIntegral.integral_mono_on ha01
    (hcont_w.intervalIntegrable (μ := volume) a0 a1)
    ((by fun_prop : Continuous (fun x => Real.exp (α + β * x))).intervalIntegrable (μ := volume) a0 a1) hpt
  have htrap := trapezoid_exp_linear (α := α) (β := β) ha01
  have hlen : (a1 - a0) / 2 = R / 48 := by dsimp only [a0, a1]; ring
  have he0 : α + β * a0 = -a0 + (n : ℝ) * (Real.log (R / l) + qDotMuReal c0 c1 c2 c3 d) := by
    dsimp only [α, β, a0]; field_simp [hR_pos.ne']; ring
  have he1 : α + β * a1 = -a1 +
      (n : ℝ) * (Real.log (R / l) + qDotMuReal c0 c1 c2 c3 d + ((sNum : ℝ) / 100) / 24) := by
    dsimp only [α, β, a1]; field_simp [hR_pos.ne']; ring
  rw [hlen, he0, he1] at htrap
  exact hint_le.trans htrap

private noncomputable def phiB (b n k : ℕ) (x : ℝ) : ℝ :=
  -x + (n : ℝ) * (Real.log ((x - (b : ℝ)) / ((k : ℝ) + 1)) -
    (b : ℝ) * ((b : ℝ) - 1) / (2 * (x - (b : ℝ)) ^ 2) -
    (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) / (3 * (x - (b : ℝ)) ^ 3))

private lemma mid_wB_integral_le {n k b : ℕ} (hn : n = k + b + 1) (hb : 2 ≤ b)
    (h4 : 4 * b + 4 ≤ n) {B : Matrix (Fin n) (Fin n) ℕ} (hB : B ∈ regular n (k + 1)) :
    let wB := fun x : ℝ =>
      ∑ σ : Equiv.Perm (Fin n), ∑ S : Finset (Fin n),
      ((∏ i ∈ S, ((B (σ i) i : ℝ) - 1)) / (n - S.card).factorial / ((k + 1 : ℕ) : ℝ) ^ n) *
        (Real.exp (-x) * x ^ (n - S.card))
    let a := 7 * (b : ℝ) / 3
    let c := (b : ℝ) - 1
    let xB := a ^ 2 / (a - c)
    ∫ x in (4 * ((b : ℝ) - 1))..xB, wB x ≤
      (xB - 4 * ((b : ℝ) - 1)) * Real.exp (phiB b n k xB) := by
  intro wB a c xB
  have hb_r : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have h4_r : 4 * (b : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast h4
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hxB_eq : xB = 49 * (b : ℝ) ^ 2 / (12 * (b : ℝ) + 9) := by
    dsimp only [xB, a, c]
    have h1 : 7 * (b : ℝ) / 3 - ((b : ℝ) - 1) ≠ 0 := by linarith
    have h2 : 12 * (b : ℝ) + 9 ≠ 0 := by linarith
    rw [div_eq_div_iff h1 h2]; ring
  have hxB_gt : 4 * ((b : ℝ) - 1) < xB := by
    rw [hxB_eq, lt_div_iff₀ (by linarith)]; nlinarith
  have hxB_sub_lt : xB - (b : ℝ) < (n : ℝ) := by
    rw [hxB_eq]
    have hden : 0 < 12 * (b : ℝ) + 9 := by linarith
    have h1 : 49 * (b : ℝ) ^ 2 / (12 * (b : ℝ) + 9) - (b : ℝ) < 4 * (b : ℝ) + 4 := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hden]; nlinarith
    linarith
  have hmono : MonotoneOn (phiB b n k) (Set.Icc (4 * ((b : ℝ) - 1)) xB) := by
    have hd : ∀ x ∈ Set.Icc (4 * ((b : ℝ) - 1)) xB,
        HasDerivAt (phiB b n k)
          (-1 + (n : ℝ) * (1 / (x - (b : ℝ)) +
            (b : ℝ) * ((b : ℝ) - 1) / (x - (b : ℝ)) ^ 3 +
            (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) / (x - (b : ℝ)) ^ 4)) x := by
      intro x hx
      have hy_pos : 0 < x - (b : ℝ) := by linarith [hx.1]
      have h1 : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
      have hsub : HasDerivAt (fun t : ℝ => t - (b : ℝ)) 1 x := (hasDerivAt_id x).sub_const (b : ℝ)
      have hlog : HasDerivAt (fun t : ℝ => Real.log ((t - (b : ℝ)) / ((k : ℝ) + 1)))
          (1 / (x - (b : ℝ))) x := by
        have hd_arg : HasDerivAt (fun t : ℝ => (t - (b : ℝ)) / ((k : ℝ) + 1))
            (1 / ((k : ℝ) + 1)) x := hsub.div_const ((k : ℝ) + 1)
        refine (hd_arg.log (div_pos hy_pos hk1_pos).ne').congr_deriv ?_
        field_simp [hy_pos.ne', hk1_pos.ne']
      have hq2 : HasDerivAt (fun t : ℝ => (b : ℝ) * ((b : ℝ) - 1) / (2 * (t - (b : ℝ)) ^ 2))
          (-((b : ℝ) * ((b : ℝ) - 1) / (x - (b : ℝ)) ^ 3)) x := by
        have hp : HasDerivAt (fun t : ℝ => 2 * (t - (b : ℝ)) ^ 2) (4 * (x - (b : ℝ))) x :=
          ((hsub.pow 2).const_mul 2).congr_deriv (by ring)
        refine ((hasDerivAt_const x _).div hp (by positivity)).congr_deriv ?_
        field_simp [hy_pos.ne']; ring
      have hq3 : HasDerivAt (fun t : ℝ => (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) / (3 * (t - (b : ℝ)) ^ 3))
          (-((b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) / (x - (b : ℝ)) ^ 4)) x := by
        have hp : HasDerivAt (fun t : ℝ => 3 * (t - (b : ℝ)) ^ 3) (9 * (x - (b : ℝ)) ^ 2) x :=
          ((hsub.pow 3).const_mul 3).congr_deriv (by ring)
        refine ((hasDerivAt_const x _).div hp (by positivity)).congr_deriv ?_
        field_simp [hy_pos.ne']; ring
      refine (h1.add (((hlog.sub hq2).sub hq3).const_mul (n : ℝ))).congr_deriv ?_
      ring
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => by rw [interior_Icc] at hx; exact (hd x (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        rw [(hd x (Set.Ioo_subset_Icc_self hx)).deriv]
        have hy_pos : 0 < x - (b : ℝ) := by linarith [hx.1]
        have hy_lt : x - (b : ℝ) < (n : ℝ) := by linarith [hx.2]
        have h1 : 1 ≤ (n : ℝ) * (1 / (x - (b : ℝ))) := by
          rw [mul_one_div, one_le_div hy_pos]; exact hy_lt.le
        have h2 : 0 ≤ (b : ℝ) * ((b : ℝ) - 1) / (x - (b : ℝ)) ^ 3 := by
          exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (pow_nonneg hy_pos.le 3)
        have h3 : 0 ≤ (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) / (x - (b : ℝ)) ^ 4 := by
          exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
            (pow_nonneg hy_pos.le 4)
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
        nlinarith)
  have hconst : (xB - 4 * ((b : ℝ) - 1)) * Real.exp (phiB b n k xB) =
      ∫ _ in (4 * ((b : ℝ) - 1))..xB, Real.exp (phiB b n k xB) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [hconst, intervalIntegral.integral_of_le hxB_gt.le, intervalIntegral.integral_of_le hxB_gt.le]
  have hcont_wB : Continuous wB :=
    (OMA.R_minc_normalized_minimum_permanent_monotonicity_R2.rook_integral B (k + 1)).1
  refine MeasureTheory.setIntegral_mono_on
    (hcont_wB.integrableOn_Ioc) (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    measurableSet_Ioc (fun x hx => ?_)
  have hx_nn : 0 ≤ x := by linarith [hx.1]
  have hw_eq : wB x = (Real.exp (-x) / ((k + 1 : ℕ) : ℝ) ^ n) * (matchingPoly B).eval x := by
    dsimp only [wB]; rw [rook_sum_eq_mu B x hx_nn, ← matchingPoly_eval_nonneg B hx_nn]
  rw [hw_eq]
  have hub := matchingPoly_ub_above_support (by omega : n = (k + 1) + b) (by omega) hb hB hx.1
  have hmul := mul_le_mul_of_nonneg_left hub (by positivity : 0 ≤ Real.exp (-x) / ((k + 1 : ℕ) : ℝ) ^ n)
  have heq_phi : (Real.exp (-x) / ((k + 1 : ℕ) : ℝ) ^ n) *
      Real.exp ((n : ℝ) * (Real.log (x - (b : ℝ)) -
        (b : ℝ) * ((b : ℝ) - 1) / (2 * (x - (b : ℝ)) ^ 2) -
        (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) / (3 * (x - (b : ℝ)) ^ 3))) =
      Real.exp (phiB b n k x) := by
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
    have hpow : ((k + 1 : ℕ) : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log ((k : ℝ) + 1)) := by
      rw [hcast, Real.exp_nat_mul, Real.exp_log hk1_pos]
    rw [hpow, div_mul_eq_mul_div, ← Real.exp_add, ← Real.exp_sub]
    congr 1
    unfold phiB
    rw [Real.log_div (by linarith [hx.1]) hk1_pos.ne']
    ring
  rw [heq_phi] at hmul
  exact hmul.trans (Real.exp_le_exp.mpr (hmono ⟨hx.1.le, hx.2⟩ (Set.right_mem_Icc.mpr hxB_gt.le) hx.2))

/-! ### Section 7B: Large-b regime (b >= 64) -/

private def verifyLargeB : Bool :=
  let log43 := logHiCert 4 3
  cubicPieces.all fun (j, s, c0, c1, c2, c3) =>
    let k0 := 64 * c0 + 16 * c1 + 8 * c2 + 5 * c3
    let k1 := 16 * c1 + 12 * c2 + 9 * c3
    let k2 := 4 * c2 + 5 * c3
    let k3 := c3
    let num := k0 * 63 * 63 * 63 + max 0 k1 * 63 * 63 + max 0 k2 * 63 + max 0 k3
    let den : Int := 64000 * 63 * 63 * 63
    let qHi := (num * S + den - 1) / den
    let e0 := -((j * S) / 24) + log43 + qHi
    let dsHi := if 0 ≤ s then (s * S + 2399) / 2400 else -((-s * S) / 2400)
    let e1 := -(((j + 1) * S) / 24) + log43 + qHi + dsHi
    e0 ≤ -1048000 && e1 ≤ -1048000

private theorem large_b_ok : verifyLargeB = true := by decide

private lemma large_b_t_log_le {n l d : ℕ} (hn : n = l + d) (hd : 2 ≤ d) (hl : 0 < l)
    (h4d : 4 * d ≤ n) {t : ℝ} (ht1 : t ≤ 1) :
    -t * (4 * ((d : ℝ) - 1)) / (n : ℝ) + Real.log (4 * ((d : ℝ) - 1) / (l : ℝ)) ≤
      -t + Real.log (4 / 3) := by
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hl_r : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hn_r : (n : ℝ) = (l : ℝ) + (d : ℝ) := by exact_mod_cast hn
  have h4d_r : 4 * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4d
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hfac : 4 * ((d : ℝ) - 1) / (l : ℝ) = (4 / 3) * (3 * ((d : ℝ) - 1) / (l : ℝ)) := by ring
  rw [hfac, Real.log_mul (by norm_num) (div_pos (by linarith) hl_r).ne']
  have hlog := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < 3 * ((d : ℝ) - 1)) hl_r)
  have h1m : 0 ≤ 1 - 4 * ((d : ℝ) - 1) / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hn_pos]; linarith
  have ht_le : t * (1 - 4 * ((d : ℝ) - 1) / (n : ℝ)) ≤ 1 - 4 * ((d : ℝ) - 1) / (n : ℝ) := by
    simpa using mul_le_mul_of_nonneg_right ht1 h1m
  have hdiff : (1 - 4 * ((d : ℝ) - 1) / (n : ℝ)) + (3 * ((d : ℝ) - 1) / (l : ℝ) - 1) ≤ 0 := by
    have heq : (1 - 4 * ((d : ℝ) - 1) / (n : ℝ)) + (3 * ((d : ℝ) - 1) / (l : ℝ) - 1) =
        ((d : ℝ) - 1) * (4 * (d : ℝ) - (n : ℝ)) / ((n : ℝ) * (l : ℝ)) := by
      field_simp [hn_pos.ne', hl_r.ne']; rw [hn_r]; ring
    rw [heq]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (mul_nonneg hn_pos.le hl_r.le)
  have hrew : -t * (4 * ((d : ℝ) - 1)) / (n : ℝ) + t = t * (1 - 4 * ((d : ℝ) - 1) / (n : ℝ)) := by ring
  linarith

private lemma large_b_qDotMu_le {c0 c1 c2 c3 : Int} {d : ℕ} (hd : 64 ≤ d) :
    let k0 := 64 * c0 + 16 * c1 + 8 * c2 + 5 * c3
    let k1 := 16 * c1 + 12 * c2 + 9 * c3
    let k2 := 4 * c2 + 5 * c3
    let k3 := c3
    let num := k0 * 63 * 63 * 63 + max 0 k1 * 63 * 63 + max 0 k2 * 63 + max 0 k3
    let den : Int := 64000 * 63 * 63 * 63
    qDotMuReal c0 c1 c2 c3 d ≤ (((num * S + den - 1) / den : Int) : ℝ) / S := by
  intro k0 k1 k2 k3 num den
  have hd_r : (64 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  set ε : ℝ := 1 / ((d : ℝ) - 1)
  have hε0 : 0 < ε := div_pos one_pos hd1_pos
  have hε1 : ε ≤ 1 / 63 := by
    dsimp only [ε]; rw [one_div_le_one_div hd1_pos (by norm_num)]; linarith
  have hexp : qDotMuReal c0 c1 c2 c3 d =
      ((k0 : ℝ) + (k1 : ℝ) * ε + (k2 : ℝ) * ε ^ 2 + (k3 : ℝ) * ε ^ 3) / 64000 := by
    unfold qDotMuReal
    dsimp only [k0, k1, k2, k3, ε]
    push_cast
    field_simp [hd1_pos.ne']
    ring
  rw [hexp]
  have h1 : (k1 : ℝ) * ε ≤ (max (0 : Int) k1 : ℝ) * (1 / 63) := by
    have hk : (k1 : ℝ) ≤ (max (0 : Int) k1 : ℝ) := by exact_mod_cast le_max_right (0 : Int) k1
    have hnn : (0 : ℝ) ≤ (max (0 : Int) k1 : ℝ) := by exact_mod_cast le_max_left (0 : Int) k1
    exact (mul_le_mul_of_nonneg_right hk hε0.le).trans (mul_le_mul_of_nonneg_left hε1 hnn)
  have h2 : (k2 : ℝ) * ε ^ 2 ≤ (max (0 : Int) k2 : ℝ) * (1 / 63) ^ 2 := by
    have hk : (k2 : ℝ) ≤ (max (0 : Int) k2 : ℝ) := by exact_mod_cast le_max_right (0 : Int) k2
    have hnn : (0 : ℝ) ≤ (max (0 : Int) k2 : ℝ) := by exact_mod_cast le_max_left (0 : Int) k2
    exact (mul_le_mul_of_nonneg_right hk (sq_nonneg ε)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε0.le hε1 2) hnn)
  have h3 : (k3 : ℝ) * ε ^ 3 ≤ (max (0 : Int) k3 : ℝ) * (1 / 63) ^ 3 := by
    have hk : (k3 : ℝ) ≤ (max (0 : Int) k3 : ℝ) := by exact_mod_cast le_max_right (0 : Int) k3
    have hnn : (0 : ℝ) ≤ (max (0 : Int) k3 : ℝ) := by exact_mod_cast le_max_left (0 : Int) k3
    exact (mul_le_mul_of_nonneg_right hk (pow_nonneg hε0.le 3)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε0.le hε1 3) hnn)
  have hnum_eq : ((k0 : ℝ) + (max (0 : Int) k1 : ℝ) * (1 / 63) +
      (max (0 : Int) k2 : ℝ) * (1 / 63) ^ 2 + (max (0 : Int) k3 : ℝ) * (1 / 63) ^ 3) / 64000 =
      ((num * S : Int) : ℝ) / (den : ℝ) / S := by
    dsimp only [num, den]; push_cast; field_simp [S_pos_real.ne']; ring
  have hden_pos : (0 : Int) < den := by dsimp only [den]; decide
  have hceil := div_le_div_of_nonneg_right (le_int_ediv_ceil (a := num * S) hden_pos) S_pos_real.le
  calc ((k0 : ℝ) + (k1 : ℝ) * ε + (k2 : ℝ) * ε ^ 2 + (k3 : ℝ) * ε ^ 3) / 64000
      ≤ ((k0 : ℝ) + (max (0 : Int) k1 : ℝ) * (1 / 63) +
          (max (0 : Int) k2 : ℝ) * (1 / 63) ^ 2 + (max (0 : Int) k3 : ℝ) * (1 / 63) ^ 3) / 64000 := by
        linarith
    _ = ((num * S : Int) : ℝ) / (den : ℝ) / S := hnum_eq
    _ ≤ (((num * S + den - 1) / den : Int) : ℝ) / S := hceil

private lemma large_b_abs_w_integral_le {n l d : ℕ} (hn : n = l + d) (hd : 64 ≤ d)
    (h4d : 4 * d ≤ n) (hl : 0 < l) {M : Matrix (Fin n) (Fin n) ℕ} (hM : M ∈ regular n l) :
    let wM := fun x : ℝ =>
      ∑ σ : Equiv.Perm (Fin n), ∑ S : Finset (Fin n),
      ((∏ i ∈ S, ((M (σ i) i : ℝ) - 1)) / (n - S.card).factorial / (l : ℝ) ^ n) *
        (Real.exp (-x) * x ^ (n - S.card))
    let R : ℝ := 4 * ((d : ℝ) - 1)
    ∫ x in (0 : ℝ)..R, |wM x| ≤ R * Real.exp (-(1048 / 1000 : ℝ) * (n : ℝ)) := by
  intro wM R
  have hd2 : 2 ≤ d := by omega
  have hn3 : 3 ≤ n := by omega
  have hd_r : (64 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hcont_w : Continuous (fun x => |wM x|) :=
    (OMA.R_minc_normalized_minimum_permanent_monotonicity_R2.rook_integral M l).1.abs
  have hlog43 : Real.log (4 / 3) ≤ ((logHiCert 4 3 : Int) : ℝ) / S := by
    simpa using logHiCert_sound (p := 4) (q := 3) (by norm_num) (by norm_num)
  have hloop : ∀ (ps : List (Int × Int × Int × Int × Int × Int)) (k : Int),
      0 ≤ k → isSequential k ps = true → (∀ p ∈ ps, p ∈ cubicPieces) →
      ∫ x in ((k : ℝ) * R / 24)..R, |wM x| ≤
        ((24 - (k : ℝ)) * R / 24) * Real.exp (-(1048 / 1000 : ℝ) * (n : ℝ)) := by
    intro ps
    induction ps with
    | nil =>
      intro k _ hseq _
      simp only [isSequential, beq_iff_eq] at hseq
      subst hseq
      have h24 : ((24 : Int) : ℝ) * R / 24 = R := by push_cast; ring
      rw [h24, intervalIntegral.integral_same]
      have : (24 - ((24 : Int) : ℝ)) * R / 24 = 0 := by push_cast; ring
      rw [this, zero_mul]
    | cons p rest ih =>
      rcases p with ⟨j, s, c0, c1, c2, c3⟩
      intro k hk0 hseq hsub
      simp only [isSequential, Bool.and_eq_true, beq_iff_eq] at hseq
      rcases hseq with ⟨rfl, hseq'⟩
      have hj24 : j < 24 := by
        have hlen : ∀ (qs : List (Int × Int × Int × Int × Int × Int)) (m : Int),
            isSequential m qs = true → m ≤ 24 := by
          intro qs; induction qs with
          | nil => intro m hm; simp only [isSequential, beq_iff_eq] at hm; omega
          | cons _ ts iht =>
            intro m hm; simp only [isSequential, Bool.and_eq_true, beq_iff_eq] at hm
            have := iht _ hm.2; omega
        have := hlen rest (j + 1) hseq'; omega
      have hmem : (j, s, c0, c1, c2, c3) ∈ cubicPieces := hsub _ (List.mem_cons_self ..)
      have hchk := List.all_eq_true.mp large_b_ok _ hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      set k0 := 64 * c0 + 16 * c1 + 8 * c2 + 5 * c3
      set k1 := 16 * c1 + 12 * c2 + 9 * c3
      set k2 := 4 * c2 + 5 * c3
      set k3 := c3
      set num := k0 * 63 * 63 * 63 + max 0 k1 * 63 * 63 + max 0 k2 * 63 + max 0 k3
      set den : Int := 64000 * 63 * 63 * 63
      set qHi := (num * S + den - 1) / den
      set dsHi := if 0 ≤ s then (s * S + 2399) / 2400 else -((-s * S) / 2400)
      have hq_le : qDotMuReal c0 c1 c2 c3 d ≤ (qHi : ℝ) / S := large_b_qDotMu_le hd
      have hds_le : ((s : ℝ) / 100) / 24 ≤ (dsHi : ℝ) / S := by
        dsimp only [dsHi]; split_ifs with hs0
        · have h := le_int_ediv_ceil (a := s * S) (b := 2400) (by norm_num)
          have heq : s * S + 2400 - 1 = s * S + 2399 := by omega
          rw [heq] at h
          have hd' := div_le_div_of_nonneg_right h S_pos_real.le
          push_cast at hd'
          have hrew : (s : ℝ) * (S : ℝ) / 2400 / (S : ℝ) = ((s : ℝ) / 100) / 24 := by
            field_simp [S_pos_real.ne']; ring
          linarith
        · have h := int_ediv_le (a := -s * S) (b := 2400) (by norm_num)
          have hd' := div_le_div_of_nonneg_right h S_pos_real.le
          push_cast at hd'
          have hrew : -(s : ℝ) * (S : ℝ) / 2400 / (S : ℝ) = -(((s : ℝ) / 100) / 24) := by
            field_simp [S_pos_real.ne']; ring
          have hneg : ((-((-s * S) / 2400) : Int) : ℝ) / S = -((((-s * S) / 2400 : Int) : ℝ) / S) := by
            push_cast; ring
          linarith
      have hj_div : -((j : ℝ) / 24) ≤ -(((j * S / 24 : Int) : ℝ) / S) := by
        have h := int_ediv_le (a := j * S) (b := 24) (by norm_num)
        have hd' := div_le_div_of_nonneg_right h S_pos_real.le
        push_cast at hd'
        have hrew : (j : ℝ) * (S : ℝ) / 24 / (S : ℝ) = (j : ℝ) / 24 := by
          field_simp [S_pos_real.ne']
        linarith
      have hj1_div : -(((j : ℝ) + 1) / 24) ≤ -((((j + 1) * S / 24 : Int) : ℝ) / S) := by
        have h := int_ediv_le (a := (j + 1) * S) (b := 24) (by norm_num)
        have hd' := div_le_div_of_nonneg_right h S_pos_real.le
        push_cast at hd'
        have hrew : ((j : ℝ) + 1) * (S : ℝ) / 24 / (S : ℝ) = ((j : ℝ) + 1) / 24 := by
          field_simp [S_pos_real.ne']
        linarith
      have he0_r : (((-(j * S / 24) + logHiCert 4 3 + qHi : Int) : ℝ) / S) ≤ -(1048 / 1000 : ℝ) := by
        have h1 : ((-(j * S / 24) + logHiCert 4 3 + qHi : Int) : ℝ) ≤ (-1048000 : ℝ) := by
          exact_mod_cast hchk.1
        have h2 := div_le_div_of_nonneg_right h1 S_pos_real.le
        have hSval : (S : ℝ) = 1000000 := by norm_num [S]
        rw [hSval] at h2 ⊢; linarith
      have he1_r : (((-((j + 1) * S / 24) + logHiCert 4 3 + qHi + dsHi : Int) : ℝ) / S) ≤
          -(1048 / 1000 : ℝ) := by
        have h1 : ((-((j + 1) * S / 24) + logHiCert 4 3 + qHi + dsHi : Int) : ℝ) ≤ (-1048000 : ℝ) := by
          exact_mod_cast hchk.2
        have h2 := div_le_div_of_nonneg_right h1 S_pos_real.le
        have hSval : (S : ℝ) = 1000000 := by norm_num [S]
        rw [hSval] at h2 ⊢; linarith
      have ht0_le : (j : ℝ) / 24 ≤ 1 := by
        have : (j : ℝ) ≤ 24 := by exact_mod_cast hj24.le
        linarith
      have ht1_le : ((j : ℝ) + 1) / 24 ≤ 1 := by
        have hj1 : j + 1 ≤ 24 := by omega
        have : (j : ℝ) + 1 ≤ 24 := by exact_mod_cast hj1
        linarith
      have hlog0 := large_b_t_log_le hn hd2 hl h4d ht0_le
      have hlog1 := large_b_t_log_le hn hd2 hl h4d ht1_le
      have hexp0 : -((j : ℝ) * R / 24) + (n : ℝ) * (Real.log (R / l) + qDotMuReal c0 c1 c2 c3 d) ≤
          -(1048 / 1000 : ℝ) * (n : ℝ) := by
        have hdiv_le : -((j : ℝ) / 24) * R / (n : ℝ) + Real.log (R / l) + qDotMuReal c0 c1 c2 c3 d ≤
            -(1048 / 1000 : ℝ) := by
          push_cast at he0_r
          have : ((-(j * S / 24 : Int) : ℝ) + (logHiCert 4 3 : ℝ) + (qHi : ℝ)) / S =
              -(((j * S / 24 : Int) : ℝ) / S) + (logHiCert 4 3 : ℝ) / S + (qHi : ℝ) / S := by ring
          linarith [hlog0, hlog43, hq_le, hj_div, he0_r]
        have hmul := mul_le_mul_of_nonneg_left hdiv_le hn_pos.le
        have hrew : (n : ℝ) * (-((j : ℝ) / 24) * R / (n : ℝ) + Real.log (R / l) + qDotMuReal c0 c1 c2 c3 d) =
            -((j : ℝ) * R / 24) + (n : ℝ) * (Real.log (R / l) + qDotMuReal c0 c1 c2 c3 d) := by
          field_simp [hn_pos.ne']; ring
        linarith
      have hexp1 : -(((j : ℝ) + 1) * R / 24) +
          (n : ℝ) * (Real.log (R / l) + qDotMuReal c0 c1 c2 c3 d + ((s : ℝ) / 100) / 24) ≤
          -(1048 / 1000 : ℝ) * (n : ℝ) := by
        have hdiv_le : -(((j : ℝ) + 1) / 24) * R / (n : ℝ) + Real.log (R / l) +
            qDotMuReal c0 c1 c2 c3 d + ((s : ℝ) / 100) / 24 ≤ -(1048 / 1000 : ℝ) := by
          push_cast at he1_r
          have : ((-((j + 1) * S / 24 : Int) : ℝ) + (logHiCert 4 3 : ℝ) + (qHi : ℝ) + (dsHi : ℝ)) / S =
              -((((j + 1) * S / 24 : Int) : ℝ) / S) + (logHiCert 4 3 : ℝ) / S +
                (qHi : ℝ) / S + (dsHi : ℝ) / S := by ring
          linarith [hlog1, hlog43, hq_le, hds_le, hj1_div, he1_r]
        have hmul := mul_le_mul_of_nonneg_left hdiv_le hn_pos.le
        have hrew : (n : ℝ) * (-(((j : ℝ) + 1) / 24) * R / (n : ℝ) + Real.log (R / l) +
            qDotMuReal c0 c1 c2 c3 d + ((s : ℝ) / 100) / 24) =
            -(((j : ℝ) + 1) * R / 24) +
              (n : ℝ) * (Real.log (R / l) + qDotMuReal c0 c1 c2 c3 d + ((s : ℝ) / 100) / 24) := by
          field_simp [hn_pos.ne']; ring
        linarith
      have hpiece := piece_abs_w_integral_le hn hn3 hd2 hl hM hmem hk0 hj24
      have hpiece_le : ∫ x in ((j : ℝ) * R / 24)..(((j : ℝ) + 1) * R / 24), |wM x| ≤
          (R / 24) * Real.exp (-(1048 / 1000 : ℝ) * (n : ℝ)) := by
        have h1 := Real.exp_le_exp.mpr hexp0
        have h2 := Real.exp_le_exp.mpr hexp1
        have hR48 : 0 ≤ R / 48 := by linarith
        nlinarith [hpiece, h1, h2, hR48]
      have hrest := ih (j + 1) (by omega) hseq' (fun q hq => hsub q (List.mem_cons_of_mem _ hq))
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hcont_w.intervalIntegrable (μ := volume) ((j : ℝ) * R / 24) (((j : ℝ) + 1) * R / 24))
        (hcont_w.intervalIntegrable (μ := volume) (((j : ℝ) + 1) * R / 24) R)
      push_cast at hrest
      have hcomb : (R / 24) * Real.exp (-(1048 / 1000 : ℝ) * (n : ℝ)) +
          ((24 - ((j : ℝ) + 1)) * R / 24) * Real.exp (-(1048 / 1000 : ℝ) * (n : ℝ)) =
          ((24 - (j : ℝ)) * R / 24) * Real.exp (-(1048 / 1000 : ℝ) * (n : ℝ)) := by ring
      linarith
  have hmain := hloop cubicPieces 0 le_rfl cubicPieces_isSequential (fun _ h => h)
  have h0 : ((0 : Int) : ℝ) * R / 24 = 0 := by simp
  have h24 : (24 - ((0 : Int) : ℝ)) * R / 24 = R := by simp
  rw [h0, h24] at hmain
  exact hmain

private lemma large_b_mid_exp_le {n k b : ℕ} (hn : n = k + b + 1) (hb : 64 ≤ b)
    (h4 : 4 * b + 4 ≤ n) :
    let a := 7 * (b : ℝ) / 3
    let c := (b : ℝ) - 1
    let xB := a ^ 2 / (a - c)
    phiB b n k xB ≤ -(1048 / 1000 : ℝ) * (n : ℝ) := by
  intro a c xB
  have hb_r : (64 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hn_r : (n : ℝ) = (k : ℝ) + (b : ℝ) + 1 := by exact_mod_cast hn
  have h4_r : 4 * (b : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast h4
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hk1_eq : (k : ℝ) + 1 = (n : ℝ) - (b : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hxB_eq : xB = 49 * (b : ℝ) ^ 2 / (12 * (b : ℝ) + 9) := by
    dsimp only [xB, a, c]
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring
  have hxB_le : xB ≤ (49 / 12 : ℝ) * (b : ℝ) := by
    rw [hxB_eq, div_le_iff₀ (by linarith)]; nlinarith
  set yB : ℝ := xB - (b : ℝ)
  have hyB_pos : 0 < yB := by
    dsimp only [yB]; rw [hxB_eq, sub_pos, lt_div_iff₀ (by linarith)]; nlinarith
  have hyB_le : yB ≤ (37 / 12 : ℝ) * (b : ℝ) := by dsimp only [yB]; linarith
  have hlog_le : Real.log (yB / ((k : ℝ) + 1)) ≤ yB / ((k : ℝ) + 1) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hyB_pos hk1_pos)
  have hlin_le : -xB / (n : ℝ) + (yB / ((k : ℝ) + 1) - 1) ≤ -1 + 1 / 144 := by
    have hid : -xB / (n : ℝ) + (yB / ((k : ℝ) + 1) - 1) =
        -1 + (b : ℝ) * (xB - (n : ℝ)) / ((n : ℝ) * ((k : ℝ) + 1)) := by
      dsimp only [yB]; rw [hk1_eq]; field_simp [hn_pos.ne', (show (n : ℝ) - (b : ℝ) ≠ 0 by linarith)]; ring
    rw [hid]
    have hnum_le : (b : ℝ) * (xB - (n : ℝ)) ≤ (b : ℝ) ^ 2 / 12 := by
      have : xB - (n : ℝ) ≤ (b : ℝ) / 12 := by linarith
      nlinarith
    have hden_ge : 12 * (b : ℝ) ^ 2 ≤ (n : ℝ) * ((k : ℝ) + 1) := by nlinarith
    have hq_le : (b : ℝ) * (xB - (n : ℝ)) / ((n : ℝ) * ((k : ℝ) + 1)) ≤ 1 / 144 := by
      rw [div_le_iff₀ (mul_pos hn_pos hk1_pos)]
      nlinarith
    linarith
  have hv1_ge : (51 / 1000 : ℝ) ≤ (b : ℝ) * ((b : ℝ) - 1) / (2 * yB ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hy2 : yB ^ 2 ≤ ((37 / 12 : ℝ) * (b : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hyB_pos.le hyB_le 2
    nlinarith
  have hv2_ge : (10 / 1000 : ℝ) ≤ (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) / (3 * yB ^ 3) := by
    rw [le_div_iff₀ (by positivity)]
    have hy3 : yB ^ 3 ≤ ((37 / 12 : ℝ) * (b : ℝ)) ^ 3 :=
      pow_le_pow_left₀ hyB_pos.le hyB_le 3
    have hb_cub : (63 / 64 : ℝ) * (62 / 64 : ℝ) * (b : ℝ) ^ 3 ≤
        (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) := by
      have h1 : (63 / 64 : ℝ) * (b : ℝ) ≤ (b : ℝ) - 1 := by linarith
      have h2 : (62 / 64 : ℝ) * (b : ℝ) ≤ (b : ℝ) - 2 := by linarith
      have h12 : ((63 / 64 : ℝ) * (b : ℝ)) * ((62 / 64 : ℝ) * (b : ℝ)) ≤
          ((b : ℝ) - 1) * ((b : ℝ) - 2) :=
        mul_le_mul h1 h2 (by positivity) (by linarith)
      have h3 := mul_le_mul_of_nonneg_left h12 (by positivity : (0 : ℝ) ≤ (b : ℝ))
      linarith
    nlinarith
  have hper_n : -xB / (n : ℝ) + Real.log (yB / ((k : ℝ) + 1)) -
      (b : ℝ) * ((b : ℝ) - 1) / (2 * yB ^ 2) -
      (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) / (3 * yB ^ 3) ≤ -(1048 / 1000 : ℝ) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hper_n hn_pos.le
  unfold phiB
  have hrew : (n : ℝ) * (-xB / (n : ℝ) + Real.log (yB / ((k : ℝ) + 1)) -
      (b : ℝ) * ((b : ℝ) - 1) / (2 * yB ^ 2) -
      (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) / (3 * yB ^ 3)) =
      -xB + (n : ℝ) * (Real.log (yB / ((k : ℝ) + 1)) -
        (b : ℝ) * ((b : ℝ) - 1) / (2 * yB ^ 2) -
        (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) / (3 * yB ^ 3)) := by
    field_simp [hn_pos.ne']; ring
  linarith

private lemma large_b_poly_vs_exp {n : ℝ} (hn : 260 ≤ n) :
    (9 / 4 : ℝ) * n * Real.sqrt n ≤ (88 / 1000 : ℝ) * Real.exp ((48 / 1000 : ℝ) * n) := by
  have hn_pos : 0 < n := by linarith
  have hsq : ((9 / 4 : ℝ) * (1000 / 88 : ℝ)) ^ 2 * n ^ 3 ≤ Real.exp ((96 / 1000 : ℝ) * n) := by
    have h1 : Real.exp ((96 / 1000 : ℝ) * n) =
        Real.exp ((84 / 1000 : ℝ) * n) * Real.exp ((12 / 1000 : ℝ) * n) := by
      rw [← Real.exp_add]; congr 1; ring
    have he1 : (2500000000 : ℝ) ≤ Real.exp ((84 / 1000 : ℝ) * n) := by
      have hge1 : Real.exp ((91 / 100 : ℝ) * 24) ≤ Real.exp ((84 / 1000 : ℝ) * n) :=
        Real.exp_le_exp.mpr (by linarith)
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 91 / 100) 5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        Nat.cast_mul, pow_zero, pow_one, div_one, zero_add] at hsum
      have hbase : (2478 / 1000 : ℝ) ≤ Real.exp (91 / 100) := by norm_num at hsum ⊢; linarith
      have hpow : Real.exp ((91 / 100 : ℝ) * 24) = (Real.exp (91 / 100)) ^ 24 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hpow] at hge1
      calc (2500000000 : ℝ) ≤ (2478 / 1000 : ℝ) ^ 24 := by norm_num
        _ ≤ (Real.exp (91 / 100)) ^ 24 := pow_le_pow_left₀ (by norm_num) hbase 24
        _ ≤ Real.exp ((84 / 1000 : ℝ) * n) := hge1
    have he2 : ((12 / 1000 : ℝ) * n) ^ 3 / 6 ≤ Real.exp ((12 / 1000 : ℝ) * n) := by
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (12 / 1000) * n) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        Nat.cast_mul, pow_zero, pow_one, div_one, zero_add] at hsum
      have h1_nn : 0 ≤ (1 : ℝ) + (12 / 1000 : ℝ) * n + ((12 / 1000 : ℝ) * n) ^ 2 / 2 := by positivity
      norm_num at hsum ⊢; linarith
    rw [h1]
    have hmul := mul_le_mul he1 he2 (by positivity) (Real.exp_pos _).le
    have hcoeff : ((9 / 4 : ℝ) * (1000 / 88 : ℝ)) ^ 2 * n ^ 3 ≤
        2500000000 * (((12 / 1000 : ℝ) * n) ^ 3 / 6) := by
      have hn3_nn : 0 ≤ n ^ 3 := pow_nonneg hn_pos.le 3
      have hconst : ((9 / 4 : ℝ) * (1000 / 88 : ℝ)) ^ 2 ≤ 2500000000 * ((12 / 1000 : ℝ) ^ 3 / 6) := by
        norm_num
      calc ((9 / 4 : ℝ) * (1000 / 88 : ℝ)) ^ 2 * n ^ 3
          ≤ (2500000000 * ((12 / 1000 : ℝ) ^ 3 / 6)) * n ^ 3 :=
            mul_le_mul_of_nonneg_right hconst hn3_nn
        _ = 2500000000 * (((12 / 1000 : ℝ) * n) ^ 3 / 6) := by ring
    exact hcoeff.trans hmul
  have hsq2 : ((9 / 4 : ℝ) * n * Real.sqrt n) ^ 2 ≤
      ((88 / 1000 : ℝ) * Real.exp ((48 / 1000 : ℝ) * n)) ^ 2 := by
    have hlhs : ((9 / 4 : ℝ) * n * Real.sqrt n) ^ 2 = (9 / 4 : ℝ) ^ 2 * n ^ 3 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring
    have hrhs : ((88 / 1000 : ℝ) * Real.exp ((48 / 1000 : ℝ) * n)) ^ 2 =
        (88 / 1000 : ℝ) ^ 2 * Real.exp ((96 / 1000 : ℝ) * n) := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 1; congr 1; ring
    rw [hlhs, hrhs]
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ (88 / 1000) ^ 2)
    have hrew : (88 / 1000 : ℝ) ^ 2 * (((9 / 4 : ℝ) * (1000 / 88 : ℝ)) ^ 2 * n ^ 3) =
        (9 / 4 : ℝ) ^ 2 * n ^ 3 := by ring
    linarith
  nlinarith [Real.exp_pos ((48 / 1000 : ℝ) * n), Real.sqrt_nonneg n]

private lemma regime_large_b {n k b : ℕ} (hk : 0 < k) (hn : n = k + b + 1) (hb : 64 ≤ b)
    (h4 : 4 * b + 4 ≤ n) {A B : Matrix (Fin n) (Fin n) ℕ}
    (hA : A ∈ regular n k) (hB : B ∈ regular n (k + 1)) :
    let w := fun (M : Matrix (Fin n) (Fin n) ℕ) (l : ℕ) (x : ℝ) =>
      ∑ σ : Equiv.Perm (Fin n), ∑ S : Finset (Fin n),
      ((∏ i ∈ S, ((M (σ i) i : ℝ) - 1)) / (n - S.card).factorial / (l : ℝ) ^ n) *
        (Real.exp (-x) * x ^ (n - S.card))
    let a := 7 * (b : ℝ) / 3
    let c := (b : ℝ) - 1
    let xB := a ^ 2 / (a - c)
    (∫ x in (0 : ℝ)..(4 * ((b : ℝ) - 1)), |w B (k + 1) x|) +
      (∫ x in (4 * ((b : ℝ) - 1))..xB, w B (k + 1) x) +
      (∫ x in (0 : ℝ)..(4 * (b : ℝ)), |w A k x|) ≤
      ((1 / 10 : ℝ) / (n : ℝ)) * (∫ x in Set.Ioi xB, w B (k + 1) x) := by
  intro w a c xB
  have hb2 : 2 ≤ b := by omega
  have hb_r : (64 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hn_r : (260 : ℝ) ≤ (n : ℝ) := by
    have : 260 ≤ n := by omega
    exact_mod_cast this
  have h4_r : 4 * (b : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast h4
  have hA_int := large_b_abs_w_integral_le (d := b + 1) (by omega) (by omega) (by omega) hk hA
  have hB_int := large_b_abs_w_integral_le (d := b) (by omega) hb (by omega) (by omega) hB
  have hmid := mid_wB_integral_le hn hb2 h4 hB
  have hmid_exp := large_b_mid_exp_le hn hb h4
  have hxB_eq : xB = 49 * (b : ℝ) ^ 2 / (12 * (b : ℝ) + 9) := by
    dsimp only [xB, a, c]
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring
  have hxB_gt : 4 * ((b : ℝ) - 1) ≤ xB := by
    rw [hxB_eq, le_div_iff₀ (by linarith)]; nlinarith
  have hmid_le : ∫ x in (4 * ((b : ℝ) - 1))..xB, w B (k + 1) x ≤
      (xB - 4 * ((b : ℝ) - 1)) * Real.exp (-(1048 / 1000 : ℝ) * (n : ℝ)) :=
    hmid.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmid_exp) (by linarith))
  have hA_eq : 4 * (((b + 1 : ℕ) : ℝ) - 1) = 4 * (b : ℝ) := by push_cast; ring
  rw [hA_eq] at hA_int
  have hsum_coeff : 4 * ((b : ℝ) - 1) + (xB - 4 * ((b : ℝ) - 1)) + 4 * (b : ℝ) ≤ (9 / 4 : ℝ) * (n : ℝ) := by
    have hxB_le : xB ≤ (49 / 12 : ℝ) * (b : ℝ) := by
      rw [hxB_eq, div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hlhs_le : (∫ x in (0 : ℝ)..(4 * ((b : ℝ) - 1)), |w B (k + 1) x|) +
      (∫ x in (4 * ((b : ℝ) - 1))..xB, w B (k + 1) x) +
      (∫ x in (0 : ℝ)..(4 * (b : ℝ)), |w A k x|) ≤
      ((9 / 4 : ℝ) * (n : ℝ)) * Real.exp (-(1048 / 1000 : ℝ) * (n : ℝ)) := by
    have h1 := add_le_add (add_le_add hB_int hmid_le) hA_int
    have h2 : (4 * ((b : ℝ) - 1) + (xB - 4 * ((b : ℝ) - 1)) + 4 * (b : ℝ)) *
        Real.exp (-(1048 / 1000 : ℝ) * (n : ℝ)) ≤
        ((9 / 4 : ℝ) * (n : ℝ)) * Real.exp (-(1048 / 1000 : ℝ) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hsum_coeff (Real.exp_pos _).le
    linarith
  have hrhs_ge := rhs_universal_lb hn hb2 h4 (fun h => by omega) hB
  have hpoly := large_b_poly_vs_exp hn_r
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hcmp : ((9 / 4 : ℝ) * (n : ℝ)) * Real.exp (-(1048 / 1000 : ℝ) * (n : ℝ)) ≤
      ((1 / 10 : ℝ) / (n : ℝ)) * ((88 / 100 : ℝ) * Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ))) := by
    have hexp_split : Real.exp (-(n : ℝ)) =
        Real.exp (-(1048 / 1000 : ℝ) * (n : ℝ)) * Real.exp ((48 / 1000 : ℝ) * (n : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split]
    have h1 : (9 / 4 : ℝ) * (n : ℝ) * (n : ℝ) ≤
        (88 / 1000 : ℝ) * Real.sqrt (n : ℝ) * Real.exp ((48 / 1000 : ℝ) * (n : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hpoly hsq_pos.le
      have hsq_n : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      calc (9 / 4 : ℝ) * (n : ℝ) * (n : ℝ)
          = (9 / 4 : ℝ) * (n : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by rw [hsq_n]
        _ = (9 / 4 : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by ring
        _ ≤ (88 / 1000 : ℝ) * Real.exp ((48 / 1000 : ℝ) * (n : ℝ)) * Real.sqrt (n : ℝ) := hmul
        _ = (88 / 1000 : ℝ) * Real.sqrt (n : ℝ) * Real.exp ((48 / 1000 : ℝ) * (n : ℝ)) := by ring
    have h2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hn_pos.le)
      (Real.exp_pos (-(1048 / 1000 : ℝ) * (n : ℝ))).le
    have hrew1 : (9 / 4 : ℝ) * (n : ℝ) * (n : ℝ) / (n : ℝ) *
        Real.exp (-(1048 / 1000 : ℝ) * (n : ℝ)) =
        (9 / 4 : ℝ) * (n : ℝ) * Real.exp (-(1048 / 1000 : ℝ) * (n : ℝ)) := by
      field_simp [hn_pos.ne']
    have hrew2 : (88 / 1000 : ℝ) * Real.sqrt (n : ℝ) * Real.exp ((48 / 1000 : ℝ) * (n : ℝ)) / (n : ℝ) *
        Real.exp (-(1048 / 1000 : ℝ) * (n : ℝ)) =
        (1 / 10 : ℝ) / (n : ℝ) * ((88 / 100 : ℝ) * Real.sqrt (n : ℝ) *
          (Real.exp (-(1048 / 1000 : ℝ) * (n : ℝ)) * Real.exp ((48 / 1000 : ℝ) * (n : ℝ)))) := by
      ring
    linarith
  have hrhs_mul := mul_le_mul_of_nonneg_left hrhs_ge (by positivity : 0 ≤ (1 / 10 : ℝ) / (n : ℝ))
  exact hlhs_le.trans (hcmp.trans hrhs_mul)

/-! ### Section 7C: Small-b regime (2 <= b <= 63) -/

private def alphaRat (b : Nat) : Int × Int :=
  if b == 2 then (1, 100) else if b == 3 then (1, 25) else if b == 4 then (7, 100) else (1, 10)

private def nMin (b : Nat) : Nat :=
  if b == 2 then 19 else if b == 3 then 17 else 4 * b + 4

private def lhsPieceSum (bi ni MA MB logA logB : Int) :
    List (Int × Int × Int × Int × Int × Int) → Option Int
  | [] => some 0
  | (j, s, c0, c1, c2, c3) :: rest =>
    let qA := qDotMuHi c0 c1 c2 c3 (bi + 1)
    let qB := qDotMuHi c0 c1 c2 c3 bi
    let ds := if 0 ≤ s then (ni * s * S + 2399) / 2400 else -((-ni * s * S) / 2400)
    let eA0 := ni * (S + logA + qA) - (j * MA * S) / 24
    let eA1 := ni * (S + logA + qA) + ds - ((j + 1) * MA * S) / 24
    let eB0 := ni * (S + logB + qB) - (j * MB * S) / 24
    let eB1 := ni * (S + logB + qB) + ds - ((j + 1) * MB * S) / 24
    match expHiNonpos eA0, expHiNonpos eA1, expHiNonpos eB0, expHiNonpos eB1,
          lhsPieceSum bi ni MA MB logA logB rest with
    | some vA0, some vA1, some vB0, some vB1, some r =>
      some ((MA * (vA0 + vA1) + 47) / 48 + (MB * (vB0 + vB1) + 47) / 48 + r)
    | _, _, _, _, _ => none

private def lhsMonoOk (bi logA logB : Int) : List (Int × Int × Int × Int × Int × Int) → Bool
  | [] => true
  | (_, s, c0, c1, c2, c3) :: rest =>
    let qA := qDotMuHi c0 c1 c2 c3 (bi + 1)
    let qB := qDotMuHi c0 c1 c2 c3 bi
    let ds1 := if 0 ≤ s then (s * S + 2399) / 2400 else 0
    logA + qA + ds1 ≤ 0 && logB + qB + ds1 ≤ 0 && lhsMonoOk bi logA logB rest

private def lhsEnHiVal (b n : Nat) : Option Int :=
  let bi : Int := b
  let ni : Int := n
  let ki : Int := n - b - 1
  let MA : Int := 4 * bi
  let MB : Int := 4 * (bi - 1)
  let logA := logHiCert MA ki
  let logB := logHiCert MB (ki + 1)
  let xBn := 49 * bi * bi
  let xBd := 12 * bi + 9
  let xmBn := 37 * bi * bi - 9 * bi
  let logxB := logHiCert xmBn (xBd * (ki + 1))
  let v1 := (bi * (bi - 1) * xBd * xBd * S) / (2 * xmBn * xmBn)
  let v2 := (bi * (bi - 1) * (bi - 2) * xBd * xBd * xBd * S) / (3 * xmBn * xmBn * xmBn)
  let eB2 := ni * (S + logxB - v1 - v2) - (xBn * S) / xBd
  let lenN := bi * bi + 12 * bi + 36
  match lhsPieceSum bi ni MA MB logA logB cubicPieces, expHiNonpos eB2 with
  | some tot, some vB2 => some (tot + (lenN * vB2 + xBd - 1) / xBd)
  | _, _ => none

private def lhsMonoCheck (b n : Nat) : Bool :=
  let bi : Int := b
  let ki : Int := n - b - 1
  let MA : Int := 4 * bi
  let MB : Int := 4 * (bi - 1)
  let logA := logHiCert MA ki
  let logB := logHiCert MB (ki + 1)
  let xBd := 12 * bi + 9
  let xmBn := 37 * bi * bi - 9 * bi
  xmBn ≤ xBd * (ki + 1) && lhsMonoOk bi logA logB cubicPieces

private def isqrtStep : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | fuel + 1, n, x =>
    if x == 0 then 0 else isqrtStep fuel n ((x + n / x) / 2)

private def isqrt (n : Nat) : Nat :=
  if n == 0 then 0 else isqrtStep 10 n (n / 2 + 1)

private def rhsGVal (bi ni ki sp : Int) : Int :=
  let sb := sp + 12 * (bi - 1)
  let quadHi := (sb * sb * S + 12 * sp - 1) / (12 * sp)
  let l1 := logLoCert (sp - 12) (12 * (ki + 1))
  let l2 := logLoCert sp (sp - 12)
  ni * S - quadHi + ni * (l1 + (bi - 1) * l2)

private def rhsSumLoopAux (bi ni ki u gu : Int) : List Int → Int
  | [] => 0
  | v :: rest =>
    let gv := rhsGVal bi ni ki v
    let term :=
      if v ≤ u then 0
      else
        let jacN := u * u - 144 * (bi - 1) * (bi - 1)
        let jacD := u * u
        let eMid := expLo ((gu + gv) / 2)
        ((v - u) * jacN * eMid) / (12 * jacD)
    term + rhsSumLoopAux bi ni ki v gv rest

private def rhsSumLoop (bi ni ki : Int) : List Int → Int
  | [] => 0
  | u :: rest => rhsSumLoopAux bi ni ki u (rhsGVal bi ni ki u) rest

private def rhsEnLo10 (b n : Nat) : Int :=
  let bi : Int := b
  let ni : Int := n
  let ki : Int := n - b - 1
  let (ap, aq) := alphaRat b
  let sFloor : Int := max (16 * bi + 12) (24 * (bi - 1))
  let s0 : Int := 12 * (ki + 2)
  let r12 : Int := (isqrt (144 * n) : Int)
  let pt (m : Int) : Int := max sFloor (s0 + (m * r12) / 4)
  let pts : List Int := [pt (-9), pt (-7), pt (-5), pt (-3), pt (-1), pt 1, pt 3, pt 5, pt 7, pt 9, pt 11]
  let tot := rhsSumLoop bi ni ki pts
  (ap * tot) / (aq * ni)

private def univCheckVal (b n : Nat) (l : Int) : Bool :=
  let (ap, aq) := alphaRat b
  let lhsSq := (n : Int) * l * l * (100 * aq) * (100 * aq)
  let rhsSq := (88 * ap * S) * (88 * ap * S)
  0 ≤ l && lhsMonoCheck b n && lhsSq < rhsSq

private def verifySmallBOne (b : Nat) : Bool :=
  let n0 := nMin b
  match lhsEnHiVal b n0 with
  | none => false
  | some l0 =>
    if univCheckVal b n0 l0 then true
    else
      l0 < rhsEnLo10 b n0 &&
      match lhsEnHiVal b (n0 + 1) with
      | none => false
      | some l1 =>
        if univCheckVal b (n0 + 1) l1 then true
        else
          l1 < rhsEnLo10 b (n0 + 1) &&
          match lhsEnHiVal b (n0 + 2) with
          | none => false
          | some l2 => univCheckVal b (n0 + 2) l2

private def verifySmallRange (lo : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => verifySmallBOne (lo + k) && verifySmallRange lo k

private theorem small_range_1a : verifySmallRange 2 4 = true := by decide
private theorem small_range_1b : verifySmallRange 6 4 = true := by decide
private theorem small_range_1c : verifySmallRange 10 4 = true := by decide
private theorem small_range_1d : verifySmallRange 14 4 = true := by decide
private theorem small_range_2 : verifySmallRange 18 16 = true := by decide
private theorem small_range_3 : verifySmallRange 34 16 = true := by decide
private theorem small_range_4 : verifySmallRange 50 14 = true := by decide

private lemma verifySmallRange_mem {lo len : Nat} (h : verifySmallRange lo len = true)
    {b : Nat} (hb1 : lo ≤ b) (hb2 : b < lo + len) : verifySmallBOne b = true := by
  induction len with
  | zero => omega
  | succ k ih =>
    simp only [verifySmallRange, Bool.and_eq_true] at h
    by_cases heq : b = lo + k
    · subst heq; exact h.1
    · exact ih h.2 (by omega)

private lemma verifySmallBOne_true {b : Nat} (hb1 : 2 ≤ b) (hb2 : b ≤ 63) :
    verifySmallBOne b = true := by
  by_cases h1 : b < 6
  · exact verifySmallRange_mem small_range_1a hb1 h1
  · by_cases h2 : b < 10
    · exact verifySmallRange_mem small_range_1b (by omega) h2
    · by_cases h3 : b < 14
      · exact verifySmallRange_mem small_range_1c (by omega) h3
      · by_cases h4 : b < 18
        · exact verifySmallRange_mem small_range_1d (by omega) h4
        · by_cases h5 : b < 34
          · exact verifySmallRange_mem small_range_2 (by omega) h5
          · by_cases h6 : b < 50
            · exact verifySmallRange_mem small_range_3 (by omega) h6
            · exact verifySmallRange_mem small_range_4 (by omega) (by omega)

private noncomputable def lhsPieceReal (b n : ℕ) :
    List (Int × Int × Int × Int × Int × Int) → ℝ
  | [] => 0
  | (j, s, c0, c1, c2, c3) :: rest =>
    let MA : ℝ := 4 * (b : ℝ)
    let MB : ℝ := 4 * ((b : ℝ) - 1)
    let kR : ℝ := (n : ℝ) - (b : ℝ) - 1
    let qA := qDotMuReal c0 c1 c2 c3 (b + 1)
    let qB := qDotMuReal c0 c1 c2 c3 b
    let tA := (MA / 48) *
      (Real.exp ((n : ℝ) * (1 + Real.log (MA / kR) + qA) - (j : ℝ) * MA / 24) +
       Real.exp ((n : ℝ) * (1 + Real.log (MA / kR) + qA + ((s : ℝ) / 100) / 24) -
         ((j : ℝ) + 1) * MA / 24))
    let tB := (MB / 48) *
      (Real.exp ((n : ℝ) * (1 + Real.log (MB / (kR + 1)) + qB) - (j : ℝ) * MB / 24) +
       Real.exp ((n : ℝ) * (1 + Real.log (MB / (kR + 1)) + qB + ((s : ℝ) / 100) / 24) -
         ((j : ℝ) + 1) * MB / 24))
    tA + tB + lhsPieceReal b n rest

private noncomputable def lhsTotalReal (b n : ℕ) : ℝ :=
  let a := 7 * (b : ℝ) / 3
  let c := (b : ℝ) - 1
  let xB := a ^ 2 / (a - c)
  lhsPieceReal b n cubicPieces +
    (xB - 4 * ((b : ℝ) - 1)) * Real.exp ((n : ℝ) + phiB b n (n - b - 1) xB)

private lemma lhs_integral_le_real {n k b : ℕ} (hk : 0 < k) (hn : n = k + b + 1) (hb : 2 ≤ b)
    (h4 : 4 * b + 4 ≤ n) {A B : Matrix (Fin n) (Fin n) ℕ}
    (hA : A ∈ regular n k) (hB : B ∈ regular n (k + 1)) :
    let w := fun (M : Matrix (Fin n) (Fin n) ℕ) (l : ℕ) (x : ℝ) =>
      ∑ σ : Equiv.Perm (Fin n), ∑ S : Finset (Fin n),
      ((∏ i ∈ S, ((M (σ i) i : ℝ) - 1)) / (n - S.card).factorial / (l : ℝ) ^ n) *
        (Real.exp (-x) * x ^ (n - S.card))
    let a := 7 * (b : ℝ) / 3
    let c := (b : ℝ) - 1
    let xB := a ^ 2 / (a - c)
    Real.exp (n : ℝ) *
      ((∫ x in (0 : ℝ)..(4 * ((b : ℝ) - 1)), |w B (k + 1) x|) +
       (∫ x in (4 * ((b : ℝ) - 1))..xB, w B (k + 1) x) +
       (∫ x in (0 : ℝ)..(4 * (b : ℝ)), |w A k x|)) ≤
      lhsTotalReal b n := by
  intro w a c xB
  have hb_r : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hn_r : (n : ℝ) = (k : ℝ) + (b : ℝ) + 1 := by exact_mod_cast hn
  have hkR : (n : ℝ) - (b : ℝ) - 1 = (k : ℝ) := by linarith
  have hk_nat : n - b - 1 = k := by omega
  have hcontA : Continuous (fun x => |w A k x|) :=
    (OMA.R_minc_normalized_minimum_permanent_monotonicity_R2.rook_integral A k).1.abs
  have hcontB : Continuous (fun x => |w B (k + 1) x|) :=
    (OMA.R_minc_normalized_minimum_permanent_monotonicity_R2.rook_integral B (k + 1)).1.abs
  have hloop : ∀ (ps : List (Int × Int × Int × Int × Int × Int)) (m : Int),
      0 ≤ m → isSequential m ps = true → (∀ p ∈ ps, p ∈ cubicPieces) →
      Real.exp (n : ℝ) *
        ((∫ x in ((m : ℝ) * (4 * (b : ℝ)) / 24)..(4 * (b : ℝ)), |w A k x|) +
         (∫ x in ((m : ℝ) * (4 * ((b : ℝ) - 1)) / 24)..(4 * ((b : ℝ) - 1)), |w B (k + 1) x|)) ≤
        lhsPieceReal b n ps := by
    intro ps
    induction ps with
    | nil =>
      intro m _ hseq _
      simp only [isSequential, beq_iff_eq] at hseq; subst hseq
      have h1 : ((24 : Int) : ℝ) * (4 * (b : ℝ)) / 24 = 4 * (b : ℝ) := by push_cast; ring
      have h2 : ((24 : Int) : ℝ) * (4 * ((b : ℝ) - 1)) / 24 = 4 * ((b : ℝ) - 1) := by push_cast; ring
      rw [h1, h2, intervalIntegral.integral_same, intervalIntegral.integral_same]
      simp [lhsPieceReal]
    | cons p rest ih =>
      rcases p with ⟨j, s, c0, c1, c2, c3⟩
      intro m hm0 hseq hsub
      simp only [isSequential, Bool.and_eq_true, beq_iff_eq] at hseq
      rcases hseq with ⟨rfl, hseq'⟩
      have hj24 : j < 24 := by
        have hlen : ∀ (qs : List (Int × Int × Int × Int × Int × Int)) (u : Int),
            isSequential u qs = true → u ≤ 24 := by
          intro qs; induction qs with
          | nil => intro u hu; simp only [isSequential, beq_iff_eq] at hu; omega
          | cons _ ts iht =>
            intro u hu; simp only [isSequential, Bool.and_eq_true, beq_iff_eq] at hu
            have := iht _ hu.2; omega
        have := hlen rest (j + 1) hseq'; omega
      have hmem : (j, s, c0, c1, c2, c3) ∈ cubicPieces := hsub _ (List.mem_cons_self ..)
      have hpA := piece_abs_w_integral_le (d := b + 1) (by omega) (by omega) (by omega) hk hA hmem hm0 hj24
      have hpB := piece_abs_w_integral_le (d := b) (by omega) (by omega) hb (by omega) hB hmem hm0 hj24
      have hMA_eq : 4 * (((b + 1 : ℕ) : ℝ) - 1) = 4 * (b : ℝ) := by push_cast; ring
      rw [hMA_eq] at hpA
      have hrest := ih (j + 1) (by omega) hseq' (fun q hq => hsub q (List.mem_cons_of_mem _ hq))
      push_cast at hrest
      have hspA := intervalIntegral.integral_add_adjacent_intervals
        (hcontA.intervalIntegrable (μ := volume) ((j : ℝ) * (4 * (b : ℝ)) / 24) (((j : ℝ) + 1) * (4 * (b : ℝ)) / 24))
        (hcontA.intervalIntegrable (μ := volume) (((j : ℝ) + 1) * (4 * (b : ℝ)) / 24) (4 * (b : ℝ)))
      have hspB := intervalIntegral.integral_add_adjacent_intervals
        (hcontB.intervalIntegrable (μ := volume) ((j : ℝ) * (4 * ((b : ℝ) - 1)) / 24) (((j : ℝ) + 1) * (4 * ((b : ℝ) - 1)) / 24))
        (hcontB.intervalIntegrable (μ := volume) (((j : ℝ) + 1) * (4 * ((b : ℝ) - 1)) / 24) (4 * ((b : ℝ) - 1)))
      have hmA : Real.exp (n : ℝ) *
          (∫ x in ((j : ℝ) * (4 * (b : ℝ)) / 24)..(((j : ℝ) + 1) * (4 * (b : ℝ)) / 24), |w A k x|) ≤
          (4 * (b : ℝ) / 48) *
            (Real.exp ((n : ℝ) * (1 + Real.log (4 * (b : ℝ) / ((n : ℝ) - (b : ℝ) - 1)) +
                qDotMuReal c0 c1 c2 c3 (b + 1)) - (j : ℝ) * (4 * (b : ℝ)) / 24) +
             Real.exp ((n : ℝ) * (1 + Real.log (4 * (b : ℝ) / ((n : ℝ) - (b : ℝ) - 1)) +
                qDotMuReal c0 c1 c2 c3 (b + 1) + ((s : ℝ) / 100) / 24) -
                ((j : ℝ) + 1) * (4 * (b : ℝ)) / 24)) := by
        have h1 := mul_le_mul_of_nonneg_left hpA (Real.exp_pos (n : ℝ)).le
        refine h1.trans_eq ?_
        rw [hkR, ← mul_assoc, mul_comm (Real.exp (n : ℝ)), mul_assoc, mul_add,
          ← Real.exp_add, ← Real.exp_add]
        congr 1; congr 1 <;> (congr 1; ring)
      have hmB : Real.exp (n : ℝ) *
          (∫ x in ((j : ℝ) * (4 * ((b : ℝ) - 1)) / 24)..(((j : ℝ) + 1) * (4 * ((b : ℝ) - 1)) / 24), |w B (k + 1) x|) ≤
          (4 * ((b : ℝ) - 1) / 48) *
            (Real.exp ((n : ℝ) * (1 + Real.log (4 * ((b : ℝ) - 1) / (((n : ℝ) - (b : ℝ) - 1) + 1)) +
                qDotMuReal c0 c1 c2 c3 b) - (j : ℝ) * (4 * ((b : ℝ) - 1)) / 24) +
             Real.exp ((n : ℝ) * (1 + Real.log (4 * ((b : ℝ) - 1) / (((n : ℝ) - (b : ℝ) - 1) + 1)) +
                qDotMuReal c0 c1 c2 c3 b + ((s : ℝ) / 100) / 24) -
                ((j : ℝ) + 1) * (4 * ((b : ℝ) - 1)) / 24)) := by
        have h1 := mul_le_mul_of_nonneg_left hpB (Real.exp_pos (n : ℝ)).le
        refine h1.trans_eq ?_
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
        rw [hkR, hcast, ← mul_assoc, mul_comm (Real.exp (n : ℝ)), mul_assoc, mul_add,
          ← Real.exp_add, ← Real.exp_add]
        congr 1; congr 1 <;> (congr 1; ring)
      unfold lhsPieceReal
      dsimp only
      rw [← hspA, ← hspB, mul_add, mul_add, mul_add]
      rw [mul_add] at hrest
      linarith [hmA, hmB, hrest]
  have hp_all := hloop cubicPieces 0 le_rfl cubicPieces_isSequential (fun _ h => h)
  have h0A : ((0 : Int) : ℝ) * (4 * (b : ℝ)) / 24 = 0 := by simp
  have h0B : ((0 : Int) : ℝ) * (4 * ((b : ℝ) - 1)) / 24 = 0 := by simp
  rw [h0A, h0B] at hp_all
  have hmid := mid_wB_integral_le hn hb h4 hB
  have hmid_mul : Real.exp (n : ℝ) * (∫ x in (4 * ((b : ℝ) - 1))..xB, w B (k + 1) x) ≤
      (xB - 4 * ((b : ℝ) - 1)) * Real.exp ((n : ℝ) + phiB b n (n - b - 1) xB) := by
    have h1 := mul_le_mul_of_nonneg_left hmid (Real.exp_pos (n : ℝ)).le
    refine h1.trans_eq ?_
    rw [hk_nat, ← mul_assoc, mul_comm (Real.exp (n : ℝ)), mul_assoc, ← Real.exp_add]
  unfold lhsTotalReal
  dsimp only
  rw [mul_add, mul_add]
  rw [mul_add] at hp_all
  linarith [hp_all, hmid_mul]

private lemma lhsReal_le_cert {b n : ℕ} (hb : 2 ≤ b) (h4 : 4 * b + 4 ≤ n)
    {l : Int} (hl : lhsEnHiVal b n = some l) :
    lhsTotalReal b n ≤ (l : ℝ) / S := by
  have hb_r : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  set bi : Int := (b : Int)
  set ni : Int := (n : Int)
  set ki : Int := (n : Int) - (b : Int) - 1
  have hki_pos : 0 < ki := by dsimp only [ki]; omega
  have hki1_pos : 0 < ki + 1 := by omega
  have hMA_pos : (0 : Int) < 4 * bi := by dsimp only [bi]; omega
  have hMB_pos : (0 : Int) < 4 * (bi - 1) := by dsimp only [bi]; omega
  have hlogA : Real.log (4 * (b : ℝ) / ((n : ℝ) - (b : ℝ) - 1)) ≤ ((logHiCert (4 * bi) ki : Int) : ℝ) / S := by
    have h := logHiCert_sound hMA_pos hki_pos
    have heq : ((4 * bi : Int) : ℝ) / (ki : ℝ) = 4 * (b : ℝ) / ((n : ℝ) - (b : ℝ) - 1) := by
      dsimp only [bi, ki]; push_cast; ring
    rwa [heq] at h
  have hlogB : Real.log (4 * ((b : ℝ) - 1) / (((n : ℝ) - (b : ℝ) - 1) + 1)) ≤
      ((logHiCert (4 * (bi - 1)) (ki + 1) : Int) : ℝ) / S := by
    have h := logHiCert_sound hMB_pos hki1_pos
    have heq : ((4 * (bi - 1) : Int) : ℝ) / ((ki + 1 : Int) : ℝ) =
        4 * ((b : ℝ) - 1) / (((n : ℝ) - (b : ℝ) - 1) + 1) := by
      dsimp only [bi, ki]; push_cast; ring
    rwa [heq] at h
  have hpiece_loop : ∀ (ps : List (Int × Int × Int × Int × Int × Int)) (tot : Int),
      lhsPieceSum bi ni (4 * bi) (4 * (bi - 1))
        (logHiCert (4 * bi) ki) (logHiCert (4 * (bi - 1)) (ki + 1)) ps = some tot →
      lhsPieceReal b n ps ≤ (tot : ℝ) / S := by
    intro ps
    induction ps with
    | nil =>
      intro tot htot; simp only [lhsPieceSum, Option.some.injEq] at htot; subst htot
      simp [lhsPieceReal]
    | cons p rest ih =>
      rcases p with ⟨j, s, c0, c1, c2, c3⟩
      intro tot htot
      unfold lhsPieceSum at htot
      dsimp only at htot
      set qA := qDotMuHi c0 c1 c2 c3 (bi + 1)
      set qB := qDotMuHi c0 c1 c2 c3 bi
      set ds := if 0 ≤ s then (ni * s * S + 2399) / 2400 else -((-ni * s * S) / 2400)
      set eA0 := ni * (S + logHiCert (4 * bi) ki + qA) - (j * (4 * bi) * S) / 24
      set eA1 := ni * (S + logHiCert (4 * bi) ki + qA) + ds - ((j + 1) * (4 * bi) * S) / 24
      set eB0 := ni * (S + logHiCert (4 * (bi - 1)) (ki + 1) + qB) - (j * (4 * (bi - 1)) * S) / 24
      set eB1 := ni * (S + logHiCert (4 * (bi - 1)) (ki + 1) + qB) + ds - ((j + 1) * (4 * (bi - 1)) * S) / 24
      cases hA0 : expHiNonpos eA0 with
      | none => rw [hA0] at htot; simp at htot
      | some vA0 =>
      rw [hA0] at htot
      cases hA1 : expHiNonpos eA1 with
      | none => rw [hA1] at htot; simp at htot
      | some vA1 =>
      rw [hA1] at htot
      cases hB0 : expHiNonpos eB0 with
      | none => rw [hB0] at htot; simp at htot
      | some vB0 =>
      rw [hB0] at htot
      cases hB1 : expHiNonpos eB1 with
      | none => rw [hB1] at htot; simp at htot
      | some vB1 =>
      rw [hB1] at htot
      cases hR : lhsPieceSum bi ni (4 * bi) (4 * (bi - 1))
          (logHiCert (4 * bi) ki) (logHiCert (4 * (bi - 1)) (ki + 1)) rest with
      | none => rw [hR] at htot; simp at htot
      | some r =>
      rw [hR] at htot
      simp only [Option.some.injEq] at htot
      have hds_le : (n : ℝ) * (((s : ℝ) / 100) / 24) ≤ (ds : ℝ) / S := by
        dsimp only [ds]; split_ifs with hs0
        · have h := le_int_ediv_ceil (a := ni * s * S) (b := 2400) (by norm_num)
          have heq : ni * s * S + 2400 - 1 = ni * s * S + 2399 := by omega
          rw [heq] at h
          have hd := div_le_div_of_nonneg_right h S_pos_real.le
          dsimp only [ni] at hd; push_cast at hd
          have hrew : (n : ℝ) * (s : ℝ) * (S : ℝ) / 2400 / (S : ℝ) = (n : ℝ) * (((s : ℝ) / 100) / 24) := by
            field_simp [S_pos_real.ne']; ring
          linarith
        · have h := int_ediv_le (a := -ni * s * S) (b := 2400) (by norm_num)
          have hd := div_le_div_of_nonneg_right h S_pos_real.le
          dsimp only [ni] at hd; push_cast at hd
          have hrew : -(n : ℝ) * (s : ℝ) * (S : ℝ) / 2400 / (S : ℝ) = -((n : ℝ) * (((s : ℝ) / 100) / 24)) := by
            field_simp [S_pos_real.ne']; ring
          have hneg : ((-((-ni * s * S) / 2400) : Int) : ℝ) / S = -((((-ni * s * S) / 2400 : Int) : ℝ) / S) := by
            push_cast; ring
          linarith
      have hqA_le : qDotMuReal c0 c1 c2 c3 (b + 1) ≤ (qA : ℝ) / S := by
        simpa [qA, bi] using qDotMuHi_sound (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) (d := b + 1) (by omega)
      have hqB_le : qDotMuReal c0 c1 c2 c3 b ≤ (qB : ℝ) / S := qDotMuHi_sound hb
      have hdiv24 : ∀ (u M : Int), -(((u : ℝ) * (M : ℝ)) / 24) ≤ -(((u * M * S / 24 : Int) : ℝ) / S) := by
        intro u M
        have h := int_ediv_le (a := u * M * S) (b := 24) (by norm_num)
        have hd := div_le_div_of_nonneg_right h S_pos_real.le
        push_cast at hd
        have hrew : (u : ℝ) * (M : ℝ) * (S : ℝ) / 24 / (S : ℝ) = (u : ℝ) * (M : ℝ) / 24 := by
          field_simp [S_pos_real.ne']
        linarith
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
      have heA0_le : (n : ℝ) * (1 + Real.log (4 * (b : ℝ) / ((n : ℝ) - (b : ℝ) - 1)) +
          qDotMuReal c0 c1 c2 c3 (b + 1)) - (j : ℝ) * (4 * (b : ℝ)) / 24 ≤ (eA0 : ℝ) / S := by
        have hd := hdiv24 j (4 * bi)
        have hsum : 1 + Real.log (4 * (b : ℝ) / ((n : ℝ) - (b : ℝ) - 1)) + qDotMuReal c0 c1 c2 c3 (b + 1) ≤
            ((S + logHiCert (4 * bi) ki + qA : Int) : ℝ) / S := by
          push_cast; rw [add_div, add_div, div_self S_pos_real.ne']; linarith
        have hmul := mul_le_mul_of_nonneg_left hsum hn_nn
        have hrhs : (eA0 : ℝ) / S =
            (n : ℝ) * (((S + logHiCert (4 * bi) ki + qA : Int) : ℝ) / S) -
              (((j * (4 * bi) * S / 24 : Int) : ℝ) / S) := by
          dsimp only [eA0, ni]; push_cast; field_simp [S_pos_real.ne']
        rw [hrhs]
        have hd' : -((j : ℝ) * (4 * (b : ℝ)) / 24) ≤ -(((j * (4 * bi) * S / 24 : Int) : ℝ) / S) := by
          simpa [bi] using hd
        linarith [hmul, hd']
      have heA1_le : (n : ℝ) * (1 + Real.log (4 * (b : ℝ) / ((n : ℝ) - (b : ℝ) - 1)) +
          qDotMuReal c0 c1 c2 c3 (b + 1) + ((s : ℝ) / 100) / 24) -
          ((j : ℝ) + 1) * (4 * (b : ℝ)) / 24 ≤ (eA1 : ℝ) / S := by
        have hd := hdiv24 (j + 1) (4 * bi)
        have hsum : 1 + Real.log (4 * (b : ℝ) / ((n : ℝ) - (b : ℝ) - 1)) + qDotMuReal c0 c1 c2 c3 (b + 1) ≤
            ((S + logHiCert (4 * bi) ki + qA : Int) : ℝ) / S := by
          push_cast; rw [add_div, add_div, div_self S_pos_real.ne']; linarith
        have hmul := mul_le_mul_of_nonneg_left hsum hn_nn
        have hrhs : (eA1 : ℝ) / S =
            (n : ℝ) * (((S + logHiCert (4 * bi) ki + qA : Int) : ℝ) / S) +
              (ds : ℝ) / S - ((((j + 1) * (4 * bi) * S / 24 : Int) : ℝ) / S) := by
          dsimp only [eA1, ni]; push_cast; field_simp [S_pos_real.ne']
        rw [hrhs, mul_add (n : ℝ) _ (((s : ℝ) / 100) / 24)]
        have hd' : -(((j : ℝ) + 1) * (4 * (b : ℝ)) / 24) ≤
            -((((j + 1) * (4 * bi) * S / 24 : Int) : ℝ) / S) := by
          simpa [bi] using hd
        linarith [hmul, hds_le, hd']
      have heB0_le : (n : ℝ) * (1 + Real.log (4 * ((b : ℝ) - 1) / (((n : ℝ) - (b : ℝ) - 1) + 1)) +
          qDotMuReal c0 c1 c2 c3 b) - (j : ℝ) * (4 * ((b : ℝ) - 1)) / 24 ≤ (eB0 : ℝ) / S := by
        have hd := hdiv24 j (4 * (bi - 1))
        have hsum : 1 + Real.log (4 * ((b : ℝ) - 1) / (((n : ℝ) - (b : ℝ) - 1) + 1)) + qDotMuReal c0 c1 c2 c3 b ≤
            ((S + logHiCert (4 * (bi - 1)) (ki + 1) + qB : Int) : ℝ) / S := by
          push_cast; rw [add_div, add_div, div_self S_pos_real.ne']; linarith
        have hmul := mul_le_mul_of_nonneg_left hsum hn_nn
        have hrhs : (eB0 : ℝ) / S =
            (n : ℝ) * (((S + logHiCert (4 * (bi - 1)) (ki + 1) + qB : Int) : ℝ) / S) -
              (((j * (4 * (bi - 1)) * S / 24 : Int) : ℝ) / S) := by
          dsimp only [eB0, ni]; push_cast; field_simp [S_pos_real.ne']
        rw [hrhs]
        have hd' : -((j : ℝ) * (4 * ((b : ℝ) - 1)) / 24) ≤
            -(((j * (4 * (bi - 1)) * S / 24 : Int) : ℝ) / S) := by
          simpa [bi] using hd
        linarith [hmul, hd']
      have heB1_le : (n : ℝ) * (1 + Real.log (4 * ((b : ℝ) - 1) / (((n : ℝ) - (b : ℝ) - 1) + 1)) +
          qDotMuReal c0 c1 c2 c3 b + ((s : ℝ) / 100) / 24) -
          ((j : ℝ) + 1) * (4 * ((b : ℝ) - 1)) / 24 ≤ (eB1 : ℝ) / S := by
        have hd := hdiv24 (j + 1) (4 * (bi - 1))
        have hsum : 1 + Real.log (4 * ((b : ℝ) - 1) / (((n : ℝ) - (b : ℝ) - 1) + 1)) + qDotMuReal c0 c1 c2 c3 b ≤
            ((S + logHiCert (4 * (bi - 1)) (ki + 1) + qB : Int) : ℝ) / S := by
          push_cast; rw [add_div, add_div, div_self S_pos_real.ne']; linarith
        have hmul := mul_le_mul_of_nonneg_left hsum hn_nn
        have hrhs : (eB1 : ℝ) / S =
            (n : ℝ) * (((S + logHiCert (4 * (bi - 1)) (ki + 1) + qB : Int) : ℝ) / S) +
              (ds : ℝ) / S - ((((j + 1) * (4 * (bi - 1)) * S / 24 : Int) : ℝ) / S) := by
          dsimp only [eB1, ni]; push_cast; field_simp [S_pos_real.ne']
        rw [hrhs, mul_add (n : ℝ) _ (((s : ℝ) / 100) / 24)]
        have hd' : -(((j : ℝ) + 1) * (4 * ((b : ℝ) - 1)) / 24) ≤
            -((((j + 1) * (4 * (bi - 1)) * S / 24 : Int) : ℝ) / S) := by
          simpa [bi] using hd
        linarith [hmul, hds_le, hd']
      have hvA0 := (expHiNonpos_sound hA0).2
      have hvA1 := (expHiNonpos_sound hA1).2
      have hvB0 := (expHiNonpos_sound hB0).2
      have hvB1 := (expHiNonpos_sound hB1).2
      have hceilA := div_le_div_of_nonneg_right
        (le_int_ediv_ceil (a := (4 * bi) * (vA0 + vA1)) (b := 48) (by norm_num)) S_pos_real.le
      have hceilB := div_le_div_of_nonneg_right
        (le_int_ediv_ceil (a := (4 * (bi - 1)) * (vB0 + vB1)) (b := 48) (by norm_num)) S_pos_real.le
      have h47A : 4 * bi * (vA0 + vA1) + 48 - 1 = 4 * bi * (vA0 + vA1) + 47 := by omega
      have h47B : 4 * (bi - 1) * (vB0 + vB1) + 48 - 1 = 4 * (bi - 1) * (vB0 + vB1) + 47 := by omega
      rw [h47A] at hceilA; rw [h47B] at hceilB
      have htA_le : (4 * (b : ℝ) / 48) *
          (Real.exp ((n : ℝ) * (1 + Real.log (4 * (b : ℝ) / ((n : ℝ) - (b : ℝ) - 1)) +
              qDotMuReal c0 c1 c2 c3 (b + 1)) - (j : ℝ) * (4 * (b : ℝ)) / 24) +
           Real.exp ((n : ℝ) * (1 + Real.log (4 * (b : ℝ) / ((n : ℝ) - (b : ℝ) - 1)) +
              qDotMuReal c0 c1 c2 c3 (b + 1) + ((s : ℝ) / 100) / 24) -
              ((j : ℝ) + 1) * (4 * (b : ℝ)) / 24)) ≤
          (((4 * bi * (vA0 + vA1) + 47) / 48 : Int) : ℝ) / S := by
        have h1 : Real.exp _ + Real.exp _ ≤ (vA0 : ℝ) / S + (vA1 : ℝ) / S :=
          add_le_add ((Real.exp_le_exp.mpr heA0_le).trans hvA0) ((Real.exp_le_exp.mpr heA1_le).trans hvA1)
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * (b : ℝ) / 48)
        refine h2.trans (le_trans ?_ hceilA)
        dsimp only [bi]; push_cast; ring_nf; exact le_rfl
      have htB_le : (4 * ((b : ℝ) - 1) / 48) *
          (Real.exp ((n : ℝ) * (1 + Real.log (4 * ((b : ℝ) - 1) / (((n : ℝ) - (b : ℝ) - 1) + 1)) +
              qDotMuReal c0 c1 c2 c3 b) - (j : ℝ) * (4 * ((b : ℝ) - 1)) / 24) +
           Real.exp ((n : ℝ) * (1 + Real.log (4 * ((b : ℝ) - 1) / (((n : ℝ) - (b : ℝ) - 1) + 1)) +
              qDotMuReal c0 c1 c2 c3 b + ((s : ℝ) / 100) / 24) -
              ((j : ℝ) + 1) * (4 * ((b : ℝ) - 1)) / 24)) ≤
          (((4 * (bi - 1) * (vB0 + vB1) + 47) / 48 : Int) : ℝ) / S := by
        have h1 : Real.exp _ + Real.exp _ ≤ (vB0 : ℝ) / S + (vB1 : ℝ) / S :=
          add_le_add ((Real.exp_le_exp.mpr heB0_le).trans hvB0) ((Real.exp_le_exp.mpr heB1_le).trans hvB1)
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 4 * ((b : ℝ) - 1) / 48)
        refine h2.trans (le_trans ?_ hceilB)
        dsimp only [bi]; push_cast; ring_nf; exact le_rfl
      have hr_le := ih r hR
      rw [← htot]
      unfold lhsPieceReal
      dsimp only
      push_cast
      rw [add_div, add_div]
      linarith
  unfold lhsEnHiVal at hl
  dsimp only at hl
  set xBn : Int := 49 * bi * bi
  set xBd : Int := 12 * bi + 9
  set xmBn : Int := 37 * bi * bi - 9 * bi
  set logxB := logHiCert xmBn (xBd * (ki + 1))
  set v1 : Int := (bi * (bi - 1) * xBd * xBd * S) / (2 * xmBn * xmBn)
  set v2 : Int := (bi * (bi - 1) * (bi - 2) * xBd * xBd * xBd * S) / (3 * xmBn * xmBn * xmBn)
  set eB2 : Int := ni * (S + logxB - v1 - v2) - (xBn * S) / xBd
  set lenN : Int := bi * bi + 12 * bi + 36
  cases htot : lhsPieceSum bi ni (4 * bi) (4 * (bi - 1))
      (logHiCert (4 * bi) ki) (logHiCert (4 * (bi - 1)) (ki + 1)) cubicPieces with
  | none => rw [htot] at hl; simp at hl
  | some tot =>
  rw [htot] at hl
  cases hvB2 : expHiNonpos eB2 with
  | none => rw [hvB2] at hl; simp at hl
  | some vB2 =>
  rw [hvB2] at hl
  simp only [Option.some.injEq] at hl
  have h1 := hpiece_loop cubicPieces tot htot
  have hxBd_pos : (0 : Int) < xBd := by dsimp only [xBd, bi]; omega
  have hxmBn_pos : (0 : Int) < xmBn := by dsimp only [xmBn, bi]; nlinarith
  set a := 7 * (b : ℝ) / 3
  set c := (b : ℝ) - 1
  set xB := a ^ 2 / (a - c)
  have hxB_eq : xB = (xBn : ℝ) / (xBd : ℝ) := by
    dsimp only [xB, a, c, xBn, xBd, bi]; push_cast
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring
  have hxmB_eq : xB - (b : ℝ) = (xmBn : ℝ) / (xBd : ℝ) := by
    rw [hxB_eq]; dsimp only [xBn, xBd, xmBn, bi]; push_cast
    field_simp [(show (12 * (b : ℝ) + 9) ≠ 0 by linarith)]; ring
  have hlen_eq : xB - 4 * ((b : ℝ) - 1) = (lenN : ℝ) / (xBd : ℝ) := by
    rw [hxB_eq]; dsimp only [xBn, xBd, lenN, bi]; push_cast
    field_simp [(show (12 * (b : ℝ) + 9) ≠ 0 by linarith)]; ring
  have hlogxB_le : Real.log ((xB - (b : ℝ)) / (((n - b - 1 : ℕ) : ℝ) + 1)) ≤ (logxB : ℝ) / S := by
    have h := logHiCert_sound hxmBn_pos (mul_pos hxBd_pos hki1_pos)
    have hkn : ((n - b - 1 : ℕ) : ℝ) = (ki : ℝ) := by
      dsimp only [ki]
      have : b + 1 ≤ n := by omega
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have heq : (xmBn : ℝ) / ((xBd * (ki + 1) : Int) : ℝ) =
        (xB - (b : ℝ)) / (((n - b - 1 : ℕ) : ℝ) + 1) := by
      rw [hxmB_eq, hkn]; push_cast; rw [div_div]
    rwa [heq] at h
  have hv1_le : (v1 : ℝ) / S ≤ (b : ℝ) * ((b : ℝ) - 1) / (2 * (xB - (b : ℝ)) ^ 2) := by
    have h := div_le_div_of_nonneg_right
      (int_ediv_le (a := bi * (bi - 1) * xBd * xBd * S) (b := 2 * xmBn * xmBn) (by positivity))
      S_pos_real.le
    refine h.trans_eq ?_
    rw [hxmB_eq]; dsimp only [bi]; push_cast
    have hne1 : (xmBn : ℝ) ≠ 0 := by exact_mod_cast hxmBn_pos.ne'
    have hne2 : (xBd : ℝ) ≠ 0 := by exact_mod_cast hxBd_pos.ne'
    field_simp [hne1, hne2, S_pos_real.ne']
  have hv2_le : (v2 : ℝ) / S ≤ (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) / (3 * (xB - (b : ℝ)) ^ 3) := by
    have h := div_le_div_of_nonneg_right
      (int_ediv_le (a := bi * (bi - 1) * (bi - 2) * xBd * xBd * xBd * S)
        (b := 3 * xmBn * xmBn * xmBn) (by positivity))
      S_pos_real.le
    refine h.trans_eq ?_
    rw [hxmB_eq]; dsimp only [bi]; push_cast
    have hne1 : (xmBn : ℝ) ≠ 0 := by exact_mod_cast hxmBn_pos.ne'
    have hne2 : (xBd : ℝ) ≠ 0 := by exact_mod_cast hxBd_pos.ne'
    field_simp [hne1, hne2, S_pos_real.ne']
  have hxB_div : -xB ≤ -(((xBn * S / xBd : Int) : ℝ) / S) := by
    have h := div_le_div_of_nonneg_right (int_ediv_le (a := xBn * S) hxBd_pos) S_pos_real.le
    rw [hxB_eq]; push_cast at h
    have hrew : (xBn : ℝ) * (S : ℝ) / (xBd : ℝ) / (S : ℝ) = (xBn : ℝ) / (xBd : ℝ) := by
      field_simp [S_pos_real.ne']
    linarith
  have heB2_le : (n : ℝ) + phiB b n (n - b - 1) xB ≤ (eB2 : ℝ) / S := by
    unfold phiB
    have hbr : 1 + Real.log ((xB - (b : ℝ)) / (((n - b - 1 : ℕ) : ℝ) + 1)) -
        (b : ℝ) * ((b : ℝ) - 1) / (2 * (xB - (b : ℝ)) ^ 2) -
        (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) / (3 * (xB - (b : ℝ)) ^ 3) ≤
        ((S + logxB - v1 - v2 : Int) : ℝ) / S := by
      have hrhs : ((S + logxB - v1 - v2 : Int) : ℝ) / S =
          1 + (logxB : ℝ) / S - (v1 : ℝ) / S - (v2 : ℝ) / S := by
        push_cast; field_simp [S_pos_real.ne']
      rw [hrhs]; linarith
    have hmul := mul_le_mul_of_nonneg_left hbr (by positivity : (0 : ℝ) ≤ (n : ℝ))
    have hlhs : (n : ℝ) + (-xB + (n : ℝ) * (Real.log ((xB - (b : ℝ)) / (((n - b - 1 : ℕ) : ℝ) + 1)) -
        (b : ℝ) * ((b : ℝ) - 1) / (2 * (xB - (b : ℝ)) ^ 2) -
        (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) / (3 * (xB - (b : ℝ)) ^ 3))) =
        (n : ℝ) * (1 + Real.log ((xB - (b : ℝ)) / (((n - b - 1 : ℕ) : ℝ) + 1)) -
        (b : ℝ) * ((b : ℝ) - 1) / (2 * (xB - (b : ℝ)) ^ 2) -
        (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) / (3 * (xB - (b : ℝ)) ^ 3)) - xB := by ring
    have hrhs : (eB2 : ℝ) / S =
        (n : ℝ) * (((S + logxB - v1 - v2 : Int) : ℝ) / S) - (((xBn * S / xBd : Int) : ℝ) / S) := by
      dsimp only [eB2, ni]; push_cast; field_simp [S_pos_real.ne']
    rw [hlhs, hrhs]
    linarith [hmul, hxB_div]
  have hmid_le : (xB - 4 * ((b : ℝ) - 1)) * Real.exp ((n : ℝ) + phiB b n (n - b - 1) xB) ≤
      (((lenN * vB2 + xBd - 1) / xBd : Int) : ℝ) / S := by
    have he := (Real.exp_le_exp.mpr heB2_le).trans (expHiNonpos_sound hvB2).2
    have hceil := div_le_div_of_nonneg_right
      (le_int_ediv_ceil (a := lenN * vB2) hxBd_pos) S_pos_real.le
    rw [hlen_eq]
    have hlen_nn : (0 : ℝ) ≤ (lenN : ℝ) / (xBd : ℝ) := by
      dsimp only [lenN, xBd, bi]; positivity
    have hmul := mul_le_mul_of_nonneg_left he hlen_nn
    refine hmul.trans (le_trans ?_ hceil)
    push_cast; ring_nf; exact le_rfl
  rw [← hl]
  unfold lhsTotalReal
  push_cast; rw [add_div]
  linarith

private lemma discrete_term_mono {r n₀ n : ℕ} (hr : 2 ≤ r) (hn₀ : r + 1 ≤ n₀) (hle : n₀ ≤ n)
    {K : ℝ} (hK0 : 0 < K) (hK : K ≤ (n₀ : ℝ) - (r : ℝ)) :
    Real.sqrt (n : ℝ) * Real.exp ((n : ℝ) * (1 + Real.log (K / ((n : ℝ) - (r : ℝ))))) ≤
      Real.sqrt (n₀ : ℝ) * Real.exp ((n₀ : ℝ) * (1 + Real.log (K / ((n₀ : ℝ) - (r : ℝ))))) := by
  have hstep : ∀ m : ℕ, n₀ ≤ m →
      Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.exp (((m + 1 : ℕ) : ℝ) * (1 + Real.log (K / (((m + 1 : ℕ) : ℝ) - (r : ℝ))))) ≤
        Real.sqrt (m : ℝ) * Real.exp ((m : ℝ) * (1 + Real.log (K / ((m : ℝ) - (r : ℝ))))) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have hm0 : 0 < m := by omega
      exact_mod_cast hm0
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hmr_pos : (0 : ℝ) < (m : ℝ) - (r : ℝ) := by
      have : (r : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (hn₀.trans hm)
      linarith
    have hm1r_pos : (0 : ℝ) < (m : ℝ) + 1 - (r : ℝ) := by linarith
    have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hKm : K ≤ (m : ℝ) - (r : ℝ) := by
      have : (n₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hlog1 : Real.log (((m : ℝ) + 1) / (m : ℝ)) ≤ 1 / (m : ℝ) := by
      have := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
      have hrew : ((m : ℝ) + 1) / (m : ℝ) - 1 = 1 / (m : ℝ) := by field_simp [hm_pos.ne']; ring
      linarith
    have hlog2 : Real.log (K / ((m : ℝ) + 1 - (r : ℝ))) ≤ Real.log (((m : ℝ) - (r : ℝ)) / ((m : ℝ) + 1 - (r : ℝ))) :=
      Real.log_le_log (div_pos hK0 hm1r_pos) (div_le_div_of_nonneg_right hKm hm1r_pos.le)
    have hlog3 : Real.log (((m : ℝ) - (r : ℝ)) / ((m : ℝ) + 1 - (r : ℝ))) ≤ -(1 / ((m : ℝ) + 1 - (r : ℝ))) := by
      have := Real.log_le_sub_one_of_pos (div_pos hmr_pos hm1r_pos)
      have hrew : ((m : ℝ) - (r : ℝ)) / ((m : ℝ) + 1 - (r : ℝ)) - 1 = -(1 / ((m : ℝ) + 1 - (r : ℝ))) := by
        field_simp [hm1r_pos.ne']; ring
      linarith
    have hdiff_le : (1 / 2 : ℝ) * Real.log (((m : ℝ) + 1) / (m : ℝ)) +
        (((m : ℝ) + 1) * (1 + Real.log (K / ((m : ℝ) + 1 - (r : ℝ)))) -
          (m : ℝ) * (1 + Real.log (K / ((m : ℝ) - (r : ℝ))))) ≤ 0 := by
      have hlog_sub : Real.log (K / ((m : ℝ) + 1 - (r : ℝ))) - Real.log (K / ((m : ℝ) - (r : ℝ))) =
          Real.log (((m : ℝ) - (r : ℝ)) / ((m : ℝ) + 1 - (r : ℝ))) := by
        rw [Real.log_div hK0.ne' hm1r_pos.ne', Real.log_div hK0.ne' hmr_pos.ne',
          Real.log_div hmr_pos.ne' hm1r_pos.ne']; ring
      have hexp_diff : ((m : ℝ) + 1) * (1 + Real.log (K / ((m : ℝ) + 1 - (r : ℝ)))) -
          (m : ℝ) * (1 + Real.log (K / ((m : ℝ) - (r : ℝ)))) =
          1 + Real.log (K / ((m : ℝ) + 1 - (r : ℝ))) +
            (m : ℝ) * Real.log (((m : ℝ) - (r : ℝ)) / ((m : ℝ) + 1 - (r : ℝ))) := by
        rw [← hlog_sub]; ring
      rw [hexp_diff]
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := hm_pos.le
      have h3m := mul_le_mul_of_nonneg_left hlog3 hm_nn
      have hrat : (1 / 2 : ℝ) * (1 / (m : ℝ)) + 1 - ((m : ℝ) + 1) / ((m : ℝ) + 1 - (r : ℝ)) ≤ 0 := by
        have heq : (1 / 2 : ℝ) * (1 / (m : ℝ)) + 1 - ((m : ℝ) + 1) / ((m : ℝ) + 1 - (r : ℝ)) =
            ((m : ℝ) + 1 - (r : ℝ) - 2 * (r : ℝ) * (m : ℝ)) / (2 * (m : ℝ) * ((m : ℝ) + 1 - (r : ℝ))) := by
          field_simp [hm_pos.ne', hm1r_pos.ne']; ring
        rw [heq]
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
      have hcomb : -(1 / ((m : ℝ) + 1 - (r : ℝ))) + (m : ℝ) * -(1 / ((m : ℝ) + 1 - (r : ℝ))) =
          -(((m : ℝ) + 1) / ((m : ℝ) + 1 - (r : ℝ))) := by ring
      linarith [hlog1, hlog2, hlog3, h3m, hrat, hcomb]
    have hsq_exp : ∀ x : ℝ, 0 < x → Real.sqrt x = Real.exp ((1 / 2 : ℝ) * Real.log x) := by
      intro x hx
      rw [mul_comm, Real.exp_mul, Real.exp_log hx, Real.sqrt_eq_rpow]
    rw [Nat.cast_add, Nat.cast_one, hsq_exp ((m : ℝ) + 1) hm1_pos, hsq_exp (m : ℝ) hm_pos,
      ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [Real.log_div hm1_pos.ne' hm_pos.ne'] at hdiff_le
    linarith
  induction n, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (hstep m hm).trans ih

private lemma lhsReal_sqrt_mono {b n₀ n : ℕ} (hb : 2 ≤ b) (h4₀ : 4 * b + 4 ≤ n₀) (hle : n₀ ≤ n)
    (hmono : lhsMonoCheck b n₀ = true) :
    Real.sqrt (n : ℝ) * lhsTotalReal b n ≤ Real.sqrt (n₀ : ℝ) * lhsTotalReal b n₀ := by
  have hb_r : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  set bi : Int := (b : Int)
  set k₀i : Int := (n₀ : Int) - (b : Int) - 1
  have hk₀_pos : 0 < k₀i := by dsimp only [k₀i]; omega
  have hk₀1_pos : 0 < k₀i + 1 := by omega
  have hMA_pos : (0 : Int) < 4 * bi := by dsimp only [bi]; omega
  have hMB_pos : (0 : Int) < 4 * (bi - 1) := by dsimp only [bi]; omega
  unfold lhsMonoCheck at hmono
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmono
  rcases hmono with ⟨hxm_le, hok_ps⟩
  have hlogA : Real.log (4 * (b : ℝ) / ((n₀ : ℝ) - (b : ℝ) - 1)) ≤ ((logHiCert (4 * bi) k₀i : Int) : ℝ) / S := by
    have h := logHiCert_sound hMA_pos hk₀_pos
    have heq : ((4 * bi : Int) : ℝ) / (k₀i : ℝ) = 4 * (b : ℝ) / ((n₀ : ℝ) - (b : ℝ) - 1) := by
      dsimp only [bi, k₀i]; push_cast; ring
    rwa [heq] at h
  have hlogB : Real.log (4 * ((b : ℝ) - 1) / (((n₀ : ℝ) - (b : ℝ) - 1) + 1)) ≤
      ((logHiCert (4 * (bi - 1)) (k₀i + 1) : Int) : ℝ) / S := by
    have h := logHiCert_sound hMB_pos hk₀1_pos
    have heq : ((4 * (bi - 1) : Int) : ℝ) / ((k₀i + 1 : Int) : ℝ) =
        4 * ((b : ℝ) - 1) / (((n₀ : ℝ) - (b : ℝ) - 1) + 1) := by
      dsimp only [bi, k₀i]; push_cast; ring
    rwa [heq] at h
  have hpiece_mono : ∀ (ps : List (Int × Int × Int × Int × Int × Int)),
      lhsMonoOk bi (logHiCert (4 * bi) k₀i) (logHiCert (4 * (bi - 1)) (k₀i + 1)) ps = true →
      Real.sqrt (n : ℝ) * lhsPieceReal b n ps ≤ Real.sqrt (n₀ : ℝ) * lhsPieceReal b n₀ ps := by
    intro ps
    induction ps with
    | nil => intro _; simp [lhsPieceReal]
    | cons p rest ih =>
      rcases p with ⟨j, s, c0, c1, c2, c3⟩
      intro hok
      unfold lhsMonoOk at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨hA_ok, hB_ok⟩, hrest_ok⟩
      set ds1 : Int := if 0 ≤ s then (s * S + 2399) / 2400 else 0
      have hds_nn : max (0 : ℝ) (((s : ℝ) / 100) / 24) ≤ (ds1 : ℝ) / S := by
        dsimp only [ds1]
        split_ifs with hs0
        · have hsr : 0 ≤ ((s : ℝ) / 100) / 24 := by
            have : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs0
            linarith
          rw [max_eq_right hsr]
          have h := le_int_ediv_ceil (a := s * S) (b := 2400) (by norm_num)
          have heq : s * S + 2400 - 1 = s * S + 2399 := by omega
          rw [heq] at h
          have hd := div_le_div_of_nonneg_right h S_pos_real.le
          push_cast at hd
          have hrew : (s : ℝ) * (S : ℝ) / 2400 / (S : ℝ) = ((s : ℝ) / 100) / 24 := by
            field_simp [S_pos_real.ne']; ring
          linarith
        · have hsr : ((s : ℝ) / 100) / 24 ≤ 0 := by
            have : (s : ℝ) ≤ 0 := by exact_mod_cast (by omega : s ≤ 0)
            linarith
          rw [max_eq_left hsr]; simp
      have hqA_le : qDotMuReal c0 c1 c2 c3 (b + 1) ≤ ((qDotMuHi c0 c1 c2 c3 (bi + 1) : Int) : ℝ) / S := by
        simpa [bi] using qDotMuHi_sound (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) (d := b + 1) (by omega)
      have hqB_le : qDotMuReal c0 c1 c2 c3 b ≤ ((qDotMuHi c0 c1 c2 c3 bi : Int) : ℝ) / S := qDotMuHi_sound hb
      have hterm_mono : ∀ (r : ℕ) (M_val Q_val C_shift : ℝ),
          2 ≤ r → r + 1 ≤ n₀ → 0 < M_val →
          Real.log (M_val / ((n₀ : ℝ) - (r : ℝ))) + Q_val ≤ 0 →
          Real.sqrt (n : ℝ) * Real.exp ((n : ℝ) * (1 + Real.log (M_val / ((n : ℝ) - (r : ℝ))) + Q_val) - C_shift) ≤
            Real.sqrt (n₀ : ℝ) * Real.exp ((n₀ : ℝ) * (1 + Real.log (M_val / ((n₀ : ℝ) - (r : ℝ))) + Q_val) - C_shift) := by
        intro r M_val Q_val C_shift hr2 hrn hM0 hle0
        set K := M_val * Real.exp Q_val
        have hK0 : 0 < K := mul_pos hM0 (Real.exp_pos _)
        have hnr0 : (0 : ℝ) < (n₀ : ℝ) - (r : ℝ) := by
          have : (r : ℝ) + 1 ≤ (n₀ : ℝ) := by exact_mod_cast hrn
          linarith
        have hnr : (0 : ℝ) < (n : ℝ) - (r : ℝ) := by
          have : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
          linarith
        have hK_le : K ≤ (n₀ : ℝ) - (r : ℝ) := by
          have h1 : Real.log (K / ((n₀ : ℝ) - (r : ℝ))) ≤ 0 := by
            rw [show K / ((n₀ : ℝ) - (r : ℝ)) = (M_val / ((n₀ : ℝ) - (r : ℝ))) * Real.exp Q_val by
                dsimp only [K]; ring,
              Real.log_mul (div_pos hM0 hnr0).ne' (Real.exp_pos _).ne', Real.log_exp]
            exact hle0
          have h2 := Real.exp_le_exp.mpr h1
          rw [Real.exp_log (div_pos hK0 hnr0), Real.exp_zero] at h2
          exact (div_le_one hnr0).mp h2
        have hdm := discrete_term_mono hr2 hrn hle hK0 hK_le
        have hrew : ∀ (m : ℕ), (0 : ℝ) < (m : ℝ) - (r : ℝ) →
            Real.exp ((m : ℝ) * (1 + Real.log (M_val / ((m : ℝ) - (r : ℝ))) + Q_val) - C_shift) =
              Real.exp ((m : ℝ) * (1 + Real.log (K / ((m : ℝ) - (r : ℝ))))) * Real.exp (-C_shift) := by
          intro m hmr
          rw [← Real.exp_add]; congr 1
          have : Real.log (K / ((m : ℝ) - (r : ℝ))) = Real.log (M_val / ((m : ℝ) - (r : ℝ))) + Q_val := by
            rw [show K / ((m : ℝ) - (r : ℝ)) = (M_val / ((m : ℝ) - (r : ℝ))) * Real.exp Q_val by
                dsimp only [K]; ring,
              Real.log_mul (div_pos hM0 hmr).ne' (Real.exp_pos _).ne', Real.log_exp]
          rw [this]; ring
        rw [hrew n hnr, hrew n₀ hnr0, ← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hdm (Real.exp_pos _).le
      have hA_cond : Real.log (4 * (b : ℝ) / ((n₀ : ℝ) - ((b + 1 : ℕ) : ℝ))) +
          qDotMuReal c0 c1 c2 c3 (b + 1) + max (0 : ℝ) (((s : ℝ) / 100) / 24) ≤ 0 := by
        have h1 : (((logHiCert (4 * bi) k₀i + qDotMuHi c0 c1 c2 c3 (bi + 1) + ds1 : Int) : ℝ) / S) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hA_ok) S_pos_real.le
        push_cast at h1 ⊢
        rw [add_div, add_div] at h1
        have hsub : (n₀ : ℝ) - ((b : ℝ) + 1) = (n₀ : ℝ) - (b : ℝ) - 1 := by ring
        rw [hsub]; linarith [hlogA, hqA_le, hds_nn, h1]
      have hB_cond : Real.log (4 * ((b : ℝ) - 1) / ((n₀ : ℝ) - (b : ℝ))) +
          qDotMuReal c0 c1 c2 c3 b + max (0 : ℝ) (((s : ℝ) / 100) / 24) ≤ 0 := by
        have h1 : (((logHiCert (4 * (bi - 1)) (k₀i + 1) + qDotMuHi c0 c1 c2 c3 bi + ds1 : Int) : ℝ) / S) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hB_ok) S_pos_real.le
        push_cast at h1 ⊢
        rw [add_div, add_div] at h1
        have hsub : ((n₀ : ℝ) - (b : ℝ) - 1) + 1 = (n₀ : ℝ) - (b : ℝ) := by ring
        rw [hsub] at hlogB; linarith [hlogB, hqB_le, hds_nn, h1]
      have hA0 := hterm_mono (b + 1) (4 * (b : ℝ)) (qDotMuReal c0 c1 c2 c3 (b + 1))
        ((j : ℝ) * (4 * (b : ℝ)) / 24) (by omega) (by omega) (by positivity)
        (by linarith [le_max_left (0 : ℝ) (((s : ℝ) / 100) / 24)])
      have hA1 := hterm_mono (b + 1) (4 * (b : ℝ)) (qDotMuReal c0 c1 c2 c3 (b + 1) + ((s : ℝ) / 100) / 24)
        (((j : ℝ) + 1) * (4 * (b : ℝ)) / 24) (by omega) (by omega) (by positivity)
        (by linarith [le_max_right (0 : ℝ) (((s : ℝ) / 100) / 24)])
      have hB0 := hterm_mono b (4 * ((b : ℝ) - 1)) (qDotMuReal c0 c1 c2 c3 b)
        ((j : ℝ) * (4 * ((b : ℝ) - 1)) / 24) hb (by omega) (by linarith)
        (by linarith [le_max_left (0 : ℝ) (((s : ℝ) / 100) / 24)])
      have hB1 := hterm_mono b (4 * ((b : ℝ) - 1)) (qDotMuReal c0 c1 c2 c3 b + ((s : ℝ) / 100) / 24)
        (((j : ℝ) + 1) * (4 * ((b : ℝ) - 1)) / 24) hb (by omega) (by linarith)
        (by linarith [le_max_right (0 : ℝ) (((s : ℝ) / 100) / 24)])
      have hrest := ih hrest_ok
      unfold lhsPieceReal
      dsimp only
      have hsub1 : ∀ m : ℕ, (m : ℝ) - ((b + 1 : ℕ) : ℝ) = (m : ℝ) - (b : ℝ) - 1 := fun m => by push_cast; ring
      have hsub2 : ∀ m : ℕ, ((m : ℝ) - (b : ℝ) - 1) + 1 = (m : ℝ) - (b : ℝ) := fun m => by ring
      rw [hsub1 n, hsub1 n₀] at hA0 hA1
      rw [hsub2 n, hsub2 n₀]
      have hA1' : Real.sqrt (n : ℝ) * Real.exp ((n : ℝ) * (1 + Real.log (4 * (b : ℝ) / ((n : ℝ) - (b : ℝ) - 1)) +
          qDotMuReal c0 c1 c2 c3 (b + 1) + ((s : ℝ) / 100) / 24) - ((j : ℝ) + 1) * (4 * (b : ℝ)) / 24) ≤
          Real.sqrt (n₀ : ℝ) * Real.exp ((n₀ : ℝ) * (1 + Real.log (4 * (b : ℝ) / ((n₀ : ℝ) - (b : ℝ) - 1)) +
          qDotMuReal c0 c1 c2 c3 (b + 1) + ((s : ℝ) / 100) / 24) - ((j : ℝ) + 1) * (4 * (b : ℝ)) / 24) := by
        convert hA1 using 3 <;> ring
      have hB1' : Real.sqrt (n : ℝ) * Real.exp ((n : ℝ) * (1 + Real.log (4 * ((b : ℝ) - 1) / ((n : ℝ) - (b : ℝ))) +
          qDotMuReal c0 c1 c2 c3 b + ((s : ℝ) / 100) / 24) - ((j : ℝ) + 1) * (4 * ((b : ℝ) - 1)) / 24) ≤
          Real.sqrt (n₀ : ℝ) * Real.exp ((n₀ : ℝ) * (1 + Real.log (4 * ((b : ℝ) - 1) / ((n₀ : ℝ) - (b : ℝ))) +
          qDotMuReal c0 c1 c2 c3 b + ((s : ℝ) / 100) / 24) - ((j : ℝ) + 1) * (4 * ((b : ℝ) - 1)) / 24) := by
        convert hB1 using 3 <;> ring
      have hA_sum : Real.sqrt (n : ℝ) * ((4 * (b : ℝ) / 48) *
          (Real.exp ((n : ℝ) * (1 + Real.log (4 * (b : ℝ) / ((n : ℝ) - (b : ℝ) - 1)) +
              qDotMuReal c0 c1 c2 c3 (b + 1)) - (j : ℝ) * (4 * (b : ℝ)) / 24) +
           Real.exp ((n : ℝ) * (1 + Real.log (4 * (b : ℝ) / ((n : ℝ) - (b : ℝ) - 1)) +
              qDotMuReal c0 c1 c2 c3 (b + 1) + ((s : ℝ) / 100) / 24) -
              ((j : ℝ) + 1) * (4 * (b : ℝ)) / 24))) ≤
          Real.sqrt (n₀ : ℝ) * ((4 * (b : ℝ) / 48) *
          (Real.exp ((n₀ : ℝ) * (1 + Real.log (4 * (b : ℝ) / ((n₀ : ℝ) - (b : ℝ) - 1)) +
              qDotMuReal c0 c1 c2 c3 (b + 1)) - (j : ℝ) * (4 * (b : ℝ)) / 24) +
           Real.exp ((n₀ : ℝ) * (1 + Real.log (4 * (b : ℝ) / ((n₀ : ℝ) - (b : ℝ) - 1)) +
              qDotMuReal c0 c1 c2 c3 (b + 1) + ((s : ℝ) / 100) / 24) -
              ((j : ℝ) + 1) * (4 * (b : ℝ)) / 24))) := by
        have h2 := mul_le_mul_of_nonneg_left (add_le_add hA0 hA1') (by positivity : (0 : ℝ) ≤ 4 * (b : ℝ) / 48)
        refine (le_of_eq ?_).trans (h2.trans_eq ?_) <;> ring
      have hB_sum : Real.sqrt (n : ℝ) * ((4 * ((b : ℝ) - 1) / 48) *
          (Real.exp ((n : ℝ) * (1 + Real.log (4 * ((b : ℝ) - 1) / ((n : ℝ) - (b : ℝ))) +
              qDotMuReal c0 c1 c2 c3 b) - (j : ℝ) * (4 * ((b : ℝ) - 1)) / 24) +
           Real.exp ((n : ℝ) * (1 + Real.log (4 * ((b : ℝ) - 1) / ((n : ℝ) - (b : ℝ))) +
              qDotMuReal c0 c1 c2 c3 b + ((s : ℝ) / 100) / 24) -
              ((j : ℝ) + 1) * (4 * ((b : ℝ) - 1)) / 24))) ≤
          Real.sqrt (n₀ : ℝ) * ((4 * ((b : ℝ) - 1) / 48) *
          (Real.exp ((n₀ : ℝ) * (1 + Real.log (4 * ((b : ℝ) - 1) / ((n₀ : ℝ) - (b : ℝ))) +
              qDotMuReal c0 c1 c2 c3 b) - (j : ℝ) * (4 * ((b : ℝ) - 1)) / 24) +
           Real.exp ((n₀ : ℝ) * (1 + Real.log (4 * ((b : ℝ) - 1) / ((n₀ : ℝ) - (b : ℝ))) +
              qDotMuReal c0 c1 c2 c3 b + ((s : ℝ) / 100) / 24) -
              ((j : ℝ) + 1) * (4 * ((b : ℝ) - 1)) / 24))) := by
        have h2 := mul_le_mul_of_nonneg_left (add_le_add hB0 hB1') (by linarith : (0 : ℝ) ≤ 4 * ((b : ℝ) - 1) / 48)
        refine (le_of_eq ?_).trans (h2.trans_eq ?_) <;> ring
      rw [mul_add, mul_add, mul_add, mul_add]
      linarith [hA_sum, hB_sum, hrest]
  have hps := hpiece_mono cubicPieces hok_ps
  set a := 7 * (b : ℝ) / 3
  set c := (b : ℝ) - 1
  set xB := a ^ 2 / (a - c)
  have hxB_eq : xB = 49 * (b : ℝ) ^ 2 / (12 * (b : ℝ) + 9) := by
    dsimp only [xB, a, c]; rw [div_eq_div_iff (by linarith) (by linarith)]; ring
  have hxmB_eq : xB - (b : ℝ) = (37 * (b : ℝ) ^ 2 - 9 * (b : ℝ)) / (12 * (b : ℝ) + 9) := by
    rw [hxB_eq]; field_simp [(show 12 * (b : ℝ) + 9 ≠ 0 by linarith)]; ring
  have hyB_pos : 0 < xB - (b : ℝ) := by
    rw [hxmB_eq]; exact div_pos (by nlinarith) (by linarith)
  have hQ_neg : -((b : ℝ) * ((b : ℝ) - 1) / (2 * (xB - (b : ℝ)) ^ 2)) -
      (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) / (3 * (xB - (b : ℝ)) ^ 3) ≤ 0 := by
    have h1 : 0 ≤ (b : ℝ) * ((b : ℝ) - 1) / (2 * (xB - (b : ℝ)) ^ 2) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    have h2 : 0 ≤ (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) / (3 * (xB - (b : ℝ)) ^ 3) :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by positivity)
    linarith
  set KB : ℝ := (xB - (b : ℝ)) * Real.exp (-((b : ℝ) * ((b : ℝ) - 1) / (2 * (xB - (b : ℝ)) ^ 2)) -
      (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) / (3 * (xB - (b : ℝ)) ^ 3))
  have hKB_pos : 0 < KB := mul_pos hyB_pos (Real.exp_pos _)
  have hKB_le : KB ≤ (n₀ : ℝ) - (b : ℝ) := by
    have hxm_r : (37 * (b : ℝ) ^ 2 - 9 * (b : ℝ)) ≤ (12 * (b : ℝ) + 9) * ((n₀ : ℝ) - (b : ℝ)) := by
      change 37 * bi * bi - 9 * bi ≤ (12 * bi + 9) * (k₀i + 1) at hxm_le
      have h1 : (37 * bi * bi - 9 * bi : ℝ) ≤ ((12 * bi + 9) * (k₀i + 1) : ℝ) := by exact_mod_cast hxm_le
      dsimp only [bi, k₀i] at h1; push_cast at h1; linarith
    have hy_le : xB - (b : ℝ) ≤ (n₀ : ℝ) - (b : ℝ) := by
      rw [hxmB_eq, div_le_iff₀ (by linarith)]; linarith
    have he_le : Real.exp (-((b : ℝ) * ((b : ℝ) - 1) / (2 * (xB - (b : ℝ)) ^ 2)) -
        (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) / (3 * (xB - (b : ℝ)) ^ 3)) ≤ 1 :=
      (Real.exp_le_exp.mpr hQ_neg).trans_eq Real.exp_zero
    calc KB ≤ (xB - (b : ℝ)) * 1 := mul_le_mul_of_nonneg_left he_le hyB_pos.le
      _ ≤ (n₀ : ℝ) - (b : ℝ) := by linarith
  have hdmB := discrete_term_mono hb (by omega : b + 1 ≤ n₀) hle hKB_pos hKB_le
  have hrewB : ∀ (m : ℕ), b + 1 ≤ m →
      Real.exp ((m : ℝ) + phiB b m (m - b - 1) xB) =
        Real.exp ((m : ℝ) * (1 + Real.log (KB / ((m : ℝ) - (b : ℝ))))) * Real.exp (-xB) := by
    intro m hm
    unfold phiB
    rw [← Real.exp_add]; congr 1
    have hkn : ((m - b - 1 : ℕ) : ℝ) + 1 = (m : ℝ) - (b : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have hmr_pos : (0 : ℝ) < (m : ℝ) - (b : ℝ) := by
      have : (b : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    rw [hkn]
    have hlogK : Real.log (KB / ((m : ℝ) - (b : ℝ))) =
        Real.log ((xB - (b : ℝ)) / ((m : ℝ) - (b : ℝ))) -
          (b : ℝ) * ((b : ℝ) - 1) / (2 * (xB - (b : ℝ)) ^ 2) -
          (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) / (3 * (xB - (b : ℝ)) ^ 3) := by
      rw [show KB / ((m : ℝ) - (b : ℝ)) = ((xB - (b : ℝ)) / ((m : ℝ) - (b : ℝ))) * Real.exp _ by
          dsimp only [KB]; ring,
        Real.log_mul (div_pos hyB_pos hmr_pos).ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    rw [hlogK]; ring
  have hmid_mono : Real.sqrt (n : ℝ) * ((xB - 4 * ((b : ℝ) - 1)) * Real.exp ((n : ℝ) + phiB b n (n - b - 1) xB)) ≤
      Real.sqrt (n₀ : ℝ) * ((xB - 4 * ((b : ℝ) - 1)) * Real.exp ((n₀ : ℝ) + phiB b n₀ (n₀ - b - 1) xB)) := by
    have hlen_nn : 0 ≤ xB - 4 * ((b : ℝ) - 1) := by
      rw [hxB_eq]; rw [sub_nonneg, le_div_iff₀ (by linarith)]; nlinarith
    rw [hrewB n (by omega), hrewB n₀ (by omega)]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdmB hlen_nn) (Real.exp_pos (-xB)).le
    refine (le_of_eq ?_).trans (hmul.trans_eq ?_) <;> ring
  unfold lhsTotalReal
  dsimp only
  rw [mul_add, mul_add]
  linarith [hps, hmid_mono]

private lemma rhsGVal_sound {b n k : ℕ} (_hn : n = k + b + 1) (hb : 2 ≤ b)
    {sp : Int} (hsp : 24 * ((b : Int) - 1) ≤ sp) :
    ((rhsGVal b n k sp : Int) : ℝ) / S ≤ (n : ℝ) + betheExp b n k ((sp : ℝ) / 12) := by
  unfold rhsGVal betheExp
  have hb_r : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hsp24 : 24 ≤ sp := by omega
  have hsp_pos : 0 < sp := by omega
  have hsp12_pos : 0 < sp - 12 := by omega
  have hk1_pos : (0 : Int) < 12 * ((k : Int) + 1) := by omega
  have hs_pos : (0 : ℝ) < (sp : ℝ) / 12 := by
    have h1 : (0 : ℝ) < (sp : ℝ) := by exact_mod_cast hsp_pos
    linarith
  have hs1_pos : (0 : ℝ) < (sp : ℝ) / 12 - 1 := by
    have h1 : (12 : ℝ) < (sp : ℝ) := by exact_mod_cast (by omega : 12 < sp)
    linarith
  have hk1_r : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  set sb : Int := sp + 12 * ((b : Int) - 1)
  have hquad : (((sp : ℝ) / 12 + (b : ℝ) - 1) ^ 2 / ((sp : ℝ) / 12)) ≤
      (((sb * sb * S + 12 * sp - 1) / (12 * sp) : Int) : ℝ) / S := by
    have h := div_le_div_of_nonneg_right
      (le_int_ediv_ceil (a := sb * sb * S) (b := 12 * sp) (by omega)) S_pos_real.le
    refine le_trans (le_of_eq ?_) h
    dsimp only [sb]; push_cast
    have hsp_ne : (sp : ℝ) ≠ 0 := by exact_mod_cast hsp_pos.ne'
    field_simp [hsp_ne, S_pos_real.ne']; ring
  have hl1 : ((logLoCert (sp - 12) (12 * ((k : Int) + 1)) : Int) : ℝ) / S ≤
      Real.log (((sp : ℝ) / 12 - 1) / ((k : ℝ) + 1)) := by
    have h := logLoCert_sound hsp12_pos hk1_pos
    have heq : ((sp - 12 : Int) : ℝ) / ((12 * ((k : Int) + 1) : Int) : ℝ) =
        ((sp : ℝ) / 12 - 1) / ((k : ℝ) + 1) := by push_cast; field_simp [hk1_r.ne']
    rwa [heq] at h
  have hl2 : ((logLoCert sp (sp - 12) : Int) : ℝ) / S ≤
      Real.log (((sp : ℝ) / 12) / ((sp : ℝ) / 12 - 1)) := by
    have h := logLoCert_sound hsp_pos hsp12_pos
    have heq : (sp : ℝ) / ((sp - 12 : Int) : ℝ) = ((sp : ℝ) / 12) / ((sp : ℝ) / 12 - 1) := by
      push_cast; field_simp [hs1_pos.ne']
    rwa [heq] at h
  have hlog_eq : ((b : ℝ) - 1) * Real.log ((sp : ℝ) / 12) -
      ((b : ℝ) - 2) * Real.log ((sp : ℝ) / 12 - 1) - Real.log ((k : ℝ) + 1) =
      Real.log (((sp : ℝ) / 12 - 1) / ((k : ℝ) + 1)) +
        ((b : ℝ) - 1) * Real.log (((sp : ℝ) / 12) / ((sp : ℝ) / 12 - 1)) := by
    rw [Real.log_div hs1_pos.ne' hk1_r.ne', Real.log_div hs_pos.ne' hs1_pos.ne']; ring
  have hbr : ((logLoCert (sp - 12) (12 * ((k : Int) + 1)) +
      ((b : Int) - 1) * logLoCert sp (sp - 12) : Int) : ℝ) / S ≤
      ((b : ℝ) - 1) * Real.log ((sp : ℝ) / 12) -
        ((b : ℝ) - 2) * Real.log ((sp : ℝ) / 12 - 1) - Real.log ((k : ℝ) + 1) := by
    rw [hlog_eq]
    push_cast; rw [add_div, mul_div_assoc]
    have hmul := mul_le_mul_of_nonneg_left hl2 (by linarith : (0 : ℝ) ≤ (b : ℝ) - 1)
    linarith
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hmul_n := mul_le_mul_of_nonneg_left hbr hn_nn
  have h_rew : (((((n : Int) * S - (sb * sb * S + 12 * sp - 1) / (12 * sp) +
      (n : Int) * (logLoCert (sp - 12) (12 * ((k : Int) + 1)) +
        ((b : Int) - 1) * logLoCert sp (sp - 12))) : Int) : ℝ) / S) =
      (n : ℝ) - (((sb * sb * S + 12 * sp - 1) / (12 * sp) : Int) : ℝ) / S +
        (n : ℝ) * (((logLoCert (sp - 12) (12 * ((k : Int) + 1)) +
          ((b : Int) - 1) * logLoCert sp (sp - 12) : Int) : ℝ) / S) := by
    push_cast; field_simp [S_pos_real.ne']
  dsimp only
  rw [h_rew, neg_div]
  linarith

private lemma rhsEnLo10_sound {n k b : ℕ} (hn : n = k + b + 1) (hb : 2 ≤ b)
    (h4 : 4 * b + 4 ≤ n) {B : Matrix (Fin n) (Fin n) ℕ} (hB : B ∈ regular n (k + 1)) :
    let wB := fun x : ℝ =>
      ∑ σ : Equiv.Perm (Fin n), ∑ S : Finset (Fin n),
      ((∏ i ∈ S, ((B (σ i) i : ℝ) - 1)) / (n - S.card).factorial / ((k + 1 : ℕ) : ℝ) ^ n) *
        (Real.exp (-x) * x ^ (n - S.card))
    let a := 7 * (b : ℝ) / 3
    let c := (b : ℝ) - 1
    ((rhsEnLo10 b n : Int) : ℝ) / S ≤
      (((alphaRat b).1 : ℝ) / (((alphaRat b).2 : ℝ) * (n : ℝ))) * Real.exp (n : ℝ) *
        (∫ x in Set.Ioi (a ^ 2 / (a - c)), wB x) := by
  intro wB a c
  have hb_r : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hk_eq : (n : Int) - (b : Int) - 1 = (k : Int) := by omega
  set sFloor : Int := max (16 * (b : Int) + 12) (24 * ((b : Int) - 1))
  have hsFloor_24 : 24 * ((b : Int) - 1) ≤ sFloor := le_max_right _ _
  have hsFloor_16 : 16 * (b : Int) + 12 ≤ sFloor := le_max_left _ _
  have hconc := betheExp_concaveOn (n := n) (k := k) hb
  have hcont_g : ∀ u v : ℝ, 2 * ((b : ℝ) - 1) ≤ u → u ≤ v →
      ContinuousOn (betheExp b n k) (Set.Icc u v) := by
    intro u v hu _ s hs
    have hs_pos : 0 < s := by linarith [hs.1]
    have hs1_pos : 0 < s - 1 := by linarith [hs.1]
    have hc1 : ContinuousAt (fun x : ℝ => -(x + (b : ℝ) - 1) ^ 2 / x) s := by fun_prop (disch := positivity)
    have hc2 : ContinuousAt (fun x : ℝ => ((b : ℝ) - 1) * Real.log x -
        ((b : ℝ) - 2) * Real.log (x - 1) - Real.log ((k : ℝ) + 1)) s :=
      ContinuousAt.sub (ContinuousAt.sub (continuousAt_const.mul (Real.continuousAt_log hs_pos.ne'))
        (continuousAt_const.mul (ContinuousAt.log (continuousAt_id.sub continuousAt_const) hs1_pos.ne')))
        continuousAt_const
    exact (hc1.add (continuousAt_const.mul hc2)).continuousWithinAt
  have hcont_int : ∀ u v : ℝ, 2 * ((b : ℝ) - 1) ≤ u → u ≤ v →
      ContinuousOn (fun s => Real.exp (betheExp b n k s) * (1 - ((b : ℝ) - 1) ^ 2 / s ^ 2)) (Set.Icc u v) := by
    intro u v hu huv
    refine (Real.continuous_exp.comp_continuousOn (hcont_g u v hu huv)).mul ?_
    intro s hs
    have hs_pos : 0 < s := by linarith [hs.1]
    exact (ContinuousAt.sub continuousAt_const
      (ContinuousAt.div continuousAt_const (continuousAt_id.pow 2) (pow_ne_zero 2 hs_pos.ne'))).continuousWithinAt
  have hchord : ∀ u v : Int, sFloor ≤ u → u ≤ v →
      let gu := rhsGVal b n k u
      let gv := rhsGVal b n k v
      let term :=
        if v ≤ u then 0
        else ((v - u) * (u * u - 144 * ((b : Int) - 1) * ((b : Int) - 1)) * expLo ((gu + gv) / 2)) /
          (12 * (u * u))
      ((term : Int) : ℝ) / S ≤ Real.exp (n : ℝ) *
        ∫ s in ((u : ℝ) / 12)..((v : ℝ) / 12),
          Real.exp (betheExp b n k s) * (1 - ((b : ℝ) - 1) ^ 2 / s ^ 2) := by
    intro u v hu huv
    dsimp only
    split_ifs with hvu
    · have heq : u = v := le_antisymm huv hvu
      subst heq; simp
    · have huv_lt : u < v := by omega
      have hu24 : 24 * ((b : Int) - 1) ≤ u := hsFloor_24.trans hu
      have hv24 : 24 * ((b : Int) - 1) ≤ v := hu24.trans huv
      have hu_r : 2 * ((b : ℝ) - 1) ≤ (u : ℝ) / 12 := by
        have : (24 * ((b : Int) - 1) : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu24
        push_cast at this; linarith
      have huv_r : (u : ℝ) / 12 ≤ (v : ℝ) / 12 := by
        have h1 : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
        linarith
      have hu_pos : (0 : Int) < u := by omega
      have hjacN_pos : (0 : Int) < u * u - 144 * ((b : Int) - 1) * ((b : Int) - 1) := by nlinarith
      have hjacD_pos : (0 : Int) < 12 * (u * u) := by positivity
      have hgu := rhsGVal_sound hn hb hu24
      have hgv := rhsGVal_sound hn hb hv24
      have hmid_exp : ((expLo ((rhsGVal b n k u + rhsGVal b n k v) / 2) : Int) : ℝ) / S ≤
          Real.exp (n : ℝ) * Real.exp ((betheExp b n k ((u : ℝ) / 12) + betheExp b n k ((v : ℝ) / 12)) / 2) := by
        have he := (expLo_sound ((rhsGVal b n k u + rhsGVal b n k v) / 2)).2
        have hdiv2 := div_le_div_of_nonneg_right
          (int_ediv_le (a := rhsGVal b n k u + rhsGVal b n k v) (b := 2) (by norm_num)) S_pos_real.le
        push_cast at hdiv2; rw [div_right_comm, add_div] at hdiv2
        rw [← Real.exp_add]
        exact he.trans (Real.exp_le_exp.mpr (by linarith))
      have hdiv_step := div_le_div_of_nonneg_right
        (int_ediv_le (a := (v - u) * (u * u - 144 * ((b : Int) - 1) * ((b : Int) - 1)) *
          expLo ((rhsGVal b n k u + rhsGVal b n k v) / 2)) hjacD_pos) S_pos_real.le
      have hjac_r : ((u * u - 144 * ((b : Int) - 1) * ((b : Int) - 1) : Int) : ℝ) / ((u * u : Int) : ℝ) =
          1 - ((b : ℝ) - 1) ^ 2 / ((u : ℝ) / 12) ^ 2 := by
        push_cast; field_simp [(show (u : ℝ) ≠ 0 by exact_mod_cast hu_pos.ne')]; ring
      have hjens := integral_exp_ge_jensen_chord huv_r (hcont_g _ _ hu_r huv_r)
        (hconc.subset (fun s hs => hu_r.trans hs.1) (convex_Icc _ _))
      have hjac_lb : (1 - ((b : ℝ) - 1) ^ 2 / ((u : ℝ) / 12) ^ 2) *
          (∫ s in ((u : ℝ) / 12)..((v : ℝ) / 12), Real.exp (betheExp b n k s)) ≤
          ∫ s in ((u : ℝ) / 12)..((v : ℝ) / 12),
            Real.exp (betheExp b n k s) * (1 - ((b : ℝ) - 1) ^ 2 / s ^ 2) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on huv_r
          ((Real.continuous_exp.comp_continuousOn (hcont_g _ _ hu_r huv_r)).const_mul _ |>.intervalIntegrable_of_Icc huv_r)
          ((hcont_int _ _ hu_r huv_r).intervalIntegrable_of_Icc huv_r) (fun s hs => ?_)
        have hs_pos : 0 < s := by linarith [hs.1]
        have hu12_pos : 0 < (u : ℝ) / 12 := by linarith
        have hsq_le : ((u : ℝ) / 12) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hu12_pos.le hs.1 2
        have hdiv_le : ((b : ℝ) - 1) ^ 2 / s ^ 2 ≤ ((b : ℝ) - 1) ^ 2 / ((u : ℝ) / 12) ^ 2 :=
          div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hu12_pos 2) hsq_le
        have := mul_le_mul_of_nonneg_left (by linarith : 1 - ((b : ℝ) - 1) ^ 2 / ((u : ℝ) / 12) ^ 2 ≤
            1 - ((b : ℝ) - 1) ^ 2 / s ^ 2) (Real.exp_pos (betheExp b n k s)).le
        linarith
      have hjac_nn : 0 ≤ 1 - ((b : ℝ) - 1) ^ 2 / ((u : ℝ) / 12) ^ 2 := by
        rw [← hjac_r]; exact div_nonneg (by exact_mod_cast hjacN_pos.le) (by positivity)
      have hcomb : (((v - u : Int) : ℝ) / 12) * (1 - ((b : ℝ) - 1) ^ 2 / ((u : ℝ) / 12) ^ 2) *
          (((expLo ((rhsGVal b n k u + rhsGVal b n k v) / 2) : Int) : ℝ) / S) ≤
          Real.exp (n : ℝ) * ∫ s in ((u : ℝ) / 12)..((v : ℝ) / 12),
            Real.exp (betheExp b n k s) * (1 - ((b : ℝ) - 1) ^ 2 / s ^ 2) := by
        have hvu_nn : 0 ≤ ((v - u : Int) : ℝ) / 12 := div_nonneg (by
          have huv' : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
          push_cast
          linarith) (by norm_num)
        have h1 := mul_le_mul_of_nonneg_left hmid_exp (mul_nonneg hvu_nn hjac_nn)
        have h2 := mul_le_mul_of_nonneg_left hjens (mul_nonneg (Real.exp_pos (n : ℝ)).le hjac_nn)
        have h3 := mul_le_mul_of_nonneg_left hjac_lb (Real.exp_pos (n : ℝ)).le
        have hsub_r : ((v - u : Int) : ℝ) / 12 = (v : ℝ) / 12 - (u : ℝ) / 12 := by push_cast; ring
        rw [hsub_r] at h1 ⊢
        calc ((v : ℝ) / 12 - (u : ℝ) / 12) * (1 - ((b : ℝ) - 1) ^ 2 / ((u : ℝ) / 12) ^ 2) *
              (((expLo ((rhsGVal b n k u + rhsGVal b n k v) / 2) : Int) : ℝ) / S)
            ≤ ((v : ℝ) / 12 - (u : ℝ) / 12) * (1 - ((b : ℝ) - 1) ^ 2 / ((u : ℝ) / 12) ^ 2) *
              (Real.exp (n : ℝ) * Real.exp ((betheExp b n k ((u : ℝ) / 12) + betheExp b n k ((v : ℝ) / 12)) / 2)) := h1
          _ = Real.exp (n : ℝ) * (1 - ((b : ℝ) - 1) ^ 2 / ((u : ℝ) / 12) ^ 2) *
              (((v : ℝ) / 12 - (u : ℝ) / 12) * Real.exp ((betheExp b n k ((u : ℝ) / 12) + betheExp b n k ((v : ℝ) / 12)) / 2)) := by ring
          _ ≤ Real.exp (n : ℝ) * (1 - ((b : ℝ) - 1) ^ 2 / ((u : ℝ) / 12) ^ 2) *
              ∫ s in ((u : ℝ) / 12)..((v : ℝ) / 12), Real.exp (betheExp b n k s) := h2
          _ = Real.exp (n : ℝ) * ((1 - ((b : ℝ) - 1) ^ 2 / ((u : ℝ) / 12) ^ 2) *
              ∫ s in ((u : ℝ) / 12)..((v : ℝ) / 12), Real.exp (betheExp b n k s)) := by ring
          _ ≤ Real.exp (n : ℝ) * ∫ s in ((u : ℝ) / 12)..((v : ℝ) / 12),
              Real.exp (betheExp b n k s) * (1 - ((b : ℝ) - 1) ^ 2 / s ^ 2) := h3
      refine hdiv_step.trans (le_trans (le_of_eq ?_) hcomb)
      rw [← hjac_r]
      push_cast
      have hne1 : (u : ℝ) ≠ 0 := by exact_mod_cast hu_pos.ne'
      field_simp [hne1, S_pos_real.ne']
  have hlist : ∀ (rest : List Int) (u : Int), sFloor ≤ u → List.IsChain (· ≤ ·) (u :: rest) →
      ∃ last : Int, u ≤ last ∧
        ((rhsSumLoopAux b n k u (rhsGVal b n k u) rest : Int) : ℝ) / S ≤
          Real.exp (n : ℝ) * ∫ s in ((u : ℝ) / 12)..((last : ℝ) / 12),
            Real.exp (betheExp b n k s) * (1 - ((b : ℝ) - 1) ^ 2 / s ^ 2) := by
    intro rest
    induction rest with
    | nil =>
      intro u _ _
      exact ⟨u, le_rfl, by simp [rhsSumLoopAux]⟩
    | cons v ts ih =>
      intro u hu hch
      rw [List.isChain_cons_cons] at hch
      obtain ⟨huv, hch'⟩ := hch
      obtain ⟨last, hvl, hrest⟩ := ih v (hu.trans huv) hch'
      refine ⟨last, huv.trans hvl, ?_⟩
      have hstep := hchord u v hu huv
      have hu24 : 2 * ((b : ℝ) - 1) ≤ (u : ℝ) / 12 := by
        have : (24 * ((b : Int) - 1) : ℝ) ≤ (u : ℝ) := by exact_mod_cast (hsFloor_24.trans hu)
        push_cast at this; linarith
      have hv24 : 2 * ((b : ℝ) - 1) ≤ (v : ℝ) / 12 := by
        have h1 : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
        linarith
      have huv_r : (u : ℝ) / 12 ≤ (v : ℝ) / 12 := by
        have h1 : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
        linarith
      have hvl_r : (v : ℝ) / 12 ≤ (last : ℝ) / 12 := by
        have h1 : (v : ℝ) ≤ (last : ℝ) := by exact_mod_cast hvl
        linarith
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((hcont_int _ _ hu24 huv_r).intervalIntegrable_of_Icc (μ := volume) huv_r)
        ((hcont_int _ _ hv24 hvl_r).intervalIntegrable_of_Icc (μ := volume) hvl_r)
      unfold rhsSumLoopAux
      dsimp only
      rw [Int.cast_add, add_div, ← hadj, mul_add]
      exact add_le_add hstep hrest
  unfold rhsEnLo10
  dsimp only
  rw [hk_eq]
  set s0 : Int := 12 * ((k : Int) + 2)
  set r12 : Int := (isqrt (144 * n) : Int)
  have hr12_nn : 0 ≤ r12 := by dsimp only [r12]; omega
  let pt (m : Int) : Int := max sFloor (s0 + (m * r12) / 4)
  have hpt_mono : ∀ m₁ m₂ : Int, m₁ ≤ m₂ → pt m₁ ≤ pt m₂ := by
    intro m₁ m₂ hm
    refine max_le_max_left sFloor ?_
    have hmul : m₁ * r12 ≤ m₂ * r12 := mul_le_mul_of_nonneg_right hm hr12_nn
    have hdiv : (m₁ * r12) / 4 ≤ (m₂ * r12) / 4 := Int.ediv_le_ediv (by norm_num) hmul
    omega
  have hchain : List.IsChain (· ≤ ·)
      [pt (-9), pt (-7), pt (-5), pt (-3), pt (-1), pt 1, pt 3, pt 5, pt 7, pt 9, pt 11] := by
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨hpt_mono _ _ (by norm_num), hpt_mono _ _ (by norm_num), hpt_mono _ _ (by norm_num),
      hpt_mono _ _ (by norm_num), hpt_mono _ _ (by norm_num), hpt_mono _ _ (by norm_num),
      hpt_mono _ _ (by norm_num), hpt_mono _ _ (by norm_num), hpt_mono _ _ (by norm_num),
      hpt_mono _ _ (by norm_num)⟩
  obtain ⟨last, hlast_ge, htot_le⟩ := hlist
    [pt (-7), pt (-5), pt (-3), pt (-1), pt 1, pt 3, pt 5, pt 7, pt 9, pt 11]
    (pt (-9)) (le_max_left _ _) hchain
  have hu0_ge : 4 * (b : ℝ) / 3 + 1 ≤ (pt (-9) : ℝ) / 12 := by
    have h1 : 16 * (b : Int) + 12 ≤ pt (-9) := hsFloor_16.trans (le_max_left _ _)
    have h2 : (16 * (b : Int) + 12 : ℝ) ≤ (pt (-9) : ℝ) := by exact_mod_cast h1
    push_cast at h2; linarith
  have hlast_r : (pt (-9) : ℝ) / 12 ≤ (last : ℝ) / 12 := by
    have h1 : (pt (-9) : ℝ) ≤ (last : ℝ) := by exact_mod_cast hlast_ge
    linarith
  have hIoi := rhs_integral_ge_s_interval hn hb hB hu0_ge hlast_r
  have htot_Ioi : ((rhsSumLoop b n k
      [pt (-9), pt (-7), pt (-5), pt (-3), pt (-1), pt 1, pt 3, pt 5, pt 7, pt 9, pt 11] : Int) : ℝ) / S ≤
      Real.exp (n : ℝ) * ∫ x in Set.Ioi (a ^ 2 / (a - c)), wB x := by
    unfold rhsSumLoop
    exact htot_le.trans (mul_le_mul_of_nonneg_left hIoi (Real.exp_pos _).le)
  have hap_pos : 0 < (alphaRat b).1 ∧ 0 < (alphaRat b).2 := by
    unfold alphaRat; split_ifs <;> norm_num
  have hden_pos : (0 : Int) < (alphaRat b).2 * (n : Int) :=
    mul_pos hap_pos.2 (by omega)
  have hdiv_final := div_le_div_of_nonneg_right
    (int_ediv_le (a := (alphaRat b).1 * rhsSumLoop b n k
      [pt (-9), pt (-7), pt (-5), pt (-3), pt (-1), pt 1, pt 3, pt 5, pt 7, pt 9, pt 11]) hden_pos)
    S_pos_real.le
  have hrat_nn : (0 : ℝ) ≤ ((alphaRat b).1 : ℝ) / (((alphaRat b).2 : ℝ) * (n : ℝ)) := by
    have h1 : (0 : ℝ) < ((alphaRat b).1 : ℝ) := by exact_mod_cast hap_pos.1
    have h2 : (0 : ℝ) < ((alphaRat b).2 : ℝ) := by exact_mod_cast hap_pos.2
    positivity
  have hmul_final := mul_le_mul_of_nonneg_left htot_Ioi hrat_nn
  refine hdiv_final.trans (le_trans (le_of_eq ?_) (by simpa [mul_assoc] using hmul_final))
  push_cast
  have hne1 : ((alphaRat b).2 : ℝ) ≠ 0 := by exact_mod_cast hap_pos.2.ne'
  have hn_pos' : 0 < n := by omega
  have hne2 : (n : ℝ) ≠ 0 := by exact_mod_cast hn_pos'.ne'
  field_simp [hne1, hne2, S_pos_real.ne']

private lemma univCheckVal_sound {n k b n₀ : ℕ} (hk : 0 < k) (hn : n = k + b + 1) (hb : 2 ≤ b)
    (h4₀ : 4 * b + 4 ≤ n₀) (hle : n₀ ≤ n) (hb2 : b = 2 → 19 ≤ n)
    {A B : Matrix (Fin n) (Fin n) ℕ} (hA : A ∈ regular n k) (hB : B ∈ regular n (k + 1))
    {l : Int} (hl : lhsEnHiVal b n₀ = some l) (hchk : univCheckVal b n₀ l = true) :
    let w := fun (M : Matrix (Fin n) (Fin n) ℕ) (l : ℕ) (x : ℝ) =>
      ∑ σ : Equiv.Perm (Fin n), ∑ S : Finset (Fin n),
      ((∏ i ∈ S, ((M (σ i) i : ℝ) - 1)) / (n - S.card).factorial / (l : ℝ) ^ n) *
        (Real.exp (-x) * x ^ (n - S.card))
    let a := 7 * (b : ℝ) / 3
    let c := (b : ℝ) - 1
    let xB := a ^ 2 / (a - c)
    (∫ x in (0 : ℝ)..(4 * ((b : ℝ) - 1)), |w B (k + 1) x|) +
      (∫ x in (4 * ((b : ℝ) - 1))..xB, w B (k + 1) x) +
      (∫ x in (0 : ℝ)..(4 * (b : ℝ)), |w A k x|) ≤
      (((alphaRat b).1 : ℝ) / ((alphaRat b).2 : ℝ) / (n : ℝ)) * (∫ x in Set.Ioi xB, w B (k + 1) x) := by
  intro w a c xB
  unfold univCheckVal at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hl_nn, hmono⟩, hsq_lt⟩
  have h4 : 4 * b + 4 ≤ n := h4₀.trans hle
  have hint := lhs_integral_le_real hk hn hb h4 hA hB
  have hmon := lhsReal_sqrt_mono hb h4₀ hle hmono
  have hcert := lhsReal_le_cert hb h4₀ hl
  have hrhs := rhs_universal_lb hn hb h4 hb2 hB
  have hap_pos : (0 : ℝ) < ((alphaRat b).1 : ℝ) ∧ (0 : ℝ) < ((alphaRat b).2 : ℝ) := by
    unfold alphaRat; split_ifs <;> norm_num
  have hap1 : (0 : ℝ) < ((alphaRat b).1 : ℝ) := hap_pos.1
  have hap2 : (0 : ℝ) < ((alphaRat b).2 : ℝ) := hap_pos.2
  have hsq_r : Real.sqrt (n₀ : ℝ) * ((l : ℝ) / S) ≤ (88 / 100 : ℝ) * (((alphaRat b).1 : ℝ) / ((alphaRat b).2 : ℝ)) := by
    have hlt_r : ((n₀ : Int) * l * l * (100 * (alphaRat b).2) * (100 * (alphaRat b).2) : ℝ) <
        ((88 * (alphaRat b).1 * S) * (88 * (alphaRat b).1 * S) : ℝ) := by exact_mod_cast hsq_lt
    have hl_r : (0 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl_nn
    have hn0_nn : (0 : ℝ) ≤ (n₀ : ℝ) := by positivity
    have hsq_lhs : (Real.sqrt (n₀ : ℝ) * ((l : ℝ) / S)) ^ 2 ≤
        ((88 / 100 : ℝ) * (((alphaRat b).1 : ℝ) / ((alphaRat b).2 : ℝ))) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt hn0_nn, mul_pow]
      have hden_pos : (0 : ℝ) < (S : ℝ) ^ 2 * (100 * ((alphaRat b).2 : ℝ)) ^ 2 := by
        have := S_pos_real; positivity
      rw [← sub_nonneg]
      have heq : (88 / 100 : ℝ) ^ 2 * (((alphaRat b).1 : ℝ) / ((alphaRat b).2 : ℝ)) ^ 2 -
          (n₀ : ℝ) * ((l : ℝ) ^ 2 / (S : ℝ) ^ 2) =
          (((88 * ((alphaRat b).1 : ℝ) * (S : ℝ)) * (88 * ((alphaRat b).1 : ℝ) * (S : ℝ))) -
            ((n₀ : ℝ) * (l : ℝ) * (l : ℝ) * (100 * ((alphaRat b).2 : ℝ)) * (100 * ((alphaRat b).2 : ℝ)))) /
            ((S : ℝ) ^ 2 * (100 * ((alphaRat b).2 : ℝ)) ^ 2) := by
        field_simp [S_pos_real.ne', hap2.ne']
      rw [heq]
      exact div_nonneg (by push_cast at hlt_r; linarith) hden_pos.le
    have hA_nn : 0 ≤ Real.sqrt (n₀ : ℝ) * ((l : ℝ) / S) :=
      mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hl_r S_pos_real.le)
    have hB_nn : 0 ≤ (88 / 100 : ℝ) * (((alphaRat b).1 : ℝ) / ((alphaRat b).2 : ℝ)) := by positivity
    nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have hn0' : 0 < n := by omega
    exact_mod_cast hn0'
  have hsq_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hchain : Real.sqrt (n : ℝ) * (Real.exp (n : ℝ) *
      ((∫ x in (0 : ℝ)..(4 * ((b : ℝ) - 1)), |w B (k + 1) x|) +
       (∫ x in (4 * ((b : ℝ) - 1))..xB, w B (k + 1) x) +
       (∫ x in (0 : ℝ)..(4 * (b : ℝ)), |w A k x|))) ≤
      (88 / 100 : ℝ) * (((alphaRat b).1 : ℝ) / ((alphaRat b).2 : ℝ)) :=
    (mul_le_mul_of_nonneg_left hint hsq_n_pos.le).trans
      (hmon.trans ((mul_le_mul_of_nonneg_left hcert (Real.sqrt_nonneg _)).trans hsq_r))
  have hdiv : (∫ x in (0 : ℝ)..(4 * ((b : ℝ) - 1)), |w B (k + 1) x|) +
      (∫ x in (4 * ((b : ℝ) - 1))..xB, w B (k + 1) x) +
      (∫ x in (0 : ℝ)..(4 * (b : ℝ)), |w A k x|) ≤
      (((alphaRat b).1 : ℝ) / ((alphaRat b).2 : ℝ) / (n : ℝ)) *
        ((88 / 100 : ℝ) * Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ))) := by
    have h1 := mul_le_mul_of_nonneg_right hchain
      (mul_nonneg (inv_nonneg.mpr hsq_n_pos.le) (Real.exp_pos (-(n : ℝ))).le)
    have hsq2 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hlhs_rew : Real.sqrt (n : ℝ) * (Real.exp (n : ℝ) *
        ((∫ x in (0 : ℝ)..(4 * ((b : ℝ) - 1)), |w B (k + 1) x|) +
         (∫ x in (4 * ((b : ℝ) - 1))..xB, w B (k + 1) x) +
         (∫ x in (0 : ℝ)..(4 * (b : ℝ)), |w A k x|))) *
        ((Real.sqrt (n : ℝ))⁻¹ * Real.exp (-(n : ℝ))) =
        (∫ x in (0 : ℝ)..(4 * ((b : ℝ) - 1)), |w B (k + 1) x|) +
        (∫ x in (4 * ((b : ℝ) - 1))..xB, w B (k + 1) x) +
        (∫ x in (0 : ℝ)..(4 * (b : ℝ)), |w A k x|) := by
      have he : Real.exp (n : ℝ) * Real.exp (-(n : ℝ)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc _ = (Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹) * (Real.exp (n : ℝ) * Real.exp (-(n : ℝ))) *
              ((∫ x in (0 : ℝ)..(4 * ((b : ℝ) - 1)), |w B (k + 1) x|) +
               (∫ x in (4 * ((b : ℝ) - 1))..xB, w B (k + 1) x) +
               (∫ x in (0 : ℝ)..(4 * (b : ℝ)), |w A k x|)) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hsq_n_pos.ne', he]; ring
    have hrhs_rew : (88 / 100 : ℝ) * (((alphaRat b).1 : ℝ) / ((alphaRat b).2 : ℝ)) *
        ((Real.sqrt (n : ℝ))⁻¹ * Real.exp (-(n : ℝ))) =
        (((alphaRat b).1 : ℝ) / ((alphaRat b).2 : ℝ) / (n : ℝ)) *
          ((88 / 100 : ℝ) * Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ))) := by
      have hinv : (Real.sqrt (n : ℝ))⁻¹ = Real.sqrt (n : ℝ) / (n : ℝ) := by
        rw [eq_div_iff hn_pos.ne']
        calc (Real.sqrt (n : ℝ))⁻¹ * (n : ℝ)
            = (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by rw [hsq2]
          _ = Real.sqrt (n : ℝ) := by rw [← mul_assoc, inv_mul_cancel₀ hsq_n_pos.ne', one_mul]
      rw [hinv]; ring
    linarith
  exact hdiv.trans (mul_le_mul_of_nonneg_left hrhs (by positivity))

private lemma regime_small_b {n k b : ℕ} (hk : 0 < k) (hn : n = k + b + 1) (hb : 2 ≤ b)
    (hb63 : b ≤ 63) (h4 : 4 * b + 4 ≤ n) (hb2 : b = 2 → 19 ≤ n) (hb3 : b = 3 → 17 ≤ n)
    {A B : Matrix (Fin n) (Fin n) ℕ} (hA : A ∈ regular n k) (hB : B ∈ regular n (k + 1)) :
    let w := fun (M : Matrix (Fin n) (Fin n) ℕ) (l : ℕ) (x : ℝ) =>
      ∑ σ : Equiv.Perm (Fin n), ∑ S : Finset (Fin n),
      ((∏ i ∈ S, ((M (σ i) i : ℝ) - 1)) / (n - S.card).factorial / (l : ℝ) ^ n) *
        (Real.exp (-x) * x ^ (n - S.card))
    let a := 7 * (b : ℝ) / 3
    let c := (b : ℝ) - 1
    let xB := a ^ 2 / (a - c)
    (∫ x in (0 : ℝ)..(4 * ((b : ℝ) - 1)), |w B (k + 1) x|) +
      (∫ x in (4 * ((b : ℝ) - 1))..xB, w B (k + 1) x) +
      (∫ x in (0 : ℝ)..(4 * (b : ℝ)), |w A k x|) ≤
      (((alphaRat b).1 : ℝ) / ((alphaRat b).2 : ℝ) / (n : ℝ)) * (∫ x in Set.Ioi xB, w B (k + 1) x) := by
  intro w a c xB
  have hchk := verifySmallBOne_true hb hb63
  have hn_ge : nMin b ≤ n := by
    unfold nMin; split_ifs with h2 h3
    · exact hb2 (by simpa using h2)
    · exact hb3 (by simpa using h3)
    · exact h4
  have h4_n0 : 4 * b + 4 ≤ nMin b := by
    unfold nMin; split_ifs with h2 h3
    · have : b = 2 := by simpa using h2
      omega
    · have : b = 3 := by simpa using h3
      omega
    · exact le_rfl
  have hexact : ∀ (l : Int), lhsEnHiVal b n = some l → l < rhsEnLo10 b n →
      (∫ x in (0 : ℝ)..(4 * ((b : ℝ) - 1)), |w B (k + 1) x|) +
        (∫ x in (4 * ((b : ℝ) - 1))..xB, w B (k + 1) x) +
        (∫ x in (0 : ℝ)..(4 * (b : ℝ)), |w A k x|) ≤
        (((alphaRat b).1 : ℝ) / ((alphaRat b).2 : ℝ) / (n : ℝ)) * (∫ x in Set.Ioi xB, w B (k + 1) x) := by
    intro l hl hlt
    have h1 := lhs_integral_le_real hk hn hb h4 hA hB
    have h2 := lhsReal_le_cert hb h4 hl
    have h3 : (l : ℝ) / S ≤ ((rhsEnLo10 b n : Int) : ℝ) / S :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) S_pos_real.le
    have h4r := rhsEnLo10_sound hn hb h4 hB
    have hcomb : Real.exp (n : ℝ) *
        ((∫ x in (0 : ℝ)..(4 * ((b : ℝ) - 1)), |w B (k + 1) x|) +
         (∫ x in (4 * ((b : ℝ) - 1))..xB, w B (k + 1) x) +
         (∫ x in (0 : ℝ)..(4 * (b : ℝ)), |w A k x|)) ≤
        Real.exp (n : ℝ) *
          ((((alphaRat b).1 : ℝ) / ((alphaRat b).2 : ℝ) / (n : ℝ)) * (∫ x in Set.Ioi xB, w B (k + 1) x)) := by
      have hrew : ((alphaRat b).1 : ℝ) / (((alphaRat b).2 : ℝ) * (n : ℝ)) * Real.exp (n : ℝ) *
          (∫ x in Set.Ioi xB, w B (k + 1) x) =
          Real.exp (n : ℝ) *
            ((((alphaRat b).1 : ℝ) / ((alphaRat b).2 : ℝ) / (n : ℝ)) * (∫ x in Set.Ioi xB, w B (k + 1) x)) := by
        rw [div_div]; ring
      linarith [h1, h2, h3, h4r, hrew]
    exact le_of_mul_le_mul_left hcomb (Real.exp_pos (n : ℝ))
  unfold verifySmallBOne at hchk
  dsimp only at hchk
  cases hl0 : lhsEnHiVal b (nMin b) with
  | none => rw [hl0] at hchk; simp at hchk
  | some l0 =>
  rw [hl0] at hchk
  dsimp only at hchk
  split_ifs at hchk with hu0
  · exact univCheckVal_sound hk hn hb h4_n0 hn_ge hb2 hA hB hl0 hu0
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hlt0, hchk1⟩
    by_cases heq0 : n = nMin b
    · rw [← heq0] at hl0 hlt0; exact hexact l0 hl0 hlt0
    · cases hl1 : lhsEnHiVal b (nMin b + 1) with
      | none => rw [hl1] at hchk1; simp at hchk1
      | some l1 =>
      rw [hl1] at hchk1
      dsimp only at hchk1
      split_ifs at hchk1 with hu1
      · exact univCheckVal_sound hk hn hb (by omega) (by omega) hb2 hA hB hl1 hu1
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk1
        rcases hchk1 with ⟨hlt1, hchk2⟩
        by_cases heq1 : n = nMin b + 1
        · rw [← heq1] at hl1 hlt1; exact hexact l1 hl1 hlt1
        · cases hl2 : lhsEnHiVal b (nMin b + 2) with
          | none => rw [hl2] at hchk2; simp at hchk2
          | some l2 =>
          rw [hl2] at hchk2
          exact univCheckVal_sound hk hn hb (by omega) (by omega) hb2 hA hB hl2 hchk2

end OMA.MincR2H1

theorem OMA.solution : OMA.R_minc_normalized_minimum_permanent_monotonicity_R2.H1 := by
  intro n k b hk hn hb h4 hb2 hb3 A hA B hB
  dsimp only
  let w := fun (M : Matrix (Fin n) (Fin n) ℕ) (l : ℕ) (x : ℝ) =>
    ∑ σ : Equiv.Perm (Fin n), ∑ S : Finset (Fin n),
    ((∏ i ∈ S, ((M (σ i) i : ℝ) - 1)) / (n - S.card).factorial / (l : ℝ) ^ n) *
      (Real.exp (-x) * x ^ (n - S.card))
  let a := 7 * (b : ℝ) / 3
  let c := (b : ℝ) - 1
  let alpha : ℝ := if b = 2 then 1 / 100 else if b = 3 then 1 / 25 else if b = 4 then 7 / 100 else 1 / 10
  let q := 1 + alpha / (n : ℝ)
  let xB := a ^ 2 / (a - c)
  let xA := a ^ 2 / (a - (b : ℝ))
  change q * (∫ x in (0 : ℝ)..xB, w B (k + 1) x) - (∫ x in (0 : ℝ)..xA, w A k x) ≤
    (q - 1) * ((B.permanent : ℝ) / ((k + 1 : ℕ) : ℝ) ^ n)
  have hb_r : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hxB_gt : 4 * ((b : ℝ) - 1) < xB := by
    dsimp only [xB, a, c]
    rw [lt_div_iff₀ (by linarith)]; nlinarith
  have hxB_pos : 0 < xB := by linarith
  have hxA_gt : 4 * (b : ℝ) < xA := by
    dsimp only [xA, a]
    rw [lt_div_iff₀ (by linarith)]; nlinarith
  have hrookA := OMA.R_minc_normalized_minimum_permanent_monotonicity_R2.rook_integral A k
  have hrookB := OMA.R_minc_normalized_minimum_permanent_monotonicity_R2.rook_integral B (k + 1)
  have hcontA : Continuous (w A k) := hrookA.1
  have hcontB : Continuous (w B (k + 1)) := hrookB.1
  have hintB : MeasureTheory.IntegrableOn (w B (k + 1)) (Set.Ioi 0) MeasureTheory.volume := hrookB.2.1
  have hpermB : (∫ x in Set.Ioi (0 : ℝ), w B (k + 1) x) = (B.permanent : ℝ) / ((k + 1 : ℕ) : ℝ) ^ n :=
    hrookB.2.2
  have hsplit_Ioi : (∫ x in Set.Ioi (0 : ℝ), w B (k + 1) x) =
      (∫ x in (0 : ℝ)..xB, w B (k + 1) x) + (∫ x in Set.Ioi xB, w B (k + 1) x) := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 xB ∪ Set.Ioi xB :=
      (Set.Ioc_union_Ioi_eq_Ioi hxB_pos.le).symm
    rw [hunion, MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hintB.mono_set (fun x hx => hx.1)) (hintB.mono_set (fun x hx => lt_trans hxB_pos hx)),
      intervalIntegral.integral_of_le hxB_pos.le]
  rw [← hpermB, hsplit_Ioi]
  have hq_sub : q - 1 = alpha / (n : ℝ) := by dsimp only [q]; ring
  suffices hred : (∫ x in (0 : ℝ)..(4 * ((b : ℝ) - 1)), |w B (k + 1) x|) +
      (∫ x in (4 * ((b : ℝ) - 1))..xB, w B (k + 1) x) +
      (∫ x in (0 : ℝ)..(4 * (b : ℝ)), |w A k x|) ≤
      (alpha / (n : ℝ)) * (∫ x in Set.Ioi xB, w B (k + 1) x) by
    have hsplitB : (∫ x in (0 : ℝ)..xB, w B (k + 1) x) =
        (∫ x in (0 : ℝ)..(4 * ((b : ℝ) - 1)), w B (k + 1) x) +
        (∫ x in (4 * ((b : ℝ) - 1))..xB, w B (k + 1) x) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcontB.intervalIntegrable 0 (4 * ((b : ℝ) - 1)))
        (hcontB.intervalIntegrable (4 * ((b : ℝ) - 1)) xB)).symm
    have hsplitA : (∫ x in (0 : ℝ)..xA, w A k x) =
        (∫ x in (0 : ℝ)..(4 * (b : ℝ)), w A k x) +
        (∫ x in (4 * (b : ℝ))..xA, w A k x) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcontA.intervalIntegrable 0 (4 * (b : ℝ)))
        (hcontA.intervalIntegrable (4 * (b : ℝ)) xA)).symm
    have hB_abs : (∫ x in (0 : ℝ)..(4 * ((b : ℝ) - 1)), w B (k + 1) x) ≤
        ∫ x in (0 : ℝ)..(4 * ((b : ℝ) - 1)), |w B (k + 1) x| :=
      intervalIntegral.integral_mono_on (by linarith)
        (hcontB.intervalIntegrable _ _) (hcontB.abs.intervalIntegrable _ _)
        (fun x _ => le_abs_self _)
    have hA_abs : -(∫ x in (0 : ℝ)..(4 * (b : ℝ)), w A k x) ≤
        ∫ x in (0 : ℝ)..(4 * (b : ℝ)), |w A k x| := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_mono_on (by linarith)
        (hcontA.neg.intervalIntegrable _ _) (hcontA.abs.intervalIntegrable _ _)
        (fun x _ => neg_le_abs _)
    have hA_tail_nn : 0 ≤ ∫ x in (4 * (b : ℝ))..xA, w A k x := by
      rw [intervalIntegral.integral_of_le hxA_gt.le]
      refine MeasureTheory.setIntegral_nonneg measurableSet_Ioc (fun x hx => ?_)
      have hx_nn : 0 ≤ x := by linarith [hx.1]
      dsimp only [w]
      rw [OMA.MincR2H1.rook_sum_eq_mu A x hx_nn, ← OMA.MincR2H1.matchingPoly_eval_nonneg A hx_nn]
      have hx_gt' : 4 * (((b + 1 : ℕ) : ℝ) - 1) < x := by push_cast; linarith [hx.1]
      exact mul_nonneg (by positivity)
        (OMA.MincR2H1.matchingPoly_pos_of_gt_four_mul (by omega : n = k + (b + 1)) (by omega) hA hx_gt').le
    have hq_eq : q = 1 + (q - 1) := by ring
    linarith [hsplitB, hsplitA, hB_abs, hA_abs, hA_tail_nn, hq_sub, hred]
  by_cases hb64 : 64 ≤ b
  · have halpha10 : alpha = 1 / 10 := by
      dsimp only [alpha]; split_ifs <;> first | omega | rfl
    rw [halpha10]
    exact OMA.MincR2H1.regime_large_b hk hn hb64 h4 hA hB
  · have halpha_rat : alpha = ((OMA.MincR2H1.alphaRat b).1 : ℝ) / ((OMA.MincR2H1.alphaRat b).2 : ℝ) := by
      dsimp only [alpha, OMA.MincR2H1.alphaRat]
      by_cases h2 : b = 2
      · subst h2; norm_num
      · by_cases h3 : b = 3
        · subst h3; norm_num
        · by_cases h4' : b = 4
          · subst h4'; norm_num
          · simp [h2, h3, h4']
    rw [halpha_rat]
    exact OMA.MincR2H1.regime_small_b hk hn hb (by omega) h4 hb2 hb3 hA hB
