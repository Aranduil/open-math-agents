import OMAReductions.R_minc_normalized_minimum_permanent_monotonicity_R2

-- Step minc-normalized-minimum-permanent-monotonicity.R2.H2: hypothesis H2 of reduction minc-normalized-minimum-permanent-monotonicity.R2
-- Credit: @PythonProgrammer77

namespace OMA.MincR2H2

open Finset Real OMA.S_minc_normalized_minimum_permanent_monotonicity

/-! ### Section 1: Weighted matching polynomial -/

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

private lemma uncovered_card_eq {α : Type*} [DecidableEq α] {V : Finset α} {E : Finset (Sym2 α)}
    (hE : E ∈ matchings V) :
    (by classical exact (V.filter (fun x => ∀ e ∈ E, x ∉ e)).card) = V.card - 2 * E.card := by
  classical
  have hcov := covered_card_eq hE
  have hadd := card_filter_add_card_filter_not (s := V) (p := fun x => ∃ e ∈ E, x ∈ e)
  have hfilt : V.filter (fun x => ¬ ∃ e ∈ E, x ∈ e) = V.filter (fun x => ∀ e ∈ E, x ∉ e) := by
    ext x; simp
  rw [hcov, hfilt] at hadd
  omega

private noncomputable def mu {α : Type*} [DecidableEq α] (V : Finset α) (w : Sym2 α → ℝ)
    (z : ℝ) : ℝ :=
  ∑ E ∈ matchings V, (-1 : ℝ) ^ E.card * (∏ e ∈ E, w e) * z ^ (V.card - 2 * E.card)

private lemma mu_empty {α : Type*} [DecidableEq α] (w : Sym2 α → ℝ) (z : ℝ) :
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
    intro e he hu'
    have := (hV' e he).2 u hu'
    simp at this
  have hnot_v : ∀ e ∈ E', v ∉ e := by
    intro e he hv'
    have := (hV' e he).2 v hv'
    simp at this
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

private lemma mu_eq_vertex_del {α : Type*} [DecidableEq α] {V : Finset α} (w : Sym2 α → ℝ)
    (z : ℝ) {u : α} (hu : u ∈ V) :
    mu V w z = z * mu (V.erase u) w z -
      ∑ v ∈ V.erase u, w s(u, v) * mu ((V.erase u).erase v) w z := by
  classical
  unfold mu
  rw [← Finset.sum_filter_add_sum_filter_not (matchings V) (fun E => ∀ e ∈ E, u ∉ e)]
  have h1 : ∑ E ∈ (matchings V).filter (fun E => ∀ e ∈ E, u ∉ e),
      (-1 : ℝ) ^ E.card * (∏ e ∈ E, w e) * z ^ (V.card - 2 * E.card) =
      z * ∑ E ∈ matchings (V.erase u),
        (-1 : ℝ) ^ E.card * (∏ e ∈ E, w e) * z ^ ((V.erase u).card - 2 * E.card) := by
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
      (-1 : ℝ) ^ E.card * (∏ e ∈ E, w e) * z ^ (V.card - 2 * E.card) =
      - ∑ v ∈ V.erase u, w s(u, v) *
        ∑ E' ∈ matchings ((V.erase u).erase v),
          (-1 : ℝ) ^ E'.card * (∏ e ∈ E', w e) *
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

private lemma mu_eq_edge_del {α : Type*} [DecidableEq α] {V : Finset α} (w w' : Sym2 α → ℝ)
    (z : ℝ) {u v : α} (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v)
    (hw0 : w' s(u, v) = 0) (hw_eq : ∀ e, e ≠ s(u, v) → w' e = w e) :
    mu V w z = mu V w' z - w s(u, v) * mu ((V.erase u).erase v) w' z := by
  classical
  unfold mu
  rw [← Finset.sum_filter_add_sum_filter_not (matchings V) (fun E => s(u, v) ∉ E)]
  have h1 : ∑ E ∈ (matchings V).filter (fun E => s(u, v) ∉ E),
      (-1 : ℝ) ^ E.card * (∏ e ∈ E, w e) * z ^ (V.card - 2 * E.card) =
      ∑ E ∈ matchings V, (-1 : ℝ) ^ E.card * (∏ e ∈ E, w' e) * z ^ (V.card - 2 * E.card) := by
    rw [← Finset.sum_filter_add_sum_filter_not (matchings V) (fun E => s(u, v) ∉ E)]
    have hzero : ∑ E ∈ (matchings V).filter (fun E => ¬ s(u, v) ∉ E),
        (-1 : ℝ) ^ E.card * (∏ e ∈ E, w' e) * z ^ (V.card - 2 * E.card) = 0 := by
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
      (-1 : ℝ) ^ E.card * (∏ e ∈ E, w e) * z ^ (V.card - 2 * E.card) =
      - w s(u, v) * ∑ E' ∈ matchings ((V.erase u).erase v),
        (-1 : ℝ) ^ E'.card * (∏ e ∈ E', w' e) *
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

private lemma mu_congr_off_edge {α : Type*} [DecidableEq α] {V : Finset α}
    (w w' : Sym2 α → ℝ) (z : ℝ)
    (h : ∀ e ∈ pairsOn V, w e = w' e) : mu V w z = mu V w' z := by
  unfold mu
  refine Finset.sum_congr rfl (fun E hE => ?_)
  have hprod : ∏ e ∈ E, w e = ∏ e ∈ E, w' e := by
    refine Finset.prod_congr rfl (fun e he => h e ?_)
    rw [mem_pairsOn]
    exact (mem_matchings.mp hE).1 e he
  rw [hprod]

/-! ### Section 2: Heilmann-Lieb negative correlation -/

private lemma heilmann_lieb {α : Type*} [DecidableEq α] :
    ∀ (m : ℕ) (V : Finset α) (w : Sym2 α → ℝ) (z : ℝ),
      V.card ≤ m → (∀ e, 0 ≤ w e) →
      ∀ u ∈ V, ∀ v ∈ V, u ≠ v →
        0 ≤ mu (V.erase u) w z * mu (V.erase v) w z -
            mu V w z * mu ((V.erase u).erase v) w z := by
  intro m
  induction m with
  | zero =>
    intro V _ _ hcard _ u hu
    have : V = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    exact absurd (this ▸ hu) (notMem_empty u)
  | succ m ih =>
    intro V w z hcard hw u hu v hv huv
    have hu_in_Vv : u ∈ V.erase v := mem_erase.mpr ⟨huv, hu⟩
    have hmuV := mu_eq_vertex_del w z hu
    have hmuVv := mu_eq_vertex_del w z hu_in_Vv
    have herase_comm : (V.erase v).erase u = (V.erase u).erase v := erase_right_comm
    have hv_in_Vu : v ∈ V.erase u := mem_erase.mpr ⟨huv.symm, hv⟩
    have hsumV : ∑ t ∈ V.erase u, w s(u, t) * mu ((V.erase u).erase t) w z =
        w s(u, v) * mu ((V.erase u).erase v) w z +
        ∑ t ∈ (V.erase u).erase v, w s(u, t) * mu ((V.erase u).erase t) w z := by
      rw [← Finset.add_sum_erase _ _ hv_in_Vu]
    have hident :
        mu (V.erase u) w z * mu (V.erase v) w z - mu V w z * mu ((V.erase u).erase v) w z =
        w s(u, v) * (mu ((V.erase u).erase v) w z) ^ 2 +
        ∑ t ∈ (V.erase u).erase v,
          w s(u, t) * (mu ((V.erase u).erase t) w z * mu ((V.erase u).erase v) w z -
            mu (V.erase u) w z * mu (((V.erase u).erase t).erase v) w z) := by
      rw [hmuV, hmuVv, herase_comm, hsumV]
      have hcomm_sum :
          ∑ t ∈ (V.erase u).erase v, w s(u, t) * mu (((V.erase u).erase v).erase t) w z =
          ∑ t ∈ (V.erase u).erase v, w s(u, t) * mu (((V.erase u).erase t).erase v) w z :=
        Finset.sum_congr rfl (fun t _ => by rw [erase_right_comm])
      rw [hcomm_sum, mul_sub, sub_mul, add_mul, Finset.mul_sum, Finset.sum_mul]
      have hsub :
          ∑ t ∈ (V.erase u).erase v,
            w s(u, t) * (mu ((V.erase u).erase t) w z * mu ((V.erase u).erase v) w z -
              mu (V.erase u) w z * mu (((V.erase u).erase t).erase v) w z) =
          (∑ t ∈ (V.erase u).erase v,
              w s(u, t) * mu ((V.erase u).erase t) w z * mu ((V.erase u).erase v) w z) -
          (∑ t ∈ (V.erase u).erase v,
              mu (V.erase u) w z * (w s(u, t) * mu (((V.erase u).erase t).erase v) w z)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun t _ => by ring)
      rw [hsub]
      ring
    rw [hident]
    refine add_nonneg (mul_nonneg (hw _) (sq_nonneg _)) (Finset.sum_nonneg (fun t ht => ?_))
    have hcard_Vu : (V.erase u).card ≤ m := by
      have := card_erase_add_one hu; omega
    have htv : t ≠ v := (mem_erase.mp ht).1
    have ht_in_Vu : t ∈ V.erase u := (mem_erase.mp ht).2
    exact mul_nonneg (hw _) (ih (V.erase u) w z hcard_Vu hw t ht_in_Vu v hv_in_Vu htv)

/-! ### Section 3: Exact weighted-tree bounds on induced subgraphs -/

private lemma tree_fixed_point_ids {b s t : ℝ} (hb : 2 ≤ b) (hs : 4 * b / 3 ≤ s)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let x := (s + b) ^ 2 * (s + t) / (s * (s + 1))
    let z := Real.sqrt x
    let r₁ := z / (s + b)
    let rₜ := (s + b) / (s * z)
    0 < x ∧ 0 < z ∧ 0 < r₁ ∧ 0 < rₜ ∧
    z - b * r₁ = 1 / rₜ ∧
    z - (b - 1) * r₁ - t * rₜ = 1 / r₁ ∧
    0 < 1 - t * rₜ ^ 2 ∧
    1 - t * rₜ ^ 2 = (s ^ 2 - t) / (s * (s + t)) := by
  intro x z r₁ rₜ
  have hs_pos : 0 < s := by linarith
  have hsb_pos : 0 < s + b := by linarith
  have hst_pos : 0 < s + t := by linarith
  have hs1_pos : 0 < s + 1 := by linarith
  have hx_pos : 0 < x := by
    dsimp only [x]; positivity
  have hz_pos : 0 < z := Real.sqrt_pos.mpr hx_pos
  have hz_sq : z ^ 2 = x := Real.sq_sqrt hx_pos.le
  have hr1_pos : 0 < r₁ := div_pos hz_pos hsb_pos
  have hrt_pos : 0 < rₜ := div_pos hsb_pos (mul_pos hs_pos hz_pos)
  have h_eq1 : z - b * r₁ = 1 / rₜ := by
    dsimp only [r₁, rₜ]
    field_simp
    ring
  have h_eq2 : z - (b - 1) * r₁ - t * rₜ = 1 / r₁ := by
    dsimp only [r₁, rₜ]
    have hneq1 : s + b ≠ 0 := hsb_pos.ne'
    have hneq2 : s ≠ 0 := hs_pos.ne'
    have hneq3 : z ≠ 0 := hz_pos.ne'
    have hneq4 : s + 1 ≠ 0 := hs1_pos.ne'
    field_simp
    have hzs : z ^ 2 * (s * (s + 1)) = (s + b) ^ 2 * (s + t) := by
      rw [hz_sq]; dsimp only [x]; field_simp
    nlinarith
  have h_1mtrt : 1 - t * rₜ ^ 2 = (s ^ 2 - t) / (s * (s + t)) := by
    dsimp only [rₜ]
    have hneq1 : s ≠ 0 := hs_pos.ne'
    have hneq2 : z ≠ 0 := hz_pos.ne'
    have hneq3 : s + t ≠ 0 := hst_pos.ne'
    have hneq4 : s + 1 ≠ 0 := hs1_pos.ne'
    rw [div_pow, mul_pow, hz_sq]
    dsimp only [x]
    field_simp
    ring
  have h_1mtrt_pos : 0 < 1 - t * rₜ ^ 2 := by
    rw [h_1mtrt]
    have hs2t : 0 < s ^ 2 - t := by nlinarith
    positivity
  exact ⟨hx_pos, hz_pos, hr1_pos, hrt_pos, h_eq1, h_eq2, h_1mtrt_pos, h_1mtrt⟩

private lemma tree_subgraph_bounds {α : Type*} [DecidableEq α]
    (b : ℕ) (hb1 : 1 ≤ b) (w : Sym2 α → ℝ) (M : Finset (Sym2 α)) (z r₁ rₜ t : ℝ)
    (_hz : 0 < z) (hr1 : 0 < r₁) (hrt : 0 < rₜ) (ht0 : 0 ≤ t)
    (hfp1 : z - (b : ℝ) * r₁ = 1 / rₜ)
    (hfp2 : z - ((b : ℝ) - 1) * r₁ - t * rₜ = 1 / r₁)
    (h1mt : 0 < 1 - t * rₜ ^ 2)
    (hw_vals : ∀ e, (e ∈ M ∧ w e = t) ∨ (e ∉ M ∧ (w e = 0 ∨ w e = 1)))
    (hdeg1 : ∀ U : Finset α, ∀ u ∈ U,
      (U.erase u |>.filter (fun v => s(u, v) ∉ M ∧ w s(u, v) = 1)).card ≤ b)
    (hdegM : ∀ U : Finset α, ∀ u ∈ U,
      (U.erase u |>.filter (fun v => s(u, v) ∈ M)).card ≤ 1) :
    ∀ (m : ℕ) (H : Finset α), H.card ≤ m →
      0 < mu H w z ∧
      (∀ u ∈ H,
        (H.erase u |>.filter (fun v => s(u, v) ∉ M ∧ w s(u, v) = 1)).card ≤ b - 1 →
        mu (H.erase u) w z / mu H w z ≤ r₁) ∧
      (∀ u ∈ H,
        (H.erase u |>.filter (fun v => s(u, v) ∈ M)).card = 0 →
        mu (H.erase u) w z / mu H w z ≤ rₜ) := by
  classical
  intro m
  induction m with
  | zero =>
    intro H hcard
    have hH : H = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hH
    exact ⟨by simp [mu_empty], fun u hu => absurd hu (notMem_empty _),
      fun u hu => absurd hu (notMem_empty _)⟩
  | succ m ih =>
    intro H hcard
    by_cases hH : H = ∅
    · subst hH
      exact ⟨by simp [mu_empty], fun u hu => absurd hu (notMem_empty _),
        fun u hu => absurd hu (notMem_empty _)⟩
    · have hstep : ∀ u ∈ H,
          let H' := H.erase u
          let d1 := (H'.filter (fun v => s(u, v) ∉ M ∧ w s(u, v) = 1)).card
          let dM := (H'.filter (fun v => s(u, v) ∈ M)).card
          0 < mu H' w z ∧
          mu H w z / mu H' w z ≥ z - (d1 : ℝ) * r₁ - (dM : ℝ) * t * rₜ := by
        intro u hu
        have hcard' : (H.erase u).card ≤ m := by
          have := card_erase_add_one hu; omega
        obtain ⟨hpos', hbd1', hbdM'⟩ := ih (H.erase u) hcard'
        refine ⟨hpos', ?_⟩
        rw [mu_eq_vertex_del w z hu, sub_div, mul_div_cancel_right₀ _ hpos'.ne', Finset.sum_div]
        have hsum_le :
            ∑ v ∈ H.erase u, w s(u, v) * mu ((H.erase u).erase v) w z / mu (H.erase u) w z ≤
            ((H.erase u).filter (fun v => s(u, v) ∉ M ∧ w s(u, v) = 1)).card * r₁ +
            ((H.erase u).filter (fun v => s(u, v) ∈ M)).card * (t * rₜ) := by
          have h1 : ∀ v ∈ H.erase u,
              w s(u, v) * mu ((H.erase u).erase v) w z / mu (H.erase u) w z ≤
              (if s(u, v) ∉ M ∧ w s(u, v) = 1 then r₁ else 0) +
              (if s(u, v) ∈ M then t * rₜ else 0) := by
            intro v hv
            rw [mul_div_assoc]
            rcases hw_vals s(u, v) with ⟨hM, hwt⟩ | ⟨hnM, hw0 | hw1⟩
            · have hMdeg0 : (((H.erase u).erase v).filter (fun y => s(v, y) ∈ M)).card = 0 := by
                have htot := hdegM H v (mem_of_mem_erase hv)
                have hu_in : u ∈ (H.erase v).filter (fun y => s(v, y) ∈ M) := by
                  rw [mem_filter, mem_erase]
                  exact ⟨⟨(mem_erase.mp hv).1.symm, hu⟩, by rwa [Sym2.eq_swap]⟩
                have hsub : ((H.erase u).erase v).filter (fun y => s(v, y) ∈ M) ⊆
                    ((H.erase v).filter (fun y => s(v, y) ∈ M)).erase u := by
                  intro y hy
                  simp only [mem_filter, mem_erase] at hy ⊢
                  exact ⟨hy.1.2.1, ⟨hy.1.1, hy.1.2.2⟩, hy.2⟩
                have hle := card_le_card hsub
                have hc := card_erase_add_one hu_in
                omega
              have hrat := hbdM' v hv hMdeg0
              simp only [hM, not_true_eq_false, false_and, ↓reduceIte, zero_add, hwt]
              exact mul_le_mul_of_nonneg_left hrat ht0
            · simp only [hnM, hw0, zero_mul, not_false_eq_true, true_and, zero_ne_one,
                ↓reduceIte, add_zero, le_refl]
            · have h1deg : (((H.erase u).erase v).filter
                  (fun y => s(v, y) ∉ M ∧ w s(v, y) = 1)).card ≤ b - 1 := by
                have htot := hdeg1 H v (mem_of_mem_erase hv)
                have hu_in : u ∈ (H.erase v).filter (fun y => s(v, y) ∉ M ∧ w s(v, y) = 1) := by
                  rw [mem_filter, mem_erase]
                  refine ⟨⟨(mem_erase.mp hv).1.symm, hu⟩, ?_, ?_⟩ <;> rwa [Sym2.eq_swap]
                have hsub : ((H.erase u).erase v).filter
                      (fun y => s(v, y) ∉ M ∧ w s(v, y) = 1) ⊆
                    ((H.erase v).filter (fun y => s(v, y) ∉ M ∧ w s(v, y) = 1)).erase u := by
                  intro y hy
                  simp only [mem_filter, mem_erase] at hy ⊢
                  exact ⟨hy.1.2.1, ⟨hy.1.1, hy.1.2.2⟩, hy.2⟩
                have hle := card_le_card hsub
                have hc := card_erase_add_one hu_in
                omega
              have hrat := hbd1' v hv h1deg
              simp only [hnM, hw1, one_mul, not_false_eq_true, and_self, ↓reduceIte, add_zero]
              exact hrat
          calc ∑ v ∈ H.erase u,
                w s(u, v) * mu ((H.erase u).erase v) w z / mu (H.erase u) w z
              ≤ ∑ v ∈ H.erase u,
                ((if s(u, v) ∉ M ∧ w s(u, v) = 1 then r₁ else 0) +
                 (if s(u, v) ∈ M then t * rₜ else 0)) :=
                Finset.sum_le_sum h1
            _ = _ := by
                rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite]
                simp [Finset.sum_const, nsmul_eq_mul]
        linarith
      obtain ⟨u0, hu0⟩ := Finset.nonempty_iff_ne_empty.mpr hH
      have hposH : 0 < mu H w z := by
        obtain ⟨hpos', hge⟩ := hstep u0 hu0
        have hd1 : (((H.erase u0).filter (fun v => s(u0, v) ∉ M ∧ w s(u0, v) = 1)).card : ℝ) ≤
            (b : ℝ) := by exact_mod_cast hdeg1 H u0 hu0
        have hdM : (((H.erase u0).filter (fun v => s(u0, v) ∈ M)).card : ℝ) ≤ 1 := by
          exact_mod_cast hdegM H u0 hu0
        have htr_nn : 0 ≤ t * rₜ := mul_nonneg ht0 hrt.le
        have hlb : z - (b : ℝ) * r₁ - t * rₜ ≤ mu H w z / mu (H.erase u0) w z := by
          nlinarith
        have hlb_pos : 0 < z - (b : ℝ) * r₁ - t * rₜ := by
          rw [hfp1]
          have : 1 / rₜ - t * rₜ = (1 - t * rₜ ^ 2) / rₜ := by field_simp
          rw [this]
          exact div_pos h1mt hrt
        have hdiv_pos : 0 < mu H w z / mu (H.erase u0) w z := lt_of_lt_of_le hlb_pos hlb
        exact (div_pos_iff_of_pos_right hpos').mp hdiv_pos
      refine ⟨hposH, ?_, ?_⟩
      · intro u hu hd1_le
        obtain ⟨hpos', hge⟩ := hstep u hu
        have hd1_r : (((H.erase u).filter (fun v => s(u, v) ∉ M ∧ w s(u, v) = 1)).card : ℝ) ≤
            (b : ℝ) - 1 := by
          have : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub hb1, Nat.cast_one]
          rw [← this]; exact_mod_cast hd1_le
        have hdM_r : (((H.erase u).filter (fun v => s(u, v) ∈ M)).card : ℝ) ≤ 1 := by
          exact_mod_cast hdegM H u hu
        have htr_nn : 0 ≤ t * rₜ := mul_nonneg ht0 hrt.le
        have hlb : 1 / r₁ ≤ mu H w z / mu (H.erase u) w z := by
          rw [← hfp2]; nlinarith
        rw [div_le_iff₀ hposH]
        have hmul := mul_le_mul_of_nonneg_right ((le_div_iff₀ hpos').mp hlb) hr1.le
        have hsimp : 1 / r₁ * mu (H.erase u) w z * r₁ = mu (H.erase u) w z := by
          have := hr1.ne'; field_simp
        linarith
      · intro u hu hdM0
        obtain ⟨hpos', hge⟩ := hstep u hu
        have hd1_r : (((H.erase u).filter (fun v => s(u, v) ∉ M ∧ w s(u, v) = 1)).card : ℝ) ≤
            (b : ℝ) := by exact_mod_cast hdeg1 H u hu
        have hlb : 1 / rₜ ≤ mu H w z / mu (H.erase u) w z := by
          rw [← hfp1, hdM0] at *; simp at hge; nlinarith
        rw [div_le_iff₀ hposH]
        have hmul := mul_le_mul_of_nonneg_right ((le_div_iff₀ hpos').mp hlb) hrt.le
        have hsimp : 1 / rₜ * mu (H.erase u) w z * rₜ = mu (H.erase u) w z := by
          have := hrt.ne'; field_simp
        linarith

private lemma mu_ratio_ge_inv_z {α : Type*} [DecidableEq α] {H : Finset α}
    (w : Sym2 α → ℝ) (z : ℝ) (hz : 0 < z) (hw : ∀ e, 0 ≤ w e)
    (hpos : ∀ S ⊆ H, 0 < mu S w z) {u : α} (hu : u ∈ H) :
    1 / z ≤ mu (H.erase u) w z / mu H w z := by
  have hposH : 0 < mu H w z := hpos H Subset.rfl
  have hposHu : 0 < mu (H.erase u) w z := hpos (H.erase u) (erase_subset u H)
  have hle : mu H w z ≤ z * mu (H.erase u) w z := by
    rw [mu_eq_vertex_del w z hu]
    have hsum_nn : 0 ≤ ∑ v ∈ H.erase u, w s(u, v) * mu ((H.erase u).erase v) w z := by
      refine Finset.sum_nonneg (fun v _ => mul_nonneg (hw _) ?_)
      exact (hpos _ (Subset.trans (erase_subset v _) (erase_subset u H))).le
    linarith
  rw [div_le_div_iff₀ hz hposH]
  linarith

private lemma mu_ratio_ge_qmin {α : Type*} [DecidableEq α] {V : Finset α}
    (b : ℕ) (w : Sym2 α → ℝ) (z : ℝ) (hz : 0 < z) (hxb : 0 < z ^ 2 - (b : ℝ))
    (hw : ∀ e, 0 ≤ w e) (hpos : ∀ S ⊆ V, 0 < mu S w z)
    {u : α} (hu : u ∈ V)
    (hdeg : (V.erase u |>.filter (fun v => w s(u, v) = 1)).card = b) :
    z / (z ^ 2 - (b : ℝ)) ≤ mu (V.erase u) w z / mu V w z := by
  classical
  have hposV : 0 < mu V w z := hpos V Subset.rfl
  have hposVu : 0 < mu (V.erase u) w z := hpos (V.erase u) (erase_subset u V)
  have hdiv : mu V w z / mu (V.erase u) w z ≤ z - (b : ℝ) / z := by
    rw [mu_eq_vertex_del w z hu, sub_div, mul_div_cancel_right₀ _ hposVu.ne', Finset.sum_div]
    have hsum_ge : (b : ℝ) / z ≤
        ∑ v ∈ V.erase u, w s(u, v) * mu ((V.erase u).erase v) w z / mu (V.erase u) w z := by
      have hfilt : (b : ℝ) / z =
          ∑ v ∈ (V.erase u).filter (fun v => w s(u, v) = 1), (1 / z) := by
        rw [Finset.sum_const, nsmul_eq_mul, hdeg]; ring
      rw [hfilt]
      calc ∑ v ∈ (V.erase u).filter (fun v => w s(u, v) = 1), (1 / z)
          ≤ ∑ v ∈ (V.erase u).filter (fun v => w s(u, v) = 1),
              w s(u, v) * mu ((V.erase u).erase v) w z / mu (V.erase u) w z := by
            refine Finset.sum_le_sum (fun v hv => ?_)
            have hv' := (mem_filter.mp hv).1
            have hw1 := (mem_filter.mp hv).2
            rw [hw1, one_mul]
            exact mu_ratio_ge_inv_z w z hz hw (fun S hS => hpos S (Subset.trans hS (erase_subset u V))) hv'
        _ ≤ ∑ v ∈ V.erase u,
              w s(u, v) * mu ((V.erase u).erase v) w z / mu (V.erase u) w z := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun v _ _ => ?_)
            exact div_nonneg (mul_nonneg (hw _)
              (hpos _ (Subset.trans (erase_subset v _) (erase_subset u V))).le) hposVu.le
    linarith
  have h1 : z - (b : ℝ) / z = (z ^ 2 - (b : ℝ)) / z := by field_simp
  rw [h1] at hdiv
  rw [div_le_div_iff₀ hxb hposV]
  have h2 := (div_le_div_iff₀ hposVu hz).mp hdiv
  linarith

/-! ### Section 4: Edge-term lower bound E(e, t) ≥ (b - 1) / (s^2 - t) -/

private lemma poly_B2_0 {b s : ℝ} (hb : 2 ≤ b) (hs : 4 * b / 3 ≤ s) :
    0 ≤ (s + b) ^ 2 * (s + 2 - b) - b * (s + 1) ^ 2 := by
  have hB : 0 ≤ b - 2 := by linarith
  have hw : 0 ≤ 3 * s - 4 * b := by linarith
  have hid : 27 * ((s + b) ^ 2 * (s + 2 - b) - b * (s + 1) ^ 2) =
      842 + 288 * (3 * s - 4 * b) + 30 * (3 * s - 4 * b) ^ 2 + (3 * s - 4 * b) ^ 3 +
      873 * (b - 2) + 222 * (b - 2) * (3 * s - 4 * b) +
      12 * (b - 2) * (3 * s - 4 * b) ^ 2 + 228 * (b - 2) ^ 2 +
      39 * (b - 2) ^ 2 * (3 * s - 4 * b) + (b - 2) ^ 3 := by ring
  have hnn : 0 ≤ 842 + 288 * (3 * s - 4 * b) + 30 * (3 * s - 4 * b) ^ 2 + (3 * s - 4 * b) ^ 3 +
      873 * (b - 2) + 222 * (b - 2) * (3 * s - 4 * b) +
      12 * (b - 2) * (3 * s - 4 * b) ^ 2 + 228 * (b - 2) ^ 2 +
      39 * (b - 2) ^ 2 * (3 * s - 4 * b) + (b - 2) ^ 3 := by positivity
  linarith

private lemma poly_B2_1 {b s : ℝ} (hb : 2 ≤ b) (hs : 4 * b / 3 ≤ s) :
    0 ≤ s * (s + b) * (2 * s + 2 * b + 1) - (s + b) ^ 3 - b * s * (s + 1) := by
  have hB : 0 ≤ b - 2 := by linarith
  have hw : 0 ≤ 3 * s - 4 * b := by linarith
  have hid : 27 * (s * (s + b) * (2 * s + 2 * b + 1) - (s + b) ^ 3 - b * s * (s + 1)) =
      200 + 204 * (3 * s - 4 * b) + 27 * (3 * s - 4 * b) ^ 2 + (3 * s - 4 * b) ^ 3 +
      204 * (b - 2) + 180 * (b - 2) * (3 * s - 4 * b) +
      12 * (b - 2) * (3 * s - 4 * b) ^ 2 + 54 * (b - 2) ^ 2 +
      39 * (b - 2) ^ 2 * (3 * s - 4 * b) + (b - 2) ^ 3 := by ring
  have hnn : 0 ≤ 200 + 204 * (3 * s - 4 * b) + 27 * (3 * s - 4 * b) ^ 2 + (3 * s - 4 * b) ^ 3 +
      204 * (b - 2) + 180 * (b - 2) * (3 * s - 4 * b) +
      12 * (b - 2) * (3 * s - 4 * b) ^ 2 + 54 * (b - 2) ^ 2 +
      39 * (b - 2) ^ 2 * (3 * s - 4 * b) + (b - 2) ^ 3 := by positivity
  linarith

private lemma edge_term_lower_bound {b s t x z p q r : ℝ}
    (hb : 2 ≤ b) (hs : 4 * b / 3 ≤ s) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hx_def : x = (s + b) ^ 2 * (s + t) / (s * (s + 1)))
    (hz_pos : 0 < z) (hz_sq : z ^ 2 = x)
    (hp_lo : z / (x - b) ≤ p) (hq_lo : z / (x - b) ≤ q)
    (hp_hi : p ≤ (s + b) / (s * z)) (hq_hi : q ≤ (s + b) / (s * z))
    (_hr_nn : 0 ≤ r) (hr_le : r ≤ p * q) :
    0 < 1 - t * r ∧
    (b - 1) / (s ^ 2 - t) ≤ (z / (2 * (s + t)) * (p + q) - r) / (1 - t * r) := by
  have hs_pos : 0 < s := by linarith
  have hsb_pos : 0 < s + b := by linarith
  have hst_pos : 0 < s + t := by linarith
  have hs1_pos : 0 < s + 1 := by linarith
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs1_ne : s + 1 ≠ 0 := hs1_pos.ne'
  have hst_ne : s + t ≠ 0 := hst_pos.ne'
  have hz_ne : z ≠ 0 := hz_pos.ne'
  have hx_mul : x * (s * (s + 1)) = (s + b) ^ 2 * (s + t) := by
    rw [hx_def]; field_simp
  have hz_mul : z ^ 2 * (s * (s + 1)) = (s + b) ^ 2 * (s + t) := by
    rw [hz_sq]; exact hx_mul
  have hxb_pos : 0 < x - b := by
    rw [sub_pos, hx_def, lt_div_iff₀ (mul_pos hs_pos hs1_pos)]
    have hdiff : (s + b) ^ 2 * (s + t) - b * (s * (s + 1)) =
        s ^ 3 + b ^ 2 * s + t * (s + b) ^ 2 + b * s * (s - 1) := by ring
    have hs1' : 0 < s - 1 := by linarith
    have : 0 < s ^ 3 + b ^ 2 * s + t * (s + b) ^ 2 + b * s * (s - 1) := by positivity
    linarith
  have hxb_ne : x - b ≠ 0 := hxb_pos.ne'
  have hrₜ_pos : 0 < (s + b) / (s * z) := div_pos hsb_pos (mul_pos hs_pos hz_pos)
  have hqmin_pos : 0 < z / (x - b) := div_pos hz_pos hxb_pos
  have hp_pos : 0 < p := lt_of_lt_of_le hqmin_pos hp_lo
  have hq_pos : 0 < q := lt_of_lt_of_le hqmin_pos hq_lo
  have hrt2 : ((s + b) / (s * z)) ^ 2 = (s + 1) / (s * (s + t)) := by
    rw [div_pow, mul_pow, div_eq_div_iff (by positivity) (by positivity)]
    nlinarith [hz_mul]
  have h1mt_eq : 1 - t * ((s + b) / (s * z)) ^ 2 = (s ^ 2 - t) / (s * (s + t)) := by
    rw [hrt2]; field_simp; ring
  have hs2t_pos : 0 < s ^ 2 - t := by nlinarith
  have h1mt_pos : 0 < 1 - t * ((s + b) / (s * z)) ^ 2 := by
    rw [h1mt_eq]; positivity
  have hpq_le : p * q ≤ ((s + b) / (s * z)) ^ 2 := by
    rw [sq]; exact mul_le_mul hp_hi hq_hi hq_pos.le hrₜ_pos.le
  have h1tpq_pos : 0 < 1 - t * (p * q) := by nlinarith
  have h1tr_pos : 0 < 1 - t * r := by nlinarith
  refine ⟨h1tr_pos, ?_⟩
  have h2lrt : 2 * (z / (2 * (s + t))) * ((s + b) / (s * z)) = (s + b) / (s * (s + t)) := by
    field_simp
  have h1m2ltrt_eq : 1 - 2 * (z / (2 * (s + t))) * t * ((s + b) / (s * z)) =
      (s ^ 2 - t * b) / (s * (s + t)) := by
    have hmul : 2 * (z / (2 * (s + t))) * t * ((s + b) / (s * z)) =
        t * (s + b) / (s * (s + t)) := by field_simp
    rw [hmul]; field_simp; ring
  have h1m2ltrt_pos : 0 < 1 - 2 * (z / (2 * (s + t))) * t * ((s + b) / (s * z)) := by
    rw [h1m2ltrt_eq]
    have : 0 < s ^ 2 - t * b := by nlinarith
    positivity
  -- Step 1: replace r by p * q
  have hstep1 : (z / (2 * (s + t)) * (p + q) - p * q) / (1 - t * (p * q)) ≤
      (z / (2 * (s + t)) * (p + q) - r) / (1 - t * r) := by
    rw [div_le_div_iff₀ h1tpq_pos h1tr_pos]
    have hlam_pos : 0 < z / (2 * (s + t)) := div_pos hz_pos (by linarith)
    have hpq_sum : p + q ≤ 2 * ((s + b) / (s * z)) := by linarith
    have hmul_le := mul_le_mul_of_nonneg_left hpq_sum (mul_nonneg ht0 hlam_pos.le)
    have hfactor : 0 ≤ 1 - t * (z / (2 * (s + t))) * (p + q) := by linarith
    have hdiff : (z / (2 * (s + t)) * (p + q) - r) * (1 - t * (p * q)) -
        (z / (2 * (s + t)) * (p + q) - p * q) * (1 - t * r) =
        (p * q - r) * (1 - t * (z / (2 * (s + t))) * (p + q)) := by ring
    have hprod_nn : 0 ≤ (p * q - r) * (1 - t * (z / (2 * (s + t))) * (p + q)) :=
      mul_nonneg (by linarith) hfactor
    linarith
  -- Step 2: value at (rₜ, rₜ)
  have hF_eq : (2 * (z / (2 * (s + t))) * ((s + b) / (s * z)) - ((s + b) / (s * z)) ^ 2) /
      (1 - t * ((s + b) / (s * z)) ^ 2) = (b - 1) / (s ^ 2 - t) := by
    rw [h2lrt, h1mt_eq, hrt2]
    have hs2t_ne : s ^ 2 - t ≠ 0 := hs2t_pos.ne'
    field_simp
    ring
  -- Step 3: B2 ≥ 0
  have hB2_nn : 0 ≤ (z / (x - b) + (s + b) / (s * z)) -
      2 * (z / (2 * (s + t))) * (1 + t * (z / (x - b)) * ((s + b) / (s * z))) := by
    have hP0_pos : 0 ≤ (s + b) ^ 2 * (s + 2 - b) - b * (s + 1) ^ 2 := poly_B2_0 hb hs
    have hP1_pos : 0 ≤ s * (s + b) * (2 * s + 2 * b + 1) - (s + b) ^ 3 - b * s * (s + 1) :=
      poly_B2_1 hb hs
    have hP_nn : 0 ≤ s * (s + 1) * (s + b) * (2 * s + 2 * b + t) -
        (s + b) ^ 3 * (s + t) - b * s * (s + 1) ^ 2 := by
      have haff : s * (s + 1) * (s + b) * (2 * s + 2 * b + t) -
          (s + b) ^ 3 * (s + t) - b * s * (s + 1) ^ 2 =
          (1 - t) * s * ((s + b) ^ 2 * (s + 2 - b) - b * (s + 1) ^ 2) +
          t * (s + 1) * (s * (s + b) * (2 * s + 2 * b + 1) - (s + b) ^ 3 - b * s * (s + 1)) := by
        ring
      rw [haff]
      exact add_nonneg (mul_nonneg (mul_nonneg (by linarith) hs_pos.le) hP0_pos)
        (mul_nonneg (mul_nonneg ht0 hs1_pos.le) hP1_pos)
    have h1 : (z / (x - b) + (s + b) / (s * z)) -
        2 * (z / (2 * (s + t))) * (1 + t * (z / (x - b)) * ((s + b) / (s * z))) =
        (z * (s * z) * (s + t) + (s + b) * (x - b) * (s + t) -
          z * (s * z) * (x - b) - t * z * (s + b) * z) / (z * (x - b) * s * (s + t)) := by
      field_simp; ring
    rw [h1]
    refine div_nonneg ?_ (by positivity)
    have hstep_a : (z * (s * z) * (s + t) + (s + b) * (x - b) * (s + t) -
          z * (s * z) * (x - b) - t * z * (s + b) * z) * (s * (s + 1) ^ 2) =
        (s + b) * (s * (s + 1) * (s + b) * (2 * s + 2 * b + t) -
          (s + b) ^ 3 * (s + t) - b * s * (s + 1) ^ 2) * (s + t) := by
      have hre : z * (s * z) * (s + t) + (s + b) * (x - b) * (s + t) -
            z * (s * z) * (x - b) - t * z * (s + b) * z =
          x * (s * (s + t) - s * (x - b) - t * (s + b)) + (s + b) * (x - b) * (s + t) := by
        have : z * (s * z) = s * z ^ 2 := by ring
        have : t * z * (s + b) * z = t * (s + b) * z ^ 2 := by ring
        rw [← hz_sq]; ring
      rw [hre, hx_def]
      field_simp
      ring
    have hpos_rhs : 0 ≤ (s + b) * (s * (s + 1) * (s + b) * (2 * s + 2 * b + t) -
        (s + b) ^ 3 * (s + t) - b * s * (s + 1) ^ 2) * (s + t) := by positivity
    have hpos_den : 0 < s * (s + 1) ^ 2 := by positivity
    exact nonneg_of_mul_nonneg_left (by linarith [hstep_a, hpos_rhs]) hpos_den
  -- Step 4: bilinear positivity identity
  have hstep2 : (2 * (z / (2 * (s + t))) * ((s + b) / (s * z)) - ((s + b) / (s * z)) ^ 2) /
      (1 - t * ((s + b) / (s * z)) ^ 2) ≤
      (z / (2 * (s + t)) * (p + q) - p * q) / (1 - t * (p * q)) := by
    rw [div_le_div_iff₀ h1mt_pos h1tpq_pos]
    set lam := z / (2 * (s + t))
    set rₜ := (s + b) / (s * z)
    set qmin := z / (x - b)
    have h1 : 0 ≤ (rₜ - p) + (rₜ - q) := by linarith
    have h2 : 0 ≤ (rₜ - p) * (q - qmin) + (rₜ - q) * (p - qmin) :=
      add_nonneg (mul_nonneg (by linarith) (by linarith))
        (mul_nonneg (by linarith) (by linarith))
    have hnn : 0 ≤ ((rₜ - p) + (rₜ - q)) / 2 * ((qmin + rₜ) - 2 * lam * (1 + t * qmin * rₜ)) +
        ((rₜ - p) * (q - qmin) + (rₜ - q) * (p - qmin)) / 2 * (1 - 2 * lam * t * rₜ) :=
      add_nonneg (mul_nonneg (div_nonneg h1 zero_le_two) hB2_nn)
        (mul_nonneg (div_nonneg h2 zero_le_two) h1m2ltrt_pos.le)
    clear_value lam rₜ qmin
    have hbilin :
        (lam * (p + q) - p * q) * (1 - t * rₜ ^ 2) - (2 * lam * rₜ - rₜ ^ 2) * (1 - t * (p * q)) =
        ((rₜ - p) + (rₜ - q)) / 2 * ((qmin + rₜ) - 2 * lam * (1 + t * qmin * rₜ)) +
        ((rₜ - p) * (q - qmin) + (rₜ - q) * (p - qmin)) / 2 * (1 - 2 * lam * t * rₜ) := by
      ring
    linarith
  linarith

/-! ### Section 5: Interpolation derivative and Fundamental Theorem of Calculus -/

private lemma hasDerivAt_mu_linear {α : Type*} [DecidableEq α] (V : Finset α)
    (w0 : Sym2 α → ℝ) (M : Finset (Sym2 α))
    (hM_sub : ∀ e ∈ M, e ∈ pairsOn V)
    (_hM_match : IsMatching M)
    (z : ℝ → ℝ) (t z' : ℝ) (hz : HasDerivAt z z' t) :
    HasDerivAt (fun τ => mu V (fun e => if e ∈ M then τ else w0 e) (z τ))
      (z' * (∑ u ∈ V, mu (V.erase u) (fun e => if e ∈ M then t else w0 e) (z t)) -
       ∑ e ∈ M, mu (V.filter (fun x => x ∉ e)) (fun e' => if e' ∈ M then t else w0 e') (z t)) t := by
  classical
  set wt : ℝ → Sym2 α → ℝ := fun τ e => if e ∈ M then τ else w0 e
  -- Differentiate term-by-term
  have hterm : ∀ E ∈ matchings V,
      HasDerivAt
        (fun τ => (-1 : ℝ) ^ E.card * (∏ e ∈ E, wt τ e) * (z τ) ^ (V.card - 2 * E.card))
        ((-1 : ℝ) ^ E.card * (∏ e ∈ E, wt t e) *
            ((V.card - 2 * E.card : ℕ) * (z t) ^ (V.card - 2 * E.card - 1) * z') +
         (-1 : ℝ) ^ E.card * (∑ e ∈ E ∩ M, ∏ e' ∈ E.erase e, wt t e') *
            (z t) ^ (V.card - 2 * E.card)) t := by
    intro E _
    have hprod_split : ∀ (S : Finset (Sym2 α)) (f : Sym2 α → ℝ),
        ∏ e ∈ S, f e = (∏ e ∈ S \ M, f e) * (∏ e ∈ S ∩ M, f e) := by
      intro S f
      rw [← Finset.prod_union (disjoint_sdiff_inter S M), sdiff_union_inter]
    have hprod_eq : (fun τ => ∏ e ∈ E, wt τ e) =
        fun τ => (∏ e ∈ E \ M, w0 e) * τ ^ (E ∩ M).card := by
      ext τ
      rw [hprod_split E (wt τ)]
      congr 1
      · refine Finset.prod_congr rfl (fun e he => ?_)
        simp [wt, (mem_sdiff.mp he).2]
      · calc ∏ e ∈ E ∩ M, wt τ e = ∏ _e ∈ E ∩ M, τ :=
              Finset.prod_congr rfl (fun e he => by simp [wt, (mem_inter.mp he).2])
          _ = τ ^ (E ∩ M).card := Finset.prod_const τ
    have hprod_deriv : HasDerivAt (fun τ => ∏ e ∈ E, wt τ e)
        (∑ e ∈ E ∩ M, ∏ e' ∈ E.erase e, wt t e') t := by
      rw [hprod_eq]
      have hd := (hasDerivAt_pow (E ∩ M).card t).const_mul (∏ e ∈ E \ M, w0 e)
      refine hd.congr_deriv ?_
      by_cases hEM : (E ∩ M).card = 0
      · have hE0 : E ∩ M = ∅ := card_eq_zero.mp hEM
        simp [hE0]
      · have hconst : ∀ e ∈ E ∩ M, ∏ e' ∈ E.erase e, wt t e' =
            (∏ e' ∈ E \ M, w0 e') * t ^ ((E ∩ M).card - 1) := by
          intro e he
          have heM : e ∈ M := (mem_inter.mp he).2
          rw [hprod_split (E.erase e) (wt t)]
          have hsdiff : (E.erase e) \ M = E \ M := by
            ext x; simp only [mem_sdiff, mem_erase]
            constructor
            · rintro ⟨⟨_, hxE⟩, hxM⟩; exact ⟨hxE, hxM⟩
            · rintro ⟨hxE, hxM⟩; exact ⟨⟨fun h => hxM (h ▸ heM), hxE⟩, hxM⟩
          have hinter : (E.erase e) ∩ M = (E ∩ M).erase e := by
            ext x; simp only [mem_inter, mem_erase]; tauto
          rw [hsdiff, hinter]
          congr 1
          · refine Finset.prod_congr rfl (fun x hx => ?_)
            simp [wt, (mem_sdiff.mp hx).2]
          · calc ∏ x ∈ (E ∩ M).erase e, wt t x
                = ∏ _x ∈ (E ∩ M).erase e, t :=
                  Finset.prod_congr rfl (fun x hx => by simp [wt, (mem_inter.mp (mem_of_mem_erase hx)).2])
              _ = t ^ ((E ∩ M).erase e).card := Finset.prod_const t
              _ = t ^ ((E ∩ M).card - 1) := by rw [card_erase_of_mem he]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        ring
    have hzpow : HasDerivAt (fun τ => (z τ) ^ (V.card - 2 * E.card))
        ((V.card - 2 * E.card : ℕ) * (z t) ^ (V.card - 2 * E.card - 1) * z') t :=
      hz.pow (V.card - 2 * E.card)
    have hmul1 := hprod_deriv.const_mul ((-1 : ℝ) ^ E.card)
    have hmul2 := hmul1.mul hzpow
    refine hmul2.congr_deriv ?_
    ring
  have hsum := HasDerivAt.fun_sum hterm
  refine hsum.congr_deriv ?_
  rw [Finset.sum_add_distrib]
  -- Part A: z'-term matches z' * ∑ u ∈ V, mu (V.erase u) (wt t) (z t)
  have hPartA :
      ∑ E ∈ matchings V, (-1 : ℝ) ^ E.card * (∏ e ∈ E, wt t e) *
        ((V.card - 2 * E.card : ℕ) * (z t) ^ (V.card - 2 * E.card - 1) * z') =
      z' * ∑ u ∈ V, mu (V.erase u) (wt t) (z t) := by
    have h1 : ∑ E ∈ matchings V, (-1 : ℝ) ^ E.card * (∏ e ∈ E, wt t e) *
        ((V.card - 2 * E.card : ℕ) * (z t) ^ (V.card - 2 * E.card - 1) * z') =
        z' * ∑ E ∈ matchings V, ∑ u ∈ V,
          if ∀ e ∈ E, u ∉ e then
            (-1 : ℝ) ^ E.card * (∏ e ∈ E, wt t e) * (z t) ^ (V.card - 2 * E.card - 1)
          else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun E hE => ?_)
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        uncovered_card_eq hE]
      ring
    rw [h1, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl (fun u hu => ?_)
    rw [← Finset.sum_filter, matchings_filter_not_mem_vertex]
    unfold mu
    refine Finset.sum_congr rfl (fun E hE => ?_)
    have hle : 2 * E.card ≤ (V.erase u).card := two_mul_card_le hE
    have hcard : V.card = (V.erase u).card + 1 := (card_erase_add_one hu).symm
    have hexp : V.card - 2 * E.card - 1 = (V.erase u).card - 2 * E.card := by omega
    rw [hexp]
  -- Part B: edge-weight derivative matches - ∑ e ∈ M, mu (V.filter (· ∉ e)) (wt t) (z t)
  have hPartB :
      ∑ E ∈ matchings V, (-1 : ℝ) ^ E.card * (∑ e ∈ E ∩ M, ∏ e' ∈ E.erase e, wt t e') *
        (z t) ^ (V.card - 2 * E.card) =
      - ∑ e ∈ M, mu (V.filter (fun x => x ∉ e)) (wt t) (z t) := by
    have h1 : ∑ E ∈ matchings V, (-1 : ℝ) ^ E.card * (∑ e ∈ E ∩ M, ∏ e' ∈ E.erase e, wt t e') *
        (z t) ^ (V.card - 2 * E.card) =
        ∑ E ∈ matchings V, ∑ e ∈ M,
          if e ∈ E then
            (-1 : ℝ) ^ E.card * (∏ e' ∈ E.erase e, wt t e') * (z t) ^ (V.card - 2 * E.card)
          else 0 := by
      refine Finset.sum_congr rfl (fun E _ => ?_)
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_filter]
      have hEM : M.filter (fun e => e ∈ E) = E ∩ M := by
        ext x; simp [and_comm]
      rw [hEM]
    rw [h1, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun e heM => ?_)
    rw [← Finset.sum_filter]
    have he_pair := mem_pairsOn.mp (hM_sub e heM)
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he_pair.1
      have hu : u ∈ V := he_pair.2 u (by simp)
      have hv : v ∈ V := he_pair.2 v (by simp)
      have hfiltV : V.filter (fun x => x ∉ s(u, v)) = (V.erase u).erase v := by
        ext x
        simp only [mem_filter, Sym2.mem_iff, not_or, mem_erase]
        tauto
      rw [hfiltV, matchings_filter_mem_edge hu hv huv, Finset.sum_image]
      · unfold mu
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun E' hE' => ?_)
        have hnot := (insert_mem_matchings_iff hu hv huv hE').2
        have hcard_ins : (insert s(u, v) E').card = E'.card + 1 := card_insert_of_notMem hnot
        have hc1 : V.card = (V.erase u).card + 1 := (card_erase_add_one hu).symm
        have hc2 : (V.erase u).card = ((V.erase u).erase v).card + 1 :=
          (card_erase_add_one (mem_erase.mpr ⟨huv.symm, hv⟩)).symm
        have hexp : V.card - 2 * (E'.card + 1) = ((V.erase u).erase v).card - 2 * E'.card := by
          omega
        rw [hcard_ins, hexp, erase_insert hnot, pow_succ]
        ring
      · intro E₁ h₁ E₂ h₂ hEq
        have hn1 := (insert_mem_matchings_iff hu hv huv h₁).2
        have hn2 := (insert_mem_matchings_iff hu hv huv h₂).2
        have := congrArg (fun S => S.erase s(u, v)) hEq
        simpa [erase_insert hn1, erase_insert hn2] using this
  rw [hPartA, hPartB]
  ring

/-! ### Section 5b: Bipartite graph setup and interpolation theorem -/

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

private lemma rook_sum_eq_mu {n l : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (∑ σ : Equiv.Perm (Fin n), ∑ S : Finset (Fin n),
      ((∏ i ∈ S, ((M (σ i) i : ℝ) - 1)) / (n - S.card).factorial / (l : ℝ) ^ n) *
        (Real.exp (-x) * x ^ (n - S.card))) =
    (Real.exp (-x) / (l : ℝ) ^ n) *
      mu (Finset.univ : Finset (Fin n ⊕ Fin n)) (matWeight M) (Real.sqrt x) := by
  classical
  -- Map (σ, S) to the bipartite matching E = S.image (fun j => s(inl (σ j), inr j))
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
  -- Reindex double sum over Equiv.Perm (Fin n) × Finset (Fin n), then fiberwise over matchings univ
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
  -- Check whether E is bipartite (every edge connects inl to inr)
  by_cases hbip : ∀ e ∈ E, ∃ i j : Fin n, e = s(Sum.inl i, Sum.inr j)
  · -- Compute fiber cardinality = (n - E.card)!
    have hterm_eq : ∀ p ∈ Finset.univ.filter (fun p => toM p = E),
        ((∏ i ∈ p.2, ((M (p.1 i) i : ℝ) - 1)) / (n - p.2.card).factorial / (l : ℝ) ^ n) *
          (Real.exp (-x) * x ^ (n - p.2.card)) =
        (((-1 : ℝ) ^ E.card * (∏ e ∈ E, matWeight M e)) / (n - E.card).factorial / (l : ℝ) ^ n) *
          (Real.exp (-x) * x ^ (n - E.card)) := by
      intro p hp
      have hpE : toM p = E := (mem_filter.mp hp).2
      have hpc : p.2.card = E.card := by rw [← htoM_card, hpE]
      rw [htoM_prod, hpE, hpc]
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
    -- Show fiber card = (n - E.card)!
    have hfiber_card : (Finset.univ.filter (fun p : Equiv.Perm (Fin n) × Finset (Fin n) =>
        toM p = E)).card = (n - E.card).factorial := by
      -- Build the right-set S₀ and left-set L₀ and the partial bijection f : S₀ ≃ L₀ from E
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
      -- Bijection between E and S₀ (and E and L₀)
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
      -- Define equivalence between fiber and Equiv (↑S₀ᶜ) (↑L₀ᶜ)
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
      -- Map any equivalence e : {j // j ∉ S₀} ≃ {i // i ∉ L₀} to a permutation σ ∈ fiber
      have hcard_compl : Fintype.card {j : Fin n // j ∉ S₀} = n - E.card := by
        rw [← hS₀_card]
        have := Fintype.card_subtype_compl (fun j : Fin n => j ∈ S₀)
        simp only [Fintype.card_fin, Fintype.card_coe] at this
        exact this
      have hcard_complL : Fintype.card {i : Fin n // i ∉ L₀} = n - E.card := by
        rw [← hL₀_card]
        have := Fintype.card_subtype_compl (fun i : Fin n => i ∈ L₀)
        simp only [Fintype.card_fin, Fintype.card_coe] at this
        exact this
      let e_compl : {j : Fin n // j ∉ S₀} ≃ {i : Fin n // i ∉ L₀} :=
        Fintype.equivOfCardEq (hcard_compl.trans hcard_complL.symm)
      -- Biject Equiv.Perm {j : Fin n // j ∉ S₀} with our fiber!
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
          ext e
          simp only [toM, mem_image]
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
          apply Equiv.ext
          rintro ⟨j, hj⟩
          have hj_eq : mkPerm ρ₁ j = mkPerm ρ₂ j := congrArg (fun σ => σ j) hp
          simp only [mkPerm, Equiv.coe_fn_mk, hj, ↓reduceDIte] at hj_eq
          have hsub : e_compl (ρ₁ ⟨j, hj⟩) = e_compl (ρ₂ ⟨j, hj⟩) := Subtype.ext hj_eq
          exact e_compl.injective hsub
        · intro ⟨σ, S⟩ hp
          have htoE : toM (σ, S) = E := (mem_filter.mp hp).2
          have hS_eq : S = S₀ := by
            ext j
            simp only [S₀, mem_filter, mem_univ, true_and]
            constructor
            · intro hj
              exact ⟨σ j, htoE ▸ mem_image_of_mem _ hj⟩
            · rintro ⟨i, hiE⟩
              rw [← htoE] at hiE
              rcases mem_image.mp hiE with ⟨j', hj', hEq⟩
              rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact Sum.inr.inj h2 ▸ hj'
              · exact absurd h1 (by simp)
          subst hS_eq
          have hσ_on_S : ∀ j (hj : j ∈ S₀), σ j = f₀ j hj := by
            intro j hj
            have hmem : s(Sum.inl (σ j), Sum.inr j) ∈ E := htoE ▸ mem_image_of_mem _ hj
            exact huniq_i j (σ j) (f₀ j hj) hmem (hf₀_mem j hj)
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
              left_inv := fun x => by
                ext; simp [Equiv.apply_symm_apply]
              right_inv := fun y => by
                apply e_compl.injective; ext; simp [Equiv.apply_symm_apply] }
          refine ⟨ρ, mem_univ ρ, Prod.ext ?_ rfl⟩
          ext j
          by_cases hj : j ∈ S₀
          · simp [mkPerm, hj, hσ_on_S j hj]
          · simp [mkPerm, hj, ρ]
      rw [hcard_eq, Fintype.card_perm, hcard_compl]
    rw [hfiber_card]
    have hfac_ne : ((n - E.card).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp
  · -- Non-bipartite E: fiber is empty AND product of matWeight is 0
    have hprod0 : ∏ e ∈ E, matWeight M e = 0 := by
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
      intro e he
      rw [← hpE] at he
      rcases mem_image.mp he with ⟨j, _, rfl⟩
      exact ⟨p.1 j, j, rfl⟩
    rw [hfilt_empty, hprod0]
    simp

private lemma regular_diff_perm {n k : ℕ} {A B : Matrix (Fin n) (Fin n) ℕ}
    (hA : A ∈ regular n k) (hB : B ∈ regular n (k + 1)) (hAB : ∀ i j, A i j ≤ B i j) :
    ∃ ρ : Equiv.Perm (Fin n), ∀ i j, B i j = A i j + if ρ j = i then 1 else 0 := by
  classical
  obtain ⟨hA01, hArow, hAcol⟩ := hA
  obtain ⟨hB01, hBrow, hBcol⟩ := hB
  have hcol_sum : ∀ j, ∑ i : Fin n, (B i j - A i j) = 1 := by
    intro j
    have h1 : ∑ i : Fin n, (B i j - A i j) + ∑ i : Fin n, A i j = ∑ i : Fin n, B i j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hAB i j))
    rw [hAcol j, hBcol j] at h1; omega
  have hrow_sum : ∀ i, ∑ j : Fin n, (B i j - A i j) = 1 := by
    intro i
    have h1 : ∑ j : Fin n, (B i j - A i j) + ∑ j : Fin n, A i j = ∑ j : Fin n, B i j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => Nat.sub_add_cancel (hAB i j))
    rw [hArow i, hBrow i] at h1; omega
  have hdiff01 : ∀ i j, B i j - A i j ≤ 1 := fun i j => by have := hB01 i j; omega
  have hcol_uniq : ∀ j, ∃! i, B i j - A i j = 1 := by
    intro j
    have hne : ∃ i ∈ (Finset.univ : Finset (Fin n)), B i j - A i j ≠ 0 := by
      by_contra hall
      push Not at hall
      have := Finset.sum_eq_zero hall
      rw [hcol_sum j] at this; omega
    obtain ⟨i₀, _, hi₀⟩ := hne
    have hi₀1 : B i₀ j - A i₀ j = 1 := by have := hdiff01 i₀ j; omega
    refine ⟨i₀, hi₀1, fun i hi => ?_⟩
    by_contra hne'
    have hle := Finset.add_le_sum (f := fun x => B x j - A x j)
      (fun x _ => Nat.zero_le _) (mem_univ i₀) (mem_univ i) (Ne.symm hne')
    rw [hcol_sum j, hi₀1, hi] at hle; omega
  have hrow_uniq : ∀ i, ∃! j, B i j - A i j = 1 := by
    intro i
    have hne : ∃ j ∈ (Finset.univ : Finset (Fin n)), B i j - A i j ≠ 0 := by
      by_contra hall
      push Not at hall
      have := Finset.sum_eq_zero hall
      rw [hrow_sum i] at this; omega
    obtain ⟨j₀, _, hj₀⟩ := hne
    have hj₀1 : B i j₀ - A i j₀ = 1 := by have := hdiff01 i j₀; omega
    refine ⟨j₀, hj₀1, fun j hj => ?_⟩
    by_contra hne'
    have hle := Finset.add_le_sum (f := fun x => B i x - A i x)
      (fun x _ => Nat.zero_le _) (mem_univ j₀) (mem_univ j) (Ne.symm hne')
    rw [hrow_sum i, hj₀1, hj] at hle; omega
  let f : Fin n → Fin n := fun j => Classical.choose (hcol_uniq j)
  have hf : ∀ j, B (f j) j - A (f j) j = 1 := fun j => (Classical.choose_spec (hcol_uniq j)).1
  let g : Fin n → Fin n := fun i => Classical.choose (hrow_uniq i)
  have hg : ∀ i, B i (g i) - A i (g i) = 1 := fun i => (Classical.choose_spec (hrow_uniq i)).1
  refine ⟨⟨f, g, fun j => (Classical.choose_spec (hrow_uniq (f j))).2 j (hf j) |>.symm,
    fun i => (Classical.choose_spec (hcol_uniq (g i))).2 i (hg i) |>.symm⟩, ?_⟩
  intro i j
  by_cases h : f j = i
  · subst h
    have h1 := hf j
    have hle := hAB (f j) j
    change B (f j) j = A (f j) j + if f j = f j then 1 else 0
    rw [if_pos rfl]; omega
  · have h0 : B i j - A i j = 0 := by
      by_contra hne
      have h1 : B i j - A i j = 1 := by have := hdiff01 i j; omega
      exact h ((Classical.choose_spec (hcol_uniq j)).2 i h1).symm
    have hle := hAB i j
    change B i j = A i j + if f j = i then 1 else 0
    rw [if_neg h]; omega

private lemma matWeight_deg_eq {n k b : ℕ} (hn : n = k + b + 1)
    {A B : Matrix (Fin n) (Fin n) ℕ} (hB : B ∈ regular n (k + 1))
    (ρ : Equiv.Perm (Fin n)) (hρ : ∀ i j, B i j = A i j + if ρ j = i then 1 else 0)
    (u : Fin n ⊕ Fin n) :
    let V : Finset (Fin n ⊕ Fin n) := Finset.univ
    let M : Finset (Sym2 (Fin n ⊕ Fin n)) :=
      Finset.univ.image (fun j => s(Sum.inl (ρ j), Sum.inr j))
    (V.erase u |>.filter (fun v => s(u, v) ∉ M ∧ matWeight B s(u, v) = 1)).card = b := by
  classical
  intro V M
  cases u with
  | inl i =>
    have hfilt : (V.erase (Sum.inl i)).filter
          (fun v => s(Sum.inl i, v) ∉ M ∧ matWeight B s(Sum.inl i, v) = 1) =
        (Finset.univ.filter (fun j : Fin n => B i j = 0)).image Sum.inr := by
      ext v
      dsimp only [V]
      simp only [mem_filter, mem_erase, mem_univ, mem_image]
      cases v with
      | inl j => simp [matWeight_inl_inl]
      | inr j =>
        simp only [Sum.inr.injEq, exists_eq_right, matWeight_inl_inr, true_and]
        constructor
        · rintro ⟨_, _, h1⟩
          have : (B i j : ℝ) = 0 := by linarith
          exact_mod_cast this
        · intro hB0
          refine ⟨by simp, ?_, by simp [hB0]⟩
          intro hM_in
          rcases mem_image.mp hM_in with ⟨j', _, hEq⟩
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
          · have hj' := Sum.inr.inj h2
            have hi' := Sum.inl.inj h1
            have h1' := hρ i j; rw [← hj', hi'] at h1'; simp at h1'; rw [hj', hB0] at h1'; omega
          · exact absurd h1 (by simp)
    rw [hfilt, Finset.card_image_of_injective _ Sum.inr_injective]
    have hsum := hB.2.1 i
    have h01 := hB.1 i
    have hpart : (Finset.univ.filter (fun j : Fin n => B i j = 0)).card +
        (Finset.univ.filter (fun j : Fin n => B i j = 1)).card = n := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun j => B i j = 0)
      have h1 : Finset.univ.filter (fun j : Fin n => ¬ B i j = 0) =
          Finset.univ.filter (fun j : Fin n => B i j = 1) := by
        ext j; simp only [mem_filter, mem_univ, true_and]; have := h01 j; omega
      rw [h1] at this; simpa using this
    have hsum1 : (Finset.univ.filter (fun j : Fin n => B i j = 1)).card = k + 1 := by
      rw [← hsum]
      have : ∑ j : Fin n, B i j = ∑ j ∈ Finset.univ.filter (fun j => B i j = 1), 1 := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ) (fun j => B i j = 1)]
        have h0 : ∑ j ∈ Finset.univ.filter (fun j => ¬ B i j = 1), B i j = 0 :=
          Finset.sum_eq_zero (fun j hj => by have := h01 j; have := (mem_filter.mp hj).2; omega)
        rw [h0, add_zero]
        exact Finset.sum_congr rfl (fun j hj => (mem_filter.mp hj).2)
      rw [this, Finset.sum_const, smul_eq_mul, mul_one]
    omega
  | inr j =>
    have hfilt : (V.erase (Sum.inr j)).filter
          (fun v => s(Sum.inr j, v) ∉ M ∧ matWeight B s(Sum.inr j, v) = 1) =
        (Finset.univ.filter (fun i : Fin n => B i j = 0)).image Sum.inl := by
      ext v
      dsimp only [V]
      simp only [mem_filter, mem_erase, mem_univ, mem_image]
      cases v with
      | inr i => simp [matWeight_inr_inr]
      | inl i =>
        simp only [Sum.inl.injEq, exists_eq_right, true_and]
        rw [Sym2.eq_swap, matWeight_inl_inr]
        constructor
        · rintro ⟨_, _, h1⟩
          have : (B i j : ℝ) = 0 := by linarith
          exact_mod_cast this
        · intro hB0
          refine ⟨by simp, ?_, by simp [hB0]⟩
          intro hM_in
          rcases mem_image.mp hM_in with ⟨j', _, hEq⟩
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
          · have hj' := Sum.inr.inj h2
            have hi' := Sum.inl.inj h1
            have h1' := hρ i j; rw [← hj', hi'] at h1'; simp at h1'; rw [hj', hB0] at h1'; omega
          · exact absurd h1 (by simp)
    rw [hfilt, Finset.card_image_of_injective _ Sum.inl_injective]
    have hsum := hB.2.2 j
    have h01 : ∀ i, B i j ≤ 1 := fun i => hB.1 i j
    have hpart : (Finset.univ.filter (fun i : Fin n => B i j = 0)).card +
        (Finset.univ.filter (fun i : Fin n => B i j = 1)).card = n := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i => B i j = 0)
      have h1 : Finset.univ.filter (fun i : Fin n => ¬ B i j = 0) =
          Finset.univ.filter (fun i : Fin n => B i j = 1) := by
        ext i; simp only [mem_filter, mem_univ, true_and]; have := h01 i; omega
      rw [h1] at this; simpa using this
    have hsum1 : (Finset.univ.filter (fun i : Fin n => B i j = 1)).card = k + 1 := by
      rw [← hsum]
      have : ∑ i : Fin n, B i j = ∑ i ∈ Finset.univ.filter (fun i => B i j = 1), 1 := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ) (fun i => B i j = 1)]
        have h0 : ∑ i ∈ Finset.univ.filter (fun i => ¬ B i j = 1), B i j = 0 :=
          Finset.sum_eq_zero (fun i hi => by have := h01 i; have := (mem_filter.mp hi).2; omega)
        rw [h0, add_zero]
        exact Finset.sum_congr rfl (fun i hi => (mem_filter.mp hi).2)
      rw [this, Finset.sum_const, smul_eq_mul, mul_one]
    omega

private lemma mu_interpolation_edge_ge {n b : ℕ} (hb : 2 ≤ b)
    (wB : Sym2 (Fin n ⊕ Fin n) → ℝ) (ρ : Equiv.Perm (Fin n))
    (s τ : ℝ) (hs_ge : 4 * (b : ℝ) / 3 ≤ s) (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hdegB_all : ∀ u : Fin n ⊕ Fin n,
      ((Finset.univ : Finset (Fin n ⊕ Fin n)).erase u |>.filter
        (fun v => s(u, v) ∉ Finset.univ.image (fun j => s(Sum.inl (ρ j), Sum.inr j)) ∧
          wB s(u, v) = 1)).card = b)
    (hM_match : IsMatching (Finset.univ.image (fun j => s(Sum.inl (ρ j), Sum.inr j))))
    (hwt_vals : ∀ e,
      (e ∈ Finset.univ.image (fun j => s(Sum.inl (ρ j), Sum.inr j)) ∧
        (if e ∈ Finset.univ.image (fun j => s(Sum.inl (ρ j), Sum.inr j)) then τ else wB e) = τ) ∨
      (e ∉ Finset.univ.image (fun j => s(Sum.inl (ρ j), Sum.inr j)) ∧
        ((if e ∈ Finset.univ.image (fun j => s(Sum.inl (ρ j), Sum.inr j)) then τ else wB e) = 0 ∨
         (if e ∈ Finset.univ.image (fun j => s(Sum.inl (ρ j), Sum.inr j)) then τ else wB e) = 1)))
    (j : Fin n) :
    let V : Finset (Fin n ⊕ Fin n) := Finset.univ
    let M : Finset (Sym2 (Fin n ⊕ Fin n)) :=
      Finset.univ.image (fun j => s(Sum.inl (ρ j), Sum.inr j))
    let wt : Sym2 (Fin n ⊕ Fin n) → ℝ := fun e => if e ∈ M then τ else wB e
    let xf := (s + (b : ℝ)) ^ 2 * (s + τ) / (s * (s + 1))
    let zf := Real.sqrt xf
    let lam := zf / (2 * (s + τ))
    ((b : ℝ) - 1) / (s ^ 2 - τ) * mu V wt zf ≤
      lam * (mu (V.erase (Sum.inl (ρ j))) wt zf + mu (V.erase (Sum.inr j)) wt zf) -
        mu ((V.erase (Sum.inl (ρ j))).erase (Sum.inr j)) wt zf := by
  classical
  intro V M wt xf zf lam
  have hb_r : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hs_pos : 0 < s := by linarith
  have hs1_pos : 0 < s + 1 := by linarith
  have hfp := tree_fixed_point_ids hb_r hs_ge hτ.1 hτ.2
  obtain ⟨hx_pos, hz_pos, hr1_pos, hrt_pos, hfp1, hfp2, h1mt, _⟩ := hfp
  have hdegM_le : ∀ U : Finset (Fin n ⊕ Fin n), ∀ u ∈ U,
      (U.erase u |>.filter (fun v => s(u, v) ∈ M)).card ≤ 1 := by
    intro U u _
    rw [Finset.card_le_one]
    intro v₁ hv₁ v₂ hv₂
    have h1 := (mem_filter.mp hv₁).2
    have h2 := (mem_filter.mp hv₂).2
    by_contra hne
    have hene : s(u, v₁) ≠ s(u, v₂) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2'⟩ | ⟨rfl, rfl⟩
      · exact hne h2'
      · exact (mem_erase.mp (mem_filter.mp hv₁).1).1 rfl
    exact hM_match _ h1 _ h2 hene u (by simp) (by simp)
  have hdeg1_le : ∀ U : Finset (Fin n ⊕ Fin n), ∀ u ∈ U,
      (U.erase u |>.filter (fun v => s(u, v) ∉ M ∧ wt s(u, v) = 1)).card ≤ b := by
    intro U u _
    rw [← hdegB_all u]
    refine Finset.card_le_card (fun v hv => ?_)
    simp only [mem_filter, mem_erase] at hv ⊢
    exact ⟨⟨hv.1.1, mem_univ v⟩, hv.2.1, by simpa [wt, hv.2.1] using hv.2.2⟩
  set u := Sum.inl (ρ j)
  set v := Sum.inr j
  have huv : u ≠ v := by simp [u, v]
  let w' : Sym2 (Fin n ⊕ Fin n) → ℝ := Function.update wt s(u, v) 0
  have hw'0 : w' s(u, v) = 0 := Function.update_self _ _ _
  have hw'_eq : ∀ e, e ≠ s(u, v) → w' e = wt e := fun e h => Function.update_of_ne h _ _
  have hM_in : s(u, v) ∈ M := mem_image.mpr ⟨j, mem_univ j, rfl⟩
  have hwt_uv : wt s(u, v) = τ := by simp [wt, hM_in]
  let M' := M.erase s(u, v)
  have hw'_vals : ∀ e, (e ∈ M' ∧ w' e = τ) ∨ (e ∉ M' ∧ (w' e = 0 ∨ w' e = 1)) := by
    intro e
    by_cases he : e = s(u, v)
    · subst he; exact Or.inr ⟨notMem_erase _ _, Or.inl hw'0⟩
    · rw [hw'_eq e he]
      have hmem : e ∈ M' ↔ e ∈ M := by simp [M', he]
      rw [hmem]; exact hwt_vals e
  have hdegM'_le : ∀ U : Finset (Fin n ⊕ Fin n), ∀ x ∈ U,
      (U.erase x |>.filter (fun y => s(x, y) ∈ M')).card ≤ 1 := by
    intro U x hx
    exact le_trans (Finset.card_le_card (fun y hy => by
      simp only [mem_filter] at hy ⊢; exact ⟨hy.1, mem_of_mem_erase hy.2⟩)) (hdegM_le U x hx)
  have hdeg1'_le : ∀ U : Finset (Fin n ⊕ Fin n), ∀ x ∈ U,
      (U.erase x |>.filter (fun y => s(x, y) ∉ M' ∧ w' s(x, y) = 1)).card ≤ b := by
    intro U x hx
    refine le_trans (Finset.card_le_card (fun y hy => ?_)) (hdeg1_le U x hx)
    simp only [mem_filter] at hy ⊢
    by_cases hxy : s(x, y) = s(u, v)
    · rw [hxy, hw'0] at hy; norm_num at hy
    · rw [hw'_eq _ hxy] at hy
      exact ⟨hy.1, fun hM' => hy.2.1 (mem_erase.mpr ⟨hxy, hM'⟩), hy.2.2⟩
  have htb' := tree_subgraph_bounds b (by omega) w' M' zf (zf / (s + (b : ℝ)))
    ((s + (b : ℝ)) / (s * zf)) τ hz_pos hr1_pos hrt_pos hτ.1
    hfp1 hfp2 h1mt
    hw'_vals hdeg1'_le hdegM'_le
  have hpos_w' : ∀ S : Finset (Fin n ⊕ Fin n), 0 < mu S w' zf :=
    fun S => (htb' S.card S le_rfl).1
  have hmu_del := mu_eq_edge_del wt w' zf (mem_univ u) (mem_univ v) huv hw'0 hw'_eq
  rw [hwt_uv] at hmu_del
  have hcongr_u : mu (V.erase u) wt zf = mu (V.erase u) w' zf :=
    mu_congr_off_edge _ _ _ (fun e he => (hw'_eq e (fun h => by
      have := (mem_pairsOn.mp he).2 u (by rw [h]; simp); simp at this)).symm)
  have hcongr_v : mu (V.erase v) wt zf = mu (V.erase v) w' zf :=
    mu_congr_off_edge _ _ _ (fun e he => (hw'_eq e (fun h => by
      have := (mem_pairsOn.mp he).2 v (by rw [h]; simp); simp at this)).symm)
  have hcongr_uv : mu ((V.erase u).erase v) wt zf = mu ((V.erase u).erase v) w' zf :=
    mu_congr_off_edge _ _ _ (fun e he => (hw'_eq e (fun h => by
      have := (mem_pairsOn.mp he).2 v (by rw [h]; simp); simp at this)).symm)
  have hmu'_pos : 0 < mu V w' zf := hpos_w' V
  set p := mu (V.erase u) w' zf / mu V w' zf
  set q := mu (V.erase v) w' zf / mu V w' zf
  set r := mu ((V.erase u).erase v) w' zf / mu V w' zf
  have hw'_nn : ∀ e, 0 ≤ w' e := by
    intro e
    rcases hw'_vals e with ⟨_, h⟩ | ⟨_, h | h⟩
    · rw [h]; exact hτ.1
    · rw [h]
    · rw [h]; norm_num
  have hr_nn : 0 ≤ r := div_nonneg (hpos_w' _).le hmu'_pos.le
  have hr_le : r ≤ p * q := by
    have hhl := heilmann_lieb V.card V w' zf le_rfl hw'_nn u (mem_univ u) v (mem_univ v) huv
    dsimp only [p, q, r]
    rw [div_mul_div_comm, div_le_div_iff₀ hmu'_pos (mul_pos hmu'_pos hmu'_pos)]
    nlinarith
  have huM0 : (V.erase u |>.filter (fun y => s(u, y) ∈ M')).card = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro y hy
    have hmemM' := (mem_filter.mp hy).2
    have hne_e : s(u, y) ≠ s(u, v) := ne_of_mem_erase hmemM'
    exact hM_match s(u, y) (mem_of_mem_erase hmemM') s(u, v) hM_in hne_e u (by simp) (by simp)
  have hvM0 : (V.erase v |>.filter (fun y => s(v, y) ∈ M')).card = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro y hy
    have hmemM' := (mem_filter.mp hy).2
    have hne_e : s(v, y) ≠ s(u, v) := ne_of_mem_erase hmemM'
    exact hM_match s(v, y) (mem_of_mem_erase hmemM') s(u, v) hM_in hne_e v (by simp) (by simp)
  have hp_hi : p ≤ (s + (b : ℝ)) / (s * zf) := (htb' V.card V le_rfl).2.2 u (mem_univ u) huM0
  have hq_hi : q ≤ (s + (b : ℝ)) / (s * zf) := (htb' V.card V le_rfl).2.2 v (mem_univ v) hvM0
  have hxb_pos : 0 < zf ^ 2 - (b : ℝ) := by
    rw [Real.sq_sqrt hx_pos.le]
    rw [sub_pos, lt_div_iff₀ (mul_pos hs_pos hs1_pos)]
    have hdiff : (s + (b : ℝ)) ^ 2 * (s + τ) - (b : ℝ) * (s * (s + 1)) =
        s ^ 3 + (b : ℝ) ^ 2 * s + τ * (s + (b : ℝ)) ^ 2 +
          (b : ℝ) * s * (s - 1) := by ring
    have hs1' : 0 < s - 1 := by linarith
    have hτ0 : 0 ≤ τ := hτ.1
    have h1 : 0 < s ^ 3 := pow_pos hs_pos 3
    have h2 : 0 ≤ (b : ℝ) ^ 2 * s := mul_nonneg (sq_nonneg _) hs_pos.le
    have h3 : 0 ≤ τ * (s + (b : ℝ)) ^ 2 := mul_nonneg hτ0 (sq_nonneg _)
    have h4 : 0 ≤ (b : ℝ) * s * (s - 1) := mul_nonneg (mul_nonneg (by linarith) hs_pos.le) hs1'.le
    linarith
  have hu_deg : (V.erase u |>.filter (fun y => w' s(u, y) = 1)).card = b := by
    rw [← hdegB_all u]
    congr 1; ext y; simp only [mem_filter]
    constructor
    · rintro ⟨hy, hw1⟩
      have hne : s(u, y) ≠ s(u, v) := fun h => by rw [h, hw'0] at hw1; norm_num at hw1
      have hnM : s(u, y) ∉ M := fun hM =>
        hM_match s(u, y) hM s(u, v) hM_in hne u (by simp) (by simp)
      rw [hw'_eq _ hne] at hw1
      exact ⟨hy, hnM, by simpa [wt, hnM] using hw1⟩
    · rintro ⟨hy, hnM, hB1⟩
      have hne : s(u, y) ≠ s(u, v) := fun h => hnM (h ▸ hM_in)
      exact ⟨hy, by rw [hw'_eq _ hne]; dsimp only [wt, M]; rw [if_neg hnM]; exact hB1⟩
  have hv_deg : (V.erase v |>.filter (fun y => w' s(v, y) = 1)).card = b := by
    rw [← hdegB_all v]
    congr 1; ext y; simp only [mem_filter]
    constructor
    · rintro ⟨hy, hw1⟩
      have hne : s(v, y) ≠ s(u, v) := fun h => by rw [h, hw'0] at hw1; norm_num at hw1
      have hnM : s(v, y) ∉ M := fun hM =>
        hM_match s(v, y) hM s(u, v) hM_in hne v (by simp) (by simp)
      rw [hw'_eq _ hne] at hw1
      exact ⟨hy, hnM, by simpa [wt, hnM] using hw1⟩
    · rintro ⟨hy, hnM, hB1⟩
      have hne : s(v, y) ≠ s(u, v) := fun h => hnM (h ▸ hM_in)
      exact ⟨hy, by rw [hw'_eq _ hne]; dsimp only [wt, M]; rw [if_neg hnM]; exact hB1⟩
  have hp_lo : zf / (xf - (b : ℝ)) ≤ p := by
    have h := mu_ratio_ge_qmin b w' zf hz_pos hxb_pos hw'_nn
      (fun S _ => hpos_w' S) (mem_univ u) hu_deg
    rwa [Real.sq_sqrt hx_pos.le] at h
  have hq_lo : zf / (xf - (b : ℝ)) ≤ q := by
    have h := mu_ratio_ge_qmin b w' zf hz_pos hxb_pos hw'_nn
      (fun S _ => hpos_w' S) (mem_univ v) hv_deg
    rwa [Real.sq_sqrt hx_pos.le] at h
  have heb := edge_term_lower_bound hb_r hs_ge hτ.1 hτ.2 rfl hz_pos (Real.sq_sqrt hx_pos.le)
    hp_lo hq_lo hp_hi hq_hi hr_nn hr_le
  have hmu_eq : mu V wt zf = mu V w' zf * (1 - τ * r) := by
    rw [hmu_del]; dsimp only [r, V]
    have hne : mu (Finset.univ : Finset (Fin n ⊕ Fin n)) w' zf ≠ 0 := hmu'_pos.ne'
    field_simp
  rw [hcongr_u, hcongr_v, hcongr_uv, hmu_eq]
  have hE_eq : lam * (mu (V.erase u) w' zf + mu (V.erase v) w' zf) -
      mu ((V.erase u).erase v) w' zf = mu V w' zf * (lam * (p + q) - r) := by
    dsimp only [p, q, r]; field_simp
  rw [hE_eq]
  have hmul := mul_le_mul_of_nonneg_right heb.2 (mul_pos hmu'_pos heb.1).le
  have h1 : (lam * (p + q) - r) / (1 - τ * r) * (mu V w' zf * (1 - τ * r)) =
      mu V w' zf * (lam * (p + q) - r) := by
    have hne : 1 - τ * r ≠ 0 := heb.1.ne'
    calc (lam * (p + q) - r) / (1 - τ * r) * (mu V w' zf * (1 - τ * r))
        = mu V w' zf * ((lam * (p + q) - r) / (1 - τ * r) * (1 - τ * r)) := by ring
      _ = mu V w' zf * (lam * (p + q) - r) := by rw [div_mul_cancel₀ _ hne]
  rw [h1] at hmul
  linarith

private lemma mu_interpolation_bound {n k b : ℕ} (hb : 2 ≤ b) (hn : n = k + b + 1)
    {A B : Matrix (Fin n) (Fin n) ℕ}
    (hA : A ∈ regular n k) (hB : B ∈ regular n (k + 1)) (hAB : ∀ i j, A i j ≤ B i j)
    {y : ℝ} (hy : 7 * (b : ℝ) / 3 ≤ y) :
    let s := y - (b : ℝ)
    let xA := y ^ 2 / (y - (b : ℝ))
    let xB := y ^ 2 / (y - ((b : ℝ) - 1))
    0 < mu (Finset.univ : Finset (Fin n ⊕ Fin n)) (matWeight A) (Real.sqrt xA) ∧
    0 < mu (Finset.univ : Finset (Fin n ⊕ Fin n)) (matWeight B) (Real.sqrt xB) ∧
    mu (Finset.univ : Finset (Fin n ⊕ Fin n)) (matWeight B) (Real.sqrt xB) ≤
      (1 - 1 / s ^ 2) ^ (n * (b - 1)) *
        mu (Finset.univ : Finset (Fin n ⊕ Fin n)) (matWeight A) (Real.sqrt xA) := by
  classical
  intro s xA xB
  have hb_r : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hs_ge : 4 * (b : ℝ) / 3 ≤ s := by dsimp only [s]; linarith
  have hs_pos : 0 < s := by linarith
  have hs1_pos : 0 < s + 1 := by linarith
  obtain ⟨ρ, hρ⟩ := regular_diff_perm hA hB hAB
  let V : Finset (Fin n ⊕ Fin n) := Finset.univ
  let M : Finset (Sym2 (Fin n ⊕ Fin n)) :=
    Finset.univ.image (fun j => s(Sum.inl (ρ j), Sum.inr j))
  have hM_card : M.card = n := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro j₁ j₂ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Sum.inr.inj h2
      · exact absurd h1 (by simp)
  have hM_sub : ∀ e ∈ M, e ∈ pairsOn V := by
    intro e he
    rcases mem_image.mp he with ⟨j, _, rfl⟩
    rw [mem_pairsOn]
    exact ⟨by simp [Sym2.mk_isDiag_iff], fun x _ => mem_univ x⟩
  have hM_match : IsMatching M := by
    intro e₁ h₁ e₂ h₂ hne x hx₁ hx₂
    rcases mem_image.mp h₁ with ⟨j₁, _, rfl⟩
    rcases mem_image.mp h₂ with ⟨j₂, _, rfl⟩
    rcases Sym2.mem_iff.mp hx₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hx₂ with h | h
    · exact hne (by rw [ρ.injective (Sum.inl.inj h)])
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · exact hne (by rw [Sum.inr.inj h])
  let wt : ℝ → Sym2 (Fin n ⊕ Fin n) → ℝ := fun τ e => if e ∈ M then τ else matWeight B e
  have hwt0 : wt 0 = matWeight B := by
    ext e
    by_cases he : e ∈ M
    · rcases mem_image.mp he with ⟨j, _, rfl⟩
      simp only [wt, he, ↓reduceIte, matWeight_inl_inr]
      have hB1 : B (ρ j) j = 1 := by
        have h1 := hρ (ρ j) j; simp at h1; have hle := hB.1 (ρ j) j; omega
      simp [hB1]
    · simp [wt, he]
  have hwt1 : wt 1 = matWeight A := by
    ext e
    by_cases he : e ∈ M
    · rcases mem_image.mp he with ⟨j, _, rfl⟩
      simp only [wt, he, ↓reduceIte, matWeight_inl_inr]
      have hA0 : A (ρ j) j = 0 := by
        have h1 := hρ (ρ j) j; simp at h1; have hle := hB.1 (ρ j) j; omega
      simp [hA0]
    · simp only [wt, he, ↓reduceIte]
      induction e using Sym2.ind with
      | _ u v =>
        cases u with
        | inl i =>
          cases v with
          | inl j => rfl
          | inr j =>
            simp only [matWeight_inl_inr]
            have hne : ρ j ≠ i := fun h => he (mem_image.mpr ⟨j, mem_univ j, by rw [h]⟩)
            have hEq := hρ i j; simp [hne] at hEq; rw [hEq]
        | inr i =>
          cases v with
          | inl j =>
            rw [Sym2.eq_swap]; simp only [matWeight_inl_inr]
            have hne : ρ i ≠ j := fun h => he (mem_image.mpr ⟨i, mem_univ i, by rw [h, Sym2.eq_swap]⟩)
            have hEq := hρ j i; simp [hne] at hEq; rw [hEq]
          | inr j => rfl
  -- Degree facts for B and M
  have hdegB_all : ∀ u : Fin n ⊕ Fin n,
      (V.erase u |>.filter (fun v => s(u, v) ∉ M ∧ matWeight B s(u, v) = 1)).card = b :=
    matWeight_deg_eq hn hB ρ hρ
  have hdegM_le : ∀ U : Finset (Fin n ⊕ Fin n), ∀ u ∈ U,
      (U.erase u |>.filter (fun v => s(u, v) ∈ M)).card ≤ 1 := by
    intro U u _
    rw [Finset.card_le_one]
    intro v₁ hv₁ v₂ hv₂
    have h1 := (mem_filter.mp hv₁).2
    have h2 := (mem_filter.mp hv₂).2
    by_contra hne
    have hene : s(u, v₁) ≠ s(u, v₂) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2'⟩ | ⟨rfl, rfl⟩
      · exact hne h2'
      · exact (mem_erase.mp (mem_filter.mp hv₁).1).1 rfl
    exact hM_match _ h1 _ h2 hene u (by simp) (by simp)
  have hdeg1_le : ∀ τ : ℝ, ∀ U : Finset (Fin n ⊕ Fin n), ∀ u ∈ U,
      (U.erase u |>.filter (fun v => s(u, v) ∉ M ∧ wt τ s(u, v) = 1)).card ≤ b := by
    intro τ U u _
    rw [← hdegB_all u]
    refine Finset.card_le_card (fun v hv => ?_)
    simp only [mem_filter, mem_erase] at hv ⊢
    exact ⟨⟨hv.1.1, mem_univ v⟩, hv.2.1, by simpa [wt, hv.2.1] using hv.2.2⟩
  have hwt_vals : ∀ τ : ℝ, ∀ e,
      (e ∈ M ∧ wt τ e = τ) ∨ (e ∉ M ∧ (wt τ e = 0 ∨ wt τ e = 1)) := by
    intro τ e
    by_cases he : e ∈ M
    · exact Or.inl ⟨he, by simp [wt, he]⟩
    · refine Or.inr ⟨he, ?_⟩
      simp only [wt, he, ↓reduceIte]
      induction e using Sym2.ind with
      | _ u v =>
        cases u with
        | inl i =>
          cases v with
          | inl j => exact Or.inl rfl
          | inr j =>
            rw [matWeight_inl_inr]
            have := hB.1 i j
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with h0 | h1
            · exact Or.inr (by simp [h0])
            · exact Or.inl (by simp [h1])
        | inr i =>
          cases v with
          | inl j =>
            rw [Sym2.eq_swap, matWeight_inl_inr]
            have := hB.1 j i
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with h0 | h1
            · exact Or.inr (by simp [h0])
            · exact Or.inl (by simp [h1])
          | inr j => exact Or.inl rfl
  -- Straight-line interpolation path x(τ) = (s + b)^2 * (s + τ) / (s * (s + 1))
  let xf : ℝ → ℝ := fun τ => (s + (b : ℝ)) ^ 2 * (s + τ) / (s * (s + 1))
  let zf : ℝ → ℝ := fun τ => Real.sqrt (xf τ)
  have hxf0 : xf 0 = xB := by
    have hs_ne : y - (b : ℝ) ≠ 0 := hs_pos.ne'
    have hs1_ne : y - (b : ℝ) + 1 ≠ 0 := hs1_pos.ne'
    have hyc_eq : y - ((b : ℝ) - 1) = y - (b : ℝ) + 1 := by ring
    dsimp only [xf, xB, s]
    rw [hyc_eq, div_eq_div_iff (mul_ne_zero hs_ne hs1_ne) hs1_ne]
    ring
  have hxf1 : xf 1 = xA := by
    have hs_ne : y - (b : ℝ) ≠ 0 := hs_pos.ne'
    have hs1_ne : y - (b : ℝ) + 1 ≠ 0 := hs1_pos.ne'
    dsimp only [xf, xA, s]
    rw [div_eq_div_iff (mul_ne_zero hs_ne hs1_ne) hs_ne]
    ring
  -- Positivity & bounds at any τ ∈ [0, 1]
  have hbounds : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ∀ S : Finset (Fin n ⊕ Fin n),
        0 < mu S (wt τ) (zf τ) ∧
        (∀ u ∈ S, (S.erase u |>.filter (fun v => s(u, v) ∈ M)).card = 0 →
          mu (S.erase u) (wt τ) (zf τ) / mu S (wt τ) (zf τ) ≤
            (s + (b : ℝ)) / (s * zf τ)) := by
    intro τ hτ S
    have hfp := tree_fixed_point_ids hb_r hs_ge hτ.1 hτ.2
    obtain ⟨_, hz_pos, hr1_pos, hrt_pos, hfp1, hfp2, h1mt, _⟩ := hfp
    have htb := tree_subgraph_bounds b (by omega) (wt τ) M (zf τ) (zf τ / (s + (b : ℝ)))
      ((s + (b : ℝ)) / (s * zf τ)) τ hz_pos hr1_pos hrt_pos hτ.1 hfp1 hfp2 h1mt
      (hwt_vals τ) (hdeg1_le τ) hdegM_le S.card S le_rfl
    exact ⟨htb.1, htb.2.2⟩
  have hposA : 0 < mu V (matWeight A) (Real.sqrt xA) := by
    rw [← hwt1, ← hxf1]
    exact (hbounds 1 ⟨by norm_num, le_rfl⟩ V).1
  have hposB : 0 < mu V (matWeight B) (Real.sqrt xB) := by
    rw [← hwt0, ← hxf0]
    exact (hbounds 0 ⟨le_rfl, by norm_num⟩ V).1
  refine ⟨hposA, hposB, ?_⟩
  -- Define H(τ) = (s^2 - τ)^(n*(b-1)) * mu V (wt τ) (zf τ) and show H' ≥ 0 on [0, 1]
  let H : ℝ → ℝ := fun τ => (s ^ 2 - τ) ^ (n * (b - 1)) * mu V (wt τ) (zf τ)
  have hH_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt H d τ := by
    intro τ hτ
    have hfp := tree_fixed_point_ids hb_r hs_ge hτ.1 hτ.2
    obtain ⟨hx_pos, hz_pos, _, _, _, _, _, _⟩ := hfp
    have hxf_d : HasDerivAt xf ((s + (b : ℝ)) ^ 2 / (s * (s + 1))) τ := by
      have h1 : HasDerivAt (fun t : ℝ => s + t) 1 τ := (hasDerivAt_id τ).const_add s
      have h2 := (h1.const_mul ((s + (b : ℝ)) ^ 2)).div_const (s * (s + 1))
      exact h2.congr_deriv (by ring)
    have hzf_d : HasDerivAt zf (zf τ / (2 * (s + τ))) τ := by
      have hsq := hxf_d.sqrt hx_pos.ne'
      refine hsq.congr_deriv ?_
      have hz_sq : (zf τ) ^ 2 = xf τ := Real.sq_sqrt hx_pos.le
      have hst_ne : s + τ ≠ 0 := by linarith [hτ.1]
      have hs_ne : s ≠ 0 := hs_pos.ne'
      have hs1_ne : s + 1 ≠ 0 := hs1_pos.ne'
      have hz_ne : zf τ ≠ 0 := hz_pos.ne'
      have h2_ne : (2 : ℝ) ≠ 0 := two_ne_zero
      have hmul : (zf τ) ^ 2 * (s * (s + 1)) = (s + (b : ℝ)) ^ 2 * (s + τ) := by
        rw [hz_sq]; dsimp only [xf]; field_simp [hs_ne, hs1_ne]
      rw [div_eq_div_iff (mul_ne_zero h2_ne hz_ne) (mul_ne_zero h2_ne hst_ne)]
      calc (s + (b : ℝ)) ^ 2 / (s * (s + 1)) * (2 * (s + τ))
          = ((s + (b : ℝ)) ^ 2 * (s + τ)) / (s * (s + 1)) * 2 := by ring
        _ = ((zf τ) ^ 2 * (s * (s + 1))) / (s * (s + 1)) * 2 := by rw [← hmul]
        _ = zf τ * (2 * zf τ) := by field_simp [hs_ne, hs1_ne]
    have hmu_d := hasDerivAt_mu_linear V (matWeight B) M hM_sub hM_match zf τ _ hzf_d
    have hpow_d : HasDerivAt (fun t : ℝ => (s ^ 2 - t) ^ (n * (b - 1)))
        (-((n * (b - 1) : ℕ) : ℝ) * (s ^ 2 - τ) ^ (n * (b - 1) - 1)) τ := by
      have hsub : HasDerivAt (fun t : ℝ => s ^ 2 - t) (-1) τ :=
        ((hasDerivAt_const τ (s ^ 2)).fun_sub (hasDerivAt_id τ)).congr_deriv (by ring)
      exact (hsub.pow (n * (b - 1))).congr_deriv (by ring)
    have hHd := hpow_d.mul hmu_d
    refine ⟨_, ?_, hHd⟩
    -- Pair up the vertex sum over V into the n edges of M
    set lam := zf τ / (2 * (s + τ))
    have hV_sum_gen : ∀ F : Fin n ⊕ Fin n → ℝ,
        ∑ u ∈ V, F u = ∑ j : Fin n, (F (Sum.inl (ρ j)) + F (Sum.inr j)) := by
      intro F
      change ∑ u : Fin n ⊕ Fin n, F u = _
      rw [Fintype.sum_sum_type, Finset.sum_add_distrib, Equiv.sum_comp ρ (fun i => F (Sum.inl i))]
    have hV_sum : ∑ u ∈ V, mu (V.erase u) (wt τ) (zf τ) =
        ∑ j : Fin n, (mu (V.erase (Sum.inl (ρ j))) (wt τ) (zf τ) +
          mu (V.erase (Sum.inr j)) (wt τ) (zf τ)) :=
      hV_sum_gen (fun u => mu (V.erase u) (wt τ) (zf τ))
    have hM_sum : ∑ e ∈ M, mu (V.filter (fun x => x ∉ e)) (wt τ) (zf τ) =
        ∑ j : Fin n, mu ((V.erase (Sum.inl (ρ j))).erase (Sum.inr j)) (wt τ) (zf τ) := by
      have hinj : Set.InjOn (fun j : Fin n => s(Sum.inl (ρ j), Sum.inr j)) (Finset.univ : Finset (Fin n)) := by
        intro j₁ _ j₂ _ h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Sum.inr.inj h2
        · exact absurd h1 (by simp)
      refine (Finset.sum_image (f := fun e => mu (V.filter (fun x => x ∉ e)) (wt τ) (zf τ)) hinj).trans ?_
      refine Finset.sum_congr rfl (fun j _ => ?_)
      congr 1
      ext x; simp only [mem_filter, Sym2.mem_iff, not_or, mem_erase]; tauto
    have hmu_pos : 0 < mu V (wt τ) (zf τ) := (hbounds τ hτ V).1
    have hs2t_pos : 0 < s ^ 2 - τ := by nlinarith [hτ.2]
    -- Show each edge j contributes ≥ (b - 1) / (s^2 - τ) * mu V (wt τ) (zf τ)
    have hedge_ge : ∀ j : Fin n,
        ((b : ℝ) - 1) / (s ^ 2 - τ) * mu V (wt τ) (zf τ) ≤
        lam * (mu (V.erase (Sum.inl (ρ j))) (wt τ) (zf τ) +
               mu (V.erase (Sum.inr j)) (wt τ) (zf τ)) -
          mu ((V.erase (Sum.inl (ρ j))).erase (Sum.inr j)) (wt τ) (zf τ) :=
      fun j => mu_interpolation_edge_ge hb (matWeight B) ρ s τ hs_ge hτ hdegB_all hM_match
        (hwt_vals τ) j
    -- Sum edge inequality over all j : Fin n
    have hsum_edges : (n : ℝ) * (((b : ℝ) - 1) / (s ^ 2 - τ)) * mu V (wt τ) (zf τ) ≤
        lam * (∑ u ∈ V, mu (V.erase u) (wt τ) (zf τ)) -
          ∑ e ∈ M, mu (V.filter (fun x => x ∉ e)) (wt τ) (zf τ) := by
      rw [hV_sum, hM_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      calc (n : ℝ) * (((b : ℝ) - 1) / (s ^ 2 - τ)) * mu V (wt τ) (zf τ)
          = ∑ _j : Fin n, (((b : ℝ) - 1) / (s ^ 2 - τ) * mu V (wt τ) (zf τ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum (fun j _ => hedge_ge j)
    -- Conclude H'(τ) ≥ 0
    have hnat_cast : ((n * (b - 1) : ℕ) : ℝ) = (n : ℝ) * ((b : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
    have hpow_nn : 0 ≤ (s ^ 2 - τ) ^ (n * (b - 1)) := pow_nonneg hs2t_pos.le _
    by_cases hnb0 : n * (b - 1) = 0
    · rw [hnb0]
      simp only [Nat.cast_zero, neg_zero, zero_mul, zero_add, pow_zero, one_mul]
      have h0 : (n : ℝ) * (((b : ℝ) - 1) / (s ^ 2 - τ)) * mu V (wt τ) (zf τ) = 0 := by
        have : ((n * (b - 1) : ℕ) : ℝ) = 0 := by exact_mod_cast hnb0
        rw [hnat_cast] at this
        have : (n : ℝ) * ((b : ℝ) - 1) = 0 := this
        calc (n : ℝ) * (((b : ℝ) - 1) / (s ^ 2 - τ)) * mu V (wt τ) (zf τ)
            = ((n : ℝ) * ((b : ℝ) - 1)) / (s ^ 2 - τ) * mu V (wt τ) (zf τ) := by ring
          _ = 0 := by rw [this]; ring
      linarith
    · have hpow_split : (s ^ 2 - τ) ^ (n * (b - 1)) =
          (s ^ 2 - τ) ^ (n * (b - 1) - 1) * (s ^ 2 - τ) := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hnb0)]
      have hpow1_nn : 0 ≤ (s ^ 2 - τ) ^ (n * (b - 1) - 1) := pow_nonneg hs2t_pos.le _
      have hmul_s : ((n * (b - 1) : ℕ) : ℝ) * mu V (wt τ) (zf τ) ≤
          (s ^ 2 - τ) * (lam * (∑ u ∈ V, mu (V.erase u) (wt τ) (zf τ)) -
            ∑ e ∈ M, mu (V.filter (fun x => x ∉ e)) (wt τ) (zf τ)) := by
        rw [hnat_cast]
        have := mul_le_mul_of_nonneg_left hsum_edges hs2t_pos.le
        have hcancel : (s ^ 2 - τ) * ((n : ℝ) * (((b : ℝ) - 1) / (s ^ 2 - τ)) * mu V (wt τ) (zf τ)) =
            (n : ℝ) * ((b : ℝ) - 1) * mu V (wt τ) (zf τ) := by
          have := hs2t_pos.ne'; field_simp
        linarith
      rw [hpow_split]
      nlinarith
  -- Apply monotoneOn_of_deriv_nonneg on [0, 1]
  have hH_mono : MonotoneOn H (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · intro τ hτ
      obtain ⟨d, _, hd⟩ := hH_deriv τ hτ
      exact hd.continuousAt.continuousWithinAt
    · intro τ hτ
      obtain ⟨d, _, hd⟩ := hH_deriv τ (interior_subset hτ)
      exact hd.differentiableAt.differentiableWithinAt
    · intro τ hτ
      obtain ⟨d, hd0, hd⟩ := hH_deriv τ (interior_subset hτ)
      rw [hd.deriv]; exact hd0
  have h01 : H 0 ≤ H 1 := hH_mono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  dsimp only [H, zf] at h01
  rw [hwt0, hwt1, hxf0, hxf1, sub_zero] at h01
  have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs_pos
  have hpow_pos : 0 < (s ^ 2) ^ (n * (b - 1)) := pow_pos hs2_pos _
  have hdiv := (le_div_iff₀' hpow_pos).mpr (by linarith : (s ^ 2) ^ (n * (b - 1)) *
    mu V (matWeight B) (Real.sqrt xB) ≤ (s ^ 2 - 1) ^ (n * (b - 1)) *
    mu V (matWeight A) (Real.sqrt xA))
  calc mu V (matWeight B) (Real.sqrt xB)
      ≤ ((s ^ 2 - 1) ^ (n * (b - 1)) * mu V (matWeight A) (Real.sqrt xA)) /
          (s ^ 2) ^ (n * (b - 1)) := hdiv
    _ = ((s ^ 2 - 1) / s ^ 2) ^ (n * (b - 1)) * mu V (matWeight A) (Real.sqrt xA) := by
        rw [div_pow]; ring
    _ = (1 - 1 / s ^ 2) ^ (n * (b - 1)) * mu V (matWeight A) (Real.sqrt xA) := by
        have : (s ^ 2 - 1) / s ^ 2 = 1 - 1 / s ^ 2 := by
          have := hs2_pos.ne'; field_simp
        rw [this]

/-! ### Section 6: Elementary analytic inequality (Lemma C) -/

private def R_num (b s : ℝ) : ℝ :=
  2 * ((2 * b - 1) * s + b ^ 2) * s * (s + 1) * (s - b) * (s + 2 - b) +
  ((2 * b - 1) * s + b) * (s ^ 2 * (s + 2 - b) + (s + 1) ^ 2 * (s - b))

private def R_den (b s : ℝ) : ℝ :=
  2 * s ^ 2 * (s + 1) ^ 2 * (s - b) * (s + 2 - b)

private noncomputable def R_val (b s : ℝ) : ℝ := R_num b s / R_den b s

private lemma R_den_pos {b s : ℝ} (hb : 2 ≤ b) (hs : 4 * b / 3 ≤ s) : 0 < R_den b s := by
  unfold R_den
  have h1 : 0 < s := by linarith
  have h2 : 0 < s + 1 := by linarith
  have h3 : 0 < s - b := by linarith
  have h4 : 0 < s + 2 - b := by linarith
  positivity


private lemma R_den_homog (b Sn Sd : ℝ) (hSd : Sd ≠ 0) :
    Sd ^ 6 * R_den b (Sn / Sd) =
      2 * Sn ^ 2 * (Sn + Sd) ^ 2 * (Sn - b * Sd) * (Sn + (2 - b) * Sd) := by
  dsimp only [R_den]; field_simp; ring

private lemma R_num_homog (b Sn Sd : ℝ) (hSd : Sd ≠ 0) :
    Sd ^ 6 * R_num b (Sn / Sd) =
      2 * ((2 * b - 1) * Sn * Sd + b ^ 2 * Sd ^ 2) * Sn * (Sn + Sd) *
          (Sn - b * Sd) * (Sn + (2 - b) * Sd) +
        ((2 * b - 1) * Sn + b * Sd) * Sd ^ 2 *
          (Sn ^ 2 * (Sn + (2 - b) * Sd) + (Sn + Sd) ^ 2 * (Sn - b * Sd)) := by
  dsimp only [R_num]; field_simp; ring

private lemma neg_two_div_sub {x : ℝ} (hx : 1 < x) :
    -2 * (1 / x) / (2 - 1 / x) = -2 / (2 * x - 1) := by
  have hx0 : x ≠ 0 := by linarith
  have h2x : 2 * x - 1 ≠ 0 := by linarith
  have hsub : 2 - 1 / x ≠ 0 := by
    intro h
    have : 2 = 1 / x := by linarith
    have : 2 * x = 1 := by rwa [eq_div_iff hx0] at this
    linarith
  field_simp

private lemma log_one_sub_le {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    Real.log (1 - v) ≤ -2 * v / (2 - v) := by
  let g : ℝ → ℝ := fun x => -2 * x / (2 - x) - Real.log (1 - x)
  have hderiv : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt g (x ^ 2 / ((2 - x) ^ 2 * (1 - x))) x := by
    intro x hx
    have h1 : 1 - x ≠ 0 := by linarith [hx.2]
    have h2 : 2 - x ≠ 0 := by linarith [hx.2]
    have hd1 : HasDerivAt (fun t : ℝ => -2 * t / (2 - t)) (-4 / (2 - x) ^ 2) x := by
      have ha : HasDerivAt (fun t : ℝ => -2 * t) (-2) x := by
        simpa using (hasDerivAt_id' x).const_mul (-2 : ℝ)
      have hb : HasDerivAt (fun t : ℝ => 2 - t) (-1) x :=
        ((hasDerivAt_const x (2 : ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)
      exact (ha.div hb h2).congr_deriv (by field_simp [h2]; ring)
    have hd2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - x)) x := by
      have hb : HasDerivAt (fun t : ℝ => 1 - t) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)
      exact (hb.log h1).congr_deriv (by ring)
    exact (hd1.fun_sub hd2).congr_deriv (by field_simp [h1, h2]; ring)
  have hmono : MonotoneOn g (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · intro x hx; exact (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx; exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hderiv x hx').deriv]
      have h1 : 0 < 1 - x := by linarith [hx'.2]
      have h2 : 0 < 2 - x := by linarith [hx'.2]
      positivity
  have h0v : g 0 ≤ g v := hmono ⟨le_rfl, by norm_num⟩ ⟨hv0, hv1⟩ hv0
  dsimp only [g] at h0v
  simp only [mul_zero, sub_zero, zero_div, Real.log_one] at h0v
  linarith

private lemma log_one_add_le_avg {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ u * (2 + u) / (2 * (1 + u)) := by
  let h : ℝ → ℝ := fun x => x * (2 + x) / (2 * (1 + x)) - Real.log (1 + x)
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt h (x ^ 2 / (2 * (1 + x) ^ 2)) x := by
    intro x hx
    have h1 : 0 < 1 + x := by linarith [Set.mem_Ici.mp hx]
    have h1ne : 1 + x ≠ 0 := h1.ne'
    have hd1 : HasDerivAt (fun t : ℝ => t * (2 + t) / (2 * (1 + t)))
        ((2 + 2 * x + x ^ 2) / (2 * (1 + x) ^ 2)) x := by
      have ha : HasDerivAt (fun t : ℝ => t * (2 + t)) (2 + 2 * x) x :=
        ((hasDerivAt_id' x).fun_mul ((hasDerivAt_id' x).const_add (2 : ℝ))).congr_deriv (by ring)
      have hb : HasDerivAt (fun t : ℝ => 2 * (1 + t)) 2 x :=
        (((hasDerivAt_id' x).const_add (1 : ℝ)).const_mul (2 : ℝ)).congr_deriv (by ring)
      exact (ha.div hb (by positivity)).congr_deriv (by field_simp [h1ne]; ring)
    have hd2 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
      have hb : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id' x).const_add (1 : ℝ)
      exact (hb.log h1ne).congr_deriv (by ring)
    exact (hd1.fun_sub hd2).congr_deriv (by field_simp [h1ne]; ring)
  have hmono : MonotoneOn h (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro x hx; exact (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx; exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hderiv x hx').deriv]
      have h1 : 0 < 1 + x := by linarith [Set.mem_Ici.mp hx']
      positivity
  have h0u : h 0 ≤ h u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  dsimp only [h] at h0u
  simp only [zero_mul, add_zero, zero_div, Real.log_one] at h0u
  linarith

private lemma U_case1_step {b n n0 s sR α : ℝ}
    (hb : 2 ≤ b) (hn0 : n0 ≤ n) (hn0_pos : 0 < n0) (hm0_pos : 0 < 2 * n0 - 2 * b - 1)
    (hs_pos : 1 ≤ s) (hsR : s ≤ sR) (hα : 0 ≤ α)
    (hcut : (2 * b + 1) * (2 * sR ^ 2 - 1) ≤ (b - 1) * (2 * n0 - 2 * b - 1) ^ 2)
    (hU0 : α / n0 - (2 * b + 1) / (2 * n0 - 2 * b - 1) -
        2 * n0 * (b - 1) / (2 * s ^ 2 - 1) + R_val b s ≤ 0) :
    α / n - (2 * b + 1) / (2 * n - 2 * b - 1) -
      2 * n * (b - 1) / (2 * s ^ 2 - 1) + R_val b s ≤ 0 := by
  have hn_pos : 0 < n := by linarith
  have hm_pos : 0 < 2 * n - 2 * b - 1 := by linarith
  have h2s2_pos : 0 < 2 * s ^ 2 - 1 := by nlinarith
  have hdiff :
      (α / n - (2 * b + 1) / (2 * n - 2 * b - 1) - 2 * n * (b - 1) / (2 * s ^ 2 - 1) + R_val b s) -
      (α / n0 - (2 * b + 1) / (2 * n0 - 2 * b - 1) - 2 * n0 * (b - 1) / (2 * s ^ 2 - 1) + R_val b s) =
      (n - n0) * (-α / (n * n0) +
        2 * (2 * b + 1) / ((2 * n - 2 * b - 1) * (2 * n0 - 2 * b - 1)) -
        2 * (b - 1) / (2 * s ^ 2 - 1)) := by
    have h1 : α / n - α / n0 = (n - n0) * (-α / (n * n0)) := by
      rw [div_sub_div _ _ hn_pos.ne' hn0_pos.ne']; ring
    have h2 : -(2 * b + 1) / (2 * n - 2 * b - 1) + (2 * b + 1) / (2 * n0 - 2 * b - 1) =
        (n - n0) * (2 * (2 * b + 1) / ((2 * n - 2 * b - 1) * (2 * n0 - 2 * b - 1))) := by
      have : -(2 * b + 1) / (2 * n - 2 * b - 1) + (2 * b + 1) / (2 * n0 - 2 * b - 1) =
          (2 * b + 1) / (2 * n0 - 2 * b - 1) - (2 * b + 1) / (2 * n - 2 * b - 1) := by ring
      rw [this, div_sub_div _ _ hm0_pos.ne' hm_pos.ne']; ring
    have h3 : 2 * n * (b - 1) / (2 * s ^ 2 - 1) - 2 * n0 * (b - 1) / (2 * s ^ 2 - 1) =
        (n - n0) * (2 * (b - 1) / (2 * s ^ 2 - 1)) := by ring
    calc (α / n - (2 * b + 1) / (2 * n - 2 * b - 1) - 2 * n * (b - 1) / (2 * s ^ 2 - 1) + R_val b s) -
          (α / n0 - (2 * b + 1) / (2 * n0 - 2 * b - 1) - 2 * n0 * (b - 1) / (2 * s ^ 2 - 1) + R_val b s)
        = (α / n - α / n0) +
          (-(2 * b + 1) / (2 * n - 2 * b - 1) + (2 * b + 1) / (2 * n0 - 2 * b - 1)) -
          (2 * n * (b - 1) / (2 * s ^ 2 - 1) - 2 * n0 * (b - 1) / (2 * s ^ 2 - 1)) := by ring
      _ = (n - n0) * (-α / (n * n0)) +
          (n - n0) * (2 * (2 * b + 1) / ((2 * n - 2 * b - 1) * (2 * n0 - 2 * b - 1))) -
          (n - n0) * (2 * (b - 1) / (2 * s ^ 2 - 1)) := by rw [h1, h2, h3]
      _ = (n - n0) * (-α / (n * n0) +
          2 * (2 * b + 1) / ((2 * n - 2 * b - 1) * (2 * n0 - 2 * b - 1)) -
          2 * (b - 1) / (2 * s ^ 2 - 1)) := by ring
  have hbr_le : -α / (n * n0) +
      2 * (2 * b + 1) / ((2 * n - 2 * b - 1) * (2 * n0 - 2 * b - 1)) -
      2 * (b - 1) / (2 * s ^ 2 - 1) ≤ 0 := by
    have h1 : -α / (n * n0) ≤ 0 := by
      rw [neg_div]; exact neg_nonpos.mpr (div_nonneg hα (mul_pos hn_pos hn0_pos).le)
    have h2 : 2 * (2 * b + 1) / ((2 * n - 2 * b - 1) * (2 * n0 - 2 * b - 1)) ≤
        2 * (2 * b + 1) / (2 * n0 - 2 * b - 1) ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos hm_pos hm0_pos) (sq_pos_of_pos hm0_pos)]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    have h3 : 2 * (2 * b + 1) / (2 * n0 - 2 * b - 1) ^ 2 ≤ 2 * (b - 1) / (2 * s ^ 2 - 1) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hm0_pos) h2s2_pos]
      have hs2_le : 2 * s ^ 2 - 1 ≤ 2 * sR ^ 2 - 1 := by nlinarith
      nlinarith
    linarith
  have hmul : (n - n0) * (-α / (n * n0) +
      2 * (2 * b + 1) / ((2 * n - 2 * b - 1) * (2 * n0 - 2 * b - 1)) -
      2 * (b - 1) / (2 * s ^ 2 - 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hbr_le
  linarith

private lemma U_case2_step {b n s α : ℝ}
    (hb : 2 ≤ b) (hs : 4 * b / 3 ≤ s) (hm_pos : 0 < 2 * n - 2 * b - 1) (hα : 0 ≤ α)
    (hdisc : 0 ≤ 4 * (b - 1) * (2 * b + 1 - 2 * α) * (2 * s ^ 2 - 1) * (R_den b s) ^ 2 -
      (R_num b s * (2 * s ^ 2 - 1) - (2 * b + 1) * (b - 1) * R_den b s) ^ 2) :
    α / n - (2 * b + 1) / (2 * n - 2 * b - 1) -
      2 * n * (b - 1) / (2 * s ^ 2 - 1) + R_val b s ≤ 0 := by
  have hn_pos : 0 < n := by linarith
  have h2s2_pos : 0 < 2 * s ^ 2 - 1 := by nlinarith
  have hD_pos : 0 < R_den b s := R_den_pos hb hs
  set m := 2 * n - 2 * b - 1
  have hα_le : α / n ≤ 2 * α / m := by
    rw [div_le_div_iff₀ hn_pos hm_pos]
    dsimp only [m]; nlinarith
  set A := (b - 1) / (2 * s ^ 2 - 1)
  set B := R_val b s - (2 * b + 1) * (b - 1) / (2 * s ^ 2 - 1)
  set C := 2 * b + 1 - 2 * α
  have hA_pos : 0 < A := div_pos (by linarith) h2s2_pos
  have hquad_le : α / n - (2 * b + 1) / m - 2 * n * (b - 1) / (2 * s ^ 2 - 1) + R_val b s ≤
      (-A * m ^ 2 + B * m - C) / m := by
    have heq : 2 * α / m - (2 * b + 1) / m - 2 * n * (b - 1) / (2 * s ^ 2 - 1) + R_val b s =
        (-A * m ^ 2 + B * m - C) / m := by
      have hm_ne : m ≠ 0 := hm_pos.ne'
      have h2n : 2 * n = m + (2 * b + 1) := by dsimp only [m]; ring
      rw [eq_div_iff hm_ne]
      dsimp only [A, B, C]
      have h2s2_ne : 2 * s ^ 2 - 1 ≠ 0 := h2s2_pos.ne'
      calc (2 * α / m - (2 * b + 1) / m - 2 * n * (b - 1) / (2 * s ^ 2 - 1) + R_val b s) * m
          = (2 * α - (2 * b + 1)) - (m + (2 * b + 1)) * (b - 1) / (2 * s ^ 2 - 1) * m + R_val b s * m := by
            rw [h2n]; field_simp
        _ = -((b - 1) / (2 * s ^ 2 - 1)) * m ^ 2 +
            (R_val b s - (2 * b + 1) * (b - 1) / (2 * s ^ 2 - 1)) * m - (2 * b + 1 - 2 * α) := by
            ring
    linarith
  have hdisc_A : 0 ≤ 4 * A * C - B ^ 2 := by
    have hD2 : 0 < ((2 * s ^ 2 - 1) * R_den b s) ^ 2 := by positivity
    have hrel : (4 * A * C - B ^ 2) * ((2 * s ^ 2 - 1) * R_den b s) ^ 2 =
        4 * (b - 1) * (2 * b + 1 - 2 * α) * (2 * s ^ 2 - 1) * (R_den b s) ^ 2 -
        (R_num b s * (2 * s ^ 2 - 1) - (2 * b + 1) * (b - 1) * R_den b s) ^ 2 := by
      dsimp only [A, B, C, R_val]
      have h2s2_ne : 2 * s ^ 2 - 1 ≠ 0 := h2s2_pos.ne'
      have hD_ne : R_den b s ≠ 0 := hD_pos.ne'
      field_simp
    exact nonneg_of_mul_nonneg_left (by linarith) hD2
  have hq_nn : 0 ≤ A * m ^ 2 - B * m + C := by
    have h4 : 4 * A * (A * m ^ 2 - B * m + C) = (2 * A * m - B) ^ 2 + (4 * A * C - B ^ 2) := by ring
    exact nonneg_of_mul_nonneg_right (by nlinarith [sq_nonneg (2 * A * m - B)]) (by linarith)
  have hneg : (-A * m ^ 2 + B * m - C) / m ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hm_pos.le
  linarith


private lemma U_le_zero_b2 {n s : ℝ} (hn : (19 : ℝ) ≤ n) (hs : (8 : ℝ) / 3 ≤ s) :
    (1 : ℝ) / 100 / n - (2 * (2 : ℝ) + 1) / (2 * n - 2 * (2 : ℝ) - 1) -
      2 * n * ((2 : ℝ) - 1) / (2 * s ^ 2 - 1) + R_val 2 s ≤ 0 := by
  by_cases hle : s ≤ (31 : ℝ) / 3
  · refine U_case1_step (b := 2) (n0 := 19) (sR := (31 : ℝ) / 3)
      (by norm_num) hn (by norm_num) (by norm_num) (by linarith) hle (by norm_num) (by norm_num) ?_
    have hD_pos : 0 < R_den 2 s := R_den_pos (by norm_num) (by linarith)
    have h2s2_pos : 0 < 2 * s ^ 2 - 1 := by nlinarith
    have hgoal : 0 ≤ ((9467 : ℝ) / 62700 * (2 * s ^ 2 - 1) * R_den 2 s +
        (38 : ℝ) * R_den 2 s - (2 * s ^ 2 - 1) * R_num 2 s) := by
      by_cases hmid : s ≤ 8
      · set p := 8 - s
        set q := s - (8 : ℝ) / 3
        have hp : 0 ≤ p := by dsimp only [p]; linarith
        have hq : 0 ≤ q := by dsimp only [q]; linarith
        have hpq_pos : 0 < p + q := by dsimp only [p, q]; linarith
        have hs_eq : s = ((8 : ℝ) / 3 * p + 8 * q) / (p + q) := by
          have hpq : p + q = (16 : ℝ) / 3 := by dsimp only [p, q]; ring
          rw [hpq]; dsimp only [p, q]; ring
        have hid : (102843675 : ℝ) * (p + q) ^ 8 *
            ((9467 : ℝ) / 62700 * (2 * s ^ 2 - 1) * R_den 2 s +
             (38 : ℝ) * R_den 2 s - (2 * s ^ 2 - 1) * R_num 2 s) =
            (59624742472884 : ℝ) * q ^ 8 +
      (546736395180384 : ℝ) * p * q ^ 7 +
      (1724788599808752 : ℝ) * p ^ 2 * q ^ 6 +
      (2226696538436640 : ℝ) * p ^ 3 * q ^ 5 +
      (1471784898525048 : ℝ) * p ^ 4 * q ^ 4 +
      (542277272903328 : ℝ) * p ^ 5 * q ^ 3 +
      (111326274731376 : ℝ) * p ^ 6 * q ^ 2 +
      (11605068168672 : ℝ) * p ^ 7 * q +
      (451214542196 : ℝ) * p ^ 8 := by
          rw [hs_eq]; dsimp only [R_den, R_num]; field_simp [hpq_pos.ne']; ring
        have hnn : 0 ≤ (102843675 : ℝ) * (p + q) ^ 8 *
            ((9467 : ℝ) / 62700 * (2 * s ^ 2 - 1) * R_den 2 s +
             (38 : ℝ) * R_den 2 s - (2 * s ^ 2 - 1) * R_num 2 s) := by
          rw [hid]; positivity
        exact nonneg_of_mul_nonneg_right hnn (by positivity)
      · set p := (31 : ℝ) / 3 - s
        set q := s - 8
        have hp : 0 ≤ p := by dsimp only [p]; linarith
        have hq : 0 ≤ q := by dsimp only [q]; linarith
        have hpq_pos : 0 < p + q := by dsimp only [p, q]; linarith
        have hs_eq : s = (8 * p + (31 : ℝ) / 3 * q) / (p + q) := by
          have hpq : p + q = (7 : ℝ) / 3 := by dsimp only [p, q]; ring
          rw [hpq]; dsimp only [p, q]; ring
        have hid : (205687350 : ℝ) * (p + q) ^ 8 *
            ((9467 : ℝ) / 62700 * (2 * s ^ 2 - 1) * R_den 2 s +
             (38 : ℝ) * R_den 2 s - (2 * s ^ 2 - 1) * R_num 2 s) =
            (55221521801350 : ℝ) * q ^ 8 +
      (85305299704788 : ℝ) * p * q ^ 7 +
      (272791776984867 : ℝ) * p ^ 2 * q ^ 6 +
      (1616569682384664 : ℝ) * p ^ 3 * q ^ 5 +
      (3800414967743961 : ℝ) * p ^ 4 * q ^ 4 +
      (4398847087009410 : ℝ) * p ^ 5 * q ^ 3 +
      (2746128199458546 : ℝ) * p ^ 6 * q ^ 2 +
      (892974731093496 : ℝ) * p ^ 7 * q +
      (119249484945768 : ℝ) * p ^ 8 := by
          rw [hs_eq]; dsimp only [R_den, R_num]; field_simp [hpq_pos.ne']; ring
        have hnn : 0 ≤ (205687350 : ℝ) * (p + q) ^ 8 *
            ((9467 : ℝ) / 62700 * (2 * s ^ 2 - 1) * R_den 2 s +
             (38 : ℝ) * R_den 2 s - (2 * s ^ 2 - 1) * R_num 2 s) := by
          rw [hid]; positivity
        exact nonneg_of_mul_nonneg_right hnn (by positivity)
    have hmul_neg : ((1 : ℝ) / 100 / (19 : ℝ) -
        (2 * (2 : ℝ) + 1) / (2 * (19 : ℝ) - 2 * (2 : ℝ) - 1) -
        2 * (19 : ℝ) * ((2 : ℝ) - 1) / (2 * s ^ 2 - 1) + R_val 2 s) *
        ((2 * s ^ 2 - 1) * R_den 2 s) =
        -((9467 : ℝ) / 62700 * (2 * s ^ 2 - 1) * R_den 2 s +
          (38 : ℝ) * R_den 2 s - (2 * s ^ 2 - 1) * R_num 2 s) := by
      dsimp only [R_val]; field_simp [h2s2_pos.ne', hD_pos.ne']; ring
    exact nonpos_of_mul_nonpos_left (by linarith) (mul_pos h2s2_pos hD_pos)
  · refine U_case2_step (b := 2) (by norm_num) (by linarith) (by linarith) (by norm_num) ?_
    set v := s - (31 : ℝ) / 3
    have hv : 0 ≤ v := by dsimp only [v]; linarith
    have hs_eq : s = (31 : ℝ) / 3 + v := by dsimp only [v]; ring
    have hid : (39858075 : ℝ) * (4 * ((2 : ℝ) - 1) *
        (2 * (2 : ℝ) + 1 - 2 * ((1 : ℝ) / 100)) *
        (2 * s ^ 2 - 1) * (R_den 2 s) ^ 2 -
        (R_num 2 s * (2 * s ^ 2 - 1) -
          (2 * (2 : ℝ) + 1) * ((2 : ℝ) - 1) * R_den 2 s) ^ 2) =
        (2607412093261390453325 : ℝ) +
      12954832655556432858600 * v +
      14079815264502279472158 * v ^ 2 +
      7744236780237379726320 * v ^ 3 +
      2670106486858889401989 * v ^ 4 +
      634264058211828161436 * v ^ 5 +
      109036600421316144588 * v ^ 6 +
      13923691742585720484 * v ^ 7 +
      1335654089527742892 * v ^ 8 +
      96183343963520136 * v ^ 9 +
      5133349287313668 * v ^ 10 +
      197310635397864 * v ^ 11 +
      5171420484540 * v ^ 12 +
      82828268496 * v ^ 13 +
      612220032 * v ^ 14 := by
      rw [hs_eq]; dsimp only [R_den, R_num]; ring
    have hnn : 0 ≤ (39858075 : ℝ) * (4 * ((2 : ℝ) - 1) *
        (2 * (2 : ℝ) + 1 - 2 * ((1 : ℝ) / 100)) *
        (2 * s ^ 2 - 1) * (R_den 2 s) ^ 2 -
        (R_num 2 s * (2 * s ^ 2 - 1) -
          (2 * (2 : ℝ) + 1) * ((2 : ℝ) - 1) * R_den 2 s) ^ 2) := by
      rw [hid]; positivity
    exact nonneg_of_mul_nonneg_right hnn (by norm_num)


private lemma U_le_zero_b3 {n s : ℝ} (hn : (17 : ℝ) ≤ n) (hs : 4 ≤ s) :
    (1 : ℝ) / 25 / n - (2 * (3 : ℝ) + 1) / (2 * n - 2 * (3 : ℝ) - 1) -
      2 * n * ((3 : ℝ) - 1) / (2 * s ^ 2 - 1) + R_val 3 s ≤ 0 := by
  by_cases hle : s ≤ 10
  · refine U_case1_step (b := 3) (n0 := 17) (sR := 10)
      (by norm_num) hn (by norm_num) (by norm_num) (by linarith) hle (by norm_num) (by norm_num) ?_
    have hD_pos : 0 < R_den 3 s := R_den_pos (by norm_num) (by linarith)
    have h2s2_pos : 0 < 2 * s ^ 2 - 1 := by nlinarith
    have hgoal : 0 ≤ ((2948 : ℝ) / 11475 * (2 * s ^ 2 - 1) * R_den 3 s +
        (68 : ℝ) * R_den 3 s - (2 * s ^ 2 - 1) * R_num 3 s) := by
      by_cases hmid : s ≤ 7
      · set p := 7 - s
        set q := s - 4
        have hp : 0 ≤ p := by dsimp only [p]; linarith
        have hq : 0 ≤ q := by dsimp only [q]; linarith
        have hpq_pos : 0 < p + q := by dsimp only [p, q]; linarith
        have hs_eq : s = (4 * p + 7 * q) / (p + q) := by
          have hpq : p + q = 3 := by dsimp only [p, q]; ring
          rw [hpq]; dsimp only [p, q]; ring
        have hid : (3825 : ℝ) * (p + q) ^ 8 *
            ((2948 : ℝ) / 11475 * (2 * s ^ 2 - 1) * R_den 3 s +
             (68 : ℝ) * R_den 3 s - (2 * s ^ 2 - 1) * R_num 3 s) =
            (1864169756 : ℝ) * q ^ 8 +
      (13520392356 : ℝ) * p * q ^ 7 +
      (39368672947 : ℝ) * p ^ 2 * q ^ 6 +
      (59950878034 : ℝ) * p ^ 3 * q ^ 5 +
      (52762802355 : ℝ) * p ^ 4 * q ^ 4 +
      (27672859718 : ℝ) * p ^ 5 * q ^ 3 +
      (8447356859 : ℝ) * p ^ 6 * q ^ 2 +
      (1358704680 : ℝ) * p ^ 7 * q +
      (85621975 : ℝ) * p ^ 8 := by
          rw [hs_eq]; dsimp only [R_den, R_num]; field_simp [hpq_pos.ne']; ring
        have hnn : 0 ≤ (3825 : ℝ) * (p + q) ^ 8 *
            ((2948 : ℝ) / 11475 * (2 * s ^ 2 - 1) * R_den 3 s +
             (68 : ℝ) * R_den 3 s - (2 * s ^ 2 - 1) * R_num 3 s) := by
          rw [hid]; positivity
        exact nonneg_of_mul_nonneg_right hnn (by positivity)
      · set p := 10 - s
        set q := s - 7
        have hp : 0 ≤ p := by dsimp only [p]; linarith
        have hq : 0 ≤ q := by dsimp only [q]; linarith
        have hpq_pos : 0 < p + q := by dsimp only [p, q]; linarith
        have hs_eq : s = (7 * p + 10 * q) / (p + q) := by
          have hpq : p + q = 3 := by dsimp only [p, q]; ring
          rw [hpq]; dsimp only [p, q]; ring
        have hid : (3825 : ℝ) * (p + q) ^ 8 *
            ((2948 : ℝ) / 11475 * (2 * s ^ 2 - 1) * R_den 3 s +
             (68 : ℝ) * R_den 3 s - (2 * s ^ 2 - 1) * R_num 3 s) =
            (1763807475 : ℝ) * q ^ 8 +
      (3255099260 : ℝ) * p * q ^ 7 +
      (16017259151 : ℝ) * p ^ 2 * q ^ 6 +
      (64554592674 : ℝ) * p ^ 3 * q ^ 5 +
      (117534665875 : ℝ) * p ^ 4 * q ^ 4 +
      (111908290114 : ℝ) * p ^ 5 * q ^ 3 +
      (58870192635 : ℝ) * p ^ 6 * q ^ 2 +
      (16306323740 : ℝ) * p ^ 7 * q +
      (1864169756 : ℝ) * p ^ 8 := by
          rw [hs_eq]; dsimp only [R_den, R_num]; field_simp [hpq_pos.ne']; ring
        have hnn : 0 ≤ (3825 : ℝ) * (p + q) ^ 8 *
            ((2948 : ℝ) / 11475 * (2 * s ^ 2 - 1) * R_den 3 s +
             (68 : ℝ) * R_den 3 s - (2 * s ^ 2 - 1) * R_num 3 s) := by
          rw [hid]; positivity
        exact nonneg_of_mul_nonneg_right hnn (by positivity)
    have hmul_neg : ((1 : ℝ) / 25 / (17 : ℝ) -
        (2 * (3 : ℝ) + 1) / (2 * (17 : ℝ) - 2 * (3 : ℝ) - 1) -
        2 * (17 : ℝ) * ((3 : ℝ) - 1) / (2 * s ^ 2 - 1) + R_val 3 s) *
        ((2 * s ^ 2 - 1) * R_den 3 s) =
        -((2948 : ℝ) / 11475 * (2 * s ^ 2 - 1) * R_den 3 s +
          (68 : ℝ) * R_den 3 s - (2 * s ^ 2 - 1) * R_num 3 s) := by
      dsimp only [R_val]; field_simp [h2s2_pos.ne', hD_pos.ne']; ring
    exact nonpos_of_mul_nonpos_left (by linarith) (mul_pos h2s2_pos hD_pos)
  · refine U_case2_step (b := 3) (by norm_num) (by linarith) (by linarith) (by norm_num) ?_
    set v := s - 10
    have hv : 0 ≤ v := by dsimp only [v]; linarith
    have hs_eq : s = 10 + v := by dsimp only [v]; ring
    have hid : (25 : ℝ) * (4 * ((3 : ℝ) - 1) *
        (2 * (3 : ℝ) + 1 - 2 * ((1 : ℝ) / 25)) *
        (2 * s ^ 2 - 1) * (R_den 3 s) ^ 2 -
        (R_num 3 s * (2 * s ^ 2 - 1) -
          (2 * (3 : ℝ) + 1) * ((3 : ℝ) - 1) * R_den 3 s) ^ 2) =
        (1685730948110975 : ℝ) +
      10849319123693800 * v +
      12813505202755550 * v ^ 2 +
      7523201359931440 * v ^ 3 +
      2752805838401151 * v ^ 4 +
      692039473661548 * v ^ 5 +
      125701061243008 * v ^ 6 +
      16941766657852 * v ^ 7 +
      1713964835616 * v ^ 8 +
      130095357464 * v ^ 9 +
      7315184092 * v ^ 10 +
      296134304 * v ^ 11 +
      8172336 * v ^ 12 +
      137792 * v ^ 13 +
      1072 * v ^ 14 := by
      rw [hs_eq]; dsimp only [R_den, R_num]; ring
    have hnn : 0 ≤ (25 : ℝ) * (4 * ((3 : ℝ) - 1) *
        (2 * (3 : ℝ) + 1 - 2 * ((1 : ℝ) / 25)) *
        (2 * s ^ 2 - 1) * (R_den 3 s) ^ 2 -
        (R_num 3 s * (2 * s ^ 2 - 1) -
          (2 * (3 : ℝ) + 1) * ((3 : ℝ) - 1) * R_den 3 s) ^ 2) := by
      rw [hid]; positivity
    exact nonneg_of_mul_nonneg_right hnn (by norm_num)


private lemma U_le_zero_b4 {n s : ℝ} (hn : (20 : ℝ) ≤ n) (hs : (16 : ℝ) / 3 ≤ s) :
    (7 : ℝ) / 100 / n - (2 * (4 : ℝ) + 1) / (2 * n - 2 * (4 : ℝ) - 1) -
      2 * n * ((4 : ℝ) - 1) / (2 * s ^ 2 - 1) + R_val 4 s ≤ 0 := by
  by_cases hle : s ≤ (25 : ℝ) / 2
  · refine U_case1_step (b := 4) (n0 := 20) (sR := (25 : ℝ) / 2)
      (by norm_num) hn (by norm_num) (by norm_num) (by linarith) hle (by norm_num) (by norm_num) ?_
    have hD_pos : 0 < R_den 4 s := R_den_pos (by norm_num) (by linarith)
    have h2s2_pos : 0 < 2 * s ^ 2 - 1 := by nlinarith
    have hgoal : 0 ≤ ((17783 : ℝ) / 62000 * (2 * s ^ 2 - 1) * R_den 4 s +
        (120 : ℝ) * R_den 4 s - (2 * s ^ 2 - 1) * R_num 4 s) := by
      by_cases hmid : s ≤ 9
      · set p := 9 - s
        set q := s - (16 : ℝ) / 3
        have hp : 0 ≤ p := by dsimp only [p]; linarith
        have hq : 0 ≤ q := by dsimp only [q]; linarith
        have hpq_pos : 0 < p + q := by dsimp only [p, q]; linarith
        have hs_eq : s = ((16 : ℝ) / 3 * p + 9 * q) / (p + q) := by
          have hpq : p + q = (11 : ℝ) / 3 := by dsimp only [p, q]; ring
          rw [hpq]; dsimp only [p, q]; ring
        have hid : (203391000 : ℝ) * (p + q) ^ 8 *
            ((17783 : ℝ) / 62000 * (2 * s ^ 2 - 1) * R_den 4 s +
             (120 : ℝ) * R_den 4 s - (2 * s ^ 2 - 1) * R_num 4 s) =
            (525510259501500 : ℝ) * q ^ 8 +
      (3928300549982100 : ℝ) * p * q ^ 7 +
      (11735725442654025 : ℝ) * p ^ 2 * q ^ 6 +
      (18258338953966032 : ℝ) * p ^ 3 * q ^ 5 +
      (16373070377497287 : ℝ) * p ^ 4 * q ^ 4 +
      (8737864205489802 : ℝ) * p ^ 5 * q ^ 3 +
      (2714387047925904 : ℝ) * p ^ 6 * q ^ 2 +
      (445455227234496 : ℝ) * p ^ 7 * q +
      (28889697055360 : ℝ) * p ^ 8 := by
          rw [hs_eq]; dsimp only [R_den, R_num]; field_simp [hpq_pos.ne']; ring
        have hnn : 0 ≤ (203391000 : ℝ) * (p + q) ^ 8 *
            ((17783 : ℝ) / 62000 * (2 * s ^ 2 - 1) * R_den 4 s +
             (120 : ℝ) * R_den 4 s - (2 * s ^ 2 - 1) * R_num 4 s) := by
          rw [hid]; positivity
        exact nonneg_of_mul_nonneg_right hnn (by positivity)
      · set p := (25 : ℝ) / 2 - s
        set q := s - 9
        have hp : 0 ≤ p := by dsimp only [p]; linarith
        have hq : 0 ≤ q := by dsimp only [q]; linarith
        have hpq_pos : 0 < p + q := by dsimp only [p, q]; linarith
        have hs_eq : s = (9 * p + (25 : ℝ) / 2 * q) / (p + q) := by
          have hpq : p + q = (7 : ℝ) / 2 := by dsimp only [p, q]; ring
          rw [hpq]; dsimp only [p, q]; ring
        have hid : (3968000 : ℝ) * (p + q) ^ 8 *
            ((17783 : ℝ) / 62000 * (2 * s ^ 2 - 1) * R_den 4 s +
             (120 : ℝ) * R_den 4 s - (2 * s ^ 2 - 1) * R_num 4 s) =
            (8189528185125 : ℝ) * q ^ 8 +
      (7351726500300 : ℝ) * p * q ^ 7 +
      (45447974207398 : ℝ) * p ^ 2 * q ^ 6 +
      (266355613418328 : ℝ) * p ^ 3 * q ^ 5 +
      (547448270264336 : ℝ) * p ^ 4 * q ^ 4 +
      (554757647142048 : ℝ) * p ^ 5 * q ^ 3 +
      (304383525437600 : ℝ) * p ^ 6 * q ^ 2 +
      (87154091449600 : ℝ) * p ^ 7 * q +
      (10252295872000 : ℝ) * p ^ 8 := by
          rw [hs_eq]; dsimp only [R_den, R_num]; field_simp [hpq_pos.ne']; ring
        have hnn : 0 ≤ (3968000 : ℝ) * (p + q) ^ 8 *
            ((17783 : ℝ) / 62000 * (2 * s ^ 2 - 1) * R_den 4 s +
             (120 : ℝ) * R_den 4 s - (2 * s ^ 2 - 1) * R_num 4 s) := by
          rw [hid]; positivity
        exact nonneg_of_mul_nonneg_right hnn (by positivity)
    have hmul_neg : ((7 : ℝ) / 100 / (20 : ℝ) -
        (2 * (4 : ℝ) + 1) / (2 * (20 : ℝ) - 2 * (4 : ℝ) - 1) -
        2 * (20 : ℝ) * ((4 : ℝ) - 1) / (2 * s ^ 2 - 1) + R_val 4 s) *
        ((2 * s ^ 2 - 1) * R_den 4 s) =
        -((17783 : ℝ) / 62000 * (2 * s ^ 2 - 1) * R_den 4 s +
          (120 : ℝ) * R_den 4 s - (2 * s ^ 2 - 1) * R_num 4 s) := by
      dsimp only [R_val]; field_simp [h2s2_pos.ne', hD_pos.ne']; ring
    exact nonpos_of_mul_nonpos_left (by linarith) (mul_pos h2s2_pos hD_pos)
  · refine U_case2_step (b := 4) (by norm_num) (by linarith) (by linarith) (by norm_num) ?_
    set v := s - (25 : ℝ) / 2
    have hv : 0 ≤ v := by dsimp only [v]; linarith
    have hs_eq : s = (25 : ℝ) / 2 + v := by dsimp only [v]; ring
    have hid : (25600 : ℝ) * (4 * ((4 : ℝ) - 1) *
        (2 * (4 : ℝ) + 1 - 2 * ((7 : ℝ) / 100)) *
        (2 * s ^ 2 - 1) * (R_den 4 s) ^ 2 -
        (R_num 4 s * (2 * s ^ 2 - 1) -
          (2 * (4 : ℝ) + 1) * ((4 : ℝ) - 1) * R_den 4 s) ^ 2) =
        (11116996157223868275 : ℝ) +
      223513060947143152500 * v +
      234010392203113695000 * v ^ 2 +
      115120175479106052000 * v ^ 3 +
      34733507286496637648 * v ^ 4 +
      7150525469629949120 * v ^ 5 +
      1059729807257933568 * v ^ 6 +
      116281283068500992 * v ^ 7 +
      9563654959021312 * v ^ 8 +
      589554543954944 * v ^ 9 +
      26904234711040 * v ^ 10 +
      883476963328 * v ^ 11 +
      19769864192 * v ^ 12 +
      270221312 * v ^ 13 +
      1703936 * v ^ 14 := by
      rw [hs_eq]; dsimp only [R_den, R_num]; ring
    have hnn : 0 ≤ (25600 : ℝ) * (4 * ((4 : ℝ) - 1) *
        (2 * (4 : ℝ) + 1 - 2 * ((7 : ℝ) / 100)) *
        (2 * s ^ 2 - 1) * (R_den 4 s) ^ 2 -
        (R_num 4 s * (2 * s ^ 2 - 1) -
          (2 * (4 : ℝ) + 1) * ((4 : ℝ) - 1) * R_den 4 s) ^ 2) := by
      rw [hid]; positivity
    exact nonneg_of_mul_nonneg_right hnn (by norm_num)


private lemma poly_bge5_C1L {B p q : ℝ} (hB : 0 ≤ B) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ ((57162722325917625 : ℝ) + 114013668928900050 * B + 99530930245299030 * B ^ 2 + 50428474189637220 * B ^ 3 + 16503913717778340 * B ^ 4 + 3660052252396500 * B ^ 5 + 558963174982050 * B ^ 6 + 58240076595300 * B ^ 7 + 3975407494875 * B ^ 8 + 161080751250 * B ^ 9 + 2952450000 * B ^ 10) * q ^ 8 +
      ((508895556547059000 : ℝ) + 990100156152621600 * B + 853274806269951060 * B ^ 2 + 430513030708650720 * B ^ 3 + 141237337954397580 * B ^ 4 + 31559602001342760 * B ^ 5 + 4875270874374060 * B ^ 6 + 515190354957360 * B ^ 7 + 35713749584700 * B ^ 8 + 1469338137000 * B ^ 9 + 27293760000 * B ^ 10) * p * q ^ 7 +
      ((1707244981404275250 : ℝ) + 3274784388109067400 * B + 2798498342089176930 * B ^ 2 + 1406222616623837292 * B ^ 3 + 461020245482413890 * B ^ 4 + 103213497523425912 * B ^ 5 + 16005597273885870 * B ^ 6 + 1700030448608940 * B ^ 7 + 118521812300220 * B ^ 8 + 4903634975400 * B ^ 9 + 91527408000 * B ^ 10) * p ^ 2 * q ^ 6 +
      ((2729100983822955000 : ℝ) + 5185037295290084400 * B + 4400334513761717160 * B ^ 2 + 2200390269859819296 * B ^ 3 + 719036101882604520 * B ^ 4 + 160654355821113840 * B ^ 5 + 24885799921993752 * B ^ 6 + 2641953669848640 * B ^ 7 + 184158157811040 * B ^ 8 + 7618040357760 * B ^ 9 + 142132838400 * B ^ 10) * p ^ 3 * q ^ 5 +
      ((2381578628173290000 : ℝ) + 4490231525243856000 * B + 3786638852102664600 * B ^ 2 + 1883557167481659600 * B ^ 3 + 612781242002919360 * B ^ 4 + 136398050777082528 * B ^ 5 + 21059228192505048 * B ^ 6 + 2229149525157072 * B ^ 7 + 154957373948160 * B ^ 8 + 6392842807680 * B ^ 9 + 118942629120 * B ^ 10) * p ^ 4 * q ^ 4 +
      ((1196479124197812000 : ℝ) + 2241362117260324800 * B + 1879289156793696480 * B ^ 2 + 929926029727850400 * B ^ 3 + 301085473206329280 * B ^ 4 + 66719073665355552 * B ^ 5 + 10257599575081152 * B ^ 6 + 1081360037350656 * B ^ 7 + 74868679759104 * B ^ 8 + 3076311329280 * B ^ 9 + 57000222720 * B ^ 10) * p ^ 5 * q ^ 3 +
      ((342344204268444000 : ℝ) + 638173055050473600 * B + 532592336377100160 * B ^ 2 + 262362948509672640 * B ^ 3 + 84576159181009440 * B ^ 4 + 18661061799108288 * B ^ 5 + 2856638713162752 * B ^ 6 + 299823934023936 * B ^ 7 + 20663831397888 * B ^ 8 + 844979982336 * B ^ 9 + 15575777280 * B ^ 10) * p ^ 6 * q ^ 2 +
      ((50959373335104000 : ℝ) + 94815376645478400 * B + 78966609258554880 * B ^ 2 + 38813133755177472 * B ^ 3 + 12481047971642880 * B ^ 4 + 2746218184963584 * B ^ 5 + 419061148792320 * B ^ 6 + 43821657455616 * B ^ 7 + 3007123021824 * B ^ 8 + 122336280576 * B ^ 9 + 2241331200 * B ^ 10) * p ^ 7 * q +
      ((2966133372800000 : ℝ) + 5549132750118400 * B + 4642945310991360 * B ^ 2 + 2290708072091136 * B ^ 3 + 738751329684480 * B ^ 4 + 162854953771008 * B ^ 5 + 24868209905664 * B ^ 6 + 2598574546944 * B ^ 7 + 177880793088 * B ^ 8 + 7203979264 * B ^ 9 + 131072000 * B ^ 10) * p ^ 8 := by
  have ht0 : 0 ≤ ((57162722325917625 : ℝ) + 114013668928900050 * B + 99530930245299030 * B ^ 2 + 50428474189637220 * B ^ 3 + 16503913717778340 * B ^ 4 + 3660052252396500 * B ^ 5 + 558963174982050 * B ^ 6 + 58240076595300 * B ^ 7 + 3975407494875 * B ^ 8 + 161080751250 * B ^ 9 + 2952450000 * B ^ 10) * q ^ 8 := by
    have hi : 0 ≤ ((57162722325917625 : ℝ) + 114013668928900050 * B + 99530930245299030 * B ^ 2 + 50428474189637220 * B ^ 3 + 16503913717778340 * B ^ 4 + 3660052252396500 * B ^ 5 + 558963174982050 * B ^ 6 + 58240076595300 * B ^ 7 + 3975407494875 * B ^ 8 + 161080751250 * B ^ 9 + 2952450000 * B ^ 10) := by positivity
    positivity
  have ht1 : 0 ≤ ((508895556547059000 : ℝ) + 990100156152621600 * B + 853274806269951060 * B ^ 2 + 430513030708650720 * B ^ 3 + 141237337954397580 * B ^ 4 + 31559602001342760 * B ^ 5 + 4875270874374060 * B ^ 6 + 515190354957360 * B ^ 7 + 35713749584700 * B ^ 8 + 1469338137000 * B ^ 9 + 27293760000 * B ^ 10) * p * q ^ 7 := by
    have hi : 0 ≤ ((508895556547059000 : ℝ) + 990100156152621600 * B + 853274806269951060 * B ^ 2 + 430513030708650720 * B ^ 3 + 141237337954397580 * B ^ 4 + 31559602001342760 * B ^ 5 + 4875270874374060 * B ^ 6 + 515190354957360 * B ^ 7 + 35713749584700 * B ^ 8 + 1469338137000 * B ^ 9 + 27293760000 * B ^ 10) := by positivity
    positivity
  have ht2 : 0 ≤ ((1707244981404275250 : ℝ) + 3274784388109067400 * B + 2798498342089176930 * B ^ 2 + 1406222616623837292 * B ^ 3 + 461020245482413890 * B ^ 4 + 103213497523425912 * B ^ 5 + 16005597273885870 * B ^ 6 + 1700030448608940 * B ^ 7 + 118521812300220 * B ^ 8 + 4903634975400 * B ^ 9 + 91527408000 * B ^ 10) * p ^ 2 * q ^ 6 := by
    have hi : 0 ≤ ((1707244981404275250 : ℝ) + 3274784388109067400 * B + 2798498342089176930 * B ^ 2 + 1406222616623837292 * B ^ 3 + 461020245482413890 * B ^ 4 + 103213497523425912 * B ^ 5 + 16005597273885870 * B ^ 6 + 1700030448608940 * B ^ 7 + 118521812300220 * B ^ 8 + 4903634975400 * B ^ 9 + 91527408000 * B ^ 10) := by positivity
    positivity
  have ht3 : 0 ≤ ((2729100983822955000 : ℝ) + 5185037295290084400 * B + 4400334513761717160 * B ^ 2 + 2200390269859819296 * B ^ 3 + 719036101882604520 * B ^ 4 + 160654355821113840 * B ^ 5 + 24885799921993752 * B ^ 6 + 2641953669848640 * B ^ 7 + 184158157811040 * B ^ 8 + 7618040357760 * B ^ 9 + 142132838400 * B ^ 10) * p ^ 3 * q ^ 5 := by
    have hi : 0 ≤ ((2729100983822955000 : ℝ) + 5185037295290084400 * B + 4400334513761717160 * B ^ 2 + 2200390269859819296 * B ^ 3 + 719036101882604520 * B ^ 4 + 160654355821113840 * B ^ 5 + 24885799921993752 * B ^ 6 + 2641953669848640 * B ^ 7 + 184158157811040 * B ^ 8 + 7618040357760 * B ^ 9 + 142132838400 * B ^ 10) := by positivity
    positivity
  have ht4 : 0 ≤ ((2381578628173290000 : ℝ) + 4490231525243856000 * B + 3786638852102664600 * B ^ 2 + 1883557167481659600 * B ^ 3 + 612781242002919360 * B ^ 4 + 136398050777082528 * B ^ 5 + 21059228192505048 * B ^ 6 + 2229149525157072 * B ^ 7 + 154957373948160 * B ^ 8 + 6392842807680 * B ^ 9 + 118942629120 * B ^ 10) * p ^ 4 * q ^ 4 := by
    have hi : 0 ≤ ((2381578628173290000 : ℝ) + 4490231525243856000 * B + 3786638852102664600 * B ^ 2 + 1883557167481659600 * B ^ 3 + 612781242002919360 * B ^ 4 + 136398050777082528 * B ^ 5 + 21059228192505048 * B ^ 6 + 2229149525157072 * B ^ 7 + 154957373948160 * B ^ 8 + 6392842807680 * B ^ 9 + 118942629120 * B ^ 10) := by positivity
    positivity
  have ht5 : 0 ≤ ((1196479124197812000 : ℝ) + 2241362117260324800 * B + 1879289156793696480 * B ^ 2 + 929926029727850400 * B ^ 3 + 301085473206329280 * B ^ 4 + 66719073665355552 * B ^ 5 + 10257599575081152 * B ^ 6 + 1081360037350656 * B ^ 7 + 74868679759104 * B ^ 8 + 3076311329280 * B ^ 9 + 57000222720 * B ^ 10) * p ^ 5 * q ^ 3 := by
    have hi : 0 ≤ ((1196479124197812000 : ℝ) + 2241362117260324800 * B + 1879289156793696480 * B ^ 2 + 929926029727850400 * B ^ 3 + 301085473206329280 * B ^ 4 + 66719073665355552 * B ^ 5 + 10257599575081152 * B ^ 6 + 1081360037350656 * B ^ 7 + 74868679759104 * B ^ 8 + 3076311329280 * B ^ 9 + 57000222720 * B ^ 10) := by positivity
    positivity
  have ht6 : 0 ≤ ((342344204268444000 : ℝ) + 638173055050473600 * B + 532592336377100160 * B ^ 2 + 262362948509672640 * B ^ 3 + 84576159181009440 * B ^ 4 + 18661061799108288 * B ^ 5 + 2856638713162752 * B ^ 6 + 299823934023936 * B ^ 7 + 20663831397888 * B ^ 8 + 844979982336 * B ^ 9 + 15575777280 * B ^ 10) * p ^ 6 * q ^ 2 := by
    have hi : 0 ≤ ((342344204268444000 : ℝ) + 638173055050473600 * B + 532592336377100160 * B ^ 2 + 262362948509672640 * B ^ 3 + 84576159181009440 * B ^ 4 + 18661061799108288 * B ^ 5 + 2856638713162752 * B ^ 6 + 299823934023936 * B ^ 7 + 20663831397888 * B ^ 8 + 844979982336 * B ^ 9 + 15575777280 * B ^ 10) := by positivity
    positivity
  have ht7 : 0 ≤ ((50959373335104000 : ℝ) + 94815376645478400 * B + 78966609258554880 * B ^ 2 + 38813133755177472 * B ^ 3 + 12481047971642880 * B ^ 4 + 2746218184963584 * B ^ 5 + 419061148792320 * B ^ 6 + 43821657455616 * B ^ 7 + 3007123021824 * B ^ 8 + 122336280576 * B ^ 9 + 2241331200 * B ^ 10) * p ^ 7 * q := by
    have hi : 0 ≤ ((50959373335104000 : ℝ) + 94815376645478400 * B + 78966609258554880 * B ^ 2 + 38813133755177472 * B ^ 3 + 12481047971642880 * B ^ 4 + 2746218184963584 * B ^ 5 + 419061148792320 * B ^ 6 + 43821657455616 * B ^ 7 + 3007123021824 * B ^ 8 + 122336280576 * B ^ 9 + 2241331200 * B ^ 10) := by positivity
    positivity
  have ht8 : 0 ≤ ((2966133372800000 : ℝ) + 5549132750118400 * B + 4642945310991360 * B ^ 2 + 2290708072091136 * B ^ 3 + 738751329684480 * B ^ 4 + 162854953771008 * B ^ 5 + 24868209905664 * B ^ 6 + 2598574546944 * B ^ 7 + 177880793088 * B ^ 8 + 7203979264 * B ^ 9 + 131072000 * B ^ 10) * p ^ 8 := by
    have hi : 0 ≤ ((2966133372800000 : ℝ) + 5549132750118400 * B + 4642945310991360 * B ^ 2 + 2290708072091136 * B ^ 3 + 738751329684480 * B ^ 4 + 162854953771008 * B ^ 5 + 24868209905664 * B ^ 6 + 2598574546944 * B ^ 7 + 177880793088 * B ^ 8 + 7203979264 * B ^ 9 + 131072000 * B ^ 10) := by positivity
    positivity
  linarith

private lemma poly_bge5_C1R {B p q : ℝ} (hB : 0 ≤ B) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ ((1795108147315419 : ℝ) + 3886255989282986 * B + 3350188731212144 * B ^ 2 + 1576195238203616 * B ^ 3 + 454659361281792 * B ^ 4 + 84167258033664 * B ^ 5 + 10040964108288 * B ^ 6 + 744793251840 * B ^ 7 + 31082545152 * B ^ 8 + 552075264 * B ^ 9) * q ^ 8 +
      ((4793886825232344 : ℝ) + 14816550699753304 * B + 14740006128050720 * B ^ 2 + 7481729348271712 * B ^ 3 + 2256496247821952 * B ^ 4 + 428824050903040 * B ^ 5 + 51832242360320 * B ^ 6 + 3850426933248 * B ^ 7 + 158862311424 * B ^ 8 + 2739142656 * B ^ 9) * p * q ^ 7 +
      ((10589227199729544 : ℝ) + 40868093031793264 * B + 44018170213510448 * B ^ 2 + 23634899568496256 * B ^ 3 + 7536242520899072 * B ^ 4 + 1532294474879104 * B ^ 5 + 203585794084864 * B ^ 6 + 17561810104320 * B ^ 7 + 948311949312 * B ^ 8 + 29524525056 * B ^ 9 + 424673280 * B ^ 10) * p ^ 2 * q ^ 6 +
      ((35184901340752960 : ℝ) + 104322058619256512 * B + 106416616847382816 * B ^ 2 + 56972158629379488 * B ^ 3 + 18603852648863232 * B ^ 4 + 3959423921488512 * B ^ 5 + 563775794027520 * B ^ 6 + 53624585486336 * B ^ 7 + 3302616285184 * B ^ 8 + 121028444160 * B ^ 9 + 2052587520 * B ^ 10) * p ^ 3 * q ^ 5 +
      ((73620136529929280 : ℝ) + 179139912118586048 * B + 171203158107735776 * B ^ 2 + 89865706200710848 * B ^ 3 + 29460434422267168 * B ^ 4 + 6396562649131328 * B ^ 5 + 941186625853440 * B ^ 6 + 93501958328832 * B ^ 7 + 6059070402560 * B ^ 8 + 233816678400 * B ^ 9 + 4131717120 * B ^ 10) * p ^ 4 * q ^ 4 +
      ((83050411312182656 : ℝ) + 182981993399350144 * B + 167696799816321536 * B ^ 2 + 86636795986529280 * B ^ 3 + 28374244889228928 * B ^ 4 + 6216313290635904 * B ^ 5 + 929542026455552 * B ^ 6 + 94309129771520 * B ^ 7 + 6255869224960 * B ^ 8 + 246821519360 * B ^ 9 + 4433510400 * B ^ 10) * p ^ 5 * q ^ 3 +
      ((51518064416618880 : ℝ) + 107726486382173952 * B + 96297277214964736 * B ^ 2 + 49243209977560064 * B ^ 3 + 16109554531984256 * B ^ 4 + 3547256723711232 * B ^ 5 + 535417036890880 * B ^ 6 + 54981638272000 * B ^ 7 + 3695255941120 * B ^ 8 + 147579238400 * B ^ 9 + 2674688000 * B ^ 10) * p ^ 6 * q ^ 2 +
      ((16721613851750400 : ℝ) + 33945421639086080 * B + 29896523254208000 * B ^ 2 + 15195960121781760 * B ^ 3 + 4969975507921920 * B ^ 4 + 1098476587852800 * B ^ 5 + 166883284672000 * B ^ 6 + 17277868418560 * B ^ 7 + 1171450163200 * B ^ 8 + 47167232000 * B ^ 9 + 860160000 * B ^ 10) * p ^ 7 * q +
      ((2230400383392000 : ℝ) + 4448635763724800 * B + 3883541859898880 * B ^ 2 + 1967640510981120 * B ^ 3 + 643957005296640 * B ^ 4 + 142809537664000 * B ^ 5 + 21809872396800 * B ^ 6 + 2272437068800 * B ^ 7 + 155114208000 * B ^ 8 + 6285120000 * B ^ 9 + 115200000 * B ^ 10) * p ^ 8 := by
  have ht0 : 0 ≤ ((1795108147315419 : ℝ) + 3886255989282986 * B + 3350188731212144 * B ^ 2 + 1576195238203616 * B ^ 3 + 454659361281792 * B ^ 4 + 84167258033664 * B ^ 5 + 10040964108288 * B ^ 6 + 744793251840 * B ^ 7 + 31082545152 * B ^ 8 + 552075264 * B ^ 9) * q ^ 8 := by
    have hi : 0 ≤ ((1795108147315419 : ℝ) + 3886255989282986 * B + 3350188731212144 * B ^ 2 + 1576195238203616 * B ^ 3 + 454659361281792 * B ^ 4 + 84167258033664 * B ^ 5 + 10040964108288 * B ^ 6 + 744793251840 * B ^ 7 + 31082545152 * B ^ 8 + 552075264 * B ^ 9) := by positivity
    positivity
  have ht1 : 0 ≤ ((4793886825232344 : ℝ) + 14816550699753304 * B + 14740006128050720 * B ^ 2 + 7481729348271712 * B ^ 3 + 2256496247821952 * B ^ 4 + 428824050903040 * B ^ 5 + 51832242360320 * B ^ 6 + 3850426933248 * B ^ 7 + 158862311424 * B ^ 8 + 2739142656 * B ^ 9) * p * q ^ 7 := by
    have hi : 0 ≤ ((4793886825232344 : ℝ) + 14816550699753304 * B + 14740006128050720 * B ^ 2 + 7481729348271712 * B ^ 3 + 2256496247821952 * B ^ 4 + 428824050903040 * B ^ 5 + 51832242360320 * B ^ 6 + 3850426933248 * B ^ 7 + 158862311424 * B ^ 8 + 2739142656 * B ^ 9) := by positivity
    positivity
  have ht2 : 0 ≤ ((10589227199729544 : ℝ) + 40868093031793264 * B + 44018170213510448 * B ^ 2 + 23634899568496256 * B ^ 3 + 7536242520899072 * B ^ 4 + 1532294474879104 * B ^ 5 + 203585794084864 * B ^ 6 + 17561810104320 * B ^ 7 + 948311949312 * B ^ 8 + 29524525056 * B ^ 9 + 424673280 * B ^ 10) * p ^ 2 * q ^ 6 := by
    have hi : 0 ≤ ((10589227199729544 : ℝ) + 40868093031793264 * B + 44018170213510448 * B ^ 2 + 23634899568496256 * B ^ 3 + 7536242520899072 * B ^ 4 + 1532294474879104 * B ^ 5 + 203585794084864 * B ^ 6 + 17561810104320 * B ^ 7 + 948311949312 * B ^ 8 + 29524525056 * B ^ 9 + 424673280 * B ^ 10) := by positivity
    positivity
  have ht3 : 0 ≤ ((35184901340752960 : ℝ) + 104322058619256512 * B + 106416616847382816 * B ^ 2 + 56972158629379488 * B ^ 3 + 18603852648863232 * B ^ 4 + 3959423921488512 * B ^ 5 + 563775794027520 * B ^ 6 + 53624585486336 * B ^ 7 + 3302616285184 * B ^ 8 + 121028444160 * B ^ 9 + 2052587520 * B ^ 10) * p ^ 3 * q ^ 5 := by
    have hi : 0 ≤ ((35184901340752960 : ℝ) + 104322058619256512 * B + 106416616847382816 * B ^ 2 + 56972158629379488 * B ^ 3 + 18603852648863232 * B ^ 4 + 3959423921488512 * B ^ 5 + 563775794027520 * B ^ 6 + 53624585486336 * B ^ 7 + 3302616285184 * B ^ 8 + 121028444160 * B ^ 9 + 2052587520 * B ^ 10) := by positivity
    positivity
  have ht4 : 0 ≤ ((73620136529929280 : ℝ) + 179139912118586048 * B + 171203158107735776 * B ^ 2 + 89865706200710848 * B ^ 3 + 29460434422267168 * B ^ 4 + 6396562649131328 * B ^ 5 + 941186625853440 * B ^ 6 + 93501958328832 * B ^ 7 + 6059070402560 * B ^ 8 + 233816678400 * B ^ 9 + 4131717120 * B ^ 10) * p ^ 4 * q ^ 4 := by
    have hi : 0 ≤ ((73620136529929280 : ℝ) + 179139912118586048 * B + 171203158107735776 * B ^ 2 + 89865706200710848 * B ^ 3 + 29460434422267168 * B ^ 4 + 6396562649131328 * B ^ 5 + 941186625853440 * B ^ 6 + 93501958328832 * B ^ 7 + 6059070402560 * B ^ 8 + 233816678400 * B ^ 9 + 4131717120 * B ^ 10) := by positivity
    positivity
  have ht5 : 0 ≤ ((83050411312182656 : ℝ) + 182981993399350144 * B + 167696799816321536 * B ^ 2 + 86636795986529280 * B ^ 3 + 28374244889228928 * B ^ 4 + 6216313290635904 * B ^ 5 + 929542026455552 * B ^ 6 + 94309129771520 * B ^ 7 + 6255869224960 * B ^ 8 + 246821519360 * B ^ 9 + 4433510400 * B ^ 10) * p ^ 5 * q ^ 3 := by
    have hi : 0 ≤ ((83050411312182656 : ℝ) + 182981993399350144 * B + 167696799816321536 * B ^ 2 + 86636795986529280 * B ^ 3 + 28374244889228928 * B ^ 4 + 6216313290635904 * B ^ 5 + 929542026455552 * B ^ 6 + 94309129771520 * B ^ 7 + 6255869224960 * B ^ 8 + 246821519360 * B ^ 9 + 4433510400 * B ^ 10) := by positivity
    positivity
  have ht6 : 0 ≤ ((51518064416618880 : ℝ) + 107726486382173952 * B + 96297277214964736 * B ^ 2 + 49243209977560064 * B ^ 3 + 16109554531984256 * B ^ 4 + 3547256723711232 * B ^ 5 + 535417036890880 * B ^ 6 + 54981638272000 * B ^ 7 + 3695255941120 * B ^ 8 + 147579238400 * B ^ 9 + 2674688000 * B ^ 10) * p ^ 6 * q ^ 2 := by
    have hi : 0 ≤ ((51518064416618880 : ℝ) + 107726486382173952 * B + 96297277214964736 * B ^ 2 + 49243209977560064 * B ^ 3 + 16109554531984256 * B ^ 4 + 3547256723711232 * B ^ 5 + 535417036890880 * B ^ 6 + 54981638272000 * B ^ 7 + 3695255941120 * B ^ 8 + 147579238400 * B ^ 9 + 2674688000 * B ^ 10) := by positivity
    positivity
  have ht7 : 0 ≤ ((16721613851750400 : ℝ) + 33945421639086080 * B + 29896523254208000 * B ^ 2 + 15195960121781760 * B ^ 3 + 4969975507921920 * B ^ 4 + 1098476587852800 * B ^ 5 + 166883284672000 * B ^ 6 + 17277868418560 * B ^ 7 + 1171450163200 * B ^ 8 + 47167232000 * B ^ 9 + 860160000 * B ^ 10) * p ^ 7 * q := by
    have hi : 0 ≤ ((16721613851750400 : ℝ) + 33945421639086080 * B + 29896523254208000 * B ^ 2 + 15195960121781760 * B ^ 3 + 4969975507921920 * B ^ 4 + 1098476587852800 * B ^ 5 + 166883284672000 * B ^ 6 + 17277868418560 * B ^ 7 + 1171450163200 * B ^ 8 + 47167232000 * B ^ 9 + 860160000 * B ^ 10) := by positivity
    positivity
  have ht8 : 0 ≤ ((2230400383392000 : ℝ) + 4448635763724800 * B + 3883541859898880 * B ^ 2 + 1967640510981120 * B ^ 3 + 643957005296640 * B ^ 4 + 142809537664000 * B ^ 5 + 21809872396800 * B ^ 6 + 2272437068800 * B ^ 7 + 155114208000 * B ^ 8 + 6285120000 * B ^ 9 + 115200000 * B ^ 10) * p ^ 8 := by
    have hi : 0 ≤ ((2230400383392000 : ℝ) + 4448635763724800 * B + 3883541859898880 * B ^ 2 + 1967640510981120 * B ^ 3 + 643957005296640 * B ^ 4 + 142809537664000 * B ^ 5 + 21809872396800 * B ^ 6 + 2272437068800 * B ^ 7 + 155114208000 * B ^ 8 + 6285120000 * B ^ 9 + 115200000 * B ^ 10) := by positivity
    positivity
  linarith

private lemma poly_bge5_C2 {B v : ℝ} (hB : 0 ≤ B) (hv : 0 ≤ v) :
    0 ≤ ((227327656515242865659683 : ℝ) + 6342317311056550118701652 * B + 14681711864225977049940564 * B ^ 2 + 16217543599394631900088736 * B ^ 3 + 11063811013624307826928384 * B ^ 4 + 5179585370191978863295488 * B ^ 5 + 1756070949690853434931200 * B ^ 6 + 443909036061032237629440 * B ^ 7 + 84862499098699290378240 * B ^ 8 + 12307233867323607613440 * B ^ 9 + 1344489143651127263232 * B ^ 10 + 108589644032400949248 * B ^ 11 + 6261542539216551936 * B ^ 12 + 242159037745987584 * B ^ 13 + 5566190642528256 * B ^ 14 + 56358560858112 * B ^ 15) +
      ((16853641159030469844701304 : ℝ) + 50301190037879092503813392 * B + 67650773248012891296678304 * B ^ 2 + 54749017571362779270534400 * B ^ 3 + 29928191956197496732764160 * B ^ 4 + 11727257691335186825744384 * B ^ 5 + 3404492647388878499692544 * B ^ 6 + 745028435825203245809664 * B ^ 7 + 123641519211198820122624 * B ^ 8 + 15497468999540580286464 * B ^ 9 + 1444984562232946851840 * B ^ 10 + 97220935271382515712 * B ^ 11 + 4462743672449925120 * B ^ 12 + 125103480980373504 * B ^ 13 + 1615612077932544 * B ^ 14) * v +
      ((14433598069861897006717072 : ℝ) + 38178902269687121567341056 * B + 45884125104105650565676160 * B ^ 2 + 33271238840721266305701888 * B ^ 3 + 16274054650362215629910016 * B ^ 4 + 5679001243746301981458432 * B ^ 5 + 1456233647012214539681792 * B ^ 6 + 278066886813958706823168 * B ^ 7 + 39565803426892730073088 * B ^ 8 + 4145477762495979454464 * B ^ 9 + 310994824826519027712 * B ^ 10 + 15824246810936868864 * B ^ 11 + 489588905528524800 * B ^ 12 + 6957151234818048 * B ^ 13) * v ^ 2 +
      ((5719892952726141996350208 : ℝ) + 13779656165085088043544064 * B + 15036337995935933853962240 * B ^ 2 + 9846266190060599241125888 * B ^ 3 + 4315583202857182332911616 * B ^ 4 + 1335230195728415731744768 * B ^ 5 + 299282167281896102297600 * B ^ 6 + 48998671854522782973952 * B ^ 7 + 5818596823918788476928 * B ^ 8 + 488965619930565181440 * B ^ 9 + 27610799909866831872 * B ^ 10 + 940916276899872768 * B ^ 11 + 14637048828788736 * B ^ 12) * v ^ 3 +
      ((1384633619841787522968320 : ℝ) + 3044747218574733015936000 * B + 3012134272072611947973632 * B ^ 2 + 1772435585487476842373120 * B ^ 3 + 690117970233408138641408 * B ^ 4 + 186866041083228664102912 * B ^ 5 + 35932493772211495108608 * B ^ 6 + 4909660132303504932864 * B ^ 7 + 467365158922473177088 * B ^ 8 + 29531245932007391232 * B ^ 9 + 1115086348294815744 * B ^ 10 + 19066718647222272 * B ^ 11) * v ^ 4 +
      ((228317586860619197548544 : ℝ) + 456439637274585523269632 * B + 406625846870510179065856 * B ^ 2 + 212896286604588110446592 * B ^ 3 + 72629543227576596561920 * B ^ 4 + 16884686582535677804544 * B ^ 5 + 2710876945669181931520 * B ^ 6 + 296973357627044003840 * B ^ 7 + 21254163590201475072 * B ^ 8 + 897722242849308672 * B ^ 9 + 16998266692435968 * B ^ 10) * v ^ 5 +
      ((27078339423492294152192 : ℝ) + 48860594441270658105344 * B + 38799803314020529143808 * B ^ 2 + 17823856481580768821248 * B ^ 3 + 5226171003839035998208 * B ^ 4 + 1015238890973214801920 * B ^ 5 + 130759152256266797056 * B ^ 6 + 10773476380034203648 * B ^ 7 + 515501243162951680 * B ^ 8 + 10918562780676096 * B ^ 9) * v ^ 6 +
      ((2376427092929268023296 : ℝ) + 3832075554363012284416 * B + 2675311444061764714496 * B ^ 2 + 1057957846053485019136 * B ^ 3 + 259534428392315158528 * B ^ 4 + 40484540914843254784 * B ^ 5 + 3924596198861701120 * B ^ 6 + 216306811668529152 * B ^ 7 + 5192248241160192 * B ^ 8) * v ^ 7 +
      ((156267325521644290048 : ℝ) + 222273444431694397440 * B + 133925777364476493824 * B ^ 2 + 44399558390632677376 * B ^ 3 + 8760122317020856320 * B ^ 4 + 1029819870771937280 * B ^ 5 + 66850021219237888 * B ^ 6 + 1849864962965504 * B ^ 7) * v ^ 8 +
      ((7699932947935657984 : ℝ) + 9496882589478158336 * B + 4814194096637739008 * B ^ 2 + 1287186691072720896 * B ^ 3 + 191811848004173824 * B ^ 4 + 15125728328679424 * B ^ 5 + 493660319776768 * B ^ 6) * v ^ 9 +
      ((280816497024040960 : ℝ) + 293485693924016128 * B + 120618913770766336 * B ^ 2 + 24454875513356288 * B ^ 3 + 2452059911618560 * B ^ 4 + 97454955429888 * B ^ 5) * v ^ 10 +
      ((7368502180577280 : ℝ) + 6317750829973504 * B + 1985328768352256 * B ^ 2 + 272493931659264 * B ^ 3 + 13834089660416 * B ^ 4) * v ^ 11 +
      ((131743843614720 : ℝ) + 88279093346304 * B + 19052273598464 * B ^ 2 + 1337345441792 * B ^ 3) * v ^ 12 +
      ((1438679826432 : ℝ) + 694979395584 * B + 78920024064 * B ^ 2) * v ^ 13 +
      ((7247757312 : ℝ) + 2147483648 * B) * v ^ 14 := by
  have ht0 : 0 ≤ ((227327656515242865659683 : ℝ) + 6342317311056550118701652 * B + 14681711864225977049940564 * B ^ 2 + 16217543599394631900088736 * B ^ 3 + 11063811013624307826928384 * B ^ 4 + 5179585370191978863295488 * B ^ 5 + 1756070949690853434931200 * B ^ 6 + 443909036061032237629440 * B ^ 7 + 84862499098699290378240 * B ^ 8 + 12307233867323607613440 * B ^ 9 + 1344489143651127263232 * B ^ 10 + 108589644032400949248 * B ^ 11 + 6261542539216551936 * B ^ 12 + 242159037745987584 * B ^ 13 + 5566190642528256 * B ^ 14 + 56358560858112 * B ^ 15) := by positivity
  have ht1 : 0 ≤ ((16853641159030469844701304 : ℝ) + 50301190037879092503813392 * B + 67650773248012891296678304 * B ^ 2 + 54749017571362779270534400 * B ^ 3 + 29928191956197496732764160 * B ^ 4 + 11727257691335186825744384 * B ^ 5 + 3404492647388878499692544 * B ^ 6 + 745028435825203245809664 * B ^ 7 + 123641519211198820122624 * B ^ 8 + 15497468999540580286464 * B ^ 9 + 1444984562232946851840 * B ^ 10 + 97220935271382515712 * B ^ 11 + 4462743672449925120 * B ^ 12 + 125103480980373504 * B ^ 13 + 1615612077932544 * B ^ 14) * v := by
    have hi : 0 ≤ ((16853641159030469844701304 : ℝ) + 50301190037879092503813392 * B + 67650773248012891296678304 * B ^ 2 + 54749017571362779270534400 * B ^ 3 + 29928191956197496732764160 * B ^ 4 + 11727257691335186825744384 * B ^ 5 + 3404492647388878499692544 * B ^ 6 + 745028435825203245809664 * B ^ 7 + 123641519211198820122624 * B ^ 8 + 15497468999540580286464 * B ^ 9 + 1444984562232946851840 * B ^ 10 + 97220935271382515712 * B ^ 11 + 4462743672449925120 * B ^ 12 + 125103480980373504 * B ^ 13 + 1615612077932544 * B ^ 14) := by positivity
    positivity
  have ht2 : 0 ≤ ((14433598069861897006717072 : ℝ) + 38178902269687121567341056 * B + 45884125104105650565676160 * B ^ 2 + 33271238840721266305701888 * B ^ 3 + 16274054650362215629910016 * B ^ 4 + 5679001243746301981458432 * B ^ 5 + 1456233647012214539681792 * B ^ 6 + 278066886813958706823168 * B ^ 7 + 39565803426892730073088 * B ^ 8 + 4145477762495979454464 * B ^ 9 + 310994824826519027712 * B ^ 10 + 15824246810936868864 * B ^ 11 + 489588905528524800 * B ^ 12 + 6957151234818048 * B ^ 13) * v ^ 2 := by
    have hi : 0 ≤ ((14433598069861897006717072 : ℝ) + 38178902269687121567341056 * B + 45884125104105650565676160 * B ^ 2 + 33271238840721266305701888 * B ^ 3 + 16274054650362215629910016 * B ^ 4 + 5679001243746301981458432 * B ^ 5 + 1456233647012214539681792 * B ^ 6 + 278066886813958706823168 * B ^ 7 + 39565803426892730073088 * B ^ 8 + 4145477762495979454464 * B ^ 9 + 310994824826519027712 * B ^ 10 + 15824246810936868864 * B ^ 11 + 489588905528524800 * B ^ 12 + 6957151234818048 * B ^ 13) := by positivity
    positivity
  have ht3 : 0 ≤ ((5719892952726141996350208 : ℝ) + 13779656165085088043544064 * B + 15036337995935933853962240 * B ^ 2 + 9846266190060599241125888 * B ^ 3 + 4315583202857182332911616 * B ^ 4 + 1335230195728415731744768 * B ^ 5 + 299282167281896102297600 * B ^ 6 + 48998671854522782973952 * B ^ 7 + 5818596823918788476928 * B ^ 8 + 488965619930565181440 * B ^ 9 + 27610799909866831872 * B ^ 10 + 940916276899872768 * B ^ 11 + 14637048828788736 * B ^ 12) * v ^ 3 := by
    have hi : 0 ≤ ((5719892952726141996350208 : ℝ) + 13779656165085088043544064 * B + 15036337995935933853962240 * B ^ 2 + 9846266190060599241125888 * B ^ 3 + 4315583202857182332911616 * B ^ 4 + 1335230195728415731744768 * B ^ 5 + 299282167281896102297600 * B ^ 6 + 48998671854522782973952 * B ^ 7 + 5818596823918788476928 * B ^ 8 + 488965619930565181440 * B ^ 9 + 27610799909866831872 * B ^ 10 + 940916276899872768 * B ^ 11 + 14637048828788736 * B ^ 12) := by positivity
    positivity
  have ht4 : 0 ≤ ((1384633619841787522968320 : ℝ) + 3044747218574733015936000 * B + 3012134272072611947973632 * B ^ 2 + 1772435585487476842373120 * B ^ 3 + 690117970233408138641408 * B ^ 4 + 186866041083228664102912 * B ^ 5 + 35932493772211495108608 * B ^ 6 + 4909660132303504932864 * B ^ 7 + 467365158922473177088 * B ^ 8 + 29531245932007391232 * B ^ 9 + 1115086348294815744 * B ^ 10 + 19066718647222272 * B ^ 11) * v ^ 4 := by
    have hi : 0 ≤ ((1384633619841787522968320 : ℝ) + 3044747218574733015936000 * B + 3012134272072611947973632 * B ^ 2 + 1772435585487476842373120 * B ^ 3 + 690117970233408138641408 * B ^ 4 + 186866041083228664102912 * B ^ 5 + 35932493772211495108608 * B ^ 6 + 4909660132303504932864 * B ^ 7 + 467365158922473177088 * B ^ 8 + 29531245932007391232 * B ^ 9 + 1115086348294815744 * B ^ 10 + 19066718647222272 * B ^ 11) := by positivity
    positivity
  have ht5 : 0 ≤ ((228317586860619197548544 : ℝ) + 456439637274585523269632 * B + 406625846870510179065856 * B ^ 2 + 212896286604588110446592 * B ^ 3 + 72629543227576596561920 * B ^ 4 + 16884686582535677804544 * B ^ 5 + 2710876945669181931520 * B ^ 6 + 296973357627044003840 * B ^ 7 + 21254163590201475072 * B ^ 8 + 897722242849308672 * B ^ 9 + 16998266692435968 * B ^ 10) * v ^ 5 := by
    have hi : 0 ≤ ((228317586860619197548544 : ℝ) + 456439637274585523269632 * B + 406625846870510179065856 * B ^ 2 + 212896286604588110446592 * B ^ 3 + 72629543227576596561920 * B ^ 4 + 16884686582535677804544 * B ^ 5 + 2710876945669181931520 * B ^ 6 + 296973357627044003840 * B ^ 7 + 21254163590201475072 * B ^ 8 + 897722242849308672 * B ^ 9 + 16998266692435968 * B ^ 10) := by positivity
    positivity
  have ht6 : 0 ≤ ((27078339423492294152192 : ℝ) + 48860594441270658105344 * B + 38799803314020529143808 * B ^ 2 + 17823856481580768821248 * B ^ 3 + 5226171003839035998208 * B ^ 4 + 1015238890973214801920 * B ^ 5 + 130759152256266797056 * B ^ 6 + 10773476380034203648 * B ^ 7 + 515501243162951680 * B ^ 8 + 10918562780676096 * B ^ 9) * v ^ 6 := by
    have hi : 0 ≤ ((27078339423492294152192 : ℝ) + 48860594441270658105344 * B + 38799803314020529143808 * B ^ 2 + 17823856481580768821248 * B ^ 3 + 5226171003839035998208 * B ^ 4 + 1015238890973214801920 * B ^ 5 + 130759152256266797056 * B ^ 6 + 10773476380034203648 * B ^ 7 + 515501243162951680 * B ^ 8 + 10918562780676096 * B ^ 9) := by positivity
    positivity
  have ht7 : 0 ≤ ((2376427092929268023296 : ℝ) + 3832075554363012284416 * B + 2675311444061764714496 * B ^ 2 + 1057957846053485019136 * B ^ 3 + 259534428392315158528 * B ^ 4 + 40484540914843254784 * B ^ 5 + 3924596198861701120 * B ^ 6 + 216306811668529152 * B ^ 7 + 5192248241160192 * B ^ 8) * v ^ 7 := by
    have hi : 0 ≤ ((2376427092929268023296 : ℝ) + 3832075554363012284416 * B + 2675311444061764714496 * B ^ 2 + 1057957846053485019136 * B ^ 3 + 259534428392315158528 * B ^ 4 + 40484540914843254784 * B ^ 5 + 3924596198861701120 * B ^ 6 + 216306811668529152 * B ^ 7 + 5192248241160192 * B ^ 8) := by positivity
    positivity
  have ht8 : 0 ≤ ((156267325521644290048 : ℝ) + 222273444431694397440 * B + 133925777364476493824 * B ^ 2 + 44399558390632677376 * B ^ 3 + 8760122317020856320 * B ^ 4 + 1029819870771937280 * B ^ 5 + 66850021219237888 * B ^ 6 + 1849864962965504 * B ^ 7) * v ^ 8 := by
    have hi : 0 ≤ ((156267325521644290048 : ℝ) + 222273444431694397440 * B + 133925777364476493824 * B ^ 2 + 44399558390632677376 * B ^ 3 + 8760122317020856320 * B ^ 4 + 1029819870771937280 * B ^ 5 + 66850021219237888 * B ^ 6 + 1849864962965504 * B ^ 7) := by positivity
    positivity
  have ht9 : 0 ≤ ((7699932947935657984 : ℝ) + 9496882589478158336 * B + 4814194096637739008 * B ^ 2 + 1287186691072720896 * B ^ 3 + 191811848004173824 * B ^ 4 + 15125728328679424 * B ^ 5 + 493660319776768 * B ^ 6) * v ^ 9 := by
    have hi : 0 ≤ ((7699932947935657984 : ℝ) + 9496882589478158336 * B + 4814194096637739008 * B ^ 2 + 1287186691072720896 * B ^ 3 + 191811848004173824 * B ^ 4 + 15125728328679424 * B ^ 5 + 493660319776768 * B ^ 6) := by positivity
    positivity
  have ht10 : 0 ≤ ((280816497024040960 : ℝ) + 293485693924016128 * B + 120618913770766336 * B ^ 2 + 24454875513356288 * B ^ 3 + 2452059911618560 * B ^ 4 + 97454955429888 * B ^ 5) * v ^ 10 := by
    have hi : 0 ≤ ((280816497024040960 : ℝ) + 293485693924016128 * B + 120618913770766336 * B ^ 2 + 24454875513356288 * B ^ 3 + 2452059911618560 * B ^ 4 + 97454955429888 * B ^ 5) := by positivity
    positivity
  have ht11 : 0 ≤ ((7368502180577280 : ℝ) + 6317750829973504 * B + 1985328768352256 * B ^ 2 + 272493931659264 * B ^ 3 + 13834089660416 * B ^ 4) * v ^ 11 := by
    have hi : 0 ≤ ((7368502180577280 : ℝ) + 6317750829973504 * B + 1985328768352256 * B ^ 2 + 272493931659264 * B ^ 3 + 13834089660416 * B ^ 4) := by positivity
    positivity
  have ht12 : 0 ≤ ((131743843614720 : ℝ) + 88279093346304 * B + 19052273598464 * B ^ 2 + 1337345441792 * B ^ 3) * v ^ 12 := by
    have hi : 0 ≤ ((131743843614720 : ℝ) + 88279093346304 * B + 19052273598464 * B ^ 2 + 1337345441792 * B ^ 3) := by positivity
    positivity
  have ht13 : 0 ≤ ((1438679826432 : ℝ) + 694979395584 * B + 78920024064 * B ^ 2) * v ^ 13 := by
    have hi : 0 ≤ ((1438679826432 : ℝ) + 694979395584 * B + 78920024064 * B ^ 2) := by positivity
    positivity
  have ht14 : 0 ≤ ((7247757312 : ℝ) + 2147483648 * B) * v ^ 14 := by
    have hi : 0 ≤ ((7247757312 : ℝ) + 2147483648 * B) := by positivity
    positivity
  linarith


private lemma id_bge5_C1L (B p q : ℝ) :
    let b := B + 5
    let Sn := 4 * b / 3 * p + 5 * b / 2 * q
    let Sd := p + q
    let DRh := 2 * Sn ^ 2 * (Sn + Sd) ^ 2 * (Sn - b * Sd) * (Sn + (2 - b) * Sd)
    let NRh := 2 * ((2 * b - 1) * Sn * Sd + b ^ 2 * Sd ^ 2) * Sn * (Sn + Sd) *
          (Sn - b * Sd) * (Sn + (2 - b) * Sd) +
        ((2 * b - 1) * Sn + b * Sd) * Sd ^ 2 *
          (Sn ^ 2 * (Sn + (2 - b) * Sd) + (Sn + Sd) ^ 2 * (Sn - b * Sd))
    (419904 : ℝ) *
      ((40 * (b + 1) * (2 * b + 1) - (6 * b + 7)) * (2 * Sn ^ 2 - Sd ^ 2) * DRh +
        8 * (b + 1) * (b - 1) * (40 * (b + 1) * (6 * b + 7)) * Sd ^ 2 * DRh -
        (40 * (b + 1) * (6 * b + 7)) * (2 * Sn ^ 2 - Sd ^ 2) * NRh) =
      ((57162722325917625 : ℝ) + 114013668928900050 * B + 99530930245299030 * B ^ 2 + 50428474189637220 * B ^ 3 + 16503913717778340 * B ^ 4 + 3660052252396500 * B ^ 5 + 558963174982050 * B ^ 6 + 58240076595300 * B ^ 7 + 3975407494875 * B ^ 8 + 161080751250 * B ^ 9 + 2952450000 * B ^ 10) * q ^ 8 +
      ((508895556547059000 : ℝ) + 990100156152621600 * B + 853274806269951060 * B ^ 2 + 430513030708650720 * B ^ 3 + 141237337954397580 * B ^ 4 + 31559602001342760 * B ^ 5 + 4875270874374060 * B ^ 6 + 515190354957360 * B ^ 7 + 35713749584700 * B ^ 8 + 1469338137000 * B ^ 9 + 27293760000 * B ^ 10) * p * q ^ 7 +
      ((1707244981404275250 : ℝ) + 3274784388109067400 * B + 2798498342089176930 * B ^ 2 + 1406222616623837292 * B ^ 3 + 461020245482413890 * B ^ 4 + 103213497523425912 * B ^ 5 + 16005597273885870 * B ^ 6 + 1700030448608940 * B ^ 7 + 118521812300220 * B ^ 8 + 4903634975400 * B ^ 9 + 91527408000 * B ^ 10) * p ^ 2 * q ^ 6 +
      ((2729100983822955000 : ℝ) + 5185037295290084400 * B + 4400334513761717160 * B ^ 2 + 2200390269859819296 * B ^ 3 + 719036101882604520 * B ^ 4 + 160654355821113840 * B ^ 5 + 24885799921993752 * B ^ 6 + 2641953669848640 * B ^ 7 + 184158157811040 * B ^ 8 + 7618040357760 * B ^ 9 + 142132838400 * B ^ 10) * p ^ 3 * q ^ 5 +
      ((2381578628173290000 : ℝ) + 4490231525243856000 * B + 3786638852102664600 * B ^ 2 + 1883557167481659600 * B ^ 3 + 612781242002919360 * B ^ 4 + 136398050777082528 * B ^ 5 + 21059228192505048 * B ^ 6 + 2229149525157072 * B ^ 7 + 154957373948160 * B ^ 8 + 6392842807680 * B ^ 9 + 118942629120 * B ^ 10) * p ^ 4 * q ^ 4 +
      ((1196479124197812000 : ℝ) + 2241362117260324800 * B + 1879289156793696480 * B ^ 2 + 929926029727850400 * B ^ 3 + 301085473206329280 * B ^ 4 + 66719073665355552 * B ^ 5 + 10257599575081152 * B ^ 6 + 1081360037350656 * B ^ 7 + 74868679759104 * B ^ 8 + 3076311329280 * B ^ 9 + 57000222720 * B ^ 10) * p ^ 5 * q ^ 3 +
      ((342344204268444000 : ℝ) + 638173055050473600 * B + 532592336377100160 * B ^ 2 + 262362948509672640 * B ^ 3 + 84576159181009440 * B ^ 4 + 18661061799108288 * B ^ 5 + 2856638713162752 * B ^ 6 + 299823934023936 * B ^ 7 + 20663831397888 * B ^ 8 + 844979982336 * B ^ 9 + 15575777280 * B ^ 10) * p ^ 6 * q ^ 2 +
      ((50959373335104000 : ℝ) + 94815376645478400 * B + 78966609258554880 * B ^ 2 + 38813133755177472 * B ^ 3 + 12481047971642880 * B ^ 4 + 2746218184963584 * B ^ 5 + 419061148792320 * B ^ 6 + 43821657455616 * B ^ 7 + 3007123021824 * B ^ 8 + 122336280576 * B ^ 9 + 2241331200 * B ^ 10) * p ^ 7 * q +
      ((2966133372800000 : ℝ) + 5549132750118400 * B + 4642945310991360 * B ^ 2 + 2290708072091136 * B ^ 3 + 738751329684480 * B ^ 4 + 162854953771008 * B ^ 5 + 24868209905664 * B ^ 6 + 2598574546944 * B ^ 7 + 177880793088 * B ^ 8 + 7203979264 * B ^ 9 + 131072000 * B ^ 10) * p ^ 8 := by
  dsimp only; ring

private lemma id_bge5_C1R (B p q : ℝ) :
    let b := B + 5
    let Sn := 5 * b / 2 * p + (3 * b + 3 / 4) * q
    let Sd := p + q
    let DRh := 2 * Sn ^ 2 * (Sn + Sd) ^ 2 * (Sn - b * Sd) * (Sn + (2 - b) * Sd)
    let NRh := 2 * ((2 * b - 1) * Sn * Sd + b ^ 2 * Sd ^ 2) * Sn * (Sn + Sd) *
          (Sn - b * Sd) * (Sn + (2 - b) * Sd) +
        ((2 * b - 1) * Sn + b * Sd) * Sd ^ 2 *
          (Sn ^ 2 * (Sn + (2 - b) * Sd) + (Sn + Sd) ^ 2 * (Sn - b * Sd))
    (16384 : ℝ) *
      ((40 * (b + 1) * (2 * b + 1) - (6 * b + 7)) * (2 * Sn ^ 2 - Sd ^ 2) * DRh +
        8 * (b + 1) * (b - 1) * (40 * (b + 1) * (6 * b + 7)) * Sd ^ 2 * DRh -
        (40 * (b + 1) * (6 * b + 7)) * (2 * Sn ^ 2 - Sd ^ 2) * NRh) =
      ((1795108147315419 : ℝ) + 3886255989282986 * B + 3350188731212144 * B ^ 2 + 1576195238203616 * B ^ 3 + 454659361281792 * B ^ 4 + 84167258033664 * B ^ 5 + 10040964108288 * B ^ 6 + 744793251840 * B ^ 7 + 31082545152 * B ^ 8 + 552075264 * B ^ 9) * q ^ 8 +
      ((4793886825232344 : ℝ) + 14816550699753304 * B + 14740006128050720 * B ^ 2 + 7481729348271712 * B ^ 3 + 2256496247821952 * B ^ 4 + 428824050903040 * B ^ 5 + 51832242360320 * B ^ 6 + 3850426933248 * B ^ 7 + 158862311424 * B ^ 8 + 2739142656 * B ^ 9) * p * q ^ 7 +
      ((10589227199729544 : ℝ) + 40868093031793264 * B + 44018170213510448 * B ^ 2 + 23634899568496256 * B ^ 3 + 7536242520899072 * B ^ 4 + 1532294474879104 * B ^ 5 + 203585794084864 * B ^ 6 + 17561810104320 * B ^ 7 + 948311949312 * B ^ 8 + 29524525056 * B ^ 9 + 424673280 * B ^ 10) * p ^ 2 * q ^ 6 +
      ((35184901340752960 : ℝ) + 104322058619256512 * B + 106416616847382816 * B ^ 2 + 56972158629379488 * B ^ 3 + 18603852648863232 * B ^ 4 + 3959423921488512 * B ^ 5 + 563775794027520 * B ^ 6 + 53624585486336 * B ^ 7 + 3302616285184 * B ^ 8 + 121028444160 * B ^ 9 + 2052587520 * B ^ 10) * p ^ 3 * q ^ 5 +
      ((73620136529929280 : ℝ) + 179139912118586048 * B + 171203158107735776 * B ^ 2 + 89865706200710848 * B ^ 3 + 29460434422267168 * B ^ 4 + 6396562649131328 * B ^ 5 + 941186625853440 * B ^ 6 + 93501958328832 * B ^ 7 + 6059070402560 * B ^ 8 + 233816678400 * B ^ 9 + 4131717120 * B ^ 10) * p ^ 4 * q ^ 4 +
      ((83050411312182656 : ℝ) + 182981993399350144 * B + 167696799816321536 * B ^ 2 + 86636795986529280 * B ^ 3 + 28374244889228928 * B ^ 4 + 6216313290635904 * B ^ 5 + 929542026455552 * B ^ 6 + 94309129771520 * B ^ 7 + 6255869224960 * B ^ 8 + 246821519360 * B ^ 9 + 4433510400 * B ^ 10) * p ^ 5 * q ^ 3 +
      ((51518064416618880 : ℝ) + 107726486382173952 * B + 96297277214964736 * B ^ 2 + 49243209977560064 * B ^ 3 + 16109554531984256 * B ^ 4 + 3547256723711232 * B ^ 5 + 535417036890880 * B ^ 6 + 54981638272000 * B ^ 7 + 3695255941120 * B ^ 8 + 147579238400 * B ^ 9 + 2674688000 * B ^ 10) * p ^ 6 * q ^ 2 +
      ((16721613851750400 : ℝ) + 33945421639086080 * B + 29896523254208000 * B ^ 2 + 15195960121781760 * B ^ 3 + 4969975507921920 * B ^ 4 + 1098476587852800 * B ^ 5 + 166883284672000 * B ^ 6 + 17277868418560 * B ^ 7 + 1171450163200 * B ^ 8 + 47167232000 * B ^ 9 + 860160000 * B ^ 10) * p ^ 7 * q +
      ((2230400383392000 : ℝ) + 4448635763724800 * B + 3883541859898880 * B ^ 2 + 1967640510981120 * B ^ 3 + 643957005296640 * B ^ 4 + 142809537664000 * B ^ 5 + 21809872396800 * B ^ 6 + 2272437068800 * B ^ 7 + 155114208000 * B ^ 8 + 6285120000 * B ^ 9 + 115200000 * B ^ 10) * p ^ 8 := by
  dsimp only; ring

private lemma id_bge5_C2 (B v : ℝ) :
    let b := B + 5
    let s := 3 * b + 3 / 4 + v
    (83886080 : ℝ) * (4 * (b - 1) * (2 * b + 1 - 2 * (1 / 10 : ℝ)) *
        (2 * s ^ 2 - 1) * (R_den b s) ^ 2 -
        (R_num b s * (2 * s ^ 2 - 1) - (2 * b + 1) * (b - 1) * R_den b s) ^ 2) =
      ((227327656515242865659683 : ℝ) + 6342317311056550118701652 * B + 14681711864225977049940564 * B ^ 2 + 16217543599394631900088736 * B ^ 3 + 11063811013624307826928384 * B ^ 4 + 5179585370191978863295488 * B ^ 5 + 1756070949690853434931200 * B ^ 6 + 443909036061032237629440 * B ^ 7 + 84862499098699290378240 * B ^ 8 + 12307233867323607613440 * B ^ 9 + 1344489143651127263232 * B ^ 10 + 108589644032400949248 * B ^ 11 + 6261542539216551936 * B ^ 12 + 242159037745987584 * B ^ 13 + 5566190642528256 * B ^ 14 + 56358560858112 * B ^ 15) +
      ((16853641159030469844701304 : ℝ) + 50301190037879092503813392 * B + 67650773248012891296678304 * B ^ 2 + 54749017571362779270534400 * B ^ 3 + 29928191956197496732764160 * B ^ 4 + 11727257691335186825744384 * B ^ 5 + 3404492647388878499692544 * B ^ 6 + 745028435825203245809664 * B ^ 7 + 123641519211198820122624 * B ^ 8 + 15497468999540580286464 * B ^ 9 + 1444984562232946851840 * B ^ 10 + 97220935271382515712 * B ^ 11 + 4462743672449925120 * B ^ 12 + 125103480980373504 * B ^ 13 + 1615612077932544 * B ^ 14) * v +
      ((14433598069861897006717072 : ℝ) + 38178902269687121567341056 * B + 45884125104105650565676160 * B ^ 2 + 33271238840721266305701888 * B ^ 3 + 16274054650362215629910016 * B ^ 4 + 5679001243746301981458432 * B ^ 5 + 1456233647012214539681792 * B ^ 6 + 278066886813958706823168 * B ^ 7 + 39565803426892730073088 * B ^ 8 + 4145477762495979454464 * B ^ 9 + 310994824826519027712 * B ^ 10 + 15824246810936868864 * B ^ 11 + 489588905528524800 * B ^ 12 + 6957151234818048 * B ^ 13) * v ^ 2 +
      ((5719892952726141996350208 : ℝ) + 13779656165085088043544064 * B + 15036337995935933853962240 * B ^ 2 + 9846266190060599241125888 * B ^ 3 + 4315583202857182332911616 * B ^ 4 + 1335230195728415731744768 * B ^ 5 + 299282167281896102297600 * B ^ 6 + 48998671854522782973952 * B ^ 7 + 5818596823918788476928 * B ^ 8 + 488965619930565181440 * B ^ 9 + 27610799909866831872 * B ^ 10 + 940916276899872768 * B ^ 11 + 14637048828788736 * B ^ 12) * v ^ 3 +
      ((1384633619841787522968320 : ℝ) + 3044747218574733015936000 * B + 3012134272072611947973632 * B ^ 2 + 1772435585487476842373120 * B ^ 3 + 690117970233408138641408 * B ^ 4 + 186866041083228664102912 * B ^ 5 + 35932493772211495108608 * B ^ 6 + 4909660132303504932864 * B ^ 7 + 467365158922473177088 * B ^ 8 + 29531245932007391232 * B ^ 9 + 1115086348294815744 * B ^ 10 + 19066718647222272 * B ^ 11) * v ^ 4 +
      ((228317586860619197548544 : ℝ) + 456439637274585523269632 * B + 406625846870510179065856 * B ^ 2 + 212896286604588110446592 * B ^ 3 + 72629543227576596561920 * B ^ 4 + 16884686582535677804544 * B ^ 5 + 2710876945669181931520 * B ^ 6 + 296973357627044003840 * B ^ 7 + 21254163590201475072 * B ^ 8 + 897722242849308672 * B ^ 9 + 16998266692435968 * B ^ 10) * v ^ 5 +
      ((27078339423492294152192 : ℝ) + 48860594441270658105344 * B + 38799803314020529143808 * B ^ 2 + 17823856481580768821248 * B ^ 3 + 5226171003839035998208 * B ^ 4 + 1015238890973214801920 * B ^ 5 + 130759152256266797056 * B ^ 6 + 10773476380034203648 * B ^ 7 + 515501243162951680 * B ^ 8 + 10918562780676096 * B ^ 9) * v ^ 6 +
      ((2376427092929268023296 : ℝ) + 3832075554363012284416 * B + 2675311444061764714496 * B ^ 2 + 1057957846053485019136 * B ^ 3 + 259534428392315158528 * B ^ 4 + 40484540914843254784 * B ^ 5 + 3924596198861701120 * B ^ 6 + 216306811668529152 * B ^ 7 + 5192248241160192 * B ^ 8) * v ^ 7 +
      ((156267325521644290048 : ℝ) + 222273444431694397440 * B + 133925777364476493824 * B ^ 2 + 44399558390632677376 * B ^ 3 + 8760122317020856320 * B ^ 4 + 1029819870771937280 * B ^ 5 + 66850021219237888 * B ^ 6 + 1849864962965504 * B ^ 7) * v ^ 8 +
      ((7699932947935657984 : ℝ) + 9496882589478158336 * B + 4814194096637739008 * B ^ 2 + 1287186691072720896 * B ^ 3 + 191811848004173824 * B ^ 4 + 15125728328679424 * B ^ 5 + 493660319776768 * B ^ 6) * v ^ 9 +
      ((280816497024040960 : ℝ) + 293485693924016128 * B + 120618913770766336 * B ^ 2 + 24454875513356288 * B ^ 3 + 2452059911618560 * B ^ 4 + 97454955429888 * B ^ 5) * v ^ 10 +
      ((7368502180577280 : ℝ) + 6317750829973504 * B + 1985328768352256 * B ^ 2 + 272493931659264 * B ^ 3 + 13834089660416 * B ^ 4) * v ^ 11 +
      ((131743843614720 : ℝ) + 88279093346304 * B + 19052273598464 * B ^ 2 + 1337345441792 * B ^ 3) * v ^ 12 +
      ((1438679826432 : ℝ) + 694979395584 * B + 78920024064 * B ^ 2) * v ^ 13 +
      ((7247757312 : ℝ) + 2147483648 * B) * v ^ 14 := by
  dsimp only [R_den, R_num]; ring

private lemma U_le_zero_bge5 {b n s : ℝ} (hb : 5 ≤ b) (hn : 4 * b + 4 ≤ n)
    (hs : 4 * b / 3 ≤ s) :
    (1 / 10 : ℝ) / n - (2 * b + 1) / (2 * n - 2 * b - 1) -
      2 * n * (b - 1) / (2 * s ^ 2 - 1) + R_val b s ≤ 0 := by
  set B := b - 5
  have hB : 0 ≤ B := by dsimp only [B]; linarith
  have hb_eq : b = B + 5 := by dsimp only [B]; ring
  by_cases hle : s ≤ 3 * b + 3 / 4
  · have hcut : (2 * b + 1) * (2 * (3 * b + 3 / 4) ^ 2 - 1) ≤
        (b - 1) * (2 * (4 * b + 4) - 2 * b - 1) ^ 2 := by
      have hid : 8 * ((b - 1) * (2 * (4 * b + 4) - 2 * b - 1) ^ 2 -
          (2 * b + 1) * (2 * (3 * b + 3 / 4) ^ 2 - 1)) =
          237 + 606 * B + 96 * B ^ 2 := by rw [hb_eq]; ring
      have : 0 ≤ 237 + 606 * B + 96 * B ^ 2 := by positivity
      linarith
    refine U_case1_step (b := b) (n0 := 4 * b + 4) (sR := 3 * b + 3 / 4)
      (by linarith) hn (by linarith) (by linarith) (by linarith) hle (by norm_num) hcut ?_
    have hD_pos : 0 < R_den b s := R_den_pos (by linarith) hs
    have h2s2_pos : 0 < 2 * s ^ 2 - 1 := by nlinarith
    have hc_den_pos : 0 < 40 * (b + 1) * (6 * b + 7) := by positivity
    have hgoal : 0 ≤ ((40 * (b + 1) * (2 * b + 1) - (6 * b + 7)) * (2 * s ^ 2 - 1) * R_den b s +
        8 * (b + 1) * (b - 1) * (40 * (b + 1) * (6 * b + 7)) * R_den b s -
        (40 * (b + 1) * (6 * b + 7)) * (2 * s ^ 2 - 1) * R_num b s) := by
      by_cases hmid : s ≤ 5 * b / 2
      · set p := 5 * b / 2 - s
        set q := s - 4 * b / 3
        have hp : 0 ≤ p := by dsimp only [p]; linarith
        have hq : 0 ≤ q := by dsimp only [q]; linarith
        have hpq_eq : p + q = 7 * b / 6 := by dsimp only [p, q]; ring
        have hpq_pos : 0 < p + q := by linarith
        have hSd : p + q ≠ 0 := hpq_pos.ne'
        have hs_eq : s = (4 * b / 3 * p + 5 * b / 2 * q) / (p + q) := by
          rw [hpq_eq]; dsimp only [p, q]; field_simp; ring
        have hps : (p + q) * s = 4 * b / 3 * p + 5 * b / 2 * q := by
          rw [hs_eq]; exact mul_div_cancel₀ _ hSd
        have h2s : (p + q) ^ 2 * (2 * s ^ 2 - 1) =
            2 * ((p + q) * s) ^ 2 - (p + q) ^ 2 := by ring
        have hsplit : (p + q) ^ 8 *
            ((40 * (b + 1) * (2 * b + 1) - (6 * b + 7)) * (2 * s ^ 2 - 1) * R_den b s +
              8 * (b + 1) * (b - 1) * (40 * (b + 1) * (6 * b + 7)) * R_den b s -
              (40 * (b + 1) * (6 * b + 7)) * (2 * s ^ 2 - 1) * R_num b s) =
            (40 * (b + 1) * (2 * b + 1) - (6 * b + 7)) * ((p + q) ^ 2 * (2 * s ^ 2 - 1)) * ((p + q) ^ 6 * R_den b s) +
              8 * (b + 1) * (b - 1) * (40 * (b + 1) * (6 * b + 7)) * (p + q) ^ 2 * ((p + q) ^ 6 * R_den b s) -
              (40 * (b + 1) * (6 * b + 7)) * ((p + q) ^ 2 * (2 * s ^ 2 - 1)) * ((p + q) ^ 6 * R_num b s) := by ring
        have hnn : 0 ≤ (419904 : ℝ) * (p + q) ^ 8 *
            ((40 * (b + 1) * (2 * b + 1) - (6 * b + 7)) * (2 * s ^ 2 - 1) * R_den b s +
              8 * (b + 1) * (b - 1) * (40 * (b + 1) * (6 * b + 7)) * R_den b s -
              (40 * (b + 1) * (6 * b + 7)) * (2 * s ^ 2 - 1) * R_num b s) := by
          rw [mul_assoc, hsplit, h2s, hps, hs_eq, R_den_homog _ _ _ hSd, R_num_homog _ _ _ hSd, hb_eq]
          rw [id_bge5_C1L B p q]
          exact poly_bge5_C1L hB hp hq
        exact nonneg_of_mul_nonneg_right hnn (by positivity)
      · set p := 3 * b + 3 / 4 - s
        set q := s - 5 * b / 2
        have hp : 0 ≤ p := by dsimp only [p]; linarith
        have hq : 0 ≤ q := by dsimp only [q]; linarith
        have hpq_eq : p + q = b / 2 + 3 / 4 := by dsimp only [p, q]; ring
        have hpq_pos : 0 < p + q := by linarith
        have hSd : p + q ≠ 0 := hpq_pos.ne'
        have hs_eq : s = (5 * b / 2 * p + (3 * b + 3 / 4) * q) / (p + q) := by
          rw [hpq_eq]; dsimp only [p, q]; field_simp; ring
        have hps : (p + q) * s = 5 * b / 2 * p + (3 * b + 3 / 4) * q := by
          rw [hs_eq]; exact mul_div_cancel₀ _ hSd
        have h2s : (p + q) ^ 2 * (2 * s ^ 2 - 1) =
            2 * ((p + q) * s) ^ 2 - (p + q) ^ 2 := by ring
        have hsplit : (p + q) ^ 8 *
            ((40 * (b + 1) * (2 * b + 1) - (6 * b + 7)) * (2 * s ^ 2 - 1) * R_den b s +
              8 * (b + 1) * (b - 1) * (40 * (b + 1) * (6 * b + 7)) * R_den b s -
              (40 * (b + 1) * (6 * b + 7)) * (2 * s ^ 2 - 1) * R_num b s) =
            (40 * (b + 1) * (2 * b + 1) - (6 * b + 7)) * ((p + q) ^ 2 * (2 * s ^ 2 - 1)) * ((p + q) ^ 6 * R_den b s) +
              8 * (b + 1) * (b - 1) * (40 * (b + 1) * (6 * b + 7)) * (p + q) ^ 2 * ((p + q) ^ 6 * R_den b s) -
              (40 * (b + 1) * (6 * b + 7)) * ((p + q) ^ 2 * (2 * s ^ 2 - 1)) * ((p + q) ^ 6 * R_num b s) := by ring
        have hnn : 0 ≤ (16384 : ℝ) * (p + q) ^ 8 *
            ((40 * (b + 1) * (2 * b + 1) - (6 * b + 7)) * (2 * s ^ 2 - 1) * R_den b s +
              8 * (b + 1) * (b - 1) * (40 * (b + 1) * (6 * b + 7)) * R_den b s -
              (40 * (b + 1) * (6 * b + 7)) * (2 * s ^ 2 - 1) * R_num b s) := by
          rw [mul_assoc, hsplit, h2s, hps, hs_eq, R_den_homog _ _ _ hSd, R_num_homog _ _ _ hSd, hb_eq]
          rw [id_bge5_C1R B p q]
          exact poly_bge5_C1R hB hp hq
        exact nonneg_of_mul_nonneg_right hnn (by positivity)
    have hmul_neg : ((1 / 10 : ℝ) / (4 * b + 4) -
        (2 * b + 1) / (2 * (4 * b + 4) - 2 * b - 1) -
        2 * (4 * b + 4) * (b - 1) / (2 * s ^ 2 - 1) + R_val b s) *
        (40 * (b + 1) * (6 * b + 7) * (2 * s ^ 2 - 1) * R_den b s) =
        -((40 * (b + 1) * (2 * b + 1) - (6 * b + 7)) * (2 * s ^ 2 - 1) * R_den b s +
          8 * (b + 1) * (b - 1) * (40 * (b + 1) * (6 * b + 7)) * R_den b s -
          (40 * (b + 1) * (6 * b + 7)) * (2 * s ^ 2 - 1) * R_num b s) := by
      dsimp only [R_val]
      have h1 : 4 * b + 4 = 4 * (b + 1) := by ring
      have h2 : 2 * (4 * b + 4) - 2 * b - 1 = 6 * b + 7 := by ring
      rw [h2, h1]
      have hb1 : b + 1 ≠ 0 := by linarith
      have h67 : 6 * b + 7 ≠ 0 := by linarith
      have h3 : 2 * s ^ 2 - 1 ≠ 0 := h2s2_pos.ne'
      have h4 : R_den b s ≠ 0 := hD_pos.ne'
      field_simp; ring
    exact nonpos_of_mul_nonpos_left (by rw [hmul_neg]; linarith) (by positivity)
  · refine U_case2_step (b := b) (by linarith) hs (by linarith) (by norm_num) ?_
    set v := s - (3 * b + 3 / 4)
    have hv : 0 ≤ v := by dsimp only [v]; linarith
    have hs_eq : s = 3 * b + 3 / 4 + v := by dsimp only [v]; ring
    have hnn : 0 ≤ (83886080 : ℝ) * (4 * (b - 1) * (2 * b + 1 - 2 * (1 / 10 : ℝ)) *
        (2 * s ^ 2 - 1) * (R_den b s) ^ 2 -
        (R_num b s * (2 * s ^ 2 - 1) - (2 * b + 1) * (b - 1) * R_den b s) ^ 2) := by
      rw [hs_eq, hb_eq, id_bge5_C2 B v]
      exact poly_bge5_C2 hB hv
    exact nonneg_of_mul_nonneg_right hnn (by norm_num)

private lemma lemma_C_analytic (n k b : ℕ) (hk : 0 < k) (hn : n = k + b + 1) (hb : 2 ≤ b)
    (h4 : 4 * b + 4 ≤ n) (hb2 : b = 2 → 19 ≤ n) (hb3 : b = 3 → 17 ≤ n)
    (y : ℝ) (hy : 7 * (b : ℝ) / 3 ≤ y) :
    let c := (b : ℝ) - 1
    let q := 1 + (if b = 2 then 1/100 else if b = 3 then 1/25
      else if b = 4 then 7/100 else 1/10 : ℝ) / n
    q * (Real.exp (-(y ^ 2 / (y - c))) / ((k + 1 : ℕ) : ℝ) ^ n *
        (1 - 1 / (y - (b : ℝ)) ^ 2) ^ (n * (b - 1)) * (1 - c ^ 2 / (y - c) ^ 2)) ≤
      Real.exp (-(y ^ 2 / (y - (b : ℝ)))) / (k : ℝ) ^ n *
        (1 - (b : ℝ) ^ 2 / (y - (b : ℝ)) ^ 2) := by
  intro c q
  set s := y - (b : ℝ)
  set α : ℝ := if b = 2 then 1/100 else if b = 3 then 1/25 else if b = 4 then 7/100 else 1/10
  have hb_r : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hs : 4 * (b : ℝ) / 3 ≤ s := by dsimp only [s]; linarith
  have hs_pos : 0 < s := by linarith
  have hs1_pos : 0 < s + 1 := by linarith
  have hsb_pos : 0 < s - (b : ℝ) := by linarith
  have hs2b_pos : 0 < s + 2 - (b : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hk1_eq : ((k + 1 : ℕ) : ℝ) = (n : ℝ) - (b : ℝ) := by
    have : (n : ℝ) = (k : ℝ) + (b : ℝ) + 1 := by exact_mod_cast hn
    push_cast; linarith
  have hk_eq : (k : ℝ) = (n : ℝ) - (b : ℝ) - 1 := by
    have : (n : ℝ) = (k : ℝ) + (b : ℝ) + 1 := by exact_mod_cast hn
    linarith
  have hα_nn : 0 ≤ α := by dsimp only [α]; split_ifs <;> norm_num
  have hq_pos : 0 < q := by
    have : q = 1 + α / (n : ℝ) := rfl
    rw [this]; positivity
  have hs_gt1 : 1 < s := by linarith
  have hs2_gt1 : 1 < s ^ 2 := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ < s * s := mul_lt_mul' hs_gt1.le hs_gt1 zero_le_one hs_pos
      _ = s ^ 2 := by ring
  have h1s2_pos : 0 < 1 - 1 / s ^ 2 := by
    rw [sub_pos, div_lt_one (sq_pos_of_pos hs_pos)]; exact hs2_gt1
  have hyc_eq : y - c = s + 1 := by dsimp only [c, s]; ring
  have h1c_pos : 0 < 1 - c ^ 2 / (y - c) ^ 2 := by
    rw [hyc_eq, sub_pos, div_lt_one (sq_pos_of_pos hs1_pos)]
    have hc0 : 0 ≤ c := by dsimp only [c]; linarith
    have hc_lt : c < s + 1 := by dsimp only [c]; linarith
    calc c ^ 2 = c * c := sq c
      _ < (s + 1) * (s + 1) := mul_lt_mul' hc_lt.le hc_lt hc0 hs1_pos
      _ = (s + 1) ^ 2 := (sq _).symm
  have h1b_pos : 0 < 1 - (b : ℝ) ^ 2 / (y - (b : ℝ)) ^ 2 := by
    change 0 < 1 - (b : ℝ) ^ 2 / s ^ 2
    rw [sub_pos, div_lt_one (sq_pos_of_pos hs_pos)]
    have hb_lt : (b : ℝ) < s := by linarith
    calc (b : ℝ) ^ 2 = (b : ℝ) * (b : ℝ) := sq _
      _ < s * s := mul_lt_mul' hb_lt.le hb_lt (by linarith) hs_pos
      _ = s ^ 2 := (sq s).symm
  have hLHS_pos : 0 < q * (Real.exp (-(y ^ 2 / (y - c))) / ((k + 1 : ℕ) : ℝ) ^ n *
      (1 - 1 / (y - (b : ℝ)) ^ 2) ^ (n * (b - 1)) * (1 - c ^ 2 / (y - c) ^ 2)) := by
    have hp1 : 0 < (1 - 1 / (y - (b : ℝ)) ^ 2) ^ (n * (b - 1)) := pow_pos h1s2_pos _
    exact mul_pos hq_pos (mul_pos (mul_pos (div_pos (Real.exp_pos _) (pow_pos hk1_pos _)) hp1) h1c_pos)
  have hRHS_pos : 0 < Real.exp (-(y ^ 2 / (y - (b : ℝ)))) / (k : ℝ) ^ n *
      (1 - (b : ℝ) ^ 2 / (y - (b : ℝ)) ^ 2) :=
    mul_pos (div_pos (Real.exp_pos _) (pow_pos hk_pos _)) h1b_pos
  rw [← Real.log_le_log_iff hLHS_pos hRHS_pos]
  -- Expand logs on both sides
  have hlogL : Real.log (q * (Real.exp (-(y ^ 2 / (y - c))) / ((k + 1 : ℕ) : ℝ) ^ n *
      (1 - 1 / (y - (b : ℝ)) ^ 2) ^ (n * (b - 1)) * (1 - c ^ 2 / (y - c) ^ 2))) =
      Real.log q + (-(y ^ 2 / (y - c))) - (n : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) +
      ((n * (b - 1) : ℕ) : ℝ) * Real.log (1 - 1 / s ^ 2) +
      Real.log (1 - c ^ 2 / (y - c) ^ 2) := by
    have hp1 : (1 - 1 / (y - (b : ℝ)) ^ 2) ^ (n * (b - 1)) ≠ 0 := (pow_pos h1s2_pos _).ne'
    have hd1 : Real.exp (-(y ^ 2 / (y - c))) / ((k + 1 : ℕ) : ℝ) ^ n ≠ 0 :=
      (div_pos (Real.exp_pos _) (pow_pos hk1_pos _)).ne'
    rw [Real.log_mul hq_pos.ne' (mul_ne_zero (mul_ne_zero hd1 hp1) h1c_pos.ne'),
        Real.log_mul (mul_ne_zero hd1 hp1) h1c_pos.ne',
        Real.log_mul hd1 hp1,
        Real.log_div (Real.exp_pos _).ne' (pow_pos hk1_pos _).ne',
        Real.log_exp, Real.log_pow, Real.log_pow]
    ring
  have hlogR : Real.log (Real.exp (-(y ^ 2 / (y - (b : ℝ)))) / (k : ℝ) ^ n *
      (1 - (b : ℝ) ^ 2 / (y - (b : ℝ)) ^ 2)) =
      -(y ^ 2 / s) - (n : ℝ) * Real.log (k : ℝ) + Real.log (1 - (b : ℝ) ^ 2 / s ^ 2) := by
    rw [Real.log_mul (div_pos (Real.exp_pos _) (pow_pos hk_pos _)).ne' h1b_pos.ne',
        Real.log_div (Real.exp_pos _).ne' (pow_pos hk_pos _).ne',
        Real.log_exp, Real.log_pow]
  rw [hlogL, hlogR]
  -- Bound each of the 4 log terms
  have ht1 : Real.log q ≤ α / (n : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hq_pos
    have : q - 1 = α / (n : ℝ) := by dsimp only [q, α]; ring
    linarith
  have ht2 : (n : ℝ) * Real.log (k : ℝ) - (n : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) ≤
      -1 - (2 * (b : ℝ) + 1) / (2 * (n : ℝ) - 2 * (b : ℝ) - 1) := by
    have hdiv : (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 - 1 / ((n : ℝ) - (b : ℝ)) := by
      rw [hk1_eq, hk_eq]
      have hnb_ne : (n : ℝ) - (b : ℝ) ≠ 0 := by linarith
      field_simp
    have hlog_eq : Real.log (k : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) =
        Real.log (1 - 1 / ((n : ℝ) - (b : ℝ))) := by
      rw [← Real.log_div hk_pos.ne' hk1_pos.ne', hdiv]
    have hnb_gt1 : 1 < (n : ℝ) - (b : ℝ) := by linarith
    have hv0 : 0 ≤ 1 / ((n : ℝ) - (b : ℝ)) := div_nonneg zero_le_one (by linarith)
    have hv1 : 1 / ((n : ℝ) - (b : ℝ)) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hle := log_one_sub_le hv0 hv1
    have hsimp : -2 * (1 / ((n : ℝ) - (b : ℝ))) / (2 - 1 / ((n : ℝ) - (b : ℝ))) =
        -2 / (2 * (n : ℝ) - 2 * (b : ℝ) - 1) := by
      simpa [mul_sub] using neg_two_div_sub hnb_gt1
    rw [hsimp] at hle
    have hmul := mul_le_mul_of_nonneg_left (hlog_eq ▸ hle) hn_pos.le
    have hrew : (n : ℝ) * (-2 / (2 * (n : ℝ) - 2 * (b : ℝ) - 1)) =
        -1 - (2 * (b : ℝ) + 1) / (2 * (n : ℝ) - 2 * (b : ℝ) - 1) := by
      have hden : 2 * (n : ℝ) - 2 * (b : ℝ) - 1 ≠ 0 := by linarith
      apply mul_right_cancel₀ hden
      rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden]
      ring
    linarith
  have ht3 : ((n * (b - 1) : ℕ) : ℝ) * Real.log (1 - 1 / s ^ 2) ≤
      -(2 * (n : ℝ) * ((b : ℝ) - 1) / (2 * s ^ 2 - 1)) := by
    have hcast : ((n * (b - 1) : ℕ) : ℝ) = (n : ℝ) * ((b : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
    rw [hcast]
    have hv0 : 0 ≤ 1 / s ^ 2 := div_nonneg zero_le_one (sq_nonneg s)
    have hv1 : 1 / s ^ 2 < 1 := by rw [div_lt_one (sq_pos_of_pos hs_pos)]; exact hs2_gt1
    have hle := log_one_sub_le hv0 hv1
    have hsimp : -2 * (1 / s ^ 2) / (2 - 1 / s ^ 2) = -2 / (2 * s ^ 2 - 1) := by
      exact neg_two_div_sub hs2_gt1
    rw [hsimp] at hle
    have hnb_nn : 0 ≤ (n : ℝ) * ((b : ℝ) - 1) := mul_nonneg hn_pos.le (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hle hnb_nn
    linarith [show (n : ℝ) * ((b : ℝ) - 1) * (-2 / (2 * s ^ 2 - 1)) =
      -(2 * (n : ℝ) * ((b : ℝ) - 1) / (2 * s ^ 2 - 1)) by ring]
  have hdx : y ^ 2 / s - y ^ 2 / (y - c) =
      1 + ((2 * (b : ℝ) - 1) * s + (b : ℝ) ^ 2) / (s * (s + 1)) := by
    rw [hyc_eq]
    have hy_eq : y = s + (b : ℝ) := by dsimp only [s]; ring
    rw [hy_eq]
    have h1 := hs_pos.ne'; have h2 := hs1_pos.ne'; field_simp; ring
  have ht4 : Real.log (1 - c ^ 2 / (y - c) ^ 2) - Real.log (1 - (b : ℝ) ^ 2 / s ^ 2) ≤
      ((2 * (b : ℝ) - 1) * s + (b : ℝ)) *
        (s ^ 2 * (s + 2 - (b : ℝ)) + (s + 1) ^ 2 * (s - (b : ℝ))) / R_den (b : ℝ) s := by
    set u4 := ((2 * (b : ℝ) - 1) * s + (b : ℝ)) / ((s + 1) ^ 2 * (s - (b : ℝ)))
    have hu4_nn : 0 ≤ u4 := by
      dsimp only [u4]
      have hnum : 0 ≤ (2 * (b : ℝ) - 1) * s + (b : ℝ) := add_nonneg (mul_nonneg (by linarith) hs_pos.le) (by linarith)
      exact div_nonneg hnum (mul_nonneg (sq_nonneg (s + 1)) hsb_pos.le)
    have hratio : (1 - c ^ 2 / (y - c) ^ 2) / (1 - (b : ℝ) ^ 2 / s ^ 2) = 1 + u4 := by
      rw [hyc_eq]
      dsimp only [c, u4]
      have h1b_ne : 1 - (b : ℝ) ^ 2 / s ^ 2 ≠ 0 := h1b_pos.ne'
      have hsb_ne : s - (b : ℝ) ≠ 0 := hsb_pos.ne'
      have hden1 : s ^ 2 - (b : ℝ) ^ 2 ≠ 0 := by rw [show s ^ 2 - (b : ℝ) ^ 2 = (s - (b : ℝ)) * (s + (b : ℝ)) by ring]; exact mul_ne_zero hsb_pos.ne' (by linarith)
      have h1 := hs_pos.ne'; have h2 := hs1_pos.ne'; field_simp; ring
    rw [← Real.log_div h1c_pos.ne' h1b_pos.ne', hratio]
    have hle := log_one_add_le_avg hu4_nn
    have h1u4 : 1 + u4 = s ^ 2 * (s + 2 - (b : ℝ)) / ((s + 1) ^ 2 * (s - (b : ℝ))) := by
      dsimp only [u4]
      have h1 := hs1_pos.ne'; have h2 := hsb_pos.ne'; field_simp; ring
    have heq : u4 * (2 + u4) / (2 * (1 + u4)) =
        ((2 * (b : ℝ) - 1) * s + (b : ℝ)) *
          (s ^ 2 * (s + 2 - (b : ℝ)) + (s + 1) ^ 2 * (s - (b : ℝ))) / R_den (b : ℝ) s := by
      have h1u4_ne : 1 + u4 ≠ 0 := by linarith
      have hD_ne : R_den (b : ℝ) s ≠ 0 := (R_den_pos hb_r hs).ne'
      rw [h1u4]
      dsimp only [u4, R_den]
      have h1 := hs_pos.ne'; have h2 := hs1_pos.ne'; have h3 := hsb_pos.ne'; have h4 := hs2b_pos.ne'; field_simp; ring
    linarith
  have hR_split : ((2 * (b : ℝ) - 1) * s + (b : ℝ) ^ 2) / (s * (s + 1)) +
      ((2 * (b : ℝ) - 1) * s + (b : ℝ)) *
        (s ^ 2 * (s + 2 - (b : ℝ)) + (s + 1) ^ 2 * (s - (b : ℝ))) / R_den (b : ℝ) s =
      R_val (b : ℝ) s := by
    dsimp only [R_val, R_num, R_den]
    have h1 := hs_pos.ne'; have h2 := hs1_pos.ne'; have h3 := hsb_pos.ne'; have h4 := hs2b_pos.ne'; field_simp
  have hU_le : α / (n : ℝ) - (2 * (b : ℝ) + 1) / (2 * (n : ℝ) - 2 * (b : ℝ) - 1) -
      2 * (n : ℝ) * ((b : ℝ) - 1) / (2 * s ^ 2 - 1) + R_val (b : ℝ) s ≤ 0 := by
    by_cases h2 : b = 2
    · subst h2
      have hn' : (19 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hb2 rfl
      have hs' : (8 : ℝ) / 3 ≤ s := by norm_num at hs; linarith
      have hα' : α = 1 / 100 := by simp [α]
      rw [hα']
      simpa using U_le_zero_b2 hn' hs'
    · by_cases h3 : b = 3
      · subst h3
        have hn' : (17 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hb3 rfl
        have hs' : (4 : ℝ) ≤ s := by norm_num at hs; linarith
        have hα' : α = 1 / 25 := by simp [α]
        rw [hα']
        simpa using U_le_zero_b3 hn' hs'
      · by_cases h4' : b = 4
        · subst h4'
          have hn' : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 20 ≤ n)
          have hs' : (16 : ℝ) / 3 ≤ s := by norm_num at hs; linarith
          have hα' : α = 7 / 100 := by simp [α]
          rw [hα']
          simpa using U_le_zero_b4 hn' hs'
        · have hb5 : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 5 ≤ b)
          have hn' : 4 * (b : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast h4
          have hα' : α = 1 / 10 := by simp [α, h2, h3, h4']
          rw [hα']
          exact U_le_zero_bge5 hb5 hn' hs
  linarith

end OMA.MincR2H2

theorem OMA.solution : OMA.R_minc_normalized_minimum_permanent_monotonicity_R2.H2 := by
  unfold OMA.R_minc_normalized_minimum_permanent_monotonicity_R2.H2
  intro n k b hk hn hb h4 hb2 hb3 A hA B hB hAB w a c q y hy
  have hb_r : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hy_ge : 7 * (b : ℝ) / 3 ≤ y := hy
  have hyb_pos : 0 < y - (b : ℝ) := by linarith
  have hyc_pos : 0 < y - c := by dsimp only [c]; linarith
  have hxA_nn : 0 ≤ y ^ 2 / (y - (b : ℝ)) := div_nonneg (sq_nonneg y) hyb_pos.le
  have hxB_nn : 0 ≤ y ^ 2 / (y - c) := div_nonneg (sq_nonneg y) hyc_pos.le
  have hwA : w A k (y ^ 2 / (y - (b : ℝ))) =
      (Real.exp (-(y ^ 2 / (y - (b : ℝ)))) / (k : ℝ) ^ n) *
        OMA.MincR2H2.mu (Finset.univ : Finset (Fin n ⊕ Fin n))
          (OMA.MincR2H2.matWeight A) (Real.sqrt (y ^ 2 / (y - (b : ℝ)))) :=
    OMA.MincR2H2.rook_sum_eq_mu A _ hxA_nn
  have hwB : w B (k + 1) (y ^ 2 / (y - c)) =
      (Real.exp (-(y ^ 2 / (y - c))) / ((k + 1 : ℕ) : ℝ) ^ n) *
        OMA.MincR2H2.mu (Finset.univ : Finset (Fin n ⊕ Fin n))
          (OMA.MincR2H2.matWeight B) (Real.sqrt (y ^ 2 / (y - c))) :=
    OMA.MincR2H2.rook_sum_eq_mu (l := k + 1) B _ hxB_nn
  obtain ⟨hposA, _, hmu_le⟩ := OMA.MincR2H2.mu_interpolation_bound hb hn hA hB hAB hy_ge
  have hC := OMA.MincR2H2.lemma_C_analytic n k b hk hn hb h4 hb2 hb3 y hy_ge
  have hq_pos : 0 < q := by
    dsimp only [q]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hnum_pos : (0 : ℝ) < (if b = 2 then 1/100 else if b = 3 then 1/25
        else if b = 4 then 7/100 else 1/10 : ℝ) := by
      split_ifs <;> norm_num
    linarith [div_pos hnum_pos hn_pos]
  have h1c_pos : 0 < 1 - c ^ 2 / (y - c) ^ 2 := by
    rw [sub_pos, div_lt_one (sq_pos_of_pos hyc_pos)]
    dsimp only [c]; nlinarith
  have hfac_nn : 0 ≤ q * (Real.exp (-(y ^ 2 / (y - c))) / ((k + 1 : ℕ) : ℝ) ^ n *
      (1 - c ^ 2 / (y - c) ^ 2)) := by
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    exact mul_nonneg hq_pos.le (mul_nonneg (div_nonneg (Real.exp_pos _).le (pow_nonneg hk1_pos.le _)) h1c_pos.le)
  set mA := OMA.MincR2H2.mu (Finset.univ : Finset (Fin n ⊕ Fin n))
    (OMA.MincR2H2.matWeight A) (Real.sqrt (y ^ 2 / (y - (b : ℝ))))
  set mB := OMA.MincR2H2.mu (Finset.univ : Finset (Fin n ⊕ Fin n))
    (OMA.MincR2H2.matWeight B) (Real.sqrt (y ^ 2 / (y - c)))
  set eA := Real.exp (-(y ^ 2 / (y - (b : ℝ)))) / (k : ℝ) ^ n
  set eB := Real.exp (-(y ^ 2 / (y - c))) / ((k + 1 : ℕ) : ℝ) ^ n
  set fA := 1 - (b : ℝ) ^ 2 / (y - (b : ℝ)) ^ 2
  set fB := 1 - c ^ 2 / (y - c) ^ 2
  set g := (1 - 1 / (y - (b : ℝ)) ^ 2) ^ (n * (b - 1))
  set qv := q
  have hC' : qv * (eB * g * fB) ≤ eA * fA := hC
  have hfac_nn' : 0 ≤ qv * (eB * fB) := hfac_nn
  clear_value mA mB eA eB fA fB g qv
  rw [hwA, hwB]
  calc qv * (eB * mB * fB)
      = (qv * (eB * fB)) * mB := by ring
    _ ≤ (qv * (eB * fB)) * (g * mA) := mul_le_mul_of_nonneg_left hmu_le hfac_nn'
    _ = (qv * (eB * g * fB)) * mA := by ring
    _ ≤ (eA * fA) * mA := mul_le_mul_of_nonneg_right hC' hposA.le
    _ = eA * mA * fA := by ring
