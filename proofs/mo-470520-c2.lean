import OMAStatements.S_mo_470520_c2

namespace OMA.S_mo_470520_c2

open Filter Topology MeasureTheory Classical
open scoped ENNReal

section

variable {P : Type} [Lattice P]

lemma lower_meas (p : P) : MeasurableSet[lowerSigma P] (Set.Iic p) :=
  MeasurableSpace.measurableSet_generateFrom
    (s := Set.range fun q : P => Set.Iic q) ⟨p, rfl⟩

-- A bounded below set gives a test function by taking its upward closure.
noncomputable def upValue (S : Set P) (p : P) : ℝ :=
  if ∃ x ∈ S, x ≤ p then 1 else 0

lemma up_like {S : Set P} (hs : S.Nonempty) (hb : BddBelow S) :
    CdfLike (upValue S) := by
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, hb⟩ := hb
  constructor
  · intro p
    unfold upValue
    split
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · intro p q hpq
    unfold upValue
    by_cases h : ∃ x ∈ S, x ≤ p
    · obtain ⟨x, hx, hxp⟩ := h
      rw [if_pos (show ∃ y ∈ S, y ≤ p from ⟨x, hx, hxp⟩),
          if_pos (show ∃ y ∈ S, y ≤ q from ⟨x, hx, le_trans hxp hpq⟩)] <;> exact le_rfl
    · rw [if_neg h]
      split
      · exact zero_le_one
      · exact le_rfl
  · intro u hu hu'
    have hm : a ∈ ⋃ n, Set.Iic (u n) := by
      rw [hu']
      exact Set.mem_univ _
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hm
    apply tendsto_atTop_of_eventually_const (i₀ := n)
    intro i hi
    unfold upValue
    exact if_pos (show ∃ x ∈ S, x ≤ u i from ⟨a, ha, hu hi hn⟩)
  · intro u hu hu'
    have hex : ∃ n, b ∉ Set.Iic (u n) := by
      by_contra h
      have hm : b ∈ ⋂ n, Set.Iic (u n) := by
        apply Set.mem_iInter.mpr
        intro n
        by_contra hn
        exact h ⟨n, hn⟩
      rw [hu'] at hm
      exact Set.notMem_empty b hm
    obtain ⟨n, hn⟩ := hex
    apply tendsto_atTop_of_eventually_const (i₀ := n)
    intro i hi
    unfold upValue
    apply if_neg
    rintro ⟨x, hx, hxi⟩
    exact hn (hu hi (show b ∈ Set.Iic (u i) from le_trans (hb hx) hxi))

-- A countable family of zero-one events is simultaneously determined almost surely.
lemma up_principal [Countable P] {S : Set P} (h : IsCdf (upValue S)) :
    ∃ x : P, ∀ p, x ≤ p ↔ ∃ y ∈ S, y ≤ p := by
  letI : MeasurableSpace P := lowerSigma P
  obtain ⟨μ, hμ, he⟩ := h
  letI : IsProbabilityMeasure μ := hμ
  have hall : ∀ᵐ x ∂μ, ∀ p, x ≤ p ↔ ∃ y ∈ S, y ≤ p := by
    apply ae_all_iff.mpr
    intro p
    have e := he p
    unfold upValue at e
    by_cases hp : ∃ y ∈ S, y ≤ p
    · rw [if_pos hp] at e
      have em : μ (Set.Iic p) = 1 := (ENNReal.toReal_eq_one_iff _).mp e
      have ha : ∀ᵐ x ∂μ, x ∈ Set.Iic p :=
        (mem_ae_iff_prob_eq_one (μ := μ) (lower_meas p)).mpr em
      exact ha.mono fun _ hx => ⟨fun _ => hp, fun _ => hx⟩
    · rw [if_neg hp] at e
      have em : μ (Set.Iic p) = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).mp e).resolve_right (measure_ne_top μ _)
      have ha : ∀ᵐ x ∂μ, x ∉ Set.Iic p := measure_eq_zero_iff_ae_notMem.mp em
      exact ha.mono fun _ hx => ⟨fun hle => (hx hle).elim, fun hy => (hp hy).elim⟩
  exact hall.exists

lemma least_of_all_cdf [Countable P] (H : ∀ f : P → ℝ, CdfLike f → IsCdf f)
    (S : Set P) (hs : S.Nonempty) (hb : BddBelow S) : ∃ x, IsLeast S x := by
  obtain ⟨x, hx⟩ := up_principal (H _ (up_like hs hb))
  obtain ⟨a, ha, hax⟩ := (hx x).mp le_rfl
  exact ⟨a, ha, fun b h => le_trans hax ((hx b).mpr ⟨b, h, le_rfl⟩)⟩

lemma order_necessary [Countable P] (H : ∀ f : P → ℝ, CdfLike f → IsCdf f) :
    (∀ a b : P, a ≤ b ∨ b ≤ a) ∧ ∀ p : P, (Set.Ici p).IsWF := by
  constructor
  · intro a b
    let S : Set P := {x | x = a ∨ x = b}
    have hb : BddBelow S := by
      refine ⟨a ⊓ b, ?_⟩
      intro x hx
      rcases (show x = a ∨ x = b from hx) with rfl | rfl
      · exact inf_le_left
      · exact inf_le_right
    obtain ⟨x, hx, hmin⟩ := least_of_all_cdf H S ⟨a, Or.inl rfl⟩ hb
    have hxa : x ≤ a := hmin (show a ∈ S from Or.inl rfl)
    have hxb : x ≤ b := hmin (show b ∈ S from Or.inr rfl)
    rcases (show x = a ∨ x = b from hx) with rfl | rfl
    · exact Or.inl hxb
    · exact Or.inr hxa
  · intro p
    apply Set.isWF_iff_no_descending_seq.mpr
    intro u hu hpu
    have hb : BddBelow (Set.range u) := by
      refine ⟨p, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact hpu n
    obtain ⟨x, ⟨n, rfl⟩, hmin⟩ :=
      least_of_all_cdf H (Set.range u) ⟨u 0, 0, rfl⟩ hb
    exact not_le_of_gt (hu (Nat.lt_succ_self n))
      (hmin (show u (n + 1) ∈ Set.range u from ⟨n + 1, rfl⟩))

-- The two end conditions control every cut of height strictly between zero and one.
lemma cut_nonempty [Countable P] [Nonempty P] {f : P → ℝ} (hf : CdfLike f)
    {t : ℝ} (ht : t < 1) : {p | t < f p}.Nonempty := by
  obtain ⟨u, hu, htop⟩ := exists_seq_monotone_tendsto_atTop_atTop P
  have he : ⋃ n, Set.Iic (u n) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := (htop.eventually_ge_atTop x).exists
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  have hlim := hf.to_one u (fun _ _ hij => Set.Iic_subset_Iic.mpr (hu hij)) he
  obtain ⟨n, hn⟩ := (hlim.eventually (eventually_gt_nhds ht)).exists
  exact ⟨u n, hn⟩

lemma cut_bounded [Countable P] [Nonempty P] {f : P → ℝ} (hf : CdfLike f)
    (htot : ∀ a b : P, a ≤ b ∨ b ≤ a) {t : ℝ} (ht : 0 < t) :
    BddBelow {p | t < f p} := by
  obtain ⟨u, hu, hbot⟩ := exists_seq_antitone_tendsto_atTop_atBot P
  by_cases he : ⋂ n, Set.Iic (u n) = ∅
  · have hlim := hf.to_zero u (fun _ _ hij => Set.Iic_subset_Iic.mpr (hu hij)) he
    obtain ⟨n, hn⟩ := (hlim.eventually (eventually_lt_nhds ht)).exists
    refine ⟨u n, ?_⟩
    intro p hp
    rcases htot (u n) p with h | h
    · exact h
    · have htp : t < f p := hp
      exact (not_le_of_gt hn (lt_of_lt_of_le htp (hf.mono h)).le).elim
  · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr he
    refine ⟨x, ?_⟩
    intro p _
    obtain ⟨n, hn⟩ := (hbot.eventually_le_atBot p).exists
    exact le_trans (Set.mem_iInter.mp hx n) hn

lemma cut_minimum [Countable P] [Nonempty P] {f : P → ℝ} (hf : CdfLike f)
    (htot : ∀ a b : P, a ≤ b ∨ b ≤ a) (hw : ∀ p : P, (Set.Ici p).IsWF)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : ∃ x, ∀ p, x ≤ p ↔ t < f p := by
  let S := {p | t < f p}
  have hs : S.Nonempty := cut_nonempty hf ht.2
  obtain ⟨b, hb⟩ := cut_bounded hf htot ht.1
  have hwf : S.IsWF := (hw b).mono fun _ h => hb h
  refine ⟨hwf.min hs, ?_⟩
  intro p
  constructor
  · intro h
    have hm : t < f (hwf.min hs) := hwf.min_mem hs
    exact lt_of_lt_of_le hm (hf.mono h)
  · intro h
    by_contra hn
    exact hwf.not_lt_min hs (show p ∈ S from h)
      (lt_of_le_not_ge ((htot (hwf.min hs) p).resolve_left hn) hn)

-- Extend the choice of a minimum by a fixed value off the unit interval.
lemma quantile_exists [Countable P] [Nonempty P] {f : P → ℝ} (hf : CdfLike f)
    (htot : ∀ a b : P, a ≤ b ∨ b ≤ a) (hw : ∀ p : P, (Set.Ici p).IsWF) (d : P) :
    ∃ g : ℝ → P, ∀ p, g ⁻¹' Set.Iic p =
      Set.Ioo 0 (f p) ∪ ((Set.Ioo (0 : ℝ) 1)ᶜ ∩ {t : ℝ | d ≤ p}) := by
  have hc : ∀ t : ℝ, ∃ x : P, ∀ p : P, x ≤ p ↔
      t ∈ Set.Ioo 0 (f p) ∨ (t ∉ Set.Ioo 0 1 ∧ d ≤ p) := by
    intro t
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
    · obtain ⟨x, hx⟩ := cut_minimum hf htot hw ht
      refine ⟨x, fun p => ⟨fun h => Or.inl ⟨ht.1, (hx p).mp h⟩, ?_⟩⟩
      rintro (h | h)
      · exact (hx p).mpr h.2
      · exact (h.1 ht).elim
    · refine ⟨d, fun p => ⟨fun h => Or.inr ⟨ht, h⟩, ?_⟩⟩
      rintro (h | h)
      · exact (ht ⟨h.1, lt_of_lt_of_le h.2 (hf.mem_unit p).2⟩).elim
      · exact h.2
  choose g hg using hc
  exact ⟨g, fun p => Set.ext fun t => hg t p⟩

lemma quantile_law {f : P → ℝ} (hf : CdfLike f) (d : P) (g : ℝ → P)
    (hg : ∀ p, g ⁻¹' Set.Iic p =
      Set.Ioo 0 (f p) ∪ ((Set.Ioo (0 : ℝ) 1)ᶜ ∩ {t : ℝ | d ≤ p})) : IsCdf f := by
  letI : MeasurableSpace P := lowerSigma P
  have hm : Measurable g := by
    apply measurable_generateFrom (f := g) (s := Set.range fun q : P => Set.Iic q)
    rintro _ ⟨p, rfl⟩
    rw [hg p]
    exact measurableSet_Ioo.union (measurableSet_Ioo.compl.inter (MeasurableSet.const (d ≤ p)))
  let ν : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  haveI : IsProbabilityMeasure ν := by
    constructor
    unfold ν
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
  refine ⟨ν.map g, Measure.isProbabilityMeasure_map (μ := ν) hm.aemeasurable, ?_⟩
  intro p
  have he : (g ⁻¹' Set.Iic p) ∩ Set.Ioo 0 1 = Set.Ioo 0 (f p) := by
    rw [hg p]
    apply Set.ext
    intro t
    constructor
    · rintro ⟨h | h, ht⟩
      · exact h
      · exact (h.1 ht).elim
    · intro h
      exact ⟨Or.inl h, h.1, lt_of_lt_of_le h.2 (hf.mem_unit p).2⟩
  unfold ν
  rw [Measure.map_apply hm (lower_meas p), Measure.restrict_apply' measurableSet_Ioo,
      he, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (hf.mem_unit p).1]

lemma order_sufficient [Countable P] [Nonempty P]
    (htot : ∀ a b : P, a ≤ b ∨ b ≤ a) (hw : ∀ p : P, (Set.Ici p).IsWF)
    (f : P → ℝ) (hf : CdfLike f) : IsCdf f := by
  let d := Classical.choice (inferInstance : Nonempty P)
  obtain ⟨g, hg⟩ := quantile_exists hf htot hw d
  exact quantile_law hf d g hg

-- Finite differences of the inclusion-exclusion expression.
lemma inf_insert_pair (p q : P) (T : Finset P) :
    (insert p (insert q T)).inf' (Finset.insert_nonempty _ _) id =
      (insert (p ⊓ q) T).inf' (Finset.insert_nonempty _ _) id := by
  apply eq_of_forall_le_iff
  intro x
  simp only [Finset.le_inf'_iff, Finset.forall_mem_insert, id, le_inf_iff, and_assoc]

lemma diff_empty (f : P → ℝ) (p : P) : inclExcl f ∅ p = f p := by
  unfold inclExcl
  rw [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul] <;> rfl

lemma diff_insert_new (f : P → ℝ) (F : Finset P) (p q : P) (hq : q ∉ F) :
    inclExcl f (insert q F) p = inclExcl f F p - inclExcl f F (p ⊓ q) := by
  unfold inclExcl
  rw [Finset.sum_powerset_insert hq, sub_eq_add_neg, add_right_inj, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro T hT
  have ht : q ∉ T := fun h => hq (Finset.mem_powerset.mp hT h)
  rw [Finset.card_insert_of_notMem ht, inf_insert_pair, pow_succ, mul_neg_one, neg_mul]

lemma diff_zero (f : P → ℝ) {F : Finset P} {p q : P} (hq : q ∈ F) (hpq : p ≤ q) :
    inclExcl f F p = 0 := by
  rw [← Finset.insert_erase hq, diff_insert_new f (F.erase q) p q (Finset.notMem_erase q F),
      inf_eq_left.mpr hpq, sub_self]

lemma diff_insert (f : P → ℝ) (F : Finset P) (p q : P) :
    inclExcl f (insert q F) p = inclExcl f F p - inclExcl f F (p ⊓ q) := by
  by_cases h : q ∈ F
  · rw [Finset.insert_eq_of_mem h, diff_zero f h (show p ⊓ q ≤ q from inf_le_right), sub_zero]
  · exact diff_insert_new f F p q h

-- Exclusions already accounted for inside the lower set of p can be dropped.
lemma diff_absorb (f : P → ℝ) (p : P) (F G : Finset P)
    (h : ∀ q ∈ G, ∃ c ∈ F, p ⊓ q ≤ c) :
    inclExcl f (F ∪ G) p = inclExcl f F p := by
  induction G using Finset.induction_on with
  | empty => rw [Finset.union_empty]
  | insert q G _ ih =>
    obtain ⟨c, hc, hle⟩ := h q (Finset.mem_insert_self _ _)
    rw [Finset.union_insert, diff_insert, diff_zero f (Finset.mem_union_left G hc) hle,
        sub_zero]
    exact ih fun a ha => h a (Finset.mem_insert_of_mem ha)

lemma diff_clip (f : P → ℝ) (p : P) (F : Finset P) :
    inclExcl f F p = inclExcl f (F.image fun q => p ⊓ q) p := by
  let G := F.image fun q => p ⊓ q
  have h₁ : ∀ q ∈ G, ∃ c ∈ F, p ⊓ q ≤ c := by
    intro q hq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨a, ha, le_trans inf_le_right inf_le_right⟩
  have h₂ : ∀ q ∈ F, ∃ c ∈ G, p ⊓ q ≤ c :=
    fun q hq => ⟨p ⊓ q, Finset.mem_image_of_mem (fun a => p ⊓ a) hq, le_rfl⟩
  exact (diff_absorb f p F G h₁).symm.trans
    (by rw [Finset.union_comm, diff_absorb f p G F h₂])

abbrev Tests (p : P) := {F : Finset P // ∀ q ∈ F, q < p}

def noTests (p : P) : Tests p :=
  ⟨∅, fun q h => (Finset.notMem_empty q h).elim⟩

abbrev PositiveDiff (f : P → ℝ) : Prop :=
  ∀ (p : P) (F : Finset P), (∀ q ∈ F, q < p) → 0 ≤ inclExcl f F p

variable {f : P → ℝ}

lemma mass_nonneg (h : PositiveDiff f) (p : P) : 0 ≤ pointMass f p := by
  letI : Nonempty (Tests p) := ⟨noTests p⟩
  unfold pointMass
  exact le_ciInf fun F : Tests p => h p F.val F.property

lemma mass_le_test (h : PositiveDiff f) (p : P) (F : Finset P) (hF : ∀ q ∈ F, q < p) :
    pointMass f p ≤ inclExcl f F p := by
  have hb : BddBelow (Set.range fun G : Tests p => inclExcl f G.val p) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨G, rfl⟩
    exact h p G.val G.property
  exact ciInf_le hb (⟨F, hF⟩ : Tests p)

lemma mass_le_diff (h : PositiveDiff f) (p : P) (F : Finset P)
    (hF : ∀ q ∈ F, ¬p ≤ q) : pointMass f p ≤ inclExcl f F p := by
  rw [diff_clip f p F]
  apply mass_le_test h
  intro x hx
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
  exact lt_of_le_not_ge inf_le_left fun he => hF q hq (le_trans he inf_le_right)

lemma diff_nonneg (h : PositiveDiff f) (p : P) (F : Finset P) : 0 ≤ inclExcl f F p := by
  by_cases hd : ∃ q ∈ F, p ≤ q
  · obtain ⟨q, hq, hpq⟩ := hd
    rw [diff_zero f hq hpq] <;> exact le_rfl
  · exact le_trans (mass_nonneg h p) (mass_le_diff h p F fun q hq hpq => hd ⟨q, hq, hpq⟩)

lemma diff_union_le (h : PositiveDiff f) (p : P) (F G : Finset P) :
    inclExcl f (F ∪ G) p ≤ inclExcl f F p := by
  induction G using Finset.induction_on with
  | empty => rw [Finset.union_empty] <;> exact le_rfl
  | insert q G _ ih =>
    rw [Finset.union_insert, diff_insert]
    exact le_trans (sub_le_self _ (diff_nonneg h _ _)) ih

lemma mass_of_cofinal (h : PositiveDiff f) (p : P) (C : Finset P)
    (hc : ∀ c ∈ C, c < p) (hco : ∀ q, q < p → ∃ c ∈ C, q ≤ c) :
    pointMass f p = inclExcl f C p := by
  apply le_antisymm (mass_le_test h p C hc)
  letI : Nonempty (Tests p) := ⟨noTests p⟩
  unfold pointMass
  apply le_ciInf
  intro F
  have hd : ∀ q ∈ F.val, ∃ c ∈ C, p ⊓ q ≤ c := by
    intro q hq
    obtain ⟨c, hc', hqc⟩ := hco q (F.property q hq)
    exact ⟨c, hc', le_trans inf_le_right hqc⟩
  have he := diff_union_le h p F.val C
  rw [Finset.union_comm, diff_absorb f p C F.val hd] at he
  exact he

lemma cover_masses (h : PositiveDiff f) (hfin : ∀ p : P, {q : P | q ⋖ p}.Finite)
    (hc : ∀ p q : P, q < p → ∃ c, q ≤ c ∧ c ⋖ p) :
    pointMass f = fun p => inclExcl f (hfin p).toFinset p := by
  funext p
  apply mass_of_cofinal h
  · intro c hmem
    have hcov : c ⋖ p := (hfin p).mem_toFinset.mp hmem
    exact hcov.lt
  · intro q hq
    obtain ⟨c, hqc, hcov⟩ := hc p q hq
    exact ⟨c, (hfin p).mem_toFinset.mpr hcov, hqc⟩

-- The region left over after all the exclusions in F.
def region (p : P) (F : Finset P) : Set P :=
  {x | x ≤ p ∧ ∀ q ∈ F, ¬x ≤ q}

lemma region_empty (p : P) : region p ∅ = Set.Iic p := by
  apply Set.ext
  intro x
  exact ⟨fun h => h.1, fun h => ⟨h, fun q hq => (Finset.notMem_empty q hq).elim⟩⟩

lemma region_insert (p q : P) (F : Finset P) :
    region p (insert q F) = region p F \ Set.Iic q := by
  apply Set.ext
  intro x
  constructor
  · intro h
    exact ⟨⟨h.1, fun a ha => h.2 a (Finset.mem_insert_of_mem ha)⟩,
      h.2 q (Finset.mem_insert_self _ _)⟩
  · rintro ⟨h, hn⟩
    refine ⟨h.1, ?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | hmem
    · exact hn
    · exact h.2 a hmem

lemma region_inf (p q : P) (F : Finset P) :
    region (p ⊓ q) F = region p F ∩ Set.Iic q := by
  apply Set.ext
  intro x
  exact ⟨fun h => ⟨⟨le_trans h.1 inf_le_left, h.2⟩, le_trans h.1 inf_le_right⟩,
    fun h => ⟨le_inf h.1.1 h.2, h.1.2⟩⟩

lemma region_anti (p : P) {F G : Finset P} (h : F ⊆ G) : region p G ⊆ region p F :=
  fun _ hx => ⟨hx.1, fun q hq => hx.2 q (h hq)⟩

lemma region_directed (p : P) : Directed (· ⊇ ·) (fun F : Tests p => region p F.val) := by
  intro F G
  have h : ∀ q ∈ F.val ∪ G.val, q < p := by
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · exact F.property q hq
    · exact G.property q hq
  exact ⟨⟨F.val ∪ G.val, h⟩, region_anti p Finset.subset_union_left,
    region_anti p Finset.subset_union_right⟩

lemma region_inter (p : P) : (⋂ F : Tests p, region p F.val) = {p} := by
  apply Set.ext
  intro x
  rw [Set.mem_iInter, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hxp : x ≤ p := (hx (noTests p)).1
    by_contra hn
    have hF : ∀ a ∈ ({x} : Finset P), a < p := by
      intro a ha
      rw [Finset.mem_singleton.mp ha]
      exact lt_of_le_of_ne hxp hn
    exact (hx ⟨{x}, hF⟩).2 x (Finset.mem_singleton_self x) le_rfl
  · rintro rfl F
    exact ⟨le_rfl, fun q hq => not_le_of_gt (F.property q hq)⟩

section MeasureLemmas

variable [MeasurableSpace P]

lemma region_meas (hm : ∀ p : P, MeasurableSet (Set.Iic p)) (p : P) (F : Finset P) :
    MeasurableSet (region p F) := by
  induction F using Finset.induction_on with
  | empty =>
    rw [region_empty]
    exact hm p
  | insert q F _ ih =>
    rw [region_insert]
    exact ih.diff (hm q)

lemma singleton_meas [Countable P] (hm : ∀ p : P, MeasurableSet (Set.Iic p)) :
    MeasurableSingletonClass P := by
  constructor
  intro p
  rw [← region_inter p]
  exact MeasurableSet.iInter fun F : Tests p => region_meas hm p F.val

variable (μ : Measure P) [IsProbabilityMeasure μ]

lemma diff_measure (hm : ∀ p : P, MeasurableSet (Set.Iic p))
    (he : ∀ p, (μ (Set.Iic p)).toReal = f p) (p : P) (F : Finset P) :
    inclExcl f F p = μ.real (region p F) := by
  induction F using Finset.induction_on generalizing p with
  | empty =>
    rw [diff_empty, region_empty]
    exact (he p).symm
  | insert q F _ ih =>
    rw [diff_insert, ih p, ih (p ⊓ q), region_insert, region_inf, sub_eq_iff_eq_add]
    exact (measureReal_sdiff_add_inter (μ := μ) (s := region p F) (hm q)
      (measure_ne_top μ _)).symm

lemma mass_measure [Countable P] (hm : ∀ p : P, MeasurableSet (Set.Iic p))
    (he : ∀ p, (μ (Set.Iic p)).toReal = f p) (p : P) :
    pointMass f p = (μ {p}).toReal := by
  have hfin : ∀ F : Tests p, μ (region p F.val) ≠ ∞ := fun _ => measure_ne_top μ _
  have hi : μ {p} = ⨅ F : Tests p, μ (region p F.val) := by
    rw [← region_inter p]
    exact Directed.measure_iInter (μ := μ) (s := fun F : Tests p => region p F.val)
      (fun F : Tests p => (region_meas hm p F.val).nullMeasurableSet)
      (region_directed p) ⟨noTests p, hfin _⟩
  rw [hi, ENNReal.toReal_iInf hfin]
  unfold pointMass
  apply iInf_congr
  intro F
  exact diff_measure μ hm he p F.val

end MeasureLemmas

lemma pmf_real_sum (w : PMF P) : HasSum (fun p => (w p).toReal) 1 := by
  have hs := ENNReal.hasSum_toReal w.tsum_coe_ne_top
  rw [← ENNReal.tsum_toReal_eq w.apply_ne_top, w.tsum_coe, ENNReal.toReal_one] at hs
  exact hs

lemma cdf_conditions [Countable P] (hc : IsCdf f) :
    (∀ p, f p ≤ 1) ∧ PositiveDiff f ∧ HasSum (pointMass f) 1 := by
  letI : MeasurableSpace P := lowerSigma P
  obtain ⟨μ, hμ, he⟩ := hc
  letI : IsProbabilityMeasure μ := hμ
  refine ⟨?_, ?_, ?_⟩
  · intro p
    rw [← he p]
    exact measureReal_le_one (μ := μ) (s := Set.Iic p)
  · intro p F _
    rw [diff_measure μ lower_meas he p F]
    exact measureReal_nonneg
  · letI : MeasurableSingletonClass P := singleton_meas lower_meas
    have hm : pointMass f = fun p => (μ.toPMF p).toReal := by
      funext p
      rw [Measure.toPMF_apply]
      exact mass_measure μ lower_meas he p
    rw [hm]
    exact pmf_real_sum μ.toPMF

-- Remove a minimal sample point first. No remaining point is lost when its ideal is excluded.
lemma sum_region_le (h : PositiveDiff f) (p : P) (s F : Finset P)
    (hs : ∀ x ∈ s, x ∈ region p F) :
    (∑ x ∈ s, pointMass f x) ≤ inclExcl f F p := by
  induction s using Finset.strongInductionOn generalizing F with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h0 | hne
    · rw [h0, Finset.sum_empty]
      exact diff_nonneg h p F
    obtain ⟨x, hx, hmin⟩ := Finset.exists_minimal hne
    have hs' : ∀ y ∈ s.erase x, y ∈ region p (insert x F) := by
      rw [region_insert]
      intro y hy
      obtain ⟨hn, hym⟩ := Finset.mem_erase.mp hy
      exact ⟨hs y hym, fun hyx => hn (le_antisymm hyx (hmin hym hyx))⟩
    have hrest := ih (s.erase x) (Finset.erase_ssubset hx) (insert x F) hs'
    have hx' : x ≤ p := (hs x hx).1
    rw [diff_insert, inf_eq_right.mpr hx'] at hrest
    have hxmass := mass_le_diff h x F (hs x hx).2
    rw [← Finset.add_sum_erase s (pointMass f) hx]
    linarith only [hrest, hxmass]

lemma sum_inside_le (h : PositiveDiff f) (p : P) (s : Finset P)
    (hs : ∀ x ∈ s, x ∈ Set.Iic p) : (∑ x ∈ s, pointMass f x) ≤ f p := by
  have hr : ∀ x ∈ s, x ∈ region p ∅ := by
    rw [region_empty]
    exact hs
  have he := sum_region_le h p s ∅ hr
  rw [diff_empty] at he
  exact he

lemma sum_outside_le (h1 : ∀ x, f x ≤ 1) (h : PositiveDiff f) (p : P) (s : Finset P)
    (hs : ∀ x ∈ s, x ∈ (Set.Iic p)ᶜ) :
    (∑ x ∈ s, pointMass f x) ≤ 1 - f p := by
  let b := (insert p s).sup' (Finset.insert_nonempty p s) id
  have hpb : p ≤ b := Finset.le_sup' id (Finset.mem_insert_self p s)
  have hr : ∀ x ∈ s, x ∈ region b (insert p ∅) := by
    rw [region_insert, region_empty]
    intro x hx
    have hxb : x ≤ b := Finset.le_sup' id (Finset.mem_insert_of_mem (b := p) hx)
    exact ⟨hxb, hs x hx⟩
  have he := sum_region_le h b s (insert p ∅) hr
  rw [diff_insert, diff_empty f b, diff_empty f (b ⊓ p), inf_eq_right.mpr hpb] at he
  linarith only [he, h1 b]

-- Pass bounds for finite subsamples of a set to its probability.
lemma pmf_bound [MeasurableSpace P] (w : PMF P) (m : P → ℝ)
    (hw : ∀ x, (w x).toReal = m x) {S : Set P} (hS : MeasurableSet S)
    {c : ℝ} (hb : ∀ s : Finset P, (∀ x ∈ s, x ∈ S) → (∑ x ∈ s, m x) ≤ c) :
    w.toMeasure.real S ≤ c := by
  have hfin := ENNReal.ne_top_of_tsum_ne_top (w.tsum_coe_indicator_ne_top S)
  rw [measureReal_def, w.toMeasure_apply hS, ENNReal.tsum_toReal_eq hfin]
  apply Real.tsum_le_of_sum_le
  · exact fun _ => ENNReal.toReal_nonneg
  intro s
  have he : (∑ x ∈ s, (S.indicator w x).toReal) = ∑ x ∈ s.filter (· ∈ S), m x := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, if_pos hx, hw x]
    · rw [Set.indicator_of_notMem hx, if_neg hx, ENNReal.toReal_zero]
  rw [he]
  exact hb _ fun _ hx => (Finset.mem_filter.mp hx).2

lemma mass_pmf (h : PositiveDiff f) (hs : HasSum (pointMass f) 1) :
    ∃ w : PMF P, ∀ x, (w x).toReal = pointMass f x := by
  have ht : HasSum (fun x => ENNReal.ofReal (pointMass f x)) 1 := by
    apply ENNReal.summable.hasSum_iff.mpr
    rw [← ENNReal.ofReal_tsum_of_nonneg (mass_nonneg h) hs.summable,
        hs.tsum_eq, ENNReal.ofReal_one]
  exact ⟨⟨fun x => ENNReal.ofReal (pointMass f x), ht⟩,
    fun x => ENNReal.toReal_ofReal (mass_nonneg h x)⟩

lemma cdf_of_conditions (h1 : ∀ p, f p ≤ 1) (h : PositiveDiff f)
    (hs : HasSum (pointMass f) 1) : IsCdf f := by
  letI : MeasurableSpace P := lowerSigma P
  obtain ⟨w, hw⟩ := mass_pmf h hs
  refine ⟨w.toMeasure, inferInstance, ?_⟩
  intro p
  change w.toMeasure.real (Set.Iic p) = f p
  have hi := pmf_bound w _ hw (lower_meas p) (sum_inside_le h p)
  have ho := pmf_bound w _ hw (lower_meas p).compl (sum_outside_le h1 h p)
  have hu := probReal_add_probReal_compl (μ := w.toMeasure) (lower_meas p)
  linarith only [hi, ho, hu]

end

theorem main_proof :
    -- 1. the condition on the poset
    (∀ (P : Type) [Lattice P] [Countable P] [Nonempty P],
      (∀ f : P → ℝ, CdfLike f → IsCdf f) ↔
        (∀ a b : P, a ≤ b ∨ b ≤ a) ∧ ∀ p : P, (Set.Ici p).IsWF) ∧
    -- 2. the condition on the function
    (∀ (P : Type) [Lattice P] [Countable P] (f : P → ℝ),
      IsCdf f ↔
        (∀ p, f p ≤ 1) ∧
        (∀ (p : P) (F : Finset P), (∀ q ∈ F, q < p) → 0 ≤ inclExcl f F p) ∧
        HasSum (pointMass f) 1) ∧
    -- 3. the same when each element covers finitely many others
    (∀ (P : Type) [Lattice P] [Countable P] (hfin : ∀ p : P, {q : P | q ⋖ p}.Finite),
      (∀ p q : P, q < p → ∃ c, q ≤ c ∧ c ⋖ p) →
      ∀ f : P → ℝ,
        IsCdf f ↔
          (∀ p, f p ≤ 1) ∧
          (∀ (p : P) (F : Finset P), (∀ q ∈ F, q < p) → 0 ≤ inclExcl f F p) ∧
          HasSum (fun p => inclExcl f (hfin p).toFinset p) 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro P instL instC instN
    exact ⟨order_necessary, fun h => order_sufficient h.1 h.2⟩
  · intro P instL instC f
    exact ⟨cdf_conditions, fun h => cdf_of_conditions h.1 h.2.1 h.2.2⟩
  · intro P instL instC hfin hc f
    constructor
    · intro hf
      obtain ⟨h1, h, hs⟩ := cdf_conditions hf
      rw [cover_masses h hfin hc] at hs
      exact ⟨h1, h, hs⟩
    · rintro ⟨h1, h, hs⟩
      apply cdf_of_conditions h1 h
      rw [cover_masses h hfin hc]
      exact hs

end OMA.S_mo_470520_c2

theorem OMA.solution : type_of% @OMA.S_mo_470520_c2.main := OMA.S_mo_470520_c2.main_proof
