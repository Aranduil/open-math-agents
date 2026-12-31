import OMAStatements.S_neural_code_wheel_bubbles_up
import Mathlib

-- Credit: @Qwert-ly

open OMA.S_neural_code_wheel_bubbles_up

namespace WheelBubblesAdapted

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def coneDomain (D : Set E) (p : E) (r : ℝ) : Set (E × ℝ) :=
  {z | z.1 ∈ D ∧ ‖z.1 - p‖ + z.2 < r}

lemma coneConvex {D : Set E} (h : Convex ℝ D) (p : E) (r : ℝ) :
    Convex ℝ (coneDomain D p r) := by
  have hd : ConvexOn ℝ Set.univ (fun z : E × ℝ => dist z.1 p) :=
    (convexOn_dist p convex_univ).comp_linearMap (LinearMap.fst ℝ E ℝ)
  have ht : ConvexOn ℝ Set.univ (fun z : E × ℝ => z.2) :=
    (LinearMap.snd ℝ E ℝ).convexOn convex_univ
  change Convex ℝ ((LinearMap.fst ℝ E ℝ) ⁻¹' D ∩ {z : E × ℝ | ‖z.1 - p‖ + z.2 < r})
  refine (h.linear_preimage (LinearMap.fst ℝ E ℝ)).inter ?_
  simpa [dist_eq_norm] using (hd.add ht).convex_lt r

omit [NormedSpace ℝ E] in
lemma coneOpen {D : Set E} (h : IsOpen D) (p : E) (r : ℝ) :
    IsOpen (coneDomain D p r) :=
  (h.preimage continuous_fst).inter
    (isOpen_lt (by fun_prop : Continuous (fun z : E × ℝ => ‖z.1 - p‖ + z.2)) continuous_const)

lemma segmentDown {x y z : E × ℝ} (h : z ∈ segment ℝ x y) :
    z.1 ∈ segment ℝ x.1 y.1 := by
  obtain ⟨a,b,ha,hb,e,rfl⟩ := h
  exact ⟨a,b,ha,hb,e,rfl⟩

variable {n : ℕ}
abbrev Word (n : ℕ) := Finset (Fin n)

lemma mem_region {d : ℕ} (U : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (s : Word n) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ region U s ↔ ∀ i ∈ s, x ∈ U i := by
  simp only [region, Set.mem_iInter]

lemma reduction (C : Finset (Word n)) (a b c t : Word n)
    (hw : IsWheel C a b c t)
    (liftBad : ∀ r : Word n, t ⊆ r →
      (∀ F, Maximal (· ∈ C) F → t ⊆ F → r ⊆ F) →
      ¬ IsWheel C a b c r → ¬ IsWheel C a b c t)
    (few : (∀ F G, Maximal (· ∈ C) F → Maximal (· ∈ C) G → t ⊆ F → t ⊆ G → F = G) →
      ¬ IsWheel C a b c t) :
    ∃ r, IsWheel C a b c r ∧ IsMaxIntersectionFace C r := by
  classical
  let S := Finset.univ.filter (fun F : Word n => Maximal (· ∈ C) F ∧ t ⊆ F)
  have mem (F : Word n) : F ∈ S ↔ Maximal (· ∈ C) F ∧ t ⊆ F := by simp [S]
  have ht : t ⊆ S.inf id := Finset.le_inf fun F hF => ((mem F).mp hF).2
  refine ⟨S.inf id, Classical.byContradiction fun h => liftBad _ ht
    (fun F hf hs => Finset.inf_le (f := id) ((mem F).mpr ⟨hf,hs⟩)) h hw,
    S, ?_, fun F hf => ((mem F).mp hf).1, rfl⟩
  by_contra! h
  refine few ?_ hw
  intro F G hf hg tf tg
  exact Finset.card_le_one.mp (by omega : S.card ≤ 1) F ((mem F).mpr ⟨hf,tf⟩)
    G ((mem G).mpr ⟨hg,tg⟩)

variable {C : Finset (Word n)} {a b c t : Word n}

def locus (D : Set E) (L : E → Word n) (s : Word n) : Set E :=
  {x | x ∈ D ∧ s ⊆ L x}

def Hit (A B G : Set E) : Prop :=
  ∃ x ∈ A, ∃ y ∈ G, (segment ℝ x y ∩ B).Nonempty

/-- An open convex domain with no ordered segment witness. It may be empty. -/
structure Bad (C : Finset (Word n)) (a b c t : Word n) (D : Set E) (L : E → Word n) : Prop where
  op : IsOpen D
  cv : Convex ℝ D
  valid : ∀ x ∈ D, L x ∈ C
  above : ∀ x ∈ D, t ⊆ L x
  active : ∀ s, IsOpen (locus D L s)
  spoke : ∀ s, s = a ∨ s = b ∨ s = c → Convex ℝ (locus D L s)
  miss : ¬ Hit (locus D L a) (locus D L b) (locus D L c)

def Occurs (D : Set E) (L : E → Word n) (w : Word n) : Prop :=
  ∃ x ∈ D, L x = w

/-- Insert a subword of an observed facet above the seam of an open cone. -/
lemma extendBad {D : Set E} {L : E → Word n} (H : Bad C a b c t D L)
    {F w : Word n} (hp : Occurs D L F)
    (hw : w ∈ C) (ht : t ⊆ w) (hs : w ⊆ F) :
    ∃ (D' : Set (E × ℝ)) (M : E × ℝ → Word n),
      Bad C a b c t D' M ∧ Occurs D' M w ∧ ∀ v, Occurs D L v → Occurs D' M v := by
  classical
  obtain ⟨p, pd, lp⟩ := hp
  obtain ⟨r, hr, ball⟩ := Metric.isOpen_iff.mp (H.active F) p ⟨pd, lp.ge⟩
  let K := coneDomain D p r
  let M := fun z : E × ℝ => if z.2 < 0 then L z.1 else w
  have down (s : Word n) (z : E × ℝ) (hz : z ∈ locus K M s) : z.1 ∈ locus D L s := by
    refine ⟨hz.1.1, ?_⟩
    have h := hz.2
    by_cases neg : z.2 < 0
    · simpa [M, neg] using h
    have hball : z.1 ∈ Metric.ball p r := by
      rw [Metric.mem_ball, dist_eq_norm]
      linarith [hz.1.2]
    exact Finset.Subset.trans (by simpa [M, neg] using h : s ⊆ w) (Finset.Subset.trans hs (ball hball).2)
  have form (s : Word n) : locus K M s =
      K ∩ (locus D L s ×ˢ (if s ⊆ w then Set.univ else Set.Iio (0 : ℝ))) := by
    ext z
    constructor
    · intro hz
      refine ⟨hz.1, down s z hz, ?_⟩
      split
      · trivial
      · by_contra h
        have hn : ¬ z.2 < 0 := h
        exact ‹¬ s ⊆ w› (by simpa [M, hn] using hz.2)
    · rintro ⟨hk, hd, hy⟩
      refine ⟨hk, ?_⟩
      dsimp [M]
      split
      · exact hd.2
      · rename_i hn
        by_contra hnw
        rw [if_neg hnw] at hy
        exact hn hy
  refine ⟨K, M, ?_, ⟨(p, 0), ⟨pd, by simpa using hr⟩, by simp [M]⟩, ?_⟩
  · refine ⟨coneOpen H.op p r, coneConvex H.cv p r, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      dsimp [M]
      split
      · exact H.valid _ hz.1
      · exact hw
    · intro z hz
      dsimp [M]
      split
      · exact H.above _ hz.1
      · exact ht
    · intro s
      rw [form]
      exact (coneOpen H.op p r).inter ((H.active s).prod (by split; exact isOpen_univ; exact isOpen_Iio))
    · intro s h
      rw [form]
      refine (coneConvex H.cv p r).inter ((H.spoke s h).prod ?_)
      split
      · exact convex_univ
      · exact convex_Iio _
    · rintro ⟨x, hx, y, hy, z, hz, hb⟩
      exact H.miss ⟨_, down _ _ hx, _, down _ _ hy, _, segmentDown hz, down _ _ hb⟩
  · rintro v ⟨x, hx, hv⟩
    have hn : -‖x - p‖ - 1 < 0 := by linarith [norm_nonneg (x - p)]
    refine ⟨(x, -‖x - p‖ - 1), ⟨hx, ?_⟩, by simp [M, hn, hv]⟩
    change ‖x - p‖ + (-‖x - p‖ - 1) < r
    linarith

/-- Disjoint positive intervals for the requested labels, with empty label elsewhere. -/
lemma intervalLabels (P : Set (Word n)) :
    ∃ L : ℝ → Word n, (∀ x, L x ∈ P ∨ L x = ∅) ∧
      (∀ x, x ≤ 0 → L x = ∅) ∧ (∀ w ∈ P, ∃ x > 0, L x = w) ∧
      ∀ i, IsOpen {x | i ∈ L x} := by
  classical
  let k := fun w : Word n => (Fintype.equivFin (Word n) w).val
  let I := fun w => Set.Ioo (k w : ℝ) ((k w : ℝ) + 1)
  have uniq {x : ℝ} {u v : Word n} (hu : x ∈ I u) (hv : x ∈ I v) : u = v := by
    apply (Fintype.equivFin (Word n)).injective
    apply Fin.ext
    change k u = k v
    have hx : 0 ≤ x := (Nat.cast_nonneg _).trans hu.1.le
    exact ((Nat.floor_eq_iff hx).mpr ⟨hu.1.le, hu.2⟩).symm.trans
      ((Nat.floor_eq_iff hx).mpr ⟨hv.1.le, hv.2⟩)
  let L := fun x : ℝ => if h : ∃ w ∈ P, x ∈ I w then h.choose else ∅
  have eq {w : Word n} (hw : w ∈ P) {x} (hx : x ∈ I w) : L x = w := by
    have h : ∃ v ∈ P, x ∈ I v := ⟨w, hw, hx⟩
    unfold L
    rw [dif_pos h]
    exact uniq h.choose_spec.2 hx
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro x
    unfold L
    split
    · rename_i h
      exact Or.inl h.choose_spec.1
    · exact Or.inr rfl
  · intro x hx
    unfold L
    apply dif_neg
    rintro ⟨w, _, hw⟩
    exact (not_lt.mpr hx) (lt_of_le_of_lt (Nat.cast_nonneg _) hw.1)
  · intro w hw
    refine ⟨(k w : ℝ) + 1 / 2, by positivity, eq hw ?_⟩
    exact ⟨by linarith, by linarith⟩
  · intro i
    rw [show {x | i ∈ L x} = ⋃ w ∈ P, ⋃ (_ : i ∈ w), I w from ?_]
    · exact isOpen_iUnion fun w => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_Ioo
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hi
      unfold L at hi
      split at hi
      · rename_i h
        exact ⟨_, h.choose_spec.1, hi, h.choose_spec.2⟩
      · simp at hi
    · rintro ⟨w, hw, hi, hx⟩
      rwa [eq hw hx]

/-- Pull an open labelling back along a continuous linear equivalence. -/
lemma transport [FiniteDimensional ℝ E] (L : E → Word n)
    (op : ∀ i, IsOpen {x | i ∈ L x})
    (valid : ∀ x, L x ∈ C) (onto : ∀ w ∈ C, ∃ x, L x = w) :
    ∃ (d : ℕ) (U : Fin n → Set (EuclideanSpace ℝ (Fin d)))
      (e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] E),
      Realizes C U ∧ ∀ s x, x ∈ region U s ↔ s ⊆ L (e x) := by
  let d := Module.finrank ℝ E
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  let U := fun i : Fin n => {x | i ∈ L (e x)}
  refine ⟨d, U, e, ⟨fun i => (op i).preimage e.continuous, ?_⟩, fun s x => mem_region U s x⟩
  intro w
  constructor
  · intro hw
    obtain ⟨x, rfl⟩ := onto w hw
    refine ⟨e.symm x, ?_⟩
    simp [U]
  · rintro ⟨x, hx⟩
    have he : L (e x) = w := Finset.ext hx
    exact he ▸ valid (e x)

lemma wheelFacts (h0 : ∅ ∈ C) (hw : IsWheel C a b c t) :
    t ≠ ∅ ∧ ∀ F ∈ C, a ⊆ F → b ⊆ F → c ⊆ F → t ⊆ F → False := by
  obtain ⟨L, hv, _, ho, op⟩ := intervalLabels (C : Set (Word n))
  obtain ⟨d, U, e, hu, mem⟩ := transport L op
    (fun x => (hv x).elim id (fun h => by rw [h]; exact h0))
    (fun w h => (ho w h).imp fun _ hx => hx.2)
  obtain ⟨⟨_, _, _, x, hx⟩, no, _⟩ := hw d U hu
  have ban (z) : z ∉ region U a ∩ region U b ∩ region U c ∩ region U t :=
    Set.eq_empty_iff_forall_notMem.mp no z
  constructor
  · rintro rfl
    exact ban x ⟨hx, (mem _ _).mpr (Finset.empty_subset _)⟩
  · intro F hF ha hb hc ht
    obtain ⟨y, _, rfl⟩ := ho F hF
    obtain ⟨z, rfl⟩ := e.surjective y
    exact ban z ⟨⟨⟨(mem _ _).mpr ha, (mem _ _).mpr hb⟩, (mem _ _).mpr hc⟩,
      (mem _ _).mpr ht⟩

/-- Use negative heights for the domain and positive heights for the other words. -/
lemma glue {D : Set E} {L : E → Word n} (H : Bad C a b c t D L)
    (h0 : ∅ ∈ C) (ht : t ≠ ∅) (all : ∀ w ∈ C, t ⊆ w → Occurs D L w) :
    ∃ M : E × ℝ → Word n, (∀ i, IsOpen {z | i ∈ M z}) ∧
      (∀ z, M z ∈ C) ∧ (∀ w ∈ C, ∃ z, M z = w) ∧
      (∀ z, t ⊆ M z ↔ z ∈ D ×ˢ Set.Iio (0 : ℝ)) ∧
      ∀ s z, s ⊆ M z ∧ t ⊆ M z ↔ z ∈ locus D L s ×ˢ Set.Iio (0 : ℝ) := by
  classical
  obtain ⟨P, hv, hz, ho, op⟩ := intervalLabels {w | w ∈ C ∧ ¬ t ⊆ w}
  let K := D ×ˢ Set.Iio (0 : ℝ)
  let M := fun z : E × ℝ => if z ∈ K then L z.1 else P z.2
  have rim (z : E × ℝ) : t ⊆ M z ↔ z ∈ K := by
    by_cases h : z ∈ K
    · rw [show M z = L z.1 from if_pos h]
      exact iff_of_true (H.above _ h.1) h
    rw [show M z = P z.2 from if_neg h]
    refine iff_of_false ?_ h
    rcases hv z.2 with hw | he
    · exact hw.2
    · rw [he, Finset.subset_empty]
      exact ht
  refine ⟨M, ?_, ?_, ?_, rim, ?_⟩
  · intro i
    have eq : {z | i ∈ M z} =
        (locus D L {i} ×ˢ Set.Iio (0 : ℝ)) ∪ Prod.snd ⁻¹' {y | i ∈ P y} := by
      ext z
      change i ∈ M z ↔ (z.1 ∈ D ∧ ({i} : Word n) ⊆ L z.1) ∧ z.2 < 0 ∨ i ∈ P z.2
      by_cases h : z ∈ K
      · rw [show M z = L z.1 from if_pos h, hz _ (le_of_lt h.2)]
        simp [h.1, show z.2 < 0 from h.2]
      rw [show M z = P z.2 from if_neg h]
      exact ⟨Or.inr, fun g => g.elim (fun u => (h ⟨u.1.1,u.2⟩).elim) id⟩
    rw [eq]
    exact ((H.active _).prod isOpen_Iio).union ((op i).preimage continuous_snd)
  · intro z
    by_cases h : z ∈ K
    · rw [show M z = L z.1 from if_pos h]
      exact H.valid _ h.1
    rw [show M z = P z.2 from if_neg h]
    rcases hv z.2 with hw | he
    · exact hw.1
    · rwa [he]
  · intro w hw
    by_cases h : t ⊆ w
    · obtain ⟨x, hx, he⟩ := all w hw h
      have hk : (x, (-1 : ℝ)) ∈ K := ⟨hx, by change (-1 : ℝ) < 0; norm_num⟩
      exact ⟨_, (if_pos hk : M (x, -1) = L x).trans he⟩
    obtain ⟨y, hy, he⟩ := ho w ⟨hw,h⟩
    have hk : ((0 : E), y) ∉ K := fun z => (not_lt.mpr hy.le) z.2
    exact ⟨_, (if_neg hk : M (0, y) = P y).trans he⟩
  · intro s z
    rw [rim]
    constructor
    · rintro ⟨hs, hk⟩
      rw [show M z = L z.1 from if_pos hk] at hs
      exact ⟨⟨hk.1, hs⟩, hk.2⟩
    · rintro ⟨⟨hd, hs⟩, hn⟩
      have hk : z ∈ K := ⟨hd, hn⟩
      rw [show M z = L z.1 from if_pos hk]
      exact ⟨hs, hk⟩

lemma completeBad [FiniteDimensional ℝ E] {D : Set E} {L : E → Word n}
    (H : Bad C a b c t D L) (h0 : ∅ ∈ C) (hw : IsWheel C a b c t)
    (all : ∀ w ∈ C, t ⊆ w → Occurs D L w) : False := by
  obtain ⟨M, op, hv, ho, rim, form⟩ := glue H h0 (wheelFacts h0 hw).1 all
  obtain ⟨d, U, e, hu, mem⟩ := transport M op hv ho
  have rt : region U t = e ⁻¹' (D ×ˢ Set.Iio (0 : ℝ)) :=
    Set.ext fun x => (mem t x).trans (rim _)
  have rs (s) : region U s ∩ region U t = e ⁻¹' (locus D L s ×ˢ Set.Iio (0 : ℝ)) :=
    Set.ext fun x => (and_congr (mem s x) (mem t x)).trans (form _ _)
  have ht : Convex ℝ (region U t) := by
    rw [rt]
    exact (H.cv.prod (convex_Iio _)).linear_preimage e.toLinearEquiv.toLinearMap
  have hs (s) (h : s = a ∨ s = b ∨ s = c) : Convex ℝ (region U s ∩ region U t) := by
    rw [rs]
    exact ((H.spoke _ h).prod (convex_Iio _)).linear_preimage e.toLinearEquiv.toLinearMap
  obtain ⟨x, hx, y, hy, z, hz, hb⟩ := (hw d U hu).2.2
    ⟨ht, hs a (.inl rfl), hs b (.inr (.inl rfl)), hs c (.inr (.inr rfl))⟩
  rw [rs] at hx hy hb
  refine H.miss ⟨(e x).1, hx.1, (e y).1, hy.1, (e z).1, segmentDown ?_, hb.1⟩
  obtain ⟨u, v, hu', hv', eq, rfl⟩ := hz
  exact ⟨u, v, hu', hv', eq, by simp⟩

/-- Add the words in S one at a time. The ambient space changes at each step. -/
lemma fillBad (h0 : ∅ ∈ C) (hw : IsWheel C a b c t)
    (S : Finset (Word n)) (good : ∀ w ∈ S, w ∈ C ∧ t ⊆ w)
    [FiniteDimensional ℝ E] {D : Set E} {L : E → Word n}
    (H : Bad C a b c t D L)
    (facets : ∀ F, Maximal (· ∈ C) F → t ⊆ F → Occurs D L F)
    (rest : ∀ w ∈ C, t ⊆ w → w ∉ S → Occurs D L w) : False := by
  classical
  induction S using Finset.induction_on generalizing E with
  | empty =>
    exact completeBad H h0 hw (fun w hc ht => rest w hc ht (Finset.notMem_empty _))
  | @insert w S _ ih =>
    obtain ⟨hc, ht⟩ := good w (Finset.mem_insert_self _ _)
    obtain ⟨F, hs, hf⟩ := C.exists_le_maximal hc
    obtain ⟨K, M, H', new, keep⟩ := extendBad H
      (facets F hf (Finset.Subset.trans ht hs)) hc ht hs
    refine ih (fun v hv => good v (Finset.mem_insert_of_mem hv)) H'
      (fun G hg tg => keep _ (facets G hg tg)) ?_
    intro v hv tv nv
    by_cases he : v = w
    · rwa [he]
    exact keep v (rest v hv tv (by simp [he, nv]))

lemma impossible [FiniteDimensional ℝ E] {D : Set E} {L : E → Word n}
    (H : Bad C a b c t D L) (h0 : ∅ ∈ C) (hw : IsWheel C a b c t)
    (facets : ∀ F, Maximal (· ∈ C) F → t ⊆ F → Occurs D L F) : False := by
  classical
  let S := Finset.univ.filter (fun w : Word n => w ∈ C ∧ t ⊆ w)
  apply fillBad h0 hw S (fun _ h => (Finset.mem_filter.mp h).2) H facets
  exact fun w hc ht hn => (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, ht⟩)).elim

/-- With at most one facet above t, a constant or empty domain suffices. -/
lemma manyFacets (h0 : ∅ ∈ C) (hw : IsWheel C a b c t)
    (few : ∀ F G, Maximal (· ∈ C) F → Maximal (· ∈ C) G → t ⊆ F → t ⊆ G → F = G) : False := by
  classical
  have choice : ∃ F, ∀ G, Maximal (· ∈ C) G → t ⊆ G → F = G := by
    by_cases h : ∃ F, Maximal (· ∈ C) F ∧ t ⊆ F
    · obtain ⟨F, hf, ht⟩ := h
      exact ⟨F, fun G hg tg => few F G hf hg ht tg⟩
    exact ⟨∅, fun G hg tg => (h ⟨G, hg, tg⟩).elim⟩
  obtain ⟨F, he⟩ := choice
  let D : Set ℝ := { _x | F ∈ C ∧ t ⊆ F }
  let L : ℝ → Word n := fun _ => F
  have op (p : Prop) : IsOpen { _x : ℝ | p } := by
    by_cases h : p <;> simp [h]
  have cv (p : Prop) : Convex ℝ { _x : ℝ | p } := by
    intro x hx _ _ _ _ _ _ _
    exact hx
  have H : Bad C a b c t D L := by
    refine ⟨op _, cv _, fun _ h => h.1, fun _ h => h.2, fun s => op ((F ∈ C ∧ t ⊆ F) ∧ s ⊆ F),
      fun s _ => cv ((F ∈ C ∧ t ⊆ F) ∧ s ⊆ F), ?_⟩
    rintro ⟨x, hx, y, hy, z, _, hz⟩
    exact (wheelFacts h0 hw).2 F hx.1.1 hx.2 hz.2 hy.2 hx.1.2
  apply impossible H h0 hw
  intro G hg tg
  have eq := he G hg tg
  subst G
  exact ⟨0, ⟨hg.1, tg⟩, rfl⟩

/-- A failure on the enlarged rim would give a bad domain containing every required facet. -/
lemma enlarge (h0 : ∅ ∈ C) (hw : IsWheel C a b c t)
    (r : Word n) (tr : t ⊆ r) (covers : ∀ F, Maximal (· ∈ C) F → t ⊆ F → r ⊆ F) :
    IsWheel C a b c r := by
  classical
  intro d U hu
  have wheel := hw d U hu
  refine ⟨wheel.1, ?_, ?_⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, hr⟩
    exact Set.eq_empty_iff_forall_notMem.mp wheel.2.1 x
      ⟨hx, (mem_region U t x).mpr fun i hi => (mem_region U r x).mp hr i (tr hi)⟩
  rintro ⟨cr, ca, cb, cc⟩
  by_contra miss
  let D := region U r
  let L := fun x => Finset.univ.filter (fun i : Fin n => x ∈ U i)
  have mem (x) (i) : i ∈ L x ↔ x ∈ U i := by simp [L]
  have reg (s : Word n) (x) : s ⊆ L x ↔ x ∈ region U s := by
    rw [mem_region]
    exact ⟨fun h i hi => (mem x i).mp (h hi), fun h i hi => (mem x i).mpr (h i hi)⟩
  have form (s) : locus D L s = region U s ∩ region U r :=
    Set.ext fun x => (and_congr Iff.rfl (reg s x)).trans and_comm
  have op (s) : IsOpen (region U s) := by
    exact isOpen_biInter_finset fun i _ => hu.1 i
  have H : Bad C a b c t D L := by
    refine ⟨op r, cr, ?_, ?_, ?_, ?_, ?_⟩
    · intro x _
      exact (hu.2 _).mpr ⟨x, fun i => (mem x i).symm⟩
    · intro x hx
      exact Finset.Subset.trans tr ((reg r x).mpr hx)
    · intro s
      rw [form]
      exact (op s).inter (op r)
    · intro s hs
      rw [form]
      rcases hs with rfl | rfl | rfl
      · exact ca
      · exact cb
      · exact cc
    · rw [form, form, form]
      exact miss
  apply impossible H h0 hw
  intro F hf tf
  obtain ⟨x, hx⟩ := (hu.2 F).mp hf.1
  exact ⟨x, (mem_region U r x).mpr fun i hi => (hx i).mpr (covers F hf tf hi),
    Finset.ext fun i => (mem x i).trans (hx i)⟩

end WheelBubblesAdapted

open WheelBubblesAdapted

theorem OMA.solution : type_of% @OMA.S_neural_code_wheel_bubbles_up.main := by
  intro n C h0 h
  obtain ⟨a, b, c, t, hw⟩ := h
  refine ⟨a, b, c, reduction C a b c t hw ?_ ?_⟩
  · exact fun r ht hf no _ => no (enlarge h0 hw r ht hf)
  · exact fun few _ => manyFacets h0 hw few
