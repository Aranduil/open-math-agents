import OMAStatements.S_mo_488583
import Mathlib

open OMA.S_mo_488583
open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal BigOperators Topology Pointwise

namespace OMA
namespace Clique488583

private def Earlier {M : Type*} [Dist M] {n : ℕ} (x : Fin n → M)
    (i l j : Fin n) : Prop :=
  dist (x i) (x l) < dist (x i) (x j) ∨
    (dist (x i) (x l) = dist (x i) (x j) ∧ l < j)

private lemma earlier_trans {M : Type*} [Dist M] {n : ℕ} (x : Fin n → M)
    {i a b c : Fin n} (hab : Earlier x i a b) (hbc : Earlier x i b c) :
    Earlier x i a c := by
  rcases hab with h | ⟨h, hi⟩ <;> rcases hbc with h' | ⟨h', hi'⟩
  · exact Or.inl (h.trans h')
  · exact Or.inl (h.trans_le h'.le)
  · exact Or.inl (h.le.trans_lt h')
  · exact Or.inr ⟨h.trans h', hi.trans hi'⟩

private noncomputable def predecessors {M : Type*} [Dist M] {n : ℕ}
    (x : Fin n → M) (i j : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun l =>
    l ≠ i ∧ (dist (x i) (x l) < dist (x i) (x j) ∨
      (dist (x i) (x l) = dist (x i) (x j) ∧ l < j))

private lemma mem_predecessors {M : Type*} [Dist M] {n : ℕ}
    (x : Fin n → M) (i j l : Fin n) :
    l ∈ predecessors x i j ↔ l ≠ i ∧ Earlier x i l j := by
  classical
  simp [predecessors, Earlier]

private lemma chooses_iff {M : Type*} [Dist M] {n : ℕ}
    (x : Fin n → M) (k : ℕ) (i j : Fin n) :
    chooses x k i j ↔ i ≠ j ∧ (predecessors x i j).card < k := Iff.rfl

private lemma predecessor_card_lt {M : Type*} [Dist M] {n : ℕ}
    (x : Fin n → M) {i l j : Fin n} (hl : l ∈ predecessors x i j) :
    (predecessors x i l).card < (predecessors x i j).card := by
  have hh := (mem_predecessors x i j l).mp hl
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro a ha
    have hh' := (mem_predecessors x i l a).mp ha
    exact (mem_predecessors x i j a).mpr ⟨hh'.1, earlier_trans x hh'.2 hh.2⟩
  · intro h
    have : l ∈ predecessors x i l := h ▸ hl
    simp [mem_predecessors, Earlier] at this

private theorem characterize (M : Type*) [Dist M] (n k : ℕ) (x : Fin n → M) :
    HasCliqueComponent x k ↔
      ∃ S : Finset (Fin n), S.card = k + 1 ∧
        (∀ i ∈ S, ∀ j, chooses x k i j ↔ j ∈ S ∧ i ≠ j) ∧
        ∀ j ∉ S, ∀ i ∈ S, ¬ chooses x k j i := by
  classical
  constructor
  · rintro ⟨S, hcard, _, hsep⟩
    refine ⟨S, hcard, ?_, fun j hj i hi hc => hsep i hi j hj (Or.inr hc)⟩
    intro i hi
    have hout : ∀ l, chooses x k i l → l ∈ S := by
      intro l hl
      by_contra hn
      exact hsep i hi l hn (Or.inl hl)
    intro j
    refine ⟨fun h => ⟨hout _ h, (chooses_iff x k i j).mp h |>.1⟩, ?_⟩
    rintro ⟨hj, hij⟩
    by_contra hn
    have hjk : k ≤ (predecessors x i j).card :=
      Nat.le_of_not_gt (fun h => hn ((chooses_iff x k i j).mpr ⟨hij, h⟩))
    let bad := Finset.univ.filter (fun l => l ≠ i ∧ k ≤ (predecessors x i l).card)
    have hbad : bad.Nonempty := ⟨j, by simp [bad, hij.symm, hjk]⟩
    obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image bad
      (fun l => (predecessors x i l).card) hbad
    have hbk : k ≤ (predecessors x i b).card := by simpa [bad] using (Finset.mem_filter.mp hb).2.2
    have hsubset : predecessors x i b ⊆ (S.erase i).erase j := by
      intro l hl
      have hli := ((mem_predecessors x i b l).mp hl).1
      have hlt : (predecessors x i l).card < k := by
        by_contra! h
        have hmem : l ∈ bad := by simp [bad, hli, h]
        exact (not_lt_of_ge (hmin l hmem)) (predecessor_card_lt x hl)
      have hc := (chooses_iff x k i l).mpr ⟨hli.symm, hlt⟩
      exact Finset.mem_erase.mpr ⟨fun h => hn (h ▸ hc),
        Finset.mem_erase.mpr ⟨hli, hout l hc⟩⟩
    have hpos := Finset.card_pos.mpr (show (S.erase i).Nonempty from
      ⟨j, Finset.mem_erase.mpr ⟨hij.symm, hj⟩⟩)
    rw [Finset.card_erase_of_mem hi, hcard] at hpos
    have hcard' := Finset.card_le_card hsubset
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hj⟩),
      Finset.card_erase_of_mem hi, hcard] at hcard'
    omega
  · rintro ⟨S, hcard, hin, hout⟩
    exact ⟨S, hcard, fun i hi j hj hij => Or.inl ((hin i hi j).mpr ⟨hj, hij⟩),
      fun i hi j hj h => h.elim (fun h => hj ((hin i hi j).mp h).1) (hout j hj i hi)⟩

private lemma clique_of_guards {n k : ℕ} (x : Fin n → ℝ)
    (S L R : Finset (Fin n)) (hS : S.card = k + 1)
    (hL : L.card = k + 1) (hR : R.card = k + 1)
    (hout : ∀ i ∈ S, ∀ j ∉ S, ∀ l ∈ S, dist (x i) (x l) < dist (x i) (x j))
    (hin : ∀ j ∉ S, ∃ T ∈ ({L, R} : Finset (Finset (Fin n))),
      ∀ i ∈ S, ∀ l ∈ T, dist (x j) (x l) < dist (x j) (x i)) :
    HasCliqueComponent x k := by
  classical
  refine ⟨S, hS, ?_, ?_⟩
  · intro i hi j hj hij
    left
    apply (chooses_iff x k i j).mpr
    refine ⟨hij, ?_⟩
    have hsub : predecessors x i j ⊆ (S.erase i).erase j := by
      intro l hl
      obtain ⟨hli, he⟩ := (mem_predecessors x i j l).mp hl
      have hle : dist (x i) (x l) ≤ dist (x i) (x j) := by
        rcases he with h | ⟨h, _⟩
        · exact h.le
        · exact h.le
      have hlS : l ∈ S := by
        by_contra hn
        exact (not_lt_of_ge hle) (hout i hi l hn j hj)
      have hlj : l ≠ j := by
        rintro rfl
        simp [Earlier] at he
      exact Finset.mem_erase.mpr ⟨hlj, Finset.mem_erase.mpr ⟨hli, hlS⟩⟩
    have h := Finset.card_le_card hsub
    have hpos := Finset.card_pos.mpr (show (S.erase i).Nonempty from
      ⟨j, Finset.mem_erase.mpr ⟨hij.symm, hj⟩⟩)
    rw [Finset.card_erase_of_mem hi, hS] at hpos
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hj⟩),
      Finset.card_erase_of_mem hi, hS] at h
    omega
  · intro i hi j hj hadj
    rcases hadj with h | h
    · have hsub : S.erase i ⊆ predecessors x i j := by
        intro l hl
        obtain ⟨hli, hl⟩ := Finset.mem_erase.mp hl
        exact (mem_predecessors x i j l).mpr ⟨hli, Or.inl (hout i hi j hj l hl)⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hi, hS] at hc
      have hh := ((chooses_iff x k i j).mp h).2
      omega
    · obtain ⟨T, hT, hdist⟩ := hin j hj
      have hTc : T.card = k + 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hT
        rcases hT with rfl | rfl <;> assumption
      have hsub : T.erase j ⊆ predecessors x j i := by
        intro l hl
        obtain ⟨hlj, hl⟩ := Finset.mem_erase.mp hl
        exact (mem_predecessors x j i l).mpr ⟨hlj, Or.inl (hdist i hi l hl)⟩
      have hc := Finset.card_le_card hsub
      have hh := ((chooses_iff x k j i).mp h).2
      by_cases hjT : j ∈ T
      · rw [Finset.card_erase_of_mem hjT, hTc] at hc
        omega
      · rw [Finset.erase_eq_of_notMem hjT, hTc] at hc
        omega

private lemma ordered_clique {n k : ℕ} {x : Fin n → ℝ}
    (e : Equiv.Perm (Fin n)) (hx : Monotone (x ∘ e))
    (a b c d f g : Fin n)
    (hab : (b : ℕ) = a + k) (hbc : (c : ℕ) = b + 1)
    (hcd : (d : ℕ) = c + k) (hdf : (f : ℕ) = d + 1)
    (hfg : (g : ℕ) = f + k)
    (hL : x (e b) - x (e a) < x (e c) - x (e b))
    (hML : x (e d) - x (e c) < x (e c) - x (e b))
    (hMR : x (e d) - x (e c) < x (e f) - x (e d))
    (hR : x (e g) - x (e f) < x (e f) - x (e d)) :
    HasCliqueComponent x k := by
  change ∀ ⦃i j : Fin n⦄, i ≤ j → x (e i) ≤ x (e j) at hx
  let S := (Finset.Icc c d).map e.toEmbedding
  let L := (Finset.Icc a b).map e.toEmbedding
  let R := (Finset.Icc f g).map e.toEmbedding
  have hcS : S.card = k + 1 := by simp [S, hcd]; omega
  have hcL : L.card = k + 1 := by simp [L, hab]; omega
  have hcR : R.card = k + 1 := by simp [R, hfg]; omega
  have hmem (u v j : Fin n) :
      e j ∈ (Finset.Icc u v).map e.toEmbedding ↔ u ≤ j ∧ j ≤ v := by
    simp
  have hab' : a ≤ b := by change (a : ℕ) ≤ b; omega
  have hfg' : f ≤ g := by change (f : ℕ) ≤ g; omega
  apply clique_of_guards x S L R hcS hcL hcR
  · intro i hi j hj l hl
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    obtain ⟨l, rfl⟩ := e.surjective l
    obtain ⟨hic, hid⟩ := (hmem c d i).mp hi
    obtain ⟨hlc, hld⟩ := (hmem c d l).mp hl
    have hle : dist (x (e i)) (x (e l)) ≤ x (e d) - x (e c) := by
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [hx hic, hx hld], by linarith [hx hid, hx hlc]⟩
    have hj' : ¬ (c ≤ j ∧ j ≤ d) := fun h => hj ((hmem c d j).mpr h)
    rcases lt_or_ge j c with hjc | hjc
    · have hjb : j ≤ b := by change (j : ℕ) ≤ b; change (j : ℕ) < c at hjc; omega
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hx (hjc.le.trans hic)))]
      rw [Real.dist_eq] at hle
      linarith [hx hjb, hx hic]
    · have hdj : d < j := lt_of_not_ge (fun h => hj' ⟨hjc, h⟩)
      have hfj : f ≤ j := by change (f : ℕ) ≤ j; exact hdf.symm ▸ hdj
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hx (hid.trans hdj.le)))]
      rw [Real.dist_eq] at hle
      linarith [hx hfj, hx hid]
  · intro j hj
    obtain ⟨j, rfl⟩ := e.surjective j
    have hj' : ¬ (c ≤ j ∧ j ≤ d) := fun h => hj ((hmem c d j).mpr h)
    rcases lt_or_ge j c with hjc | hjc
    · have hjb : j ≤ b := by change (j : ℕ) ≤ b; change (j : ℕ) < c at hjc; omega
      refine ⟨L, by simp, ?_⟩
      intro i hi l hl
      obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨l, rfl⟩ := e.surjective l
      obtain ⟨hic, _⟩ := (hmem c d i).mp hi
      obtain ⟨hla, hlb⟩ := (hmem a b l).mp hl
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hx (hjc.le.trans hic))), abs_lt]
      constructor <;> linarith [hx hjb, hx hlb, hx hic, hx hla, hx hab']
    · have hdj : d < j := lt_of_not_ge (fun h => hj' ⟨hjc, h⟩)
      have hfj : f ≤ j := by change (f : ℕ) ≤ j; exact hdf.symm ▸ hdj
      refine ⟨R, by simp, ?_⟩
      intro i hi l hl
      obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨l, rfl⟩ := e.surjective l
      obtain ⟨_, hid⟩ := (hmem c d i).mp hi
      obtain ⟨hlf, hlg⟩ := (hmem f g l).mp hl
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hx (hid.trans hdj.le))), abs_lt]
      constructor <;> linarith [hx hfj, hx hlf, hx hid, hx hlg, hx hfg']

private def cumulative {n : ℕ} (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.Iic i, y j

private lemma cumulative_sub {n : ℕ} (y : Fin n → ℝ) {a b : Fin n} (hab : a ≤ b) :
    cumulative y b - cumulative y a = ∑ j ∈ Finset.Ioc a b, y j := by
  have hsub : Finset.Iic a ⊆ Finset.Iic b := fun i hi =>
    Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hi).trans hab)
  have heq : Finset.Iic b \ Finset.Iic a = Finset.Ioc a b := by
    ext i
    simp [not_le, and_comm]
  have h := Finset.sum_sdiff (f := y) hsub
  rw [heq] at h
  unfold cumulative
  linarith

private lemma cumulative_step {n : ℕ} (y : Fin n → ℝ) {a b : Fin n}
    (hab : (b : ℕ) = a + 1) : cumulative y b - cumulative y a = y b := by
  have hle : a ≤ b := by change (a : ℕ) ≤ b; omega
  rw [cumulative_sub y hle]
  have h : Finset.Ioc a b = {b} := by
    ext i
    simp only [Finset.mem_Ioc, Finset.mem_singleton]
    change ((a : ℕ) < i ∧ (i : ℕ) ≤ b) ↔ i = b
    rw [Fin.ext_iff]
    omega
  rw [h, Finset.sum_singleton]

private lemma cumulative_strictMono {n : ℕ} (y : Fin n → ℝ) (hy : ∀ i, 0 < y i) :
    StrictMono (cumulative y) := by
  intro i j hij
  have hs : (Finset.Ioc i j).Nonempty := ⟨j, Finset.mem_Ioc.mpr ⟨hij, le_rfl⟩⟩
  have hp := Finset.sum_pos (fun l _ => hy l) hs
  rw [← cumulative_sub y hij.le] at hp
  exact sub_pos.mp hp

private def cumulativeLinear (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ where
  toFun := cumulative
  map_add' x y := by ext i; simp [cumulative, Finset.sum_add_distrib]
  map_smul' c x := by ext i; simp [cumulative, Finset.mul_sum]

private noncomputable def cumulativeEquiv (n : ℕ) : (Fin n → ℝ) ≃ₗ[ℝ] Fin n → ℝ := by
  have hi : Function.Injective (cumulativeLinear n) := by
    intro x y he
    funext i
    refine (wellFounded_lt.induction (C := fun j => x j = y j) i) (fun j ih => ?_)
    have h := congrFun he j
    change cumulative x j = cumulative y j at h
    simp only [cumulative, Finset.Iic_eq_cons_Iio, Finset.sum_cons] at h
    have hh : ∑ l ∈ Finset.Iio j, x l = ∑ l ∈ Finset.Iio j, y l :=
      Finset.sum_congr rfl fun l hl => ih l (Finset.mem_Iio.mp hl)
    linarith
  exact LinearEquiv.ofBijective _ ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

private lemma cumulativeEquiv_apply {n : ℕ} (y : Fin n → ℝ) :
    cumulativeEquiv n y = cumulative y := rfl

private noncomputable def expOne : Measure ℝ := expMeasure 1

private instance : IsProbabilityMeasure expOne := isProbabilityMeasure_expMeasure zero_lt_one

private noncomputable def gapLaw (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => expOne

private instance (n : ℕ) : IsProbabilityMeasure (gapLaw n) := by
  unfold gapLaw
  infer_instance

private noncomputable def density {n : ℕ} (y : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-∑ i, y i))

private def positive (n : ℕ) : Set (Fin n → ℝ) := {y | ∀ i, 0 < y i}

private lemma measurable_positive (n : ℕ) : MeasurableSet (positive n) := by
  simp only [positive, ofPred_forall]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ioi

private lemma expOne_density :
    expOne = (volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun x => ENNReal.ofReal (Real.exp (-x))) := by
  change volume.withDensity (exponentialPDF 1) = _
  rw [← withDensity_indicator measurableSet_Ioi]
  apply withDensity_congr_ae
  have h0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [h0] with x hx
  rcases lt_or_gt_of_ne hx with h | h
  · rw [exponentialPDF_of_neg h, indicator_of_notMem (by simpa using h.not_gt)]
  · rw [exponentialPDF_of_nonneg h.le, indicator_of_mem (show x ∈ Ioi (0 : ℝ) from h), one_mul, one_mul]

private lemma map_density {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ : Measure α) (f : β → ℝ≥0∞) :
    (μ.withDensity (f ∘ e)).map e = (μ.map e).withDensity f := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs,
    lintegral_map_equiv]
  rfl

private lemma gapLaw_density (n : ℕ) :
    gapLaw n = ((volume : Measure (Fin n → ℝ)).restrict (positive n)).withDensity density := by
  have hpos (m : ℕ) : positive m = univ.pi (fun _ => Ioi (0 : ℝ)) := by
    ext y
    simp [positive]
  simp only [hpos, volume_pi, Measure.restrict_pi_pi]
  induction n with
  | zero =>
    have hv : density (n := 0) = (1 : (Fin 0 → ℝ) → ℝ≥0∞) := by funext y; simp [density]
    rw [hv, withDensity_one]
    apply Measure.pi_eq
    intro s _
    simp [Measure.pi_pi]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
    let μ : Measure ℝ := volume.restrict (Ioi 0)
    have h₁ := measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => expOne) (Fin.last n)
    have h₂ := measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => μ) (Fin.last n)
    have hf : density (n := n + 1) =
        (fun z : ℝ × (Fin n → ℝ) => ENNReal.ofReal (Real.exp (-z.1)) * density z.2) ∘ e := by
      funext y
      change ENNReal.ofReal (Real.exp (-∑ i, y i)) =
        ENNReal.ofReal (Real.exp (-y (Fin.last n))) *
          ENNReal.ofReal (Real.exp (-∑ i, y ((Fin.last n).succAbove i)))
      rw [Fin.sum_univ_castSucc, Fin.succAbove_last, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add]
      congr 2
      ring
    have hh : Measure.map e (gapLaw (n + 1)) =
        Measure.map e ((Measure.pi (fun _ => μ)).withDensity density) := by
      change Measure.map e (Measure.pi (fun _ => expOne)) = _
      rw [hf, map_density]
      change _ = (Measure.map e (Measure.pi (fun _ => μ))).withDensity _
      rw [h₁.map_eq, h₂.map_eq]
      change expOne.prod (gapLaw n) = _
      rw [ih, expOne_density]
      exact prod_withDensity (by fun_prop) (by unfold density; fun_prop)
    have hh' := congrArg (Measure.map e.symm) hh
    rwa [Measure.map_map e.symm.measurable e.measurable,
      Measure.map_map e.symm.measurable e.measurable,
      show (e.symm ∘ e) = id by funext y; exact e.symm_apply_apply y,
      Measure.map_id, Measure.map_id] at hh'

private def slice {n : ℕ} (C : Set (Fin n → ℝ)) (r : ℝ) : Set (Fin n → ℝ) :=
  C ∩ {y | ∑ i, y i < r}

private def IsCone {n : ℕ} (C : Set (Fin n → ℝ)) : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ y, r • y ∈ C ↔ y ∈ C

private lemma positive_cone (n : ℕ) : IsCone (positive n) := by
  intro r hr y
  simp [positive, Pi.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left hr]

private lemma slice_scale {n : ℕ} {C : Set (Fin n → ℝ)} (hcone : IsCone C)
    {r : ℝ} (hr : 0 < r) : slice C r = r • slice C 1 := by
  ext y
  have hy (z : Fin n → ℝ) : ((r • z : Fin n → ℝ) ∈ slice C r) ↔ z ∈ slice C 1 := by
    simp only [slice, mem_inter_iff, mem_ofPred_eq, hcone r hr, Pi.smul_apply,
      smul_eq_mul, ← Finset.mul_sum]
    have h : r * (∑ i, z i) < r ↔ (∑ i, z i) < 1 := by
      simpa only [mul_one] using (mul_lt_mul_iff_right₀ hr (b := ∑ i, z i) (c := 1))
    rw [h]
  constructor
  · intro hm
    have h : r • (r⁻¹ • y) = y := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    exact ⟨r⁻¹ • y, (hy _).mp (show r • (r⁻¹ • y) ∈ slice C r by rw [h]; exact hm), h⟩
  · rintro ⟨z, hz, rfl⟩
    exact (hy z).mpr hz

private noncomputable def radialFactor (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((-Real.log t) ^ Module.finrank ℝ (Fin n → ℝ))

/-- The exponential density integrates over a positive cone by dilation of its unit slice. -/
private lemma cone_mass {n : ℕ} {C : Set (Fin n → ℝ)} (hC : MeasurableSet C)
    (hsub : C ⊆ positive n) (hcone : IsCone C) :
    gapLaw n C = radialFactor n * volume (slice C 1) := by
  rw [gapLaw_density, withDensity_apply _ hC, Measure.restrict_restrict hC,
    inter_eq_left.mpr hsub]
  unfold density
  rw [lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (by fun_prop)]
  have heq (t : ℝ) (ht : 0 < t) :
      (volume.restrict C) {y | t < Real.exp (-∑ i, y i)} =
        (Ioo (0 : ℝ) 1).indicator
          (fun t => ENNReal.ofReal ((-Real.log t) ^ Module.finrank ℝ (Fin n → ℝ)) *
            volume (slice C 1)) t := by
    rw [Measure.restrict_apply (measurableSet_lt measurable_const (by fun_prop))]
    have hset : {y : Fin n → ℝ | t < Real.exp (-∑ i, y i)} ∩ C =
        slice C (-Real.log t) := by
      ext y
      simp only [mem_inter_iff, mem_ofPred_eq, slice, ← Real.log_lt_iff_lt_exp ht]
      constructor <;> rintro ⟨h₁, h₂⟩
      · exact ⟨h₂, by linarith⟩
      · exact ⟨by linarith, h₁⟩
    rw [hset]
    by_cases h : t < 1
    · have hp : 0 < -Real.log t := neg_pos.mpr (Real.log_neg ht h)
      rw [indicator_of_mem (show t ∈ Ioo (0 : ℝ) 1 from ⟨ht, h⟩), slice_scale hcone hp,
        Measure.addHaar_smul_of_nonneg _ hp.le]
    · have hp : 0 ≤ Real.log t := Real.log_nonneg (le_of_not_gt h)
      have hempty : slice C (-Real.log t) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        have hsum : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ => (hsub hy.1 i).le
        exact (not_lt_of_ge (by linarith : -Real.log t ≤ ∑ i, y i)) hy.2
      rw [indicator_of_notMem (show t ∉ Ioo (0 : ℝ) 1 from fun hm => h hm.2), hempty, measure_empty]
  rw [lintegral_congr_ae (by
    filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
      with t ht using heq t ht)]
  rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (show Ioo (0 : ℝ) 1 ⊆ Ioi 0 from fun _ h => h.1)]
  rw [lintegral_mul_const _ (by fun_prop)]
  rfl

private lemma gapLaw_positive (n : ℕ) : gapLaw n (positive n) = 1 := by
  rw [gapLaw_density, withDensity_apply _ (measurable_positive n),
    Measure.restrict_restrict (measurable_positive n), inter_self]
  have h := withDensity_apply (μ := (volume : Measure (Fin n → ℝ)).restrict (positive n))
    density (s := univ) MeasurableSet.univ
  rw [Measure.restrict_univ, ← gapLaw_density, measure_univ] at h
  exact h.symm

private lemma gapLaw_cone_eq {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC : MeasurableSet C) (hsub : C ⊆ positive n) (hcone : IsCone C) :
    volume (slice C 1) = gapLaw n C * volume (slice (positive n) 1) := by
  have hp := cone_mass (measurable_positive n) (Subset.rfl) (positive_cone n)
  rw [gapLaw_positive] at hp
  have h0 : radialFactor n ≠ 0 := by
    intro h
    simp [h] at hp
  have htop : radialFactor n ≠ ∞ := by
    intro h
    by_cases hz : volume (slice (positive n) 1) = 0
    · simp [hz] at hp
    · simp [h, ENNReal.top_mul, hz] at hp
  apply (ENNReal.mul_left_inj h0 htop).mp
  rw [mul_comm (volume (slice C 1)), ← cone_mass hC hsub hcone]
  nth_rw 1 [mul_comm (gapLaw n C * _) (radialFactor n)]
  rw [← mul_assoc, mul_comm (radialFactor n) (gapLaw n C), mul_assoc, ← hp, mul_one]

private abbrev BlockIndex (n k : ℕ) := Fin (n / (3 * (k + 1)))

private def blockPoint {n k : ℕ} (t : BlockIndex n k) (r : Fin (3 * (k + 1))) : Fin n :=
  ⟨t.val * (3 * (k + 1)) + r.val, by
    have h := Nat.mul_le_mul_right (3 * (k + 1)) (Nat.succ_le_of_lt t.isLt)
    rw [Nat.succ_mul] at h
    exact (Nat.add_lt_add_left r.isLt _).trans_le (h.trans (Nat.div_mul_le_self _ _))⟩

private abbrev leftStart {n k : ℕ} (t : BlockIndex n k) := blockPoint t ⟨0, by omega⟩
private abbrev leftEnd {n k : ℕ} (t : BlockIndex n k) := blockPoint t ⟨k, by omega⟩
private abbrev midStart {n k : ℕ} (t : BlockIndex n k) := blockPoint t ⟨k + 1, by omega⟩
private abbrev midEnd {n k : ℕ} (t : BlockIndex n k) := blockPoint t ⟨2 * k + 1, by omega⟩
private abbrev rightStart {n k : ℕ} (t : BlockIndex n k) := blockPoint t ⟨2 * k + 2, by omega⟩
private abbrev rightEnd {n k : ℕ} (t : BlockIndex n k) := blockPoint t ⟨3 * k + 2, by omega⟩

private def used {n k : ℕ} (t : BlockIndex n k) : Finset (Fin n) :=
  Finset.Ioc (leftStart t) (rightEnd t)

private def wide {n k : ℕ} (t : BlockIndex n k) : Finset (Fin n) :=
  {midStart t, rightStart t}

private lemma wide_subset {n k : ℕ} (t : BlockIndex n k) : wide t ⊆ used t := by
  intro i hi
  simp only [wide, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;>
    (simp only [used, Finset.mem_Ioc, Fin.lt_def, Fin.le_def, blockPoint]; omega)

private lemma used_disjoint {n k : ℕ} {u t : BlockIndex n k} (h : u ≠ t) :
    Disjoint (used u) (used t) := by
  suffices hh : ∀ a b : BlockIndex n k, a < b → Disjoint (used a) (used b) by
    rcases lt_or_gt_of_ne h with h | h
    · exact hh _ _ h
    · exact (hh _ _ h).symm
  intro a b hab
  have hh := Nat.mul_le_mul_right (3 * (k + 1)) (Nat.succ_le_of_lt hab)
  rw [Nat.succ_mul] at hh
  apply Finset.disjoint_left.mpr
  intro i ha hb
  simp only [used, Finset.mem_Ioc, Fin.lt_def, Fin.le_def, blockPoint] at ha hb
  omega

private def blockSide {n k : ℕ} (t : BlockIndex n k) (i : Fin n) : Set ℝ :=
  if i ∈ wide t then Ioi (k : ℝ) else if i ∈ used t then Iio 1 else univ

private def box {n k : ℕ} (t : BlockIndex n k) : Set (Fin n → ℝ) :=
  univ.pi (blockSide t)

private lemma measurable_side {n k : ℕ} (t : BlockIndex n k) (i : Fin n) :
    MeasurableSet (blockSide t i) := by
  unfold blockSide
  split_ifs <;> simp [measurableSet_Ioi, measurableSet_Iio]

private lemma measurable_box {n k : ℕ} (t : BlockIndex n k) : MeasurableSet (box t) :=
  MeasurableSet.univ_pi (measurable_side t)

private lemma outside_used {n k : ℕ} {t : BlockIndex n k} {i : Fin n} (hi : i ∉ used t) :
    blockSide t i = univ := by
  have hw : i ∉ wide t := fun h => hi (wide_subset t h)
  simp [blockSide, hi, hw]

private lemma expOne_Iic {x : ℝ} (hx : 0 ≤ x) :
    expOne (Iic x) = ENNReal.ofReal (1 - Real.exp (-x)) := by
  have h := cdf_expMeasure_eq (r := 1) zero_lt_one x
  simp only [hx, if_true, one_mul] at h
  change (cdf expOne x : ℝ) = _ at h
  rw [cdf_eq_real] at h
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans (congrArg ENNReal.ofReal h)

private lemma expOne_Ioi {x : ℝ} (hx : 0 ≤ x) :
    expOne (Ioi x) = ENNReal.ofReal (Real.exp (-x)) := by
  rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ,
    expOne_Iic hx, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub]
  · ring_nf
  · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))

private lemma expOne_Iio_one :
    expOne (Iio 1) = ENNReal.ofReal (1 - Real.exp (-1)) := by
  have : NullSingletonClass expOne := ⟨fun x => by
    rw [expOne_density, withDensity_apply _ (measurableSet_singleton x)]
    simp [Measure.restrict_restrict (measurableSet_singleton x),
      Measure.restrict_eq_zero.mpr (measure_mono_null (inter_subset_left) (measure_singleton x))]⟩
  rw [measure_congr Iio_ae_eq_Iic]
  exact expOne_Iic zero_le_one

/-- A block has two long separating gaps and three groups of `k` short gaps. -/
private lemma box_mass {n k : ℕ} (t : BlockIndex n k) :
    gapLaw n (box t) = ENNReal.ofReal (blockProbability k) := by
  classical
  have hwide : (wide t).card = 2 := by
    have hne : midStart t ≠ rightStart t := by
      intro h
      have hh := congrArg Fin.val h
      simp only [blockPoint] at hh
      omega
    simp [wide, hne]
  have hused : (used t).card = 3 * k + 2 := by simp [used, blockPoint]
  have hshort : ((used t) \ wide t).card = 3 * k := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (wide_subset t), hwide, hused]
    omega
  have hprod := Finset.prod_subset (s₁ := used t) (s₂ := Finset.univ)
    (Finset.subset_univ _) (f := fun i => expOne (blockSide t i))
    (fun i _ hi => by rw [outside_used hi, measure_univ])
  rw [gapLaw, box, Measure.pi_pi, ← hprod]
  rw [← Finset.sdiff_union_of_subset (wide_subset t),
    Finset.prod_union disjoint_sdiff_self_left]
  have hs : ∏ i ∈ used t \ wide t, expOne (blockSide t i) =
      ENNReal.ofReal (1 - Real.exp (-1)) ^ (3 * k) := by
    rw [← hshort, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    obtain ⟨ht, hw⟩ := Finset.mem_sdiff.mp hi
    simp [blockSide, hw, ht, expOne_Iio_one]
  have hw : ∏ i ∈ wide t, expOne (blockSide t i) =
      ENNReal.ofReal (Real.exp (-(k : ℝ))) ^ 2 := by
    rw [← hwide, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi => by simp [blockSide, hi, expOne_Ioi]
  rw [hs, hw, ← ENNReal.ofReal_pow, ← ENNReal.ofReal_pow, ← ENNReal.ofReal_mul]
  · simp only [blockProbability, ← Real.exp_nat_mul]
    congr 2
    norm_num
  · exact pow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))) _
  · exact (Real.exp_pos _).le
  · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))

private lemma boxes_factor {n k : ℕ} (T : Finset (BlockIndex n k)) :
    gapLaw n (⋂ t ∈ T, box t) = ∏ t ∈ T, gapLaw n (box t) := by
  classical
  have hbox (U : Finset (BlockIndex n k)) :
      (⋂ t ∈ U, box t) = univ.pi (fun i => ⋂ t ∈ U, blockSide t i) := by
    ext x
    simp only [mem_iInter, box, mem_univ_pi]
    constructor
    · intro h i t ht
      exact h t ht i
    · intro h t ht i
      exact h i t ht
  induction T using Finset.induction_on with
  | empty => simp
  | @insert t U ht ih =>
    rw [Finset.prod_insert ht, ← ih, hbox (insert t U), hbox U]
    simp only [gapLaw, box, Measure.pi_pi, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hsplit : (⋂ a ∈ insert t U, blockSide a i) =
        blockSide t i ∩ (⋂ a ∈ U, blockSide a i) := by
      ext z
      simp
    rw [hsplit]
    by_cases hi : i ∈ used t
    · have hU : (⋂ a ∈ U, blockSide a i) = univ := by
        apply eq_univ_of_forall
        intro z
        simp only [mem_iInter]
        intro a ha
        have hne : t ≠ a := fun e => ht (e.symm ▸ ha)
        have hia : i ∉ used a := fun h => Finset.disjoint_left.mp (used_disjoint hne) hi h
        rw [outside_used hia]
        exact mem_univ z
      simp [hU]
    · simp [outside_used hi]

private lemma union_box_mass (n k : ℕ) :
    gapLaw n (⋃ t : BlockIndex n k, box t) =
      1 - (1 - ENNReal.ofReal (blockProbability k)) ^ (n / (3 * (k + 1))) := by
  have hind : iIndepSet (fun t : BlockIndex n k => box t) (gapLaw n) :=
    (iIndepSet_iff_meas_biInter measurable_box).mpr boxes_factor
  have hind' := (iIndepSet_iff_iIndep _ _).mp hind
  have hcompl := hind'.meas_iInter (s := fun t => (box t)ᶜ) (fun t =>
    (MeasurableSpace.measurableSet_generateFrom (by simp : box t ∈ {box t})).compl)
  have heq : (⋃ t : BlockIndex n k, box t) = (⋂ t : BlockIndex n k, (box t)ᶜ)ᶜ := by
    simp
  rw [heq, measure_compl (MeasurableSet.iInter fun t => (measurable_box t).compl)
    (measure_ne_top _ _), measure_univ, hcompl]
  simp [measure_compl, measurable_box, box_mass]

private def fitsBlock {n k : ℕ} (t : BlockIndex n k) (x : Fin n → ℝ) : Prop :=
  x (leftEnd t) - x (leftStart t) < x (midStart t) - x (leftEnd t) ∧
  x (midEnd t) - x (midStart t) < x (midStart t) - x (leftEnd t) ∧
  x (midEnd t) - x (midStart t) < x (rightStart t) - x (midEnd t) ∧
  x (rightEnd t) - x (rightStart t) < x (rightStart t) - x (midEnd t)

private def hasBlock (n k : ℕ) : Set (Fin n → ℝ) := {x | ∃ t, fitsBlock (n := n) (k := k) t x}

private lemma measurable_hasBlock (n k : ℕ) : MeasurableSet (hasBlock n k) := by
  simp only [hasBlock, ofPred_exists]
  apply MeasurableSet.iUnion
  intro t
  simp only [fitsBlock, ofPred_and]
  repeat' apply MeasurableSet.inter
  all_goals exact measurableSet_lt (by fun_prop) (by fun_prop)

private lemma fitsBlock_smul {n k : ℕ} (t : BlockIndex n k) (x : Fin n → ℝ)
    {r : ℝ} (hr : 0 < r) : fitsBlock t (r • x) ↔ fitsBlock t x := by
  simp only [fitsBlock, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_lt_mul_iff_right₀ hr]

private def goodCone (n k : ℕ) : Set (Fin n → ℝ) :=
  positive n ∩ cumulative ⁻¹' hasBlock n k

private lemma cumulative_measurable (n : ℕ) : Measurable (cumulative (n := n)) :=
  (cumulativeEquiv n).toContinuousLinearEquiv.continuous.measurable

private lemma measurable_goodCone (n k : ℕ) : MeasurableSet (goodCone n k) :=
  (measurable_positive n).inter ((cumulative_measurable n) (measurable_hasBlock n k))

private lemma goodCone_cone (n k : ℕ) : IsCone (goodCone n k) := by
  intro r hr y
  have hc : cumulative (r • y) = r • cumulative y := (cumulativeLinear n).map_smul r y
  simp only [goodCone, mem_inter_iff, mem_preimage, positive_cone n r hr, hc, hasBlock,
    mem_ofPred_eq, fitsBlock_smul _ _ hr]

private lemma box_fitsBlock {n k : ℕ} (t : BlockIndex n k) (y : Fin n → ℝ) (hy : y ∈ box t) :
    fitsBlock t (cumulative y) := by
  let a := leftStart t
  let b := leftEnd t
  let c := midStart t
  let d := midEnd t
  let f := rightStart t
  let g := rightEnd t
  have hab : (b : ℕ) = a + k := by simp [a, b, blockPoint]
  have hbc : (c : ℕ) = b + 1 := by simp [b, c, blockPoint]; omega
  have hcd : (d : ℕ) = c + k := by simp [c, d, blockPoint]; omega
  have hdf : (f : ℕ) = d + 1 := by simp [d, f, blockPoint]; omega
  have hfg : (g : ℕ) = f + k := by simp [f, g, blockPoint]; omega
  have hc : c ∈ wide t := by simp [c, wide]
  have hf : f ∈ wide t := by simp [f, wide]
  have hbig {i : Fin n} (hi : i ∈ wide t) : (k : ℝ) < y i := by
    have hh := mem_univ_pi.mp hy i
    simpa [blockSide, hi] using hh
  have hsmall {u v : Fin n} (hu : a ≤ u) (hv : v ≤ g) (huv : (v : ℕ) = u + k)
      (hw : Disjoint (Finset.Ioc u v) (wide t)) :
      cumulative y v - cumulative y u ≤ (k : ℝ) := by
    have hle : u ≤ v := by change (u : ℕ) ≤ v; omega
    rw [cumulative_sub y hle]
    have hcard : (Finset.Ioc u v).card = k := by simp [Fin.card_Ioc, huv]
    calc
      _ ≤ ∑ _ ∈ Finset.Ioc u v, (1 : ℝ) := Finset.sum_le_sum fun i hi => by
        have h₁ := Finset.mem_Ioc.mp hi
        have h₂ : i ∈ used t := Finset.mem_Ioc.mpr ⟨hu.trans_lt h₁.1, h₁.2.trans hv⟩
        have h₃ : i ∉ wide t := fun h => Finset.disjoint_left.mp hw hi h
        have hh := mem_univ_pi.mp hy i
        exact (show y i < 1 by simpa [blockSide, h₂, h₃] using hh).le
      _ = k := by simp [hcard]
  have hw (u v : Fin n) (h₁ : v < c ∨ c ≤ u) (h₂ : v < f ∨ f ≤ u) :
      Disjoint (Finset.Ioc u v) (wide t) := by
    apply Finset.disjoint_left.mpr
    intro i hi hi'
    have hm := Finset.mem_Ioc.mp hi
    simp only [wide, Finset.mem_insert, Finset.mem_singleton] at hi'
    rcases hi' with rfl | rfl
    · exact h₁.elim (fun h => h.not_ge hm.2) (fun h => hm.1.not_ge h)
    · exact h₂.elim (fun h => h.not_ge hm.2) (fun h => hm.1.not_ge h)
  have hbg : b ≤ g := by change (b : ℕ) ≤ g; omega
  have hdg : d ≤ g := by change (d : ℕ) ≤ g; omega
  have hac : a ≤ c := by change (a : ℕ) ≤ c; omega
  have haf : a ≤ f := by change (a : ℕ) ≤ f; omega
  have hbc' : b < c := by change (b : ℕ) < c; omega
  have hbf' : b < f := by change (b : ℕ) < f; omega
  have hdf' : d < f := by change (d : ℕ) < f; omega
  have hcf : c ≤ f := by change (c : ℕ) ≤ f; omega
  have h₁ := hsmall le_rfl hbg hab (hw a b (Or.inl hbc') (Or.inl hbf'))
  have h₂ := hsmall hac hdg hcd (hw c d (Or.inr le_rfl) (Or.inl hdf'))
  have h₃ := hsmall haf le_rfl hfg (hw f g (Or.inr hcf) (Or.inr le_rfl))
  change cumulative y b - cumulative y a < cumulative y c - cumulative y b ∧
    cumulative y d - cumulative y c < cumulative y c - cumulative y b ∧
    cumulative y d - cumulative y c < cumulative y f - cumulative y d ∧
    cumulative y g - cumulative y f < cumulative y f - cumulative y d
  rw [cumulative_step y hbc, cumulative_step y hdf]
  exact ⟨h₁.trans_lt (hbig hc), h₂.trans_lt (hbig hc), h₂.trans_lt (hbig hf),
    h₃.trans_lt (hbig hf)⟩

private lemma gapLaw_good_lower (n k : ℕ) :
    1 - (1 - ENNReal.ofReal (blockProbability k)) ^ (n / (3 * (k + 1))) ≤
      gapLaw n (goodCone n k) := by
  rw [← union_box_mass]
  have hfull : ∀ᵐ y ∂gapLaw n, y ∈ positive n := by
    exact (mem_ae_iff_prob_eq_one (measurable_positive n)).mpr (gapLaw_positive n)
  apply measure_mono_ae
  filter_upwards [hfull] with y hy
  intro h
  obtain ⟨t, ht⟩ := mem_iUnion.mp h
  exact ⟨hy, t, box_fitsBlock t y ht⟩

private def chamber (n : ℕ) : Set (Fin n → ℝ) :=
  {x | StrictMono x ∧ ∀ i, x i ∈ Ioo (0 : ℝ) 1}

private lemma measurable_chamber (n : ℕ) : MeasurableSet (chamber n) := by
  simp only [chamber, StrictMono, ofPred_and, ofPred_forall]
  exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)).inter
    (MeasurableSet.iInter fun i => measurable_pi_apply i measurableSet_Ioo)

private lemma cumulative_chamber {n : ℕ} (y : Fin n → ℝ) :
    cumulative y ∈ chamber n ↔ y ∈ slice (positive n) 1 := by
  have hzero (i : Fin n) (hi : i.val = 0) : cumulative y i = y i := by
    have h : Finset.Iic i = {i} := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
      omega
    simp [cumulative, h]
  have hlast (i : Fin n) (hi : ∀ j : Fin n, j ≤ i) :
      cumulative y i = ∑ j, y j := by
    have h : Finset.Iic i = Finset.univ := by ext j; simp [hi j]
    simp [cumulative, h]
  constructor
  · rintro ⟨hm, hb⟩
    refine ⟨?_, ?_⟩
    · intro i
      by_cases hi : i.val = 0
      · rw [← hzero i hi]
        exact (hb i).1
      · let j : Fin n := ⟨i.val - 1, by omega⟩
        have hji : j < i := by change j.val < i.val; dsimp [j]; omega
        have hstep : i.val = j.val + 1 := by dsimp [j]; omega
        rw [← cumulative_step y hstep]
        exact sub_pos.mpr (hm hji)
    · change (∑ i, y i) < 1
      cases n with
      | zero => simp
      | succ m =>
        rw [← hlast (Fin.last m) (Fin.le_last)]
        exact (hb (Fin.last m)).2
  · rintro ⟨hy, hs⟩
    refine ⟨cumulative_strictMono y hy, fun i => ⟨?_, ?_⟩⟩
    · exact Finset.sum_pos (fun j _ => hy j) ⟨i, Finset.mem_Iic.mpr le_rfl⟩
    · have hle : cumulative y i ≤ ∑ j, y j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => (hy j).le)
      exact hle.trans_lt hs

private def cube (n : ℕ) : Set (Fin n → ℝ) := univ.pi (fun _ => Icc 0 1)

private lemma samples_restrict (n : ℕ) :
    unitSamples n = (volume : Measure (Fin n → ℝ)).restrict (cube n) := by
  rw [cube, volume_pi, Measure.restrict_pi_pi]
  rfl

private instance (n : ℕ) : IsProbabilityMeasure (unitSamples n) := by
  constructor
  rw [unitSamples, Measure.pi_univ]
  simp [Real.volume_Icc]

/-- Cumulative sums carry the simplex of positive gaps to the increasing chamber. -/
private lemma chamber_mass (n k : ℕ) :
    unitSamples n (chamber n ∩ hasBlock n k) =
      gapLaw n (goodCone n k) * unitSamples n (chamber n) := by
  have hsub : chamber n ⊆ cube n := by
    intro x hx
    exact mem_univ_pi.mpr fun i => ⟨(hx.2 i).1.le, (hx.2 i).2.le⟩
  have hbase : cumulativeEquiv n '' slice (positive n) 1 = chamber n := by
    ext x
    obtain ⟨y, rfl⟩ := (cumulativeEquiv n).surjective x
    rw [(cumulativeEquiv n).injective.mem_set_image, cumulativeEquiv_apply, cumulative_chamber]
  have hgood : cumulativeEquiv n '' slice (goodCone n k) 1 = chamber n ∩ hasBlock n k := by
    ext x
    obtain ⟨y, rfl⟩ := (cumulativeEquiv n).surjective x
    rw [(cumulativeEquiv n).injective.mem_set_image, cumulativeEquiv_apply]
    have h := cumulative_chamber y
    change (y ∈ positive n ∧ cumulative y ∈ hasBlock n k) ∧ (∑ i, y i) < 1 ↔
      cumulative y ∈ chamber n ∧ cumulative y ∈ hasBlock n k
    rw [h]
    simp only [slice, mem_inter_iff, mem_ofPred_eq]
    tauto
  rw [samples_restrict, Measure.restrict_apply ((measurable_chamber n).inter (measurable_hasBlock n k)),
    inter_eq_left.mpr (inter_subset_left.trans hsub),
    Measure.restrict_apply (measurable_chamber n), inter_eq_left.mpr hsub, ← hgood, ← hbase]
  have hhaar (s : Set (Fin n → ℝ)) :
      volume (cumulativeEquiv n '' s) =
        ENNReal.ofReal |LinearMap.det ((cumulativeEquiv n : (Fin n → ℝ) ≃ₗ[ℝ] Fin n → ℝ) :
          (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)| * volume s :=
    Measure.addHaar_image_linearMap volume _ s
  rw [hhaar, hhaar, gapLaw_cone_eq (measurable_goodCone n k) inter_subset_left (goodCone_cone n k)]
  ac_rfl

private lemma exists_sort_perm {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) :
    ∃ e : Equiv.Perm (Fin n), StrictMono (x ∘ e) := by
  classical
  let S := Finset.univ.image x
  have hS : S.card = n := by simp [S, Finset.card_image_of_injective _ hx]
  let f : Fin n → S := fun i => ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
  have he : Function.Bijective f := by
    refine ⟨fun i j h => hx (congrArg Subtype.val h), ?_⟩
    intro z
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp z.2
    exact ⟨i, Subtype.ext hi⟩
  let q := Equiv.ofBijective f he
  let o := S.orderIsoOfFin hS
  refine ⟨o.toEquiv.trans q.symm, ?_⟩
  have hq (i : Fin n) : x (q.symm (o i)) = (o i).val :=
    congrArg Subtype.val (q.apply_symm_apply (o i))
  intro i j hij
  change x (q.symm (o i)) < x (q.symm (o j))
  rw [hq, hq]
  exact o.strictMono hij

private lemma sort_perm_unique {n : ℕ} {x : Fin n → ℝ} {e f : Equiv.Perm (Fin n)}
    (he : StrictMono (x ∘ e)) (hf : StrictMono (x ∘ f)) : e = f := by
  have hx : Function.Injective x := by
    intro i j h
    obtain ⟨a, rfl⟩ := e.surjective i
    obtain ⟨b, rfl⟩ := e.surjective j
    exact congrArg e (he.injective h)
  classical
  let S := Finset.univ.image x
  have hS : S.card = n := by simp [S, Finset.card_image_of_injective _ hx]
  have he' := Finset.orderEmbOfFin_unique hS (f := x ∘ e)
    (fun i => Finset.mem_image_of_mem x (Finset.mem_univ (e i))) he
  have hf' := Finset.orderEmbOfFin_unique hS (f := x ∘ f)
    (fun i => Finset.mem_image_of_mem x (Finset.mem_univ (f i))) hf
  apply Equiv.ext
  intro i
  exact hx (congrFun (he'.trans hf'.symm) i)

private lemma samples_ae_sorted (n : ℕ) :
    ∀ᵐ x ∂unitSamples n, ∃ e : Equiv.Perm (Fin n), x ∘ e ∈ chamber n := by
  have hcube : MeasurableSet (cube n) := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hmem : ∀ᵐ x ∂unitSamples n, x ∈ cube n := by
    rw [samples_restrict]
    exact self_mem_ae_restrict hcube
  have hnull (i : Fin n) (r : ℝ) : ∀ᵐ x ∂unitSamples n, x i ≠ r := by
    unfold unitSamples
    exact Measure.ae_eval_ne (fun _ : Fin n => volume.restrict (Icc (0 : ℝ) 1)) i r
  have hinj : ∀ᵐ x ∂unitSamples n, Function.Injective x := by
    have hh : ∀ᵐ x ∂unitSamples n, ∀ i j : Fin n, i ≠ j → x i ≠ x j := by
      simp only [ae_all_iff]
      intro i j h
      rw [ae_iff]
      simp only [not_not]
      let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i - LinearMap.proj j
      have hL : LinearMap.ker L ≠ ⊤ := by
        intro htop
        have hmem : Pi.single i (1 : ℝ) ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
        have hh := LinearMap.mem_ker.mp hmem
        simp [L, Pi.single_eq_of_ne h.symm] at hh
      have hzero := Measure.addHaar_submodule (volume : Measure (Fin n → ℝ)) _ hL
      apply le_antisymm _ bot_le
      calc
        _ ≤ volume {x : Fin n → ℝ | x i = x j} := by
          rw [samples_restrict]
          exact Measure.restrict_le_self _
        _ = 0 := by
          have hset : {x : Fin n → ℝ | x i = x j} = (LinearMap.ker L : Set _) := by
            ext x
            simp [L, sub_eq_zero]
          rw [hset]
          exact hzero
    filter_upwards [hh] with x hx i j h
    by_contra hn
    exact hx i j hn h
  filter_upwards [hmem, hinj, ae_all_iff.mpr (fun i => hnull i 0),
    ae_all_iff.mpr (fun i => hnull i 1)] with x hx hi h0 h1
  obtain ⟨e, he⟩ := exists_sort_perm hi
  refine ⟨e, he, fun i => ?_⟩
  have hh := mem_univ_pi.mp hx (e i)
  exact ⟨lt_of_le_of_ne hh.1 (h0 (e i)).symm, lt_of_le_of_ne hh.2 (h1 (e i))⟩

private lemma permute_samples {n : ℕ} (e : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : Fin n → ℝ => x ∘ e) (unitSamples n) (unitSamples n) := by
  unfold unitSamples
  convert measurePreserving_piCongrLeft
    (fun _ => volume.restrict (Icc (0 : ℝ) 1)) e.symm using 1
  funext x i
  have h := MeasurableEquiv.piCongrLeft_apply_apply e.symm
    (β := fun _ => ℝ) x (e i)
  simpa only [Equiv.symm_apply_apply, Function.comp_apply] using h.symm

private lemma samples_good_lower (n k : ℕ) :
    gapLaw n (goodCone n k) ≤ unitSamples n {x | HasCliqueComponent x k} := by
  classical
  let f : Equiv.Perm (Fin n) → Set (Fin n → ℝ) := fun e => (fun x => x ∘ e) ⁻¹' chamber n
  let g : Equiv.Perm (Fin n) → Set (Fin n → ℝ) :=
    fun e => (fun x => x ∘ e) ⁻¹' (chamber n ∩ hasBlock n k)
  have hmf e : MeasurableSet (f e) := (permute_samples e).measurable (measurable_chamber n)
  have hmg e : MeasurableSet (g e) :=
    (permute_samples e).measurable ((measurable_chamber n).inter (measurable_hasBlock n k))
  have hdis : Pairwise (Function.onFun Disjoint f) := by
    intro e e' h
    apply Set.disjoint_left.mpr
    intro x hx hx'
    exact h (sort_perm_unique hx.1 hx'.1)
  have hgdis : Pairwise (Function.onFun Disjoint g) := fun _ _ h =>
    (hdis h).mono (preimage_mono inter_subset_left) (preimage_mono inter_subset_left)
  have hunion : unitSamples n (⋃ e, f e) = 1 := by
    have h : (⋃ e, f e) ∈ ae (unitSamples n) := by
      filter_upwards [samples_ae_sorted n] with x hx
      exact mem_iUnion.mpr hx
    exact (mem_ae_iff_prob_eq_one (MeasurableSet.iUnion hmf)).mp h
  have hsum : ∑ e : Equiv.Perm (Fin n), unitSamples n (chamber n) = 1 := by
    rw [measure_iUnion hdis hmf, tsum_fintype] at hunion
    convert hunion using 1
    exact Finset.sum_congr rfl fun e _ =>
      ((permute_samples e).measure_preimage (measurable_chamber n).nullMeasurableSet).symm
  have hmass : unitSamples n (⋃ e, g e) = gapLaw n (goodCone n k) := by
    rw [measure_iUnion hgdis hmg, tsum_fintype]
    calc
      _ = ∑ _ : Equiv.Perm (Fin n), gapLaw n (goodCone n k) * unitSamples n (chamber n) := by
        apply Finset.sum_congr rfl
        intro e _
        change unitSamples n ((fun x => x ∘ e) ⁻¹' (chamber n ∩ hasBlock n k)) = _
        rw [(permute_samples e).measure_preimage
          ((measurable_chamber n).inter (measurable_hasBlock n k)).nullMeasurableSet, chamber_mass]
      _ = _ := by rw [← Finset.mul_sum, hsum, mul_one]
  rw [← hmass]
  apply measure_mono
  intro x hx
  obtain ⟨e, hmono, t, ht⟩ := mem_iUnion.mp hx
  change fitsBlock t (x ∘ e) at ht
  exact ordered_clique e hmono.1.monotone (leftStart t) (leftEnd t) (midStart t) (midEnd t)
    (rightStart t) (rightEnd t) (by simp [blockPoint]) (by simp [blockPoint]; omega)
    (by simp [blockPoint]; omega) (by simp [blockPoint]; omega) (by simp [blockPoint]; omega)
    ht.1 ht.2.1 ht.2.2.1 ht.2.2.2

private lemma blockProbability_pos (k : ℕ) : 0 < blockProbability k := by
  unfold blockProbability
  exact mul_pos (pow_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))) _) (Real.exp_pos _)

private lemma blockProbability_le_one (k : ℕ) : blockProbability k ≤ 1 := by
  have hp : 0 ≤ 1 - Real.exp (-1) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  have hq : (1 - Real.exp (-1)) ^ (3 * k) ≤ 1 :=
    pow_le_one₀ hp (sub_le_self _ (Real.exp_pos _).le)
  have hr : Real.exp (-(2 * (k : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  exact mul_le_one₀ hq (Real.exp_pos _).le hr

private lemma probability_lower (n k : ℕ) :
    1 - (1 - blockProbability k) ^ (n / (3 * (k + 1))) ≤ probability n k := by
  have hp := blockProbability_le_one k
  have hp₀ := (blockProbability_pos k).le
  have hq := pow_le_one₀ (sub_nonneg.mpr hp) (sub_le_self 1 hp₀)
    (n := n / (3 * (k + 1)))
  have he : ENNReal.ofReal (1 - (1 - blockProbability k) ^ (n / (3 * (k + 1)))) =
      1 - (1 - ENNReal.ofReal (blockProbability k)) ^ (n / (3 * (k + 1))) := by
    rw [ENNReal.ofReal_sub 1 (pow_nonneg (sub_nonneg.mpr hp) _), ENNReal.ofReal_one,
      ENNReal.ofReal_pow (sub_nonneg.mpr hp), ENNReal.ofReal_sub 1 hp₀, ENNReal.ofReal_one]
  have hh := (gapLaw_good_lower n k).trans (samples_good_lower n k)
  rw [← he] at hh
  simpa [probability, ENNReal.toReal_ofReal (sub_nonneg.mpr hq)] using
    (ENNReal.toReal_mono (measure_ne_top _ _) hh)

private lemma probability_upper (n k : ℕ) : probability n k ≤ 1 := by
  unfold probability
  simpa using ENNReal.toReal_mono (b := 1) (by simp)
    ((measure_mono (subset_univ {x | HasCliqueComponent x k})).trans_eq
      (measure_univ (μ := unitSamples n)))

private lemma probability_limit (k : ℕ) :
    Tendsto (fun n => probability n k) atTop (𝓝 1) := by
  have hp : 0 ≤ 1 - blockProbability k := sub_nonneg.mpr (blockProbability_le_one k)
  have hlt : 1 - blockProbability k < 1 := sub_lt_self _ (blockProbability_pos k)
  have hd : 0 < 3 * (k + 1) := by positivity
  have hdiv : Tendsto (fun n : ℕ => n / (3 * (k + 1))) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b * (3 * (k + 1)))] with n hn
    exact (Nat.le_div_iff_mul_le hd).2 hn
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hp hlt).comp hdiv
  have hlim : Tendsto (fun n : ℕ => 1 - (1 - blockProbability k) ^ (n / (3 * (k + 1)))) atTop
      (𝓝 1) := by simpa using tendsto_const_nhds.sub ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
    (fun n => probability_lower n k) (fun n => probability_upper n k)

end Clique488583
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_488583.main :=
  ⟨OMA.Clique488583.characterize, fun n k _ => OMA.Clique488583.probability_lower n k,
    fun k _ => OMA.Clique488583.probability_limit k⟩
