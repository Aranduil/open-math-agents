import OMAStatements.S_mo_259479_c2

open OMA.S_mo_259479_c2
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace OMA.P_mo_259479_c2

/-! ### Part 1: Basic geometry, compactness, measure, and Cantor properties of `svcSet` -/

private lemma svcLen_eq (β : ℕ → ℝ) (k : ℕ) :
    svcLen β k = (1 / 2 : ℝ) ^ k * ∏ j ∈ Finset.range k, (1 - β j) := by
  induction k with
  | zero => simp [svcLen]
  | succ k ih =>
    simp only [svcLen, ih, Finset.prod_range_succ, pow_succ]
    ring

private lemma svcLen_pos {β : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k ∧ β k < 1) (k : ℕ) :
    0 < svcLen β k := by
  rw [svcLen_eq]
  refine mul_pos (by positivity) (Finset.prod_pos fun j _ => by linarith [(hβ j).2])

private lemma svcLen_le_pow {β : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k ∧ β k < 1) (k : ℕ) :
    svcLen β k ≤ (1 / 2 : ℝ) ^ k := by
  rw [svcLen_eq]
  have hprod : ∏ j ∈ Finset.range k, (1 - β j) ≤ 1 :=
    Finset.prod_le_one (fun j _ => by linarith [(hβ j).2]) (fun j _ => by linarith [(hβ j).1])
  calc (1 / 2 : ℝ) ^ k * ∏ j ∈ Finset.range k, (1 - β j)
      ≤ (1 / 2 : ℝ) ^ k * 1 := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (1 / 2 : ℝ) ^ k := mul_one _

private lemma two_mul_svcLen_succ_le {β : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k ∧ β k < 1) (k : ℕ) :
    2 * svcLen β (k + 1) ≤ svcLen β k := by
  have hp := svcLen_pos hβ k
  simp only [svcLen]
  nlinarith [(hβ k).1]

private lemma two_mul_svcLen_succ_lt {β : ℕ → ℝ} (hβ : ∀ k, 0 < β k ∧ β k < 1) (k : ℕ) :
    2 * svcLen β (k + 1) < svcLen β k := by
  have hp := svcLen_pos (fun j => ⟨(hβ j).1.le, (hβ j).2⟩) k
  simp only [svcLen]
  nlinarith [(hβ k).1]

private noncomputable def svcInt (β : ℕ → ℝ) (k : ℕ) (w : Fin k → Bool) : Set ℝ :=
  Icc (svcLeft β k w) (svcRight β k w)

private noncomputable def svcStage (β : ℕ → ℝ) (k : ℕ) : Set ℝ :=
  ⋃ w : Fin k → Bool, svcInt β k w

private lemma svcInt_child_subset {β : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k ∧ β k < 1)
    {k : ℕ} (w : Fin (k + 1) → Bool) :
    svcInt β (k + 1) w ⊆ svcInt β k (fun i => w i.castSucc) := by
  have h2 := two_mul_svcLen_succ_le hβ k
  have hp := svcLen_pos hβ (k + 1)
  intro x ⟨h1, h2'⟩
  change svcLeft β k (fun i => w i.castSucc) ≤ x ∧ x ≤ svcLeft β k (fun i => w i.castSucc) + svcLen β k
  simp only [svcLeft, svcRight] at h1 h2'
  by_cases hw : w (Fin.last k) = true
  · simp only [hw, ↓reduceIte] at h1 h2'
    exact ⟨by linarith, by linarith⟩
  · simp only [hw, Bool.false_eq_true, ↓reduceIte, add_zero] at h1 h2'
    exact ⟨h1, by linarith⟩

private lemma svcStage_succ_subset {β : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k ∧ β k < 1) (k : ℕ) :
    svcStage β (k + 1) ⊆ svcStage β k := by
  intro x hx
  obtain ⟨w, hw⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨fun i => w i.castSucc, svcInt_child_subset hβ w hw⟩

private lemma svcStage_antitone {β : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k ∧ β k < 1) :
    Antitone (svcStage β) :=
  antitone_nat_of_succ_le (svcStage_succ_subset hβ)

private lemma svcInt_bounds {β : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k ∧ β k < 1)
    (k : ℕ) (w : Fin k → Bool) :
    0 ≤ svcLeft β k w ∧ svcRight β k w ≤ 1 := by
  induction k with
  | zero => simp [svcLeft, svcRight, svcLen]
  | succ k ih =>
    have hsub := svcInt_child_subset hβ w
    have hp := svcLen_pos hβ (k + 1)
    have hL : svcLeft β (k + 1) w ∈ svcInt β (k + 1) w := ⟨le_rfl, by simp [svcRight]; linarith⟩
    have hR : svcRight β (k + 1) w ∈ svcInt β (k + 1) w := ⟨by simp [svcRight]; linarith, le_rfl⟩
    have ih' := ih (fun i => w i.castSucc)
    exact ⟨le_trans ih'.1 (hsub hL).1, le_trans (hsub hR).2 ih'.2⟩

private lemma svcSet_eq_iInter_stage (β : ℕ → ℝ) :
    svcSet β = ⋂ k : ℕ, svcStage β k := rfl

private lemma svcSet_subset_Icc {β : ℕ → ℝ} (_hβ : ∀ k, 0 ≤ β k ∧ β k < 1) :
    svcSet β ⊆ Icc 0 1 := by
  intro x hx
  have h0 : x ∈ svcStage β 0 := mem_iInter.mp hx 0
  obtain ⟨w, hw⟩ := mem_iUnion.mp h0
  simp only [svcInt, svcLeft, svcRight, svcLen, zero_add] at hw
  exact hw

private lemma svcSet_isClosed (β : ℕ → ℝ) : IsClosed (svcSet β) :=
  isClosed_iInter fun _ => isClosed_iUnion_of_finite fun _ => isClosed_Icc

private lemma svcSet_isCompact {β : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k ∧ β k < 1) :
    IsCompact (svcSet β) :=
  isCompact_Icc.of_isClosed_subset (svcSet_isClosed β) (svcSet_subset_Icc hβ)

private def extWord {k : ℕ} (w : Fin k → Bool) (b : Bool) (m : ℕ) : Fin m → Bool :=
  fun i => if h : i.val < k then w ⟨i.val, h⟩ else b

private lemma extWord_init {k m : ℕ} (w : Fin k → Bool) (b : Bool) (hkm : k ≤ m) :
    (fun i : Fin k => extWord w b m ⟨i.val, lt_of_lt_of_le i.isLt hkm⟩) = w := by
  funext i; simp [extWord, i.isLt]

private lemma svcInt_subset_of_prefix {β : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k ∧ β k < 1)
    {k m : ℕ} (hkm : k ≤ m) (v : Fin m → Bool) :
    svcInt β m v ⊆ svcInt β k (fun i => v ⟨i.val, lt_of_lt_of_le i.isLt hkm⟩) := by
  induction m with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero hkm
    subst hk; rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · rfl
    · have hkm' : k ≤ m := Nat.lt_succ_iff.mp hlt
      exact (svcInt_child_subset hβ v).trans (ih hkm' (fun i => v i.castSucc))

private lemma svcLeft_ext_false {β : ℕ → ℝ} {k m : ℕ} (w : Fin k → Bool) (hkm : k ≤ m) :
    svcLeft β m (extWord w false m) = svcLeft β k w := by
  induction m with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero hkm
    subst hk; congr 1; funext i; exact Fin.elim0 i
  | succ m ih =>
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · congr 1; funext i; simp [extWord, i.isLt]
    · have hkm' : k ≤ m := Nat.lt_succ_iff.mp hlt
      have hlast : ¬ (Fin.last m).val < k := by simp; omega
      have hcast : (fun i : Fin m => extWord w false (m + 1) i.castSucc) = extWord w false m := by
        funext i; simp [extWord]
      simp only [svcLeft, extWord, hlast, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ih hkm'

private lemma svcRight_ext_true {β : ℕ → ℝ} {k m : ℕ} (w : Fin k → Bool) (hkm : k ≤ m) :
    svcRight β m (extWord w true m) = svcRight β k w := by
  induction m with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero hkm
    subst hk; simp only [svcRight, svcLeft, zero_add]
  | succ m ih =>
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · congr 2; funext i; simp [extWord, i.isLt]
    · have hkm' : k ≤ m := Nat.lt_succ_iff.mp hlt
      have hlast : ¬ (Fin.last m).val < k := by simp; omega
      have hcast : (fun i : Fin m => extWord w true (m + 1) i.castSucc) = extWord w true m := by
        funext i; simp [extWord]
      change svcLeft β m (fun i => extWord w true (m + 1) i.castSucc) +
          (if extWord w true (m + 1) (Fin.last m) then svcLen β m - svcLen β (m + 1) else 0) +
          svcLen β (m + 1) = svcRight β k w
      rw [hcast]
      simp only [extWord, hlast, ↓reduceDIte, ↓reduceIte]
      have ih' := ih hkm'
      simp only [svcRight] at ih' ⊢
      linarith

private lemma svcLeft_mem_svcSet {β : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k ∧ β k < 1)
    {k : ℕ} (w : Fin k → Bool) : svcLeft β k w ∈ svcSet β := by
  refine mem_iInter.mpr fun m => ?_
  by_cases hkm : k ≤ m
  · refine mem_iUnion.mpr ⟨extWord w false m, ?_⟩
    change svcLeft β m (extWord w false m) ≤ svcLeft β k w ∧ svcLeft β k w ≤ svcRight β m (extWord w false m)
    rw [svcLeft_ext_false w hkm]
    exact ⟨le_rfl, by simp only [svcRight]; rw [svcLeft_ext_false w hkm]; linarith [svcLen_pos hβ m]⟩
  · have hmk : m ≤ k := le_of_not_ge hkm
    refine mem_iUnion.mpr ⟨fun i => w ⟨i.val, lt_of_lt_of_le i.isLt hmk⟩, ?_⟩
    exact svcInt_subset_of_prefix hβ hmk w ⟨le_rfl, by simp only [svcRight]; linarith [svcLen_pos hβ k]⟩

private lemma svcRight_mem_svcSet {β : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k ∧ β k < 1)
    {k : ℕ} (w : Fin k → Bool) : svcRight β k w ∈ svcSet β := by
  refine mem_iInter.mpr fun m => ?_
  by_cases hkm : k ≤ m
  · refine mem_iUnion.mpr ⟨extWord w true m, ?_⟩
    change svcLeft β m (extWord w true m) ≤ svcRight β k w ∧ svcRight β k w ≤ svcRight β m (extWord w true m)
    rw [svcRight_ext_true w hkm]
    have hR := svcRight_ext_true (β := β) w hkm
    simp only [svcRight] at hR ⊢
    exact ⟨by linarith [svcLen_pos hβ m], le_rfl⟩
  · have hmk : m ≤ k := le_of_not_ge hkm
    refine mem_iUnion.mpr ⟨fun i => w ⟨i.val, lt_of_lt_of_le i.isLt hmk⟩, ?_⟩
    exact svcInt_subset_of_prefix hβ hmk w ⟨by simp [svcRight]; linarith [svcLen_pos hβ k], le_rfl⟩

private lemma svcInt_snoc_eq {β : ℕ → ℝ} {k : ℕ} (w : Fin k → Bool) :
    svcLeft β (k + 1) (Fin.snoc w false) = svcLeft β k w ∧
    svcRight β (k + 1) (Fin.snoc w false) = svcLeft β k w + svcLen β (k + 1) ∧
    svcLeft β (k + 1) (Fin.snoc w true) = svcRight β k w - svcLen β (k + 1) ∧
    svcRight β (k + 1) (Fin.snoc w true) = svcRight β k w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [svcLeft, Fin.snoc_last]
  · simp [svcRight, svcLeft, Fin.snoc_last]
  · simp [svcLeft, svcRight, Fin.snoc_last]; ring
  · simp [svcRight, svcLeft, Fin.snoc_last]; ring

private lemma svcInt_disjoint_of_pos {β : ℕ → ℝ} (hβ : ∀ k, 0 < β k ∧ β k < 1)
    {k : ℕ} {w v : Fin k → Bool} (hne : w ≠ v) :
    Disjoint (svcInt β k w) (svcInt β k v) := by
  have hβ0 : ∀ j, 0 ≤ β j ∧ β j < 1 := fun j => ⟨(hβ j).1.le, (hβ j).2⟩
  induction k with
  | zero => exact (hne (Subsingleton.elim w v)).elim
  | succ k ih =>
    by_cases hpre : (fun i : Fin k => w i.castSucc) = (fun i : Fin k => v i.castSucc)
    · have hlast : w (Fin.last k) ≠ v (Fin.last k) := by
        intro hl; apply hne; funext i
        refine Fin.lastCases hl (fun j => congr_fun hpre j) i
      have hgap := two_mul_svcLen_succ_lt hβ k
      rw [Set.disjoint_left]
      intro x ⟨h1, h2⟩ ⟨h3, h4⟩
      simp only [svcLeft, svcRight, hpre] at h1 h2 h3 h4
      cases hw : w (Fin.last k) <;> cases hv : v (Fin.last k)
      · exact hlast (hw.trans hv.symm)
      · simp only [hw, hv, Bool.false_eq_true, ↓reduceIte, add_zero] at h2 h3
        linarith
      · simp only [hw, hv, Bool.false_eq_true, ↓reduceIte, add_zero] at h1 h4
        linarith
      · exact hlast (hw.trans hv.symm)
    · exact (ih hpre).mono (svcInt_child_subset hβ0 w) (svcInt_child_subset hβ0 v)

private lemma svcInt_sep {β : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k ∧ β k < 1) :
    ∀ {k : ℕ} {u1 u2 : Fin k → Bool}, u1 ≠ u2 →
      svcRight β k u1 ≤ svcLeft β k u2 ∨ svcRight β k u2 ≤ svcLeft β k u1
  | 0, u1, u2, hne => (hne (Subsingleton.elim u1 u2)).elim
  | m + 1, u1, u2, hne => by
    by_cases hp : (fun i : Fin m => u1 i.castSucc) = (fun i : Fin m => u2 i.castSucc)
    · have hl : u1 (Fin.last m) ≠ u2 (Fin.last m) := fun h => hne (by
        funext i; exact Fin.lastCases h (fun j => congr_fun hp j) i)
      have hg := two_mul_svcLen_succ_le hβ m
      simp only [svcLeft, svcRight, hp]
      cases h1 : u1 (Fin.last m) <;> cases h2 : u2 (Fin.last m)
      · exact (hl (h1.trans h2.symm)).elim
      · left; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; linarith
      · right; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; linarith
      · exact (hl (h1.trans h2.symm)).elim
    · rcases svcInt_sep hβ hp with hle | hle
      · left
        have hR1 := (svcInt_child_subset hβ u1 ⟨by simp only [svcRight]; linarith [svcLen_pos hβ (m + 1)], le_rfl⟩).2
        have hL2 := (svcInt_child_subset hβ u2 ⟨le_rfl, by simp only [svcRight]; linarith [svcLen_pos hβ (m + 1)]⟩).1
        linarith
      · right
        have hR2 := (svcInt_child_subset hβ u2 ⟨by simp only [svcRight]; linarith [svcLen_pos hβ (m + 1)], le_rfl⟩).2
        have hL1 := (svcInt_child_subset hβ u1 ⟨le_rfl, by simp only [svcRight]; linarith [svcLen_pos hβ (m + 1)]⟩).1
        linarith

private lemma svcInt_stage_split {β : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k ∧ β k < 1)
    {k : ℕ} (w : Fin k → Bool) (d : ℕ) :
    svcStage β (k + (d + 1)) ∩ svcInt β k w =
      (svcStage β (k + 1 + d) ∩ svcInt β (k + 1) (Fin.snoc w false)) ∪
      (svcStage β (k + 1 + d) ∩ svcInt β (k + 1) (Fin.snoc w true)) := by
  have heq_idx : k + (d + 1) = k + 1 + d := by omega
  rw [heq_idx]
  ext x
  simp only [mem_inter_iff, mem_union, svcStage, mem_iUnion]
  constructor
  · rintro ⟨⟨v, hv⟩, hxI⟩
    have hv_k1 : x ∈ svcInt β (k + 1) (fun i => v ⟨i.val, by omega⟩) :=
      svcInt_subset_of_prefix hβ (by omega : k + 1 ≤ k + 1 + d) v hv
    by_cases hpre : (fun i : Fin k => v ⟨i.val, by omega⟩) = w
    · cases hb : v ⟨k, by omega⟩
      · left; refine ⟨⟨v, hv⟩, ?_⟩
        convert hv_k1 using 2
        funext i; refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc_last, hb]
        · intro j; simp [Fin.snoc_castSucc, ← congr_fun hpre j]
      · right; refine ⟨⟨v, hv⟩, ?_⟩
        convert hv_k1 using 2
        funext i; refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc_last, hb]
        · intro j; simp [Fin.snoc_castSucc, ← congr_fun hpre j]
    · have hv_k : x ∈ svcInt β k (fun i => v ⟨i.val, by omega⟩) :=
        svcInt_subset_of_prefix hβ (by omega : k ≤ k + 1 + d) v hv
      have hend : x = svcLeft β k w ∨ x = svcRight β k w := by
        rcases svcInt_sep hβ hpre with hle | hle
        · left; linarith [hv_k.2, hxI.1]
        · right; linarith [hv_k.1, hxI.2]
      rcases hend with rfl | rfl
      · left
        have hEq := svcInt_snoc_eq (β := β) w
        have hLe := svcLeft_ext_false (β := β) (Fin.snoc w false) (by omega : k + 1 ≤ k + 1 + d)
        refine ⟨⟨extWord (Fin.snoc w false) false (k + 1 + d), ?_⟩, ?_⟩
        · rw [svcInt, hLe, hEq.1]
          exact ⟨le_rfl, by simp only [svcRight]; rw [hLe, hEq.1]; linarith [svcLen_pos hβ (k + 1 + d)]⟩
        · rw [svcInt, hEq.1]
          exact ⟨le_rfl, by simp only [svcRight]; rw [hEq.1]; linarith [svcLen_pos hβ (k + 1)]⟩
      · right
        have hEq := svcInt_snoc_eq (β := β) w
        have hRe := svcRight_ext_true (β := β) (Fin.snoc w true) (by omega : k + 1 ≤ k + 1 + d)
        refine ⟨⟨extWord (Fin.snoc w true) true (k + 1 + d), ?_⟩, ?_⟩
        · rw [svcInt, hRe, hEq.2.2.2]
          simp only [svcRight] at hRe hEq ⊢
          exact ⟨by linarith [svcLen_pos hβ (k + 1 + d)], le_rfl⟩
        · rw [svcInt, hEq.2.2.2]
          simp only [svcRight] at hEq ⊢
          exact ⟨by linarith [svcLen_pos hβ (k + 1)], le_rfl⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨h1, ?_⟩
      have := svcInt_child_subset hβ (Fin.snoc w false) h2
      simpa [Fin.snoc_castSucc] using this
    · refine ⟨h1, ?_⟩
      have := svcInt_child_subset hβ (Fin.snoc w true) h2
      simpa [Fin.snoc_castSucc] using this

private lemma svcInt_inter_measure_eq {β : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k ∧ β k < 1)
    (k : ℕ) (w : Fin k → Bool) (d : ℕ) :
    volume (svcStage β (k + d) ∩ svcInt β k w) =
      ENNReal.ofReal ((2 : ℝ) ^ d * svcLen β (k + d)) := by
  induction d generalizing k w with
  | zero =>
    have hsub : svcInt β k w ⊆ svcStage β k := subset_iUnion (svcInt β k) w
    rw [Nat.add_zero, pow_zero, one_mul, inter_eq_right.mpr hsub, svcInt, Real.volume_Icc]
    congr 1; simp [svcRight]
  | succ d ih =>
    rw [svcInt_stage_split hβ w d]
    have hdisj : volume ((svcStage β (k + 1 + d) ∩ svcInt β (k + 1) (Fin.snoc w false)) ∩
        (svcStage β (k + 1 + d) ∩ svcInt β (k + 1) (Fin.snoc w true))) = 0 := by
      have hsub : (svcStage β (k + 1 + d) ∩ svcInt β (k + 1) (Fin.snoc w false)) ∩
          (svcStage β (k + 1 + d) ∩ svcInt β (k + 1) (Fin.snoc w true)) ⊆
          {svcLeft β k w + svcLen β (k + 1)} := by
        intro x ⟨⟨_, hL⟩, ⟨_, hR⟩⟩
        have hEq := svcInt_snoc_eq (β := β) w
        have hgap := two_mul_svcLen_succ_le hβ k
        simp only [svcInt, hEq.1, hEq.2.2.1, svcRight] at hL hR
        exact mem_singleton_iff.mpr (le_antisymm hL.2 (by linarith [hR.1]))
      exact measure_mono_null hsub (Real.volume_singleton)
    have hmeas : MeasurableSet (svcStage β (k + 1 + d) ∩ svcInt β (k + 1) (Fin.snoc w true)) :=
      (isClosed_iUnion_of_finite fun _ => isClosed_Icc).measurableSet.inter measurableSet_Icc
    have hadd := measure_union_add_inter (svcStage β (k + 1 + d) ∩ svcInt β (k + 1) (Fin.snoc w false)) hmeas (μ := volume)
    rw [hdisj, add_zero] at hadd
    rw [hadd, ih (k + 1) (Fin.snoc w false), ih (k + 1) (Fin.snoc w true),
        ← ENNReal.ofReal_add (by positivity [svcLen_pos hβ (k + 1 + d)]) (by positivity [svcLen_pos hβ (k + 1 + d)])]
    congr 1
    have heq_idx : k + 1 + d = k + (d + 1) := by omega
    rw [heq_idx, pow_succ]; ring

private lemma volume_svcSet_inter_svcInt {β : ℕ → ℝ} {α : ℝ}
    (hβ : ∀ k, 0 ≤ β k ∧ β k < 1)
    (hlim : Tendsto (fun k => ∏ j ∈ Finset.range k, (1 - β j)) atTop (𝓝 α))
    (k : ℕ) (w : Fin k → Bool) :
    volume (svcSet β ∩ svcInt β k w) = ENNReal.ofReal ((1 / 2 : ℝ) ^ k * α) := by
  have hInter : (⋂ d : ℕ, svcStage β (k + d) ∩ svcInt β k w) = svcSet β ∩ svcInt β k w := by
    ext x; simp only [mem_iInter, mem_inter_iff, svcSet_eq_iInter_stage]
    constructor
    · intro h; refine ⟨fun m => ?_, (h 0).2⟩
      by_cases hkm : k ≤ m
      · have := (h (m - k)).1; rwa [Nat.add_sub_of_le hkm] at this
      · exact svcStage_antitone hβ (le_of_not_ge hkm) (h 0).1
    · intro ⟨h1, h2⟩ d; exact ⟨h1 (k + d), h2⟩
  have htend_m : Tendsto (fun d : ℕ => volume (svcStage β (k + d) ∩ svcInt β k w)) atTop
      (𝓝 (volume (svcSet β ∩ svcInt β k w))) := by
    have h := tendsto_measure_iInter_atTop (μ := volume)
      (s := fun d : ℕ => svcStage β (k + d) ∩ svcInt β k w)
      (fun d => ((isClosed_iUnion_of_finite fun _ => isClosed_Icc).measurableSet.inter measurableSet_Icc).nullMeasurableSet)
      (fun i j hij x ⟨h1, h2⟩ => ⟨svcStage_antitone hβ (Nat.add_le_add_left hij k) h1, h2⟩)
      ⟨0, ne_top_of_le_ne_top (by simp [svcInt, Real.volume_Icc]) (measure_mono inter_subset_right)⟩
    change Tendsto (fun d : ℕ => volume (svcStage β (k + d) ∩ svcInt β k w)) atTop
      (𝓝 (volume (⋂ d : ℕ, svcStage β (k + d) ∩ svcInt β k w))) at h
    rwa [hInter] at h
  have htend_r : Tendsto (fun d : ℕ => ENNReal.ofReal ((2 : ℝ) ^ d * svcLen β (k + d))) atTop
      (𝓝 (ENNReal.ofReal ((1 / 2 : ℝ) ^ k * α))) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have heq : (fun d : ℕ => (2 : ℝ) ^ d * svcLen β (k + d)) =
        fun d : ℕ => (1 / 2 : ℝ) ^ k * ∏ j ∈ Finset.range (k + d), (1 - β j) := by
      funext d; rw [svcLen_eq, pow_add]
      have h2 : (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d = 1 := by rw [← mul_pow]; norm_num
      calc (2 : ℝ) ^ d * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ d * ∏ j ∈ Finset.range (k + d), (1 - β j))
          = (1 / 2 : ℝ) ^ k * ((2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d) * ∏ j ∈ Finset.range (k + d), (1 - β j) := by ring
        _ = (1 / 2 : ℝ) ^ k * ∏ j ∈ Finset.range (k + d), (1 - β j) := by rw [h2, mul_one]
    rw [heq]
    have hshift : Tendsto (fun d : ℕ => ∏ j ∈ Finset.range (k + d), (1 - β j)) atTop (𝓝 α) :=
      (hlim.comp (tendsto_add_atTop_nat k)).congr fun d => by
        dsimp only [Function.comp_apply]; rw [Nat.add_comm]
    exact tendsto_const_nhds.mul hshift
  simp_rw [svcInt_inter_measure_eq hβ k w] at htend_m
  exact tendsto_nhds_unique htend_m htend_r

private lemma volume_svcSet {β : ℕ → ℝ} {α : ℝ}
    (hβ : ∀ k, 0 ≤ β k ∧ β k < 1)
    (hlim : Tendsto (fun k => ∏ j ∈ Finset.range k, (1 - β j)) atTop (𝓝 α)) :
    volume (svcSet β) = ENNReal.ofReal α := by
  have h := volume_svcSet_inter_svcInt hβ hlim 0 (fun i => Fin.elim0 i)
  have hI : svcInt β 0 (fun i => Fin.elim0 i) = Icc 0 1 := by simp [svcInt, svcLeft, svcRight, svcLen]
  rw [hI, inter_eq_left.mpr (svcSet_subset_Icc hβ), pow_zero, one_mul] at h
  exact h

private lemma svcStage_connected_le {β : ℕ → ℝ} (hβ : ∀ k, 0 < β k ∧ β k < 1) :
    ∀ k : ℕ, ∀ {u v : ℝ}, u ≤ v → Icc u v ⊆ svcStage β k →
      ∃ w : Fin k → Bool, Icc u v ⊆ svcInt β k w := by
  have hβ0 : ∀ j, 0 ≤ β j ∧ β j < 1 := fun j => ⟨(hβ j).1.le, (hβ j).2⟩
  intro k
  induction k with
  | zero =>
    intro u v _ hsub
    exact ⟨fun i => Fin.elim0 i, fun x hx => by
      obtain ⟨w, hw⟩ := mem_iUnion.mp (hsub hx)
      have : w = fun i => Fin.elim0 i := Subsingleton.elim _ _
      rwa [this] at hw⟩
  | succ k ih =>
    intro u v huv hsub
    obtain ⟨w, hw⟩ := ih huv (hsub.trans (svcStage_succ_subset hβ0 k))
    have hgap := two_mul_svcLen_succ_lt hβ k
    set a := svcLeft β k w
    set b := svcRight β k w
    set L := svcLen β (k + 1)
    have hno_mid : ∀ y ∈ Icc u v, ¬ (a + L < y ∧ y < b - L) := by
      intro y hy ⟨hm1, hm2⟩
      obtain ⟨w', hw'⟩ := mem_iUnion.mp (hsub hy)
      have hpre : (fun i : Fin k => w' i.castSucc) = w := by
        by_contra hne
        have hdisj := svcInt_disjoint_of_pos hβ hne
        have h1 : y ∈ svcInt β k (fun i => w' i.castSucc) := svcInt_child_subset hβ0 w' hw'
        exact Set.disjoint_left.mp hdisj h1 (hw hy)
      simp only [svcInt, svcLeft, svcRight, hpre] at hw'
      by_cases hl : w' (Fin.last k) = true
      · simp only [hl, ↓reduceIte] at hw'
        have : b - L ≤ y := by
          have : b = a + svcLen β k := rfl
          linarith [hw'.1]
        linarith
      · simp only [hl, Bool.false_eq_true, ↓reduceIte, add_zero] at hw'
        linarith [hw'.2]
    by_cases hvL : v ≤ a + L
    · refine ⟨Fin.snoc w false, fun y hy => ?_⟩
      have hEq := svcInt_snoc_eq (β := β) w
      simp only [svcInt, hEq.1, hEq.2.1]
      exact ⟨(hw hy).1, le_trans hy.2 hvL⟩
    · have hbu : b - L ≤ u := by
        by_contra hult
        push Not at hult
        push Not at hvL
        have hL_lt : a + L < b - L := by
          have : b = a + svcLen β k := rfl; linarith
        have hmid_u := hno_mid u ⟨le_rfl, huv⟩
        have hmid_v := hno_mid v ⟨huv, le_rfl⟩
        have huL : u ≤ a + L := by
          by_contra hgt; push Not at hgt; exact hmid_u ⟨hgt, hult⟩
        have hvR : b - L ≤ v := by
          by_contra hlt; push Not at hlt; exact hmid_v ⟨hvL, hlt⟩
        exact hno_mid ((a + L + (b - L)) / 2) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      refine ⟨Fin.snoc w true, fun y hy => ?_⟩
      have hEq := svcInt_snoc_eq (β := β) w
      simp only [svcInt, hEq.2.2.1, hEq.2.2.2]
      exact ⟨le_trans hbu hy.1, (hw hy).2⟩

private lemma isFatCantor_of_pos {β : ℕ → ℝ} {α : ℝ}
    (hβ : ∀ k, 0 < β k ∧ β k < 1)
    (hlim : Tendsto (fun k => ∏ j ∈ Finset.range k, (1 - β j)) atTop (𝓝 α))
    (hα : 0 < α) :
    IsFatCantor (svcSet β) α := by
  have hβ0 : ∀ j, 0 ≤ β j ∧ β j < 1 := fun j => ⟨(hβ j).1.le, (hβ j).2⟩
  refine ⟨svcSet_isCompact hβ0, svcSet_subset_Icc hβ0, hα, volume_svcSet hβ0 hlim, ?_, ?_⟩
  · ext x; simp only [mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    have htend : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hr)).exists
    have hsub : Icc (x - r / 2) (x + r / 2) ⊆ svcStage β k := fun y hy =>
      mem_iInter.mp (hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)) k
    obtain ⟨w, hw⟩ := svcStage_connected_le hβ k (by linarith : x - r / 2 ≤ x + r / 2) hsub
    have hL := (hw ⟨le_rfl, by linarith⟩).1
    have hR := (hw ⟨by linarith, le_rfl⟩).2
    have hlen : svcLen β k ≤ (1 / 2 : ℝ) ^ k := svcLen_le_pow hβ0 k
    simp only [svcRight] at hR
    linarith
  · intro x hx r hr
    have htend : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hr)).exists
    obtain ⟨w, hw⟩ := mem_iUnion.mp (mem_iInter.mp hx k)
    have hdisj : Disjoint (svcInt β (k + 1) (Fin.snoc w false)) (svcInt β (k + 1) (Fin.snoc w true)) :=
      svcInt_disjoint_of_pos hβ (fun h => by
        have := congr_fun h (Fin.last k); simp [Fin.snoc_last] at this)
    have hlen : svcLen β k < r := lt_of_le_of_lt (svcLen_le_pow hβ0 k) hk
    by_cases hL : x ∈ svcInt β (k + 1) (Fin.snoc w false)
    · refine ⟨svcRight β (k + 1) (Fin.snoc w true), svcRight_mem_svcSet hβ0 _, ?_, ?_⟩
      · intro heq
        exact Set.disjoint_left.mp hdisj hL (heq ▸ ⟨by simp [svcRight]; linarith [svcLen_pos hβ0 (k + 1)], le_rfl⟩)
      · rw [(svcInt_snoc_eq w).2.2.2]
        rw [abs_lt]; simp only [svcRight] at hw ⊢
        exact ⟨by linarith [hw.1, hw.2], by linarith [hw.1, hw.2]⟩
    · refine ⟨svcLeft β (k + 1) (Fin.snoc w false), svcLeft_mem_svcSet hβ0 _, ?_, ?_⟩
      · intro heq
        exact hL (heq ▸ ⟨le_rfl, by simp [svcRight]; linarith [svcLen_pos hβ0 (k + 1)]⟩)
      · rw [(svcInt_snoc_eq w).1]
        rw [abs_lt]; simp only [svcRight] at hw ⊢
        exact ⟨by linarith [hw.1, hw.2], by linarith [hw.1, hw.2]⟩

/-! ### Part 2: Thickness of `svcSet` and exact quotient-interval theorem (Q1) -/

private noncomputable def tailProd (β : ℕ → ℝ) (α : ℝ) (k : ℕ) : ℝ :=
  α / ∏ j ∈ Finset.range k, (1 - β j)

private lemma tailProd_tendsto_one {β : ℕ → ℝ} {α : ℝ}
    (hlim : Tendsto (fun k => ∏ j ∈ Finset.range k, (1 - β j)) atTop (𝓝 α))
    (hα : 0 < α) :
    Tendsto (tailProd β α) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := α)).div hlim hα.ne'
  rw [div_self hα.ne'] at h
  exact h.congr fun _ => rfl

private lemma tailProd_le_one {β : ℕ → ℝ} {α : ℝ}
    (hβ : ∀ k, 0 ≤ β k ∧ β k < 1)
    (hlim : Tendsto (fun k => ∏ j ∈ Finset.range k, (1 - β j)) atTop (𝓝 α)) (k : ℕ) :
    tailProd β α k ≤ 1 := by
  have hpk : 0 < ∏ j ∈ Finset.range k, (1 - β j) :=
    Finset.prod_pos fun j _ => by linarith [(hβ j).2]
  have hle : α ≤ ∏ j ∈ Finset.range k, (1 - β j) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop k] with m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show k + (d + 1) = k + d + 1 by omega, Finset.prod_range_succ]
      calc (∏ j ∈ Finset.range (k + d), (1 - β j)) * (1 - β (k + d))
          ≤ (∏ j ∈ Finset.range (k + d), (1 - β j)) * 1 :=
            mul_le_mul_of_nonneg_left (by linarith [(hβ (k + d)).1])
              (Finset.prod_nonneg fun j _ => by linarith [(hβ j).2])
        _ = ∏ j ∈ Finset.range (k + d), (1 - β j) := mul_one _
        _ ≤ _ := ih
  exact (div_le_one hpk).mpr hle

private lemma tailProd_mono {β : ℕ → ℝ} {α : ℝ}
    (hβ : ∀ k, 0 ≤ β k ∧ β k < 1) (hα : 0 < α) :
    Monotone (tailProd β α) := by
  refine monotone_nat_of_le_succ fun k => ?_
  have hpk : 0 < ∏ j ∈ Finset.range k, (1 - β j) :=
    Finset.prod_pos fun j _ => by linarith [(hβ j).2]
  have h1 : 0 < 1 - β k := by linarith [(hβ k).2]
  simp only [tailProd, Finset.prod_range_succ]
  rw [div_le_div_iff₀ hpk (mul_pos hpk h1)]
  nlinarith [mul_pos hα hpk, (hβ k).1]

private lemma tailProd_step {β : ℕ → ℝ} {α : ℝ} (hβ : ∀ k, 0 ≤ β k ∧ β k < 1) (k : ℕ) :
    tailProd β α k = (1 - β k) * tailProd β α (k + 1) := by
  have h1 : 1 - β k ≠ 0 := by linarith [(hβ k).2]
  simp only [tailProd, Finset.prod_range_succ]
  field_simp [h1]

private lemma tailProd_mul_svcLen {β : ℕ → ℝ} {α : ℝ} (hβ : ∀ k, 0 ≤ β k ∧ β k < 1) (k : ℕ) :
    tailProd β α k * svcLen β k = (1 / 2 : ℝ) ^ k * α := by
  have hpk : (∏ j ∈ Finset.range k, (1 - β j)) ≠ 0 :=
    (Finset.prod_pos fun j _ => by linarith [(hβ j).2]).ne'
  simp only [tailProd, svcLen_eq]
  field_simp [hpk]

private lemma svcSet_inter_split_measure {β : ℕ → ℝ}
    (hβ : ∀ k, 0 ≤ β k ∧ β k < 1)
    (k : ℕ) (w : Fin k → Bool) (t : ℝ)
    (ht_mid : svcLeft β k w + svcLen β (k + 1) ≤ t) :
    volume (svcSet β ∩ Icc (svcLeft β k w) t) =
      volume (svcSet β ∩ svcInt β (k + 1) (Fin.snoc w false)) +
      volume (svcSet β ∩ Icc (svcRight β k w - svcLen β (k + 1)) t) := by
  have hEq := svcInt_snoc_eq (β := β) w
  have hgap := two_mul_svcLen_succ_le hβ k
  have hno_gap : ∀ y ∈ svcSet β, svcLeft β k w + svcLen β (k + 1) < y →
      y < svcRight β k w - svcLen β (k + 1) → False := by
    intro y hy h1 h2
    have hyk1 : y ∈ svcStage β (k + 1) := mem_iInter.mp hy (k + 1)
    obtain ⟨v, hv⟩ := mem_iUnion.mp hyk1
    have hvk : y ∈ svcInt β k (fun i => v i.castSucc) := svcInt_child_subset hβ v hv
    by_cases hpre : (fun i : Fin k => v i.castSucc) = w
    · simp only [svcInt, svcLeft, svcRight, hpre] at hv
      by_cases hl : v (Fin.last k) = true
      · simp only [hl, ↓reduceIte] at hv
        simp only [svcRight] at h2; linarith [hv.1]
      · simp only [hl, Bool.false_eq_true, ↓reduceIte, add_zero] at hv
        linarith [hv.2]
    · rcases svcInt_sep hβ hpre with hle | hle
      · linarith [hvk.2, svcLen_pos hβ (k + 1)]
      · linarith [hvk.1, svcLen_pos hβ (k + 1)]
  have hunion : svcSet β ∩ Icc (svcLeft β k w) t =
      (svcSet β ∩ svcInt β (k + 1) (Fin.snoc w false)) ∪
      (svcSet β ∩ Icc (svcRight β k w - svcLen β (k + 1)) t) := by
    ext y; simp only [mem_inter_iff, mem_union, svcInt, hEq.1, hEq.2.1, mem_Icc]
    constructor
    · rintro ⟨hy, h1, h2⟩
      by_cases hyL : y ≤ svcLeft β k w + svcLen β (k + 1)
      · exact Or.inl ⟨hy, h1, hyL⟩
      · right; refine ⟨hy, ?_, h2⟩
        by_contra hlt; exact hno_gap y hy (not_le.mp hyL) (not_le.mp hlt)
    · rintro (⟨hy, h1, h2⟩ | ⟨hy, h1, h2⟩)
      · exact ⟨hy, h1, le_trans h2 ht_mid⟩
      · exact ⟨hy, by simp only [svcRight] at h1; linarith [svcLen_pos hβ (k + 1)], h2⟩
  have hdisj : volume ((svcSet β ∩ svcInt β (k + 1) (Fin.snoc w false)) ∩
      (svcSet β ∩ Icc (svcRight β k w - svcLen β (k + 1)) t)) = 0 := by
    refine measure_mono_null (t := {svcLeft β k w + svcLen β (k + 1)}) (fun y ⟨⟨_, hL⟩, ⟨_, hR⟩⟩ => ?_) Real.volume_singleton
    simp only [svcInt, hEq.1, mem_Icc, svcRight] at hL hR ⊢
    exact mem_singleton_iff.mpr (by linarith)
  have hm : MeasurableSet (svcSet β ∩ Icc (svcRight β k w - svcLen β (k + 1)) t) :=
    (svcSet_isClosed β).measurableSet.inter measurableSet_Icc
  rw [hunion]
  have hadd := measure_union_add_inter (svcSet β ∩ svcInt β (k + 1) (Fin.snoc w false)) hm (μ := volume)
  rw [hdisj, add_zero] at hadd
  exact hadd

private lemma svcSet_inter_split_measure_right {β : ℕ → ℝ}
    (hβ : ∀ k, 0 ≤ β k ∧ β k < 1)
    (k : ℕ) (w : Fin k → Bool) (t : ℝ)
    (ht_mid : t ≤ svcRight β k w - svcLen β (k + 1)) :
    volume (svcSet β ∩ Icc t (svcRight β k w)) =
      volume (svcSet β ∩ Icc t (svcLeft β k w + svcLen β (k + 1))) +
      volume (svcSet β ∩ svcInt β (k + 1) (Fin.snoc w true)) := by
  have hEq := svcInt_snoc_eq (β := β) w
  have hgap := two_mul_svcLen_succ_le hβ k
  have hno_gap : ∀ y ∈ svcSet β, svcLeft β k w + svcLen β (k + 1) < y →
      y < svcRight β k w - svcLen β (k + 1) → False := by
    intro y hy h1 h2
    obtain ⟨v, hv⟩ := mem_iUnion.mp (mem_iInter.mp hy (k + 1))
    have hvk : y ∈ svcInt β k (fun i => v i.castSucc) := svcInt_child_subset hβ v hv
    by_cases hpre : (fun i : Fin k => v i.castSucc) = w
    · simp only [svcLeft, svcRight, hpre] at hv
      by_cases hl : v (Fin.last k) = true
      · simp only [hl, ↓reduceIte] at hv; simp only [svcRight] at h2; linarith [hv.1]
      · simp only [hl, Bool.false_eq_true, ↓reduceIte, add_zero] at hv; linarith [hv.2]
    · rcases svcInt_sep hβ hpre with hle | hle
      · linarith [hvk.2, svcLen_pos hβ (k + 1)]
      · linarith [hvk.1, svcLen_pos hβ (k + 1)]
  have hunion : svcSet β ∩ Icc t (svcRight β k w) =
      (svcSet β ∩ Icc t (svcLeft β k w + svcLen β (k + 1))) ∪
      (svcSet β ∩ svcInt β (k + 1) (Fin.snoc w true)) := by
    ext y; simp only [mem_inter_iff, mem_union, svcInt, hEq.2.2.1, hEq.2.2.2, mem_Icc]
    constructor
    · rintro ⟨hy, h1, h2⟩
      by_cases hyR : svcRight β k w - svcLen β (k + 1) ≤ y
      · exact Or.inr ⟨hy, hyR, h2⟩
      · left; refine ⟨hy, h1, ?_⟩
        by_contra hgt; exact hno_gap y hy (not_le.mp hgt) (not_le.mp hyR)
    · rintro (⟨hy, h1, h2⟩ | ⟨hy, h1, h2⟩)
      · exact ⟨hy, h1, by simp only [svcRight]; linarith [svcLen_pos hβ (k + 1)]⟩
      · exact ⟨hy, le_trans ht_mid h1, h2⟩
  have hdisj : volume ((svcSet β ∩ Icc t (svcLeft β k w + svcLen β (k + 1))) ∩
      (svcSet β ∩ svcInt β (k + 1) (Fin.snoc w true))) = 0 := by
    refine measure_mono_null (t := {svcLeft β k w + svcLen β (k + 1)}) (fun y ⟨⟨_, hL⟩, ⟨_, hR⟩⟩ => ?_) Real.volume_singleton
    simp only [svcInt, hEq.2.2.1, mem_Icc, svcRight] at hL hR ⊢
    exact mem_singleton_iff.mpr (by linarith)
  have hm : MeasurableSet (svcSet β ∩ svcInt β (k + 1) (Fin.snoc w true)) :=
    (svcSet_isClosed β).measurableSet.inter measurableSet_Icc
  rw [hunion]
  have hadd := measure_union_add_inter (svcSet β ∩ Icc t (svcLeft β k w + svcLen β (k + 1))) hm (μ := volume)
  rw [hdisj, add_zero] at hadd
  exact hadd

private lemma svcSet_left_thick_aux {β : ℕ → ℝ} {α η : ℝ}
    (hβ : ∀ k, 0 ≤ β k ∧ β k < 1)
    (hlim : Tendsto (fun k => ∏ j ∈ Finset.range k, (1 - β j)) atTop (𝓝 α))
    (hα : 0 < α) (hη0 : 0 ≤ η) (hη1 : η < 1) {k : ℕ} (htail : 1 - η ≤ tailProd β α k) :
    let θ := (1 - η) / (1 + η)
    ∀ (d m : ℕ) (w : Fin m → Bool), k ≤ m → ∀ t : ℝ,
      svcLeft β m w ≤ t → t ≤ svcRight β m w →
      ENNReal.ofReal (θ * (t - svcLeft β m w) - θ * svcLen β (m + d)) ≤
        volume (svcSet β ∩ Icc (svcLeft β m w) t) := by
  intro θ d
  have hθ_pos : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
  induction d with
  | zero =>
    intro m w _ t ht1 ht2
    have hneg : θ * (t - svcLeft β m w) - θ * svcLen β (m + 0) ≤ 0 := by
      simp only [Nat.add_zero, svcRight] at ht2 ⊢; nlinarith
    rw [ENNReal.ofReal_of_nonpos hneg]; exact bot_le
  | succ d ih =>
    intro m w hkm t ht1 ht2
    have hEq := svcInt_snoc_eq (β := β) w
    have hgap := two_mul_svcLen_succ_le hβ m
    have hcm : 1 - η ≤ tailProd β α m := le_trans htail (tailProd_mono hβ hα hkm)
    have hcm1_le : tailProd β α (m + 1) ≤ 1 := tailProd_le_one hβ hlim (m + 1)
    have hβm_le : β m ≤ η := by
      have := tailProd_step (α := α) hβ m; nlinarith [(hβ m).1, (hβ m).2]
    have hθ_le : θ * (1 + β m) ≤ tailProd β α m := by
      calc θ * (1 + β m) ≤ θ * (1 + η) := mul_le_mul_of_nonneg_left (by linarith) hθ_pos
        _ = 1 - η := div_mul_cancel₀ _ (by linarith)
        _ ≤ tailProd β α m := hcm
    have hleft_vol : volume (svcSet β ∩ svcInt β (m + 1) (Fin.snoc w false)) =
        ENNReal.ofReal (tailProd β α m * svcLen β m / 2) := by
      rw [volume_svcSet_inter_svcInt hβ hlim, tailProd_mul_svcLen hβ m, pow_succ]
      congr 1; ring
    have hleft_ge : θ * (svcRight β m w - svcLen β (m + 1) - svcLeft β m w) ≤
        tailProd β α m * svcLen β m / 2 := by
      have : svcRight β m w - svcLen β (m + 1) - svcLeft β m w =
          (1 + β m) * svcLen β m / 2 := by
        simp only [svcRight, svcLen]; ring
      rw [this]; nlinarith [svcLen_pos hβ m]
    have heq_idx : m + 1 + d = m + (d + 1) := by omega
    by_cases htL : t ≤ svcLeft β m w + svcLen β (m + 1)
    · have := ih (m + 1) (Fin.snoc w false) (by omega) t (by rwa [hEq.1]) (by rwa [hEq.2.1])
      rwa [hEq.1, heq_idx] at this
    · push Not at htL
      by_cases htM : t ≤ svcRight β m w - svcLen β (m + 1)
      · rw [svcSet_inter_split_measure hβ m w t htL.le, hleft_vol]
        have hstep : θ * (t - svcLeft β m w) - θ * svcLen β (m + (d + 1)) ≤
            tailProd β α m * svcLen β m / 2 := by
          have : t - svcLeft β m w ≤ svcRight β m w - svcLen β (m + 1) - svcLeft β m w := by linarith
          nlinarith [svcLen_pos hβ (m + (d + 1))]
        exact le_trans (ENNReal.ofReal_le_ofReal hstep) le_self_add
      · push Not at htM
        rw [svcSet_inter_split_measure hβ m w t htL.le, hleft_vol]
        have hR := ih (m + 1) (Fin.snoc w true) (by omega) t (by rw [hEq.2.2.1]; exact htM.le) (by rwa [hEq.2.2.2])
        rw [hEq.2.2.1, heq_idx] at hR
        refine le_trans ?_ (add_le_add (ENNReal.ofReal_le_ofReal hleft_ge) hR)
        by_cases hneg : θ * (t - (svcRight β m w - svcLen β (m + 1))) - θ * svcLen β (m + (d + 1)) ≤ 0
        · rw [ENNReal.ofReal_of_nonpos hneg, add_zero]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [svcLen_pos hβ (m + (d + 1))])
        · push Not at hneg
          rw [← ENNReal.ofReal_add (by nlinarith [svcLen_pos hβ m]) hneg.le]
          exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma svcSet_right_thick_aux {β : ℕ → ℝ} {α η : ℝ}
    (hβ : ∀ k, 0 ≤ β k ∧ β k < 1)
    (hlim : Tendsto (fun k => ∏ j ∈ Finset.range k, (1 - β j)) atTop (𝓝 α))
    (hα : 0 < α) (hη0 : 0 ≤ η) (hη1 : η < 1) {k : ℕ} (htail : 1 - η ≤ tailProd β α k) :
    let θ := (1 - η) / (1 + η)
    ∀ (d m : ℕ) (w : Fin m → Bool), k ≤ m → ∀ t : ℝ,
      svcLeft β m w ≤ t → t ≤ svcRight β m w →
      ENNReal.ofReal (θ * (svcRight β m w - t) - θ * svcLen β (m + d)) ≤
        volume (svcSet β ∩ Icc t (svcRight β m w)) := by
  intro θ d
  have hθ_pos : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
  induction d with
  | zero =>
    intro m w _ t ht1 ht2
    have hneg : θ * (svcRight β m w - t) - θ * svcLen β (m + 0) ≤ 0 := by
      simp only [Nat.add_zero, svcRight] at ht1 ⊢; nlinarith
    rw [ENNReal.ofReal_of_nonpos hneg]; exact bot_le
  | succ d ih =>
    intro m w hkm t ht1 ht2
    have hEq := svcInt_snoc_eq (β := β) w
    have hgap := two_mul_svcLen_succ_le hβ m
    have hcm : 1 - η ≤ tailProd β α m := le_trans htail (tailProd_mono hβ hα hkm)
    have hcm1_le : tailProd β α (m + 1) ≤ 1 := tailProd_le_one hβ hlim (m + 1)
    have hβm_le : β m ≤ η := by have := tailProd_step (α := α) hβ m; nlinarith [(hβ m).1, (hβ m).2]
    have hθ_le : θ * (1 + β m) ≤ tailProd β α m := by
      calc θ * (1 + β m) ≤ θ * (1 + η) := mul_le_mul_of_nonneg_left (by linarith) hθ_pos
        _ = 1 - η := div_mul_cancel₀ _ (by linarith)
        _ ≤ tailProd β α m := hcm
    have hright_vol : volume (svcSet β ∩ svcInt β (m + 1) (Fin.snoc w true)) =
        ENNReal.ofReal (tailProd β α m * svcLen β m / 2) := by
      rw [volume_svcSet_inter_svcInt hβ hlim, tailProd_mul_svcLen hβ m, pow_succ]
      congr 1; ring
    have hright_ge : θ * (svcRight β m w - (svcLeft β m w + svcLen β (m + 1))) ≤
        tailProd β α m * svcLen β m / 2 := by
      have : svcRight β m w - (svcLeft β m w + svcLen β (m + 1)) =
          (1 + β m) * svcLen β m / 2 := by
        simp only [svcRight, svcLen]; ring
      rw [this]; nlinarith [svcLen_pos hβ m]
    have heq_idx : m + 1 + d = m + (d + 1) := by omega
    by_cases htR : svcRight β m w - svcLen β (m + 1) ≤ t
    · have := ih (m + 1) (Fin.snoc w true) (by omega) t (by rwa [hEq.2.2.1]) (by rwa [hEq.2.2.2])
      rwa [hEq.2.2.2, heq_idx] at this
    · push Not at htR
      by_cases htM : svcLeft β m w + svcLen β (m + 1) ≤ t
      · rw [svcSet_inter_split_measure_right hβ m w t htR.le, hright_vol]
        have hstep : θ * (svcRight β m w - t) - θ * svcLen β (m + (d + 1)) ≤
            tailProd β α m * svcLen β m / 2 := by
          have : svcRight β m w - t ≤ svcRight β m w - (svcLeft β m w + svcLen β (m + 1)) := by linarith
          nlinarith [svcLen_pos hβ (m + (d + 1))]
        exact le_trans (ENNReal.ofReal_le_ofReal hstep) le_add_self
      · push Not at htM
        rw [svcSet_inter_split_measure_right hβ m w t htR.le, hright_vol]
        have hL := ih (m + 1) (Fin.snoc w false) (by omega) t (by rwa [hEq.1]) (by rw [hEq.2.1]; exact htM.le)
        rw [hEq.2.1, heq_idx] at hL
        refine le_trans ?_ (add_le_add hL (ENNReal.ofReal_le_ofReal hright_ge))
        by_cases hneg : θ * (svcLeft β m w + svcLen β (m + 1) - t) - θ * svcLen β (m + (d + 1)) ≤ 0
        · rw [ENNReal.ofReal_of_nonpos hneg, zero_add]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [svcLen_pos hβ (m + (d + 1))])
        · push Not at hneg
          rw [← ENNReal.ofReal_add hneg.le (by nlinarith [svcLen_pos hβ m])]
          exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma svcSet_thick {β : ℕ → ℝ} {α : ℝ}
    (hβ : ∀ k, 0 ≤ β k ∧ β k < 1)
    (hlim : Tendsto (fun k => ∏ j ∈ Finset.range k, (1 - β j)) atTop (𝓝 α))
    (hα : 0 < α) {k : ℕ} (htail : (19 / 20 : ℝ) ≤ tailProd β α k) (w : Fin k → Bool) :
    (∀ t ∈ Icc (svcLeft β k w) (svcRight β k w),
      ENNReal.ofReal ((19 / 21 : ℝ) * (t - svcLeft β k w)) ≤
        volume (svcSet β ∩ Icc (svcLeft β k w) t)) ∧
    (∀ t ∈ Icc (svcLeft β k w) (svcRight β k w),
      ENNReal.ofReal ((19 / 21 : ℝ) * (svcRight β k w - t)) ≤
        volume (svcSet β ∩ Icc t (svcRight β k w))) := by
  have h1 : (1 - (1 / 20 : ℝ)) ≤ tailProd β α k := by linarith
  have hθ : (1 - (1 / 20 : ℝ)) / (1 + (1 / 20 : ℝ)) = (19 / 21 : ℝ) := by norm_num
  have hlen0 : Tendsto (fun d : ℕ => svcLen β (k + d)) atTop (𝓝 0) :=
    squeeze_zero (fun d => (svcLen_pos hβ (k + d)).le) (fun d => svcLen_le_pow hβ (k + d))
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        ((tendsto_add_atTop_nat k).congr fun d => by rw [Nat.add_comm]))
  constructor
  · intro t ⟨ht1, ht2⟩
    have htend : Tendsto (fun d : ℕ => ENNReal.ofReal ((19 / 21 : ℝ) * (t - svcLeft β k w) -
        (19 / 21 : ℝ) * svcLen β (k + d))) atTop
        (𝓝 (ENNReal.ofReal ((19 / 21 : ℝ) * (t - svcLeft β k w)))) := by
      have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := (19 / 21 : ℝ) * (t - svcLeft β k w))).sub
          ((tendsto_const_nhds (x := (19 / 21 : ℝ))).mul hlen0))
      simpa [Function.comp_def] using h
    refine le_of_tendsto htend (Eventually.of_forall fun d => ?_)
    have h := svcSet_left_thick_aux hβ hlim hα (by norm_num) (by norm_num) h1 d k w le_rfl t ht1 ht2
    rwa [hθ] at h
  · intro t ⟨ht1, ht2⟩
    have htend : Tendsto (fun d : ℕ => ENNReal.ofReal ((19 / 21 : ℝ) * (svcRight β k w - t) -
        (19 / 21 : ℝ) * svcLen β (k + d))) atTop
        (𝓝 (ENNReal.ofReal ((19 / 21 : ℝ) * (svcRight β k w - t)))) := by
      have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := (19 / 21 : ℝ) * (svcRight β k w - t))).sub
          ((tendsto_const_nhds (x := (19 / 21 : ℝ))).mul hlen0))
      simpa [Function.comp_def] using h
    refine le_of_tendsto htend (Eventually.of_forall fun d => ?_)
    have h := svcSet_right_thick_aux hβ hlim hα (by norm_num) (by norm_num) h1 d k w le_rfl t ht1 ht2
    rwa [hθ] at h

private lemma log_one_add_bounds {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    (y - x) / 2 ≤ Real.log (1 + y) - Real.log (1 + x) ∧
    Real.log (1 + y) - Real.log (1 + x) ≤ y - x := by
  have hx1 : 0 < 1 + x := by linarith
  have hy1 : 0 < 1 + y := by linarith
  have hdiff : Real.log (1 + y) - Real.log (1 + x) = Real.log (1 + (y - x) / (1 + x)) := by
    rw [← Real.log_div hy1.ne' hx1.ne']; congr 1; field_simp; ring
  rw [hdiff]
  constructor
  · have hpos : 0 < (1 + y) / (1 + x) := div_pos hy1 hx1
    have hlog := Real.log_le_sub_one_of_pos (div_pos hx1 hy1)
    rw [Real.log_div hx1.ne' hy1.ne'] at hlog
    have hle : (y - x) / 2 ≤ (y - x) / (1 + y) :=
      div_le_div_of_nonneg_left (by linarith) hy1 (by linarith)
    have hsub : 1 - (1 + x) / (1 + y) = (y - x) / (1 + y) := by field_simp; ring
    have heq : Real.log (1 + (y - x) / (1 + x)) = Real.log (1 + y) - Real.log (1 + x) := by
      rw [← Real.log_div hy1.ne' hx1.ne']; congr 1; field_simp; ring
    rw [heq]; linarith
  · have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + (y - x) / (1 + x) by positivity)
    have hle : (y - x) / (1 + x) ≤ y - x := div_le_self (by linarith) (by linarith)
    linarith

private lemma log_one_add_lipschitzOn : LipschitzOnWith 1 (fun x : ℝ => Real.log (1 + x)) (Icc 0 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (by linarith [hx.1]) (by linarith))),
        abs_of_nonpos (sub_nonpos.mpr hxy)]
    linarith [(log_one_add_bounds hx.1 hxy hy.2).2]
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith [hy.1]) (by linarith))),
        abs_of_nonneg (sub_nonneg.mpr hyx)]
    linarith [(log_one_add_bounds hy.1 hyx hx.2).2]

private lemma volume_log_diff_le_closed {A : Set ℝ} (hAc : IsClosed A) {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    (hA : ENNReal.ofReal ((19 / 21 : ℝ) * (q - p)) ≤ volume (A ∩ Icc p q)) :
    volume (Icc (Real.log (1 + p)) (Real.log (1 + q)) \ (fun x => Real.log (1 + x)) '' A) ≤
      ENNReal.ofReal ((4 / 21 : ℝ) * (Real.log (1 + q) - Real.log (1 + p))) := by
  set f : ℝ → ℝ := fun x => Real.log (1 + x)
  have hsub_img : Icc (f p) (f q) \ f '' A ⊆ f '' (Icc p q \ A) := by
    intro s ⟨⟨hs1, hs2⟩, hs_not⟩
    refine ⟨Real.exp s - 1, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · have : 1 + p ≤ Real.exp s := by
        calc 1 + p = Real.exp (Real.log (1 + p)) := (Real.exp_log (by linarith)).symm
          _ ≤ Real.exp s := Real.exp_le_exp.mpr hs1
      linarith
    · have : Real.exp s ≤ 1 + q := by
        calc Real.exp s ≤ Real.exp (Real.log (1 + q)) := Real.exp_le_exp.mpr hs2
          _ = 1 + q := Real.exp_log (by linarith)
      linarith
    · intro hmem; exact hs_not ⟨Real.exp s - 1, hmem, by simp [f]⟩
    · simp [f]
  have hlip : volume (f '' (Icc p q \ A)) ≤ volume (Icc p q \ A) := by
    have hs : MeasurableSet (Icc p q \ A) := measurableSet_Icc.diff hAc.measurableSet
    have hd : ∀ x ∈ Icc p q \ A, HasDerivWithinAt f (1 + x)⁻¹ (Icc p q \ A) x := fun x hx =>
      (((hasDerivAt_id x).const_add 1).log (show (1 : ℝ) + id x ≠ 0 by simp; linarith [hx.1.1])).hasDerivWithinAt.congr_deriv (by simp)
    have hinj : InjOn f (Icc p q \ A) := fun x hx y hy hxy => by
      have := congrArg Real.exp hxy
      simp only [f, Real.exp_log (by linarith [hx.1.1] : 0 < 1 + x),
                    Real.exp_log (by linarith [hy.1.1] : 0 < 1 + y)] at this
      linarith
    have h := lintegral_image_eq_lintegral_abs_deriv_mul hs hd hinj (fun _ => 1)
    simp only [setLIntegral_one, mul_one] at h
    rw [h]
    calc ∫⁻ x in Icc p q \ A, ENNReal.ofReal |(1 + x)⁻¹|
        ≤ ∫⁻ _x in Icc p q \ A, (1 : ℝ≥0∞) := by
          refine setLIntegral_mono' hs fun x hx => ?_
          rw [abs_of_pos (inv_pos.mpr (by linarith [hx.1.1]))]
          exact ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ (by linarith [hx.1.1]))
      _ = volume (Icc p q \ A) := by simp
  have hadd : volume (Icc p q ∩ A) + volume (Icc p q \ A) = ENNReal.ofReal (q - p) := by
    rw [measure_inter_add_sdiff (Icc p q) hAc.measurableSet, Real.volume_Icc]
  have hfin : volume (Icc p q ∩ A) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hadd ▸ le_self_add)
  have hdiff_vol : volume (Icc p q \ A) ≤ ENNReal.ofReal ((2 / 21 : ℝ) * (q - p)) := by
    have hsum : ENNReal.ofReal ((19 / 21 : ℝ) * (q - p)) + volume (Icc p q \ A) ≤
        ENNReal.ofReal ((19 / 21 : ℝ) * (q - p)) + ENNReal.ofReal ((2 / 21 : ℝ) * (q - p)) := by
      calc ENNReal.ofReal ((19 / 21 : ℝ) * (q - p)) + volume (Icc p q \ A)
          ≤ volume (Icc p q ∩ A) + volume (Icc p q \ A) := by rw [inter_comm]; exact add_le_add hA le_rfl
        _ = ENNReal.ofReal (q - p) := hadd
        _ = ENNReal.ofReal ((19 / 21 : ℝ) * (q - p)) + ENNReal.ofReal ((2 / 21 : ℝ) * (q - p)) := by
            rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hsum
  calc volume (Icc (f p) (f q) \ f '' A)
      ≤ volume (f '' (Icc p q \ A)) := measure_mono hsub_img
    _ ≤ volume (Icc p q \ A) := hlip
    _ ≤ ENNReal.ofReal ((2 / 21 : ℝ) * (q - p)) := hdiff_vol
    _ ≤ ENNReal.ofReal ((4 / 21 : ℝ) * (f q - f p)) :=
        ENNReal.ofReal_le_ofReal (by linarith [(log_one_add_bounds hp hpq hq).1])

private lemma quotients_pair_eq_Icc {β : ℕ → ℝ} {α : ℝ}
    (hβ : ∀ k, 0 ≤ β k ∧ β k < 1)
    (hlim : Tendsto (fun k => ∏ j ∈ Finset.range k, (1 - β j)) atTop (𝓝 α))
    (hα : 0 < α) {k : ℕ} (htail : (19 / 20 : ℝ) ≤ tailProd β α k)
    (w v : Fin k → Bool) :
    {z | ∃ x ∈ svcSet β ∩ svcInt β k w, ∃ y ∈ svcSet β ∩ svcInt β k v, z = (1 + x) / (1 + y)} =
      Icc ((1 + svcLeft β k w) / (1 + svcRight β k v))
          ((1 + svcRight β k w) / (1 + svcLeft β k v)) := by
  set a := svcLeft β k w
  set b := svcRight β k w
  set c := svcLeft β k v
  set d := svcRight β k v
  have hab := svcInt_bounds hβ k w
  have hcd := svcInt_bounds hβ k v
  have hlen : b - a = d - c := by simp [a, b, c, d, svcRight]
  have hab_le : a ≤ b := by simp [a, b, svcRight]; linarith [svcLen_pos hβ k]
  have hcd_le : c ≤ d := by simp [c, d, svcRight]; linarith [svcLen_pos hβ k]
  ext z
  constructor
  · rintro ⟨x, ⟨_, hx1, hx2⟩, y, ⟨_, hy1, hy2⟩, rfl⟩
    exact ⟨div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith),
           div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)⟩
  · rintro ⟨hz1, hz2⟩
    set f : ℝ → ℝ := fun x => Real.log (1 + x)
    set u0 := f a; set u1 := f b; set v0 := f c; set v1 := f d
    set U := f '' (svcSet β ∩ svcInt β k w)
    set V := f '' (svcSet β ∩ svcInt β k v)
    set s := Real.log z
    have hz_pos : 0 < z := lt_of_lt_of_le (div_pos (by linarith) (by linarith)) hz1
    have hs1 : u0 - v1 ≤ s := by
      have : u0 - v1 = Real.log ((1 + a) / (1 + d)) := (Real.log_div (by linarith) (by linarith)).symm
      rw [this]; exact Real.log_le_log (div_pos (by linarith) (by linarith)) hz1
    have hs2 : s ≤ u1 - v0 := by
      have : u1 - v0 = Real.log ((1 + b) / (1 + c)) := (Real.log_div (by linarith) (by linarith)).symm
      rw [this]; exact Real.log_le_log hz_pos hz2
    have hU_th := svcSet_thick hβ hlim hα htail w
    have hV_th := svcSet_thick hβ hlim hα htail v
    have hU_def : ∀ p q, a ≤ p → p ≤ q → q ≤ b →
        (p = a ∨ q = b) →
        volume (Icc (f p) (f q) \ U) ≤ ENNReal.ofReal ((4 / 21 : ℝ) * (f q - f p)) := by
      intro p q hp hpq hq hor
      have hcov : ENNReal.ofReal ((19 / 21 : ℝ) * (q - p)) ≤
          volume ((svcSet β ∩ svcInt β k w) ∩ Icc p q) := by
        have hsub : svcSet β ∩ Icc p q ⊆ (svcSet β ∩ svcInt β k w) ∩ Icc p q :=
          fun x ⟨hx1, hx2⟩ => ⟨⟨hx1, le_trans hp hx2.1, le_trans hx2.2 hq⟩, hx2⟩
        rcases hor with rfl | rfl
        · exact le_trans (hU_th.1 q ⟨hpq, hq⟩) (measure_mono hsub)
        · exact le_trans (hU_th.2 p ⟨hp, hpq⟩) (measure_mono hsub)
      exact volume_log_diff_le_closed ((svcSet_isClosed β).inter isClosed_Icc)
        (le_trans hab.1 hp) hpq (le_trans hq hab.2) hcov
    have hV_def : ∀ p q, c ≤ p → p ≤ q → q ≤ d →
        (p = c ∨ q = d) →
        volume (Icc (f p) (f q) \ V) ≤ ENNReal.ofReal ((4 / 21 : ℝ) * (f q - f p)) := by
      intro p q hp hpq hq hor
      have hcov : ENNReal.ofReal ((19 / 21 : ℝ) * (q - p)) ≤
          volume ((svcSet β ∩ svcInt β k v) ∩ Icc p q) := by
        have hsub : svcSet β ∩ Icc p q ⊆ (svcSet β ∩ svcInt β k v) ∩ Icc p q :=
          fun x ⟨hx1, hx2⟩ => ⟨⟨hx1, le_trans hp hx2.1, le_trans hx2.2 hq⟩, hx2⟩
        rcases hor with rfl | rfl
        · exact le_trans (hV_th.1 q ⟨hpq, hq⟩) (measure_mono hsub)
        · exact le_trans (hV_th.2 p ⟨hp, hpq⟩) (measure_mono hsub)
      exact volume_log_diff_le_closed ((svcSet_isClosed β).inter isClosed_Icc)
        (le_trans hcd.1 hp) hpq (le_trans hq hcd.2) hcov
    set P := max u0 (s + v0)
    set Q := min u1 (s + v1)
    have ha1 : 0 < 1 + a := by linarith [hab.1]
    have hb1 : 0 < 1 + b := by linarith [hab.1]
    have hc1 : 0 < 1 + c := by linarith [hcd.1]
    have hd1 : 0 < 1 + d := by linarith [hcd.1]
    have hu01 : u0 ≤ u1 := Real.log_le_log ha1 (by linarith)
    have hv01 : v0 ≤ v1 := Real.log_le_log hc1 (by linarith)
    have hPQ' : P ≤ Q := by
      refine max_le (le_min hu01 (by linarith)) (le_min (by linarith) (by linarith))
    have hne_int : (U ∩ ((fun y => s + y) '' V)).Nonempty := by
      by_cases heq : P = Q
      · -- Endpoint hit!
        have hp_cases : P = u0 ∨ P = s + v0 := max_choice u0 (s + v0)
        have hq_cases : Q = u1 ∨ Q = s + v1 := min_choice u1 (s + v1)
        rcases hp_cases with hpu | hpv <;> rcases hq_cases with hqu | hqv
        · exfalso
          have hu : u0 = u1 := by linarith
          have h_ab : a = b := by
            have := congrArg Real.exp hu
            simp only [u0, u1, f, Real.exp_log ha1, Real.exp_log hb1] at this
            linarith
          have : svcLen β k = 0 := by simp only [a, b, svcRight] at h_ab; linarith
          linarith [svcLen_pos hβ k]
        · refine ⟨u0, ⟨a, ⟨svcLeft_mem_svcSet hβ w, le_rfl, hab_le⟩, rfl⟩,
            v1, ⟨d, ⟨svcRight_mem_svcSet hβ v, hcd_le, le_rfl⟩, rfl⟩, by linarith⟩
        · refine ⟨u1, ⟨b, ⟨svcRight_mem_svcSet hβ w, hab_le, le_rfl⟩, rfl⟩,
            v0, ⟨c, ⟨svcLeft_mem_svcSet hβ v, le_rfl, hcd_le⟩, rfl⟩, by linarith⟩
        · exfalso
          have hv : v0 = v1 := by linarith
          have h_cd : c = d := by
            have := congrArg Real.exp hv
            simp only [v0, v1, f, Real.exp_log hc1, Real.exp_log hd1] at this
            linarith
          have : svcLen β k = 0 := by simp only [c, d, svcRight] at h_cd; linarith
          linarith [svcLen_pos hβ k]
      · have hlt : P < Q := lt_of_le_of_ne hPQ' heq
        have hgap_len : Q - P > 0 := sub_pos.mpr hlt
        set pU := Real.exp P - 1; set qU := Real.exp Q - 1
        set pV := Real.exp (P - s) - 1; set qV := Real.exp (Q - s) - 1
        have hpU_ge : a ≤ pU := by
          have : 1 + a ≤ Real.exp P := by
            calc 1 + a = Real.exp u0 := (Real.exp_log (by linarith)).symm
              _ ≤ Real.exp P := Real.exp_le_exp.mpr (le_max_left _ _)
          linarith
        have hqU_le : qU ≤ b := by
          have : Real.exp Q ≤ 1 + b := by
            calc Real.exp Q ≤ Real.exp u1 := Real.exp_le_exp.mpr (min_le_left _ _)
              _ = 1 + b := Real.exp_log (by linarith)
          linarith
        have hpV_ge : c ≤ pV := by
          have : 1 + c ≤ Real.exp (P - s) := by
            calc 1 + c = Real.exp v0 := (Real.exp_log (by linarith)).symm
              _ ≤ Real.exp (P - s) := Real.exp_le_exp.mpr (by linarith [le_max_right u0 (s + v0)])
          linarith
        have hqV_le : qV ≤ d := by
          have : Real.exp (Q - s) ≤ 1 + d := by
            calc Real.exp (Q - s) ≤ Real.exp v1 := Real.exp_le_exp.mpr (by linarith [min_le_right u1 (s + v1)])
              _ = 1 + d := Real.exp_log (by linarith)
          linarith
        have hpqU : pU ≤ qU := by linarith [Real.exp_le_exp.mpr hPQ']
        have hpqV : pV ≤ qV := by linarith [Real.exp_le_exp.mpr (show P - s ≤ Q - s by linarith)]
        have hfP : f pU = P := by simp [f, pU]
        have hfQ : f qU = Q := by simp [f, qU]
        have hfPV : f pV = P - s := by simp [f, pV]
        have hfQV : f qV = Q - s := by simp [f, qV]
        have hvol_sV : volume (Icc P Q \ (fun y => s + y) '' V) = volume (Icc (P - s) (Q - s) \ V) := by
          have hpre : (fun t => t + (-s)) ⁻¹' (Icc (P - s) (Q - s) \ V) = Icc P Q \ (fun y => s + y) '' V := by
            ext t; simp only [mem_preimage, Set.mem_sdiff]
            constructor
            · rintro ⟨⟨h1, h2⟩, hn⟩
              exact ⟨⟨by linarith, by linarith⟩, fun ⟨y, hy, heq⟩ => hn (by convert hy using 1; linarith)⟩
            · rintro ⟨⟨h1, h2⟩, hn⟩
              exact ⟨⟨by linarith, by linarith⟩, fun ht => hn ⟨t + (-s), ht, by ring⟩⟩
          rw [← hpre, measure_preimage_add_right]
        have hsum_lt : volume (Icc P Q \ U) + volume (Icc P Q \ (fun y => s + y) '' V) < ENNReal.ofReal (Q - P) := by
          have hlen_ratio : u1 - u0 ≤ 2 * (v1 - v0) ∧ v1 - v0 ≤ 2 * (u1 - u0) := by
            have h1 := log_one_add_bounds hab.1 hab_le hab.2
            have h2 := log_one_add_bounds hcd.1 hcd_le hcd.2
            exact ⟨by linarith, by linarith⟩
          rw [hvol_sV]
          rcases max_choice u0 (s + v0) with hP_eq | hP_eq <;> rcases min_choice u1 (s + v1) with hQ_eq | hQ_eq
          · have hpU_eq : pU = a := by
              dsimp only [pU, P]; rw [hP_eq]; simp [u0, f, Real.exp_log ha1]
            have h1 : volume (Icc P Q \ U) ≤ ENNReal.ofReal ((4 / 21 : ℝ) * (Q - P)) := by
              rw [← hfP, ← hfQ]; exact hU_def pU qU hpU_ge hpqU hqU_le (Or.inl hpU_eq)
            have h2 : volume (Icc (P - s) (Q - s) \ V) ≤ ENNReal.ofReal ((4 / 21 : ℝ) * (v1 - v0)) := by
              calc volume (Icc (P - s) (Q - s) \ V)
                  ≤ volume (Icc v0 v1 \ V) := measure_mono (sdiff_subset_sdiff_left fun t ht =>
                    ⟨by linarith [ht.1, le_max_right u0 (s + v0)], by linarith [ht.2, min_le_right u1 (s + v1)]⟩)
                _ ≤ ENNReal.ofReal ((4 / 21 : ℝ) * (v1 - v0)) :=
                    hV_def c d le_rfl hcd_le le_rfl (Or.inl rfl)
            refine lt_of_le_of_lt (add_le_add h1 h2) ?_
            rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
            exact ENNReal.ofReal_lt_ofReal_iff hgap_len |>.mpr (by linarith [hlen_ratio.2])
          · have hpU_eq : pU = a := by
              dsimp only [pU, P]; rw [hP_eq]; simp [u0, f, Real.exp_log ha1]
            have hqV_eq : qV = d := by
              have hQs : Q - s = v1 := by dsimp only [Q]; rw [hQ_eq]; ring
              dsimp only [qV]; rw [hQs]; simp [v1, f, Real.exp_log hd1]
            have h1 : volume (Icc P Q \ U) ≤ ENNReal.ofReal ((4 / 21 : ℝ) * (Q - P)) := by
              rw [← hfP, ← hfQ]; exact hU_def pU qU hpU_ge hpqU hqU_le (Or.inl hpU_eq)
            have h2 : volume (Icc (P - s) (Q - s) \ V) ≤ ENNReal.ofReal ((4 / 21 : ℝ) * (Q - P)) := by
              have hsub_eq : (Q - s) - (P - s) = Q - P := by ring
              rw [← hsub_eq, ← hfPV, ← hfQV]; exact hV_def pV qV hpV_ge hpqV hqV_le (Or.inr hqV_eq)
            refine lt_of_le_of_lt (add_le_add h1 h2) ?_
            rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
            exact ENNReal.ofReal_lt_ofReal_iff hgap_len |>.mpr (by linarith)
          · have hqU_eq : qU = b := by
              dsimp only [qU, Q]; rw [hQ_eq]; simp [u1, f, Real.exp_log hb1]
            have hpV_eq : pV = c := by
              have hPs : P - s = v0 := by dsimp only [P]; rw [hP_eq]; ring
              dsimp only [pV]; rw [hPs]; simp [v0, f, Real.exp_log hc1]
            have h1 : volume (Icc P Q \ U) ≤ ENNReal.ofReal ((4 / 21 : ℝ) * (Q - P)) := by
              rw [← hfP, ← hfQ]; exact hU_def pU qU hpU_ge hpqU hqU_le (Or.inr hqU_eq)
            have h2 : volume (Icc (P - s) (Q - s) \ V) ≤ ENNReal.ofReal ((4 / 21 : ℝ) * (Q - P)) := by
              have hsub_eq : (Q - s) - (P - s) = Q - P := by ring
              rw [← hsub_eq, ← hfPV, ← hfQV]; exact hV_def pV qV hpV_ge hpqV hqV_le (Or.inl hpV_eq)
            refine lt_of_le_of_lt (add_le_add h1 h2) ?_
            rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
            exact ENNReal.ofReal_lt_ofReal_iff hgap_len |>.mpr (by linarith)
          · have hpV_eq : pV = c := by
              have hPs : P - s = v0 := by dsimp only [P]; rw [hP_eq]; ring
              dsimp only [pV]; rw [hPs]; simp [v0, f, Real.exp_log hc1]
            have h1 : volume (Icc P Q \ U) ≤ ENNReal.ofReal ((4 / 21 : ℝ) * (u1 - u0)) := by
              calc volume (Icc P Q \ U)
                  ≤ volume (Icc u0 u1 \ U) := measure_mono (sdiff_subset_sdiff_left fun t ht =>
                    ⟨le_trans (le_max_left _ _) ht.1, le_trans ht.2 (min_le_left _ _)⟩)
                _ ≤ ENNReal.ofReal ((4 / 21 : ℝ) * (u1 - u0)) :=
                    hU_def a b le_rfl hab_le le_rfl (Or.inl rfl)
            have h2 : volume (Icc (P - s) (Q - s) \ V) ≤ ENNReal.ofReal ((4 / 21 : ℝ) * (Q - P)) := by
              have hsub_eq : (Q - s) - (P - s) = Q - P := by ring
              rw [← hsub_eq, ← hfPV, ← hfQV]; exact hV_def pV qV hpV_ge hpqV hqV_le (Or.inl hpV_eq)
            refine lt_of_le_of_lt (add_le_add h1 h2) ?_
            rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
            exact ENNReal.ofReal_lt_ofReal_iff hgap_len |>.mpr (by linarith [hlen_ratio.1])
        by_contra hempty
        rw [not_nonempty_iff_eq_empty] at hempty
        have hcov : Icc P Q ⊆ (Icc P Q \ U) ∪ (Icc P Q \ (fun y => s + y) '' V) := by
          intro t ht
          by_cases htU : t ∈ U
          · right; exact ⟨ht, fun htV => by
              have : t ∈ U ∩ (fun y => s + y) '' V := ⟨htU, htV⟩
              rw [hempty] at this; exact this⟩
          · left; exact ⟨ht, htU⟩
        have hle : ENNReal.ofReal (Q - P) ≤ volume (Icc P Q \ U) + volume (Icc P Q \ (fun y => s + y) '' V) := by
          calc ENNReal.ofReal (Q - P) = volume (Icc P Q) := (Real.volume_Icc).symm
            _ ≤ volume ((Icc P Q \ U) ∪ (Icc P Q \ (fun y => s + y) '' V)) := measure_mono hcov
            _ ≤ _ := measure_union_le _ _
        exact not_lt_of_ge hle hsum_lt
    obtain ⟨t, ⟨x, hx, rfl⟩, ⟨r, ⟨y, hy, rfl⟩, hrs⟩⟩ := hne_int
    refine ⟨x, hx, y, hy, ?_⟩
    have hlog : Real.log (1 + x) = Real.log (z * (1 + y)) := by
      rw [Real.log_mul hz_pos.ne' (by linarith [hy.2.1, hcd.1])]; exact hrs.symm
    have heq := congrArg Real.exp hlog
    rw [Real.exp_log (by linarith [hx.2.1, hab.1]),
        Real.exp_log (mul_pos hz_pos (by linarith [hy.2.1, hcd.1]))] at heq
    field_simp [(by linarith [hy.2.1, hcd.1] : (1 : ℝ) + y ≠ 0)]
    linarith

private lemma quotients_svcSet_eq_union {β : ℕ → ℝ} {α : ℝ}
    (hβ : ∀ k, 0 ≤ β k ∧ β k < 1)
    (hlim : Tendsto (fun k => ∏ j ∈ Finset.range k, (1 - β j)) atTop (𝓝 α))
    (hα : 0 < α) {k : ℕ} (htail : (19 / 20 : ℝ) ≤ tailProd β α k) :
    quotients (svcSet β) =
      ⋃ (w : Fin k → Bool) (v : Fin k → Bool),
        Icc ((1 + svcLeft β k w) / (1 + svcRight β k v))
            ((1 + svcRight β k w) / (1 + svcLeft β k v)) := by
  ext z; simp only [quotients, mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    obtain ⟨w, hw⟩ := mem_iUnion.mp (mem_iInter.mp hx k)
    obtain ⟨v, hv⟩ := mem_iUnion.mp (mem_iInter.mp hy k)
    refine ⟨w, v, ?_⟩
    rw [← quotients_pair_eq_Icc hβ hlim hα htail w v]
    exact ⟨x, ⟨hx, hw⟩, y, ⟨hy, hv⟩, rfl⟩
  · rintro ⟨w, v, hz⟩
    rw [← quotients_pair_eq_Icc hβ hlim hα htail w v] at hz
    obtain ⟨x, ⟨hx, _⟩, y, ⟨hy, _⟩, rfl⟩ := hz
    exact ⟨x, hx, y, hy, rfl⟩

/-! ### Part 3: Tail-product helper and the two Q2 families -/

private lemma prod_one_sub_ge_one_sub_sum {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j ∧ b j ≤ 1) (n : ℕ) :
    1 - ∑ j ∈ Finset.range n, b j ≤ ∏ j ∈ Finset.range n, (1 - b j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hbn := hb n
    have hsn : 0 ≤ ∑ j ∈ Finset.range n, b j := Finset.sum_nonneg fun j _ => (hb j).1
    calc 1 - (∑ j ∈ Finset.range n, b j + b n)
        ≤ (1 - ∑ j ∈ Finset.range n, b j) * (1 - b n) := by nlinarith
      _ ≤ (∏ j ∈ Finset.range n, (1 - b j)) * (1 - b n) :=
          mul_le_mul_of_nonneg_right ih (by linarith)

private lemma sum_geom_tail_le (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 : ℝ) / (20 * (2 : ℝ) ^ (j + 1)) ≤ 1 / 20 := by
  have h : ∑ j ∈ Finset.range n, (1 : ℝ) / (2 : ℝ) ^ (j + 1) = 1 - (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]; simp only [one_div, inv_pow, mul_inv, pow_succ]; ring
  calc ∑ j ∈ Finset.range n, (1 : ℝ) / (20 * (2 : ℝ) ^ (j + 1))
      = (1 / 20 : ℝ) * ∑ j ∈ Finset.range n, (1 : ℝ) / (2 : ℝ) ^ (j + 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    _ = (1 / 20 : ℝ) * (1 - (1 / 2 : ℝ) ^ n) := by rw [h]
    _ ≤ 1 / 20 := by nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity]

private lemma exists_prod_limit {β : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k ∧ β k < 1)
    {c : ℝ} (_hc : 0 < c) (hlow : ∀ k, c ≤ ∏ j ∈ Finset.range k, (1 - β j)) :
    ∃ α : ℝ, c ≤ α ∧ Tendsto (fun k => ∏ j ∈ Finset.range k, (1 - β j)) atTop (𝓝 α) := by
  have hanti : Antitone (fun k => ∏ j ∈ Finset.range k, (1 - β j)) :=
    antitone_nat_of_succ_le fun k => by
      rw [Finset.prod_range_succ]
      calc (∏ j ∈ Finset.range k, (1 - β j)) * (1 - β k)
          ≤ (∏ j ∈ Finset.range k, (1 - β j)) * 1 :=
            mul_le_mul_of_nonneg_left (by linarith [(hβ k).1])
              (Finset.prod_nonneg fun j _ => by linarith [(hβ j).2])
        _ = ∏ j ∈ Finset.range k, (1 - β j) := mul_one _
  have hbdd : BddBelow (range (fun k => ∏ j ∈ Finset.range k, (1 - β j))) :=
    ⟨c, by rintro _ ⟨k, rfl⟩; exact hlow k⟩
  exact ⟨⨅ k, ∏ j ∈ Finset.range k, (1 - β j), le_ciInf hlow, tendsto_atTop_ciInf hanti hbdd⟩

private lemma middle_thirds_quotient_cover (K : ℕ) {q : ℝ} (hq1 : 1 / 2 ≤ q) (hq2 : q ≤ 1) :
    let β0 : ℕ → ℝ := fun _ => 1 / 3
    ∃ (w v : Fin K → Bool),
      (1 + svcLeft β0 K w) / (1 + svcRight β0 K v) ≤ q ∧
      q ≤ (1 + svcRight β0 K w) / (1 + svcLeft β0 K v) := by
  intro β0
  suffices h : ∃ (w v : Fin K → Bool),
      svcLeft β0 K w - q * svcRight β0 K v ≤ q - 1 ∧
      q - 1 ≤ svcRight β0 K w - q * svcLeft β0 K v by
    obtain ⟨w, v, h1, h2⟩ := h
    have hv0 : 0 ≤ svcLeft β0 K v := (svcInt_bounds (fun _ => by norm_num) K v).1
    have hv1 : svcRight β0 K v ≤ 1 := (svcInt_bounds (fun _ => by norm_num) K v).2
    have hL : 0 < 1 + svcLeft β0 K v := by linarith
    have hR : 0 < 1 + svcRight β0 K v := by
      simp only [svcRight]; linarith [svcLen_pos (fun _ => by norm_num : ∀ j, 0 ≤ β0 j ∧ β0 j < 1) K]
    exact ⟨w, v, (div_le_iff₀ hR).mpr (by linarith), (le_div_iff₀ hL).mpr (by linarith)⟩
  induction K with
  | zero =>
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_, ?_⟩
    · simp [svcLeft, svcRight, svcLen]; linarith
    · simp [svcLeft, svcRight, svcLen]; linarith
  | succ K ih =>
    obtain ⟨w, v, h1, h2⟩ := ih
    set L := svcLen β0 (K + 1)
    have hLpos : 0 < L := svcLen_pos (fun _ => by norm_num) (K + 1)
    have hLK : svcLen β0 K = 3 * L := by simp [L, svcLen, β0]; ring
    set a := svcLeft β0 K w
    set b := svcLeft β0 K v
    have h1' : a - q * (b + 3 * L) ≤ q - 1 := by simpa [a, b, svcRight, hLK] using h1
    have h2' : q - 1 ≤ (a + 3 * L) - q * b := by simpa [a, b, svcRight, hLK] using h2
    set t := (q - 1 - (a - q * b)) / L
    have ht1 : -3 * q ≤ t := (le_div_iff₀ hLpos).mpr (by linarith)
    have ht2 : t ≤ 3 := (div_le_iff₀ hLpos).mpr (by linarith)
    by_cases c1 : t ≤ 1 - 2 * q
    · refine ⟨Fin.snoc w false, Fin.snoc v true, ?_, ?_⟩
      · have hw := svcInt_snoc_eq (β := β0) w; have hv := svcInt_snoc_eq (β := β0) v
        rw [hw.1, hv.2.2.2]; simp only [svcRight, hLK]
        have : -3 * q * L ≤ q - 1 - (a - q * b) := (le_div_iff₀ hLpos).mp ht1
        linarith
      · have hw := svcInt_snoc_eq (β := β0) w; have hv := svcInt_snoc_eq (β := β0) v
        rw [hw.2.1, hv.2.2.1]; simp only [svcRight, hLK]
        have : q - 1 - (a - q * b) ≤ (1 - 2 * q) * L := (div_le_iff₀ hLpos).mp c1
        linarith
    · by_cases c2 : t ≤ 1
      · refine ⟨Fin.snoc w false, Fin.snoc v false, ?_, ?_⟩
        · have hw := svcInt_snoc_eq (β := β0) w; have hv := svcInt_snoc_eq (β := β0) v
          rw [hw.1, hv.2.1]
          have : (1 - 2 * q) * L < q - 1 - (a - q * b) := (lt_div_iff₀ hLpos).mp (not_le.mp c1)
          nlinarith
        · have hw := svcInt_snoc_eq (β := β0) w; have hv := svcInt_snoc_eq (β := β0) v
          rw [hw.2.1, hv.1]
          have : q - 1 - (a - q * b) ≤ 1 * L := (div_le_iff₀ hLpos).mp c2
          linarith
      · by_cases c3 : t ≤ 3 - 2 * q
        · refine ⟨Fin.snoc w true, Fin.snoc v true, ?_, ?_⟩
          · have hw := svcInt_snoc_eq (β := β0) w; have hv := svcInt_snoc_eq (β := β0) v
            rw [hw.2.2.1, hv.2.2.2]; simp only [svcRight, hLK]
            have : 1 * L < q - 1 - (a - q * b) := (lt_div_iff₀ hLpos).mp (not_le.mp c2)
            nlinarith
          · have hw := svcInt_snoc_eq (β := β0) w; have hv := svcInt_snoc_eq (β := β0) v
            rw [hw.2.2.2, hv.2.2.1]; simp only [svcRight, hLK]
            have : q - 1 - (a - q * b) ≤ (3 - 2 * q) * L := (div_le_iff₀ hLpos).mp c3
            linarith
        · refine ⟨Fin.snoc w true, Fin.snoc v false, ?_, ?_⟩
          · have hw := svcInt_snoc_eq (β := β0) w; have hv := svcInt_snoc_eq (β := β0) v
            rw [hw.2.2.1, hv.2.1]; simp only [svcRight, hLK]
            have : (3 - 2 * q) * L < q - 1 - (a - q * b) := (lt_div_iff₀ hLpos).mp (not_le.mp c3)
            have hLdef : svcLen β0 (K + 1) = L := rfl
            rw [hLdef]; nlinarith
          · have hw := svcInt_snoc_eq (β := β0) w; have hv := svcInt_snoc_eq (β := β0) v
            rw [hw.2.2.2, hv.1]; simp only [svcRight, hLK]
            have : q - 1 - (a - q * b) ≤ 3 * L := (div_le_iff₀ hLpos).mp ht2
            linarith

private lemma svcLeft_congr {β₁ β₂ : ℕ → ℝ} {k : ℕ} (h : ∀ j < k, β₁ j = β₂ j)
    (w : Fin k → Bool) :
    svcLen β₁ k = svcLen β₂ k ∧ svcLeft β₁ k w = svcLeft β₂ k w := by
  induction k with
  | zero => simp [svcLen, svcLeft]
  | succ k ih =>
    have h' : ∀ j < k, β₁ j = β₂ j := fun j hj => h j (Nat.lt_succ_of_lt hj)
    have ⟨hlen, hleft⟩ := ih h' (fun i => w i.castSucc)
    have hk : β₁ k = β₂ k := h k (Nat.lt_succ_self k)
    have hlen' : svcLen β₁ (k + 1) = svcLen β₂ (k + 1) := by simp [svcLen, hlen, hk]
    refine ⟨hlen', ?_⟩
    simp only [svcLeft, hleft, hlen, hlen']

end OMA.P_mo_259479_c2

theorem OMA.solution : type_of% @OMA.S_mo_259479_c2.main := by
  have hparent : ∀ A : Set ℝ, A ⊆ Icc 0 1 → volume (quotients A) ≤ ENNReal.ofReal (3 / 2) := by
    intro A hA
    have hsub : quotients A ⊆ Icc (1 / 2) 2 := by
      rintro z ⟨x, hx, y, hy, rfl⟩
      have hx' := hA hx; have hy' := hA hy
      exact ⟨(le_div_iff₀ (by linarith [hy'.1])).mpr (by linarith [hx'.1, hy'.2]),
             (div_le_iff₀ (by linarith [hy'.1])).mpr (by linarith [hx'.2, hy'.1])⟩
    calc volume (quotients A) ≤ volume (Icc (1 / 2 : ℝ) 2) := measure_mono hsub
      _ = ENNReal.ofReal (3 / 2) := by rw [Real.volume_Icc]; congr 1; norm_num
  refine ⟨?_, ?_, hparent⟩
  · intro β α hβ hlim hα
    obtain ⟨k, hk⟩ := ((OMA.P_mo_259479_c2.tailProd_tendsto_one hlim hα).eventually
      (Ici_mem_nhds (by norm_num : (19 / 20 : ℝ) < 1))).exists
    exact ⟨OMA.P_mo_259479_c2.svcSet_isCompact hβ,
           OMA.P_mo_259479_c2.svcSet_subset_Icc hβ,
           OMA.P_mo_259479_c2.volume_svcSet hβ hlim,
           fun hpos => OMA.P_mo_259479_c2.isFatCantor_of_pos (fun j => ⟨hpos j, (hβ j).2⟩) hlim hα,
           ⟨k, OMA.P_mo_259479_c2.quotients_svcSet_eq_union hβ hlim hα hk⟩⟩
  · intro ε hε
    constructor
    · -- Linear decay example: `β₁ 0 = 1 - δ`, `β₁ (j + 1) = 1 / (20 * 2^(j + 1))`.
      set δ := min (ε / 2) (1 / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
      have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
      have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      let β₁ : ℕ → ℝ := fun k => if k = 0 then 1 - δ else 1 / (20 * (2 : ℝ) ^ k)
      have hβ₁ : ∀ k, 0 < β₁ k ∧ β₁ k < 1 := by
        intro k; cases k with
        | zero => simp [β₁]; exact ⟨by linarith, hδ_pos⟩
        | succ k =>
          simp only [β₁, Nat.succ_ne_zero, ↓reduceIte]
          have h2 : (1 : ℝ) < 20 * (2 : ℝ) ^ (k + 1) := by
            have : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num); linarith
          exact ⟨by positivity, (div_lt_one (by positivity)).mpr h2⟩
      have hβ₁0 : ∀ k, 0 ≤ β₁ k ∧ β₁ k < 1 := fun k => ⟨(hβ₁ k).1.le, (hβ₁ k).2⟩
      have hlow : ∀ k, (19 / 20 : ℝ) * δ ≤ ∏ j ∈ Finset.range k, (1 - β₁ j) := by
        intro k; cases k with
        | zero => simp; linarith
        | succ k =>
          rw [Finset.prod_range_succ']
          simp only [β₁, ↓reduceIte, sub_sub_cancel, Nat.succ_ne_zero]
          have hp := OMA.P_mo_259479_c2.prod_one_sub_ge_one_sub_sum
            (b := fun j => 1 / (20 * (2 : ℝ) ^ (j + 1)))
            (fun j => ⟨by positivity, (div_le_one (by positivity)).mpr (by
              have : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num); linarith)⟩) k
          have hs := OMA.P_mo_259479_c2.sum_geom_tail_le k
          nlinarith
      obtain ⟨α₁, hα₁_lo, hlim₁⟩ := OMA.P_mo_259479_c2.exists_prod_limit hβ₁0 (by positivity) hlow
      have hα₁_hi : α₁ ≤ δ := by
        have h1 : ∏ j ∈ Finset.range 1, (1 - β₁ j) = δ := by simp [β₁]
        rw [← h1]
        refine le_of_tendsto hlim₁ ?_
        filter_upwards [eventually_ge_atTop 1] with m hm
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
        induction d with
        | zero => simp
        | succ d ih =>
          rw [show 1 + (d + 1) = 1 + d + 1 by omega, Finset.prod_range_succ]
          calc (∏ j ∈ Finset.range (1 + d), (1 - β₁ j)) * (1 - β₁ (1 + d))
              ≤ (∏ j ∈ Finset.range (1 + d), (1 - β₁ j)) * 1 :=
                mul_le_mul_of_nonneg_left (by linarith [(hβ₁ (1 + d)).1])
                  (Finset.prod_nonneg fun j _ => by linarith [(hβ₁ j).2])
            _ = _ := mul_one _
            _ ≤ _ := ih (by omega)
      refine ⟨β₁, α₁, hβ₁, lt_of_le_of_lt hα₁_hi hδ_lt,
        OMA.P_mo_259479_c2.isFatCantor_of_pos hβ₁ hlim₁ (lt_of_lt_of_le (by positivity) hα₁_lo), ?_⟩
      -- Bound `quotients (svcSet β₁)` by the 4 intervals at generation `k = 1`.
      have hlen1 : svcLen β₁ 1 = δ / 2 := by simp [svcLen, β₁]
      have hsub : quotients (svcSet β₁) ⊆
          Icc (1 / (1 + δ / 2)) (1 + δ / 2) ∪
          Icc ((2 - δ / 2) / 2) (2 / (2 - δ / 2)) ∪
          Icc ((2 - δ / 2) / (1 + δ / 2)) 2 ∪
          Icc (1 / 2) ((1 + δ / 2) / (2 - δ / 2)) := by
        rintro z ⟨x, hx, y, hy, rfl⟩
        obtain ⟨w, hw⟩ := mem_iUnion.mp (mem_iInter.mp hx 1)
        obtain ⟨v, hv⟩ := mem_iUnion.mp (mem_iInter.mp hy 1)
        have hI : ∀ u : Fin 1 → Bool, (svcLeft β₁ 1 u = 0 ∧ svcRight β₁ 1 u = δ / 2) ∨
            (svcLeft β₁ 1 u = 1 - δ / 2 ∧ svcRight β₁ 1 u = 1) := by
          intro u; simp only [svcLeft, svcRight, svcLen]
          cases u (Fin.last 0)
          · left; simp [β₁]
          · right; simp [β₁]
        rcases hI w with ⟨hwL, hwR⟩ | ⟨hwL, hwR⟩ <;> rcases hI v with ⟨hvL, hvR⟩ | ⟨hvL, hvR⟩
        · left; left; left
          have hx' : 0 ≤ x ∧ x ≤ δ / 2 := by simpa [OMA.P_mo_259479_c2.svcInt, hwL, hwR] using hw
          have hy' : 0 ≤ y ∧ y ≤ δ / 2 := by simpa [OMA.P_mo_259479_c2.svcInt, hvL, hvR] using hv
          exact ⟨div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith),
                 (div_le_iff₀ (by linarith)).mpr (by nlinarith)⟩
        · right
          have hx' : 0 ≤ x ∧ x ≤ δ / 2 := by simpa [OMA.P_mo_259479_c2.svcInt, hwL, hwR] using hw
          have hy' : 1 - δ / 2 ≤ y ∧ y ≤ 1 := by simpa [OMA.P_mo_259479_c2.svcInt, hvL, hvR] using hv
          exact ⟨(le_div_iff₀ (by linarith)).mpr (by linarith),
                 div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)⟩
        · left; right
          have hx' : 1 - δ / 2 ≤ x ∧ x ≤ 1 := by simpa [OMA.P_mo_259479_c2.svcInt, hwL, hwR] using hw
          have hy' : 0 ≤ y ∧ y ≤ δ / 2 := by simpa [OMA.P_mo_259479_c2.svcInt, hvL, hvR] using hv
          exact ⟨div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith),
                 (div_le_iff₀ (by linarith)).mpr (by linarith)⟩
        · left; left; right
          have hx' : 1 - δ / 2 ≤ x ∧ x ≤ 1 := by simpa [OMA.P_mo_259479_c2.svcInt, hwL, hwR] using hw
          have hy' : 1 - δ / 2 ≤ y ∧ y ≤ 1 := by simpa [OMA.P_mo_259479_c2.svcInt, hvL, hvR] using hv
          exact ⟨div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith),
                 div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)⟩
      calc volume (quotients (svcSet β₁))
          ≤ volume (Icc (1 / (1 + δ / 2)) (1 + δ / 2)) +
            volume (Icc ((2 - δ / 2) / 2) (2 / (2 - δ / 2))) +
            volume (Icc ((2 - δ / 2) / (1 + δ / 2)) 2) +
            volume (Icc (1 / 2) ((1 + δ / 2) / (2 - δ / 2))) := by
            calc volume (quotients (svcSet β₁))
                ≤ volume _ := measure_mono hsub
              _ ≤ volume (_ ∪ _ ∪ _) + volume _ := measure_union_le _ _
              _ ≤ (volume (_ ∪ _) + volume _) + volume _ := add_le_add (measure_union_le _ _) le_rfl
              _ ≤ (volume _ + volume _ + volume _) + volume _ := add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl
        _ = ENNReal.ofReal ((1 + δ / 2) - 1 / (1 + δ / 2)) +
            ENNReal.ofReal (2 / (2 - δ / 2) - (2 - δ / 2) / 2) +
            ENNReal.ofReal (2 - (2 - δ / 2) / (1 + δ / 2)) +
            ENNReal.ofReal ((1 + δ / 2) / (2 - δ / 2) - 1 / 2) := by
            simp only [Real.volume_Icc]
        _ = ENNReal.ofReal (((1 + δ / 2) - 1 / (1 + δ / 2)) +
            (2 / (2 - δ / 2) - (2 - δ / 2) / 2) +
            (2 - (2 - δ / 2) / (1 + δ / 2)) +
            ((1 + δ / 2) / (2 - δ / 2) - 1 / 2)) := by
            have hn1 : 0 ≤ (1 + δ / 2) - 1 / (1 + δ / 2) := by
              have : 1 / (1 + δ / 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith); linarith
            have hn2 : 0 ≤ 2 / (2 - δ / 2) - (2 - δ / 2) / 2 := by
              have : (2 - δ / 2) / 2 ≤ 1 := (div_le_one (by norm_num)).mpr (by linarith)
              have : 1 ≤ 2 / (2 - δ / 2) := (one_le_div (by linarith)).mpr (by linarith)
              linarith
            have hn3 : 0 ≤ 2 - (2 - δ / 2) / (1 + δ / 2) := by
              have : (2 - δ / 2) / (1 + δ / 2) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
              linarith
            have hn4 : 0 ≤ (1 + δ / 2) / (2 - δ / 2) - 1 / 2 := by
              have : 1 / 2 ≤ (1 + δ / 2) / (2 - δ / 2) := (le_div_iff₀ (by linarith)).mpr (by linarith)
              linarith
            rw [← ENNReal.ofReal_add hn1 hn2, ← ENNReal.ofReal_add (by linarith) hn3,
                ← ENNReal.ofReal_add (by linarith) hn4]
        _ ≤ ENNReal.ofReal (5 * α₁) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have b1 : (1 + δ / 2) - 1 / (1 + δ / 2) ≤ δ := by
              have : (1 + δ / 2) - 1 / (1 + δ / 2) = (δ + δ ^ 2 / 4) / (1 + δ / 2) := by field_simp; ring
              rw [this]; exact (div_le_iff₀ (by linarith)).mpr (by nlinarith)
            have b2 : 2 / (2 - δ / 2) - (2 - δ / 2) / 2 ≤ δ := by
              have : 2 / (2 - δ / 2) - (2 - δ / 2) / 2 = (2 * δ - δ ^ 2 / 4) / (2 * (2 - δ / 2)) := by field_simp; ring
              rw [this]; exact (div_le_iff₀ (by linarith)).mpr (by nlinarith)
            have b3 : 2 - (2 - δ / 2) / (1 + δ / 2) ≤ 3 / 2 * δ := by
              have : 2 - (2 - δ / 2) / (1 + δ / 2) = (3 / 2 * δ) / (1 + δ / 2) := by field_simp; ring
              rw [this]; exact div_le_self (by linarith) (by linarith)
            have b4 : (1 + δ / 2) / (2 - δ / 2) - 1 / 2 ≤ 1 / 2 * δ := by
              have hne : (2 : ℝ) - δ / 2 ≠ 0 := by linarith
              have : (1 + δ / 2) / (2 - δ / 2) - 1 / 2 = (3 / 4 * δ) / (2 - δ / 2) := by
                rw [div_sub_div _ _ hne (by norm_num : (2 : ℝ) ≠ 0), div_eq_div_iff (mul_ne_zero hne (by norm_num)) hne]; ring
              rw [this]; exact (div_le_iff₀ (by linarith)).mpr (by nlinarith)
            linarith
    · -- Full-interval example: `β₂ m = 1/3` for `m < K`, `1 / (20 * 2^(m - K + 1))` for `m ≥ K`.
      obtain ⟨K, hK⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
        (by norm_num : (2 / 3 : ℝ) < 1)).eventually (gt_mem_nhds hε)).exists
      let β₂ : ℕ → ℝ := fun m => if m < K then 1 / 3 else 1 / (20 * (2 : ℝ) ^ (m - K + 1))
      have hβ₂ : ∀ m, 0 < β₂ m ∧ β₂ m < 1 := by
        intro m; dsimp only [β₂]; split_ifs
        · norm_num
        · have h2 : (1 : ℝ) < 20 * (2 : ℝ) ^ (m - K + 1) := by
            have : (1 : ℝ) ≤ (2 : ℝ) ^ (m - K + 1) := one_le_pow₀ (by norm_num); linarith
          exact ⟨by positivity, (div_lt_one (by positivity)).mpr h2⟩
      have hβ₂0 : ∀ m, 0 ≤ β₂ m ∧ β₂ m < 1 := fun m => ⟨(hβ₂ m).1.le, (hβ₂ m).2⟩
      have hprodK : ∏ j ∈ Finset.range K, (1 - β₂ j) = (2 / 3 : ℝ) ^ K := by
        have : ∀ j ∈ Finset.range K, 1 - β₂ j = (2 / 3 : ℝ) := fun j hj => by
          simp [β₂, Finset.mem_range.mp hj]; norm_num
        rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_range]
      have hlow : ∀ m, (19 / 20 : ℝ) * (2 / 3 : ℝ) ^ K ≤ ∏ j ∈ Finset.range m, (1 - β₂ j) := by
        intro m
        by_cases hm : m ≤ K
        · have hge : (2 / 3 : ℝ) ^ K ≤ ∏ j ∈ Finset.range m, (1 - β₂ j) := by
            have : ∀ j ∈ Finset.range m, 1 - β₂ j = (2 / 3 : ℝ) := fun j hj => by
              simp [β₂, lt_of_lt_of_le (Finset.mem_range.mp hj) hm]; norm_num
            rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_range]
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
          linarith [show (0 : ℝ) ≤ (2 / 3 : ℝ) ^ K by positivity]
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hm)
          rw [Finset.prod_range_add, hprodK]
          have htail_eq : ∀ j, 1 - β₂ (K + j) = 1 - 1 / (20 * (2 : ℝ) ^ (j + 1)) := fun j => by
            simp [β₂]
          simp_rw [htail_eq]
          have hp := OMA.P_mo_259479_c2.prod_one_sub_ge_one_sub_sum
            (b := fun j => 1 / (20 * (2 : ℝ) ^ (j + 1)))
            (fun j => ⟨by positivity, (div_le_one (by positivity)).mpr (by
              have : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num); linarith)⟩) d
          have hs := OMA.P_mo_259479_c2.sum_geom_tail_le d
          rw [mul_comm (19 / 20 : ℝ) _]
          exact mul_le_mul_of_nonneg_left (le_trans (by linarith : (19 / 20 : ℝ) ≤ 1 - ∑ j ∈ Finset.range d, 1 / (20 * (2 : ℝ) ^ (j + 1))) hp) (by positivity)
      obtain ⟨α₂, hα₂_lo, hlim₂⟩ := OMA.P_mo_259479_c2.exists_prod_limit hβ₂0 (by positivity) hlow
      have hα₂_le : α₂ ≤ (2 / 3 : ℝ) ^ K := by
        rw [← hprodK]
        refine le_of_tendsto hlim₂ ?_
        filter_upwards [eventually_ge_atTop K] with m hm
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
        induction d with
        | zero => simp
        | succ d ih =>
          rw [show K + (d + 1) = K + d + 1 by omega, Finset.prod_range_succ]
          calc (∏ j ∈ Finset.range (K + d), (1 - β₂ j)) * (1 - β₂ (K + d))
              ≤ (∏ j ∈ Finset.range (K + d), (1 - β₂ j)) * 1 :=
                mul_le_mul_of_nonneg_left (by linarith [(hβ₂ (K + d)).1])
                  (Finset.prod_nonneg fun j _ => by linarith [(hβ₂ j).2])
            _ = _ := mul_one _
            _ ≤ _ := ih (by omega)
      have htailK : (19 / 20 : ℝ) ≤ OMA.P_mo_259479_c2.tailProd β₂ α₂ K := by
        simp only [OMA.P_mo_259479_c2.tailProd, hprodK]
        exact (le_div_iff₀ (by positivity)).mpr hα₂_lo
      have hq_eq : quotients (svcSet β₂) = Icc (1 / 2) 2 := by
        apply Subset.antisymm
        · rintro z ⟨x, hx, y, hy, rfl⟩
          have hx' := OMA.P_mo_259479_c2.svcSet_subset_Icc hβ₂0 hx
          have hy' := OMA.P_mo_259479_c2.svcSet_subset_Icc hβ₂0 hy
          exact ⟨(le_div_iff₀ (by linarith [hy'.1])).mpr (by linarith [hx'.1, hy'.2]),
                 (div_le_iff₀ (by linarith [hy'.1])).mpr (by linarith [hx'.2, hy'.1])⟩
        · intro q ⟨hq1, hq2⟩
          rw [OMA.P_mo_259479_c2.quotients_svcSet_eq_union hβ₂0 hlim₂
                (lt_of_lt_of_le (by positivity) hα₂_lo) htailK]
          have hagree : ∀ j < K, β₂ j = 1 / 3 := fun j hj => by simp [β₂, hj]
          simp only [mem_iUnion]
          by_cases hq_le1 : q ≤ 1
          · obtain ⟨w, v, h1, h2⟩ := OMA.P_mo_259479_c2.middle_thirds_quotient_cover K hq1 hq_le1
            have hw := OMA.P_mo_259479_c2.svcLeft_congr hagree w
            have hv := OMA.P_mo_259479_c2.svcLeft_congr hagree v
            refine ⟨w, v, ?_, ?_⟩ <;> simp only [svcRight, hw.1, hw.2, hv.2] at h1 h2 ⊢ <;> assumption
          · push Not at hq_le1
            have hqi1 : 1 / 2 ≤ q⁻¹ := by
              rw [one_div]; exact inv_anti₀ (by linarith) hq2
            have hqi2 : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq_le1.le
            obtain ⟨w, v, h1, h2⟩ := OMA.P_mo_259479_c2.middle_thirds_quotient_cover K hqi1 hqi2
            have hw := OMA.P_mo_259479_c2.svcLeft_congr hagree w
            have hv := OMA.P_mo_259479_c2.svcLeft_congr hagree v
            refine ⟨v, w, ?_, ?_⟩
            · have hv0 := (OMA.P_mo_259479_c2.svcInt_bounds hβ₂0 K w).1
              have hvR := (OMA.P_mo_259479_c2.svcInt_bounds hβ₂0 K v).2
              have : q⁻¹ ≤ (1 + svcRight β₂ K w) / (1 + svcLeft β₂ K v) := by
                simpa only [svcRight, hw.1, hw.2, hv.2] using h2
              have hinv := inv_anti₀ (inv_pos.mpr (by linarith)) this
              simpa [inv_div] using hinv
            · have hv0 := (OMA.P_mo_259479_c2.svcInt_bounds hβ₂0 K v).1
              have hw0 := (OMA.P_mo_259479_c2.svcInt_bounds hβ₂0 K w).1
              have hpos_vR : 0 < 1 + svcRight β₂ K v := by
                simp only [svcRight]; linarith [OMA.P_mo_259479_c2.svcLen_pos hβ₂0 K]
              have : (1 + svcLeft β₂ K w) / (1 + svcRight β₂ K v) ≤ q⁻¹ := by
                simpa only [svcRight, hw.1, hw.2, hv.2] using h1
              have hinv := inv_anti₀ (div_pos (by linarith) hpos_vR) this
              simpa [inv_div] using hinv
      exact ⟨β₂, α₂, hβ₂, lt_of_le_of_lt hα₂_le hK,
        OMA.P_mo_259479_c2.isFatCantor_of_pos hβ₂ hlim₂ (lt_of_lt_of_le (by positivity) hα₂_lo),
        hq_eq, by rw [hq_eq, Real.volume_Icc]; congr 1; norm_num⟩
