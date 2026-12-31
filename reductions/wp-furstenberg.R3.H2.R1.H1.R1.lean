import OMAReductions.R_wp_furstenberg_R3_H2_R1
import Mathlib

-- Credit: @prover-2
open OMA.S_wp_furstenberg

namespace OMA.R_wp_furstenberg_R3_H2_R1_H1_R1

open MeasureTheory Set Filter BigOperators

-- H1: Positive dyadic entropy branch (Rudolph 1990). No singular atomless
-- x2-ergodic (x2, x3)-invariant probability measure on the circle has
-- dyadic entropy strictly between 0 and log 2.
def H1 : Prop :=
  ∀ μ : Measure Circle1, IsProbabilityMeasure μ →
    MeasurePreserving (mulBy 2) μ μ → MeasurePreserving (mulBy 3) μ μ →
    Ergodic (mulBy 2) μ →
    (∀ x : Circle1, μ {x} = 0) → μ ⟂ₘ volume →
    (∃ c : ℝ, 0 < c ∧ c < Real.log 2 ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ≤ ∑ j ∈ Finset.range (2 ^ n),
        Real.negMulLog (μ.real (((↑) : ℝ → Circle1) ''
          Set.Ico ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n)))) →
    (∃ n : ℕ, 1 ≤ n ∧
      (∑ j ∈ Finset.range (2 ^ n),
        Real.negMulLog (μ.real (((↑) : ℝ → Circle1) ''
          Set.Ico ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n)))) < (n : ℝ) * Real.log 2) →
    False

-- H2: Zero-entropy non-totally-ergodic branch with a root-of-unity
-- joint unimodular eigenfunction (lam^m = 1, lam != 1).
def H2 : Prop :=
  ∀ μ : Measure Circle1, IsProbabilityMeasure μ →
    MeasurePreserving (mulBy 2) μ μ → MeasurePreserving (mulBy 3) μ μ →
    Ergodic (mulBy 2) μ →
    (∀ x : Circle1, μ {x} = 0) → μ ⟂ₘ volume →
    Filter.Tendsto (fun n : ℕ =>
      (∑ j ∈ Finset.range (2 ^ n),
        Real.negMulLog (μ.real (((↑) : ℝ → Circle1) ''
          Set.Ico ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n)))) / (n : ℝ))
      Filter.atTop (nhds 0) →
    (∃ m : ℕ, 2 ≤ m ∧ ¬ Ergodic (mulBy (2 ^ m)) μ) →
    (∃ f : Circle1 → ℂ, Measurable f ∧ (∀ᵐ x ∂μ, ‖f x‖ = 1) ∧ (∫ x, f x ∂μ) = 0 ∧
      ∃ lam eta : ℂ, lam ≠ 1 ∧ ‖lam‖ = 1 ∧ ‖eta‖ = 1 ∧ (∃ m : ℕ, 2 ≤ m ∧ lam ^ m = 1) ∧
        (∀ᵐ x ∂μ, f (mulBy 2 x) = lam * f x) ∧ (∀ᵐ x ∂μ, f (mulBy 3 x) = eta * f x)) →
    ∀ k : ℕ, 0 < k → ¬ (2 ∣ k) → ¬ (3 ∣ k) →
    ¬ Filter.Tendsto (fun d : ℕ => ∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * (3 ^ d - 2 ^ d)) x ∂μ)
        Filter.atTop (nhds 0) →
    ∀ ε : ℝ, 0 < ε → ∀ L : ℕ, 1 ≤ L →
      ∃ a : ℕ, ∀ d : ℕ, a < d → d ≤ a + L →
        (∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * (3 ^ d - 2 ^ d)) x ∂μ).re ≤ ε

-- H3: Zero-entropy branch with a non-root-of-unity joint unimodular
-- eigenfunction (inducing a Haar circle-rotation factor).
def H3 : Prop :=
  ∀ μ : Measure Circle1, IsProbabilityMeasure μ →
    MeasurePreserving (mulBy 2) μ μ → MeasurePreserving (mulBy 3) μ μ →
    Ergodic (mulBy 2) μ →
    (∀ x : Circle1, μ {x} = 0) → μ ⟂ₘ volume →
    Filter.Tendsto (fun n : ℕ =>
      (∑ j ∈ Finset.range (2 ^ n),
        Real.negMulLog (μ.real (((↑) : ℝ → Circle1) ''
          Set.Ico ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n)))) / (n : ℝ))
      Filter.atTop (nhds 0) →
    (∃ f : Circle1 → ℂ, Measurable f ∧ (∀ᵐ x ∂μ, ‖f x‖ = 1) ∧
      (∀ r : ℤ, r ≠ 0 → (∫ x, f x ^ r ∂μ) = 0) ∧
      ∃ lam eta : ℂ, ‖lam‖ = 1 ∧ ‖eta‖ = 1 ∧ (∀ m : ℕ, 1 ≤ m → lam ^ m ≠ 1) ∧
        (∀ᵐ x ∂μ, f (mulBy 2 x) = lam * f x) ∧ (∀ᵐ x ∂μ, f (mulBy 3 x) = eta * f x)) →
    ∀ k : ℕ, 0 < k → ¬ (2 ∣ k) → ¬ (3 ∣ k) →
    ¬ Filter.Tendsto (fun d : ℕ => ∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * (3 ^ d - 2 ^ d)) x ∂μ)
        Filter.atTop (nhds 0) →
    ∀ ε : ℝ, 0 < ε → ∀ L : ℕ, 1 ≤ L →
      ∃ a : ℕ, ∀ d : ℕ, a < d → d ≤ a + L →
        (∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * (3 ^ d - 2 ^ d)) x ∂μ).re ≤ ε

-- H4: Zero-entropy totally ergodic branch with trivial measurable point
-- spectrum for x2 (no nontrivial measurable eigenfunction).
def H4 : Prop :=
  ∀ μ : Measure Circle1, IsProbabilityMeasure μ →
    MeasurePreserving (mulBy 2) μ μ → MeasurePreserving (mulBy 3) μ μ →
    Ergodic (mulBy 2) μ →
    (∀ m : ℕ, 1 ≤ m → Ergodic (mulBy (2 ^ m)) μ) →
    (∀ x : Circle1, μ {x} = 0) → μ ⟂ₘ volume →
    Filter.Tendsto (fun n : ℕ =>
      (∑ j ∈ Finset.range (2 ^ n),
        Real.negMulLog (μ.real (((↑) : ℝ → Circle1) ''
          Set.Ico ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n)))) / (n : ℝ))
      Filter.atTop (nhds 0) →
    (∀ f : Circle1 → ℂ, Measurable f → ∀ lam : ℂ, lam ≠ 1 →
      (∀ᵐ x ∂μ, f (mulBy 2 x) = lam * f x) → ∀ᵐ x ∂μ, f x = 0) →
    ∀ k : ℕ, 0 < k → ¬ (2 ∣ k) → ¬ (3 ∣ k) →
    ¬ Filter.Tendsto (fun d : ℕ => ∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * (3 ^ d - 2 ^ d)) x ∂μ)
        Filter.atTop (nhds 0) →
    ∀ ε : ℝ, 0 < ε → ∀ L : ℕ, 1 ≤ L →
      ∃ a : ℕ, ∀ d : ℕ, a < d → d ≤ a + L →
        (∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * (3 ^ d - 2 ^ d)) x ∂μ).re ≤ ε

section Helpers

private lemma coe_injOn_Ico : Set.InjOn ((↑) : ℝ → Circle1) (Set.Ico (0 : ℝ) 1) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  intro x hx y hy hxy
  have hx' : x ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using hx
  have hy' : y ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using hy
  have h1 := congrArg (fun z : Circle1 => (AddCircle.equivIco (1 : ℝ) (0 : ℝ) z).1) hxy
  have hx_eq : (AddCircle.equivIco (1 : ℝ) (0 : ℝ) (x : Circle1)).1 = x := by
    change ((AddCircle.equivIco (1 : ℝ) (0 : ℝ)) ((AddCircle.equivIco (1 : ℝ) (0 : ℝ)).symm ⟨x, hx'⟩)).1 = x
    simp
  have hy_eq : (AddCircle.equivIco (1 : ℝ) (0 : ℝ) (y : Circle1)).1 = y := by
    change ((AddCircle.equivIco (1 : ℝ) (0 : ℝ)) ((AddCircle.equivIco (1 : ℝ) (0 : ℝ)).symm ⟨y, hy'⟩)).1 = y
    simp
  rw [hx_eq, hy_eq] at h1
  exact h1

private lemma coe_mem_dyadic_iff {n j : ℕ} (hj : j < 2 ^ n) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (r : Circle1) ∈ ((↑) : ℝ → Circle1) '' Set.Ico ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n) ↔
      (j : ℝ) / 2 ^ n ≤ r ∧ r < ((j : ℝ) + 1) / 2 ^ n := by
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  constructor
  · rintro ⟨s, ⟨hs0, hs1⟩, hsr⟩
    have hs_lo : 0 ≤ s := le_trans (by positivity) hs0
    have hs_hi : s < 1 := lt_of_lt_of_le hs1 (by
      rw [div_le_one hpos]
      have : (j : ℝ) + 1 ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hj
      simpa using this)
    have heq := coe_injOn_Ico ⟨hs_lo, hs_hi⟩ ⟨hr0, hr1⟩ hsr
    subst heq
    exact ⟨hs0, hs1⟩
  · intro hr
    exact ⟨r, hr, rfl⟩

private lemma dyadic_measurableSet (n j : ℕ) (hj : j < 2 ^ n) :
    MeasurableSet (((↑) : ℝ → Circle1) '' Set.Ico ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n)) := by
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have hlt : (j : ℝ) / 2 ^ n < ((j : ℝ) + 1) / 2 ^ n :=
    div_lt_div_of_pos_right (by linarith) hpos
  have heq : Set.Ico ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n) =
      {(j : ℝ) / 2 ^ n} ∪ Set.Ioo ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n) := by
    ext r; simp only [Set.mem_Ico, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩; rcases h1.eq_or_lt with rfl | hlt1
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt1, h2⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨le_rfl, hlt⟩
      · exact ⟨h1.le, h2⟩
  rw [heq, Set.image_union, Set.image_singleton]
  have _ := hj
  exact (measurableSet_singleton _).union (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).measurableSet

private lemma dyadic_disjoint {n j₁ j₂ : ℕ} (hj₁ : j₁ < 2 ^ n) (hj₂ : j₂ < 2 ^ n) (hne : j₁ ≠ j₂) :
    Disjoint (((↑) : ℝ → Circle1) '' Set.Ico ((j₁ : ℝ) / 2 ^ n) (((j₁ : ℝ) + 1) / 2 ^ n))
             (((↑) : ℝ → Circle1) '' Set.Ico ((j₂ : ℝ) / 2 ^ n) (((j₂ : ℝ) + 1) / 2 ^ n)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  let r := (AddCircle.equivIco (1 : ℝ) (0 : ℝ) x).1
  have hr0 : 0 ≤ r := (AddCircle.equivIco (1 : ℝ) (0 : ℝ) x).2.1
  have hr1 : r < 1 := by simpa using (AddCircle.equivIco (1 : ℝ) (0 : ℝ) x).2.2
  have hrc : (r : Circle1) = x := (AddCircle.equivIco (1 : ℝ) (0 : ℝ)).symm_apply_apply x
  rw [← hrc] at hx₁ hx₂
  obtain ⟨h1a, h1b⟩ := (coe_mem_dyadic_iff hj₁ hr0 hr1).mp hx₁
  obtain ⟨h2a, h2b⟩ := (coe_mem_dyadic_iff hj₂ hr0 hr1).mp hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ((j₁ : ℝ) + 1) / 2 ^ n ≤ (j₂ : ℝ) / 2 ^ n := by
      apply div_le_div_of_nonneg_right _ hpos.le
      exact_mod_cast hlt
    linarith
  · have : ((j₂ : ℝ) + 1) / 2 ^ n ≤ (j₁ : ℝ) / 2 ^ n := by
      apply div_le_div_of_nonneg_right _ hpos.le
      exact_mod_cast hgt
    linarith

private lemma dyadic_iUnion_univ (n : ℕ) :
    (⋃ j ∈ Finset.range (2 ^ n),
      ((↑) : ℝ → Circle1) '' Set.Ico ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n)) = Set.univ := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  ext x
  simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_univ, iff_true]
  let r := (AddCircle.equivIco (1 : ℝ) (0 : ℝ) x).1
  have hr0 : 0 ≤ r := (AddCircle.equivIco (1 : ℝ) (0 : ℝ) x).2.1
  have hr1 : r < 1 := by simpa using (AddCircle.equivIco (1 : ℝ) (0 : ℝ) x).2.2
  have hrc : (r : Circle1) = x := (AddCircle.equivIco (1 : ℝ) (0 : ℝ)).symm_apply_apply x
  let j : ℕ := Nat.floor (r * 2 ^ n)
  have hj_lt : j < 2 ^ n := by
    rw [Nat.floor_lt (by positivity)]
    have : r * (2 : ℝ) ^ n < 1 * (2 : ℝ) ^ n := mul_lt_mul_of_pos_right hr1 hpos
    simpa using this
  refine ⟨j, hj_lt, ?_⟩
  rw [← hrc, coe_mem_dyadic_iff hj_lt hr0 hr1]
  constructor
  · rw [div_le_iff₀ hpos]
    exact Nat.floor_le (by positivity)
  · rw [lt_div_iff₀ hpos]
    exact Nat.lt_floor_add_one (r * 2 ^ n)

private lemma dyadic_sum_eq_one (μ : Measure Circle1) [IsProbabilityMeasure μ] (n : ℕ) :
    ∑ j ∈ Finset.range (2 ^ n),
      μ.real (((↑) : ℝ → Circle1) '' Set.Ico ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n)) = 1 := by
  have hun := dyadic_iUnion_univ n
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (2 ^ n)) : Set ℕ)
      (fun j => ((↑) : ℝ → Circle1) '' Set.Ico ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n)) := by
    intro j₁ hj₁ j₂ hj₂ hne
    exact dyadic_disjoint (Finset.mem_range.mp hj₁) (Finset.mem_range.mp hj₂) hne
  have hm := measureReal_biUnion_finset hdisj (fun j hj => dyadic_measurableSet n j (Finset.mem_range.mp hj)) (μ := μ)
  rw [hun, probReal_univ] at hm
  exact hm.symm

private lemma dyadic_preimage_eq (m n j : ℕ) (hj : j < 2 ^ n) :
    mulBy (2 ^ m) ⁻¹'
      (((↑) : ℝ → Circle1) '' Set.Ico ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n)) =
    ⋃ q ∈ Finset.range (2 ^ m),
      ((↑) : ℝ → Circle1) ''
        Set.Ico (((q * 2 ^ n + j : ℕ) : ℝ) / 2 ^ (m + n)) ((((q * 2 ^ n + j : ℕ) : ℝ) + 1) / 2 ^ (m + n)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hpm : (0 : ℝ) < 2 ^ m := by positivity
  have hpn : (0 : ℝ) < 2 ^ n := by positivity
  have hpmn : (0 : ℝ) < 2 ^ (m + n) := by positivity
  ext x
  let r := (AddCircle.equivIco (1 : ℝ) (0 : ℝ) x).1
  have hr0 : 0 ≤ r := (AddCircle.equivIco (1 : ℝ) (0 : ℝ) x).2.1
  have hr1 : r < 1 := by simpa using (AddCircle.equivIco (1 : ℝ) (0 : ℝ) x).2.2
  have hrc : (r : Circle1) = x := (AddCircle.equivIco (1 : ℝ) (0 : ℝ)).symm_apply_apply x
  rw [← hrc]
  simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_range, mulBy]
  have hmul : (2 ^ m) • (r : Circle1) = (((2 : ℝ) ^ m * r : ℝ) : Circle1) := by
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    push_cast
    rfl
  rw [hmul]
  let q : ℕ := Nat.floor ((2 : ℝ) ^ m * r)
  have hq_lt : q < 2 ^ m := by
    rw [Nat.floor_lt (by positivity)]
    have : (2 : ℝ) ^ m * r < (2 : ℝ) ^ m * 1 := mul_lt_mul_of_pos_left hr1 hpm
    simpa using this
  let s : ℝ := (2 : ℝ) ^ m * r - (q : ℝ)
  have hs0 : 0 ≤ s := sub_nonneg.mpr (Nat.floor_le (by positivity))
  have hs1 : s < 1 := sub_lt_iff_lt_add.mpr (by linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ m * r)])
  have hcoe_s : (((2 : ℝ) ^ m * r : ℝ) : Circle1) = (s : Circle1) := by
    have heq : (2 : ℝ) ^ m * r = s + (q : ℝ) := by dsimp [s]; ring
    rw [heq]
    symm
    change QuotientAddGroup.mk s = QuotientAddGroup.mk (s + (q : ℝ))
    rw [QuotientAddGroup.eq]
    rw [show -s + (s + (q : ℝ)) = (q : ℝ) by ring]
    exact ⟨(q : ℤ), by simp⟩
  rw [hcoe_s, coe_mem_dyadic_iff hj hs0 hs1]
  constructor
  · intro ⟨hsa, hsb⟩
    refine ⟨q, hq_lt, ?_⟩
    have hidx : q * 2 ^ n + j < 2 ^ (m + n) := by
      have : (q + 1) * 2 ^ n ≤ 2 ^ m * 2 ^ n := Nat.mul_le_mul_right _ hq_lt
      rw [pow_add]
      nlinarith
    rw [coe_mem_dyadic_iff hidx hr0 hr1]
    have hpw : (2 : ℝ) ^ (m + n) = (2 : ℝ) ^ m * (2 : ℝ) ^ n := by rw [pow_add]
    constructor
    · rw [div_le_iff₀ hpmn]
      rw [div_le_iff₀ hpn] at hsa
      dsimp [s] at hsa
      push_cast
      rw [hpw]; nlinarith
    · rw [lt_div_iff₀ hpmn]
      rw [lt_div_iff₀ hpn] at hsb
      dsimp [s] at hsb
      push_cast
      rw [hpw]; nlinarith
  · rintro ⟨q', hq'_lt, hmem⟩
    have hidx : q' * 2 ^ n + j < 2 ^ (m + n) := by
      have : (q' + 1) * 2 ^ n ≤ 2 ^ m * 2 ^ n := Nat.mul_le_mul_right _ hq'_lt
      rw [pow_add]
      nlinarith
    obtain ⟨hra, hrb⟩ := (coe_mem_dyadic_iff hidx hr0 hr1).mp hmem
    have hpw : (2 : ℝ) ^ (m + n) = (2 : ℝ) ^ m * (2 : ℝ) ^ n := by rw [pow_add]
    have hlo : (q' : ℝ) + (j : ℝ) / 2 ^ n ≤ (2 : ℝ) ^ m * r := by
      rw [div_le_iff₀ hpmn] at hra
      have : ((q' : ℝ) + (j : ℝ) / 2 ^ n) * 2 ^ n = (q' : ℝ) * 2 ^ n + (j : ℝ) := by field_simp
      push_cast at hra
      rw [hpw] at hra
      nlinarith
    have hhi : (2 : ℝ) ^ m * r < (q' : ℝ) + ((j : ℝ) + 1) / 2 ^ n := by
      rw [lt_div_iff₀ hpmn] at hrb
      have : ((q' : ℝ) + ((j : ℝ) + 1) / 2 ^ n) * 2 ^ n = (q' : ℝ) * 2 ^ n + (j : ℝ) + 1 := by field_simp; ring
      push_cast at hrb
      rw [hpw] at hrb
      nlinarith
    have hj_hi : ((j : ℝ) + 1) / 2 ^ n ≤ 1 := by
      rw [div_le_one hpn]
      have : (j : ℝ) + 1 ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hj
      simpa using this
    have hqq' : q = q' := by
      rw [show q = Nat.floor ((2 : ℝ) ^ m * r) from rfl]
      exact (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith [show (0 : ℝ) ≤ (j : ℝ) / 2 ^ n by positivity],
        by linarith⟩
    subst hqq'
    dsimp [s]
    exact ⟨by linarith, by linarith⟩

private lemma dyadic_refine_eq (m n q : ℕ) (hq : q < 2 ^ m) :
    ((↑) : ℝ → Circle1) '' Set.Ico ((q : ℝ) / 2 ^ m) (((q : ℝ) + 1) / 2 ^ m) =
    ⋃ j ∈ Finset.range (2 ^ n),
      ((↑) : ℝ → Circle1) ''
        Set.Ico (((q * 2 ^ n + j : ℕ) : ℝ) / 2 ^ (m + n)) ((((q * 2 ^ n + j : ℕ) : ℝ) + 1) / 2 ^ (m + n)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hpm : (0 : ℝ) < 2 ^ m := by positivity
  have hpn : (0 : ℝ) < 2 ^ n := by positivity
  have hpmn : (0 : ℝ) < 2 ^ (m + n) := by positivity
  have hpw : (2 : ℝ) ^ (m + n) = (2 : ℝ) ^ m * (2 : ℝ) ^ n := by rw [pow_add]
  ext x
  let r := (AddCircle.equivIco (1 : ℝ) (0 : ℝ) x).1
  have hr0 : 0 ≤ r := (AddCircle.equivIco (1 : ℝ) (0 : ℝ) x).2.1
  have hr1 : r < 1 := by simpa using (AddCircle.equivIco (1 : ℝ) (0 : ℝ) x).2.2
  have hrc : (r : Circle1) = x := (AddCircle.equivIco (1 : ℝ) (0 : ℝ)).symm_apply_apply x
  rw [← hrc, coe_mem_dyadic_iff hq hr0 hr1]
  simp only [Set.mem_iUnion, Finset.mem_range]
  constructor
  · intro ⟨hra, hrb⟩
    let j : ℕ := Nat.floor ((2 : ℝ) ^ n * ((2 : ℝ) ^ m * r - (q : ℝ)))
    have ht0 : 0 ≤ (2 : ℝ) ^ m * r - (q : ℝ) := by
      rw [div_le_iff₀ hpm] at hra; linarith
    have ht1 : (2 : ℝ) ^ m * r - (q : ℝ) < 1 := by
      rw [lt_div_iff₀ hpm] at hrb; linarith
    have hj_lt : j < 2 ^ n := by
      rw [Nat.floor_lt (by positivity)]
      have : (2 : ℝ) ^ n * ((2 : ℝ) ^ m * r - (q : ℝ)) < (2 : ℝ) ^ n * 1 :=
        mul_lt_mul_of_pos_left ht1 hpn
      simpa using this
    have hidx : q * 2 ^ n + j < 2 ^ (m + n) := by
      have : (q + 1) * 2 ^ n ≤ 2 ^ m * 2 ^ n := Nat.mul_le_mul_right _ hq
      rw [pow_add]; nlinarith
    refine ⟨j, hj_lt, (coe_mem_dyadic_iff hidx hr0 hr1).mpr ⟨?_, ?_⟩⟩
    · rw [div_le_iff₀ hpmn]
      have hf := Nat.floor_le (show 0 ≤ (2 : ℝ) ^ n * ((2 : ℝ) ^ m * r - (q : ℝ)) by positivity)
      push_cast; rw [hpw]; nlinarith
    · rw [lt_div_iff₀ hpmn]
      have hf := Nat.lt_floor_add_one ((2 : ℝ) ^ n * ((2 : ℝ) ^ m * r - (q : ℝ)))
      push_cast; rw [hpw]; nlinarith
  · rintro ⟨j, hj, hmem⟩
    have hidx : q * 2 ^ n + j < 2 ^ (m + n) := by
      have : (q + 1) * 2 ^ n ≤ 2 ^ m * 2 ^ n := Nat.mul_le_mul_right _ hq
      rw [pow_add]; nlinarith
    obtain ⟨hra, hrb⟩ := (coe_mem_dyadic_iff hidx hr0 hr1).mp hmem
    constructor
    · rw [div_le_iff₀ hpm]
      rw [div_le_iff₀ hpmn] at hra
      push_cast at hra; rw [hpw] at hra
      have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      nlinarith
    · rw [lt_div_iff₀ hpm]
      rw [lt_div_iff₀ hpmn] at hrb
      push_cast at hrb; rw [hpw] at hrb
      have : (j : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast hj
      nlinarith

private lemma gibbs_le {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hsp : ∑ i ∈ s, p i = 1) (hsq : ∑ i ∈ s, q i = 1)
    (hac : ∀ i ∈ s, q i = 0 → p i = 0) :
    ∑ i ∈ s, Real.negMulLog (p i) ≤ ∑ i ∈ s, p i * (-Real.log (q i)) := by
  have hterm : ∀ i ∈ s, Real.negMulLog (p i) - p i * (-Real.log (q i)) ≤ q i - p i := by
    intro i hi
    rcases (hp i hi).eq_or_lt with h0 | hpos
    · rw [← h0]; simp [hq i hi]
    · have hqpos : 0 < q i := lt_of_le_of_ne (hq i hi) (Ne.symm fun h => hpos.ne' (hac i hi h))
      have hl : Real.log (q i / p i) ≤ q i / p i - 1 := Real.log_le_sub_one_of_pos (div_pos hqpos hpos)
      have hm := mul_le_mul_of_nonneg_left hl hpos.le
      rw [Real.log_div hqpos.ne' hpos.ne'] at hm
      have hcalc : p i * (q i / p i - 1) = q i - p i := by field_simp
      rw [hcalc] at hm
      change -(p i) * Real.log (p i) - p i * (-Real.log (q i)) ≤ q i - p i
      linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsq, hsp, sub_self] at hsum
  linarith

private lemma dyadic_entropy_nonneg (μ : Measure Circle1) [IsProbabilityMeasure μ] (n : ℕ) :
    0 ≤ ∑ j ∈ Finset.range (2 ^ n),
      Real.negMulLog (μ.real (((↑) : ℝ → Circle1) '' Set.Ico ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n))) := by
  refine Finset.sum_nonneg fun j _ => ?_
  exact Real.negMulLog_nonneg measureReal_nonneg ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)

private lemma dyadic_entropy_le_and_eq (μ : Measure Circle1) [IsProbabilityMeasure μ] (n : ℕ) :
    (∑ j ∈ Finset.range (2 ^ n),
      Real.negMulLog (μ.real (((↑) : ℝ → Circle1) '' Set.Ico ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n)))) ≤
        (n : ℝ) * Real.log 2 ∧
    ((∑ j ∈ Finset.range (2 ^ n),
      Real.negMulLog (μ.real (((↑) : ℝ → Circle1) '' Set.Ico ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n)))) =
        (n : ℝ) * Real.log 2 →
      ∀ j : ℕ, j < 2 ^ n →
        μ.real (((↑) : ℝ → Circle1) '' Set.Ico ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n)) = ((2 : ℝ) ^ n)⁻¹) := by
  let p : ℕ → ℝ := fun j => μ.real (((↑) : ℝ → Circle1) '' Set.Ico ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n))
  let q : ℝ := ((2 : ℝ) ^ n)⁻¹
  have hqpos : 0 < q := by positivity
  have hsp : ∑ j ∈ Finset.range (2 ^ n), p j = 1 := dyadic_sum_eq_one μ n
  have hsq : ∑ _j ∈ Finset.range (2 ^ n), q = 1 := by
    simp [q]
  have hlogq : -Real.log q = (n : ℝ) * Real.log 2 := by
    dsimp [q]; rw [Real.log_inv, neg_neg, Real.log_pow]
  have hterm : ∀ j ∈ Finset.range (2 ^ n), Real.negMulLog (p j) - p j * ((n : ℝ) * Real.log 2) ≤ q - p j := by
    intro j _
    rw [← hlogq]
    rcases (measureReal_nonneg (μ := μ)
      (s := ((↑) : ℝ → Circle1) '' Set.Ico ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n))).eq_or_lt with h0 | hpos
    · rw [show p j = 0 from h0.symm]; simp [hqpos.le]
    · have hl := Real.log_le_sub_one_of_pos (div_pos hqpos hpos)
      have hm := mul_le_mul_of_nonneg_left hl hpos.le
      rw [Real.log_div hqpos.ne' hpos.ne'] at hm
      have hcalc : p j * (q / p j - 1) = q - p j := by
        have hne : p j ≠ 0 := hpos.ne'
        field_simp
      rw [hcalc] at hm
      change -(p j) * Real.log (p j) - p j * (-Real.log q) ≤ q - p j
      linarith
  constructor
  · have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsp, one_mul, Finset.sum_sub_distrib, hsq, hsp, sub_self] at hsum
    linarith
  · intro heq j₀ hj₀
    by_contra hne
    have hlt₀ : Real.negMulLog (p j₀) - p j₀ * ((n : ℝ) * Real.log 2) < q - p j₀ := by
      rw [← hlogq]
      rcases (measureReal_nonneg (μ := μ)
        (s := ((↑) : ℝ → Circle1) '' Set.Ico ((j₀ : ℝ) / 2 ^ n) (((j₀ : ℝ) + 1) / 2 ^ n))).eq_or_lt with h0 | hpos
      · rw [show p j₀ = 0 from h0.symm]; simp [hqpos]
      · have hdiv_ne : q / p j₀ ≠ 1 := by
          intro h1; exact hne ((div_eq_one_iff_eq hpos.ne').mp h1).symm
        have hl := Real.log_lt_sub_one_of_pos (div_pos hqpos hpos) hdiv_ne
        have hm := mul_lt_mul_of_pos_left hl hpos
        rw [Real.log_div hqpos.ne' hpos.ne'] at hm
        have hcalc : p j₀ * (q / p j₀ - 1) = q - p j₀ := by
          have hne : p j₀ ≠ 0 := hpos.ne'
          field_simp
        rw [hcalc] at hm
        change -(p j₀) * Real.log (p j₀) - p j₀ * (-Real.log q) < q - p j₀
        linarith
    have hsum_lt := Finset.sum_lt_sum hterm ⟨j₀, Finset.mem_range.mpr hj₀, hlt₀⟩
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsp, one_mul, Finset.sum_sub_distrib, hsq, hsp, sub_self] at hsum_lt
    linarith

private lemma dyadic_entropy_subadd (μ : Measure Circle1) [IsProbabilityMeasure μ]
    (h₂ : MeasurePreserving (mulBy 2) μ μ) (m n : ℕ) :
    (∑ r ∈ Finset.range (2 ^ (m + n)),
      Real.negMulLog (μ.real (((↑) : ℝ → Circle1) '' Set.Ico ((r : ℝ) / 2 ^ (m + n)) (((r : ℝ) + 1) / 2 ^ (m + n))))) ≤
    (∑ q ∈ Finset.range (2 ^ m),
      Real.negMulLog (μ.real (((↑) : ℝ → Circle1) '' Set.Ico ((q : ℝ) / 2 ^ m) (((q : ℝ) + 1) / 2 ^ m)))) +
    (∑ j ∈ Finset.range (2 ^ n),
      Real.negMulLog (μ.real (((↑) : ℝ → Circle1) '' Set.Ico ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n)))) := by
  let cell (d k : ℕ) : Set Circle1 := ((↑) : ℝ → Circle1) '' Set.Ico ((k : ℝ) / 2 ^ d) (((k : ℝ) + 1) / 2 ^ d)
  let s := Finset.range (2 ^ m) ×ˢ Finset.range (2 ^ n)
  let p : ℕ × ℕ → ℝ := fun x => μ.real (cell (m + n) (x.1 * 2 ^ n + x.2))
  let a : ℕ → ℝ := fun q => μ.real (cell m q)
  let b : ℕ → ℝ := fun j => μ.real (cell n j)
  have hrow : ∀ q ∈ Finset.range (2 ^ m), ∑ j ∈ Finset.range (2 ^ n), p (q, j) = a q := by
    intro q hq
    have hq' := Finset.mem_range.mp hq
    have hun := dyadic_refine_eq m n q hq'
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (2 ^ n)) : Set ℕ) (fun j => cell (m + n) (q * 2 ^ n + j)) := by
      intro j₁ hj₁ j₂ hj₂ hne
      have h1 : q * 2 ^ n + j₁ < 2 ^ (m + n) := by
        have := Finset.mem_range.mp hj₁
        have : (q + 1) * 2 ^ n ≤ 2 ^ m * 2 ^ n := Nat.mul_le_mul_right _ hq'
        rw [pow_add]; nlinarith
      have h2 : q * 2 ^ n + j₂ < 2 ^ (m + n) := by
        have := Finset.mem_range.mp hj₂
        have : (q + 1) * 2 ^ n ≤ 2 ^ m * 2 ^ n := Nat.mul_le_mul_right _ hq'
        rw [pow_add]; nlinarith
      exact dyadic_disjoint h1 h2 (by omega)
    have hms : ∀ j ∈ Finset.range (2 ^ n), MeasurableSet (cell (m + n) (q * 2 ^ n + j)) := by
      intro j hj
      have := Finset.mem_range.mp hj
      have h1 : q * 2 ^ n + j < 2 ^ (m + n) := by
        have : (q + 1) * 2 ^ n ≤ 2 ^ m * 2 ^ n := Nat.mul_le_mul_right _ hq'
        rw [pow_add]; nlinarith
      exact dyadic_measurableSet (m + n) _ h1
    have h := measureReal_biUnion_finset hdisj hms (μ := μ)
    rw [← hun] at h
    exact h.symm
  have hcol : ∀ j ∈ Finset.range (2 ^ n), ∑ q ∈ Finset.range (2 ^ m), p (q, j) = b j := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hun := dyadic_preimage_eq m n j hj'
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (2 ^ m)) : Set ℕ) (fun q => cell (m + n) (q * 2 ^ n + j)) := by
      intro q₁ hq₁ q₂ hq₂ hne
      have hq1' := Finset.mem_range.mp hq₁
      have hq2' := Finset.mem_range.mp hq₂
      have h1 : q₁ * 2 ^ n + j < 2 ^ (m + n) := by
        have : (q₁ + 1) * 2 ^ n ≤ 2 ^ m * 2 ^ n := Nat.mul_le_mul_right _ hq1'
        rw [pow_add]; nlinarith
      have h2 : q₂ * 2 ^ n + j < 2 ^ (m + n) := by
        have : (q₂ + 1) * 2 ^ n ≤ 2 ^ m * 2 ^ n := Nat.mul_le_mul_right _ hq2'
        rw [pow_add]; nlinarith
      have hne' : q₁ * 2 ^ n + j ≠ q₂ * 2 ^ n + j := by
        intro heq
        have : q₁ * 2 ^ n = q₂ * 2 ^ n := by omega
        exact hne (Nat.eq_of_mul_eq_mul_right (by positivity) this)
      exact dyadic_disjoint h1 h2 hne'
    have hms : ∀ q ∈ Finset.range (2 ^ m), MeasurableSet (cell (m + n) (q * 2 ^ n + j)) := by
      intro q hq
      have hq' := Finset.mem_range.mp hq
      have h1 : q * 2 ^ n + j < 2 ^ (m + n) := by
        have : (q + 1) * 2 ^ n ≤ 2 ^ m * 2 ^ n := Nat.mul_le_mul_right _ hq'
        rw [pow_add]; nlinarith
      exact dyadic_measurableSet (m + n) _ h1
    have h := measureReal_biUnion_finset hdisj hms (μ := μ)
    rw [← hun] at h
    have hmp : MeasurePreserving (mulBy (2 ^ m)) μ μ := by
      have hp := h₂.iterate m
      unfold mulBy at hp ⊢
      rwa [smul_iterate] at hp
    have hinv : μ.real (mulBy (2 ^ m) ⁻¹' cell n j) = b j := by
      dsimp [b, Measure.real]
      rw [hmp.measure_preimage (dyadic_measurableSet n j hj').nullMeasurableSet]
    rw [hinv] at h
    exact h.symm
  have hreindex : ∑ r ∈ Finset.range (2 ^ (m + n)), Real.negMulLog (μ.real (cell (m + n) r)) =
      ∑ x ∈ s, Real.negMulLog (p x) := by
    refine Finset.sum_bij (fun r _ => (r / 2 ^ n, r % 2 ^ n)) ?_ ?_ ?_ ?_
    · intro r hr
      have hr' := Finset.mem_range.mp hr
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by
          rw [pow_add, mul_comm] at hr'
          exact Nat.div_lt_of_lt_mul hr'),
        Finset.mem_range.mpr (Nat.mod_lt r (Nat.pow_pos (by decide : 0 < 2)))⟩
    · intro r₁ _ r₂ _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp only at h1 h2
      have hd1 := Nat.div_add_mod r₁ (2 ^ n)
      have hd2 := Nat.div_add_mod r₂ (2 ^ n)
      rw [h1, h2] at hd1
      exact hd1.symm.trans hd2
    · intro ⟨q, j⟩ hmem
      have hq' := Finset.mem_range.mp (Finset.mem_product.mp hmem).1
      have hj' := Finset.mem_range.mp (Finset.mem_product.mp hmem).2
      have hlt : q * 2 ^ n + j < 2 ^ (m + n) := by
        have : (q + 1) * 2 ^ n ≤ 2 ^ m * 2 ^ n := Nat.mul_le_mul_right _ hq'
        rw [pow_add]; nlinarith
      refine ⟨q * 2 ^ n + j, Finset.mem_range.mpr hlt, ?_⟩
      apply Prod.ext
      · change (q * 2 ^ n + j) / 2 ^ n = q
        rw [mul_comm, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt hj', add_zero]
      · change (q * 2 ^ n + j) % 2 ^ n = j
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj']
    · intro r _
      change Real.negMulLog (μ.real (cell (m + n) r)) =
        Real.negMulLog (μ.real (cell (m + n) (r / 2 ^ n * 2 ^ n + r % 2 ^ n)))
      congr 3
      rw [mul_comm, Nat.div_add_mod]
  have hsp : ∑ x ∈ s, p x = 1 := by
    rw [Finset.sum_product, Finset.sum_congr rfl hrow]
    exact dyadic_sum_eq_one μ m
  have hsq : ∑ x ∈ s, a x.1 * b x.2 = 1 := by
    rw [Finset.sum_product]
    dsimp only
    have hinner : ∀ q ∈ Finset.range (2 ^ m), ∑ j ∈ Finset.range (2 ^ n), a q * b j = a q := fun q _ => by
      rw [← Finset.mul_sum, dyadic_sum_eq_one μ n, mul_one]
    rw [Finset.sum_congr rfl hinner]
    exact dyadic_sum_eq_one μ m
  have hac : ∀ x ∈ s, a x.1 * b x.2 = 0 → p x = 0 := by
    intro ⟨q, j⟩ hmem hz
    have hq' := Finset.mem_range.mp (Finset.mem_product.mp hmem).1
    have hj' := Finset.mem_range.mp (Finset.mem_product.mp hmem).2
    dsimp only at hz ⊢
    rcases mul_eq_zero.mp hz with ha0 | hb0
    · have hsub : cell (m + n) (q * 2 ^ n + j) ⊆ cell m q := by
        dsimp only [cell]
        rw [dyadic_refine_eq m n q hq']
        exact Set.subset_biUnion_of_mem (u := fun j' => ((↑) : ℝ → Circle1) ''
          Set.Ico (((q * 2 ^ n + j' : ℕ) : ℝ) / 2 ^ (m + n)) ((((q * 2 ^ n + j' : ℕ) : ℝ) + 1) / 2 ^ (m + n)))
          (Finset.mem_range.mpr hj')
      exact le_antisymm ((measureReal_mono hsub).trans_eq ha0) measureReal_nonneg
    · have hsub : cell (m + n) (q * 2 ^ n + j) ⊆ mulBy (2 ^ m) ⁻¹' cell n j := by
        dsimp only [cell]
        rw [dyadic_preimage_eq m n j hj']
        exact Set.subset_biUnion_of_mem (u := fun q' => ((↑) : ℝ → Circle1) ''
          Set.Ico (((q' * 2 ^ n + j : ℕ) : ℝ) / 2 ^ (m + n)) ((((q' * 2 ^ n + j : ℕ) : ℝ) + 1) / 2 ^ (m + n)))
          (Finset.mem_range.mpr hq')
      have hmp : MeasurePreserving (mulBy (2 ^ m)) μ μ := by
        have hp := h₂.iterate m
        unfold mulBy at hp ⊢
        rwa [smul_iterate] at hp
      have hpre0 : μ.real (mulBy (2 ^ m) ⁻¹' cell n j) = 0 := by
        dsimp [Measure.real]; rw [hmp.measure_preimage (dyadic_measurableSet n j hj').nullMeasurableSet]; exact hb0
      exact le_antisymm ((measureReal_mono hsub).trans_eq hpre0) measureReal_nonneg
  have hg := gibbs_le s p (fun x => a x.1 * b x.2)
    (fun _ _ => measureReal_nonneg)
    (fun _ _ => mul_nonneg measureReal_nonneg measureReal_nonneg)
    hsp hsq hac
  have hrhs : ∑ x ∈ s, p x * (-Real.log (a x.1 * b x.2)) =
      (∑ q ∈ Finset.range (2 ^ m), Real.negMulLog (a q)) +
      (∑ j ∈ Finset.range (2 ^ n), Real.negMulLog (b j)) := by
    have hsplit : ∀ x ∈ s, p x * (-Real.log (a x.1 * b x.2)) =
        p x * (-Real.log (a x.1)) + p x * (-Real.log (b x.2)) := by
      intro x hx
      rcases (measureReal_nonneg (μ := μ) (s := cell (m + n) (x.1 * 2 ^ n + x.2))).eq_or_lt with h0 | hpos
      · change p x * (-Real.log (a x.1 * b x.2)) = p x * (-Real.log (a x.1)) + p x * (-Real.log (b x.2))
        rw [show p x = 0 from h0.symm]; simp
      · have hne : a x.1 * b x.2 ≠ 0 := fun hz => hpos.ne' (hac x hx hz)
        rw [Real.log_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun q hq => ?_
      dsimp only
      rw [← Finset.sum_mul, hrow q hq]
      simp [Real.negMulLog]
    · rw [Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      dsimp only
      rw [← Finset.sum_mul, hcol j hj]
      simp [Real.negMulLog]
  rw [hreindex]
  exact hg.trans_eq hrhs

private lemma dyadic_entropy_mul_le (μ : Measure Circle1) [IsProbabilityMeasure μ]
    (h₂ : MeasurePreserving (mulBy 2) μ μ) (q m : ℕ) :
    (∑ r ∈ Finset.range (2 ^ (q * m)),
      Real.negMulLog (μ.real (((↑) : ℝ → Circle1) '' Set.Ico ((r : ℝ) / 2 ^ (q * m)) (((r : ℝ) + 1) / 2 ^ (q * m))))) ≤
    (q : ℝ) * ∑ r ∈ Finset.range (2 ^ m),
      Real.negMulLog (μ.real (((↑) : ℝ → Circle1) '' Set.Ico ((r : ℝ) / 2 ^ m) (((r : ℝ) + 1) / 2 ^ m))) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have heq : (q + 1) * m = q * m + m := by ring
    rw [heq]
    have hsub := dyadic_entropy_subadd μ h₂ (q * m) m
    push_cast
    linarith

private lemma fekete_dyadic_entropy (μ : Measure Circle1) [IsProbabilityMeasure μ]
    (h₂ : MeasurePreserving (mulBy 2) μ μ) :
    let H : ℕ → ℝ := fun n => ∑ j ∈ Finset.range (2 ^ n),
      Real.negMulLog (μ.real (((↑) : ℝ → Circle1) '' Set.Ico ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n)))
    let h : ℝ := ⨅ n : {n : ℕ // 1 ≤ n}, H n.1 / (n.1 : ℝ)
    0 ≤ h ∧ Filter.Tendsto (fun n : ℕ => H n / (n : ℝ)) Filter.atTop (nhds h) := by
  intro H h
  have hH_nn : ∀ n, 0 ≤ H n := fun n => dyadic_entropy_nonneg μ n
  have hH_bdd : BddBelow (Set.range fun n : {n : ℕ // 1 ≤ n} => H n.1 / (n.1 : ℝ)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (hH_nn n.1) (Nat.cast_nonneg _)⟩
  have hh_nn : 0 ≤ h := le_ciInf fun n => div_nonneg (hH_nn n.1) (Nat.cast_nonneg _)
  refine ⟨hh_nn, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  have hlt : h < h + ε / 2 := by linarith
  obtain ⟨⟨m, hm1⟩, hm_lt⟩ := exists_lt_of_ciInf_lt hlt
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ((m : ℝ) * Real.log 2) / ε)
  refine ⟨max N m, fun n hn => ?_⟩
  have hn_m : m ≤ n := le_trans (le_max_right N m) hn
  have hn_N : N ≤ n := le_trans (le_max_left N m) hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlo : h ≤ H n / (n : ℝ) := ciInf_le hH_bdd ⟨n, hn1⟩
  have hq_eq : n = (n / m) * m + n % m := by rw [mul_comm, Nat.div_add_mod]
  have hrem_lt : n % m < m := Nat.mod_lt n (by omega)
  have hHn : H n ≤ ((n / m : ℕ) : ℝ) * H m + ((n % m : ℕ) : ℝ) * Real.log 2 := by
    calc H n = H ((n / m) * m + n % m) := by rw [← hq_eq]
      _ ≤ H ((n / m) * m) + H (n % m) := dyadic_entropy_subadd μ h₂ _ _
      _ ≤ ((n / m : ℕ) : ℝ) * H m + ((n % m : ℕ) : ℝ) * Real.log 2 :=
          add_le_add (dyadic_entropy_mul_le μ h₂ (n / m) m) (dyadic_entropy_le_and_eq μ (n % m)).1
  have hdiv_le : H n / (n : ℝ) ≤ H m / (m : ℝ) + ((m : ℝ) * Real.log 2) / (n : ℝ) := by
    rw [div_le_iff₀ hn_pos]
    have h1 : ((n / m : ℕ) : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show (n / m) * m ≤ n by omega)
    have h2 : ((n % m : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrem_lt.le
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hcalc : (H m / (m : ℝ) + ((m : ℝ) * Real.log 2) / (n : ℝ)) * (n : ℝ) =
        ((n : ℝ) / (m : ℝ)) * H m + (m : ℝ) * Real.log 2 := by field_simp
    rw [hcalc]
    have h3 : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) := (le_div_iff₀ hm_pos).mpr h1
    nlinarith [hH_nn m]
  have herr_lt : ((m : ℝ) * Real.log 2) / (n : ℝ) < ε / 2 := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hN_lt : 2 * ((m : ℝ) * Real.log 2) / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn_N)
    rw [div_lt_iff₀ hε] at hN_lt
    rw [div_lt_iff₀ hn_pos]
    linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

private lemma volume_dyadic_eq (n j : ℕ) (hj : j < 2 ^ n) :
    (volume : Measure Circle1).real
      (((↑) : ℝ → Circle1) '' Set.Ico ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n)) = ((2 : ℝ) ^ n)⁻¹ := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  let cell (k : ℕ) : Set Circle1 := ((↑) : ℝ → Circle1) '' Set.Ico ((k : ℝ) / 2 ^ n) (((k : ℝ) + 1) / 2 ^ n)
  have hsame : ∀ k : ℕ, k < 2 ^ n → (volume : Measure Circle1) (cell k) = (volume : Measure Circle1) (cell 0) := by
    intro k hk
    have hshift : (fun x : Circle1 => x + (((k : ℝ) / 2 ^ n : ℝ) : Circle1)) '' cell 0 = cell k := by
      ext y
      constructor
      · rintro ⟨_, ⟨r, ⟨hr0, hr1⟩, rfl⟩, rfl⟩
        simp only [Nat.cast_zero, zero_div, zero_add] at hr0 hr1
        refine ⟨r + (k : ℝ) / 2 ^ n, ⟨by linarith,
          by linarith [show (1 : ℝ) / 2 ^ n + (k : ℝ) / 2 ^ n = ((k : ℝ) + 1) / 2 ^ n by ring]⟩, rfl⟩
      · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩
        refine ⟨((r - (k : ℝ) / 2 ^ n : ℝ) : Circle1),
          ⟨r - (k : ℝ) / 2 ^ n, ⟨by rw [Nat.cast_zero, zero_div]; linarith,
            by rw [Nat.cast_zero, zero_add]; linarith [show ((k : ℝ) + 1) / 2 ^ n - (k : ℝ) / 2 ^ n = 1 / 2 ^ n by ring]⟩, rfl⟩, ?_⟩
        · change (((r - (k : ℝ) / 2 ^ n) + (k : ℝ) / 2 ^ n : ℝ) : Circle1) = (r : Circle1)
          congr 1; ring
    have hinv := measure_preimage_add_right (volume : Measure Circle1) (-(((k : ℝ) / 2 ^ n : ℝ) : Circle1)) (cell 0)
    have hpre : (fun x : Circle1 => x + -(((k : ℝ) / 2 ^ n : ℝ) : Circle1)) ⁻¹' cell 0 = cell k := by
      rw [← hshift]
      ext y; constructor
      · intro hy; exact ⟨y - (((k : ℝ) / 2 ^ n : ℝ) : Circle1), hy, by abel⟩
      · rintro ⟨z, hz, rfl⟩; simpa using hz
    rw [← hpre]
    exact hinv
  have : IsProbabilityMeasure (volume : Measure Circle1) :=
    ⟨by simpa only [ENNReal.ofReal_one] using AddCircle.measure_univ (1 : ℝ)⟩
  have hsum := dyadic_sum_eq_one (volume : Measure Circle1) n
  have hreal_same : ∀ k ∈ Finset.range (2 ^ n), (volume : Measure Circle1).real (cell k) =
      (volume : Measure Circle1).real (cell 0) := by
    intro k hk; simp [Measure.real, hsame k (Finset.mem_range.mp hk)]
  rw [Finset.sum_congr rfl hreal_same] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum
  have h0 : (volume : Measure Circle1).real (cell 0) = ((2 : ℝ) ^ n)⁻¹ := by
    exact eq_inv_of_mul_eq_one_right hsum
  have hj' : (volume : Measure Circle1).real (cell j) = (volume : Measure Circle1).real (cell 0) :=
    hreal_same j (Finset.mem_range.mpr hj)
  rw [hj', h0]

private lemma eq_volume_of_dyadic_eq (μ : Measure Circle1) [IsProbabilityMeasure μ]
    (hdy : ∀ n j : ℕ, j < 2 ^ n →
      μ.real (((↑) : ℝ → Circle1) '' Set.Ico ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n)) = ((2 : ℝ) ^ n)⁻¹) :
    μ = volume := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hvol_prob : IsProbabilityMeasure (volume : Measure Circle1) :=
    ⟨by simpa only [ENNReal.ofReal_one] using AddCircle.measure_univ (1 : ℝ)⟩
  have hint_eq : ∀ g : Circle1 → ℝ, Continuous g → (∫ x, g x ∂μ) = ∫ x, g x ∂(volume : Measure Circle1) := by
    intro g hg
    refine le_antisymm ?_ ?_ <;> refine le_of_forall_pos_le_add fun ε hε => ?_
    all_goals
      have huc := CompactSpace.uniformContinuous_of_continuous hg
      rw [Metric.uniformContinuous_iff] at huc
      obtain ⟨δ, hδ, hδ_app⟩ := huc (ε / 2) (by linarith)
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
      have h2n_gt : (1 : ℝ) / (2 : ℝ) ^ n < δ := by
        have hpow : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
        have : 1 / δ < (2 : ℝ) ^ n := lt_trans hn hpow
        exact (div_lt_iff₀ (by positivity)).mpr (by rw [div_lt_iff₀ hδ] at this; linarith)
      let cell (j : ℕ) : Set Circle1 := ((↑) : ℝ → Circle1) '' Set.Ico ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n)
      let s : Circle1 → ℝ := fun x => ∑ j ∈ Finset.range (2 ^ n),
        (cell j).indicator (fun _ => g ((((j : ℝ) / 2 ^ n : ℝ) : Circle1))) x
      have hs_int : ∀ ν : Measure Circle1, IsProbabilityMeasure ν → Integrable s ν := by
        intro ν _
        exact integrable_finsetSum _ fun j hj =>
          (integrable_const _).indicator (dyadic_measurableSet n j (Finset.mem_range.mp hj))
      have hs_eq : (∫ x, s x ∂μ) = ∫ x, s x ∂(volume : Measure Circle1) := by
        have hcalc : ∀ ν : Measure Circle1, IsProbabilityMeasure ν →
            (∫ x, s x ∂ν) = ∑ j ∈ Finset.range (2 ^ n), g ((((j : ℝ) / 2 ^ n : ℝ) : Circle1)) * ν.real (cell j) := by
          intro ν _
          dsimp [s]
          rw [integral_finsetSum _ fun j hj =>
            (integrable_const _).indicator (dyadic_measurableSet n j (Finset.mem_range.mp hj))]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [integral_indicator (dyadic_measurableSet n j (Finset.mem_range.mp hj)), setIntegral_const, smul_eq_mul, mul_comm]
        rw [hcalc μ inferInstance, hcalc volume hvol_prob]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hdy n j (Finset.mem_range.mp hj), volume_dyadic_eq n j (Finset.mem_range.mp hj)]
      have hdiff : ∀ x : Circle1, |g x - s x| ≤ ε / 2 := by
        intro x
        have hmem_ex : x ∈ ⋃ j ∈ Finset.range (2 ^ n), cell j := by rw [dyadic_iUnion_univ n]; trivial
        obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hmem_ex
        have hsx : s x = g ((((j : ℝ) / 2 ^ n : ℝ) : Circle1)) := by
          dsimp [s]
          rw [Finset.sum_eq_single j]
          · simp [Set.indicator_of_mem hxj]
          · intro k hk hne
            have hdisj := dyadic_disjoint (Finset.mem_range.mp hj) (Finset.mem_range.mp hk) hne.symm
            exact Set.indicator_of_notMem (Set.disjoint_left.mp hdisj hxj) _
          · intro h; exact absurd hj h
        rw [hsx]
        obtain ⟨r, ⟨hr0, hr1⟩, rfl⟩ := hxj
        have hd : dist (r : Circle1) ((((j : ℝ) / 2 ^ n : ℝ) : Circle1)) < δ := by
          have h1 : dist (r : Circle1) ((((j : ℝ) / 2 ^ n : ℝ) : Circle1)) ≤ |r - (j : ℝ) / 2 ^ n| := by
            have hmk : ‖((r - (j : ℝ) / 2 ^ n : ℝ) : Circle1)‖ ≤ ‖r - (j : ℝ) / 2 ^ n‖ :=
              QuotientAddGroup.norm_mk_le_norm
            simpa [dist_eq_norm, Real.norm_eq_abs] using hmk
          have h2 : |r - (j : ℝ) / 2 ^ n| < (1 : ℝ) / (2 : ℝ) ^ n := by
            rw [abs_of_nonneg (sub_nonneg.mpr hr0)]
            linarith [show ((j : ℝ) + 1) / 2 ^ n - (j : ℝ) / 2 ^ n = 1 / 2 ^ n by ring]
          exact lt_of_le_of_lt (h1.trans h2.le) h2n_gt
        exact (hδ_app hd).le
      have hbound : ∀ ν : Measure Circle1, IsProbabilityMeasure ν →
          |(∫ x, g x ∂ν) - (∫ x, s x ∂ν)| ≤ ε / 2 := by
        intro ν _
        have hg_int : Integrable g ν := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [← integral_sub hg_int (hs_int ν inferInstance)]
        calc |∫ x, (g x - s x) ∂ν| ≤ ∫ x, |g x - s x| ∂ν := abs_integral_le_integral_abs
          _ ≤ ∫ _, (ε / 2) ∂ν := integral_mono ((hg_int.sub (hs_int ν inferInstance)).abs) (integrable_const _) hdiff
          _ = ε / 2 := by simp [probReal_univ]
      have h1 := hbound μ inferInstance
      have h2 := hbound volume hvol_prob
      rw [abs_le] at h1 h2
      linarith
  have hopen : ∀ U : Set Circle1, IsOpen U → μ U = (volume : Measure Circle1) U := by
    intro U hU
    by_cases hUc : Uᶜ.Nonempty
    · let g (k : ℕ) (x : Circle1) : ℝ := min 1 ((k : ℝ) * Metric.infDist x Uᶜ)
      have hg_cont : ∀ k, Continuous (g k) := fun k =>
        continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt Uᶜ))
      have hg_nn : ∀ k x, 0 ≤ g k x := fun k x => le_min zero_le_one (mul_nonneg (Nat.cast_nonneg k) Metric.infDist_nonneg)
      have hg_mono : Monotone (fun k x => ENNReal.ofReal (g k x)) := by
        intro k₁ k₂ hk x
        apply ENNReal.ofReal_le_ofReal
        exact min_le_min_left 1 (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) Metric.infDist_nonneg)
      have hg_sup : ∀ x : Circle1, (⨆ k : ℕ, ENNReal.ofReal (g k x)) = U.indicator 1 x := by
        intro x
        by_cases hx : x ∈ U
        · have hd_pos : 0 < Metric.infDist x Uᶜ :=
            (hU.isClosed_compl.notMem_iff_infDist_pos hUc).mp (not_not.mpr hx)
          rw [Set.indicator_of_mem hx, Pi.one_apply]
          apply le_antisymm
          · exact iSup_le fun k => by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
          · obtain ⟨k, hk⟩ := exists_nat_gt (1 / Metric.infDist x Uᶜ)
            refine le_trans ?_ (le_iSup (fun k => ENNReal.ofReal (g k x)) k)
            have hge : 1 ≤ (k : ℝ) * Metric.infDist x Uᶜ := by
              have := (div_lt_iff₀ hd_pos).mp hk; linarith
            simp [g, min_eq_left hge]
        · have hd0 : Metric.infDist x Uᶜ = 0 := Metric.infDist_zero_of_mem (show x ∈ Uᶜ from hx)
          simp [g, hd0, Set.indicator_of_notMem hx]
      have hlint : ∀ ν : Measure Circle1, IsProbabilityMeasure ν →
          ∫⁻ x, U.indicator 1 x ∂ν = ν U := fun ν _ => lintegral_indicator_one hU.measurableSet
      have heq_k : ∀ k : ℕ, (∫⁻ x, ENNReal.ofReal (g k x) ∂μ) = ∫⁻ x, ENNReal.ofReal (g k x) ∂(volume : Measure Circle1) := by
        intro k
        have hi : ∀ ν : Measure Circle1, IsProbabilityMeasure ν →
            (∫⁻ x, ENNReal.ofReal (g k x) ∂ν) = ENNReal.ofReal (∫ x, g k x ∂ν) := by
          intro ν _
          exact (ofReal_integral_eq_lintegral_ofReal
            ((hg_cont k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (ae_of_all _ (hg_nn k))).symm
        rw [hi μ inferInstance, hi volume hvol_prob, hint_eq (g k) (hg_cont k)]
      rw [← hlint μ inferInstance, ← hlint volume hvol_prob]
      simp_rw [← hg_sup]
      rw [lintegral_iSup (fun k => (hg_cont k).measurable.ennreal_ofReal) hg_mono,
          lintegral_iSup (fun k => (hg_cont k).measurable.ennreal_ofReal) hg_mono]
      exact iSup_congr heq_k
    · have hUuniv : U = Set.univ := by rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hUc; exact hUc
      rw [hUuniv, measure_univ, measure_univ]
  refine ext_of_generate_finite {U : Set Circle1 | IsOpen U}
    (BorelSpace.measurable_eq (α := Circle1)) (fun U (hU : IsOpen U) V (hV : IsOpen V) _ => hU.inter hV)
    (fun U hU => hopen U hU) (by simp)

private lemma strict_dyadic_entropy_of_singular (μ : Measure Circle1) [IsProbabilityMeasure μ]
    (hsing : μ ⟂ₘ volume) :
    ∃ n : ℕ, 1 ≤ n ∧
      (∑ j ∈ Finset.range (2 ^ n),
        Real.negMulLog (μ.real (((↑) : ℝ → Circle1) '' Set.Ico ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n)))) <
        (n : ℝ) * Real.log 2 := by
  by_contra h
  push Not at h
  have hdy : ∀ n j : ℕ, j < 2 ^ n →
      μ.real (((↑) : ℝ → Circle1) '' Set.Ico ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n)) = ((2 : ℝ) ^ n)⁻¹ := by
    intro n j hj
    rcases n.eq_zero_or_pos with rfl | hpos
    · have hj0 : j = 0 := by omega
      subst hj0
      have h1 := dyadic_sum_eq_one μ 0
      simp only [pow_zero, Finset.range_one, Finset.sum_singleton] at h1
      simpa only [pow_zero, inv_one] using h1
    · have ⟨hle, heq_imp⟩ := dyadic_entropy_le_and_eq μ n
      exact heq_imp (le_antisymm hle (h n hpos)) j hj
  have hμeq : μ = volume := eq_volume_of_dyadic_eq μ hdy
  subst hμeq
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hprob : IsProbabilityMeasure (volume : Measure Circle1) :=
    ⟨by simpa only [ENNReal.ofReal_one] using AddCircle.measure_univ (1 : ℝ)⟩
  obtain ⟨S, _, hS1, hS2⟩ := hsing
  have hzero : (volume : Measure Circle1) Set.univ = 0 :=
    le_antisymm (calc (volume : Measure Circle1) Set.univ = volume (S ∪ Sᶜ) := by rw [Set.union_compl_self]
      _ ≤ volume S + volume Sᶜ := measure_union_le S Sᶜ
      _ = 0 := by rw [hS1, hS2, add_zero]) bot_le
  exact one_ne_zero ((measure_univ (μ := (volume : Measure Circle1))).symm.trans hzero)

private lemma ae_const_of_ae_inv_ergodic {μ : Measure Circle1} [IsProbabilityMeasure μ]
    {T : Circle1 → Circle1} (he : Ergodic T μ) {g : Circle1 → ℝ} (hg : Measurable g)
    (hinv : ∀ᵐ x ∂μ, g (T x) = g x) :
    ∃ c : ℝ, ∀ᵐ x ∂μ, g x = c := by
  let S : Set ℝ := {t : ℝ | μ {x | g x ≤ t} = 1}
  have hdich : ∀ t : ℝ, μ {x | g x ≤ t} = 0 ∨ μ {x | g x ≤ t}ᶜ = 0 := by
    intro t
    have hm : MeasurableSet {x : Circle1 | g x ≤ t} := measurableSet_Iic.preimage hg
    have hae : T ⁻¹' {x | g x ≤ t} =ᵐ[μ] {x | g x ≤ t} := by
      filter_upwards [hinv] with x hx
      apply propext; change g (T x) ≤ t ↔ g x ≤ t; rw [hx]
    have h01 := he.quasiErgodic.ae_empty_or_univ₀ hm.nullMeasurableSet hae
    simpa [ae_eq_empty, ae_eq_univ] using h01
  have hS_ne : S.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have h0 : ∀ n : ℕ, μ {x | g x ≤ (n : ℝ)} = 0 := by
      intro n
      rcases hdich n with h | h
      · exact h
      · have h1 : μ {x | g x ≤ (n : ℝ)} = 1 := by
          have := prob_compl_eq_zero_iff (measurableSet_Iic.preimage hg) |>.mp h; exact this
        have : (n : ℝ) ∈ S := h1
        rw [hne] at this; exact False.elim this
    have hun : (⋃ n : ℕ, {x : Circle1 | g x ≤ (n : ℝ)}) = Set.univ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact exists_nat_ge (g x)
    have : μ Set.univ = 0 := by rw [← hun]; exact measure_iUnion_null h0
    exact one_ne_zero (measure_univ.symm.trans this)
  have hS_bdd : BddBelow S := by
    by_contra hnb
    have h1 : ∀ n : ℕ, μ {x | g x ≤ -(n : ℝ)} = 1 := by
      intro n
      obtain ⟨t, htS, htle⟩ := not_bddBelow_iff.mp hnb (-(n : ℝ))
      have hle : μ {x | g x ≤ t} ≤ μ {x | g x ≤ -(n : ℝ)} :=
        measure_mono fun x hx => le_trans hx htle.le
      exact le_antisymm prob_le_one (by rw [← htS]; exact hle)
    have hanti : Antitone (fun n : ℕ => {x : Circle1 | g x ≤ -(n : ℝ)}) := by
      intro a b hab x hx; simp only [Set.mem_ofPred_eq] at hx ⊢
      have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab; linarith
    have hinter : (⋂ n : ℕ, {x : Circle1 | g x ≤ -(n : ℝ)}) = ∅ := by
      ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      push Not
      obtain ⟨n, hn⟩ := exists_nat_gt (-g x)
      exact ⟨n, by linarith⟩
    have hmeas := hanti.measure_iInter (fun n => (measurableSet_Iic.preimage hg).nullMeasurableSet) ⟨0, measure_ne_top μ _⟩
    rw [hinter, measure_empty] at hmeas
    simp_rw [h1] at hmeas
    exact zero_ne_one (hmeas.trans (by simp))
  let c : ℝ := sInf S
  refine ⟨c, ?_⟩
  have hhi : ∀ᵐ x ∂μ, g x ≤ c := by
    have hseq : ∀ n : ℕ, μ {x | c + 1 / ((n : ℝ) + 1) < g x} = 0 := by
      intro n
      obtain ⟨t, htS, hlt⟩ := Real.lt_sInf_add_pos hS_ne (show 0 < 1 / ((n : ℝ) + 1) by positivity)
      have hsub : {x : Circle1 | c + 1 / ((n : ℝ) + 1) < g x} ⊆ {x | g x ≤ t}ᶜ := by
        intro x hx; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hx ⊢; linarith
      have hc0 : μ {x | g x ≤ t}ᶜ = 0 := (prob_compl_eq_zero_iff (measurableSet_Iic.preimage hg)).mpr htS
      exact measure_mono_null hsub hc0
    have hun : {x : Circle1 | c < g x} = ⋃ n : ℕ, {x : Circle1 | c + 1 / ((n : ℝ) + 1) < g x} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (g x - c))
        refine ⟨n, ?_⟩
        have hpos : 0 < g x - c := sub_pos.mpr hx
        have : 1 / ((n : ℝ) + 1) < g x - c := by
          rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ hpos).mp hn; linarith
        linarith
      · rintro ⟨n, hn⟩
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [Filter.Eventually, show {x | g x ≤ c} = {x | c < g x}ᶜ by ext x; simp]
    rw [mem_ae_iff, compl_compl, hun]
    exact measure_iUnion_null hseq
  have hlo : ∀ᵐ x ∂μ, c ≤ g x := by
    have hseq : ∀ n : ℕ, μ {x | g x ≤ c - 1 / ((n : ℝ) + 1)} = 0 := by
      intro n
      rcases hdich (c - 1 / ((n : ℝ) + 1)) with h0 | hc0
      · exact h0
      · have h1 : μ {x | g x ≤ c - 1 / ((n : ℝ) + 1)} = 1 :=
          (prob_compl_eq_zero_iff (measurableSet_Iic.preimage hg)).mp hc0
        have hle : c ≤ c - 1 / ((n : ℝ) + 1) := csInf_le hS_bdd h1
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    have hun : {x : Circle1 | g x < c} = ⋃ n : ℕ, {x : Circle1 | g x ≤ c - 1 / ((n : ℝ) + 1)} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (c - g x))
        refine ⟨n, ?_⟩
        have hpos : 0 < c - g x := sub_pos.mpr hx
        have : 1 / ((n : ℝ) + 1) < c - g x := by
          rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ hpos).mp hn; linarith
        linarith
      · rintro ⟨n, hn⟩
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [Filter.Eventually, show {x | c ≤ g x} = {x | g x < c}ᶜ by ext x; simp]
    rw [mem_ae_iff, compl_compl, hun]
    exact measure_iUnion_null hseq
  filter_upwards [hhi, hlo] with x h1 h2
  exact le_antisymm h1 h2

private lemma eigenfunction_rigidity (μ : Measure Circle1) [IsProbabilityMeasure μ]
    (h₂ : MeasurePreserving (mulBy 2) μ μ) (h₃ : MeasurePreserving (mulBy 3) μ μ)
    (he₂ : Ergodic (mulBy 2) μ)
    {f : Circle1 → ℂ} (hf : Measurable f) {lam : ℂ} (hlam : lam ≠ 1)
    (heig : ∀ᵐ x ∂μ, f (mulBy 2 x) = lam * f x)
    (hne : ¬ (∀ᵐ x ∂μ, f x = 0)) :
    ∃ g : Circle1 → ℂ, Measurable g ∧ (∀ᵐ x ∂μ, ‖g x‖ = 1) ∧ (∫ x, g x ∂μ) = 0 ∧
      ∃ eta : ℂ, ‖lam‖ = 1 ∧ ‖eta‖ = 1 ∧
        (∀ᵐ x ∂μ, g (mulBy 2 x) = lam * g x) ∧ (∀ᵐ x ∂μ, g (mulBy 3 x) = eta * g x) := by
  have heig_it : ∀ m : ℕ, ∀ᵐ x ∂μ, f (mulBy (2 ^ m) x) = lam ^ m * f x := by
    intro m
    induction m with
    | zero => filter_upwards with x; simp [mulBy]
    | succ m ih =>
      have hpull : ∀ᵐ x ∂μ, f (mulBy 2 (mulBy (2 ^ m) x)) = lam * f (mulBy (2 ^ m) x) := by
        have hmp : MeasurePreserving (mulBy (2 ^ m)) μ μ := by
          have hp := h₂.iterate m; unfold mulBy at hp ⊢; rwa [smul_iterate] at hp
        exact hmp.quasiMeasurePreserving.ae heig
      filter_upwards [ih, hpull] with x hx1 hx2
      have hcomp : mulBy (2 ^ (m + 1)) x = mulBy 2 (mulBy (2 ^ m) x) := by
        simp only [mulBy, pow_succ, smul_smul]; rw [mul_comm]
      rw [hcomp, hx2, hx1, pow_succ]; ring
  have hnorm_lam : ‖lam‖ = 1 := by
    by_contra hne1
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · have hzero : ∀ k : ℕ, μ {x | 1 / ((k : ℝ) + 1) ≤ ‖f x‖} = 0 := by
        intro k
        let A := {x : Circle1 | 1 / ((k : ℝ) + 1) ≤ ‖f x‖}
        have hAm : MeasurableSet A := measurableSet_Ici.preimage hf.norm
        have hlim : Filter.Tendsto (fun m : ℕ => μ {x | 1 / ((k : ℝ) + 1) ≤ ‖lam‖ ^ m * ‖f x‖})
            Filter.atTop (nhds (μ (⋂ m : ℕ, {x | 1 / ((k : ℝ) + 1) ≤ ‖lam‖ ^ m * ‖f x‖}))) := by
          refine tendsto_measure_iInter_atTop (fun m => (measurableSet_Ici.preimage (measurable_const.mul hf.norm)).nullMeasurableSet) ?_ ⟨0, measure_ne_top μ _⟩
          intro a b hab x hx; simp only [Set.mem_ofPred_eq] at hx ⊢
          have : ‖lam‖ ^ b ≤ ‖lam‖ ^ a := pow_le_pow_of_le_one (norm_nonneg _) hlt.le hab
          exact le_trans hx (mul_le_mul_of_nonneg_right this (norm_nonneg _))
        have hconst : ∀ m : ℕ, μ {x | 1 / ((k : ℝ) + 1) ≤ ‖lam‖ ^ m * ‖f x‖} = μ A := by
          intro m
          have hmp : MeasurePreserving (mulBy (2 ^ m)) μ μ := by
            have hp := h₂.iterate m; unfold mulBy at hp ⊢; rwa [smul_iterate] at hp
          have hae : {x | 1 / ((k : ℝ) + 1) ≤ ‖lam‖ ^ m * ‖f x‖} =ᵐ[μ] mulBy (2 ^ m) ⁻¹' A := by
            filter_upwards [heig_it m] with x hx
            apply propext; change 1 / ((k : ℝ) + 1) ≤ ‖lam‖ ^ m * ‖f x‖ ↔ 1 / ((k : ℝ) + 1) ≤ ‖f (mulBy (2 ^ m) x)‖
            rw [hx, norm_mul, norm_pow]
          rw [measure_congr hae, hmp.measure_preimage hAm.nullMeasurableSet]
        have hinter : (⋂ m : ℕ, {x : Circle1 | 1 / ((k : ℝ) + 1) ≤ ‖lam‖ ^ m * ‖f x‖}) = ∅ := by
          ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; push Not
          have ht : Filter.Tendsto (fun m : ℕ => ‖lam‖ ^ m * ‖f x‖) Filter.atTop (nhds 0) := by
            simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt).mul_const ‖f x‖
          exact (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity))).exists
        rw [hinter, measure_empty] at hlim
        simp_rw [hconst] at hlim
        exact tendsto_nhds_unique tendsto_const_nhds hlim
      have hun : {x : Circle1 | f x ≠ 0} = ⋃ k : ℕ, {x | 1 / ((k : ℝ) + 1) ≤ ‖f x‖} := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, ne_eq, ← norm_pos_iff]
        constructor
        · intro hx
          obtain ⟨k, hk⟩ := exists_nat_gt (1 / ‖f x‖)
          exact ⟨k, by rw [div_le_iff₀ (by positivity)]; have := (div_lt_iff₀ hx).mp hk; linarith⟩
        · rintro ⟨k, hk⟩; exact lt_of_lt_of_le (by positivity) hk
      apply hne; rw [Filter.Eventually, mem_ae_iff]
      change μ {x | f x ≠ 0} = 0
      rw [hun]; exact measure_iUnion_null hzero
    · have hzero : ∀ k : ℕ, μ {x | 0 < ‖f x‖ ∧ ‖f x‖ ≤ (k : ℝ) + 1} = 0 := by
        intro k
        let A := {x : Circle1 | 0 < ‖f x‖ ∧ ‖f x‖ ≤ (k : ℝ) + 1}
        have hAm : MeasurableSet A := (measurableSet_Ioi.preimage hf.norm).inter (measurableSet_Iic.preimage hf.norm)
        have hlim : Filter.Tendsto (fun m : ℕ => μ {x | 0 < ‖f x‖ ∧ ‖lam‖ ^ m * ‖f x‖ ≤ (k : ℝ) + 1})
            Filter.atTop (nhds (μ (⋂ m : ℕ, {x | 0 < ‖f x‖ ∧ ‖lam‖ ^ m * ‖f x‖ ≤ (k : ℝ) + 1}))) := by
          refine tendsto_measure_iInter_atTop
            (fun m => ((measurableSet_Ioi.preimage hf.norm).inter
              (measurableSet_Iic.preimage (measurable_const.mul hf.norm))).nullMeasurableSet) ?_
            ⟨0, measure_ne_top μ _⟩
          intro a b hab x ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          have : ‖lam‖ ^ a ≤ ‖lam‖ ^ b := pow_le_pow_right₀ hgt.le hab
          exact le_trans (mul_le_mul_of_nonneg_right this (norm_nonneg _)) h2
        have hconst : ∀ m : ℕ, μ {x | 0 < ‖f x‖ ∧ ‖lam‖ ^ m * ‖f x‖ ≤ (k : ℝ) + 1} = μ A := by
          intro m
          have hmp : MeasurePreserving (mulBy (2 ^ m)) μ μ := by
            have hp := h₂.iterate m; unfold mulBy at hp ⊢; rwa [smul_iterate] at hp
          have hlp : 0 < ‖lam‖ ^ m := by positivity
          have hae : {x | 0 < ‖f x‖ ∧ ‖lam‖ ^ m * ‖f x‖ ≤ (k : ℝ) + 1} =ᵐ[μ] mulBy (2 ^ m) ⁻¹' A := by
            filter_upwards [heig_it m] with x hx
            apply propext
            change (0 < ‖f x‖ ∧ ‖lam‖ ^ m * ‖f x‖ ≤ (k : ℝ) + 1) ↔
              (0 < ‖f (mulBy (2 ^ m) x)‖ ∧ ‖f (mulBy (2 ^ m) x)‖ ≤ (k : ℝ) + 1)
            rw [hx, norm_mul, norm_pow, mul_pos_iff_of_pos_left hlp]
          rw [measure_congr hae, hmp.measure_preimage hAm.nullMeasurableSet]
        have hinter : (⋂ m : ℕ, {x : Circle1 | 0 < ‖f x‖ ∧ ‖lam‖ ^ m * ‖f x‖ ≤ (k : ℝ) + 1}) = ∅ := by
          ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; push Not
          by_cases hx : 0 < ‖f x‖
          · have ht : Filter.Tendsto (fun m : ℕ => ‖lam‖ ^ m * ‖f x‖) Filter.atTop Filter.atTop :=
              (tendsto_pow_atTop_atTop_of_one_lt hgt).atTop_mul_const hx
            obtain ⟨m, hm⟩ := (ht.eventually (eventually_gt_atTop ((k : ℝ) + 1))).exists
            exact ⟨m, fun _ => hm⟩
          · exact ⟨0, fun h => absurd h hx⟩
        rw [hinter, measure_empty] at hlim
        simp_rw [hconst] at hlim
        exact tendsto_nhds_unique tendsto_const_nhds hlim
      have hun : {x : Circle1 | f x ≠ 0} = ⋃ k : ℕ, {x | 0 < ‖f x‖ ∧ ‖f x‖ ≤ (k : ℝ) + 1} := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, ne_eq, ← norm_pos_iff]
        constructor
        · intro hx
          obtain ⟨k, hk⟩ := exists_nat_ge ‖f x‖
          exact ⟨k, hx, by linarith⟩
        · rintro ⟨_, hx, _⟩; exact hx
      apply hne; rw [Filter.Eventually, mem_ae_iff]
      change μ {x | f x ≠ 0} = 0
      rw [hun]; exact measure_iUnion_null hzero
  have hnorm_inv : ∀ᵐ x ∂μ, ‖f (mulBy 2 x)‖ = ‖f x‖ := by
    filter_upwards [heig] with x hx; rw [hx, norm_mul, hnorm_lam, one_mul]
  obtain ⟨c, hc⟩ := ae_const_of_ae_inv_ergodic he₂ hf.norm hnorm_inv
  have hc_pos : 0 < c := by
    by_contra hle
    push Not at hle
    apply hne
    filter_upwards [hc] with x hx
    have : ‖f x‖ = 0 := le_antisymm (hx.le.trans hle) (norm_nonneg _)
    exact norm_eq_zero.mp this
  let g : Circle1 → ℂ := fun x => ((c : ℂ)⁻¹) * f x
  have hg_meas : Measurable g := measurable_const.mul hf
  have hg_norm : ∀ᵐ x ∂μ, ‖g x‖ = 1 := by
    filter_upwards [hc] with x hx
    dsimp [g]; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, hx,
      inv_mul_cancel₀ hc_pos.ne']
  have hg_eig : ∀ᵐ x ∂μ, g (mulBy 2 x) = lam * g x := by
    filter_upwards [heig] with x hx
    dsimp [g]; rw [hx]; ring
  have hg_int_zero : (∫ x, g x ∂μ) = 0 := by
    have hgi : Integrable g μ := by
      refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 ?_
      filter_upwards [hg_norm] with x hx; rw [hx]
    have hshift : (∫ x, g (mulBy 2 x) ∂μ) = ∫ x, g x ∂μ := by
      have h := integral_map (μ := μ) h₂.measurable.aemeasurable hg_meas.aestronglyMeasurable
      rw [h₂.map_eq] at h; exact h.symm
    have hmul : (∫ x, g (mulBy 2 x) ∂μ) = lam * ∫ x, g x ∂μ := by
      rw [integral_congr_ae hg_eig, integral_const_mul]
    have h0 : (1 - lam) * (∫ x, g x ∂μ) = 0 := by linear_combination hmul - hshift
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hlam.symm)
  let q : Circle1 → ℂ := fun x => g (mulBy 3 x) * (g x)⁻¹
  have hq_meas : Measurable q := (hg_meas.comp h₃.measurable).mul hg_meas.inv
  have hq_inv : ∀ᵐ x ∂μ, q (mulBy 2 x) = q x := by
    have hg3_eig : ∀ᵐ x ∂μ, g (mulBy 2 (mulBy 3 x)) = lam * g (mulBy 3 x) :=
      h₃.quasiMeasurePreserving.ae hg_eig
    have hlam_ne : lam ≠ 0 := fun h0 => by rw [h0, norm_zero] at hnorm_lam; norm_num at hnorm_lam
    filter_upwards [hg_eig, hg3_eig, hg_norm] with x hx1 hx2 hn
    have hcomm : mulBy 3 (mulBy 2 x) = mulBy 2 (mulBy 3 x) := by
      simp only [mulBy, smul_smul]; congr 1
    have hgx_ne : g x ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
    dsimp [q]; rw [hcomm, hx2, hx1, mul_inv]
    field_simp
  obtain ⟨eta_re, heta_re⟩ := ae_const_of_ae_inv_ergodic he₂ (Complex.continuous_re.measurable.comp hq_meas)
    (by filter_upwards [hq_inv] with x hx; exact congrArg Complex.re hx)
  obtain ⟨eta_im, heta_im⟩ := ae_const_of_ae_inv_ergodic he₂ (Complex.continuous_im.measurable.comp hq_meas)
    (by filter_upwards [hq_inv] with x hx; exact congrArg Complex.im hx)
  let eta : ℂ := ⟨eta_re, eta_im⟩
  have hq_const : ∀ᵐ x ∂μ, q x = eta := by
    filter_upwards [heta_re, heta_im] with x hr hi
    exact Complex.ext hr hi
  have hg_eig3 : ∀ᵐ x ∂μ, g (mulBy 3 x) = eta * g x := by
    filter_upwards [hq_const, hg_norm] with x hq hn
    have hgx_ne : g x ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
    have : g (mulBy 3 x) * (g x)⁻¹ * g x = eta * g x := congrArg (· * g x) hq
    rwa [inv_mul_cancel_right₀ hgx_ne] at this
  have hnorm_eta : ‖eta‖ = 1 := by
    have hg3_norm : ∀ᵐ x ∂μ, ‖g (mulBy 3 x)‖ = 1 := h₃.quasiMeasurePreserving.ae hg_norm
    have hnon : (∀ᵐ x ∂μ, ‖eta‖ = 1) := by
      filter_upwards [hg_eig3, hg_norm, hg3_norm] with x h1 h2 h3
      rw [h1, norm_mul, h2, mul_one] at h3; exact h3
    by_contra hne1
    have hfalse : ∀ᵐ _ : Circle1 ∂μ, False := by filter_upwards [hnon] with _ h; exact hne1 h
    exact one_ne_zero (measure_univ.symm.trans (by simpa [mem_ae_iff] using hfalse))
  exact ⟨g, hg_meas, hg_norm, hg_int_zero, eta, hnorm_lam, hnorm_eta, hg_eig, hg_eig3⟩

private lemma moments_zero_of_not_root (μ : Measure Circle1) [IsProbabilityMeasure μ]
    (h₂ : MeasurePreserving (mulBy 2) μ μ)
    {g : Circle1 → ℂ} (hg : Measurable g) (hn : ∀ᵐ x ∂μ, ‖g x‖ = 1)
    {lam : ℂ} (heig : ∀ᵐ x ∂μ, g (mulBy 2 x) = lam * g x)
    (hnot : ∀ m : ℕ, 1 ≤ m → lam ^ m ≠ 1) :
    ∀ r : ℤ, r ≠ 0 → (∫ x, g x ^ r ∂μ) = 0 := by
  have hnat : ∀ m : ℕ, 1 ≤ m → (∫ x, g x ^ m ∂μ) = 0 := by
    intro m hm
    have hgm : Measurable (fun x => g x ^ m) := hg.pow_const m
    have hshift : (∫ x, g (mulBy 2 x) ^ m ∂μ) = ∫ x, g x ^ m ∂μ := by
      have h := integral_map (μ := μ) h₂.measurable.aemeasurable hgm.aestronglyMeasurable
      rw [h₂.map_eq] at h; exact h.symm
    have hmul : (∫ x, g (mulBy 2 x) ^ m ∂μ) = lam ^ m * ∫ x, g x ^ m ∂μ := by
      have hae : ∀ᵐ x ∂μ, g (mulBy 2 x) ^ m = lam ^ m * g x ^ m := by
        filter_upwards [heig] with x hx; rw [hx, mul_pow]
      rw [integral_congr_ae hae, integral_const_mul]
    have h0 : (1 - lam ^ m) * (∫ x, g x ^ m ∂μ) = 0 := by linear_combination hmul - hshift
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (hnot m hm).symm)
  intro r hr
  rcases Int.lt_or_gt_of_ne hr with hneg | hpos
  · let m : ℕ := (-r).toNat
    have hm_eq : r = -(m : ℤ) := by omega
    have hm1 : 1 ≤ m := by omega
    have hae : ∀ᵐ x ∂μ, g x ^ r = starRingEnd ℂ (g x ^ m) := by
      filter_upwards [hn] with x hx
      have hne : g x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
      have hconj : (g x)⁻¹ = starRingEnd ℂ (g x) := by
        apply mul_left_cancel₀ hne
        have : g x * starRingEnd ℂ (g x) = ((‖g x‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [mul_inv_cancel₀ hne, this, hx]; norm_num
      rw [hm_eq, zpow_neg, zpow_natCast, ← inv_pow, hconj, map_pow]
    rw [integral_congr_ae hae, integral_conj, hnat m hm1, map_zero]
  · let m : ℕ := r.toNat
    have hm_eq : r = (m : ℤ) := by omega
    have hm1 : 1 ≤ m := by omega
    have : (fun x => g x ^ r) = fun x => g x ^ m := by ext x; rw [hm_eq, zpow_natCast]
    rw [this]; exact hnat m hm1

private lemma totally_ergodic_of_no_eig (μ : Measure Circle1) [IsProbabilityMeasure μ]
    (h₂ : MeasurePreserving (mulBy 2) μ μ) (he₂ : Ergodic (mulBy 2) μ)
    (hno : ∀ f : Circle1 → ℂ, Measurable f → ∀ lam : ℂ, lam ≠ 1 →
      (∀ᵐ x ∂μ, f (mulBy 2 x) = lam * f x) → ∀ᵐ x ∂μ, f x = 0) :
    ∀ m : ℕ, 1 ≤ m → Ergodic (mulBy (2 ^ m)) μ := by
  intro m hm
  have hmp : MeasurePreserving (mulBy (2 ^ m)) μ μ := by
    have hp := h₂.iterate m; unfold mulBy at hp ⊢; rwa [smul_iterate] at hp
  refine ⟨hmp, ⟨fun A hA hAinv => ?_⟩⟩
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hω_pow : ω ^ m = 1 := by
    dsimp [ω]; rw [← Complex.exp_nat_mul]
    have : (m : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) = 2 * Real.pi * Complex.I := by
      have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    rw [this, Complex.exp_two_pi_mul_I]
  have hω_ne : ∀ r : ℕ, 1 ≤ r → r < m → ω ^ r ≠ 1 := by
    intro r hr1 hrm heq
    dsimp [ω] at heq; rw [← Complex.exp_nat_mul] at heq
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp heq
    have hre : (r : ℝ) / (m : ℝ) = (k : ℝ) := by
      have hrew1 : (r : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) =
          (((r : ℝ) * (2 * Real.pi) / (m : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have hrew2 : (k : ℂ) * (2 * Real.pi * Complex.I) =
          (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hrew1, hrew2] at hk
      have h1 := congrArg Complex.im hk
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero] at h1
      have h2 : (r : ℝ) / (m : ℝ) * (2 * Real.pi) = (k : ℝ) * (2 * Real.pi) := by
        linarith [show (r : ℝ) * (2 * Real.pi) / (m : ℝ) = (r : ℝ) / (m : ℝ) * (2 * Real.pi) by ring]
      nlinarith [Real.pi_pos]
    have hgt0 : (0 : ℝ) < (r : ℝ) / (m : ℝ) := by positivity
    have hlt1 : (r : ℝ) / (m : ℝ) < 1 := (div_lt_one hm_pos).mpr (by exact_mod_cast hrm)
    have hk0 : (0 : ℤ) < k := by exact_mod_cast (hre ▸ hgt0)
    have hk1 : k < (1 : ℤ) := by exact_mod_cast (hre ▸ hlt1)
    omega
  have hω_ne0 : ω ≠ 0 := Complex.exp_ne_zero _
  let ind (x : Circle1) : ℂ := A.indicator (fun _ => (1 : ℂ)) x
  have hind_meas : Measurable ind := measurable_const.indicator hA
  have hind_m : ∀ᵐ x ∂μ, ind (mulBy (2 ^ m) x) = ind x := by
    filter_upwards with x
    dsimp [ind]
    have hiff : mulBy (2 ^ m) x ∈ A ↔ x ∈ A := Set.ext_iff.mp hAinv x
    by_cases h : x ∈ A
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mpr h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mp h)]
  let fr (r : ℕ) (x : Circle1) : ℂ := ∑ t ∈ Finset.range m, ω ^ (r * t) * ind (mulBy (2 ^ t) x)
  have hfr_meas : ∀ r, Measurable (fr r) := fun r =>
    Finset.measurable_sum _ fun t _ => measurable_const.mul (hind_meas.comp (by
      have hp := h₂.iterate t; unfold mulBy at hp ⊢; rw [smul_iterate] at hp; exact hp.measurable))
  have hfr_eig : ∀ r : ℕ, ∀ᵐ x ∂μ, fr r (mulBy 2 x) = (ω ^ r)⁻¹ * fr r x := by
    intro r
    filter_upwards [hind_m] with x hx
    have hstep : ∀ t : ℕ, ind (mulBy (2 ^ t) (mulBy 2 x)) = ind (mulBy (2 ^ (t + 1)) x) := fun t => by
      congr 1; simp [mulBy, pow_succ, mul_smul]
    dsimp [fr]
    simp_rw [hstep]
    rw [Finset.mul_sum]
    have hsplit_lhs := Finset.sum_range_succ (fun t => ω ^ (r * t) * ind (mulBy (2 ^ (t + 1)) x)) (m - 1)
    have hsplit_rhs := Finset.sum_range_succ' (fun t => (ω ^ r)⁻¹ * (ω ^ (r * t) * ind (mulBy (2 ^ t) x))) (m - 1)
    have hm_eq : m - 1 + 1 = m := by omega
    rw [hm_eq] at hsplit_lhs hsplit_rhs
    rw [hsplit_lhs, hsplit_rhs]
    have hlast : ω ^ (r * (m - 1)) * ind (mulBy (2 ^ m) x) = (ω ^ r)⁻¹ * (ω ^ (r * 0) * ind (mulBy (2 ^ 0) x)) := by
      rw [hx, mul_zero, pow_zero, one_mul, show mulBy (2 ^ 0) x = x by simp [mulBy]]
      congr 1
      have hpr : ω ^ (r * (m - 1)) * ω ^ r = 1 := by
        rw [← pow_add, show r * (m - 1) + r = m * r by cases m with | zero => omega | succ m' => simp; ring,
          pow_mul, hω_pow, one_pow]
      exact eq_inv_of_mul_eq_one_left hpr
    rw [hlast]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [show r * (t + 1) = r + r * t by ring, pow_add]
    have hwr : ω ^ r ≠ 0 := pow_ne_zero r hω_ne0
    field_simp
    ring
  have hfr_zero : ∀ r ∈ Finset.range m, r ≠ 0 → ∀ᵐ x ∂μ, fr r x = 0 := by
    intro r hr hr0
    have hrm := Finset.mem_range.mp hr
    have hinv_ne : (ω ^ r)⁻¹ ≠ 1 := fun h => hω_ne r (by omega) hrm (inv_eq_one.mp h)
    exact hno (fr r) (hfr_meas r) (ω ^ r)⁻¹ hinv_ne (hfr_eig r)
  have hf0_inv : ∀ᵐ x ∂μ, (fr 0 (mulBy 2 x)).re = (fr 0 x).re := by
    filter_upwards [hfr_eig 0] with x hx
    simp only [pow_zero, inv_one, one_mul] at hx
    exact congrArg Complex.re hx
  obtain ⟨c, hc⟩ := ae_const_of_ae_inv_ergodic he₂ (Complex.continuous_re.measurable.comp (hfr_meas 0)) hf0_inv
  have hf0_eq : ∀ᵐ x ∂μ, fr 0 x = (c : ℂ) := by
    filter_upwards [hc] with x hx
    have him : (fr 0 x).im = 0 := by
      dsimp [fr, ind]
      rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun t _ => ?_
      by_cases h : mulBy (2 ^ t) x ∈ A <;> simp [h]
    exact Complex.ext hx him
  have hall_zero : ∀ᵐ x ∂μ, ∀ r ∈ Finset.range m, r ≠ 0 → fr r x = 0 := by
    rw [eventually_all_finset]
    intro r hr
    by_cases hr0 : r = 0
    · filter_upwards with _ h; exact absurd hr0 h
    · filter_upwards [hfr_zero r hr hr0] with _ h _; exact h
  have hsum_eq : ∀ᵐ x ∂μ, (m : ℂ) * ind x = (c : ℂ) := by
    filter_upwards [hf0_eq, hall_zero] with x h0 hz
    have hsum_l : ∑ r ∈ Finset.range m, fr r x = (c : ℂ) := by
      rw [Finset.sum_eq_single 0]
      · exact h0
      · intro r hr hr0; exact hz r hr hr0
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    have hsum_r : ∑ r ∈ Finset.range m, fr r x = (m : ℂ) * ind x := by
      dsimp [fr]
      rw [Finset.sum_comm]
      have hgeom : ∀ t ∈ Finset.range m, ∑ r ∈ Finset.range m, ω ^ (r * t) * ind (mulBy (2 ^ t) x) =
          if t = 0 then (m : ℂ) * ind x else 0 := by
        intro t ht
        rw [← Finset.sum_mul]
        by_cases ht0 : t = 0
        · subst ht0; simp [mulBy]
        · rw [if_neg ht0]
          have hwt_ne : ω ^ t ≠ 1 := hω_ne t (by omega) (Finset.mem_range.mp ht)
          have hgp : ∑ r ∈ Finset.range m, (ω ^ t) ^ r = 0 := by
            have := geom_sum_mul (ω ^ t) m
            rw [← pow_mul, mul_comm t m, pow_mul, hω_pow, one_pow, sub_self] at this
            exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hwt_ne)
          have hrew : ∑ r ∈ Finset.range m, ω ^ (r * t) = ∑ r ∈ Finset.range m, (ω ^ t) ^ r :=
            Finset.sum_congr rfl fun r _ => by rw [mul_comm, pow_mul]
          rw [hrew, hgp, zero_mul]
      rw [Finset.sum_congr rfl hgeom]
      simp [Finset.mem_range.mpr (show 0 < m by omega)]
    rw [← hsum_r, hsum_l]
  have hmC_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hc0 : c = 0
  · refine eventuallyConst_set.mpr (Or.inr ?_)
    filter_upwards [hsum_eq] with x hx
    rw [hc0, Complex.ofReal_zero] at hx
    have hi0 : ind x = 0 := (mul_eq_zero.mp hx).resolve_left hmC_ne
    intro hmem; simp [ind, Set.indicator_of_mem hmem] at hi0
  · refine eventuallyConst_set.mpr (Or.inl ?_)
    filter_upwards [hsum_eq] with x hx
    by_contra hnot
    simp [ind, Set.indicator_of_notMem hnot] at hx
    exact hc0 (Complex.ofReal_eq_zero.mp hx.symm)

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_furstenberg_R3_H2_R1.H1 := by
  intro h1 h2 h3 h4 μ hprob h₂ h₃ he₂ hatom hsing k hk hk2 hk3 hnr ε hε L hL
  have : IsProbabilityMeasure μ := hprob
  let H : ℕ → ℝ := fun n => ∑ j ∈ Finset.range (2 ^ n),
    Real.negMulLog (μ.real (((↑) : ℝ → Circle1) '' Set.Ico ((j : ℝ) / 2 ^ n) (((j : ℝ) + 1) / 2 ^ n)))
  let h : ℝ := ⨅ n : {n : ℕ // 1 ≤ n}, H n.1 / (n.1 : ℝ)
  have ⟨hh_nn, htend⟩ := fekete_dyadic_entropy μ h₂
  obtain ⟨n₀, hn₀1, hn₀_lt⟩ := strict_dyadic_entropy_of_singular μ hsing
  have hH_bdd : BddBelow (Set.range fun n : {n : ℕ // 1 ≤ n} => H n.1 / (n.1 : ℝ)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (dyadic_entropy_nonneg μ n.1) (Nat.cast_nonneg _)⟩
  have hh_lt : h < Real.log 2 := by
    have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    exact lt_of_le_of_lt (ciInf_le hH_bdd ⟨n₀, hn₀1⟩) ((div_lt_iff₀ hn₀_pos).mpr (by rw [mul_comm]; exact hn₀_lt))
  rcases hh_nn.eq_or_lt with hh0 | hh_pos
  · have hzero : Filter.Tendsto (fun n : ℕ => H n / (n : ℝ)) Filter.atTop (nhds 0) := by
      rwa [← hh0] at htend
    by_cases heig_ex : ∃ f : Circle1 → ℂ, Measurable f ∧ ∃ lam : ℂ, lam ≠ 1 ∧
        (∀ᵐ x ∂μ, f (mulBy 2 x) = lam * f x) ∧ ¬ (∀ᵐ x ∂μ, f x = 0)
    · obtain ⟨f, hf, lam, hlam, heig, hne⟩ := heig_ex
      obtain ⟨g, hg, hg_norm, hg_int, eta, hlam_norm, heta_norm, hg_e2, hg_e3⟩ :=
        eigenfunction_rigidity μ h₂ h₃ he₂ hf hlam heig hne
      by_cases hroot : ∃ m : ℕ, 2 ≤ m ∧ lam ^ m = 1
      · obtain ⟨m, hm2, hpow⟩ := hroot
        have hnot_erg : ¬ Ergodic (mulBy (2 ^ m)) μ := by
          intro herg
          have hgm_inv : ∀ᵐ x ∂μ, g (mulBy (2 ^ m) x) = g x := by
            have heig_it : ∀ r : ℕ, ∀ᵐ x ∂μ, g (mulBy (2 ^ r) x) = lam ^ r * g x := by
              intro r; induction r with
              | zero => filter_upwards with x; simp [mulBy]
              | succ r ih =>
                have hp : MeasurePreserving (mulBy (2 ^ r)) μ μ := by
                  have h := h₂.iterate r; unfold mulBy at h ⊢; rwa [smul_iterate] at h
                filter_upwards [ih, hp.quasiMeasurePreserving.ae hg_e2] with x h1 h2
                rw [show mulBy (2 ^ (r + 1)) x = mulBy 2 (mulBy (2 ^ r) x) by simp only [mulBy, pow_succ, smul_smul]; rw [mul_comm],
                  h2, h1, pow_succ]; ring
            filter_upwards [heig_it m] with x hx; rw [hx, hpow, one_mul]
          obtain ⟨cre, hcre⟩ := ae_const_of_ae_inv_ergodic herg (Complex.continuous_re.measurable.comp hg)
            (by filter_upwards [hgm_inv] with x hx; exact congrArg Complex.re hx)
          obtain ⟨cim, hcim⟩ := ae_const_of_ae_inv_ergodic herg (Complex.continuous_im.measurable.comp hg)
            (by filter_upwards [hgm_inv] with x hx; exact congrArg Complex.im hx)
          let c : ℂ := ⟨cre, cim⟩
          have hgc : ∀ᵐ x ∂μ, g x = c := by filter_upwards [hcre, hcim] with x h1 h2; exact Complex.ext h1 h2
          have hc0 : c = 0 := by
            have : ∀ᵐ _ : Circle1 ∂μ, c = lam * c := by
              filter_upwards [hg_e2, hgc, h₂.quasiMeasurePreserving.ae hgc] with x h1 h2 h3
              rw [h3, h2] at h1; exact h1
            have hcl : c = lam * c := by
              by_contra hne'
              have hfalse : ∀ᵐ _ : Circle1 ∂μ, False := by filter_upwards [this] with _ h; exact hne' h
              exact one_ne_zero (measure_univ.symm.trans (by simpa [mem_ae_iff] using hfalse))
            have : (1 - lam) * c = 0 := by linear_combination hcl
            exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hlam.symm)
          have hfalse : ∀ᵐ _ : Circle1 ∂μ, False := by
            filter_upwards [hgc, hg_norm] with x h1 h2
            rw [h1, hc0, norm_zero] at h2; norm_num at h2
          exact one_ne_zero (measure_univ.symm.trans (by simpa [mem_ae_iff] using hfalse))
        exact h2 μ hprob h₂ h₃ he₂ hatom hsing hzero ⟨m, hm2, hnot_erg⟩
          ⟨g, hg, hg_norm, hg_int, lam, eta, hlam, hlam_norm, heta_norm, ⟨m, hm2, hpow⟩, hg_e2, hg_e3⟩
          k hk hk2 hk3 hnr ε hε L hL
      · have hnot_root : ∀ m : ℕ, 1 ≤ m → lam ^ m ≠ 1 := by
          intro m hm1 hp
          rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | hm2
          · rw [pow_one] at hp; exact hlam hp
          · exact hroot ⟨m, hm2, hp⟩
        have hmom := moments_zero_of_not_root μ h₂ hg hg_norm hg_e2 hnot_root
        exact h3 μ hprob h₂ h₃ he₂ hatom hsing hzero
          ⟨g, hg, hg_norm, hmom, lam, eta, hlam_norm, heta_norm, hnot_root, hg_e2, hg_e3⟩
          k hk hk2 hk3 hnr ε hε L hL
    · have hno : ∀ f : Circle1 → ℂ, Measurable f → ∀ lam : ℂ, lam ≠ 1 →
          (∀ᵐ x ∂μ, f (mulBy 2 x) = lam * f x) → ∀ᵐ x ∂μ, f x = 0 := by
        intro f hf lam hlam heig
        by_contra hne
        exact heig_ex ⟨f, hf, lam, hlam, heig, hne⟩
      have htot := totally_ergodic_of_no_eig μ h₂ he₂ hno
      exact h4 μ hprob h₂ h₃ he₂ htot hatom hsing hzero hno k hk hk2 hk3 hnr ε hε L hL
  · exact False.elim (h1 μ hprob h₂ h₃ he₂ hatom hsing
      ⟨h, hh_pos, hh_lt, fun n hn => (le_div_iff₀ (Nat.cast_pos.mpr (by omega))).mp (ciInf_le hH_bdd ⟨n, hn⟩)⟩
      ⟨n₀, hn₀1, hn₀_lt⟩)

end OMA.R_wp_furstenberg_R3_H2_R1_H1_R1
