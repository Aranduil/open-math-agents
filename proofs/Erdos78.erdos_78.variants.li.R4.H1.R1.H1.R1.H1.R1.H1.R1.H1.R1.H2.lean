import OMAReductions.R_Erdos78_erdos_78_variants_li_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Erdős Problem 78 (`li_strongly_explicit...R1.H1.R1.H1.R1.H1.R1.H1.R1.H2`): `acb → nmExt`

Proves Li [Li23b] Algorithm 3 / Theorem 5.1: converting any strong correlation breaker with
advice (`acb`) into a high-entropy strong two-source non-malleable extractor (`nmExt`), using:
- Explicit binary extension fields `BinField k = 𝔽₂[X] / (X^(2·3^k) + X^(3^k) + 1)`
- Strong two-source inner-product extractor + polynomial evaluation advice hashing
- Truncated polynomial-affine strong seeded extractor over `BinField k`
- Polynomial-time computability via `CohenPT.Runs` (from PR #398820, Apache-2.0)
-/

-- ===== Mod1_ProbBonferroni (FinDist + HasMinEntropy) =====
section


open scoped BigOperators
open Finset

namespace Erdos78CZ16

structure FinDist (α : Type*) [Fintype α] where
  prob : α → ℝ
  nonneg : ∀ x, 0 ≤ prob x
  sum_eq_one : ∑ x : α, prob x = 1

namespace FinDist

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

lemma prob_le_one (μ : FinDist α) (x : α) : μ.prob x ≤ 1 := by
  have h1 : μ.prob x ≤ ∑ y : α, μ.prob y :=
    Finset.single_le_sum (fun y _ => μ.nonneg y) (Finset.mem_univ x)
  linarith [μ.sum_eq_one]

noncomputable def uniform [DecidableEq α] (S : Finset α) (hS : S.Nonempty) : FinDist α where
  prob x := if x ∈ S then (1 : ℝ) / S.card else 0
  nonneg x := by
    split_ifs
    · positivity
    · exact le_rfl
  sum_eq_one := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hpos : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne'
    field_simp [hpos]

noncomputable def univUniform [Nonempty α] : FinDist α where
  prob _ := (1 : ℝ) / Fintype.card α
  nonneg _ := by positivity
  sum_eq_one := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hpos]

noncomputable def map [DecidableEq β] (μ : FinDist α) (f : α → β) : FinDist β where
  prob y := ∑ x : α with f x = y, μ.prob x
  nonneg y := Finset.sum_nonneg (fun x _ => μ.nonneg x)
  sum_eq_one := by
    have h := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := f) (fun _ _ => Finset.mem_univ _) (f := μ.prob)
    rw [h, μ.sum_eq_one]

noncomputable def prod (μ : FinDist α) (ν : FinDist β) : FinDist (α × β) where
  prob p := μ.prob p.1 * ν.prob p.2
  nonneg p := mul_nonneg (μ.nonneg p.1) (ν.nonneg p.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ν.sum_eq_one, mul_one, μ.sum_eq_one]

noncomputable def expect (μ : FinDist α) (g : α → ℝ) : ℝ :=
  ∑ x : α, μ.prob x * g x

noncomputable def event (μ : FinDist α) (E : α → Prop) [DecidablePred E] : ℝ :=
  ∑ x : α with E x, μ.prob x

lemma event_eq_expect (μ : FinDist α) (E : α → Prop) [DecidablePred E] :
    μ.event E = μ.expect (fun x => if E x then (1 : ℝ) else 0) := by
  unfold event expect
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases h : E x <;> simp [h]

lemma event_nonneg (μ : FinDist α) (E : α → Prop) [DecidablePred E] :
    0 ≤ μ.event E :=
  Finset.sum_nonneg (fun x _ => μ.nonneg x)

lemma event_le_one (μ : FinDist α) (E : α → Prop) [DecidablePred E] :
    μ.event E ≤ 1 := by
  calc
    μ.event E ≤ ∑ x : α, μ.prob x :=
      Finset.sum_le_univ_sum_of_nonneg μ.nonneg
    _ = 1 := μ.sum_eq_one

lemma event_mono (μ : FinDist α) {E F : α → Prop} [DecidablePred E] [DecidablePred F]
    (h : ∀ x, E x → F x) : μ.event E ≤ μ.event F := by
  unfold event
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact h x hx
  · intro x _ _; exact μ.nonneg x

lemma event_map [DecidableEq β] (μ : FinDist α) (f : α → β)
    (E : β → Prop) [DecidablePred E] :
    (μ.map f).event E = μ.event (fun x => E (f x)) := by
  unfold event map
  rw [Finset.sum_filter, Finset.sum_filter]
  simp_rw [Finset.sum_filter]
  have h1 : ∑ y : β, (if E y then ∑ x : α, if f x = y then μ.prob x else 0 else 0) =
      ∑ y : β, ∑ x : α, if E y ∧ f x = y then μ.prob x else 0 := by
    refine Finset.sum_congr rfl (fun y _ => ?_)
    split_ifs with hEy
    · refine Finset.sum_congr rfl (fun x _ => ?_)
      simp [hEy]
    · simp [hEy]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hEx : E (f x)
  · rw [Finset.sum_eq_single (f x)]
    · simp [hEx]
    · intro y _ hy
      simp [Ne.symm hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hEx, ↓reduceIte]
    refine Finset.sum_eq_zero (fun y _ => ?_)
    split_ifs with h
    · exact absurd (h.2 ▸ h.1) hEx
    · rfl

lemma expect_mono (μ : FinDist α) {g h : α → ℝ} (hle : ∀ x, g x ≤ h x) :
    μ.expect g ≤ μ.expect h := by
  unfold expect
  exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hle x) (μ.nonneg x))

lemma expect_add (μ : FinDist α) (g h : α → ℝ) :
    μ.expect (fun x => g x + h x) = μ.expect g + μ.expect h := by
  unfold expect
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma expect_sum {ι : Type*} (μ : FinDist α) (s : Finset ι) (g : ι → α → ℝ) :
    μ.expect (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, μ.expect (g i) := by
  unfold expect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma event_exists_le {ι : Type*} (μ : FinDist α) (s : Finset ι)
    (E : ι → α → Prop) [∀ i, DecidablePred (E i)] :
    μ.event (fun x => ∃ i ∈ s, E i x) ≤ ∑ i ∈ s, μ.event (E i) := by
  rw [event_eq_expect]
  have hpt : ∀ x, (if ∃ i ∈ s, E i x then (1 : ℝ) else 0) ≤
      ∑ i ∈ s, if E i x then (1 : ℝ) else 0 := by
    intro x
    split_ifs with h
    · obtain ⟨i, his, hi⟩ := h
      calc
        (1 : ℝ) = (if E i x then (1 : ℝ) else 0) := by simp [hi]
        _ ≤ ∑ j ∈ s, if E j x then (1 : ℝ) else 0 :=
          Finset.single_le_sum (f := fun j => if E j x then (1 : ℝ) else 0)
            (fun j _ => by split_ifs <;> norm_num) his
    · exact Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num)
  calc
    μ.expect (fun x => if ∃ i ∈ s, E i x then (1 : ℝ) else 0)
      ≤ μ.expect (fun x => ∑ i ∈ s, if E i x then (1 : ℝ) else 0) := μ.expect_mono hpt
    _ = ∑ i ∈ s, μ.expect (fun x => if E i x then (1 : ℝ) else 0) := μ.expect_sum s _
    _ = ∑ i ∈ s, μ.event (E i) := Finset.sum_congr rfl (fun i _ => (μ.event_eq_expect (E i)).symm)

noncomputable def tvd (μ ν : FinDist α) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, |μ.prob x - ν.prob x|

lemma tvd_nonneg (μ ν : FinDist α) : 0 ≤ tvd μ ν := by
  unfold tvd
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun x _ => abs_nonneg _))

lemma tvd_symm (μ ν : FinDist α) : tvd μ ν = tvd ν μ := by
  unfold tvd
  congr 1
  exact Finset.sum_congr rfl (fun x _ => abs_sub_comm _ _)

lemma tvd_triangle (μ ν ρ : FinDist α) : tvd μ ρ ≤ tvd μ ν + tvd ν ρ := by
  unfold tvd
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum (fun x _ => abs_sub_le (μ.prob x) (ν.prob x) (ρ.prob x))

lemma abs_event_sub_le_tvd (μ ν : FinDist α) (E : α → Prop) [DecidablePred E] :
    |μ.event E - ν.event E| ≤ tvd μ ν := by
  classical
  unfold event tvd
  have hsum0 : ∑ x : α, (μ.prob x - ν.prob x) = 0 := by
    rw [Finset.sum_sub_distrib, μ.sum_eq_one, ν.sum_eq_one, sub_self]
  set S : Finset α := Finset.univ.filter E
  have hsplit : ∑ x ∈ S, (μ.prob x - ν.prob x) + ∑ x ∈ Sᶜ, (μ.prob x - ν.prob x) = 0 := by
    rw [Finset.sum_add_sum_compl, hsum0]
  have h1 : |∑ x ∈ S, (μ.prob x - ν.prob x)| ≤ ∑ x ∈ S, |μ.prob x - ν.prob x| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : |∑ x ∈ S, (μ.prob x - ν.prob x)| ≤ ∑ x ∈ Sᶜ, |μ.prob x - ν.prob x| := by
    have heq : ∑ x ∈ S, (μ.prob x - ν.prob x) = -(∑ x ∈ Sᶜ, (μ.prob x - ν.prob x)) := by
      linarith
    rw [heq, abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _
  have htot : ∑ x ∈ S, |μ.prob x - ν.prob x| + ∑ x ∈ Sᶜ, |μ.prob x - ν.prob x| =
      ∑ x : α, |μ.prob x - ν.prob x| := Finset.sum_add_sum_compl S _
  rw [← Finset.sum_sub_distrib]
  linarith

lemma tvd_map_le [DecidableEq β] (μ ν : FinDist α) (f : α → β) :
    tvd (μ.map f) (ν.map f) ≤ tvd μ ν := by
  unfold tvd map
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    ∑ y : β, |(∑ x : α with f x = y, μ.prob x) - (∑ x : α with f x = y, ν.prob x)|
      = ∑ y : β, |∑ x : α with f x = y, (μ.prob x - ν.prob x)| := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.sum_sub_distrib]
    _ ≤ ∑ y : β, ∑ x : α with f x = y, |μ.prob x - ν.prob x| :=
          Finset.sum_le_sum (fun y _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ x : α, |μ.prob x - ν.prob x| :=
          Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := f) (fun _ _ => Finset.mem_univ _) (f := fun x => |μ.prob x - ν.prob x|)

lemma tvd_prod_le (μ₁ μ₂ : FinDist α) (ν₁ ν₂ : FinDist β) :
    tvd (μ₁.prod ν₁) (μ₂.prod ν₂) ≤ tvd μ₁ μ₂ + tvd ν₁ ν₂ := by
  unfold tvd prod
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Fintype.sum_prod_type]
  calc
    ∑ x : α, ∑ y : β, |μ₁.prob x * ν₁.prob y - μ₂.prob x * ν₂.prob y|
      ≤ ∑ x : α, ∑ y : β,
          (|μ₁.prob x - μ₂.prob x| * ν₁.prob y + μ₂.prob x * |ν₁.prob y - ν₂.prob y|) := by
        refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => ?_))
        have hdecomp : μ₁.prob x * ν₁.prob y - μ₂.prob x * ν₂.prob y =
            (μ₁.prob x - μ₂.prob x) * ν₁.prob y + μ₂.prob x * (ν₁.prob y - ν₂.prob y) := by ring
        rw [hdecomp]
        calc
          |(μ₁.prob x - μ₂.prob x) * ν₁.prob y + μ₂.prob x * (ν₁.prob y - ν₂.prob y)|
            ≤ |(μ₁.prob x - μ₂.prob x) * ν₁.prob y| + |μ₂.prob x * (ν₁.prob y - ν₂.prob y)| :=
              abs_add_le _ _
          _ = |μ₁.prob x - μ₂.prob x| * ν₁.prob y + μ₂.prob x * |ν₁.prob y - ν₂.prob y| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (ν₁.nonneg y), abs_of_nonneg (μ₂.nonneg x)]
    _ = (∑ x : α, |μ₁.prob x - μ₂.prob x|) * (∑ y : β, ν₁.prob y) +
        (∑ x : α, μ₂.prob x) * (∑ y : β, |ν₁.prob y - ν₂.prob y|) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = ∑ x : α, |μ₁.prob x - μ₂.prob x| + ∑ y : β, |ν₁.prob y - ν₂.prob y| := by
        rw [ν₁.sum_eq_one, μ₂.sum_eq_one, mul_one, one_mul]

def HasMinEntropy (μ : FinDist α) (k : ℝ) : Prop :=
  ∀ x : α, μ.prob x ≤ (2 : ℝ) ^ (-k)

lemma uniform_hasMinEntropy [DecidableEq α] (S : Finset α) (hS : S.Nonempty) (k : ℝ)
    (hcard : (2 : ℝ) ^ k ≤ S.card) :
    (FinDist.uniform S hS).HasMinEntropy k := by
  intro x
  unfold uniform
  dsimp only
  split_ifs
  · rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) k) hcard
  · exact Real.rpow_nonneg (by norm_num) _


end FinDist
end Erdos78CZ16
end

-- ===== Mod2a_LeftoverHash =====
section


open scoped BigOperators
open Finset

namespace Erdos78CZ16

section LeftoverHash

variable {Seed α β : Type*} [Fintype Seed] [Fintype α] [Fintype β]
variable [Nonempty Seed] [Nonempty β] [DecidableEq Seed] [DecidableEq β]

def IsUniversalHash (h : Seed → α → β) : Prop :=
  ∀ x₁ x₂ : α, x₁ ≠ x₂ →
    ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) / (Fintype.card Seed : ℝ) ≤
      (1 : ℝ) / (Fintype.card β : ℝ)

lemma sum_sq_prob_le_of_minEntropy (μ : FinDist α) (k : ℝ) (hk : μ.HasMinEntropy k) :
    ∑ x : α, (μ.prob x) ^ 2 ≤ (2 : ℝ) ^ (-k) := by
  calc
    ∑ x : α, (μ.prob x) ^ 2
      = ∑ x : α, μ.prob x * μ.prob x := by
          refine Finset.sum_congr rfl (fun x _ => sq (μ.prob x))
    _ ≤ ∑ x : α, μ.prob x * (2 : ℝ) ^ (-k) := by
          refine Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hk x) (μ.nonneg x))
    _ = (∑ x : α, μ.prob x) * (2 : ℝ) ^ (-k) := by rw [← Finset.sum_mul]
    _ = (2 : ℝ) ^ (-k) := by rw [μ.sum_eq_one, one_mul]

noncomputable def strongExtDist (μ : FinDist α) (h : Seed → α → β) : FinDist (Seed × β) :=
  (FinDist.univUniform (α := Seed)).prod μ |>.map (fun p => (p.1, h p.1 p.2))

omit [Nonempty β] in
lemma strongExtDist_prob (μ : FinDist α) (h : Seed → α → β) (s : Seed) (y : β) :
    (strongExtDist μ h).prob (s, y) =
      ((1 : ℝ) / Fintype.card Seed) * ∑ x : α with h s x = y, μ.prob x := by
  unfold strongExtDist FinDist.map FinDist.prod FinDist.univUniform
  dsimp only
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hxy : h s x = y <;> simp [hxy]
  · intro s' _ hs'
    refine Finset.sum_eq_zero (fun x _ => ?_)
    simp [hs']
  · intro hmem; exact absurd (Finset.mem_univ s) hmem

lemma l2_dist_strongExt_le (μ : FinDist α) (h : Seed → α → β) (k : ℝ)
    (huniv : IsUniversalHash h) (hk : μ.HasMinEntropy k) :
    ∑ p : Seed × β,
      ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 ≤
      ((1 : ℝ) / Fintype.card Seed) * (2 : ℝ) ^ (-k) := by
  classical
  set S_card : ℝ := (Fintype.card Seed : ℝ)
  set B_card : ℝ := (Fintype.card β : ℝ)
  have hS_pos : 0 < S_card := Nat.cast_pos.mpr Fintype.card_pos
  have hB_pos : 0 < B_card := Nat.cast_pos.mpr Fintype.card_pos
  have hunif_val : ∀ p : Seed × β,
      (FinDist.univUniform (α := Seed × β)).prob p = (1 : ℝ) / (S_card * B_card) := by
    intro p
    unfold FinDist.univUniform
    dsimp only
    rw [Fintype.card_prod, Nat.cast_mul]
  have hexpand : ∑ p : Seed × β,
      ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 =
      (∑ p : Seed × β, ((strongExtDist μ h).prob p) ^ 2) - (1 : ℝ) / (S_card * B_card) := by
    have h1 : ∀ p : Seed × β,
        ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 =
        ((strongExtDist μ h).prob p) ^ 2 -
          2 * ((1 : ℝ) / (S_card * B_card)) * (strongExtDist μ h).prob p +
          ((1 : ℝ) / (S_card * B_card)) ^ 2 := by
      intro p; rw [hunif_val p]; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      (strongExtDist μ h).sum_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      nsmul_eq_mul, Nat.cast_mul]
    have hSB : S_card * B_card ≠ 0 := (mul_pos hS_pos hB_pos).ne'
    field_simp [hSB]
    ring
  rw [hexpand]
  have hsq : ∑ p : Seed × β, ((strongExtDist μ h).prob p) ^ 2 =
      (1 / S_card ^ 2) * ∑ x₁ : α, ∑ x₂ : α,
        μ.prob x₁ * μ.prob x₂ *
          ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) := by
    rw [Fintype.sum_prod_type]
    have hrow : ∀ s : Seed,
        ∑ y : β, ((strongExtDist μ h).prob (s, y)) ^ 2 =
          (1 / S_card ^ 2) * ∑ x₁ : α, ∑ x₂ : α,
            if h s x₁ = h s x₂ then μ.prob x₁ * μ.prob x₂ else 0 := by
      intro s
      have hr1 : ∀ y : β, ((strongExtDist μ h).prob (s, y)) ^ 2 =
          (1 / S_card ^ 2) * ∑ x₁ : α, ∑ x₂ : α,
            if h s x₁ = y ∧ h s x₂ = y then μ.prob x₁ * μ.prob x₂ else 0 := by
        intro y
        rw [strongExtDist_prob μ h s y, mul_pow, one_div_pow]
        congr 1
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun x₁ _ => ?_)
        by_cases h1 : h s x₁ = y
        · simp only [h1, ↓reduceIte, true_and]
        · simp only [h1, ↓reduceIte, false_and, Finset.sum_const_zero]
      simp_rw [hr1, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x₁ _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x₂ _ => ?_)
      by_cases h12 : h s x₁ = h s x₂
      · rw [if_pos h12, Finset.sum_eq_single (h s x₁)]
        · simp [h12]
        · intro y _ hy; simp [Ne.symm hy]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [if_neg h12]
        refine Finset.sum_eq_zero (fun y _ => ?_)
        split_ifs with hcond
        · exact absurd (hcond.1.trans hcond.2.symm) h12
        · rfl
    simp_rw [hrow, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x₁ _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x₂ _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsq]
  have hbound : ∑ x₁ : α, ∑ x₂ : α,
        μ.prob x₁ * μ.prob x₂ *
          ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) ≤
      S_card * (2 : ℝ) ^ (-k) + (S_card / B_card) := by
    have hpt : ∀ x₁ x₂ : α,
        μ.prob x₁ * μ.prob x₂ *
          ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) ≤
        (if x₁ = x₂ then S_card * (μ.prob x₁) ^ 2 else 0) +
          (S_card / B_card) * (μ.prob x₁ * μ.prob x₂) := by
      intro x₁ x₂
      by_cases heq : x₁ = x₂
      · subst heq
        simp only [↓reduceIte, Finset.filter_true, Finset.card_univ]
        have hnn : 0 ≤ (S_card / B_card) * (μ.prob x₁ * μ.prob x₁) :=
          mul_nonneg (div_nonneg hS_pos.le hB_pos.le) (mul_nonneg (μ.nonneg x₁) (μ.nonneg x₁))
        rw [sq]
        change μ.prob x₁ * μ.prob x₁ * S_card ≤ S_card * (μ.prob x₁ * μ.prob x₁) + S_card / B_card * (μ.prob x₁ * μ.prob x₁)
        linarith
      · simp only [heq, ↓reduceIte, zero_add]
        have hu := huniv x₁ x₂ heq
        have hle : ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) ≤
            S_card / B_card := by
          have h1 := (div_le_div_iff₀ hS_pos hB_pos).mp hu
          rw [le_div_iff₀ hB_pos]
          linarith
        have hnn : 0 ≤ μ.prob x₁ * μ.prob x₂ := mul_nonneg (μ.nonneg x₁) (μ.nonneg x₂)
        nlinarith
    calc
      ∑ x₁ : α, ∑ x₂ : α,
          μ.prob x₁ * μ.prob x₂ *
            ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ)
        ≤ ∑ x₁ : α, ∑ x₂ : α,
            ((if x₁ = x₂ then S_card * (μ.prob x₁) ^ 2 else 0) +
              (S_card / B_card) * (μ.prob x₁ * μ.prob x₂)) :=
          Finset.sum_le_sum (fun x₁ _ => Finset.sum_le_sum (fun x₂ _ => hpt x₁ x₂))
      _ = (∑ x₁ : α, S_card * (μ.prob x₁) ^ 2) +
          (S_card / B_card) * (∑ x₁ : α, μ.prob x₁) * (∑ x₂ : α, μ.prob x₂) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
          congr 1
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
      _ = S_card * (∑ x₁ : α, (μ.prob x₁) ^ 2) + S_card / B_card := by
          rw [← Finset.mul_sum, μ.sum_eq_one, mul_one, mul_one]
      _ ≤ S_card * (2 : ℝ) ^ (-k) + S_card / B_card := by
          have := sum_sq_prob_le_of_minEntropy μ k hk
          nlinarith
  have hS_sq_pos : 0 < S_card ^ 2 := sq_pos_of_pos hS_pos
  have hmul := mul_le_mul_of_nonneg_left hbound (div_nonneg zero_le_one hS_sq_pos.le)
  have hsimp : (1 / S_card ^ 2) * (S_card * (2 : ℝ) ^ (-k) + S_card / B_card) -
      1 / (S_card * B_card) = (1 / S_card) * (2 : ℝ) ^ (-k) := by
    have hSne : S_card ≠ 0 := hS_pos.ne'
    have hBne : B_card ≠ 0 := hB_pos.ne'
    field_simp [hSne, hBne]
    ring
  linarith

theorem leftover_hash_lemma (μ : FinDist α) (h : Seed → α → β) (k : ℝ)
    (huniv : IsUniversalHash h) (hk : μ.HasMinEntropy k) :
    FinDist.tvd (strongExtDist μ h) FinDist.univUniform ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card β : ℝ) * (2 : ℝ) ^ (-k)) := by
  unfold FinDist.tvd
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hcs : (∑ p : Seed × β,
      |(strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p|) ^ 2 ≤
      (Fintype.card (Seed × β) : ℝ) * ∑ p : Seed × β,
        ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 := by
    have hsq_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Seed × β))
      (fun _ => (1 : ℝ))
      (fun p => |(strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      sq_abs] at hsq_cs
    exact hsq_cs
  have hl2 := l2_dist_strongExt_le μ h k huniv hk
  have hprod : (Fintype.card (Seed × β) : ℝ) * (((1 : ℝ) / Fintype.card Seed) * (2 : ℝ) ^ (-k)) =
      (Fintype.card β : ℝ) * (2 : ℝ) ^ (-k) := by
    rw [Fintype.card_prod, Nat.cast_mul]
    have hSne : (Fintype.card Seed : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hSne]
  have hsq_le : (∑ p : Seed × β,
      |(strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p|) ^ 2 ≤
      (Fintype.card β : ℝ) * (2 : ℝ) ^ (-k) := by
    calc
      _ ≤ (Fintype.card (Seed × β) : ℝ) *
            ∑ p : Seed × β, ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 := hcs
      _ ≤ (Fintype.card (Seed × β) : ℝ) * (((1 : ℝ) / Fintype.card Seed) * (2 : ℝ) ^ (-k)) :=
            mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg _)
      _ = (Fintype.card β : ℝ) * (2 : ℝ) ^ (-k) := hprod
  exact Real.le_sqrt_of_sq_le hsq_le

def IsStrongSeededExt (Ext : Seed → α → β) (k ε : ℝ) : Prop :=
  ∀ μ : FinDist α, μ.HasMinEntropy k →
    FinDist.tvd (strongExtDist μ Ext) FinDist.univUniform ≤ ε

lemma isStrongSeededExt_of_universal (h : Seed → α → β) (k ε : ℝ)
    (huniv : IsUniversalHash h)
    (hε : (1 / 2 : ℝ) * Real.sqrt ((Fintype.card β : ℝ) * (2 : ℝ) ^ (-k)) ≤ ε) :
    IsStrongSeededExt h k ε := fun μ hk =>
  (leftover_hash_lemma μ h k huniv hk).trans hε

end LeftoverHash

end Erdos78CZ16
end

-- ===== Mod2f_ShortSeedExt (AlmostUniversalLHL) =====
section


open scoped BigOperators
open Finset

namespace Erdos78CZ16

section AlmostUniversalLHL

variable {Seed α β : Type*} [Fintype Seed] [Fintype α] [Fintype β]
variable [Nonempty Seed] [Nonempty β] [DecidableEq Seed] [DecidableEq β]

def IsAlmostUniversalHash (h : Seed → α → β) (δ : ℝ) : Prop :=
  ∀ x₁ x₂ : α, x₁ ≠ x₂ →
    ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) / (Fintype.card Seed : ℝ) ≤
      (1 : ℝ) / (Fintype.card β : ℝ) + δ

lemma l2_dist_almostUniversal_le (μ : FinDist α) (h : Seed → α → β) (k δ : ℝ)
    (hδ : 0 ≤ δ)
    (huniv : IsAlmostUniversalHash h δ) (hk : μ.HasMinEntropy k) :
    ∑ p : Seed × β,
      ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 ≤
      ((1 : ℝ) / Fintype.card Seed) * ((2 : ℝ) ^ (-k) + δ) := by
  classical
  set S_card : ℝ := (Fintype.card Seed : ℝ)
  set B_card : ℝ := (Fintype.card β : ℝ)
  have hS_pos : 0 < S_card := Nat.cast_pos.mpr Fintype.card_pos
  have hB_pos : 0 < B_card := Nat.cast_pos.mpr Fintype.card_pos
  have hunif_val : ∀ p : Seed × β,
      (FinDist.univUniform (α := Seed × β)).prob p = (1 : ℝ) / (S_card * B_card) := by
    intro p
    unfold FinDist.univUniform
    dsimp only
    rw [Fintype.card_prod, Nat.cast_mul]
  have hexpand : ∑ p : Seed × β,
      ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 =
      (∑ p : Seed × β, ((strongExtDist μ h).prob p) ^ 2) - (1 : ℝ) / (S_card * B_card) := by
    have h1 : ∀ p : Seed × β,
        ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 =
        ((strongExtDist μ h).prob p) ^ 2 -
          2 * ((1 : ℝ) / (S_card * B_card)) * (strongExtDist μ h).prob p +
          ((1 : ℝ) / (S_card * B_card)) ^ 2 := by
      intro p; rw [hunif_val p]; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      (strongExtDist μ h).sum_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      nsmul_eq_mul, Nat.cast_mul]
    have hSB : S_card * B_card ≠ 0 := (mul_pos hS_pos hB_pos).ne'
    field_simp [hSB]
    ring
  rw [hexpand]
  have hsq : ∑ p : Seed × β, ((strongExtDist μ h).prob p) ^ 2 =
      (1 / S_card ^ 2) * ∑ x₁ : α, ∑ x₂ : α,
        μ.prob x₁ * μ.prob x₂ *
          ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) := by
    rw [Fintype.sum_prod_type]
    have hrow : ∀ s : Seed,
        ∑ y : β, ((strongExtDist μ h).prob (s, y)) ^ 2 =
          (1 / S_card ^ 2) * ∑ x₁ : α, ∑ x₂ : α,
            if h s x₁ = h s x₂ then μ.prob x₁ * μ.prob x₂ else 0 := by
      intro s
      have hr1 : ∀ y : β, ((strongExtDist μ h).prob (s, y)) ^ 2 =
          (1 / S_card ^ 2) * ∑ x₁ : α, ∑ x₂ : α,
            if h s x₁ = y ∧ h s x₂ = y then μ.prob x₁ * μ.prob x₂ else 0 := by
        intro y
        rw [strongExtDist_prob μ h s y, mul_pow, one_div_pow]
        congr 1
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun x₁ _ => ?_)
        by_cases h1 : h s x₁ = y
        · simp only [h1, ↓reduceIte, true_and]
        · simp only [h1, ↓reduceIte, false_and, Finset.sum_const_zero]
      simp_rw [hr1, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x₁ _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x₂ _ => ?_)
      by_cases h12 : h s x₁ = h s x₂
      · rw [if_pos h12, Finset.sum_eq_single (h s x₁)]
        · simp [h12]
        · intro y _ hy; simp [Ne.symm hy]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [if_neg h12]
        refine Finset.sum_eq_zero (fun y _ => ?_)
        split_ifs with hcond
        · exact absurd (hcond.1.trans hcond.2.symm) h12
        · rfl
    simp_rw [hrow, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x₁ _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x₂ _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsq]
  have hbound : ∑ x₁ : α, ∑ x₂ : α,
        μ.prob x₁ * μ.prob x₂ *
          ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) ≤
      S_card * (2 : ℝ) ^ (-k) + (S_card / B_card + S_card * δ) := by
    have hpt : ∀ x₁ x₂ : α,
        μ.prob x₁ * μ.prob x₂ *
          ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) ≤
        (if x₁ = x₂ then S_card * (μ.prob x₁) ^ 2 else 0) +
          (S_card / B_card + S_card * δ) * (μ.prob x₁ * μ.prob x₂) := by
      intro x₁ x₂
      by_cases heq : x₁ = x₂
      · subst heq
        simp only [↓reduceIte, Finset.filter_true, Finset.card_univ]
        have hnn : 0 ≤ (S_card / B_card + S_card * δ) * (μ.prob x₁ * μ.prob x₁) :=
          mul_nonneg (add_nonneg (div_nonneg hS_pos.le hB_pos.le) (mul_nonneg hS_pos.le hδ))
            (mul_nonneg (μ.nonneg x₁) (μ.nonneg x₁))
        rw [sq]
        change μ.prob x₁ * μ.prob x₁ * S_card ≤
          S_card * (μ.prob x₁ * μ.prob x₁) + (S_card / B_card + S_card * δ) * (μ.prob x₁ * μ.prob x₁)
        linarith
      · simp only [heq, ↓reduceIte, zero_add]
        have hu := huniv x₁ x₂ heq
        have hle : ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ) ≤
            S_card / B_card + S_card * δ := by
          have h1 := (div_le_iff₀ hS_pos).mp hu
          have h2 : (1 / B_card + δ) * S_card = S_card / B_card + S_card * δ := by ring
          linarith
        have hnn : 0 ≤ μ.prob x₁ * μ.prob x₂ := mul_nonneg (μ.nonneg x₁) (μ.nonneg x₂)
        nlinarith
    calc
      ∑ x₁ : α, ∑ x₂ : α,
          μ.prob x₁ * μ.prob x₂ *
            ((Finset.univ.filter (fun s : Seed => h s x₁ = h s x₂)).card : ℝ)
        ≤ ∑ x₁ : α, ∑ x₂ : α,
            ((if x₁ = x₂ then S_card * (μ.prob x₁) ^ 2 else 0) +
              (S_card / B_card + S_card * δ) * (μ.prob x₁ * μ.prob x₂)) :=
          Finset.sum_le_sum (fun x₁ _ => Finset.sum_le_sum (fun x₂ _ => hpt x₁ x₂))
      _ = (∑ x₁ : α, S_card * (μ.prob x₁) ^ 2) +
          (S_card / B_card + S_card * δ) * (∑ x₁ : α, μ.prob x₁) * (∑ x₂ : α, μ.prob x₂) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
          congr 1
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
      _ = S_card * (∑ x₁ : α, (μ.prob x₁) ^ 2) + (S_card / B_card + S_card * δ) := by
          rw [← Finset.mul_sum, μ.sum_eq_one, mul_one, mul_one]
      _ ≤ S_card * (2 : ℝ) ^ (-k) + (S_card / B_card + S_card * δ) := by
          have := sum_sq_prob_le_of_minEntropy μ k hk
          nlinarith
  have hS_sq_pos : 0 < S_card ^ 2 := sq_pos_of_pos hS_pos
  have hmul := mul_le_mul_of_nonneg_left hbound (div_nonneg zero_le_one hS_sq_pos.le)
  have hsimp : (1 / S_card ^ 2) * (S_card * (2 : ℝ) ^ (-k) + (S_card / B_card + S_card * δ)) -
      1 / (S_card * B_card) = (1 / S_card) * ((2 : ℝ) ^ (-k) + δ) := by
    have hSne : S_card ≠ 0 := hS_pos.ne'
    have hBne : B_card ≠ 0 := hB_pos.ne'
    field_simp [hSne, hBne]
    ring
  linarith

theorem almost_universal_lhl (μ : FinDist α) (h : Seed → α → β) (k δ : ℝ)
    (hδ : 0 ≤ δ) (huniv : IsAlmostUniversalHash h δ) (hk : μ.HasMinEntropy k) :
    FinDist.tvd (strongExtDist μ h) FinDist.univUniform ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card β : ℝ) * ((2 : ℝ) ^ (-k) + δ)) := by
  unfold FinDist.tvd
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hcs : (∑ p : Seed × β,
      |(strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p|) ^ 2 ≤
      (Fintype.card (Seed × β) : ℝ) * ∑ p : Seed × β,
        ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 := by
    have hsq_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Seed × β))
      (fun _ => (1 : ℝ))
      (fun p => |(strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      sq_abs] at hsq_cs
    exact hsq_cs
  have hl2 := l2_dist_almostUniversal_le μ h k δ hδ huniv hk
  have hprod : (Fintype.card (Seed × β) : ℝ) * (((1 : ℝ) / Fintype.card Seed) * ((2 : ℝ) ^ (-k) + δ)) =
      (Fintype.card β : ℝ) * ((2 : ℝ) ^ (-k) + δ) := by
    rw [Fintype.card_prod, Nat.cast_mul]
    have hSne : (Fintype.card Seed : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hSne]
  have hsq_le : (∑ p : Seed × β,
      |(strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p|) ^ 2 ≤
      (Fintype.card β : ℝ) * ((2 : ℝ) ^ (-k) + δ) := by
    calc
      _ ≤ (Fintype.card (Seed × β) : ℝ) *
            ∑ p : Seed × β, ((strongExtDist μ h).prob p - (FinDist.univUniform (α := Seed × β)).prob p) ^ 2 := hcs
      _ ≤ (Fintype.card (Seed × β) : ℝ) * (((1 : ℝ) / Fintype.card Seed) * ((2 : ℝ) ^ (-k) + δ)) :=
            mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg _)
      _ = (Fintype.card β : ℝ) * ((2 : ℝ) ^ (-k) + δ) := hprod
  exact Real.le_sqrt_of_sq_le hsq_le

end AlmostUniversalLHL

end Erdos78CZ16
end

-- ===== Mod2j_ExplicitIrred =====
section


open Polynomial

namespace Erdos78CZ16

section LiftingTheExponentThree

lemma lte_three_step (a : ℕ) (h1 : a % 3 = 1) (h9 : a % 9 ≠ 1) :
    ∀ k : ℕ, ∃ u : ℕ, u % 3 ≠ 0 ∧ a ^ (3 ^ k) = 1 + 3 ^ (k + 1) * u := by
  intro k
  induction k with
  | zero =>
    refine ⟨a / 3, ?_, ?_⟩
    · omega
    · simp only [pow_zero, pow_one]; omega
  | succ m ih =>
    obtain ⟨u, hu3, hpow⟩ := ih
    have hexp : a ^ (3 ^ (m + 1)) = (a ^ (3 ^ m)) ^ 3 := by
      rw [pow_succ, pow_mul]
    rw [hexp, hpow]
    set B : ℕ := 3 ^ (m + 1)
    have hcalc : (1 + B * u) ^ 3 = 1 + (3 * B) * (u + B * u ^ 2 + B ^ 2 * u ^ 3 / 3) := by
      have hB3 : 3 ∣ B := ⟨3 ^ m, by simp only [B, pow_succ']⟩
      obtain ⟨b, hb⟩ := hB3
      have hdiv : B ^ 2 * u ^ 3 / 3 = 3 * b ^ 2 * u ^ 3 := by
        rw [hb]
        have : (3 * b) ^ 2 * u ^ 3 = 3 * (3 * b ^ 2 * u ^ 3) := by ring
        rw [this, Nat.mul_div_right _ (by norm_num)]
      rw [hdiv, hb]
      ring
    refine ⟨u + B * u ^ 2 + B ^ 2 * u ^ 3 / 3, ?_, ?_⟩
    · have hB3 : 3 ∣ B := ⟨3 ^ m, by simp only [B, pow_succ']⟩
      obtain ⟨b, hb⟩ := hB3
      have hdiv : B ^ 2 * u ^ 3 / 3 = 3 * b ^ 2 * u ^ 3 := by
        rw [hb]
        have : (3 * b) ^ 2 * u ^ 3 = 3 * (3 * b ^ 2 * u ^ 3) := by ring
        rw [this, Nat.mul_div_right _ (by norm_num)]
      rw [hdiv, hb]
      have h3m : u + 3 * b * u ^ 2 + 3 * b ^ 2 * u ^ 3 = u + 3 * (b * u ^ 2 + b ^ 2 * u ^ 3) := by ring
      rw [h3m, Nat.add_mul_mod_self_left]
      exact hu3
    · rw [hcalc]
      congr 1
      have : 3 * B = 3 ^ (m + 1 + 1) := by simp only [B, pow_succ']
      rw [this]

lemma two_mul_three_pow_dvd_of_dvd_pow_sub_one (p : ℕ) (hp : p % 9 = 2 ∨ p % 9 = 5)
    (k d : ℕ) (hd : 0 < d) (hdvd : 3 ^ (k + 1) ∣ (p ^ d - 1)) :
    2 * 3 ^ k ∣ d := by
  have hp_pos : 1 ≤ p := by omega
  have hp_mod3 : p % 3 = 2 := by omega
  have hp2_mod3 : p ^ 2 % 3 = 1 := by
    rw [pow_two, Nat.mul_mod, hp_mod3]
  have hp2_mod9 : p ^ 2 % 9 ≠ 1 := by
    rw [pow_two, Nat.mul_mod]
    rcases hp with h | h <;> simp [h]
  have h2dvd : 2 ∣ d := by
    have h3 : 3 ∣ p ^ d - 1 := (pow_dvd_pow 3 (Nat.succ_pos k)).trans hdvd
    have hmod1 : p ^ d % 3 = 1 := by
      have hge1 : 1 ≤ p ^ d := Nat.one_le_pow d p hp_pos
      omega
    have hpow_mod : p ^ d % 3 = (2 ^ d) % 3 := by
      have hcon : p ≡ 2 [MOD 3] := hp_mod3
      exact hcon.pow d
    rw [hpow_mod] at hmod1
    by_contra hodd
    have hd_mod2 : d % 2 = 1 := by omega
    have h2pow : ∀ m : ℕ, 2 ^ (2 * m + 1) % 3 = 2 := by
      intro m
      induction m with
      | zero => rfl
      | succ n ihn =>
        have : 2 ^ (2 * (n + 1) + 1) = 4 * 2 ^ (2 * n + 1) := by ring
        rw [this, Nat.mul_mod, ihn]
    have hd_eq : d = 2 * (d / 2) + 1 := by omega
    rw [hd_eq, h2pow] at hmod1
    omega
  obtain ⟨m, rfl⟩ := h2dvd
  have hm_pos : 0 < m := by omega
  suffices h3k : 3 ^ k ∣ m by
    obtain ⟨q, rfl⟩ := h3k
    exact ⟨q, by ring⟩
  have hv_bound : ∀ v r : ℕ, r % 3 ≠ 0 → 3 ^ (k + 1) ∣ ((p ^ 2) ^ (3 ^ v * r) - 1) → k ≤ v := by
    intro v r hr3 hdiv
    by_contra hlt
    push Not at hlt
    obtain ⟨u, hu3, hpow⟩ := lte_three_step (p ^ 2) hp2_mod3 hp2_mod9 v
    have hmod : ∀ n : ℕ, (1 + 3 ^ (v + 1) * u) ^ n % 3 ^ (v + 2) =
        (1 + 3 ^ (v + 1) * (u * n)) % 3 ^ (v + 2) := by
      intro n
      induction n with
      | zero => simp
      | succ j ihj =>
        rw [pow_succ, Nat.mul_mod, ihj, ← Nat.mul_mod]
        have hstep : (1 + 3 ^ (v + 1) * (u * j)) * (1 + 3 ^ (v + 1) * u) =
            (1 + 3 ^ (v + 1) * (u * (j + 1))) + 3 ^ (v + 2) * (3 ^ v * u ^ 2 * j) := by
          have : 3 ^ (v + 1) * 3 ^ (v + 1) = 3 ^ (v + 2) * 3 ^ v := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          calc
            (1 + 3 ^ (v + 1) * (u * j)) * (1 + 3 ^ (v + 1) * u)
              = 1 + 3 ^ (v + 1) * (u * (j + 1)) + (3 ^ (v + 1) * 3 ^ (v + 1)) * (u ^ 2 * j) := by ring
            _ = 1 + 3 ^ (v + 1) * (u * (j + 1)) + (3 ^ (v + 2) * 3 ^ v) * (u ^ 2 * j) := by rw [this]
            _ = (1 + 3 ^ (v + 1) * (u * (j + 1))) + 3 ^ (v + 2) * (3 ^ v * u ^ 2 * j) := by ring
        rw [hstep, Nat.add_mul_mod_self_left]
    have hdiv2 : 3 ^ (v + 2) ∣ ((p ^ 2) ^ (3 ^ v * r) - 1) :=
      (pow_dvd_pow 3 (by omega : v + 2 ≤ k + 1)).trans hdiv
    have hge1 : 1 ≤ (p ^ 2) ^ (3 ^ v * r) := Nat.one_le_pow _ _ (by positivity)
    have hrem1 : (p ^ 2) ^ (3 ^ v * r) % 3 ^ (v + 2) = 1 := by
      have hgt1 : 1 < 3 ^ (v + 2) := by
        have : 3 ^ 1 ≤ 3 ^ (v + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        omega
      obtain ⟨q, hq⟩ := hdiv2
      have h1 : (p ^ 2) ^ (3 ^ v * r) = 3 ^ (v + 2) * q + 1 := by omega
      rw [h1, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hgt1]
    rw [pow_mul, hpow, hmod r] at hrem1
    have h3dvd : 3 ^ (v + 2) ∣ 3 ^ (v + 1) * (u * r) := by
      have hgt1 : 1 < 3 ^ (v + 2) := by
        have : 3 ^ 1 ≤ 3 ^ (v + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        omega
      rw [Nat.dvd_iff_mod_eq_zero]
      rw [Nat.add_mod, Nat.mod_eq_of_lt hgt1] at hrem1
      have hlt2 : 3 ^ (v + 1) * (u * r) % 3 ^ (v + 2) < 3 ^ (v + 2) := Nat.mod_lt _ (by positivity)
      by_cases h0 : 3 ^ (v + 1) * (u * r) % 3 ^ (v + 2) = 0
      · exact h0
      · have hle : 1 + 3 ^ (v + 1) * (u * r) % 3 ^ (v + 2) ≤ 3 ^ (v + 2) := by omega
        rcases lt_or_eq_of_le hle with hlt | heq
        · rw [Nat.mod_eq_of_lt hlt] at hrem1; omega
        · rw [heq, Nat.mod_self] at hrem1; omega
    have h3_ur : 3 ∣ u * r := by
      have hpow_eq : 3 ^ (v + 2) = 3 ^ (v + 1) * 3 := by rw [pow_succ]
      rw [hpow_eq] at h3dvd
      exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 3 ^ (v + 1))).mp h3dvd
    have hmod_ur : (u * r) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3_ur
    rw [Nat.mul_mod] at hmod_ur
    have : u % 3 = 1 ∨ u % 3 = 2 := by omega
    have : r % 3 = 1 ∨ r % 3 = 2 := by omega
    rcases ‹u % 3 = 1 ∨ u % 3 = 2› with hu | hu <;>
    rcases ‹r % 3 = 1 ∨ r % 3 = 2› with hr | hr <;>
    simp [hu, hr] at hmod_ur
  have hfactor : ∀ n : ℕ, 0 < n → ∃ v r : ℕ, r % 3 ≠ 0 ∧ n = 3 ^ v * r := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases h3 : n % 3 = 0
      · have hlt : n / 3 < n := Nat.div_lt_self hn (by norm_num)
        have hpos : 0 < n / 3 := by omega
        obtain ⟨v, r, hr3, hEq⟩ := ih (n / 3) hlt hpos
        refine ⟨v + 1, r, hr3, ?_⟩
        rw [pow_succ', mul_assoc, ← hEq]
        omega
      · exact ⟨0, n, h3, by simp⟩
  obtain ⟨v, r, hr3, rfl⟩ := hfactor m hm_pos
  have hdiv' : 3 ^ (k + 1) ∣ (p ^ 2) ^ (3 ^ v * r) - 1 := by
    rw [← pow_mul]
    exact hdvd
  have hkv : k ≤ v := hv_bound v r hr3 hdiv'
  exact (pow_dvd_pow 3 hkv).trans (dvd_mul_right (3 ^ v) r)

end LiftingTheExponentThree

section ExplicitIrreducible

noncomputable def explicitIrredPoly (p k : ℕ) : Polynomial (ZMod p) :=
  Polynomial.X ^ (2 * 3 ^ k) + Polynomial.X ^ (3 ^ k) + 1

lemma explicitIrredPoly_natDegree (p k : ℕ) [Fact p.Prime] :
    (explicitIrredPoly p k).natDegree = 2 * 3 ^ k := by
  unfold explicitIrredPoly
  have h1 : (Polynomial.X ^ (3 ^ k) + (1 : Polynomial (ZMod p))).natDegree < 2 * 3 ^ k := by
    have hle : (Polynomial.X ^ (3 ^ k) + (1 : Polynomial (ZMod p))).natDegree ≤ 3 ^ k := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      simp
    have hpos : 0 < 3 ^ k := by positivity
    omega
  have h2 : (Polynomial.X ^ (2 * 3 ^ k) : Polynomial (ZMod p)).natDegree = 2 * 3 ^ k := by simp
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [h2]; exact h1), h2]

lemma explicitIrredPoly_monic (p k : ℕ) [Fact p.Prime] :
    (explicitIrredPoly p k).Monic := by
  unfold explicitIrredPoly
  have h1 : (Polynomial.X ^ (3 ^ k) + (1 : Polynomial (ZMod p))).natDegree <
      (Polynomial.X ^ (2 * 3 ^ k) : Polynomial (ZMod p)).natDegree := by
    have hle : (Polynomial.X ^ (3 ^ k) + (1 : Polynomial (ZMod p))).natDegree ≤ 3 ^ k := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      simp
    have hpos : 0 < 3 ^ k := by positivity
    simp only [Polynomial.natDegree_X_pow]
    omega
  rw [add_assoc]
  exact (Polynomial.monic_X_pow (2 * 3 ^ k)).add_of_left (Polynomial.degree_lt_degree h1)

theorem explicitIrredPoly_irreducible (p k : ℕ) [Fact p.Prime] (hp : p % 9 = 2 ∨ p % 9 = 5) :
    Irreducible (explicitIrredPoly p k) := by
  classical
  set E := explicitIrredPoly p k
  have hE_monic : E.Monic := explicitIrredPoly_monic p k
  have hE_deg : E.natDegree = 2 * 3 ^ k := explicitIrredPoly_natDegree p k
  have hE_ne0 : E ≠ 0 := hE_monic.ne_zero
  have hE_not_unit : ¬ IsUnit E := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hpos : 0 < 2 * 3 ^ k := by positivity
    omega
  obtain ⟨q, hq_irred, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hE_not_unit hE_ne0
  have hq_ne0 : q ≠ 0 := hq_irred.ne_zero
  have hq_deg_pos : 0 < q.natDegree := by
    by_contra h0
    have hdeg0 : q.natDegree = 0 := by omega
    have hq_unit : IsUnit q := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      have hcoeff_ne : q.coeff 0 ≠ 0 := by
        intro hc
        apply hq_ne0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc, map_zero]
      exact (IsUnit.mk0 _ hcoeff_ne).map Polynomial.C
    exact hq_irred.not_isUnit hq_unit
  let I : Ideal (Polynomial (ZMod p)) := Ideal.span {q}
  have hI_max : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hq_irred
  let _instFieldK : Field (Polynomial (ZMod p) ⧸ I) := Ideal.Quotient.field I
  let mk : Polynomial (ZMod p) →+* (Polynomial (ZMod p) ⧸ I) := Ideal.Quotient.mk I
  let α : Polynomial (ZMod p) ⧸ I := mk Polynomial.X
  have hmkq : mk q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton q))
  have hmkE : mk E = 0 := by
    obtain ⟨g, hg⟩ := hq_dvd
    rw [hg, map_mul, hmkq, zero_mul]
  have hE_rel : α ^ (2 * 3 ^ k) + α ^ (3 ^ k) + 1 = 0 := by
    have h := hmkE
    simp only [E, explicitIrredPoly, map_add, map_pow, map_one] at h
    exact h
  have hα_pow : α ^ (3 ^ (k + 1)) = 1 := by
    have hmul : (α ^ (3 ^ k) - 1) * (α ^ (2 * 3 ^ k) + α ^ (3 ^ k) + 1) =
        α ^ (3 ^ (k + 1)) - 1 := by
      have h2 : α ^ (2 * 3 ^ k) = (α ^ (3 ^ k)) ^ 2 := by rw [← pow_mul, mul_comm]
      have h3 : α ^ (3 ^ (k + 1)) = (α ^ (3 ^ k)) ^ 3 := by rw [pow_succ, pow_mul]
      rw [h2, h3]; ring
    rw [hE_rel, mul_zero] at hmul
    exact sub_eq_zero.mp hmul.symm
  have hα_ne1 : α ^ (3 ^ k) ≠ 1 := by
    intro h1
    have h2 : α ^ (2 * 3 ^ k) = 1 := by rw [mul_comm, pow_mul, h1, one_pow]
    rw [h2, h1] at hE_rel
    have h3zero : (3 : Polynomial (ZMod p) ⧸ I) = 0 := by
      have : (1 : Polynomial (ZMod p) ⧸ I) + 1 + 1 = 3 := by norm_num
      rw [← this]; exact hE_rel
    have h3zmod : mk (Polynomial.C (3 : ZMod p)) = 0 := by
      simpa only [map_ofNat] using h3zero
    have h3ne : (3 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast h0)
      have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd3
      have hprime : p.Prime := Fact.out
      have h2le : 2 ≤ p := hprime.two_le
      have hp_eq : p = 2 ∨ p = 3 := by omega
      rcases hp_eq with rfl | rfl
      · exact absurd hdvd3 (by decide)
      · rcases hp with h | h <;> norm_num at h
    have hu : IsUnit (Polynomial.C (3 : ZMod p)) := (IsUnit.mk0 _ h3ne).map Polynomial.C
    have huK : IsUnit (mk (Polynomial.C (3 : ZMod p))) := hu.map mk
    rw [h3zmod] at huK
    exact not_isUnit_zero huK
  have hα_ne0 : α ≠ 0 := by
    intro h0
    have h1 : (0 : Polynomial (ZMod p) ⧸ I) ^ (3 ^ (k + 1)) = 0 := zero_pow (by positivity)
    rw [← h0, hα_pow] at h1
    exact one_ne_zero (h1.trans h0)
  have hord : orderOf α = 3 ^ (k + 1) := by
    have hdvd_ord : orderOf α ∣ 3 ^ (k + 1) := orderOf_dvd_of_pow_eq_one hα_pow
    obtain ⟨j, hjle, hjeq⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdvd_ord
    by_cases hjk : j ≤ k
    · exfalso
      apply hα_ne1
      have hdj : orderOf α ∣ 3 ^ k := by rw [hjeq]; exact pow_dvd_pow 3 hjk
      exact orderOf_dvd_iff_pow_eq_one.mp hdj
    · have : j = k + 1 := by omega
      rw [hjeq, this]
  have hq_monic_unit : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne0
  let qm : Polynomial (ZMod p) := Polynomial.C (q.leadingCoeff⁻¹) * q
  have hqm_monic : qm.Monic := by
    unfold qm
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hq_monic_unit]
  have hqm_deg : qm.natDegree = q.natDegree := by
    unfold qm
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hq_monic_unit)]
  have hI_eq : I = Ideal.span {qm} := by
    ext x
    simp only [I, Ideal.mem_span_singleton, qm]
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨Polynomial.C q.leadingCoeff * g, ?_⟩
      calc
        q * g = 1 * (q * g) := (one_mul _).symm
        _ = Polynomial.C (q.leadingCoeff⁻¹ * q.leadingCoeff) * (q * g) := by
            rw [inv_mul_cancel₀ hq_monic_unit, map_one]
        _ = Polynomial.C q.leadingCoeff⁻¹ * q * (Polynomial.C q.leadingCoeff * g) := by
            rw [map_mul]; ring
    · rintro ⟨g, rfl⟩
      exact ⟨Polynomial.C q.leadingCoeff⁻¹ * g, by ring⟩
  let toQ : (Fin q.natDegree → ZMod p) → (Polynomial (ZMod p) ⧸ I) :=
    fun c => mk (∑ j : Fin q.natDegree, Polynomial.C (c j) * Polynomial.X ^ j.val)
  have htoQ_bij : Function.Bijective toQ := by
    constructor
    · intro c₁ c₂ heq
      let p₁ : Polynomial (ZMod p) := ∑ j : Fin q.natDegree, Polynomial.C (c₁ j) * Polynomial.X ^ j.val
      let p₂ : Polynomial (ZMod p) := ∑ j : Fin q.natDegree, Polynomial.C (c₂ j) * Polynomial.X ^ j.val
      have hsub0 : mk (p₁ - p₂) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr heq
      have hmem : p₁ - p₂ ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hsub0
      rw [Ideal.mem_span_singleton] at hmem
      have hdeg_lt : ∀ c : Fin q.natDegree → ZMod p,
          (∑ j : Fin q.natDegree, Polynomial.C (c j) * Polynomial.X ^ j.val).natDegree < q.natDegree := by
        intro c
        have hle : (∑ j : Fin q.natDegree, Polynomial.C (c j) * Polynomial.X ^ j.val).natDegree ≤
            q.natDegree - 1 := by
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ => ?_)
          calc
            (Polynomial.C (c j) * Polynomial.X ^ j.val).natDegree
              ≤ (Polynomial.C (c j)).natDegree + (Polynomial.X ^ j.val).natDegree :=
                Polynomial.natDegree_mul_le
            _ = 0 + j.val := by simp
            _ ≤ q.natDegree - 1 := by omega
        omega
      have hp_eq : p₁ = p₂ := by
        by_contra hne
        have hle := Polynomial.natDegree_le_of_dvd hmem (sub_ne_zero.mpr hne)
        have hlt := lt_of_le_of_lt (Polynomial.natDegree_sub_le p₁ p₂)
          (max_lt (hdeg_lt c₁) (hdeg_lt c₂))
        omega
      funext j
      have hc1 : p₁.coeff j.val = c₁ j := by
        unfold p₁
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
        · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        · intro i _ hi
          have hne : j.val ≠ i.val := fun h => hi (Fin.ext h.symm)
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      have hc2 : p₂.coeff j.val = c₂ j := by
        unfold p₂
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
        · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        · intro i _ hi
          have hne : j.val ≠ i.val := fun h => hi (Fin.ext h.symm)
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      rw [← hc1, ← hc2, hp_eq]
    · intro z
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
      let r := f %ₘ qm
      have hr_deg : r.natDegree < q.natDegree := by
        rw [← hqm_deg]
        exact Polynomial.natDegree_modByMonic_lt f hqm_monic
          (fun h1 => by rw [h1, Polynomial.natDegree_one] at hqm_deg; omega)
      refine ⟨fun j => r.coeff j.val, ?_⟩
      have hr_eq : ∑ j : Fin q.natDegree, Polynomial.C (r.coeff j.val) * Polynomial.X ^ j.val = r := by
        ext n
        rw [Polynomial.finsetSum_coeff]
        by_cases hn : n < q.natDegree
        · rw [Finset.sum_eq_single ⟨n, hn⟩]
          · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          · intro j _ hj
            have hne : n ≠ j.val := fun h => hj (Fin.ext h.symm)
            simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [Finset.sum_eq_zero]
          · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
          · intro j _
            have hne : n ≠ j.val := by omega
            simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
      dsimp only [toQ]
      rw [hr_eq]
      have hdiff : f - r ∈ I := by
        rw [hI_eq, Ideal.mem_span_singleton]
        have hdiv := Polynomial.modByMonic_add_div f qm
        refine ⟨f /ₘ qm, ?_⟩
        calc
          f - r = (r + qm * (f /ₘ qm)) - r := by rw [hdiv]
          _ = qm * (f /ₘ qm) := by ring
      have hsub0 : mk (f - r) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hdiff
      rw [map_sub] at hsub0
      exact (sub_eq_zero.mp hsub0).symm
  let _instFintypeK : Fintype (Polynomial (ZMod p) ⧸ I) := Fintype.ofBijective toQ htoQ_bij
  have hcardK : Fintype.card (Polynomial (ZMod p) ⧸ I) = p ^ q.natDegree := by
    rw [← Fintype.card_of_bijective htoQ_bij]
    simp [ZMod.card]
  have hflt : α ^ (p ^ q.natDegree - 1) = 1 := by
    let u : (Polynomial (ZMod p) ⧸ I)ˣ := Units.mk0 α hα_ne0
    have hu_pow : u ^ (Fintype.card (Polynomial (ZMod p) ⧸ I)ˣ) = 1 := pow_card_eq_one
    have hcard_units : Fintype.card (Polynomial (ZMod p) ⧸ I)ˣ = p ^ q.natDegree - 1 := by
      rw [Fintype.card_units, hcardK]
    rw [hcard_units] at hu_pow
    exact congrArg Units.val hu_pow
  have hdvd_flt : 3 ^ (k + 1) ∣ p ^ q.natDegree - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hflt
  have h23dvd : 2 * 3 ^ k ∣ q.natDegree :=
    two_mul_three_pow_dvd_of_dvd_pow_sub_one p hp k q.natDegree hq_deg_pos hdvd_flt
  have hq_ge : E.natDegree ≤ q.natDegree := by
    rw [hE_deg]
    exact Nat.le_of_dvd hq_deg_pos h23dvd
  obtain ⟨g, hg⟩ := hq_dvd
  have hg_ne0 : g ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hg; exact hE_ne0 hg
  have hdeg_add : E.natDegree = q.natDegree + g.natDegree := by
    rw [hg, Polynomial.natDegree_mul hq_ne0 hg_ne0]
  have hg_deg0 : g.natDegree = 0 := by omega
  have hg_unit : IsUnit g := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg0]
    have hcoeff_ne : g.coeff 0 ≠ 0 := by
      intro hc; apply hg_ne0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg0, hc, map_zero]
    exact (IsUnit.mk0 _ hcoeff_ne).map Polynomial.C
  exact (Associated.irreducible ⟨hg_unit.unit, by simp [← hg]⟩ hq_irred)

end ExplicitIrreducible

end Erdos78CZ16
end

-- ===== Mod2s_TruncPolyExt_Deficit =====
section


open scoped BigOperators
open Finset Polynomial

namespace Erdos78CZ16

section FieldTruncPolyAffine

variable {F Y : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype Y] [Nonempty Y] [DecidableEq Y]

def fieldPolyEval {d : ℕ} (x : Fin (d + 1) → F) (r : F) : F :=
  ∑ i : Fin (d + 1), x i * r ^ i.val

noncomputable def fieldCoeffPoly {d : ℕ} (x : Fin (d + 1) → F) : Polynomial F :=
  ∑ i : Fin (d + 1), Polynomial.C (x i) * Polynomial.X ^ i.val

lemma fieldCoeffPoly_eval {d : ℕ} (x : Fin (d + 1) → F) (r : F) :
    (fieldCoeffPoly x).eval r = fieldPolyEval x r := by
  unfold fieldCoeffPoly fieldPolyEval
  simp [Polynomial.eval_finsetSum]

lemma fieldCoeffPoly_natDegree_le {d : ℕ} (x : Fin (d + 1) → F) :
    (fieldCoeffPoly x).natDegree ≤ d := by
  unfold fieldCoeffPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le d, fun i _ => ?_⟩
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_X_pow]
  omega

lemma fieldCoeffPoly_coeff {d : ℕ} (x : Fin (d + 1) → F) (i : Fin (d + 1)) :
    (fieldCoeffPoly x).coeff i.val = x i := by
  unfold fieldCoeffPoly
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · intro j _ hji
    have hne : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
  · intro hm; exact absurd (Finset.mem_univ i) hm

theorem fieldPolyEval_collision_card_le {d : ℕ} (x y : Fin (d + 1) → F) (hxy : x ≠ y) :
    (Finset.univ.filter (fun r : F => fieldPolyEval x r = fieldPolyEval y r)).card ≤ d := by
  let P : Polynomial F := fieldCoeffPoly x - fieldCoeffPoly y
  have hP_ne : P ≠ 0 := by
    intro h0
    apply hxy; funext i
    have hc := congrArg (fun q : Polynomial F => q.coeff i.val) h0
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_zero, fieldCoeffPoly_coeff] at hc
    exact sub_eq_zero.mp hc
  have hP_deg : P.natDegree ≤ d :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (fieldCoeffPoly_natDegree_le x) (fieldCoeffPoly_natDegree_le y))
  have hsub : Finset.univ.filter (fun r : F => fieldPolyEval x r = fieldPolyEval y r) ⊆ P.roots.toFinset := by
    intro r hr
    rw [Finset.mem_filter] at hr
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, fieldCoeffPoly_eval, hr.2, sub_self]
  calc
    (Finset.univ.filter (fun r : F => fieldPolyEval x r = fieldPolyEval y r)).card
      ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ d := hP_deg

theorem fieldAffineTrunc_isUniversal (proj : F → Y) (m : ℕ)
    (hfib : ∀ y : Y, (Finset.univ.filter (fun z : F => proj z = y)).card = m) :
    IsUniversalHash (fun (ab : F × F) (u : F) => proj (ab.1 * u + ab.2)) := by
  intro u₁ u₂ hne
  have hF_card : Fintype.card F = Fintype.card Y * m := by
    have h1 : Fintype.card F = ∑ y : Y, (Finset.univ.filter (fun z : F => proj z = y)).card := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    rw [h1]
    simp_rw [hfib]
    simp [Finset.sum_const, nsmul_eq_mul]
  let e : F × F ≃ F × F :=
    { toFun := fun ⟨a, b⟩ => (a * u₁ + b, a * u₂ + b)
      invFun := fun ⟨z₁, z₂⟩ => ((z₁ - z₂) * (u₁ - u₂)⁻¹, z₁ - (z₁ - z₂) * (u₁ - u₂)⁻¹ * u₁)
      left_inv := fun ⟨a, b⟩ => by
        have hsub : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
        ext <;> dsimp only
        · rw [show a * u₁ + b - (a * u₂ + b) = a * (u₁ - u₂) by ring, mul_assoc,
            mul_inv_cancel₀ hsub, mul_one]
        · rw [show a * u₁ + b - (a * u₂ + b) = a * (u₁ - u₂) by ring,
            show a * (u₁ - u₂) * (u₁ - u₂)⁻¹ * u₁ = a * ((u₁ - u₂) * (u₁ - u₂)⁻¹) * u₁ by ring,
            mul_inv_cancel₀ hsub, mul_one]
          ring
      right_inv := fun ⟨z₁, z₂⟩ => by
        have hsub : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
        ext <;> dsimp only
        · ring
        · have h1 : (z₁ - z₂) * (u₁ - u₂)⁻¹ * u₂ + (z₁ - (z₁ - z₂) * (u₁ - u₂)⁻¹ * u₁) =
              z₁ - (z₁ - z₂) * ((u₁ - u₂)⁻¹ * (u₁ - u₂)) := by ring
          rw [h1, inv_mul_cancel₀ hsub, mul_one]; ring }
  have hcoll_card : (Finset.univ.filter (fun ab : F × F =>
      proj (ab.1 * u₁ + ab.2) = proj (ab.1 * u₂ + ab.2))).card = Fintype.card Y * (m * m) := by
    have hbij : (Finset.univ.filter (fun ab : F × F =>
        proj (ab.1 * u₁ + ab.2) = proj (ab.1 * u₂ + ab.2))).card =
        (Finset.univ.filter (fun zz : F × F => proj zz.1 = proj zz.2)).card := by
      refine Finset.card_bij (fun ab _ => e ab) ?_ ?_ ?_
      · intro ab hab
        rw [Finset.mem_filter] at hab ⊢
        exact ⟨Finset.mem_univ _, hab.2⟩
      · intro ab₁ _ ab₂ _ heq; exact e.injective heq
      · intro zz hzz
        rw [Finset.mem_filter] at hzz
        refine ⟨e.symm zz, ?_, e.apply_symm_apply zz⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 := congrArg Prod.fst (e.apply_symm_apply zz)
        have h2 := congrArg Prod.snd (e.apply_symm_apply zz)
        dsimp only [e, Equiv.coe_fn_mk] at h1 h2
        rw [h1, h2]; exact hzz.2
    rw [hbij]
    have hpart : (Finset.univ.filter (fun zz : F × F => proj zz.1 = proj zz.2)).card =
        ∑ y : Y, (Finset.univ.filter (fun zz : F × F => proj zz.1 = y ∧ proj zz.2 = y)).card := by
      have h1 := Finset.card_eq_sum_card_fiberwise
        (f := fun zz : F × F => proj zz.1)
        (s := Finset.univ.filter (fun zz : F × F => proj zz.1 = proj zz.2))
        (t := (Finset.univ : Finset Y)) (fun _ _ => Finset.mem_univ _)
      rw [h1]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      congr 1; ext zz; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h12, h1y⟩; exact ⟨h1y, h12.symm.trans h1y⟩
      · rintro ⟨h1y, h2y⟩; exact ⟨h1y.trans h2y.symm, h1y⟩
    rw [hpart]
    have hprod_card : ∀ y : Y,
        (Finset.univ.filter (fun zz : F × F => proj zz.1 = y ∧ proj zz.2 = y)).card = m * m := by
      intro y
      have heq : Finset.univ.filter (fun zz : F × F => proj zz.1 = y ∧ proj zz.2 = y) =
          (Finset.univ.filter (fun z : F => proj z = y)) ×ˢ
          (Finset.univ.filter (fun z : F => proj z = y)) := by
        ext ⟨z₁, z₂⟩; simp
      rw [heq, Finset.card_product, hfib y]
    simp_rw [hprod_card]
    simp [Finset.sum_const, nsmul_eq_mul]
  dsimp only
  rw [hcoll_card, Fintype.card_prod, hF_card]
  have hY_ne : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm_ne : (m : ℝ) ≠ 0 := by
    intro hm0
    have hm0_nat : m = 0 := Nat.cast_eq_zero.mp hm0
    rw [hm0_nat, mul_zero] at hF_card
    exact Fintype.card_ne_zero hF_card
  push_cast
  field_simp [hY_ne, hm_ne]
  exact le_rfl

def fieldTruncPolyAffineExt {d : ℕ} (proj : F → Y)
    (s : F × (F × F)) (x : Fin (d + 1) → F) : Y :=
  proj (s.2.1 * fieldPolyEval x s.1 + s.2.2)

theorem fieldTruncPolyAffineExt_isAlmostUniversal {d : ℕ} (proj : F → Y) (m : ℕ)
    (hfib : ∀ y : Y, (Finset.univ.filter (fun z : F => proj z = y)).card = m) :
    IsAlmostUniversalHash (fieldTruncPolyAffineExt (d := d) proj)
      ((d : ℝ) / (Fintype.card F : ℝ)) := by
  have huniv := fieldAffineTrunc_isUniversal proj m hfib
  intro x₁ x₂ hne
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hS_pos : (0 : ℝ) < (Fintype.card (F × F) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlhs_eq :
      ((Finset.univ.filter (fun s : F × (F × F) =>
          fieldTruncPolyAffineExt proj s x₁ = fieldTruncPolyAffineExt proj s x₂)).card : ℝ) /
        (Fintype.card (F × (F × F)) : ℝ) =
      ∑ r : F, ∑ ab : F × F,
        if proj (ab.1 * fieldPolyEval x₁ r + ab.2) = proj (ab.1 * fieldPolyEval x₂ r + ab.2)
        then (1 : ℝ) / (Fintype.card (F × (F × F)) : ℝ) else 0 := by
    rw [← mul_one_div, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter, Fintype.sum_prod_type]
    rfl
  rw [hlhs_eq]
  have hsplit : ∀ r : F,
      (∑ ab : F × F, if proj (ab.1 * fieldPolyEval x₁ r + ab.2) = proj (ab.1 * fieldPolyEval x₂ r + ab.2)
        then (1 : ℝ) / (Fintype.card (F × (F × F)) : ℝ) else 0) ≤
      (if fieldPolyEval x₁ r = fieldPolyEval x₂ r then (1 : ℝ) / (Fintype.card F : ℝ)
        else (1 : ℝ) / (Fintype.card F : ℝ) * ((1 : ℝ) / (Fintype.card Y : ℝ))) := by
    intro r
    have hcard_prod : (Fintype.card (F × (F × F)) : ℝ) =
        (Fintype.card F : ℝ) * (Fintype.card (F × F) : ℝ) := by
      rw [Fintype.card_prod, Nat.cast_mul]
    by_cases hcol : fieldPolyEval x₁ r = fieldPolyEval x₂ r
    · simp only [hcol, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_prod]
      field_simp [hF_pos.ne', hS_pos.ne']
      exact le_rfl
    · simp only [hcol, ↓reduceIte]
      have h2 := huniv (fieldPolyEval x₁ r) (fieldPolyEval x₂ r) hcol
      have h2_sum : (∑ ab : F × F,
          if proj (ab.1 * fieldPolyEval x₁ r + ab.2) = proj (ab.1 * fieldPolyEval x₂ r + ab.2)
          then (1 : ℝ) / (Fintype.card (F × F) : ℝ) else 0) ≤ (1 : ℝ) / (Fintype.card Y : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        exact h2
      have hfactor : (∑ ab : F × F,
          if proj (ab.1 * fieldPolyEval x₁ r + ab.2) = proj (ab.1 * fieldPolyEval x₂ r + ab.2)
          then (1 : ℝ) / (Fintype.card (F × (F × F)) : ℝ) else 0) =
          (1 : ℝ) / (Fintype.card F : ℝ) *
          (∑ ab : F × F,
            if proj (ab.1 * fieldPolyEval x₁ r + ab.2) = proj (ab.1 * fieldPolyEval x₂ r + ab.2)
            then (1 : ℝ) / (Fintype.card (F × F) : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun ab _ => ?_)
        split_ifs
        · rw [hcard_prod]; ring
        · ring
      rw [hfactor]
      exact mul_le_mul_of_nonneg_left h2_sum (by positivity)
  calc
    ∑ r : F, ∑ ab : F × F,
        (if proj (ab.1 * fieldPolyEval x₁ r + ab.2) = proj (ab.1 * fieldPolyEval x₂ r + ab.2)
         then (1 : ℝ) / (Fintype.card (F × (F × F)) : ℝ) else 0)
      ≤ ∑ r : F, (if fieldPolyEval x₁ r = fieldPolyEval x₂ r then (1 : ℝ) / (Fintype.card F : ℝ)
          else (1 : ℝ) / (Fintype.card F : ℝ) * ((1 : ℝ) / (Fintype.card Y : ℝ))) :=
        Finset.sum_le_sum (fun r _ => hsplit r)
    _ ≤ ∑ r : F, ((if fieldPolyEval x₁ r = fieldPolyEval x₂ r then (1 : ℝ) / (Fintype.card F : ℝ) else 0) +
          (1 : ℝ) / (Fintype.card F : ℝ) * ((1 : ℝ) / (Fintype.card Y : ℝ))) := by
        refine Finset.sum_le_sum (fun r _ => ?_)
        have hnn : (0 : ℝ) ≤ (1 : ℝ) / (Fintype.card F : ℝ) * ((1 : ℝ) / (Fintype.card Y : ℝ)) := by positivity
        split_ifs <;> linarith
    _ = ((Finset.univ.filter (fun r : F => fieldPolyEval x₁ r = fieldPolyEval x₂ r)).card : ℝ) /
          (Fintype.card F : ℝ) + (1 : ℝ) / (Fintype.card Y : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have h1 : (Fintype.card F : ℝ) * ((1 : ℝ) / (Fintype.card F : ℝ) * ((1 : ℝ) / (Fintype.card Y : ℝ))) =
            (1 : ℝ) / (Fintype.card Y : ℝ) := by
          field_simp [hF_pos.ne']
        rw [h1, mul_one_div]
    _ ≤ (1 : ℝ) / (Fintype.card Y : ℝ) + (d : ℝ) / (Fintype.card F : ℝ) := by
        have hdeg : ((Finset.univ.filter (fun r : F => fieldPolyEval x₁ r = fieldPolyEval x₂ r)).card : ℝ) ≤ (d : ℝ) := by
          exact_mod_cast fieldPolyEval_collision_card_le x₁ x₂ hne
        have hdiv := div_le_div_of_nonneg_right hdeg hF_pos.le
        linarith

theorem fieldTruncPolyAffineExt_strongExt {d : ℕ} (proj : F → Y) (m : ℕ)
    (hfib : ∀ y : Y, (Finset.univ.filter (fun z : F => proj z = y)).card = m)
    (μ : FinDist (Fin (d + 1) → F)) (k : ℝ) (hk : μ.HasMinEntropy k) :
    FinDist.tvd (strongExtDist μ (fieldTruncPolyAffineExt (d := d) proj)) FinDist.univUniform ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card Y : ℝ) * ((2 : ℝ) ^ (-k) + (d : ℝ) / (Fintype.card F : ℝ))) :=
  almost_universal_lhl μ (fieldTruncPolyAffineExt proj) k ((d : ℝ) / (Fintype.card F : ℝ))
    (by positivity) (fieldTruncPolyAffineExt_isAlmostUniversal proj m hfib) hk

end FieldTruncPolyAffine

section DeficientSeedStrongExt

theorem strongExt_deficient_seed_tvd {S X Y : Type*}
    [Fintype S] [Fintype X] [Fintype Y] [Nonempty S] [Nonempty Y]
    [DecidableEq S] [DecidableEq Y]
    (μ_S : FinDist S) (μ_X : FinDist X) (Ext : S → X → Y) (C_def : ℝ)
    (hdef : ∀ s : S, μ_S.prob s ≤ C_def / (Fintype.card S : ℝ)) :
    FinDist.tvd ((μ_S.prod μ_X).map (fun p => (p.1, Ext p.1 p.2)))
      (μ_S.prod (FinDist.univUniform (α := Y))) ≤
    C_def * FinDist.tvd (strongExtDist μ_X Ext) FinDist.univUniform := by
  have hS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hY_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpt_gen : ∀ (ν : FinDist S) (s : S) (y : Y),
      ((ν.prod μ_X).map (fun p => (p.1, Ext p.1 p.2))).prob (s, y) =
      ν.prob s * (μ_X.map (Ext s)).prob y := by
    intro ν s y
    unfold FinDist.map FinDist.prod
    dsimp only
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single s]
    · rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases h : Ext s x = y <;> simp [h]
    · intro s' _ hs'
      refine Finset.sum_eq_zero (fun x _ => by simp [hs'])
    · intro hm; exact absurd (Finset.mem_univ s) hm
  have hpt_def := hpt_gen μ_S
  have hpt_unif : ∀ (s : S) (y : Y),
      (strongExtDist μ_X Ext).prob (s, y) =
      ((1 : ℝ) / (Fintype.card S : ℝ)) * (μ_X.map (Ext s)).prob y := by
    intro s y
    have h := hpt_gen (FinDist.univUniform (α := S)) s y
    unfold strongExtDist
    simpa only [FinDist.univUniform] using h
  unfold FinDist.tvd
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hsum_le :
      (∑ s : S, ∑ y : Y, |((μ_S.prod μ_X).map (fun p => (p.1, Ext p.1 p.2))).prob (s, y) -
        (μ_S.prod (FinDist.univUniform (α := Y))).prob (s, y)|) ≤
      C_def * (∑ s : S, ∑ y : Y, |(strongExtDist μ_X Ext).prob (s, y) -
        (FinDist.univUniform (α := S × Y)).prob (s, y)|) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun s _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun y _ => ?_)
    rw [hpt_def s y, hpt_unif s y]
    have hL : |μ_S.prob s * (μ_X.map (Ext s)).prob y -
        (μ_S.prod (FinDist.univUniform (α := Y))).prob (s, y)| =
        μ_S.prob s * |(μ_X.map (Ext s)).prob y - (1 : ℝ) / (Fintype.card Y : ℝ)| := by
      unfold FinDist.prod FinDist.univUniform
      dsimp only
      rw [← mul_sub, abs_mul, abs_of_nonneg (μ_S.nonneg s)]
    have hR : |(1 : ℝ) / (Fintype.card S : ℝ) * (μ_X.map (Ext s)).prob y -
        (FinDist.univUniform (α := S × Y)).prob (s, y)| =
        ((1 : ℝ) / (Fintype.card S : ℝ)) * |(μ_X.map (Ext s)).prob y - (1 : ℝ) / (Fintype.card Y : ℝ)| := by
      unfold FinDist.univUniform
      dsimp only
      rw [Fintype.card_prod, Nat.cast_mul, show (1 : ℝ) / ((Fintype.card S : ℝ) * (Fintype.card Y : ℝ)) =
        (1 : ℝ) / (Fintype.card S : ℝ) * ((1 : ℝ) / (Fintype.card Y : ℝ)) by ring,
        ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    rw [hL, hR]
    have hC : μ_S.prob s ≤ C_def * ((1 : ℝ) / (Fintype.card S : ℝ)) := by
      have := hdef s
      rwa [div_eq_mul_one_div] at this
    calc
      μ_S.prob s * |(μ_X.map (Ext s)).prob y - (1 : ℝ) / (Fintype.card Y : ℝ)|
        ≤ (C_def * ((1 : ℝ) / (Fintype.card S : ℝ))) *
            |(μ_X.map (Ext s)).prob y - (1 : ℝ) / (Fintype.card Y : ℝ)| :=
          mul_le_mul_of_nonneg_right hC (abs_nonneg _)
      _ = C_def * (((1 : ℝ) / (Fintype.card S : ℝ)) *
            |(μ_X.map (Ext s)).prob y - (1 : ℝ) / (Fintype.card Y : ℝ)|) := by ring
  linarith

end DeficientSeedStrongExt

end Erdos78CZ16
end

-- ===== Mod2t_BinFieldExt =====
section


open scoped BigOperators
open Finset Polynomial

namespace Erdos78CZ16

section ExplicitBinField

abbrev BinField (k : ℕ) :=
  Polynomial (ZMod 2) ⧸ Ideal.span ({explicitIrredPoly 2 k} : Set (Polynomial (ZMod 2)))

lemma explicitIrredPoly_two_irred (k : ℕ) : Irreducible (explicitIrredPoly 2 k) :=
  explicitIrredPoly_irreducible 2 k (Or.inl rfl)

lemma explicitIrredPoly_two_monic (k : ℕ) : (explicitIrredPoly 2 k).Monic :=
  explicitIrredPoly_monic 2 k

lemma explicitIrredPoly_two_natDegree (k : ℕ) : (explicitIrredPoly 2 k).natDegree = 2 * 3 ^ k :=
  explicitIrredPoly_natDegree 2 k

instance binField_isMaximal (k : ℕ) :
    (Ideal.span ({explicitIrredPoly 2 k} : Set (Polynomial (ZMod 2)))).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (explicitIrredPoly_two_irred k)

noncomputable instance binField_field (k : ℕ) : Field (BinField k) :=
  Ideal.Quotient.field _

noncomputable def bitsToPoly (k : ℕ) (v : Fin (2 * 3 ^ k) → ZMod 2) : Polynomial (ZMod 2) :=
  ∑ i : Fin (2 * 3 ^ k), Polynomial.C (v i) * Polynomial.X ^ i.val

lemma bitsToPoly_coeff (k : ℕ) (v : Fin (2 * 3 ^ k) → ZMod 2) (i : Fin (2 * 3 ^ k)) :
    (bitsToPoly k v).coeff i.val = v i := by
  unfold bitsToPoly
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · intro j _ hji
    have hne : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
  · intro hm; exact absurd (Finset.mem_univ i) hm

lemma bitsToPoly_degree_lt (k : ℕ) (v : Fin (2 * 3 ^ k) → ZMod 2) :
    (bitsToPoly k v).degree < (explicitIrredPoly 2 k).degree := by
  have hdegE : (explicitIrredPoly 2 k).degree = ((2 * 3 ^ k : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree (explicitIrredPoly_two_monic k).ne_zero,
      explicitIrredPoly_two_natDegree k]
  rw [hdegE]
  unfold bitsToPoly
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe (2 * 3 ^ k))]
  intro i _
  have h1 : (Polynomial.C (v i) * Polynomial.X ^ i.val).degree ≤ (i.val : WithBot ℕ) := by
    calc
      (Polynomial.C (v i) * Polynomial.X ^ i.val).degree
        ≤ (Polynomial.C (v i)).degree + (Polynomial.X ^ i.val).degree := Polynomial.degree_mul_le _ _
      _ ≤ (0 : WithBot ℕ) + (i.val : WithBot ℕ) := by
          rw [Polynomial.degree_X_pow]
          exact add_le_add (Polynomial.degree_C_le (a := v i)) le_rfl
      _ = (i.val : WithBot ℕ) := zero_add _
  exact h1.trans_lt (WithBot.coe_lt_coe.mpr i.isLt)

noncomputable def bitsToBinFieldEquiv (k : ℕ) :
    (Fin (2 * 3 ^ k) → ZMod 2) ≃ BinField k := by
  classical
  let E := explicitIrredPoly 2 k
  have hE_monic : E.Monic := explicitIrredPoly_two_monic k
  have hE_deg : E.natDegree = 2 * 3 ^ k := explicitIrredPoly_two_natDegree k
  refine
    { toFun := fun v => Ideal.Quotient.mk _ (bitsToPoly k v)
      invFun := fun z =>
        let r := (Quotient.out z) %ₘ E
        fun i => r.coeff i.val
      left_inv := fun v => by
        funext i
        dsimp only
        have hmk : Ideal.Quotient.mk (Ideal.span {E}) (Quotient.out (Ideal.Quotient.mk (Ideal.span {E}) (bitsToPoly k v))) =
            Ideal.Quotient.mk (Ideal.span {E}) (bitsToPoly k v) := Quotient.out_eq _
        have hdvd : E ∣ Quotient.out (Ideal.Quotient.mk (Ideal.span {E}) (bitsToPoly k v)) - bitsToPoly k v := by
          have hmem : Quotient.out (Ideal.Quotient.mk (Ideal.span {E}) (bitsToPoly k v)) - bitsToPoly k v ∈
              Ideal.span ({E} : Set (Polynomial (ZMod 2))) :=
            Ideal.Quotient.eq.mp hmk
          exact Ideal.mem_span_singleton.mp hmem
        have hmod_eq : (Quotient.out (Ideal.Quotient.mk (Ideal.span {E}) (bitsToPoly k v))) %ₘ E =
            bitsToPoly k v := by
          have hsub : Quotient.out (Ideal.Quotient.mk (Ideal.span {E}) (bitsToPoly k v)) =
              bitsToPoly k v + (Quotient.out (Ideal.Quotient.mk (Ideal.span {E}) (bitsToPoly k v)) - bitsToPoly k v) := by
            ring
          obtain ⟨q, hq⟩ := hdvd
          rw [hsub, hq, Polynomial.add_modByMonic,
            (Polynomial.modByMonic_eq_self_iff hE_monic).mpr (bitsToPoly_degree_lt k v)]
          have hmul : (E * q) %ₘ E = 0 :=
            (Polynomial.modByMonic_eq_zero_iff_dvd hE_monic).mpr (dvd_mul_right E q)
          rw [hmul, add_zero]
        rw [hmod_eq, bitsToPoly_coeff]
      right_inv := fun z => by
        dsimp only
        let r := (Quotient.out z) %ₘ E
        have hr_deg : r.degree < E.degree := Polynomial.degree_modByMonic_lt _ hE_monic
        have hr_eq : bitsToPoly k (fun i => r.coeff i.val) = r := by
          ext n
          by_cases hn : n < 2 * 3 ^ k
          · exact bitsToPoly_coeff k (fun i => r.coeff i.val) ⟨n, hn⟩
          · push Not at hn
            have hL : (bitsToPoly k (fun i => r.coeff i.val)).coeff n = 0 := by
              unfold bitsToPoly
              rw [Polynomial.finsetSum_coeff]
              refine Finset.sum_eq_zero (fun i _ => ?_)
              have hne : n ≠ i.val := by omega
              simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
            have hR : r.coeff n = 0 := by
              apply Polynomial.coeff_eq_zero_of_degree_lt
              have hdegE : E.degree = ((2 * 3 ^ k : ℕ) : WithBot ℕ) := by
                rw [Polynomial.degree_eq_natDegree hE_monic.ne_zero, hE_deg]
              rw [hdegE] at hr_deg
              exact hr_deg.trans_le (WithBot.coe_le_coe.mpr hn)
            rw [hL, hR]
        rw [hr_eq]
        have hdvd : E ∣ (r - Quotient.out z) := by
          have hdiv := Polynomial.modByMonic_add_div (Quotient.out z) E
          refine ⟨-(Quotient.out z /ₘ E), ?_⟩
          linear_combination hdiv
        have hquot_eq : Ideal.Quotient.mk (Ideal.span {E}) r =
            Ideal.Quotient.mk (Ideal.span {E}) (Quotient.out z) :=
          Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hdvd)
        rw [hquot_eq]
        exact Quotient.out_eq z }

noncomputable instance binField_fintype (k : ℕ) : Fintype (BinField k) :=
  Fintype.ofEquiv _ (bitsToBinFieldEquiv k)

noncomputable instance binField_decEq (k : ℕ) : DecidableEq (BinField k) :=
  Classical.decEq _

lemma binField_card (k : ℕ) : Fintype.card (BinField k) = 2 ^ (2 * 3 ^ k) := by
  have h := Fintype.card_congr (bitsToBinFieldEquiv k)
  simpa [Fintype.card_fun, ZMod.card] using h.symm

noncomputable def binFieldTrunc (k b : ℕ) (hb : b ≤ 2 * 3 ^ k) (z : BinField k) : Fin b → ZMod 2 :=
  fun i => (bitsToBinFieldEquiv k).symm z ⟨i.val, lt_of_lt_of_le i.isLt hb⟩

theorem binFieldTrunc_fiber_card (k b : ℕ) (hb : b ≤ 2 * 3 ^ k) (y : Fin b → ZMod 2) :
    (Finset.univ.filter (fun z : BinField k => binFieldTrunc k b hb z = y)).card =
      2 ^ (2 * 3 ^ k - b) := by
  classical
  let e := bitsToBinFieldEquiv k
  have hbij : (Finset.univ.filter (fun z : BinField k => binFieldTrunc k b hb z = y)).card =
      (Finset.univ : Finset (Fin (2 * 3 ^ k - b) → ZMod 2)).card := by
    refine Finset.card_bij
      (fun z _ => fun j : Fin (2 * 3 ^ k - b) => e.symm z ⟨b + j.val, by omega⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro z₁ hz₁ z₂ hz₂ heq
      apply e.symm.injective
      funext m
      by_cases hm : m.val < b
      · have h1 := congrFun (Finset.mem_filter.mp hz₁).2 ⟨m.val, hm⟩
        have h2 := congrFun (Finset.mem_filter.mp hz₂).2 ⟨m.val, hm⟩
        exact h1.trans h2.symm
      · have h3 := congrFun heq ⟨m.val - b, by omega⟩
        dsimp only at h3
        have hm_eq : (⟨b + (m.val - b), by omega⟩ : Fin (2 * 3 ^ k)) = m := Fin.ext (by dsimp only; omega)
        rwa [hm_eq] at h3
    · intro tail _
      let v : Fin (2 * 3 ^ k) → ZMod 2 := fun m =>
        if hm : m.val < b then y ⟨m.val, hm⟩ else tail ⟨m.val - b, by omega⟩
      refine ⟨e v, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        funext i
        unfold binFieldTrunc
        simp only [e, Equiv.symm_apply_apply, v, dif_pos i.isLt]
      · funext j
        simp only [e, Equiv.symm_apply_apply, v]
        have hnot : ¬ (b + j.val < b) := by omega
        simp only [dif_neg hnot]
        congr 1; exact Fin.ext (by dsimp only; omega)
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]

theorem binFieldTruncExt_strongExt (k b d : ℕ) (hb : b ≤ 2 * 3 ^ k)
    (μ : FinDist (Fin (d + 1) → BinField k)) (k_ent : ℝ) (hk : μ.HasMinEntropy k_ent) :
    FinDist.tvd
      (strongExtDist μ (fieldTruncPolyAffineExt (d := d) (binFieldTrunc k b hb)))
      FinDist.univUniform ≤
    (1 / 2 : ℝ) * Real.sqrt
      ((2 : ℝ) ^ b * ((2 : ℝ) ^ (-k_ent) + (d : ℝ) / (2 : ℝ) ^ (2 * 3 ^ k))) := by
  classical
  have h := fieldTruncPolyAffineExt_strongExt (d := d) (binFieldTrunc k b hb)
    (2 ^ (2 * 3 ^ k - b)) (binFieldTrunc_fiber_card k b hb) μ k_ent hk
  have hY : (Fintype.card (Fin b → ZMod 2) : ℝ) = (2 : ℝ) ^ b := by
    simp [Fintype.card_fun, ZMod.card]
  have hF : (Fintype.card (BinField k) : ℝ) = (2 : ℝ) ^ (2 * 3 ^ k) := by
    rw [binField_card k]; push_cast; rfl
  rw [hY, hF] at h
  exact h

end ExplicitBinField

end Erdos78CZ16
end

-- ===== LeafA_RunsBase =====
section

section

open ComplexityTheory
open Turing Computability

namespace Erdos78Pair

def RIn {σ : Type} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) : Prop :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

lemma RIn.single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    RIn f a (some b) 1 :=
  ⟨1, le_rfl, h⟩

lemma RIn.trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : RIn f a (some b) m₁) (h₂ : RIn f b c m₂) : RIn f a c (m₁ + m₂) := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

lemma RIn.mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : RIn f a b m) (hm : m ≤ m') : RIn f a b m' := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

lemma eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

lemma iterate_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

def pushCount {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushCount q + 1
  | .peek _ _ q => pushCount q
  | .pop _ _ q => pushCount q
  | .load _ q => pushCount q
  | .branch _ q₁ q₂ => pushCount q₁ + pushCount q₂
  | .goto _ => 0
  | .halt => 0

lemma stepAux_len {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + pushCount q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, pushCount]
    refine (ih _ _).trans ?_
    by_cases h : k = k'
    · subst h
      simp only [Function.update_self, List.length_cons]
      omega
    · rw [Function.update_of_ne h]
      omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, pushCount]
    exact ih _ _
  | pop k' f q ih =>
    simp only [TM2.stepAux, pushCount]
    refine (ih _ _).trans ?_
    by_cases h : k = k'
    · subst h
      simp only [Function.update_self, List.length_tail]
      omega
    · rw [Function.update_of_ne h]
  | load a q ih =>
    simp only [TM2.stepAux, pushCount]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, pushCount]
    cases f v
    · exact (ih₂ v S).trans (by omega)
    · exact (ih₁ v S).trans (by omega)
  | goto f => simp [TM2.stepAux, pushCount]
  | halt => simp [TM2.stepAux, pushCount]

lemma exists_pushBound (M : FinTM2) : ∃ B : ℕ, ∀ l, pushCount (M.m l) ≤ B := by
  let _ : Fintype M.Λ := M.ΛFin
  exact ⟨Finset.univ.sup (fun l => pushCount (M.m l)),
    fun l => Finset.le_sup (f := fun l => pushCount (M.m l)) (Finset.mem_univ l)⟩

lemma step_len (M : FinTM2) {B : ℕ} (hB : ∀ l, pushCount (M.m l) ≤ B)
    {c c' : TM2.Cfg M.Γ M.Λ M.σ} (h : M.step c = some c') (k : M.K) :
    (c'.stk k).length ≤ (c.stk k).length + B := by
  rcases c with ⟨_ | l, v, S⟩
  · exact absurd h (by simp [FinTM2.step, TM2.step])
  · have h' : some (TM2.stepAux (M.m l) v S) = some c' := h
    injection h' with h'
    subst h'
    exact (stepAux_len (M.m l) v S k).trans (Nat.add_le_add_left (hB l) _)

lemma iterate_len (M : FinTM2) {B : ℕ} (hB : ∀ l, pushCount (M.m l) ≤ B) (n : ℕ)
    (c c' : TM2.Cfg M.Γ M.Λ M.σ) (h : (flip bind M.step)^[n] (some c) = some c') (k : M.K) :
    (c'.stk k).length ≤ (c.stk k).length + n * B := by
  induction n generalizing c with
  | zero =>
    have h' : some c = some c' := h
    injection h' with h'
    subst h'
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    change (flip bind M.step)^[n] (M.step c) = some c' at h
    cases hs : M.step c with
    | none =>
      rw [hs, iterate_none] at h
      exact absurd h (by simp)
    | some c₁ =>
      rw [hs] at h
      have h1 := ih c₁ h
      have h2 := step_len M hB hs k
      rw [Nat.succ_mul]
      omega

lemma initList_stk_len (M : FinTM2) (s : List (M.Γ M.k₀)) (k : M.K) :
    ((initList M s).stk k).length ≤ s.length := by
  by_cases h : k = M.k₀
  · subst h
    simp [initList]
  · simp [initList, h]

lemma haltList_stk_self (M : FinTM2) (s : List (M.Γ M.k₁)) :
    (haltList M s).stk M.k₁ = s := by
  simp [haltList]

lemma haltList_stk_update (M : FinTM2) (s : List (M.Γ M.k₁)) :
    Function.update (haltList M s).stk M.k₁ [] = fun _ => [] := by
  funext k
  by_cases h : k = M.k₁
  · subst h
    simp
  · simp [haltList, h]

lemma out_len (M : FinTM2) {B : ℕ} (hB : ∀ l, pushCount (M.m l) ≤ B)
    {s : List (M.Γ M.k₀)} {out : List (M.Γ M.k₁)} {T : ℕ}
    (h : TM2OutputsInTime M s (some out) T) : out.length ≤ s.length + T * B := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  have h1 := iterate_len M hB n (initList M s) (haltList M out) hn M.k₁
  rw [haltList_stk_self] at h1
  have h2 := initList_stk_len M s M.k₁
  have h3 : n * B ≤ T * B := Nat.mul_le_mul_right B hle
  omega

lemma initList_stk (M : FinTM2) (s : List (M.Γ M.k₀)) :
    (initList M s).stk = Function.update (fun _ => []) M.k₀ s := by
  funext k
  by_cases h : k = M.k₀
  · subst h
    simp [initList]
  · simp [initList, h]

lemma haltList_stk (M : FinTM2) (s : List (M.Γ M.k₁)) :
    (haltList M s).stk = Function.update (fun _ => []) M.k₁ s := by
  funext k
  by_cases h : k = M.k₁
  · subst h
    simp [haltList]
  · simp [haltList, h]

lemma initList_eq (M : FinTM2) (s : List (M.Γ M.k₀)) :
    (⟨some M.main, M.initialState, Function.update (fun _ => []) M.k₀ s⟩ :
      TM2.Cfg M.Γ M.Λ M.σ) = initList M s := by
  have : initList M s = ⟨some M.main, M.initialState, (initList M s).stk⟩ := rfl
  rw [this, initList_stk]

lemma foldl_delimit {Γ : Type} (e : Bool → Γ) (s t : List Bool) :
    s.reverse.foldl (fun acc b => e true :: e b :: acc) (e false :: t.map e) =
      (BitstringEncoding.delimit s ++ t).map e := by
  induction s with
  | nil => rfl
  | cons b s ih => simp [List.foldl_append, BitstringEncoding.delimit, ih]

namespace Pr

inductive Ph
  | a
  | b
  | c
  | d
  deriving DecidableEq

instance : Fintype Ph :=
  ⟨{Ph.a, Ph.b, Ph.c, Ph.d}, by intro x; cases x <;> simp⟩

variable (M N : FinTM2) (eMi : M.Γ M.k₀ ≃ Bool) (eMo : M.Γ M.k₁ ≃ Bool)
  (eNi : N.Γ N.k₀ ≃ Bool) (eNo : N.Γ N.k₁ ≃ Bool)

abbrev PK : Type := Bool ⊕ (M.K ⊕ N.K)

abbrev PL : Type := M.Λ ⊕ (N.Λ ⊕ Ph)

abbrev PV : Type := M.σ × N.σ × Option Bool

abbrev PG : PK M N → Type := fun k =>
  Sum.casesOn (motive := fun _ => Type) k (fun _ => Bool)
    (fun k' => Sum.casesOn (motive := fun _ => Type) k' M.Γ N.Γ)

def pliftM : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (PG M N) (PL M N) (PV M N)
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.1) (pliftM q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (f v.1 o, v.2)) (pliftM q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (f v.1 o, v.2)) (pliftM q)
  | .load a q => .load (fun v => (a v.1, v.2)) (pliftM q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (pliftM q₁) (pliftM q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inl N.main))

def pliftN : TM2.Stmt N.Γ N.Λ N.σ → TM2.Stmt (PG M N) (PL M N) (PV M N)
  | .push k f q => .push (Sum.inr (Sum.inr k)) (fun v => f v.2.1) (pliftN q)
  | .peek k f q => .peek (Sum.inr (Sum.inr k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (pliftN q)
  | .pop k f q => .pop (Sum.inr (Sum.inr k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (pliftN q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (pliftN q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.1) (pliftN q₁) (pliftN q₂)
  | .goto f => .goto (fun v => Sum.inr (Sum.inl (f v.2.1)))
  | .halt => .goto (fun _ => Sum.inr (Sum.inr Ph.c))

def pprog : PL M N → TM2.Stmt (PG M N) (PL M N) (PV M N)
  | Sum.inl l => pliftM M N (M.m l)
  | Sum.inr (Sum.inl l) => pliftN M N (N.m l)
  | Sum.inr (Sum.inr Ph.a) =>
    .pop (Sum.inl false) (fun v (o : Option Bool) => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inl true) (fun v => v.2.2.getD false) <|
          .goto fun _ => Sum.inr (Sum.inr Ph.a))
        (.goto fun _ => Sum.inr (Sum.inr Ph.b))
  | Sum.inr (Sum.inr Ph.b) =>
    .pop (Sum.inl true) (fun v (o : Option Bool) => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inr (Sum.inl M.k₀)) (fun v => eMi.symm (v.2.2.getD false)) <|
          .push (Sum.inr (Sum.inr N.k₀)) (fun v => eNi.symm (v.2.2.getD false)) <|
          .goto fun _ => Sum.inr (Sum.inr Ph.b))
        (.goto fun _ => Sum.inl M.main)
  | Sum.inr (Sum.inr Ph.c) =>
    .pop (Sum.inr (Sum.inl M.k₁)) (fun v (o : Option (M.Γ M.k₁)) => (v.1, v.2.1, o.map eMo)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inl true) (fun v => v.2.2.getD false) <|
          .goto fun _ => Sum.inr (Sum.inr Ph.c))
        (.push (Sum.inr (Sum.inr N.k₁)) (fun _ => eNo.symm false) <|
          .goto fun _ => Sum.inr (Sum.inr Ph.d))
  | Sum.inr (Sum.inr Ph.d) =>
    .pop (Sum.inl true) (fun v (o : Option Bool) => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inr (Sum.inr N.k₁)) (fun v => eNo.symm (v.2.2.getD false)) <|
          .push (Sum.inr (Sum.inr N.k₁)) (fun _ => eNo.symm true) <|
          .goto fun _ => Sum.inr (Sum.inr Ph.d))
        .halt

def PM : FinTM2 :=
  letI := M.kFin
  letI := N.kFin
  letI := M.ΛFin
  letI := N.ΛFin
  letI := M.σFin
  letI := N.σFin
  { K := PK M N
    k₀ := Sum.inl false
    k₁ := Sum.inr (Sum.inr N.k₁)
    Γ := PG M N
    Λ := PL M N
    main := Sum.inr (Sum.inr Ph.a)
    σ := PV M N
    initialState := (M.initialState, N.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := pprog M N eMi eMo eNi eNo }

def pmk (i z : List Bool) (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    ∀ k : PK M N, List (PG M N k)
  | Sum.inl false => i
  | Sum.inl true => z
  | Sum.inr (Sum.inl k) => SM k
  | Sum.inr (Sum.inr k) => SN k

def pliftCfgM (SN : ∀ k, List (N.Γ k)) (c : TM2.Cfg M.Γ M.Λ M.σ) :
    TM2.Cfg (PG M N) (PL M N) (PV M N) :=
  ⟨some (c.l.elim (Sum.inr (Sum.inl N.main)) Sum.inl), (c.var, N.initialState, none),
    pmk M N [] [] c.stk SN⟩

def pliftCfgN (SM : ∀ k, List (M.Γ k)) (c : TM2.Cfg N.Γ N.Λ N.σ) :
    TM2.Cfg (PG M N) (PL M N) (PV M N) :=
  ⟨some (c.l.elim (Sum.inr (Sum.inr Ph.c)) (fun l => Sum.inr (Sum.inl l))),
    (M.initialState, c.var, none), pmk M N [] [] SM c.stk⟩

def pcfg (p : Ph) (o : Option Bool) (i z : List Bool) (SM : ∀ k, List (M.Γ k))
    (SN : ∀ k, List (N.Γ k)) : TM2.Cfg (PG M N) (PL M N) (PV M N) :=
  ⟨some (Sum.inr (Sum.inr p)), (M.initialState, N.initialState, o), pmk M N i z SM SN⟩

def pfin (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    TM2.Cfg (PG M N) (PL M N) (PV M N) :=
  ⟨none, (M.initialState, N.initialState, none), pmk M N [] [] SM SN⟩

variable {M N} {eMi eMo eNi eNo}

lemma pupd_I (i z : List Bool) (i' : List (PG M N (Sum.inl false)))
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    Function.update (pmk M N i z SM SN) (Sum.inl false) i' = pmk M N i' z SM SN := by
  funext k
  rcases k with (_ | _) | k | k <;> simp [Function.update, pmk]

lemma pupd_Z (i z : List Bool) (z' : List (PG M N (Sum.inl true)))
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    Function.update (pmk M N i z SM SN) (Sum.inl true) z' = pmk M N i z' SM SN := by
  funext k
  rcases k with (_ | _) | k | k <;> simp [Function.update, pmk]

lemma pupd_M (i z : List Bool) (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (k : M.K)
    (v : List (PG M N (Sum.inr (Sum.inl k)))) :
    Function.update (pmk M N i z SM SN) (Sum.inr (Sum.inl k)) v =
      pmk M N i z (Function.update SM k v) SN := by
  funext k'
  rcases k' with (_ | _) | k' | k'
  · simp [Function.update, pmk]
  · simp [Function.update, pmk]
  · by_cases h : k' = k
    · subst h
      simp [Function.update, pmk]
    · simp [Function.update, pmk, h]
  · simp [Function.update, pmk]

lemma pupd_N (i z : List Bool) (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (k : N.K)
    (v : List (PG M N (Sum.inr (Sum.inr k)))) :
    Function.update (pmk M N i z SM SN) (Sum.inr (Sum.inr k)) v =
      pmk M N i z SM (Function.update SN k v) := by
  funext k'
  rcases k' with (_ | _) | k' | k'
  · simp [Function.update, pmk]
  · simp [Function.update, pmk]
  · simp [Function.update, pmk]
  · by_cases h : k' = k
    · subst h
      simp [Function.update, pmk]
    · simp [Function.update, pmk, h]

lemma pstepAux_liftM (SN : ∀ k, List (N.Γ k)) (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ)
    (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (pliftM M N q) (v, N.initialState, none) (pmk M N [] [] S SN) =
      pliftCfgM M N SN (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [pliftM, TM2.stepAux]
    rw [pupd_M]
    exact ih _ _
  | peek k f q ih =>
    simp only [pliftM, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [pliftM, TM2.stepAux]
    rw [pupd_M]
    exact ih _ _
  | load a q ih =>
    simp only [pliftM, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [pliftM, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma pstep_liftM (SN : ∀ k, List (N.Γ k)) {c c' : TM2.Cfg M.Γ M.Λ M.σ}
    (h : M.step c = some c') :
    (PM M N eMi eMo eNi eNo).step (pliftCfgM M N SN c) = some (pliftCfgM M N SN c') := by
  rcases c with ⟨_ | l, v, S⟩
  · exact absurd h (by simp [FinTM2.step, TM2.step])
  · have h' : some (TM2.stepAux (M.m l) v S) = some c' := h
    injection h' with h'
    subst h'
    show some (TM2.stepAux (pliftM M N (M.m l)) (v, N.initialState, none)
      (pmk M N [] [] S SN)) = _
    exact congrArg some (pstepAux_liftM SN (M.m l) v S)

lemma piterate_liftM (SN : ∀ k, List (N.Γ k)) (n : ℕ) (c c' : TM2.Cfg M.Γ M.Λ M.σ)
    (h : (flip bind M.step)^[n] (some c) = some c') :
    (flip bind (PM M N eMi eMo eNi eNo).step)^[n] (some (pliftCfgM M N SN c)) =
      some (pliftCfgM M N SN c') := by
  induction n generalizing c with
  | zero =>
    have h' : some c = some c' := h
    injection h' with h'
    subst h'
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M.step)^[n] (M.step c) = some c' at h
    change (flip bind (PM M N eMi eMo eNi eNo).step)^[n]
      ((PM M N eMi eMo eNi eNo).step (pliftCfgM M N SN c)) = _
    cases hs : M.step c with
    | none =>
      rw [hs, iterate_none] at h
      exact absurd h (by simp)
    | some c₁ =>
      rw [hs] at h
      rw [pstep_liftM SN hs]
      exact ih c₁ h

lemma pstepAux_liftN (SM : ∀ k, List (M.Γ k)) (q : TM2.Stmt N.Γ N.Λ N.σ) (v : N.σ)
    (S : ∀ k, List (N.Γ k)) :
    TM2.stepAux (pliftN M N q) (M.initialState, v, none) (pmk M N [] [] SM S) =
      pliftCfgN M N SM (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [pliftN, TM2.stepAux]
    rw [pupd_N]
    exact ih _ _
  | peek k f q ih =>
    simp only [pliftN, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [pliftN, TM2.stepAux]
    rw [pupd_N]
    exact ih _ _
  | load a q ih =>
    simp only [pliftN, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [pliftN, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma pstep_liftN (SM : ∀ k, List (M.Γ k)) {c c' : TM2.Cfg N.Γ N.Λ N.σ}
    (h : N.step c = some c') :
    (PM M N eMi eMo eNi eNo).step (pliftCfgN M N SM c) = some (pliftCfgN M N SM c') := by
  rcases c with ⟨_ | l, v, S⟩
  · exact absurd h (by simp [FinTM2.step, TM2.step])
  · have h' : some (TM2.stepAux (N.m l) v S) = some c' := h
    injection h' with h'
    subst h'
    show some (TM2.stepAux (pliftN M N (N.m l)) (M.initialState, v, none)
      (pmk M N [] [] SM S)) = _
    exact congrArg some (pstepAux_liftN SM (N.m l) v S)

lemma piterate_liftN (SM : ∀ k, List (M.Γ k)) (n : ℕ) (c c' : TM2.Cfg N.Γ N.Λ N.σ)
    (h : (flip bind N.step)^[n] (some c) = some c') :
    (flip bind (PM M N eMi eMo eNi eNo).step)^[n] (some (pliftCfgN M N SM c)) =
      some (pliftCfgN M N SM c') := by
  induction n generalizing c with
  | zero =>
    have h' : some c = some c' := h
    injection h' with h'
    subst h'
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind N.step)^[n] (N.step c) = some c' at h
    change (flip bind (PM M N eMi eMo eNi eNo).step)^[n]
      ((PM M N eMi eMo eNi eNo).step (pliftCfgN M N SM c)) = _
    cases hs : N.step c with
    | none =>
      rw [hs, iterate_none] at h
      exact absurd h (by simp)
    | some c₁ =>
      rw [hs] at h
      rw [pstep_liftN SM hs]
      exact ih c₁ h

lemma prun_M (SN : ∀ k, List (N.Γ k)) {s : List (M.Γ M.k₀)} {out : List (M.Γ M.k₁)} {T : ℕ}
    (h : TM2OutputsInTime M s (some out) T) :
    RIn (PM M N eMi eMo eNi eNo).step (pliftCfgM M N SN (initList M s))
      (some (pliftCfgM M N SN (haltList M out))) T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  exact ⟨n, hle, piterate_liftM SN n (initList M s) (haltList M out) hn⟩

lemma prun_N (SM : ∀ k, List (M.Γ k)) {s : List (N.Γ N.k₀)} {out : List (N.Γ N.k₁)} {T : ℕ}
    (h : TM2OutputsInTime N s (some out) T) :
    RIn (PM M N eMi eMo eNi eNo).step (pliftCfgN M N SM (initList N s))
      (some (pliftCfgN M N SM (haltList N out))) T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  exact ⟨n, hle, piterate_liftN SM n (initList N s) (haltList N out) hn⟩

lemma pstep_a_cons (o : Option Bool) (c : Bool) (i z : List Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.a o (c :: i) z SM SN) =
      some (pcfg M N Ph.a (some c) i (c :: z) SM SN) := by
  show some (TM2.stepAux (pprog M N eMi eMo eNi eNo (Sum.inr (Sum.inr Ph.a)))
    (M.initialState, N.initialState, o) (pmk M N (c :: i) z SM SN)) = _
  simp [pprog, TM2.stepAux, pmk, pupd_I, pupd_Z, pcfg]

lemma pstep_a_nil (o : Option Bool) (z : List Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.a o [] z SM SN) =
      some (pcfg M N Ph.b none [] z SM SN) := by
  show some (TM2.stepAux (pprog M N eMi eMo eNi eNo (Sum.inr (Sum.inr Ph.a)))
    (M.initialState, N.initialState, o) (pmk M N [] z SM SN)) = _
  simp [pprog, TM2.stepAux, pmk, pupd_I, pupd_Z, pcfg]

lemma pstep_b_cons (o : Option Bool) (c : Bool) (z : List Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.b o [] (c :: z) SM SN) =
      some (pcfg M N Ph.b (some c) [] z (Function.update SM M.k₀ (eMi.symm c :: SM M.k₀))
        (Function.update SN N.k₀ (eNi.symm c :: SN N.k₀))) := by
  show some (TM2.stepAux (pprog M N eMi eMo eNi eNo (Sum.inr (Sum.inr Ph.b)))
    (M.initialState, N.initialState, o) (pmk M N [] (c :: z) SM SN)) = _
  simp [pprog, TM2.stepAux, pmk, pupd_Z, pupd_M, pupd_N, pcfg]

lemma pstep_b_nil (o : Option Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.b o [] [] SM SN) =
      some (pliftCfgM M N SN ⟨some M.main, M.initialState, SM⟩) := by
  show some (TM2.stepAux (pprog M N eMi eMo eNi eNo (Sum.inr (Sum.inr Ph.b)))
    (M.initialState, N.initialState, o) (pmk M N [] [] SM SN)) = _
  simp [pprog, TM2.stepAux, pmk, pupd_Z, pupd_M, pupd_N, pliftCfgM]

lemma pstep_c_cons (o : Option Bool) (c : M.Γ M.k₁) (s : List (M.Γ M.k₁)) (z : List Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (h : SM M.k₁ = c :: s) :
    (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.c o [] z SM SN) =
      some (pcfg M N Ph.c (some (eMo c)) [] (eMo c :: z) (Function.update SM M.k₁ s) SN) := by
  show some (TM2.stepAux (pprog M N eMi eMo eNi eNo (Sum.inr (Sum.inr Ph.c)))
    (M.initialState, N.initialState, o) (pmk M N [] z SM SN)) = _
  simp [pprog, TM2.stepAux, pmk, pupd_Z, pupd_M, pupd_N, pcfg, h]

lemma pstep_c_nil (o : Option Bool) (z : List Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (h : SM M.k₁ = []) :
    (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.c o [] z SM SN) =
      some (pcfg M N Ph.d none [] z (Function.update SM M.k₁ [])
        (Function.update SN N.k₁ (eNo.symm false :: SN N.k₁))) := by
  show some (TM2.stepAux (pprog M N eMi eMo eNi eNo (Sum.inr (Sum.inr Ph.c)))
    (M.initialState, N.initialState, o) (pmk M N [] z SM SN)) = _
  simp [pprog, TM2.stepAux, pmk, pupd_Z, pupd_M, pupd_N, pcfg, h]

lemma pstep_d_cons (o : Option Bool) (c : Bool) (z : List Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.d o [] (c :: z) SM SN) =
      some (pcfg M N Ph.d (some c) [] z SM
        (Function.update SN N.k₁ (eNo.symm true :: eNo.symm c :: SN N.k₁))) := by
  show some (TM2.stepAux (pprog M N eMi eMo eNi eNo (Sum.inr (Sum.inr Ph.d)))
    (M.initialState, N.initialState, o) (pmk M N [] (c :: z) SM SN)) = _
  simp [pprog, TM2.stepAux, pmk, pupd_Z, pupd_N, pcfg]

lemma pstep_d_nil (o : Option Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.d o [] [] SM SN) =
      some (pfin M N SM SN) := by
  show some (TM2.stepAux (pprog M N eMi eMo eNi eNo (Sum.inr (Sum.inr Ph.d)))
    (M.initialState, N.initialState, o) (pmk M N [] [] SM SN)) = _
  simp [pprog, TM2.stepAux, pmk, pupd_Z, pupd_N, pfin]

lemma prun_a (i : List Bool) (o : Option Bool) (z : List Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    RIn (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.a o i z SM SN)
      (some (pcfg M N Ph.b none [] (i.reverse ++ z) SM SN)) (i.length + 1) := by
  induction i generalizing o z with
  | nil => exact RIn.single (pstep_a_nil o z SM SN)
  | cons c i ih =>
    have h1 : RIn (PM M N eMi eMo eNi eNo).step _ _ 1 :=
      RIn.single (pstep_a_cons o c i z SM SN)
    have := RIn.trans h1 (ih (some c) (c :: z))
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma prun_b (z : List Bool) (o : Option Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    RIn (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.b o [] z SM SN)
      (some (pliftCfgM M N
        (Function.update SN N.k₀ ((z.map eNi.symm).reverse ++ SN N.k₀))
        ⟨some M.main, M.initialState,
          Function.update SM M.k₀ ((z.map eMi.symm).reverse ++ SM M.k₀)⟩))
      (z.length + 1) := by
  induction z generalizing o SM SN with
  | nil =>
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
    exact RIn.single (pstep_b_nil o SM SN)
  | cons c z ih =>
    have h1 : RIn (PM M N eMi eMo eNi eNo).step _ _ 1 :=
      RIn.single (pstep_b_cons o c z SM SN)
    have := RIn.trans h1 (ih (some c) _ _)
    simp only [Function.update_self, Function.update_idem] at this
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma prun_c (s : List (M.Γ M.k₁)) (o : Option Bool) (z : List Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (h : SM M.k₁ = s) :
    RIn (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.c o [] z SM SN)
      (some (pcfg M N Ph.d none [] ((s.map eMo).reverse ++ z) (Function.update SM M.k₁ [])
        (Function.update SN N.k₁ (eNo.symm false :: SN N.k₁)))) (s.length + 1) := by
  induction s generalizing o z SM with
  | nil => exact RIn.single (pstep_c_nil o z SM SN h)
  | cons c s ih =>
    have h1 : RIn (PM M N eMi eMo eNi eNo).step _ _ 1 :=
      RIn.single (pstep_c_cons o c s z SM SN h)
    have h2 := ih (some (eMo c)) (eMo c :: z) (Function.update SM M.k₁ s)
      (Function.update_self _ _ _)
    have := RIn.trans h1 h2
    simp only [Function.update_idem] at this
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma prun_d (z : List Bool) (o : Option Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) :
    RIn (PM M N eMi eMo eNi eNo).step (pcfg M N Ph.d o [] z SM SN)
      (some (pfin M N SM (Function.update SN N.k₁
        (z.foldl (fun acc b => eNo.symm true :: eNo.symm b :: acc) (SN N.k₁)))))
      (z.length + 1) := by
  induction z generalizing o SN with
  | nil =>
    simp only [List.foldl_nil, Function.update_eq_self]
    exact RIn.single (pstep_d_nil o SM SN)
  | cons c z ih =>
    have h1 : RIn (PM M N eMi eMo eNi eNo).step _ _ 1 :=
      RIn.single (pstep_d_cons o c z SM SN)
    have := RIn.trans h1 (ih (some c) _)
    simp only [Function.update_self, Function.update_idem] at this
    simpa [Nat.add_comm] using this

lemma pinitList (x : List Bool) :
    initList (PM M N eMi eMo eNi eNo) x =
      pcfg M N Ph.a none x [] (fun _ => []) (fun _ => []) := by
  simp only [initList, pcfg]
  congr 1
  funext k
  rcases k with (_ | _) | k | k <;> rfl

lemma phaltList (w : List (N.Γ N.k₁)) :
    pfin M N (fun _ => []) (Function.update (fun _ => []) N.k₁ w) =
      haltList (PM M N eMi eMo eNi eNo) w := by
  simp only [pfin, haltList]
  congr 1
  funext k
  rcases k with (_ | _) | k | k
  · rfl
  · rfl
  · rfl
  · by_cases h : k = N.k₁
    · subst h
      simp [pmk]
      split
      · rfl
      · rename_i hne
        exact absurd rfl hne
    · simp [pmk, h]
      split
      · rename_i heq
        exact absurd (Sum.inr_injective (Sum.inr_injective
          (heq : (Sum.inr (Sum.inr k) : PK M N) = Sum.inr (Sum.inr N.k₁)))) h
      · rfl

lemma pair_run {x s t : List Bool} {T₁ T₂ : ℕ}
    (h₁ : TM2OutputsInTime M (List.map eMi.symm x) (some (List.map eMo.symm s)) T₁)
    (h₂ : TM2OutputsInTime N (List.map eNi.symm x) (some (List.map eNo.symm t)) T₂) :
    RIn (PM M N eMi eMo eNi eNo).step (initList (PM M N eMi eMo eNi eNo) x)
      (some (haltList (PM M N eMi eMo eNi eNo)
        (List.map eNo.symm (BitstringEncoding.delimit s ++ t))))
      ((x.length + 1) + (x.length + 1) + T₁ + T₂ + (s.length + 1) + (s.length + 1)) := by
  rw [pinitList]
  have a1 := prun_a (eMi := eMi) (eMo := eMo) (eNi := eNi) (eNo := eNo) x none []
    (fun _ => []) (fun _ => [])
  have a2 : RIn (PM M N eMi eMo eNi eNo).step
      (pcfg M N Ph.b none [] (x.reverse ++ []) (fun _ => []) (fun _ => []))
      (some (pliftCfgM M N (initList N (List.map eNi.symm x)).stk
        (initList M (List.map eMi.symm x)))) (x.length + 1) := by
    have := prun_b (eMi := eMi) (eMo := eMo) (eNi := eNi) (eNo := eNo) (x.reverse ++ []) none
      (fun _ => []) (fun _ => [])
    have e1 : (List.map eMi.symm (x.reverse ++ [])).reverse ++ [] = List.map eMi.symm x := by
      simp [List.map_reverse]
    have e2 : (List.map eNi.symm (x.reverse ++ [])).reverse ++ [] = List.map eNi.symm x := by
      simp [List.map_reverse]
    have e3 : (x.reverse ++ []).length = x.length := by simp
    rw [e1, e2, e3, initList_eq, ← initList_stk] at this
    exact this
  have a3 := prun_M (eMi := eMi) (eMo := eMo) (eNi := eNi) (eNo := eNo)
    (initList N (List.map eNi.symm x)).stk h₁
  have a4 : RIn (PM M N eMi eMo eNi eNo).step
      (pliftCfgM M N (initList N (List.map eNi.symm x)).stk (haltList M (List.map eMo.symm s)))
      (some (pcfg M N Ph.c none [] [] (haltList M (List.map eMo.symm s)).stk
        (haltList N (List.map eNo.symm t)).stk)) T₂ :=
    prun_N (eMi := eMi) (eMo := eMo) (eNi := eNi) (eNo := eNo)
      (haltList M (List.map eMo.symm s)).stk h₂
  have a5 : RIn (PM M N eMi eMo eNi eNo).step
      (pcfg M N Ph.c none [] [] (haltList M (List.map eMo.symm s)).stk
        (haltList N (List.map eNo.symm t)).stk)
      (some (pcfg M N Ph.d none [] s.reverse (fun _ => [])
        (Function.update (fun _ => []) N.k₁ (eNo.symm false :: List.map eNo.symm t))))
      (s.length + 1) := by
    have := prun_c (eMi := eMi) (eMo := eMo) (eNi := eNi) (eNo := eNo) (List.map eMo.symm s)
      none [] (haltList M (List.map eMo.symm s)).stk (haltList N (List.map eNo.symm t)).stk
      (haltList_stk_self M _)
    have e1 : (List.map eMo (List.map eMo.symm s)).reverse ++ [] = s.reverse := by simp
    have e2 : (List.map eMo.symm s).length = s.length := by simp
    rw [e1, e2, haltList_stk_update, haltList_stk_self, haltList_stk N, Function.update_idem]
      at this
    rw [haltList_stk N]
    exact this
  have a6 : RIn (PM M N eMi eMo eNi eNo).step
      (pcfg M N Ph.d none [] s.reverse (fun _ => [])
        (Function.update (fun _ => []) N.k₁ (eNo.symm false :: List.map eNo.symm t)))
      (some (haltList (PM M N eMi eMo eNi eNo)
        (List.map eNo.symm (BitstringEncoding.delimit s ++ t)))) (s.length + 1) := by
    have := prun_d (eMi := eMi) (eMo := eMo) (eNi := eNi) (eNo := eNo) s.reverse none
      (fun _ => [])
      (Function.update (fun _ => []) N.k₁ (eNo.symm false :: List.map eNo.symm t))
    have e1 : s.reverse.length = s.length := by simp
    rw [Function.update_self, Function.update_idem, foldl_delimit, e1, phaltList] at this
    exact this
  exact ((((a1.trans a2).trans a3).trans a4).trans a5).trans a6

end Pr

open Pr in

theorem pair_polyTime {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] (f : α → β) (g : α → γ) (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun a : α => (f a, g a)) := by
  obtain ⟨M⟩ := hf
  obtain ⟨N⟩ := hg
  obtain ⟨B, hB⟩ := exists_pushBound M.tm
  refine ⟨{ tm := PM M.tm N.tm M.inputAlphabet M.outputAlphabet N.inputAlphabet N.outputAlphabet
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := N.outputAlphabet
            time := Polynomial.C 2 * (Polynomial.X + 1) + M.time + N.time +
              Polynomial.C 2 * (Polynomial.X + M.time * Polynomial.C B + 1)
            outputsFun := fun a => ?_ }⟩
  have hM := M.outputsFun a
  have hN := N.outputsFun a
  set x := (BitstringEncoding.toEncoding (α := α)).encode a with hx
  set s := (BitstringEncoding.toEncoding (α := β)).encode (f a) with hs
  set t := (BitstringEncoding.toEncoding (α := γ)).encode (g a) with ht
  have henc : (BitstringEncoding.toEncoding (α := β × γ)).encode (f a, g a) =
      BitstringEncoding.delimit s ++ t := rfl
  have hlen : s.length ≤ x.length + M.time.eval x.length * B := by
    have := out_len M.tm hB hM
    simpa using this
  have hrun := pair_run (M := M.tm) (N := N.tm) (eMi := M.inputAlphabet)
    (eMo := M.outputAlphabet) (eNi := N.inputAlphabet) (eNo := N.outputAlphabet)
    (x := x) (s := s) (t := t) hM hN
  have hb : (x.length + 1) + (x.length + 1) + M.time.eval x.length + N.time.eval x.length +
      (s.length + 1) + (s.length + 1) ≤
      (Polynomial.C 2 * (Polynomial.X + 1) + M.time + N.time +
        Polynomial.C 2 * (Polynomial.X + M.time * Polynomial.C B + 1)).eval x.length := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]
    generalize M.time.eval x.length * B = W at *
    omega
  have hin : List.map ((Equiv.refl Bool :
      (PM M.tm N.tm M.inputAlphabet M.outputAlphabet N.inputAlphabet N.outputAlphabet).Γ
        (PM M.tm N.tm M.inputAlphabet M.outputAlphabet N.inputAlphabet N.outputAlphabet).k₀ ≃
      Bool).invFun) x = x := List.map_id _
  have key : ∀ l : List Bool, l = x →
      TM2OutputsInTime
        (PM M.tm N.tm M.inputAlphabet M.outputAlphabet N.inputAlphabet N.outputAlphabet) l
        (some (List.map N.outputAlphabet.invFun
          ((BitstringEncoding.toEncoding (α := β × γ)).encode (f a, g a))))
        ((Polynomial.C 2 * (Polynomial.X + 1) + M.time + N.time +
          Polynomial.C 2 * (Polynomial.X + M.time * Polynomial.C B + 1)).eval x.length) := by
    rintro l rfl
    rw [henc]
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := hrun.mono hb
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  exact key _ hin

namespace Cm

variable (M N : FinTM2) (eo : M.Γ M.k₁ ≃ Bool) (ei : N.Γ N.k₀ ≃ Bool)

abbrev KK : Type := M.K ⊕ (N.K ⊕ Unit)

abbrev LL : Type := M.Λ ⊕ (N.Λ ⊕ Bool)

abbrev VV : Type := M.σ × N.σ × Option Bool

abbrev GG : KK M N → Type := fun k =>
  Sum.casesOn (motive := fun _ => Type) k M.Γ
    (fun k' => Sum.casesOn (motive := fun _ => Type) k' N.Γ (fun _ => Bool))

def liftM : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (GG M N) (LL M N) (VV M N)
  | .push k f q => .push (Sum.inl k) (fun v => f v.1) (liftM q)
  | .peek k f q => .peek (Sum.inl k) (fun v o => (f v.1 o, v.2)) (liftM q)
  | .pop k f q => .pop (Sum.inl k) (fun v o => (f v.1 o, v.2)) (liftM q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftM q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftM q₁) (liftM q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inr false))

def liftN : TM2.Stmt N.Γ N.Λ N.σ → TM2.Stmt (GG M N) (LL M N) (VV M N)
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (liftN q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftN q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftN q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (liftN q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.1) (liftN q₁) (liftN q₂)
  | .goto f => .goto (fun v => Sum.inr (Sum.inl (f v.2.1)))
  | .halt => .halt

def prog : LL M N → TM2.Stmt (GG M N) (LL M N) (VV M N)
  | Sum.inl l => liftM M N (M.m l)
  | Sum.inr (Sum.inl l) => liftN M N (N.m l)
  | Sum.inr (Sum.inr false) =>
    .pop (Sum.inl M.k₁) (fun v (o : Option (M.Γ M.k₁)) => (v.1, v.2.1, o.map eo)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inr (Sum.inr ())) (fun v => v.2.2.getD false) <|
          .goto fun _ => Sum.inr (Sum.inr false))
        (.goto fun _ => Sum.inr (Sum.inr true))
  | Sum.inr (Sum.inr true) =>
    .pop (Sum.inr (Sum.inr ())) (fun v (o : Option Bool) => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inr (Sum.inl N.k₀)) (fun v => ei.symm (v.2.2.getD false)) <|
          .goto fun _ => Sum.inr (Sum.inr true))
        (.goto fun _ => Sum.inr (Sum.inl N.main))

def Cmp : FinTM2 :=
  letI := M.kFin
  letI := N.kFin
  letI := M.ΛFin
  letI := N.ΛFin
  letI := M.σFin
  letI := N.σFin
  { K := KK M N
    k₀ := Sum.inl M.k₀
    k₁ := Sum.inr (Sum.inl N.k₁)
    Γ := GG M N
    Λ := LL M N
    main := Sum.inl M.main
    σ := VV M N
    initialState := (M.initialState, N.initialState, none)
    Γk₀Fin := M.Γk₀Fin
    m := prog M N eo ei }

def mk (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool) :
    ∀ k : KK M N, List (GG M N k)
  | Sum.inl k => SM k
  | Sum.inr (Sum.inl k) => SN k
  | Sum.inr (Sum.inr _) => a

variable {M N} {eo} {ei}

lemma upd_M (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool) (k : M.K)
    (v : List (GG M N (Sum.inl k))) :
    Function.update (mk M N SM SN a) (Sum.inl k) v = mk M N (Function.update SM k v) SN a := by
  funext k'
  rcases k' with k' | k' | k'
  · by_cases h : k' = k
    · subst h
      simp [Function.update, mk]
    · simp [Function.update, mk, h]
  · simp [Function.update, mk]
  · simp [Function.update, mk]

lemma upd_N (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool) (k : N.K)
    (v : List (GG M N (Sum.inr (Sum.inl k)))) :
    Function.update (mk M N SM SN a) (Sum.inr (Sum.inl k)) v =
      mk M N SM (Function.update SN k v) a := by
  funext k'
  rcases k' with k' | k' | k'
  · simp [Function.update, mk]
  · by_cases h : k' = k
    · subst h
      simp [Function.update, mk]
    · simp [Function.update, mk, h]
  · simp [Function.update, mk]

lemma upd_A (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool)
    (v : List (GG M N (Sum.inr (Sum.inr ())))) :
    Function.update (mk M N SM SN a) (Sum.inr (Sum.inr ())) v = mk M N SM SN v := by
  funext k'
  rcases k' with k' | k' | k'
  · simp [Function.update, mk]
  · simp [Function.update, mk]
  · simp [Function.update, mk]

lemma mk_nil : mk M N (fun _ => []) (fun _ => []) [] = fun _ => [] := by
  funext k
  rcases k with k | k | k <;> rfl

def liftCfgM (c : TM2.Cfg M.Γ M.Λ M.σ) : (Cmp M N eo ei).Cfg :=
  ⟨some (c.l.elim (Sum.inr (Sum.inr false)) Sum.inl), (c.var, N.initialState, none),
    mk M N c.stk (fun _ => []) []⟩

def liftCfgN (c : TM2.Cfg N.Γ N.Λ N.σ) : (Cmp M N eo ei).Cfg :=
  ⟨c.l.map (fun l => Sum.inr (Sum.inl l)), (M.initialState, c.var, none),
    mk M N (fun _ => []) c.stk []⟩

def cfg (b : Bool) (o : Option Bool) (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k))
    (a : List Bool) : (Cmp M N eo ei).Cfg :=
  ⟨some (Sum.inr (Sum.inr b)), (M.initialState, N.initialState, o), mk M N SM SN a⟩

lemma stepAux_liftM (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftM M N q) (v, N.initialState, none) (mk M N S (fun _ => []) []) =
      liftCfgM (eo := eo) (ei := ei) (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftM, TM2.stepAux]
    rw [upd_M]
    exact ih _ _
  | peek k f q ih =>
    simp only [liftM, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [liftM, TM2.stepAux]
    rw [upd_M]
    exact ih _ _
  | load a q ih =>
    simp only [liftM, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftM, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_liftM {c c' : TM2.Cfg M.Γ M.Λ M.σ} (h : M.step c = some c') :
    (Cmp M N eo ei).step (liftCfgM c) = some (liftCfgM c') := by
  rcases c with ⟨_ | l, v, S⟩
  · exact absurd h (by simp [FinTM2.step, TM2.step])
  · have h' : some (TM2.stepAux (M.m l) v S) = some c' := h
    injection h' with h'
    subst h'
    show some (TM2.stepAux (liftM M N (M.m l)) (v, N.initialState, none)
      (mk M N S (fun _ => []) [])) = _
    exact congrArg some (stepAux_liftM (eo := eo) (ei := ei) (M.m l) v S)

lemma iterate_liftM (n : ℕ) (c c' : TM2.Cfg M.Γ M.Λ M.σ)
    (h : (flip bind M.step)^[n] (some c) = some c') :
    (flip bind (Cmp M N eo ei).step)^[n] (some (liftCfgM c)) = some (liftCfgM c') := by
  induction n generalizing c with
  | zero =>
    have h' : some c = some c' := h
    injection h' with h'
    subst h'
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M.step)^[n] (M.step c) = some c' at h
    change (flip bind (Cmp M N eo ei).step)^[n] ((Cmp M N eo ei).step (liftCfgM c)) = _
    cases hs : M.step c with
    | none =>
      rw [hs, iterate_none] at h
      exact absurd h (by simp)
    | some c₁ =>
      rw [hs] at h
      rw [step_liftM hs]
      exact ih c₁ h

lemma stepAux_liftN (q : TM2.Stmt N.Γ N.Λ N.σ) (v : N.σ) (S : ∀ k, List (N.Γ k)) :
    TM2.stepAux (liftN M N q) (M.initialState, v, none) (mk M N (fun _ => []) S []) =
      liftCfgN (eo := eo) (ei := ei) (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftN, TM2.stepAux]
    rw [upd_N]
    exact ih _ _
  | peek k f q ih =>
    simp only [liftN, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [liftN, TM2.stepAux]
    rw [upd_N]
    exact ih _ _
  | load a q ih =>
    simp only [liftN, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftN, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_liftN (c : TM2.Cfg N.Γ N.Λ N.σ) :
    (Cmp M N eo ei).step (liftCfgN c) = (N.step c).map liftCfgN := by
  rcases c with ⟨_ | l, v, S⟩
  · rfl
  · show some (TM2.stepAux (liftN M N (N.m l)) (M.initialState, v, none)
      (mk M N (fun _ => []) S [])) = _
    rw [stepAux_liftN]
    rfl

lemma iterate_liftN (n : ℕ) (o : Option (TM2.Cfg N.Γ N.Λ N.σ)) :
    (flip bind (Cmp M N eo ei).step)^[n] (o.map liftCfgN) =
      ((flip bind N.step)^[n] o).map liftCfgN := by
  have hs : Function.Semiconj (Option.map (liftCfgN (M := M) (N := N) (eo := eo) (ei := ei)))
      (flip bind N.step) (flip bind (Cmp M N eo ei).step) := by
    intro o
    rcases o with _ | c
    · rfl
    · show (N.step c).map liftCfgN = (Cmp M N eo ei).step (liftCfgN c)
      rw [step_liftN]
  exact ((hs.iterate_right n) o).symm

lemma step_mv1_cons (o : Option Bool) (c : M.Γ M.k₁) (s : List (M.Γ M.k₁))
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool)
    (h : SM M.k₁ = c :: s) :
    (Cmp M N eo ei).step (cfg false o SM SN a) =
      some (cfg false (some (eo c)) (Function.update SM M.k₁ s) SN (eo c :: a)) := by
  show some (TM2.stepAux (prog M N eo ei (Sum.inr (Sum.inr false)))
    (M.initialState, N.initialState, o) (mk M N SM SN a)) = _
  simp [prog, TM2.stepAux, mk, upd_M, upd_A, cfg, h]
  rfl

lemma step_mv1_nil (o : Option Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool)
    (h : SM M.k₁ = []) :
    (Cmp M N eo ei).step (cfg false o SM SN a) =
      some (cfg true none (Function.update SM M.k₁ []) SN a) := by
  show some (TM2.stepAux (prog M N eo ei (Sum.inr (Sum.inr false)))
    (M.initialState, N.initialState, o) (mk M N SM SN a)) = _
  simp [prog, TM2.stepAux, mk, upd_M, upd_A, cfg, h]
  rfl

lemma step_mv2_cons (o : Option Bool) (c : Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool) :
    (Cmp M N eo ei).step (cfg true o SM SN (c :: a)) =
      some (cfg true (some c) SM (Function.update SN N.k₀ (ei.symm c :: SN N.k₀)) a) := by
  show some (TM2.stepAux (prog M N eo ei (Sum.inr (Sum.inr true)))
    (M.initialState, N.initialState, o) (mk M N SM SN (c :: a))) = _
  simp [prog, TM2.stepAux, mk, upd_N, upd_A, cfg]
  rfl

lemma step_mv2_nil (o : Option Bool) (SN : ∀ k, List (N.Γ k)) :
    (Cmp M N eo ei).step (cfg true o (fun _ => []) SN []) =
      some (liftCfgN ⟨some N.main, N.initialState, SN⟩) := by
  show some (TM2.stepAux (prog M N eo ei (Sum.inr (Sum.inr true)))
    (M.initialState, N.initialState, o) (mk M N (fun _ => []) SN [])) = _
  simp [prog, TM2.stepAux, mk, upd_N, upd_A, liftCfgN]
  rfl

lemma mv1_run (s : List (M.Γ M.k₁)) (o : Option Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool) (h : SM M.k₁ = s) :
    RIn (Cmp M N eo ei).step (cfg false o SM SN a)
      (some (cfg true none (Function.update SM M.k₁ []) SN ((s.map eo).reverse ++ a)))
      (s.length + 1) := by
  induction s generalizing o SM a with
  | nil => exact RIn.single (step_mv1_nil o SM SN a h)
  | cons c s ih =>
    have h1 := RIn.single (step_mv1_cons (eo := eo) (ei := ei) o c s SM SN a h)
    have h2 := ih (some (eo c)) (Function.update SM M.k₁ s) (eo c :: a)
      (Function.update_self _ _ _)
    have := RIn.trans h1 h2
    simp only [Function.update_idem] at this
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma mv2_run (a : List Bool) (o : Option Bool) (SN : ∀ k, List (N.Γ k)) :
    RIn (Cmp M N eo ei).step (cfg true o (fun _ => []) SN a)
      (some (liftCfgN ⟨some N.main, N.initialState,
        Function.update SN N.k₀ ((a.map ei.symm).reverse ++ SN N.k₀)⟩))
      (a.length + 1) := by
  induction a generalizing o SN with
  | nil =>
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
    exact RIn.single (step_mv2_nil o SN)
  | cons c a ih =>
    have := RIn.trans (RIn.single (step_mv2_cons (eo := eo) (ei := ei) o c (fun _ => []) SN a))
      (ih (some c) _)
    simp only [Function.update_self, Function.update_idem] at this
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma initList_Cmp (s : List (M.Γ M.k₀)) :
    initList (Cmp M N eo ei) s = liftCfgM (initList M s) := by
  simp only [initList, liftCfgM]
  congr 1
  funext k
  rcases k with k | k | k
  · by_cases h : k = M.k₀
    · subst h
      simp [mk]
      split
      · rfl
      · rename_i hne
        exact absurd rfl hne
    · simp [mk, h]
      split
      · rename_i heq
        exact absurd (Sum.inl_injective (heq : (Sum.inl k : KK M N) = Sum.inl M.k₀)) h
      · rfl
  · rfl
  · rfl

lemma initList_N (s : List (N.Γ N.k₀)) :
    liftCfgN (eo := eo) (ei := ei)
      ⟨some N.main, N.initialState, Function.update (fun _ => []) N.k₀ s⟩ =
      liftCfgN (eo := eo) (ei := ei) (initList N s) := by
  have : (initList N s) = ⟨some N.main, N.initialState, (initList N s).stk⟩ := rfl
  rw [this, initList_stk]

lemma haltList_Cmp (s : List (N.Γ N.k₁)) :
    liftCfgN (eo := eo) (ei := ei) (haltList N s) = haltList (Cmp M N eo ei) s := by
  simp only [liftCfgN, haltList]
  congr 1
  funext k
  rcases k with k | k | k
  · rfl
  · by_cases h : k = N.k₁
    · subst h
      simp [mk]
      split
      · rfl
      · rename_i hne
        exact absurd rfl hne
    · simp [mk, h]
      split
      · rename_i heq
        exact absurd (Sum.inl_injective (Sum.inr_injective
          (heq : (Sum.inr (Sum.inl k) : KK M N) = Sum.inr (Sum.inl N.k₁)))) h
      · rfl
  · rfl

lemma run_M {s : List (M.Γ M.k₀)} {out : List (M.Γ M.k₁)} {T : ℕ}
    (h : TM2OutputsInTime M s (some out) T) :
    RIn (Cmp M N eo ei).step (initList (Cmp M N eo ei) s)
      (some (cfg false none (haltList M out).stk (fun _ => []) [])) T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  refine ⟨n, hle, ?_⟩
  rw [initList_Cmp]
  exact iterate_liftM n (initList M s) (haltList M out) hn

lemma run_N {s : List (N.Γ N.k₀)} {out : List (N.Γ N.k₁)} {T : ℕ}
    (h : TM2OutputsInTime N s (some out) T) :
    RIn (Cmp M N eo ei).step (liftCfgN (initList N s))
      (some (haltList (Cmp M N eo ei) out)) T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  refine ⟨n, hle, ?_⟩
  have := iterate_liftN (M := M) (N := N) (eo := eo) (ei := ei) n (some (initList N s))
  change (flip bind (Cmp M N eo ei).step)^[n] (Option.map liftCfgN (some (initList N s))) = _
  rw [this]
  refine (congrArg (Option.map liftCfgN) hn).trans ?_
  show some (liftCfgN (haltList N out)) = _
  rw [haltList_Cmp]

lemma transfer_run (out : List (M.Γ M.k₁)) :
    RIn (Cmp M N eo ei).step (cfg false none (haltList M out).stk (fun _ => []) [])
      (some (liftCfgN (initList N (List.map ei.symm (List.map eo out)))))
      ((out.length + 1) + (out.length + 1)) := by
  have h2 := mv1_run (eo := eo) (ei := ei) out none (haltList M out).stk (fun _ => []) []
    (haltList_stk_self M out)
  rw [haltList_stk_update] at h2
  have h3 := mv2_run (M := M) (eo := eo) (ei := ei) ((out.map eo).reverse ++ []) none
    (fun _ => [])
  have hcfg : (List.map ei.symm ((out.map eo).reverse ++ [])).reverse ++ [] =
      List.map ei.symm (List.map eo out) := by
    simp [List.map_reverse]
  rw [hcfg, initList_N] at h3
  have hlen : ((out.map eo).reverse ++ []).length = out.length := by simp
  rw [hlen] at h3
  exact h2.trans h3

lemma comp_run {s : List (M.Γ M.k₀)} {mid : List Bool} {out : List (N.Γ N.k₁)} {T₁ T₂ : ℕ}
    (h₁ : TM2OutputsInTime M s (some (List.map eo.symm mid)) T₁)
    (h₂ : TM2OutputsInTime N (List.map ei.symm mid) (some out) T₂) :
    RIn (Cmp M N eo ei).step (initList (Cmp M N eo ei) s)
      (some (haltList (Cmp M N eo ei) out))
      (T₁ + ((mid.length + 1) + (mid.length + 1)) + T₂) := by
  have a1 := run_M (N := N) (eo := eo) (ei := ei) h₁
  have a2 := transfer_run (M := M) (N := N) (eo := eo) (ei := ei) (List.map eo.symm mid)
  have a3 := run_N (M := M) (eo := eo) (ei := ei) h₂
  have hmid : List.map eo (List.map eo.symm mid) = mid := by simp
  have hlen : (List.map eo.symm mid).length = mid.length := by simp
  rw [hmid, hlen] at a2
  exact (a1.trans a2).trans a3

end Cm

open Cm in

theorem comp_polyTime {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] (f : α → β) (g : β → γ) (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (g ∘ f) := by
  obtain ⟨M⟩ := hf
  obtain ⟨N⟩ := hg
  obtain ⟨B, hB⟩ := exists_pushBound M.tm
  refine ⟨{ tm := Cmp M.tm N.tm M.outputAlphabet N.inputAlphabet
            inputAlphabet := M.inputAlphabet
            outputAlphabet := N.outputAlphabet
            time := M.time + Polynomial.C 2 * (Polynomial.X + M.time * Polynomial.C B + 1) +
              N.time.comp (Polynomial.X + M.time * Polynomial.C B)
            outputsFun := fun a => ?_ }⟩
  have hM := M.outputsFun a
  have hN := N.outputsFun (f a)
  set x := (BitstringEncoding.toEncoding (α := α)).encode a with hx
  set y := (BitstringEncoding.toEncoding (α := β)).encode (f a) with hy
  have hlen : y.length ≤ x.length + M.time.eval x.length * B := by
    have := out_len M.tm hB hM
    simpa using this
  have hrun := comp_run (M := M.tm) (N := N.tm) (eo := M.outputAlphabet)
    (ei := N.inputAlphabet) (mid := y) hM hN
  have hb : M.time.eval x.length + ((y.length + 1) + (y.length + 1)) + N.time.eval y.length ≤
      (M.time + Polynomial.C 2 * (Polynomial.X + M.time * Polynomial.C B + 1) +
        N.time.comp (Polynomial.X + M.time * Polynomial.C B)).eval x.length := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_comp]
    have := eval_mono N.time hlen
    generalize M.time.eval x.length * B = W at *
    omega
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := hrun.mono hb
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

namespace Fs

inductive Ph
  | parse
  | erase
  | move
  deriving DecidableEq

instance : Fintype Ph :=
  ⟨{Ph.parse, Ph.erase, Ph.move}, by intro x; cases x <;> simp⟩

variable (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool)

abbrev G : Bool ⊕ M.K → Type := fun k => Sum.casesOn (motive := fun _ => Type) k (fun _ => Bool) M.Γ

def liftStmt : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Option Bool)
  | .push k f q => .push (Sum.inr k) (fun v => f v.1) (liftStmt q)
  | .peek k f q => .peek (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftStmt q)
  | .pop k f q => .pop (Sum.inr k) (fun v o => (f v.1 o, v.2)) (liftStmt q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftStmt q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftStmt q₁) (liftStmt q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .halt

def prog : M.Λ ⊕ Ph → TM2.Stmt (G M) (M.Λ ⊕ Ph) (M.σ × Option Bool)
  | Sum.inl l => liftStmt M (M.m l)
  | Sum.inr .parse =>
    .pop (Sum.inl false) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2 == some true)
        (.pop (Sum.inl false) (fun v o => (v.1, o)) <|
          .push (Sum.inl true) (fun v => v.2.getD false) <| .goto fun _ => Sum.inr .parse)
        (.goto fun _ => Sum.inr .erase)
  | Sum.inr .erase =>
    .pop (Sum.inl false) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome) (.goto fun _ => Sum.inr .erase)
        (.goto fun _ => Sum.inr .move)
  | Sum.inr .move =>
    .pop (Sum.inl true) (fun v o => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (Sum.inr M.k₀) (fun v => e.symm (v.2.getD false)) <|
          .goto fun _ => Sum.inr .move)
        (.goto fun _ => Sum.inl M.main)

def N : FinTM2 :=
  letI := M.kFin
  letI := M.ΛFin
  letI := M.σFin
  { K := Bool ⊕ M.K
    k₀ := Sum.inl false
    k₁ := Sum.inr M.k₁
    Γ := G M
    Λ := M.Λ ⊕ Ph
    main := Sum.inr .parse
    σ := M.σ × Option Bool
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prog M e }

def mk (i a : List Bool) (S : ∀ k, List (M.Γ k)) : ∀ k : Bool ⊕ M.K, List (G M k)
  | Sum.inl false => i
  | Sum.inl true => a
  | Sum.inr k => S k

variable {M} {e}

lemma upd_inp (i a : List Bool) (i' : List (G M (Sum.inl false))) (S : ∀ k, List (M.Γ k)) :
    Function.update (mk M i a S) (Sum.inl false) i' = mk M i' a S := by
  funext k
  rcases k with (_ | _) | k <;> simp [Function.update, mk]

lemma upd_aux (i a : List Bool) (a' : List (G M (Sum.inl true))) (S : ∀ k, List (M.Γ k)) :
    Function.update (mk M i a S) (Sum.inl true) a' = mk M i a' S := by
  funext k
  rcases k with (_ | _) | k <;> simp [Function.update, mk]

lemma upd_inr (i a : List Bool) (S : ∀ k, List (M.Γ k)) (k : M.K) (v : List (G M (Sum.inr k))) :
    Function.update (mk M i a S) (Sum.inr k) v = mk M i a (Function.update S k v) := by
  funext k'
  rcases k' with (_ | _) | k'
  · simp [Function.update, mk]
  · simp [Function.update, mk]
  · by_cases h : k' = k
    · subst h
      simp [Function.update, mk]
    · simp [Function.update, mk, h]

def liftCfg (c : TM2.Cfg M.Γ M.Λ M.σ) : (N M e).Cfg :=
  ⟨c.l.map Sum.inl, (c.var, none), mk M [] [] c.stk⟩

def cfg (l : Ph) (o : Option Bool) (i a : List Bool) (S : ∀ k, List (M.Γ k)) : (N M e).Cfg :=
  ⟨some (Sum.inr l), (M.initialState, o), mk M i a S⟩

lemma stepAux_lift (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftStmt M q) (v, none) (mk M [] [] S) = liftCfg (e := e) (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    rw [upd_inr]
    exact ih _ _
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    rw [upd_inr]
    exact ih _ _
  | load a q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_lift (c : TM2.Cfg M.Γ M.Λ M.σ) :
    (N M e).step (liftCfg c) = (M.step c).map liftCfg := by
  rcases c with ⟨_ | l, v, S⟩
  · rfl
  · show some (TM2.stepAux (liftStmt M (M.m l)) (v, none) (mk M [] [] S)) = _
    rw [stepAux_lift]
    rfl

lemma iterate_lift (n : ℕ) (o : Option (TM2.Cfg M.Γ M.Λ M.σ)) :
    (flip bind (N M e).step)^[n] (o.map liftCfg) = ((flip bind M.step)^[n] o).map liftCfg := by
  have hs : Function.Semiconj (Option.map (liftCfg (M := M) (e := e))) (flip bind M.step)
      (flip bind (N M e).step) := by
    intro o
    rcases o with _ | c
    · rfl
    · show (M.step c).map liftCfg = (N M e).step (liftCfg c)
      rw [step_lift]
  exact ((hs.iterate_right n) o).symm

lemma step_parse_false (o : Option Bool) (rest a : List Bool) (S : ∀ k, List (M.Γ k)) :
    (N M e).step (cfg .parse o (false :: rest) a S) = some (cfg .erase (some false) rest a S) := by
  show some (TM2.stepAux (prog M e (Sum.inr .parse)) (M.initialState, o)
    (mk M (false :: rest) a S)) = _
  simp [prog, TM2.stepAux, mk, upd_inp, upd_aux, upd_inr, cfg, liftCfg]
  rfl

lemma step_parse_true (o : Option Bool) (c : Bool) (rest a : List Bool)
    (S : ∀ k, List (M.Γ k)) :
    (N M e).step (cfg .parse o (true :: c :: rest) a S) =
      some (cfg .parse (some c) rest (c :: a) S) := by
  show some (TM2.stepAux (prog M e (Sum.inr .parse)) (M.initialState, o)
    (mk M (true :: c :: rest) a S)) = _
  simp [prog, TM2.stepAux, mk, upd_inp, upd_aux, upd_inr, cfg, liftCfg]
  rfl

lemma step_erase_cons (o : Option Bool) (b : Bool) (t a : List Bool) (S : ∀ k, List (M.Γ k)) :
    (N M e).step (cfg .erase o (b :: t) a S) = some (cfg .erase (some b) t a S) := by
  show some (TM2.stepAux (prog M e (Sum.inr .erase)) (M.initialState, o)
    (mk M (b :: t) a S)) = _
  simp [prog, TM2.stepAux, mk, upd_inp, upd_aux, upd_inr, cfg, liftCfg]
  rfl

lemma step_erase_nil (o : Option Bool) (a : List Bool) (S : ∀ k, List (M.Γ k)) :
    (N M e).step (cfg .erase o [] a S) = some (cfg .move none [] a S) := by
  show some (TM2.stepAux (prog M e (Sum.inr .erase)) (M.initialState, o) (mk M [] a S)) = _
  simp [prog, TM2.stepAux, mk, upd_inp, upd_aux, upd_inr, cfg, liftCfg]
  rfl

lemma step_move_cons (o : Option Bool) (c : Bool) (a : List Bool) (S : ∀ k, List (M.Γ k)) :
    (N M e).step (cfg .move o [] (c :: a) S) =
      some (cfg .move (some c) [] a
        (Function.update S M.k₀ (e.symm c :: S M.k₀))) := by
  show some (TM2.stepAux (prog M e (Sum.inr .move)) (M.initialState, o) (mk M [] (c :: a) S)) = _
  simp [prog, TM2.stepAux, mk, upd_inp, upd_aux, upd_inr, cfg, liftCfg]
  rfl

lemma step_move_nil (o : Option Bool) (S : ∀ k, List (M.Γ k)) :
    (N M e).step (cfg .move o [] [] S) = some (liftCfg ⟨some M.main, M.initialState, S⟩) := by
  show some (TM2.stepAux (prog M e (Sum.inr .move)) (M.initialState, o) (mk M [] [] S)) = _
  simp [prog, TM2.stepAux, mk, upd_inp, upd_aux, upd_inr, cfg, liftCfg]
  rfl

lemma parse_run (s : List Bool) (rest : List Bool) (a : List Bool) (o : Option Bool)
    (S : ∀ k, List (M.Γ k)) :
    RIn (N M e).step (cfg .parse o (BitstringEncoding.delimit s ++ rest) a S)
      (some (cfg .erase (some false) rest (s.reverse ++ a) S)) (s.length + 1) := by
  induction s generalizing a o with
  | nil => exact RIn.single (step_parse_false o rest a S)
  | cons c s ih =>
    have h1 := RIn.single (step_parse_true (M := M) (e := e) o c (BitstringEncoding.delimit s ++ rest) a S)
    have h2 := ih (c :: a) (some c)
    have := RIn.trans h1 h2
    simpa [BitstringEncoding.delimit, List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma erase_run (t a : List Bool) (o : Option Bool) (S : ∀ k, List (M.Γ k)) :
    RIn (N M e).step (cfg .erase o t a S) (some (cfg .move none [] a S)) (t.length + 1) := by
  induction t generalizing o with
  | nil => exact RIn.single (step_erase_nil o a S)
  | cons b t ih =>
    have := RIn.trans (RIn.single (step_erase_cons (M := M) (e := e) o b t a S)) (ih (some b))
    simpa [Nat.add_comm] using this

lemma move_run (a : List Bool) (o : Option Bool) (S : ∀ k, List (M.Γ k)) :
    RIn (N M e).step (cfg .move o [] a S)
      (some (liftCfg ⟨some M.main, M.initialState,
        Function.update S M.k₀ ((a.map e.symm).reverse ++ S M.k₀)⟩))
      (a.length + 1) := by
  induction a generalizing o S with
  | nil =>
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
    exact RIn.single (step_move_nil o S)
  | cons c a ih =>
    have := RIn.trans (RIn.single (step_move_cons (M := M) (e := e) o c a S)) (ih (some c) _)
    simp only [Function.update_self, Function.update_idem] at this
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma initList_N (l : List Bool) :
    initList (N M e) l = cfg .parse none l [] (fun _ => []) := by
  simp only [initList, cfg]
  congr 1
  funext k
  rcases k with (_ | _) | k
  · rfl
  · rfl
  · rfl

lemma initList_M (s : List (M.Γ M.k₀)) :
    liftCfg (e := e) ⟨some M.main, M.initialState, Function.update (fun _ => []) M.k₀ s⟩ =
      liftCfg (e := e) (initList M s) := by
  simp only [initList]
  congr 3
  funext k
  by_cases h : k = M.k₀
  · subst h
    simp
  · rw [Function.update_of_ne h, dif_neg h]

lemma haltList_lift (s : List (M.Γ M.k₁)) : liftCfg (e := e) (haltList M s) = haltList (N M e) s := by
  simp only [liftCfg, haltList]
  congr 1
  funext k
  rcases k with (_ | _) | k
  · rfl
  · rfl
  · by_cases h : k = M.k₁
    · subst h
      simp only [mk]
      split
      · split
        · rfl
        · rename_i hne
          exact absurd rfl hne
      · rename_i hne
        exact absurd trivial hne
    · simp only [mk, dif_neg h]
      split
      · rename_i heq
        exact absurd (Sum.inr_injective (heq : (Sum.inr k : Bool ⊕ M.K) = Sum.inr M.k₁)) h
      · rfl

variable (M e) in
lemma run_M {s : List (M.Γ M.k₀)} {out : List (M.Γ M.k₁)} {T : ℕ}
    (h : TM2OutputsInTime M s (some out) T) :
    RIn (N M e).step (liftCfg (e := e) (initList M s)) (some (haltList (N M e) out)) T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  refine ⟨n, hle, ?_⟩
  have := iterate_lift (M := M) (e := e) n (some (initList M s))
  change (flip bind (N M e).step)^[n] (Option.map liftCfg (some (initList M s))) = _
  rw [this]
  refine (congrArg (Option.map liftCfg) hn).trans ?_
  show some (liftCfg (haltList M out)) = _
  rw [haltList_lift]

end Fs

open Fs in

theorem comp_fst {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] (f : α → β) (hf : IsPolyTime f) :
    IsPolyTime (fun p : α × γ => f p.1) := by
  obtain ⟨M⟩ := hf
  refine ⟨{ tm := N M.tm M.inputAlphabet
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := M.outputAlphabet
            time := Polynomial.X + 2 + M.time
            outputsFun := fun p => ?_ }⟩
  set s := BitstringEncoding.bitEncode p.1 with hs
  set t := BitstringEncoding.bitEncode p.2 with ht
  have henc : (BitstringEncoding.toEncoding (α := α × γ)).encode p =
      BitstringEncoding.delimit s ++ t := rfl
  have hin : List.map ((Equiv.refl Bool : (N M.tm M.inputAlphabet).Γ (N M.tm M.inputAlphabet).k₀ ≃
      Bool).invFun) ((BitstringEncoding.toEncoding (α := α × γ)).encode p) =
      BitstringEncoding.delimit s ++ t := by
    rw [henc]; exact List.map_id _
  have hrun : RIn (N M.tm M.inputAlphabet).step (initList (N M.tm M.inputAlphabet) (BitstringEncoding.delimit s ++ t))
      (some (haltList (N M.tm M.inputAlphabet) (List.map M.outputAlphabet.invFun
        ((BitstringEncoding.toEncoding (α := β)).encode (f p.1)))))
      ((s.length + 1) + (t.length + 1) + (s.length + 1) + M.time.eval s.length) := by
    rw [initList_N]
    have h1 := parse_run (M := M.tm) (e := M.inputAlphabet) s t [] none (fun _ => [])
    have h2 := erase_run (M := M.tm) (e := M.inputAlphabet) t (s.reverse ++ []) (some false) (fun _ => [])
    have h3 := move_run (M := M.tm) (e := M.inputAlphabet) (s.reverse ++ []) none (fun _ => [])
    have h4 := run_M M.tm M.inputAlphabet (M.outputsFun p.1)
    have hcfg : (List.map M.inputAlphabet.symm (s.reverse ++ [])).reverse ++ [] =
        List.map M.inputAlphabet.invFun s := by
      simp [List.map_reverse]
    rw [hcfg, initList_M] at h3
    have hlen : (s.reverse ++ []).length = s.length := by simp
    rw [hlen] at h3
    exact ((h1.trans h2).trans h3).trans h4
  have hn : ((BitstringEncoding.toEncoding (α := α × γ)).encode p).length =
      2 * s.length + 1 + t.length := by
    rw [henc]; simp [BitstringEncoding.length_delimit]
  have hb : (s.length + 1) + (t.length + 1) + (s.length + 1) + M.time.eval s.length ≤
      (Polynomial.X + 2 + M.time).eval
        ((BitstringEncoding.toEncoding (α := α × γ)).encode p).length := by
    rw [hn]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    have := eval_mono M.time (show s.length ≤ 2 * s.length + 1 + t.length by omega)
    omega
  have key : ∀ l : List Bool, l = BitstringEncoding.delimit s ++ t →
      TM2OutputsInTime (N M.tm M.inputAlphabet) l
        (some (List.map M.outputAlphabet.invFun
          ((BitstringEncoding.toEncoding (α := β)).encode (f p.1))))
        ((Polynomial.X + 2 + M.time).eval
          ((BitstringEncoding.toEncoding (α := α × γ)).encode p).length) := by
    rintro l rfl
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := hrun.mono hb
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  exact key _ hin

end Erdos78Pair

end

section
open ComplexityTheory
open Turing Computability

namespace Erdos78While

def RIn {σ : Type} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) : Prop :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

lemma RIn.single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    RIn f a (some b) 1 :=
  ⟨1, le_rfl, h⟩

lemma RIn.trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : RIn f a (some b) m₁) (h₂ : RIn f b c m₂) : RIn f a c (m₁ + m₂) := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

lemma RIn.mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : RIn f a b m) (hm : m ≤ m') : RIn f a b m' := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

lemma eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

lemma iterate_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

lemma enc_pair {α : Type} [BitstringEncoding α] (p : Bool × α) :
    (BitstringEncoding.toEncoding (α := Bool × α)).encode p =
      true :: p.1 :: false :: BitstringEncoding.bitEncode p.2 := rfl

variable (M : FinTM2) (eo : M.Γ M.k₁ ≃ Bool) (ei : M.Γ M.k₀ ≃ Bool)

abbrev KK : Type := M.K ⊕ Unit

abbrev LL : Type := M.Λ ⊕ Option Bool

abbrev VV : Type := M.σ × Option Bool

abbrev GG : KK M → Type := fun k =>
  Sum.casesOn (motive := fun _ => Type) k M.Γ (fun _ => Bool)

def liftM : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (GG M) (LL M) (VV M)
  | .push k f q => .push (Sum.inl k) (fun v => f v.1) (liftM q)
  | .peek k f q => .peek (Sum.inl k) (fun v o => (f v.1 o, v.2)) (liftM q)
  | .pop k f q => .pop (Sum.inl k) (fun v o => (f v.1 o, v.2)) (liftM q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftM q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftM q₁) (liftM q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .goto (fun _ => Sum.inr none)

def prog : LL M → TM2.Stmt (GG M) (LL M) (VV M)
  | Sum.inl l => liftM M (M.m l)
  | Sum.inr none =>
    .pop (Sum.inl M.k₁) (fun v (_ : Option (M.Γ M.k₁)) => v) <|
    .pop (Sum.inl M.k₁) (fun v (o : Option (M.Γ M.k₁)) => (v.1, o.map eo)) <|
    .pop (Sum.inl M.k₁) (fun v (_ : Option (M.Γ M.k₁)) => v) <|
      .branch (fun v => v.2 == some true)
        (.load (fun v => (v.1, none)) .halt)
        (.goto fun _ => Sum.inr (some false))
  | Sum.inr (some false) =>
    .pop (Sum.inl M.k₁) (fun v (o : Option (M.Γ M.k₁)) => (v.1, o.map eo)) <|
      .branch (fun v => v.2.isSome)
        (.push (Sum.inr ()) (fun v => v.2.getD false) <|
          .goto fun _ => Sum.inr (some false))
        (.goto fun _ => Sum.inr (some true))
  | Sum.inr (some true) =>
    .pop (Sum.inr ()) (fun v (o : Option Bool) => (v.1, o)) <|
      .branch (fun v => v.2.isSome)
        (.push (Sum.inl M.k₀) (fun v => ei.symm (v.2.getD false)) <|
          .goto fun _ => Sum.inr (some true))
        (.goto fun _ => Sum.inl M.main)

def Wh : FinTM2 :=
  letI := M.kFin
  letI := M.ΛFin
  letI := M.σFin
  { K := KK M
    k₀ := Sum.inl M.k₀
    k₁ := Sum.inl M.k₁
    Γ := GG M
    Λ := LL M
    main := Sum.inl M.main
    σ := VV M
    initialState := (M.initialState, none)
    Γk₀Fin := M.Γk₀Fin
    m := prog M eo ei }

def mk (SM : ∀ k, List (M.Γ k)) (a : List Bool) : ∀ k : KK M, List (GG M k)
  | Sum.inl k => SM k
  | Sum.inr _ => a

variable {M} {eo} {ei}

lemma upd_M (SM : ∀ k, List (M.Γ k)) (a : List Bool) (k : M.K)
    (v : List (GG M (Sum.inl k))) :
    Function.update (mk M SM a) (Sum.inl k) v = mk M (Function.update SM k v) a := by
  funext k'
  rcases k' with k' | k'
  · by_cases h : k' = k
    · subst h
      simp [Function.update, mk]
    · simp [Function.update, mk, h]
  · simp [Function.update, mk]

lemma upd_A (SM : ∀ k, List (M.Γ k)) (a : List Bool)
    (v : List (GG M (Sum.inr ()))) :
    Function.update (mk M SM a) (Sum.inr ()) v = mk M SM v := by
  funext k'
  rcases k' with k' | k'
  · simp [Function.update, mk]
  · simp [Function.update, mk]

def liftCfgM (c : TM2.Cfg M.Γ M.Λ M.σ) : (Wh M eo ei).Cfg :=
  ⟨some (c.l.elim (Sum.inr none) Sum.inl), (c.var, none), mk M c.stk []⟩

def cfg (b : Bool) (o : Option Bool) (SM : ∀ k, List (M.Γ k)) (a : List Bool) :
    (Wh M eo ei).Cfg :=
  ⟨some (Sum.inr (some b)), (M.initialState, o), mk M SM a⟩

def post (SM : ∀ k, List (M.Γ k)) : (Wh M eo ei).Cfg :=
  ⟨some (Sum.inr none), (M.initialState, none), mk M SM []⟩

def fin (SM : ∀ k, List (M.Γ k)) : (Wh M eo ei).Cfg :=
  ⟨none, (M.initialState, none), mk M SM []⟩

lemma stepAux_liftM (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftM M q) (v, none) (mk M S []) =
      liftCfgM (eo := eo) (ei := ei) (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftM, TM2.stepAux]
    rw [upd_M]
    exact ih _ _
  | peek k f q ih =>
    simp only [liftM, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [liftM, TM2.stepAux]
    rw [upd_M]
    exact ih _ _
  | load a q ih =>
    simp only [liftM, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftM, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_liftM {c c' : TM2.Cfg M.Γ M.Λ M.σ} (h : M.step c = some c') :
    (Wh M eo ei).step (liftCfgM c) = some (liftCfgM c') := by
  rcases c with ⟨_ | l, v, S⟩
  · exact absurd h (by simp [FinTM2.step, TM2.step])
  · have h' : some (TM2.stepAux (M.m l) v S) = some c' := h
    injection h' with h'
    subst h'
    show some (TM2.stepAux (liftM M (M.m l)) (v, none) (mk M S [])) = _
    exact congrArg some (stepAux_liftM (eo := eo) (ei := ei) (M.m l) v S)

lemma iterate_liftM (n : ℕ) (c c' : TM2.Cfg M.Γ M.Λ M.σ)
    (h : (flip bind M.step)^[n] (some c) = some c') :
    (flip bind (Wh M eo ei).step)^[n] (some (liftCfgM c)) = some (liftCfgM c') := by
  induction n generalizing c with
  | zero =>
    have h' : some c = some c' := h
    injection h' with h'
    subst h'
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M.step)^[n] (M.step c) = some c' at h
    change (flip bind (Wh M eo ei).step)^[n] ((Wh M eo ei).step (liftCfgM c)) = _
    cases hs : M.step c with
    | none =>
      rw [hs, iterate_none] at h
      exact absurd h (by simp)
    | some c₁ =>
      rw [hs] at h
      rw [step_liftM hs]
      exact ih c₁ h

lemma step_post_true (c1 c2 c3 : M.Γ M.k₁) (s : List (M.Γ M.k₁))
    (SM : ∀ k, List (M.Γ k)) (h : SM M.k₁ = c1 :: c2 :: c3 :: s) (hc : eo c2 = true) :
    (Wh M eo ei).step (post SM) = some (fin (Function.update SM M.k₁ s)) := by
  show some (TM2.stepAux (prog M eo ei (Sum.inr none)) (M.initialState, none)
    (mk M SM [])) = _
  simp [prog, TM2.stepAux, mk, upd_M, fin, h, hc]
  rfl

lemma step_post_false (c1 c2 c3 : M.Γ M.k₁) (s : List (M.Γ M.k₁))
    (SM : ∀ k, List (M.Γ k)) (h : SM M.k₁ = c1 :: c2 :: c3 :: s) (hc : eo c2 = false) :
    (Wh M eo ei).step (post SM) =
      some (cfg false (some false) (Function.update SM M.k₁ s) []) := by
  show some (TM2.stepAux (prog M eo ei (Sum.inr none)) (M.initialState, none)
    (mk M SM [])) = _
  simp [prog, TM2.stepAux, mk, upd_M, cfg, h, hc]
  rfl

lemma step_mv1_cons (o : Option Bool) (c : M.Γ M.k₁) (s : List (M.Γ M.k₁))
    (SM : ∀ k, List (M.Γ k)) (a : List Bool) (h : SM M.k₁ = c :: s) :
    (Wh M eo ei).step (cfg false o SM a) =
      some (cfg false (some (eo c)) (Function.update SM M.k₁ s) (eo c :: a)) := by
  show some (TM2.stepAux (prog M eo ei (Sum.inr (some false)))
    (M.initialState, o) (mk M SM a)) = _
  simp [prog, TM2.stepAux, mk, upd_M, upd_A, cfg, h]
  rfl

lemma step_mv1_nil (o : Option Bool) (SM : ∀ k, List (M.Γ k)) (a : List Bool)
    (h : SM M.k₁ = []) :
    (Wh M eo ei).step (cfg false o SM a) =
      some (cfg true none (Function.update SM M.k₁ []) a) := by
  show some (TM2.stepAux (prog M eo ei (Sum.inr (some false)))
    (M.initialState, o) (mk M SM a)) = _
  simp [prog, TM2.stepAux, mk, upd_M, upd_A, cfg, h]
  rfl

lemma step_mv2_cons (o : Option Bool) (c : Bool) (SM : ∀ k, List (M.Γ k)) (a : List Bool) :
    (Wh M eo ei).step (cfg true o SM (c :: a)) =
      some (cfg true (some c) (Function.update SM M.k₀ (ei.symm c :: SM M.k₀)) a) := by
  show some (TM2.stepAux (prog M eo ei (Sum.inr (some true)))
    (M.initialState, o) (mk M SM (c :: a))) = _
  simp [prog, TM2.stepAux, mk, upd_M, upd_A, cfg]
  rfl

lemma step_mv2_nil (o : Option Bool) (SM : ∀ k, List (M.Γ k)) :
    (Wh M eo ei).step (cfg true o SM []) =
      some (liftCfgM ⟨some M.main, M.initialState, SM⟩) := by
  show some (TM2.stepAux (prog M eo ei (Sum.inr (some true)))
    (M.initialState, o) (mk M SM [])) = _
  simp [prog, TM2.stepAux, mk, upd_M, upd_A, liftCfgM]
  rfl

lemma mv1_run (s : List (M.Γ M.k₁)) (o : Option Bool)
    (SM : ∀ k, List (M.Γ k)) (a : List Bool) (h : SM M.k₁ = s) :
    RIn (Wh M eo ei).step (cfg false o SM a)
      (some (cfg true none (Function.update SM M.k₁ []) ((s.map eo).reverse ++ a)))
      (s.length + 1) := by
  induction s generalizing o SM a with
  | nil => exact RIn.single (step_mv1_nil o SM a h)
  | cons c s ih =>
    have h1 := RIn.single (step_mv1_cons (eo := eo) (ei := ei) o c s SM a h)
    have h2 := ih (some (eo c)) (Function.update SM M.k₁ s) (eo c :: a)
      (Function.update_self _ _ _)
    have := RIn.trans h1 h2
    simp only [Function.update_idem] at this
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma mv2_run (a : List Bool) (o : Option Bool) (SM : ∀ k, List (M.Γ k)) :
    RIn (Wh M eo ei).step (cfg true o SM a)
      (some (liftCfgM ⟨some M.main, M.initialState,
        Function.update SM M.k₀ ((a.map ei.symm).reverse ++ SM M.k₀)⟩))
      (a.length + 1) := by
  induction a generalizing o SM with
  | nil =>
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
    exact RIn.single (step_mv2_nil o SM)
  | cons c a ih =>
    have := RIn.trans (RIn.single (step_mv2_cons (eo := eo) (ei := ei) o c SM a))
      (ih (some c) _)
    simp only [Function.update_self, Function.update_idem] at this
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma initList_stk (M : FinTM2) (s : List (M.Γ M.k₀)) :
    (initList M s).stk = Function.update (fun _ => []) M.k₀ s := by
  funext k
  by_cases h : k = M.k₀
  · subst h
    simp [initList]
  · simp [initList, h]

lemma haltList_stk_self (M : FinTM2) (s : List (M.Γ M.k₁)) :
    (haltList M s).stk M.k₁ = s := by
  simp [haltList]

lemma haltList_stk_update (M : FinTM2) (s : List (M.Γ M.k₁)) :
    Function.update (haltList M s).stk M.k₁ [] = fun _ => [] := by
  funext k
  by_cases h : k = M.k₁
  · subst h
    simp
  · simp [haltList, h]

lemma haltList_stk_upd (M : FinTM2) (s t : List (M.Γ M.k₁)) :
    Function.update (haltList M s).stk M.k₁ t = (haltList M t).stk := by
  funext k
  by_cases h : k = M.k₁
  · subst h
    simp [haltList]
  · simp [haltList, h]

lemma initList_Wh (s : List (M.Γ M.k₀)) :
    initList (Wh M eo ei) s = liftCfgM (initList M s) := by
  simp only [initList, liftCfgM]
  congr 1
  funext k
  rcases k with k | k
  · by_cases h : k = M.k₀
    · subst h
      simp [mk]
      split
      · rfl
      · rename_i hne
        exact absurd rfl hne
    · simp [mk, h]
      split
      · rename_i heq
        exact absurd (Sum.inl_injective (heq : (Sum.inl k : KK M) = Sum.inl M.k₀)) h
      · rfl
  · rfl

lemma fin_haltList (s : List (M.Γ M.k₁)) :
    fin (eo := eo) (ei := ei) (haltList M s).stk = haltList (Wh M eo ei) s := by
  simp only [fin, haltList]
  congr 1
  funext k
  rcases k with k | k
  · by_cases h : k = M.k₁
    · subst h
      simp [mk]
      split
      · rfl
      · rename_i hne
        exact absurd rfl hne
    · simp [mk, h]
      split
      · rename_i heq
        exact absurd (Sum.inl_injective (heq : (Sum.inl k : KK M) = Sum.inl M.k₁)) h
      · rfl
  · rfl

lemma run_M {s : List (M.Γ M.k₀)} {out : List (M.Γ M.k₁)} {T : ℕ}
    (h : TM2OutputsInTime M s (some out) T) :
    RIn (Wh M eo ei).step (liftCfgM (initList M s))
      (some (post (haltList M out).stk)) T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  exact ⟨n, hle, iterate_liftM n (initList M s) (haltList M out) hn⟩

lemma round_true {s : List (M.Γ M.k₀)} {r : List Bool} {T : ℕ}
    (h : TM2OutputsInTime M s (some (List.map eo.symm (true :: true :: false :: r))) T) :
    RIn (Wh M eo ei).step (liftCfgM (initList M s))
      (some (haltList (Wh M eo ei) (List.map eo.symm r))) (T + 1) := by
  have a1 := run_M (eo := eo) (ei := ei) h
  have hs : (haltList M (List.map eo.symm (true :: true :: false :: r))).stk M.k₁ =
      eo.symm true :: eo.symm true :: eo.symm false :: List.map eo.symm r := by
    rw [haltList_stk_self]
    rfl
  have a2 := RIn.single (step_post_true (eo := eo) (ei := ei) _ _ _ _ _ hs (by simp))
  rw [haltList_stk_upd, fin_haltList] at a2
  exact a1.trans a2

lemma round_false {s : List (M.Γ M.k₀)} {r : List Bool} {T : ℕ}
    (h : TM2OutputsInTime M s (some (List.map eo.symm (true :: false :: false :: r))) T) :
    RIn (Wh M eo ei).step (liftCfgM (initList M s))
      (some (liftCfgM (initList M (List.map ei.symm r))))
      (T + 1 + ((r.length + 1) + (r.length + 1))) := by
  have a1 := run_M (eo := eo) (ei := ei) h
  have hs : (haltList M (List.map eo.symm (true :: false :: false :: r))).stk M.k₁ =
      eo.symm true :: eo.symm false :: eo.symm false :: List.map eo.symm r := by
    rw [haltList_stk_self]
    rfl
  have a2 := RIn.single (step_post_false (eo := eo) (ei := ei) _ _ _ _ _ hs (by simp))
  rw [haltList_stk_upd] at a2
  have a3 := mv1_run (eo := eo) (ei := ei) (List.map eo.symm r) (some false)
    (haltList M (List.map eo.symm r)).stk [] (haltList_stk_self M _)
  rw [haltList_stk_update] at a3
  have a4 := mv2_run (eo := eo) (ei := ei) ((List.map eo (List.map eo.symm r)).reverse ++ [])
    none (fun _ => [])
  have hcfg : (List.map ei.symm ((List.map eo (List.map eo.symm r)).reverse ++ [])).reverse ++ [] =
      List.map ei.symm r := by
    simp [List.map_reverse]
  have hinit : (⟨some M.main, M.initialState,
      Function.update (fun _ => []) M.k₀ (List.map ei.symm r)⟩ : TM2.Cfg M.Γ M.Λ M.σ) =
      initList M (List.map ei.symm r) := by
    have : initList M (List.map ei.symm r) =
        ⟨some M.main, M.initialState, (initList M (List.map ei.symm r)).stk⟩ := rfl
    rw [this, initList_stk]
  rw [hcfg, hinit] at a4
  have hlen1 : (List.map eo.symm r).length = r.length := by simp
  have hlen2 : ((List.map eo (List.map eo.symm r)).reverse ++ []).length = r.length := by simp
  rw [hlen1] at a3
  rw [hlen2] at a4
  exact (a1.trans a2).trans (a3.trans a4)

lemma loop_run {α : Type} [BitstringEncoding α] (F : α → Bool × α)
    (Mc : TM2ComputableInPolyTime (BitstringEncoding.toEncoding (α := α)).encode
      (BitstringEncoding.toEncoding (α := Bool × α)).encode F) (L : ℕ) (n : ℕ) :
    ∀ a : α,
      (∀ i ≤ n, (BitstringEncoding.bitEncode ((fun a => (F a).2)^[i] a)).length ≤ L) →
      (∀ i < n, (F ((fun a => (F a).2)^[i] a)).1 = false) →
      (F ((fun a => (F a).2)^[n] a)).1 = true →
      RIn (Wh Mc.tm Mc.outputAlphabet Mc.inputAlphabet).step
        (liftCfgM (initList Mc.tm
          (List.map Mc.inputAlphabet.symm (BitstringEncoding.bitEncode a))))
        (some (haltList (Wh Mc.tm Mc.outputAlphabet Mc.inputAlphabet)
          (List.map Mc.outputAlphabet.symm
            (BitstringEncoding.bitEncode (F ((fun a => (F a).2)^[n] a)).2))))
        ((n + 1) * (Mc.time.eval L + 2 * L + 3)) := by
  induction n with
  | zero =>
    intro a hL _ htrue
    have h0 : (F a).1 = true := htrue
    have hlen : (BitstringEncoding.bitEncode a).length ≤ L := hL 0 le_rfl
    have hM : TM2OutputsInTime Mc.tm
        (List.map Mc.inputAlphabet.symm (BitstringEncoding.bitEncode a))
        (some (List.map Mc.outputAlphabet.symm
          (true :: true :: false :: BitstringEncoding.bitEncode (F a).2)))
        (Mc.time.eval (BitstringEncoding.bitEncode a).length) := by
      have := Mc.outputsFun a
      rw [enc_pair, h0] at this
      exact this
    have hr := round_true (ei := Mc.inputAlphabet) hM
    have ht := eval_mono Mc.time hlen
    exact hr.mono (by omega)
  | succ n ih =>
    intro a hL hfalse htrue
    have h0 : (F a).1 = false := hfalse 0 (by omega)
    have hlen : (BitstringEncoding.bitEncode a).length ≤ L := hL 0 (by omega)
    have hlen' : (BitstringEncoding.bitEncode (F a).2).length ≤ L := hL 1 (by omega)
    have hM : TM2OutputsInTime Mc.tm
        (List.map Mc.inputAlphabet.symm (BitstringEncoding.bitEncode a))
        (some (List.map Mc.outputAlphabet.symm
          (true :: false :: false :: BitstringEncoding.bitEncode (F a).2)))
        (Mc.time.eval (BitstringEncoding.bitEncode a).length) := by
      have := Mc.outputsFun a
      rw [enc_pair, h0] at this
      exact this
    have hr := round_false (ei := Mc.inputAlphabet) hM
    have hi := ih (F a).2 (fun i hi => hL (i + 1) (by omega))
      (fun i hi => hfalse (i + 1) (by omega)) htrue
    have ht := eval_mono Mc.time hlen
    have hmul : (n + 1 + 1) * (Mc.time.eval L + 2 * L + 3) =
        (n + 1) * (Mc.time.eval L + 2 * L + 3) + (Mc.time.eval L + 2 * L + 3) := by ring
    refine (hr.trans hi).mono ?_
    rw [hmul]
    generalize (n + 1) * (Mc.time.eval L + 2 * L + 3) = Y
    omega

end Erdos78While

open Erdos78While

theorem Erdos78While.while_polyTime {α : Type} [BitstringEncoding α] (F : α → Bool × α)
    (hF : IsPolyTime F) (pT pB : Polynomial ℕ) (G : α → α)
    (hG : ∀ x : α, ∃ n : ℕ, n ≤ pT.eval (BitstringEncoding.bitEncode x).length ∧
      (∀ i ≤ n, (BitstringEncoding.bitEncode ((fun a => (F a).2)^[i] x)).length ≤
        pB.eval (BitstringEncoding.bitEncode x).length) ∧
      (∀ i < n, (F ((fun a => (F a).2)^[i] x)).1 = false) ∧
      (F ((fun a => (F a).2)^[n] x)).1 = true ∧
      G x = (F ((fun a => (F a).2)^[n] x)).2) :
    IsPolyTime G := by
  obtain ⟨Mc⟩ := hF
  refine ⟨{ tm := Wh Mc.tm Mc.outputAlphabet Mc.inputAlphabet
            inputAlphabet := Mc.inputAlphabet
            outputAlphabet := Mc.outputAlphabet
            time := (pT + 1) * (Mc.time.comp pB + Polynomial.C 2 * pB + Polynomial.C 3)
            outputsFun := fun x => ?_ }⟩
  exact Classical.choice (by
    obtain ⟨n, hn, hB, hfl, htr, hGx⟩ := hG x
    have hrun := loop_run F Mc (pB.eval (BitstringEncoding.bitEncode x).length) n x hB hfl htr
    rw [← initList_Wh, ← hGx] at hrun
    have hb : (n + 1) * (Mc.time.eval (pB.eval (BitstringEncoding.bitEncode x).length) +
        2 * pB.eval (BitstringEncoding.bitEncode x).length + 3) ≤
        ((pT + 1) * (Mc.time.comp pB + Polynomial.C 2 * pB + Polynomial.C 3)).eval
          (BitstringEncoding.bitEncode x).length := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_one, Polynomial.eval_comp]
      exact Nat.mul_le_mul_right _ (by omega)
    obtain ⟨m, hle, he⟩ := hrun.mono hb
    exact ⟨⟨⟨m, he⟩, hle⟩⟩)
end

section
open ComplexityTheory
open Turing Computability

namespace Erdos78Prim1

def RIn {σ : Type} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) : Prop :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

lemma RIn.single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    RIn f a (some b) 1 :=
  ⟨1, le_rfl, h⟩

lemma RIn.trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : RIn f a (some b) m₁) (h₂ : RIn f b c m₂) : RIn f a c (m₁ + m₂) := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

lemma RIn.mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : RIn f a b m) (hm : m ≤ m') : RIn f a b m' := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

def mach (L : Type) [Fintype L] (main : L)
    (prog : L → TM2.Stmt (fun _ : Bool => Bool) L (Option Bool)) : FinTM2 :=
  { K := Bool
    k₀ := false
    k₁ := false
    Γ := fun _ => Bool
    Λ := L
    main := main
    σ := Option Bool
    initialState := none
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prog }

def mk (i a : List Bool) : ∀ k : Bool, List ((fun _ : Bool => Bool) k)
  | false => i
  | true => a

lemma upd_main (i a : List Bool) (i' : List Bool) :
    Function.update (mk i a) false i' = mk i' a := by
  funext k
  cases k <;> simp [Function.update, mk]

lemma upd_aux (i a : List Bool) (a' : List Bool) :
    Function.update (mk i a) true a' = mk i a' := by
  funext k
  cases k <;> simp [Function.update, mk]

def cfg {L : Type} (l : Option L) (o : Option Bool) (i a : List Bool) :
    TM2.Cfg (fun _ : Bool => Bool) L (Option Bool) :=
  ⟨l, o, mk i a⟩

def stp {L : Type} (prog : L → TM2.Stmt (fun _ : Bool => Bool) L (Option Bool)) :
    TM2.Cfg (fun _ : Bool => Bool) L (Option Bool) →
      Option (TM2.Cfg (fun _ : Bool => Bool) L (Option Bool)) :=
  TM2.step prog

section generic

variable {L : Type} [Fintype L] (main : L)
  (prog : L → TM2.Stmt (fun _ : Bool => Bool) L (Option Bool))

lemma initList_mach (l : List Bool) :
    initList (mach L main prog) l = cfg (some main) none l [] := by
  simp only [initList, cfg]
  congr 1
  funext k
  cases k <;> rfl

lemma haltList_mach (l : List Bool) :
    haltList (mach L main prog) l = cfg none none l [] := by
  simp only [haltList, cfg]
  congr 1
  funext k
  cases k <;> rfl

lemma polyTime_of_run {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β)
    (p : Polynomial ℕ)
    (h : ∀ x : α, RIn (stp prog)
      (cfg (some main) none (BitstringEncoding.bitEncode x) [])
      (some (cfg none none (BitstringEncoding.bitEncode (f x)) []))
      (p.eval (BitstringEncoding.bitEncode x).length)) :
    IsPolyTime f := by
  refine ⟨{ tm := mach L main prog
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := p
            outputsFun := fun x => ?_ }⟩
  have key : ∀ l l' : List Bool, l = BitstringEncoding.bitEncode x →
      l' = BitstringEncoding.bitEncode (f x) →
      TM2OutputsInTime (mach L main prog) l (some l')
        (p.eval (BitstringEncoding.bitEncode x).length) := by
    rintro l l' rfl rfl
    exact Classical.choice (by
      have h' : RIn (mach L main prog).step
          (initList (mach L main prog) (BitstringEncoding.bitEncode x))
          (some (haltList (mach L main prog) (BitstringEncoding.bitEncode (f x))))
          (p.eval (BitstringEncoding.bitEncode x).length) := by
        rw [initList_mach, haltList_mach]
        exact h x
      obtain ⟨n, hle, he⟩ := h'
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  exact key _ _ (List.map_id _) (List.map_id _)

end generic

lemma eval_X_add_one (n : ℕ) : (Polynomial.X + 1 : Polynomial ℕ).eval n = n + 1 := by
  simp

def progSnd : Unit → TM2.Stmt (fun _ : Bool => Bool) Unit (Option Bool)
  | _ =>
    .pop false (fun _ o => o) <|
      .branch (fun v => v == some true)
        (.pop false (fun _ o => o) <| .goto fun _ => ())
        (.load (fun _ => none) <| .halt)

lemma step_snd_true (o : Option Bool) (c : Bool) (rest a : List Bool) :
    (stp progSnd) (cfg (some ()) o (true :: c :: rest) a) =
      some (cfg (some ()) (some c) rest a) := by
  show some (TM2.stepAux (progSnd ()) o (mk (true :: c :: rest) a)) = _
  simp [progSnd, TM2.stepAux, mk, upd_main, cfg]

lemma step_snd_false (o : Option Bool) (rest a : List Bool) :
    (stp progSnd) (cfg (some ()) o (false :: rest) a) =
      some (cfg none none rest a) := by
  show some (TM2.stepAux (progSnd ()) o (mk (false :: rest) a)) = _
  simp [progSnd, TM2.stepAux, mk, upd_main, cfg]

lemma snd_run (s rest a : List Bool) (o : Option Bool) :
    RIn (stp progSnd) (cfg (some ()) o (BitstringEncoding.delimit s ++ rest) a)
      (some (cfg none none rest a)) (s.length + 1) := by
  induction s generalizing o with
  | nil =>
    have := RIn.single (step_snd_false o rest a)
    simpa [BitstringEncoding.delimit] using this
  | cons c s ih =>
    have h1 := RIn.single (step_snd_true o c (BitstringEncoding.delimit s ++ rest) a)
    have h2 := ih (some c)
    have := RIn.trans h1 h2
    simpa [BitstringEncoding.delimit, Nat.add_comm] using this

theorem snd_polyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.snd : α × β → β) := by
  refine polyTime_of_run () progSnd _ (Polynomial.X + 1) fun x => ?_
  have henc : BitstringEncoding.bitEncode x =
      BitstringEncoding.delimit (BitstringEncoding.bitEncode x.1) ++
        BitstringEncoding.bitEncode x.2 := rfl
  rw [henc, eval_X_add_one]
  refine (snd_run _ _ [] none).mono ?_
  simp only [List.length_append, BitstringEncoding.length_delimit]
  omega

def progSel : Option (Bool × Bool) → TM2.Stmt (fun _ : Bool => Bool) (Option (Bool × Bool))
    (Option Bool)
  | none =>
    .pop false (fun _ o => o) <|
      .pop false (fun _ o => o) <|
        .branch (fun v => v == some true)
          (.pop false (fun v _ => v) <| .goto fun _ => some (false, true))
          (.pop false (fun v _ => v) <| .goto fun _ => some (false, false))
  | some (false, false) =>
    .pop false (fun _ o => o) <|
      .branch (fun v => v == some true)
        (.pop false (fun _ o => o) <| .goto fun _ => some (false, false))
        (.load (fun _ => none) <| .halt)
  | some (false, true) =>
    .pop false (fun _ o => o) <|
      .branch (fun v => v == some true)
        (.pop false (fun _ o => o) <|
          .push true (fun v => v.getD false) <| .goto fun _ => some (false, true))
        (.goto fun _ => some (true, false))
  | some (true, false) =>
    .pop false (fun _ o => o) <|
      .branch (fun v => v.isSome)
        (.goto fun _ => some (true, false))
        (.goto fun _ => some (true, true))
  | some (true, true) =>
    .pop true (fun _ o => o) <|
      .branch (fun v => v.isSome)
        (.push false (fun v => v.getD false) <| .goto fun _ => some (true, true))
        (.load (fun _ => none) <| .halt)

lemma step_sel_hdr_true (o : Option Bool) (rest a : List Bool) :
    (stp progSel) (cfg (some none) o (true :: true :: false :: rest) a) =
      some (cfg (some (some (false, true))) (some true) rest a) := by
  show some (TM2.stepAux (progSel none) o (mk (true :: true :: false :: rest) a)) = _
  simp [progSel, TM2.stepAux, mk, upd_main, cfg]

lemma step_sel_hdr_false (o : Option Bool) (rest a : List Bool) :
    (stp progSel) (cfg (some none) o (true :: false :: false :: rest) a) =
      some (cfg (some (some (false, false))) (some false) rest a) := by
  show some (TM2.stepAux (progSel none) o (mk (true :: false :: false :: rest) a)) = _
  simp [progSel, TM2.stepAux, mk, upd_main, cfg]

lemma step_sel_skip_true (o : Option Bool) (c : Bool) (rest a : List Bool) :
    (stp progSel) (cfg (some (some (false, false))) o (true :: c :: rest) a) =
      some (cfg (some (some (false, false))) (some c) rest a) := by
  show some (TM2.stepAux (progSel (some (false, false))) o (mk (true :: c :: rest) a)) = _
  simp [progSel, TM2.stepAux, mk, upd_main, cfg]

lemma step_sel_skip_false (o : Option Bool) (rest a : List Bool) :
    (stp progSel) (cfg (some (some (false, false))) o (false :: rest) a) =
      some (cfg none none rest a) := by
  show some (TM2.stepAux (progSel (some (false, false))) o (mk (false :: rest) a)) = _
  simp [progSel, TM2.stepAux, mk, upd_main, cfg]

lemma step_sel_parse_true (o : Option Bool) (c : Bool) (rest a : List Bool) :
    (stp progSel) (cfg (some (some (false, true))) o (true :: c :: rest) a) =
      some (cfg (some (some (false, true))) (some c) rest (c :: a)) := by
  show some (TM2.stepAux (progSel (some (false, true))) o (mk (true :: c :: rest) a)) = _
  simp [progSel, TM2.stepAux, mk, upd_main, upd_aux, cfg]

lemma step_sel_parse_false (o : Option Bool) (rest a : List Bool) :
    (stp progSel) (cfg (some (some (false, true))) o (false :: rest) a) =
      some (cfg (some (some (true, false))) (some false) rest a) := by
  show some (TM2.stepAux (progSel (some (false, true))) o (mk (false :: rest) a)) = _
  simp [progSel, TM2.stepAux, mk, upd_main, upd_aux, cfg]

lemma step_sel_erase_cons (o : Option Bool) (c : Bool) (i a : List Bool) :
    (stp progSel) (cfg (some (some (true, false))) o (c :: i) a) =
      some (cfg (some (some (true, false))) (some c) i a) := by
  show some (TM2.stepAux (progSel (some (true, false))) o (mk (c :: i) a)) = _
  simp [progSel, TM2.stepAux, mk, upd_main, cfg]

lemma step_sel_erase_nil (o : Option Bool) (a : List Bool) :
    (stp progSel) (cfg (some (some (true, false))) o [] a) =
      some (cfg (some (some (true, true))) none [] a) := by
  show some (TM2.stepAux (progSel (some (true, false))) o (mk [] a)) = _
  simp [progSel, TM2.stepAux, mk, upd_main, cfg]

lemma step_sel_pour_cons (o : Option Bool) (c : Bool) (i a : List Bool) :
    (stp progSel) (cfg (some (some (true, true))) o i (c :: a)) =
      some (cfg (some (some (true, true))) (some c) (c :: i) a) := by
  show some (TM2.stepAux (progSel (some (true, true))) o (mk i (c :: a))) = _
  simp [progSel, TM2.stepAux, mk, upd_main, upd_aux, cfg]

lemma step_sel_pour_nil (o : Option Bool) (i : List Bool) :
    (stp progSel) (cfg (some (some (true, true))) o i []) =
      some (cfg none none i []) := by
  show some (TM2.stepAux (progSel (some (true, true))) o (mk i [])) = _
  simp [progSel, TM2.stepAux, mk, upd_main, upd_aux, cfg]

lemma sel_skip_run (s rest a : List Bool) (o : Option Bool) :
    RIn (stp progSel)
      (cfg (some (some (false, false))) o (BitstringEncoding.delimit s ++ rest) a)
      (some (cfg none none rest a)) (s.length + 1) := by
  induction s generalizing o with
  | nil =>
    have := RIn.single (step_sel_skip_false o rest a)
    simpa [BitstringEncoding.delimit] using this
  | cons c s ih =>
    have h1 := RIn.single (step_sel_skip_true o c (BitstringEncoding.delimit s ++ rest) a)
    have h2 := ih (some c)
    have := RIn.trans h1 h2
    simpa [BitstringEncoding.delimit, Nat.add_comm] using this

lemma sel_parse_run (s rest a : List Bool) (o : Option Bool) :
    RIn (stp progSel)
      (cfg (some (some (false, true))) o (BitstringEncoding.delimit s ++ rest) a)
      (some (cfg (some (some (true, false))) (some false) rest (s.reverse ++ a)))
      (s.length + 1) := by
  induction s generalizing a o with
  | nil =>
    have := RIn.single (step_sel_parse_false o rest a)
    simpa [BitstringEncoding.delimit] using this
  | cons c s ih =>
    have h1 := RIn.single (step_sel_parse_true o c (BitstringEncoding.delimit s ++ rest) a)
    have h2 := ih (c :: a) (some c)
    have := RIn.trans h1 h2
    simpa [BitstringEncoding.delimit, List.reverse_cons, List.append_assoc, Nat.add_comm]
      using this

lemma sel_erase_run (i a : List Bool) (o : Option Bool) :
    RIn (stp progSel) (cfg (some (some (true, false))) o i a)
      (some (cfg (some (some (true, true))) none [] a)) (i.length + 1) := by
  induction i generalizing o with
  | nil => exact RIn.single (step_sel_erase_nil o a)
  | cons c i ih =>
    have := RIn.trans (RIn.single (step_sel_erase_cons o c i a)) (ih (some c))
    simpa [Nat.add_comm] using this

lemma sel_pour_run (i a : List Bool) (o : Option Bool) :
    RIn (stp progSel) (cfg (some (some (true, true))) o i a)
      (some (cfg none none (a.reverse ++ i) [])) (a.length + 1) := by
  induction a generalizing o i with
  | nil => exact RIn.single (step_sel_pour_nil o i)
  | cons c a ih =>
    have := RIn.trans (RIn.single (step_sel_pour_cons o c i a)) (ih (c :: i) (some c))
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma sel_run_true (s t : List Bool) :
    RIn (stp progSel)
      (cfg (some none) none (true :: true :: false :: (BitstringEncoding.delimit s ++ t)) [])
      (some (cfg none none s [])) (2 * s.length + t.length + 4) := by
  have h1 := RIn.single (step_sel_hdr_true none (BitstringEncoding.delimit s ++ t) [])
  have h2 := sel_parse_run s t [] (some true)
  have h3 := sel_erase_run t (s.reverse ++ []) (some false)
  have h4 := sel_pour_run [] (s.reverse ++ []) none
  have h := ((h1.trans h2).trans h3).trans h4
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h
  exact h.mono (by omega)

lemma sel_run_false (s t : List Bool) :
    RIn (stp progSel)
      (cfg (some none) none (true :: false :: false :: (BitstringEncoding.delimit s ++ t)) [])
      (some (cfg none none t [])) (s.length + 2) := by
  have h1 := RIn.single (step_sel_hdr_false none (BitstringEncoding.delimit s ++ t) [])
  have h2 := sel_skip_run s t [] (some false)
  exact (h1.trans h2).mono (by omega)

theorem sel_polyTime {β : Type} [BitstringEncoding β] :
    IsPolyTime (fun p : Bool × β × β => if p.1 then p.2.1 else p.2.2) := by
  refine polyTime_of_run none progSel _ (Polynomial.X + 1) fun x => ?_
  obtain ⟨flag, y, z⟩ := x
  have henc : BitstringEncoding.bitEncode (flag, y, z) =
      true :: flag :: false :: (BitstringEncoding.delimit (BitstringEncoding.bitEncode y) ++
        BitstringEncoding.bitEncode z) := rfl
  rw [henc, eval_X_add_one]
  cases flag
  · refine (sel_run_false _ _).mono ?_
    simp only [List.length_cons, List.length_append, BitstringEncoding.length_delimit]
    omega
  · refine (sel_run_true _ _).mono ?_
    simp only [List.length_cons, List.length_append, BitstringEncoding.length_delimit]
    omega

def pushAll {L : Type} : List Bool → TM2.Stmt (fun _ : Bool => Bool) L (Option Bool) →
    TM2.Stmt (fun _ : Bool => Bool) L (Option Bool)
  | [], q => q
  | b :: l, q => .push false (fun _ => b) (pushAll l q)

lemma stepAux_pushAll {L : Type} (w : List Bool)
    (q : TM2.Stmt (fun _ : Bool => Bool) L (Option Bool)) (v : Option Bool) (i a : List Bool) :
    TM2.stepAux (pushAll w q) v (mk i a) = TM2.stepAux q v (mk (w.reverse ++ i) a) := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    have h : TM2.stepAux (pushAll (b :: w) q) v (mk i a) =
        TM2.stepAux (pushAll w q) v (mk (b :: i) a) := by
      simp [pushAll, TM2.stepAux, mk, upd_main]
    rw [h, ih]
    simp [List.reverse_cons, List.append_assoc]

def progConst (w : List Bool) : Unit → TM2.Stmt (fun _ : Bool => Bool) Unit (Option Bool)
  | _ =>
    .pop false (fun _ o => o) <|
      .branch (fun v => v.isSome)
        (.goto fun _ => ())
        (pushAll w (.load (fun _ => none) <| .halt))

lemma step_const_cons (w : List Bool) (o : Option Bool) (c : Bool) (i a : List Bool) :
    (stp (progConst w)) (cfg (some ()) o (c :: i) a) =
      some (cfg (some ()) (some c) i a) := by
  show some (TM2.stepAux (progConst w ()) o (mk (c :: i) a)) = _
  simp [progConst, TM2.stepAux, mk, upd_main, cfg]

lemma step_const_nil (w : List Bool) (o : Option Bool) (a : List Bool) :
    (stp (progConst w)) (cfg (some ()) o [] a) =
      some (cfg none none w.reverse a) := by
  show some (TM2.stepAux (progConst w ()) o (mk [] a)) = _
  have h : TM2.stepAux (progConst w ()) o (mk [] a) =
      TM2.stepAux (pushAll w (.load (fun _ => none) <| .halt)) none (mk [] a) := by
    simp [progConst, TM2.stepAux, mk, upd_main]
  rw [h, stepAux_pushAll]
  simp [TM2.stepAux, cfg]

lemma const_run (w i a : List Bool) (o : Option Bool) :
    RIn (stp (progConst w)) (cfg (some ()) o i a)
      (some (cfg none none w.reverse a)) (i.length + 1) := by
  induction i generalizing o with
  | nil => exact RIn.single (step_const_nil w o a)
  | cons c i ih =>
    have := RIn.trans (RIn.single (step_const_cons w o c i a)) (ih (some c))
    simpa [Nat.add_comm] using this

theorem const_polyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (c : β) :
    IsPolyTime (fun _ : α => c) := by
  refine polyTime_of_run () (progConst (BitstringEncoding.bitEncode c).reverse) _
    (Polynomial.X + 1) fun x => ?_
  rw [eval_X_add_one]
  have h := const_run (BitstringEncoding.bitEncode c).reverse (BitstringEncoding.bitEncode x)
    [] none
  rw [List.reverse_reverse] at h
  exact h

end Erdos78Prim1
end

section
open ComplexityTheory
open Turing Computability

namespace Erdos78Prim2

def RIn {σ : Type} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) : Prop :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

lemma RIn.single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    RIn f a (some b) 1 :=
  ⟨1, le_rfl, h⟩

lemma RIn.trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : RIn f a (some b) m₁) (h₂ : RIn f b c m₂) : RIn f a c (m₁ + m₂) := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

lemma RIn.mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : RIn f a b m) (hm : m ≤ m') : RIn f a b m' := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

lemma encodePosNum_eq_bits (p : PosNum) : encodePosNum p = Nat.bits (p : ℕ) := by
  induction p with
  | one => simp [encodePosNum]
  | bit1 p ih =>
    rw [encodePosNum, ih, PosNum.cast_bit1, ← two_mul, Nat.bit1_bits]
  | bit0 p ih =>
    rw [encodePosNum, ih, PosNum.cast_bit0, ← two_mul,
      Nat.bit0_bits _ (PosNum.to_nat_pos p).ne']

lemma encodeNum_eq_bits (q : Num) : encodeNum q = Nat.bits (q : ℕ) := by
  cases q with
  | zero => simp [encodeNum]
  | pos p => simpa [encodeNum] using encodePosNum_eq_bits p

lemma encodeNat_eq_bits (n : ℕ) : encodeNat n = Nat.bits n := by
  rw [encodeNat, encodeNum_eq_bits, Num.to_of_nat]

lemma bits_eq_nil_iff (n : ℕ) : Nat.bits n = [] ↔ n = 0 := by
  constructor
  · intro h
    have h1 := Nat.size_eq_bits_len n
    rw [h] at h1
    exact Nat.size_eq_zero.mp h1.symm
  · rintro rfl
    simp

abbrev St : Type := TM2.Stmt (fun _ : Bool => Bool) (Option Bool) (Option Bool)

def emit (k : Bool) : List Bool → St → St
  | [], q => q
  | b :: l, q => .push k (fun _ => b) (emit k l q)

def onHead (body : Option Bool → St) : St :=
  .branch (fun v => v == none) (body none)
    (.branch (fun v => v == some true) (body (some true)) (body (some false)))

def prog (hd : Option Bool → List Bool) (keep : Bool) : Option Bool → St
  | none =>
    .pop false (fun _ o => o) <| onHead fun v =>
      cond keep (emit false (hd v).reverse (.load (fun _ => none) .halt))
        (emit true (hd v) (.goto fun _ => some false))
  | some false =>
    .pop false (fun _ o => o) <|
      .branch (fun v => v.isSome) (.goto fun _ => some false)
        (.load (fun _ => none) <| .goto fun _ => some true)
  | some true =>
    .pop true (fun _ o => o) <|
      .branch (fun v => v.isSome)
        (.push false (fun v => v.getD false) <| .goto fun _ => some true)
        (.load (fun _ => none) <| .halt)

def N (hd : Option Bool → List Bool) (keep : Bool) : FinTM2 :=
  { K := Bool
    k₀ := false
    k₁ := false
    Γ := fun _ => Bool
    Λ := Option Bool
    main := none
    σ := Option Bool
    initialState := none
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prog hd keep }

def mk (i a : List Bool) : ∀ k : Bool, List ((fun _ : Bool => Bool) k)
  | false => i
  | true => a

lemma upd_main (i a : List Bool) (i' : List Bool) :
    Function.update (mk i a) false i' = mk i' a := by
  funext k
  cases k <;> simp [Function.update, mk]

lemma upd_aux (i a : List Bool) (a' : List Bool) :
    Function.update (mk i a) true a' = mk i a' := by
  funext k
  cases k <;> simp [Function.update, mk]

def cfg {hd : Option Bool → List Bool} {keep : Bool} (l : Option (Option Bool))
    (o : Option Bool) (i a : List Bool) : (N hd keep).Cfg :=
  ⟨l, o, mk i a⟩

lemma stepAux_emit_main (l : List Bool) (q : St) (v : Option Bool) (i a : List Bool) :
    TM2.stepAux (emit false l q) v (mk i a) = TM2.stepAux q v (mk (l.reverse ++ i) a) := by
  induction l generalizing i with
  | nil => rfl
  | cons b l ih =>
    simp only [emit, TM2.stepAux]
    rw [upd_main, ih]
    simp [mk]

lemma stepAux_emit_aux (l : List Bool) (q : St) (v : Option Bool) (i a : List Bool) :
    TM2.stepAux (emit true l q) v (mk i a) = TM2.stepAux q v (mk i (l.reverse ++ a)) := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    simp only [emit, TM2.stepAux]
    rw [upd_aux, ih]
    simp [mk]

lemma stepAux_onHead (body : Option Bool → St) (v : Option Bool)
    (S : ∀ k : Bool, List ((fun _ : Bool => Bool) k)) :
    TM2.stepAux (onHead body) v S = TM2.stepAux (body v) v S := by
  rcases v with _ | _ | _ <;> simp [onHead, TM2.stepAux]

variable (hd : Option Bool → List Bool) (keep : Bool)

lemma step_start_keep (o : Option Bool) (l a : List Bool) :
    (N hd true).step (cfg (some none) o l a) =
      some (cfg none none (hd l.head? ++ l.tail) a) := by
  show some (TM2.stepAux (prog hd true none) o (mk l a)) = _
  simp only [prog, TM2.stepAux, stepAux_onHead, cond_true]
  rw [upd_main, stepAux_emit_main]
  simp [TM2.stepAux, cfg, mk]
  rfl

lemma step_start_drop (o : Option Bool) (l a : List Bool) :
    (N hd false).step (cfg (some none) o l a) =
      some (cfg (some (some false)) l.head? l.tail ((hd l.head?).reverse ++ a)) := by
  show some (TM2.stepAux (prog hd false none) o (mk l a)) = _
  simp only [prog, TM2.stepAux, stepAux_onHead, cond_false]
  rw [upd_main, stepAux_emit_aux]
  simp [TM2.stepAux, cfg, mk]
  rfl

lemma step_erase_cons (o : Option Bool) (c : Bool) (i a : List Bool) :
    (N hd keep).step (cfg (some (some false)) o (c :: i) a) =
      some (cfg (some (some false)) (some c) i a) := by
  show some (TM2.stepAux (prog hd keep (some false)) o (mk (c :: i) a)) = _
  simp [prog, TM2.stepAux, mk, upd_main, cfg]
  rfl

lemma step_erase_nil (o : Option Bool) (a : List Bool) :
    (N hd keep).step (cfg (some (some false)) o [] a) =
      some (cfg (some (some true)) none [] a) := by
  show some (TM2.stepAux (prog hd keep (some false)) o (mk [] a)) = _
  simp [prog, TM2.stepAux, mk, upd_main, cfg]
  rfl

lemma step_pour_cons (o : Option Bool) (c : Bool) (i a : List Bool) :
    (N hd keep).step (cfg (some (some true)) o i (c :: a)) =
      some (cfg (some (some true)) (some c) (c :: i) a) := by
  show some (TM2.stepAux (prog hd keep (some true)) o (mk i (c :: a))) = _
  simp [prog, TM2.stepAux, mk, upd_main, upd_aux, cfg]
  rfl

lemma step_pour_nil (o : Option Bool) (i : List Bool) :
    (N hd keep).step (cfg (some (some true)) o i []) = some (cfg none none i []) := by
  show some (TM2.stepAux (prog hd keep (some true)) o (mk i [])) = _
  simp [prog, TM2.stepAux, mk, upd_main, upd_aux, cfg]
  rfl

lemma erase_run (i a : List Bool) (o : Option Bool) :
    RIn (N hd keep).step (cfg (some (some false)) o i a)
      (some (cfg (some (some true)) none [] a)) (i.length + 1) := by
  induction i generalizing o with
  | nil => exact RIn.single (step_erase_nil hd keep o a)
  | cons c i ih =>
    have := RIn.trans (RIn.single (step_erase_cons hd keep o c i a)) (ih (some c))
    simpa [Nat.add_comm] using this

lemma pour_run (i a : List Bool) (o : Option Bool) :
    RIn (N hd keep).step (cfg (some (some true)) o i a)
      (some (cfg none none (a.reverse ++ i) [])) (a.length + 1) := by
  induction a generalizing o i with
  | nil => exact RIn.single (step_pour_nil hd keep o i)
  | cons c a ih =>
    have := RIn.trans (RIn.single (step_pour_cons hd keep o c i a)) (ih (c :: i) (some c))
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma initList_N (l : List Bool) :
    initList (N hd keep) l = cfg (some none) none l [] := by
  simp only [initList, cfg]
  congr 1
  funext k
  cases k <;> rfl

lemma haltList_N (l : List Bool) : haltList (N hd keep) l = cfg none none l [] := by
  simp only [haltList, cfg]
  congr 1
  funext k
  cases k <;> rfl

def phi (hd : Option Bool → List Bool) (keep : Bool) (l : List Bool) : List Bool :=
  hd l.head? ++ cond keep l.tail []

lemma full_run (l : List Bool) :
    RIn (N hd keep).step (initList (N hd keep) l)
      (some (haltList (N hd keep) (phi hd keep l)))
      (l.length + (hd l.head?).length + 3) := by
  rw [initList_N, haltList_N]
  cases keep with
  | true =>
    exact (RIn.single (step_start_keep hd none l [])).mono (by omega)
  | false =>
    have h1 := RIn.single (step_start_drop hd none l [])
    have h2 := erase_run hd false l.tail ((hd l.head?).reverse ++ []) l.head?
    have h3 := pour_run hd false [] ((hd l.head?).reverse ++ []) none
    have h := (h1.trans h2).trans h3
    simp only [List.append_nil, List.reverse_reverse] at h
    have h' : RIn (N hd false).step (cfg (some none) none l [])
        (some (cfg none none (phi hd false l) []))
        (1 + (l.tail.length + 1) + ((hd l.head?).reverse.length + 1)) := by
      simpa [phi] using h
    refine h'.mono ?_
    simp only [List.length_reverse, List.length_tail]
    omega

def hdBound (hd : Option Bool → List Bool) : ℕ :=
  (hd none).length + (hd (some true)).length + (hd (some false)).length

lemma hd_le (o : Option Bool) : (hd o).length ≤ hdBound hd := by
  rcases o with _ | _ | _ <;> simp only [hdBound] <;> omega

theorem polyTime_of_phi {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β)
    (hd : Option Bool → List Bool) (keep : Bool)
    (h : ∀ a, (BitstringEncoding.toEncoding (α := β)).encode (f a) =
      phi hd keep ((BitstringEncoding.toEncoding (α := α)).encode a)) :
    IsPolyTime f := by
  refine ⟨{ tm := N hd keep
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + Polynomial.C (hdBound hd + 3)
            outputsFun := fun x => ?_ }⟩
  have hin : List.map ((Equiv.refl Bool : (N hd keep).Γ (N hd keep).k₀ ≃ Bool).invFun)
      ((BitstringEncoding.toEncoding (α := α)).encode x) =
      (BitstringEncoding.toEncoding (α := α)).encode x := List.map_id _
  have hout : List.map ((Equiv.refl Bool : (N hd keep).Γ (N hd keep).k₁ ≃ Bool).invFun)
      ((BitstringEncoding.toEncoding (α := β)).encode (f x)) =
      phi hd keep ((BitstringEncoding.toEncoding (α := α)).encode x) := by
    rw [h]; exact List.map_id _
  have hb : ((BitstringEncoding.toEncoding (α := α)).encode x).length +
      (hd ((BitstringEncoding.toEncoding (α := α)).encode x).head?).length + 3 ≤
      (Polynomial.X + Polynomial.C (hdBound hd + 3) : Polynomial ℕ).eval
        ((BitstringEncoding.toEncoding (α := α)).encode x).length := by
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have := hd_le hd ((BitstringEncoding.toEncoding (α := α)).encode x).head?
    omega
  have key : ∀ l l' : List Bool, l = (BitstringEncoding.toEncoding (α := α)).encode x →
      l' = phi hd keep ((BitstringEncoding.toEncoding (α := α)).encode x) →
      TM2OutputsInTime (N hd keep) l (some l')
        ((Polynomial.X + Polynomial.C (hdBound hd + 3) : Polynomial ℕ).eval
          ((BitstringEncoding.toEncoding (α := α)).encode x).length) := by
    rintro l l' rfl rfl
    exact Classical.choice (by
      obtain ⟨n, hle, he⟩ := (full_run hd keep _).mono hb
      exact ⟨⟨⟨n, he⟩, hle⟩⟩)
  exact key _ _ hin hout

theorem double_polyTime : IsPolyTime (fun n : ℕ => 2 * n) := by
  refine polyTime_of_phi _ (fun o => o.elim [] (fun b => [false, b])) true (fun n => ?_)
  show encodeNat (2 * n) = phi _ true (encodeNat n)
  rw [encodeNat_eq_bits, encodeNat_eq_bits]
  by_cases hn : n = 0
  · subst hn
    simp [phi]
  · rw [Nat.bit0_bits n hn]
    cases h : Nat.bits n with
    | nil => exact absurd ((bits_eq_nil_iff n).mp h) hn
    | cons b t => simp [phi]

theorem doubleSucc_polyTime : IsPolyTime (fun n : ℕ => 2 * n + 1) := by
  refine polyTime_of_phi _ (fun o => o.elim [true] (fun b => [true, b])) true (fun n => ?_)
  show encodeNat (2 * n + 1) = phi _ true (encodeNat n)
  rw [encodeNat_eq_bits, encodeNat_eq_bits, Nat.bit1_bits]
  cases Nat.bits n <;> simp [phi]

theorem half_polyTime : IsPolyTime (fun n : ℕ => n / 2) := by
  refine polyTime_of_phi _ (fun _ => []) true (fun n => ?_)
  show encodeNat (n / 2) = phi _ true (encodeNat n)
  rw [encodeNat_eq_bits, encodeNat_eq_bits, ← Nat.div2_val, Nat.div2_bits_eq_tail]
  simp [phi]

theorem odd_polyTime : IsPolyTime (fun n : ℕ => decide (n % 2 = 1)) := by
  refine polyTime_of_phi _ (fun o => [o.getD false]) false (fun n => ?_)
  show [decide (n % 2 = 1)] = phi _ false (encodeNat n)
  rw [encodeNat_eq_bits]
  have h1 : decide (n % 2 = 1) = n.bodd := by
    rw [Nat.mod_two_of_bodd]
    cases n.bodd <;> simp
  have h2 : (Nat.bits n).head?.getD false = n.bodd := by
    rw [Nat.bodd_eq_bits_head]
    cases Nat.bits n <;> rfl
  simp [phi, h1, h2]

theorem isZero_polyTime : IsPolyTime (fun n : ℕ => decide (n = 0)) := by
  refine polyTime_of_phi _ (fun o => [o.isNone]) false (fun n => ?_)
  show [decide (n = 0)] = phi _ false (encodeNat n)
  rw [encodeNat_eq_bits]
  by_cases hn : n = 0
  · subst hn
    simp [phi]
  · cases h : Nat.bits n with
    | nil => exact absurd ((bits_eq_nil_iff n).mp h) hn
    | cons b t => simp [phi, hn]

end Erdos78Prim2
end

section
open ComplexityTheory

namespace PT

variable {α β γ δ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
  [BitstringEncoding δ]

theorem id' : IsPolyTime (fun a : α => a) := isPolyTime_id

theorem comp {g : β → γ} {f : α → β} (hg : IsPolyTime g) (hf : IsPolyTime f) :
    IsPolyTime (fun a => g (f a)) :=
  Erdos78Pair.comp_polyTime f g hf hg

theorem pair {f : α → β} {g : α → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun a => (f a, g a)) :=
  Erdos78Pair.pair_polyTime f g hf hg

theorem fst : IsPolyTime (Prod.fst : α × β → α) :=
  Erdos78Pair.comp_fst (fun a : α => a) isPolyTime_id

theorem snd : IsPolyTime (Prod.snd : α × β → β) := Erdos78Prim1.snd_polyTime

theorem const (c : β) : IsPolyTime (fun _ : α => c) := Erdos78Prim1.const_polyTime c

theorem ite {c : α → Bool} {f g : α → β} (hc : IsPolyTime c) (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime (fun a => if c a then f a else g a) :=
  comp (g := fun p : Bool × β × β => if p.1 then p.2.1 else p.2.2) Erdos78Prim1.sel_polyTime
    (pair hc (pair hf hg))

theorem double : IsPolyTime (fun n : ℕ => 2 * n) := Erdos78Prim2.double_polyTime
theorem doubleSucc : IsPolyTime (fun n : ℕ => 2 * n + 1) := Erdos78Prim2.doubleSucc_polyTime
theorem half : IsPolyTime (fun n : ℕ => n / 2) := Erdos78Prim2.half_polyTime
theorem odd : IsPolyTime (fun n : ℕ => decide (n % 2 = 1)) := Erdos78Prim2.odd_polyTime
theorem isZero : IsPolyTime (fun n : ℕ => decide (n = 0)) := Erdos78Prim2.isZero_polyTime

theorem whileRaw (F : α → Bool × α) (hF : IsPolyTime F) (pT pB : Polynomial ℕ) (G : α → α)
    (hG : ∀ x : α, ∃ n : ℕ, n ≤ pT.eval (BitstringEncoding.bitEncode x).length ∧
      (∀ i ≤ n, (BitstringEncoding.bitEncode ((fun a => (F a).2)^[i] x)).length ≤
        pB.eval (BitstringEncoding.bitEncode x).length) ∧
      (∀ i < n, (F ((fun a => (F a).2)^[i] x)).1 = false) ∧
      (F ((fun a => (F a).2)^[n] x)).1 = true ∧
      G x = (F ((fun a => (F a).2)^[n] x)).2) :
    IsPolyTime G :=
  Erdos78While.while_polyTime F hF pT pB G hG

theorem loop (cond : α → Bool) (step : α → α) (hc : IsPolyTime cond) (hs : IsPolyTime step)
    (pT pB : Polynomial ℕ) (G : α → α)
    (hG : ∀ x : α, ∃ n : ℕ, n ≤ pT.eval (BitstringEncoding.bitEncode x).length ∧
      (∀ i ≤ n, (BitstringEncoding.bitEncode (step^[i] x)).length ≤
        pB.eval (BitstringEncoding.bitEncode x).length) ∧
      (∀ i < n, cond (step^[i] x) = true) ∧ cond (step^[n] x) = false ∧ G x = step^[n] x) :
    IsPolyTime G := by
  have hF : IsPolyTime (fun a : α => (!cond a, if cond a then step a else a)) :=
    pair (comp (g := fun b : Bool => !b)
      (ite (c := fun b : Bool => b) (f := fun _ => false) (g := fun _ => true) id' (const false)
        (const true) |> fun h => by simpa using h) hc) (ite hc hs id')
  refine whileRaw (fun a : α => (!cond a, if cond a then step a else a)) hF pT pB G ?_
  intro x
  obtain ⟨n, hn, hsz, hct, hcf, hGx⟩ := hG x
  have hit : ∀ i ≤ n, (fun a : α => if cond a then step a else a)^[i] x = step^[i] x := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      simp [hct i (by omega)]
  refine ⟨n, hn, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have := hit i hi
    simp only at this ⊢
    rw [this]
    exact hsz i hi
  · intro i hi
    have := hit i hi.le
    simp only at this ⊢
    rw [this]
    simp [hct i hi]
  · have := hit n le_rfl
    simp only at this ⊢
    rw [this]
    simp [hcf]
  · have := hit n le_rfl
    simp only at this ⊢
    rw [this]
    simp [hcf, hGx]

structure ArithFacts : Prop where
  add : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2)
  sub : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2)
  mul : IsPolyTime (fun p : ℕ × ℕ => p.1 * p.2)
  div : IsPolyTime (fun p : ℕ × ℕ => p.1 / p.2)
  mod : IsPolyTime (fun p : ℕ × ℕ => p.1 % p.2)
  lt : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2))
  eq : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2))
  log2 : IsPolyTime (fun n : ℕ => Nat.log2 n)
  testBit : IsPolyTime (fun p : ℕ × ℕ => p.1.testBit p.2)
  shiftRight : IsPolyTime (fun p : ℕ × ℕ => p.1 / 2 ^ p.2)
  lowBits : IsPolyTime (fun p : ℕ × ℕ => p.1 % 2 ^ p.2)

end PT
end

section
open ComplexityTheory

namespace Erdos78Arith1

open BitstringEncoding

def whileFuel {α : Type} (cond : α → Bool) (step : α → α) : ℕ → α → α
  | 0, x => x
  | k + 1, x => if cond x then whileFuel cond step k (step x) else x

def W {α : Type} (cond : α → Bool) (step : α → α) (μ : α → ℕ) (x : α) : α := whileFuel cond step (μ x) x

section loops

variable {α : Type} {cond : α → Bool} {step : α → α} {μ : α → ℕ}

theorem whileFuel_succ_eq (hμ : ∀ a, cond a = true → μ (step a) < μ a) :
    ∀ k x, μ x ≤ k → whileFuel cond step (k + 1) x = whileFuel cond step k x := by
  intro k
  induction k with
  | zero =>
    intro x hx
    have hc : ¬ cond x = true := by
      intro h
      have := hμ x h
      omega
    simp [whileFuel, hc]
  | succ k ih =>
    intro x hx
    by_cases hc : cond x = true
    · have := hμ x hc
      show (if cond x then whileFuel cond step (k + 1) (step x) else x)
        = (if cond x then whileFuel cond step k (step x) else x)
      rw [ih (step x) (by omega)]
    · simp [whileFuel, hc]

theorem whileFuel_eq (hμ : ∀ a, cond a = true → μ (step a) < μ a) :
    ∀ k x, μ x ≤ k → whileFuel cond step k x = whileFuel cond step (μ x) x := by
  intro k x hx
  induction k, hx using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [whileFuel_succ_eq hμ k x hk, ih]

theorem W_unfold (hμ : ∀ a, cond a = true → μ (step a) < μ a) (x : α) :
    W cond step μ x = if cond x then W cond step μ (step x) else x := by
  unfold W
  by_cases hc : cond x = true
  · have h1 := hμ x hc
    obtain ⟨m, hm⟩ : ∃ m, μ x = m + 1 := ⟨μ x - 1, by omega⟩
    rw [hm]
    show (if cond x then whileFuel cond step m (step x) else x) = _
    rw [if_pos hc, if_pos hc, whileFuel_eq hμ m (step x) (by omega)]
  · rw [if_neg hc]
    cases μ x with
    | zero => rfl
    | succ m =>
      show (if cond x then whileFuel cond step m (step x) else x) = x
      rw [if_neg hc]

theorem W_induction (hμ : ∀ a, cond a = true → μ (step a) < μ a) {motive : α → Prop}
    (h : ∀ x, (cond x = true → motive (step x)) → motive x) (x : α) : motive x := by
  induction hn : μ x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    exact h x (fun hc => ih (μ (step x)) (by have := hμ x hc; omega) (step x) rfl)

theorem W_iter (hμ : ∀ a, cond a = true → μ (step a) < μ a) (x : α) :
    ∃ n, n ≤ μ x ∧ (∀ i < n, cond (step^[i] x) = true) ∧ cond (step^[n] x) = false ∧
      W cond step μ x = step^[n] x := by
  refine W_induction (μ := μ) hμ (motive := fun x => ∃ n, n ≤ μ x ∧
    (∀ i < n, cond (step^[i] x) = true) ∧ cond (step^[n] x) = false ∧
      W cond step μ x = step^[n] x) ?_ x
  intro x ih
  by_cases hc : cond x = true
  · obtain ⟨n, hn, h1, h2, h3⟩ := ih hc
    refine ⟨n + 1, by have := hμ x hc; omega, ?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact hc
      | succ i =>
        rw [Function.iterate_succ_apply]
        exact h1 i (by omega)
    · rw [Function.iterate_succ_apply]
      exact h2
    · rw [W_unfold hμ, if_pos hc, Function.iterate_succ_apply]
      exact h3
  · refine ⟨0, Nat.zero_le _, by intro i hi; omega, by simpa using hc, ?_⟩
    rw [W_unfold hμ, if_neg hc]
    rfl

end loops

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

def len (a : α) : ℕ := (bitEncode a).length

theorem len_nat (n : ℕ) : len n = Nat.size n := by
  show (Computability.encodeNat n).length = _
  rw [Erdos78Prim2.encodeNat_eq_bits, Nat.size_eq_bits_len]

theorem len_bool (b : Bool) : len b = 1 := rfl

theorem len_pair (a : α) (b : β) : len (a, b) = 2 * len a + 1 + len b := by
  show (delimit (bitEncode a) ++ bitEncode b).length = _
  simp [len, length_delimit]

theorem size_half {n : ℕ} (h : n ≠ 0) : Nat.size (n / 2) + 1 = Nat.size n := by
  have h1 := Nat.size_bit (b := n.bodd) (n := n.div2) (by rw [Nat.bit_bodd_div2]; exact h)
  rw [Nat.bit_bodd_div2, Nat.div2_val] at h1
  omega

theorem size_half_le (n : ℕ) : Nat.size (n / 2) ≤ Nat.size n :=
  Nat.size_le_size (Nat.div_le_self n 2)

theorem size_le_succ {m n : ℕ} (h : m ≤ 2 * n + 1) : Nat.size m ≤ Nat.size n + 1 := by
  rw [Nat.size_le, pow_succ]
  have := Nat.lt_size_self n
  omega

theorem of_eq {f g : α → β} (hf : IsPolyTime f) (h : ∀ a, f a = g a) : IsPolyTime g := by
  have e : f = g := funext h
  rw [← e]
  exact hf

theorem bool3 (g : Bool → Bool → Bool → Bool) {x y z : α → Bool} (hx : IsPolyTime x)
    (hy : IsPolyTime y) (hz : IsPolyTime z) : IsPolyTime (fun a => g (x a) (y a) (z a)) := by
  refine of_eq (PT.ite hx
    (PT.ite hy
      (PT.ite hz (PT.const (g true true true)) (PT.const (g true true false)))
      (PT.ite hz (PT.const (g true false true)) (PT.const (g true false false))))
    (PT.ite hy
      (PT.ite hz (PT.const (g false true true)) (PT.const (g false true false)))
      (PT.ite hz (PT.const (g false false true)) (PT.const (g false false false))))) ?_
  intro a
  cases x a <;> cases y a <;> cases z a <;> simp

theorem bool2 (g : Bool → Bool → Bool) {x y : α → Bool} (hx : IsPolyTime x)
    (hy : IsPolyTime y) : IsPolyTime (fun a => g (x a) (y a)) :=
  bool3 (fun a b _ => g a b) hx hy (PT.const true)

theorem bool1 (g : Bool → Bool) {x : α → Bool} (hx : IsPolyTime x) :
    IsPolyTime (fun a => g (x a)) :=
  bool3 (fun a _ _ => g a) hx (PT.const true) (PT.const true)

theorem loopW (cond : α → Bool) (step : α → α) (hc : IsPolyTime cond) (hs : IsPolyTime step)
    (μ : α → ℕ) (c : ℕ) (hμ : ∀ a, cond a = true → μ (step a) < μ a)
    (hT : ∀ x, μ x ≤ len x) (hlen : ∀ a, cond a = true → len (step a) ≤ len a + c) :
    IsPolyTime (W cond step μ) := by
  refine PT.loop cond step hc hs Polynomial.X (Polynomial.C (c + 1) * Polynomial.X) _ ?_
  intro x
  obtain ⟨n, hn, h1, h2, h3⟩ := W_iter hμ x
  have hnx : n ≤ len x := hn.trans (hT x)
  refine ⟨n, by simpa [len] using hnx, ?_, h1, h2, h3⟩
  have key : ∀ i ≤ n, len (step^[i] x) ≤ len x + c * i := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply']
      have h5 := hlen _ (h1 i (by omega))
      have h6 := ih (by omega)
      rw [Nat.mul_succ]
      omega
  intro i hi
  have h7 := key i hi
  have h4 : c * i ≤ c * len x := Nat.mul_le_mul_left _ (hi.trans hnx)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  show len (step^[i] x) ≤ (c + 1) * len x
  rw [Nat.succ_mul]
  omega

def push (b : Bool) (s : ℕ) : ℕ := if b then 2 * s + 1 else 2 * s

theorem push_pt {b : α → Bool} {s : α → ℕ} (hb : IsPolyTime b) (hs : IsPolyTime s) :
    IsPolyTime (fun a => push (b a) (s a)) :=
  PT.ite hb (PT.comp (g := fun n : ℕ => 2 * n + 1) PT.doubleSucc hs)
    (PT.comp (g := fun n : ℕ => 2 * n) PT.double hs)

theorem push_eq (b : Bool) (s : ℕ) : push b s = 2 * s + b.toNat := by
  cases b <;> simp [push]

theorem push_div (b : Bool) (s : ℕ) : push b s / 2 = s := by
  cases b <;> simp [push]
  omega

theorem push_odd (b : Bool) (s : ℕ) : decide (push b s % 2 = 1) = b := by
  cases b <;> simp [push]

theorem push_ne_zero (b : Bool) {s : ℕ} (h : s ≠ 0) : push b s ≠ 0 := by
  rw [push_eq]
  omega

theorem size_push_le (b : Bool) (s : ℕ) : Nat.size (push b s) ≤ Nat.size s + 1 := by
  apply size_le_succ
  rw [push_eq]
  cases b <;> simp

def pcond (x : ℕ × ℕ) : Bool := !decide (x.2 / 2 = 0)

def pstep (x : ℕ × ℕ) : ℕ × ℕ := (push (decide (x.2 % 2 = 1)) x.1, x.2 / 2)

def pmu (x : ℕ × ℕ) : ℕ := Nat.size x.2

theorem pour_dec : ∀ a, pcond a = true → pmu (pstep a) < pmu a := by
  rintro ⟨r, s⟩ h
  have hs : s ≠ 0 := by
    rintro rfl
    simp [pcond] at h
  have := size_half hs
  show Nat.size (s / 2) < Nat.size s
  omega

def pourW : ℕ × ℕ → ℕ × ℕ := W pcond pstep pmu

theorem pour_pt : IsPolyTime pourW := by
  refine loopW pcond pstep ?_ ?_ pmu 2 pour_dec ?_ ?_
  · exact bool1 (fun b => !b) (PT.comp PT.isZero (PT.comp PT.half PT.snd))
  · exact PT.pair (push_pt (PT.comp PT.odd PT.snd) PT.fst) (PT.comp PT.half PT.snd)
  · rintro ⟨r, s⟩
    rw [len_pair, len_nat, len_nat]
    show Nat.size s ≤ _
    omega
  · rintro ⟨r, s⟩ _
    show len (push (decide (s % 2 = 1)) r, s / 2) ≤ len (r, s) + 2
    rw [len_pair, len_pair, len_nat, len_nat, len_nat, len_nat]
    have h1 := size_push_le (decide (s % 2 = 1)) r
    have h2 := size_half_le s
    omega

def P (r s : ℕ) : ℕ := (pourW (r, s)).1

theorem P_pt {r s : α → ℕ} (hr : IsPolyTime r) (hs : IsPolyTime s) :
    IsPolyTime (fun a => P (r a) (s a)) :=
  PT.comp PT.fst (PT.comp pour_pt (PT.pair hr hs))

theorem P_one (r : ℕ) : P r 1 = r := by
  unfold P pourW
  rw [W_unfold pour_dec]
  simp [pcond]

theorem P_push (r : ℕ) (b : Bool) {s : ℕ} (h : s ≠ 0) : P r (push b s) = P (push b r) s := by
  unfold P pourW
  rw [W_unfold pour_dec]
  have hc : pcond (r, push b s) = true := by simp [pcond, push_div, h]
  rw [if_pos hc]
  simp [pstep, push_div, push_odd]

def scond (x : (ℕ × ℕ) × (Bool × ℕ)) : Bool := !(decide (x.1.1 = 0) && decide (x.1.2 = 0))

def sstep (out next : Bool → Bool → Bool → Bool) (x : (ℕ × ℕ) × (Bool × ℕ)) :
    (ℕ × ℕ) × (Bool × ℕ) :=
  ((x.1.1 / 2, x.1.2 / 2),
    (next (decide (x.1.1 % 2 = 1)) (decide (x.1.2 % 2 = 1)) x.2.1,
      push (out (decide (x.1.1 % 2 = 1)) (decide (x.1.2 % 2 = 1)) x.2.1) x.2.2))

def smu (x : (ℕ × ℕ) × (Bool × ℕ)) : ℕ := Nat.size x.1.1 + Nat.size x.1.2

theorem ser_dec (out next : Bool → Bool → Bool → Bool) :
    ∀ a, scond a = true → smu (sstep out next a) < smu a := by
  rintro ⟨⟨a, b⟩, c, s⟩ h
  show Nat.size (a / 2) + Nat.size (b / 2) < Nat.size a + Nat.size b
  have h1 := size_half_le a
  have h2 := size_half_le b
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      rintro rfl
      simp [scond, ha] at h
    have := size_half hb
    omega
  · have := size_half ha
    omega

def serW (out next : Bool → Bool → Bool → Bool) : (ℕ × ℕ) × (Bool × ℕ) → (ℕ × ℕ) × (Bool × ℕ) :=
  W scond (sstep out next) smu

theorem ser_pt (out next : Bool → Bool → Bool → Bool) : IsPolyTime (serW out next) := by
  have ha : IsPolyTime (fun x : (ℕ × ℕ) × (Bool × ℕ) => x.1.1) := PT.comp PT.fst PT.fst
  have hb : IsPolyTime (fun x : (ℕ × ℕ) × (Bool × ℕ) => x.1.2) := PT.comp PT.snd PT.fst
  have hc : IsPolyTime (fun x : (ℕ × ℕ) × (Bool × ℕ) => x.2.1) := PT.comp PT.fst PT.snd
  have hs : IsPolyTime (fun x : (ℕ × ℕ) × (Bool × ℕ) => x.2.2) := PT.comp PT.snd PT.snd
  refine loopW scond (sstep out next) ?_ ?_ smu 1 (ser_dec out next) ?_ ?_
  · exact bool2 (fun p q => !(p && q)) (PT.comp PT.isZero ha) (PT.comp PT.isZero hb)
  · exact PT.pair (PT.pair (PT.comp PT.half ha) (PT.comp PT.half hb))
      (PT.pair (bool3 next (PT.comp PT.odd ha) (PT.comp PT.odd hb) hc)
        (push_pt (bool3 out (PT.comp PT.odd ha) (PT.comp PT.odd hb) hc) hs))
  · rintro ⟨⟨a, b⟩, c, s⟩
    rw [len_pair, len_pair, len_nat, len_nat]
    show Nat.size a + Nat.size b ≤ _
    omega
  · rintro ⟨⟨a, b⟩, c, s⟩ _
    show len ((a / 2, b / 2), (next (decide (a % 2 = 1)) (decide (b % 2 = 1)) c,
      push (out (decide (a % 2 = 1)) (decide (b % 2 = 1)) c) s)) ≤ len ((a, b), (c, s)) + 1
    simp only [len_pair, len_nat, len_bool]
    have h1 := size_push_le (out (decide (a % 2 = 1)) (decide (b % 2 = 1)) c) s
    have h2 := size_half_le a
    have h3 := size_half_le b
    omega

def bxor3 (a b c : Bool) : Bool := Bool.xor (Bool.xor a b) c

def bmaj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

def bbor (a b c : Bool) : Bool := (!a && (b || c)) || (b && c)

theorem add_spec : ∀ x : (ℕ × ℕ) × (Bool × ℕ), x.2.2 ≠ 0 →
    (serW bxor3 bmaj x).2.2 ≠ 0 ∧
      P 0 (push (serW bxor3 bmaj x).2.1 (serW bxor3 bmaj x).2.2)
        = P (x.1.1 + x.1.2 + x.2.1.toNat) x.2.2 := by
  intro x
  refine W_induction (ser_dec bxor3 bmaj) (motive := fun x => x.2.2 ≠ 0 →
    (serW bxor3 bmaj x).2.2 ≠ 0 ∧
      P 0 (push (serW bxor3 bmaj x).2.1 (serW bxor3 bmaj x).2.2)
        = P (x.1.1 + x.1.2 + x.2.1.toNat) x.2.2) ?_ x
  rintro ⟨⟨a, b⟩, c, s⟩ ih hs
  have hs' : s ≠ 0 := hs
  unfold serW at ih ⊢
  rw [W_unfold (ser_dec bxor3 bmaj)]
  by_cases hc : scond ((a, b), (c, s)) = true
  · rw [if_pos hc]
    obtain ⟨h1, h2⟩ := ih hc (push_ne_zero _ hs')
    refine ⟨h1, h2.trans ?_⟩
    show P (a / 2 + b / 2 + (bmaj (decide (a % 2 = 1)) (decide (b % 2 = 1)) c).toNat)
      (push (bxor3 (decide (a % 2 = 1)) (decide (b % 2 = 1)) c) s) = P (a + b + c.toNat) s
    rw [P_push _ _ hs']
    congr 1
    rw [push_eq]
    have ea := Nat.div_add_mod a 2
    have eb := Nat.div_add_mod b 2
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      cases c <;> simp [ha, hb, bxor3, bmaj] <;> omega
  · rw [if_neg hc]
    have hab : a = 0 ∧ b = 0 := by simpa [scond] using hc
    obtain ⟨rfl, rfl⟩ := hab
    refine ⟨hs', ?_⟩
    show P 0 (push c s) = P (0 + 0 + c.toNat) s
    rw [P_push _ _ hs', push_eq]

theorem add_polyTime : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => serW bxor3 bmaj (p, (false, 1))) :=
    PT.comp (ser_pt bxor3 bmaj) (PT.pair PT.id' (PT.const (false, 1)))
  have h2 : IsPolyTime (fun p : ℕ × ℕ => P 0 (push (serW bxor3 bmaj (p, (false, 1))).2.1
      (serW bxor3 bmaj (p, (false, 1))).2.2)) :=
    P_pt (PT.const 0) (push_pt (PT.comp PT.fst (PT.comp PT.snd h1))
      (PT.comp PT.snd (PT.comp PT.snd h1)))
  refine of_eq h2 ?_
  intro p
  have := (add_spec (p, (false, 1)) (by simp)).2
  rw [this, P_one]
  simp

theorem succ_pt : IsPolyTime (fun n : ℕ => n + 1) :=
  PT.comp (g := fun p : ℕ × ℕ => p.1 + p.2) add_polyTime (PT.pair PT.id' (PT.const 1))

theorem lt_spec : ∀ x : (ℕ × ℕ) × (Bool × ℕ),
    (serW bxor3 bbor x).2.1 = decide (x.1.1 < x.1.2 + x.2.1.toNat) := by
  intro x
  refine W_induction (ser_dec bxor3 bbor) (motive := fun x =>
    (serW bxor3 bbor x).2.1 = decide (x.1.1 < x.1.2 + x.2.1.toNat)) ?_ x
  rintro ⟨⟨a, b⟩, c, s⟩ ih
  unfold serW at ih ⊢
  rw [W_unfold (ser_dec bxor3 bbor)]
  by_cases hc : scond ((a, b), (c, s)) = true
  · rw [if_pos hc, ih hc]
    show decide (a / 2 < b / 2 + (bbor (decide (a % 2 = 1)) (decide (b % 2 = 1)) c).toNat)
      = decide (a < b + c.toNat)
    have ea := Nat.div_add_mod a 2
    have eb := Nat.div_add_mod b 2
    rw [decide_eq_decide]
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      cases c <;> simp [ha, hb, bbor] <;> omega
  · rw [if_neg hc]
    have hab : a = 0 ∧ b = 0 := by simpa [scond] using hc
    obtain ⟨rfl, rfl⟩ := hab
    show c = decide (0 < 0 + c.toNat)
    cases c <;> simp

theorem sub_spec : ∀ x : (ℕ × ℕ) × (Bool × ℕ), x.2.2 ≠ 0 → x.1.2 + x.2.1.toNat ≤ x.1.1 →
    (serW bxor3 bbor x).2.2 ≠ 0 ∧
      P 0 (serW bxor3 bbor x).2.2 = P (x.1.1 - x.1.2 - x.2.1.toNat) x.2.2 := by
  intro x
  refine W_induction (ser_dec bxor3 bbor) (motive := fun x => x.2.2 ≠ 0 →
    x.1.2 + x.2.1.toNat ≤ x.1.1 → (serW bxor3 bbor x).2.2 ≠ 0 ∧
      P 0 (serW bxor3 bbor x).2.2 = P (x.1.1 - x.1.2 - x.2.1.toNat) x.2.2) ?_ x
  rintro ⟨⟨a, b⟩, c, s⟩ ih hs hle
  have hs' : s ≠ 0 := hs
  have hle' : b + c.toNat ≤ a := hle
  unfold serW at ih ⊢
  rw [W_unfold (ser_dec bxor3 bbor)]
  have ea := Nat.div_add_mod a 2
  have eb := Nat.div_add_mod b 2
  by_cases hc : scond ((a, b), (c, s)) = true
  · rw [if_pos hc]
    have hle2 : b / 2 + (bbor (decide (a % 2 = 1)) (decide (b % 2 = 1)) c).toNat ≤ a / 2 := by
      revert hle'
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
        cases c <;> simp [ha, hb, bbor] <;> omega
    obtain ⟨h1, h2⟩ := ih hc (push_ne_zero _ hs') hle2
    refine ⟨h1, h2.trans ?_⟩
    show P (a / 2 - b / 2 - (bbor (decide (a % 2 = 1)) (decide (b % 2 = 1)) c).toNat)
      (push (bxor3 (decide (a % 2 = 1)) (decide (b % 2 = 1)) c) s) = P (a - b - c.toNat) s
    rw [P_push _ _ hs']
    congr 1
    rw [push_eq]
    revert hle' hle2
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      cases c <;> simp [ha, hb, bxor3, bbor] <;> omega
  · rw [if_neg hc]
    have hab : a = 0 ∧ b = 0 := by simpa [scond] using hc
    obtain ⟨rfl, rfl⟩ := hab
    refine ⟨hs', ?_⟩
    have hc0 : c = false := by
      revert hle'
      cases c <;> simp
    subst hc0
    rfl

theorem lt_polyTime : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2)) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => serW bxor3 bbor (p, (false, 1))) :=
    PT.comp (ser_pt bxor3 bbor) (PT.pair PT.id' (PT.const (false, 1)))
  have h2 : IsPolyTime (fun p : ℕ × ℕ => (serW bxor3 bbor (p, (false, 1))).2.1) :=
    PT.comp PT.fst (PT.comp PT.snd h1)
  refine of_eq h2 ?_
  intro p
  rw [lt_spec]
  simp

theorem sub_polyTime : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => serW bxor3 bbor (p, (false, 1))) :=
    PT.comp (ser_pt bxor3 bbor) (PT.pair PT.id' (PT.const (false, 1)))
  have h2 : IsPolyTime (fun p : ℕ × ℕ => P 0 (serW bxor3 bbor (p, (false, 1))).2.2) :=
    P_pt (PT.const 0) (PT.comp PT.snd (PT.comp PT.snd h1))
  have h3 : IsPolyTime (fun p : ℕ × ℕ => if decide (p.1 < p.2) then 0
      else P 0 (serW bxor3 bbor (p, (false, 1))).2.2) :=
    PT.ite lt_polyTime (PT.const 0) h2
  refine of_eq h3 ?_
  intro p
  by_cases h : p.1 < p.2
  · simp [h]
    omega
  · have := (sub_spec (p, (false, 1)) (by simp) (by simp; omega)).2
    simp only [h, decide_false, Bool.false_eq_true, if_false]
    rw [this, P_one]
    simp

theorem eq_polyTime : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
  have hswap : IsPolyTime (fun p : ℕ × ℕ => decide (p.2 < p.1)) :=
    PT.comp (g := fun p : ℕ × ℕ => decide (p.1 < p.2)) lt_polyTime (PT.pair PT.snd PT.fst)
  refine of_eq (bool2 (fun x y => !x && !y) lt_polyTime hswap) ?_
  intro p
  rcases lt_trichotomy p.1 p.2 with h | h | h
  · have h2 : ¬ p.2 < p.1 := by omega
    have h3 : p.1 ≠ p.2 := by omega
    simp [h, h3]
  · simp [h]
  · have h2 : ¬ p.1 < p.2 := by omega
    have h3 : p.1 ≠ p.2 := by omega
    simp [h, h3]

theorem pred_pt : IsPolyTime (fun n : ℕ => n - 1) :=
  PT.comp (g := fun p : ℕ × ℕ => p.1 - p.2) sub_polyTime (PT.pair PT.id' (PT.const 1))

def zcond (x : ℕ × ℕ) : Bool := !decide (x.1 = 0)

def zstep (x : ℕ × ℕ) : ℕ × ℕ := (x.1 / 2, x.2 + 1)

def zmu (x : ℕ × ℕ) : ℕ := Nat.size x.1

theorem z_dec : ∀ a, zcond a = true → zmu (zstep a) < zmu a := by
  rintro ⟨n, k⟩ h
  have hn : n ≠ 0 := by simpa [zcond] using h
  have := size_half hn
  show Nat.size (n / 2) < Nat.size n
  omega

theorem z_pt : IsPolyTime (W zcond zstep zmu) := by
  refine loopW zcond zstep ?_ ?_ zmu 1 z_dec ?_ ?_
  · exact bool1 (fun b => !b) (PT.comp PT.isZero PT.fst)
  · exact PT.pair (PT.comp PT.half PT.fst) (PT.comp (g := fun n : ℕ => n + 1) succ_pt PT.snd)
  · rintro ⟨n, k⟩
    rw [len_pair, len_nat, len_nat]
    show Nat.size n ≤ _
    omega
  · rintro ⟨n, k⟩ _
    show len (n / 2, k + 1) ≤ len (n, k) + 1
    simp only [len_pair, len_nat]
    have h1 := size_half_le n
    have h2 : Nat.size (k + 1) ≤ Nat.size k + 1 := size_le_succ (by omega)
    omega

theorem z_spec : ∀ x : ℕ × ℕ, (W zcond zstep zmu x).2 = x.2 + Nat.size x.1 := by
  intro x
  refine W_induction z_dec (motive := fun x =>
    (W zcond zstep zmu x).2 = x.2 + Nat.size x.1) ?_ x
  rintro ⟨n, k⟩ ih
  rw [W_unfold z_dec]
  by_cases hc : zcond (n, k) = true
  · rw [if_pos hc, ih hc]
    have hn : n ≠ 0 := by simpa [zcond] using hc
    have := size_half hn
    show k + 1 + Nat.size (n / 2) = k + Nat.size n
    omega
  · rw [if_neg hc]
    have hn : n = 0 := by simpa [zcond] using hc
    subst hn
    simp

theorem size_pt : IsPolyTime (fun n : ℕ => Nat.size n) := by
  have h : IsPolyTime (fun n : ℕ => (W zcond zstep zmu (n, 0)).2) :=
    PT.comp PT.snd (PT.comp z_pt (PT.pair PT.id' (PT.const 0)))
  refine of_eq h ?_
  intro n
  rw [z_spec]
  simp

theorem log2_eq (n : ℕ) : Nat.log2 n = Nat.size n - 1 := by
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [Nat.log2_eq_log_two]
    have h1 : Nat.size n ≤ Nat.log 2 n + 1 := by
      rw [Nat.size_le]
      exact Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : Nat.log 2 n < Nat.size n := by
      rw [Nat.lt_size]
      exact Nat.pow_log_le_self 2 hn
    omega

theorem log2_polyTime : IsPolyTime (fun n : ℕ => Nat.log2 n) := by
  refine of_eq (PT.comp (g := fun n : ℕ => n - 1) pred_pt size_pt) ?_
  intro n
  rw [log2_eq]

def hcond (x : (ℕ × ℕ) × ℕ) : Bool := !(decide (x.1.1 = 0) || decide (x.1.2 = 0))

def hstep (x : (ℕ × ℕ) × ℕ) : (ℕ × ℕ) × ℕ :=
  ((x.1.1 / 2, x.1.2 - 1), push (decide (x.1.1 % 2 = 1)) x.2)

def hmu (x : (ℕ × ℕ) × ℕ) : ℕ := Nat.size x.1.1

theorem h_dec : ∀ a, hcond a = true → hmu (hstep a) < hmu a := by
  rintro ⟨⟨n, i⟩, s⟩ h
  have hn : n ≠ 0 := by
    rintro rfl
    simp [hcond] at h
  have := size_half hn
  show Nat.size (n / 2) < Nat.size n
  omega

theorem h_pt : IsPolyTime (W hcond hstep hmu) := by
  have hn : IsPolyTime (fun x : (ℕ × ℕ) × ℕ => x.1.1) := PT.comp PT.fst PT.fst
  have hi : IsPolyTime (fun x : (ℕ × ℕ) × ℕ => x.1.2) := PT.comp PT.snd PT.fst
  refine loopW hcond hstep ?_ ?_ hmu 1 h_dec ?_ ?_
  · exact bool2 (fun p q => !(p || q)) (PT.comp PT.isZero hn) (PT.comp PT.isZero hi)
  · exact PT.pair (PT.pair (PT.comp PT.half hn) (PT.comp (g := fun n : ℕ => n - 1) pred_pt hi))
      (push_pt (PT.comp PT.odd hn) PT.snd)
  · rintro ⟨⟨n, i⟩, s⟩
    rw [len_pair, len_pair, len_nat]
    show Nat.size n ≤ _
    omega
  · rintro ⟨⟨n, i⟩, s⟩ _
    show len ((n / 2, i - 1), push (decide (n % 2 = 1)) s) ≤ len ((n, i), s) + 1
    simp only [len_pair, len_nat]
    have h1 := size_half_le n
    have h2 : Nat.size (i - 1) ≤ Nat.size i := Nat.size_le_size (Nat.sub_le i 1)
    have h3 := size_push_le (decide (n % 2 = 1)) s
    omega

theorem h_spec : ∀ x : (ℕ × ℕ) × ℕ, (W hcond hstep hmu x).1.1 = x.1.1 / 2 ^ x.1.2 ∧
    (x.2 ≠ 0 → (W hcond hstep hmu x).2 ≠ 0 ∧
      P 0 (W hcond hstep hmu x).2 = P (x.1.1 % 2 ^ x.1.2) x.2) := by
  intro x
  refine W_induction h_dec (motive := fun x =>
    (W hcond hstep hmu x).1.1 = x.1.1 / 2 ^ x.1.2 ∧
    (x.2 ≠ 0 → (W hcond hstep hmu x).2 ≠ 0 ∧
      P 0 (W hcond hstep hmu x).2 = P (x.1.1 % 2 ^ x.1.2) x.2)) ?_ x
  rintro ⟨⟨n, i⟩, s⟩ ih
  rw [W_unfold h_dec]
  by_cases hc : hcond ((n, i), s) = true
  · rw [if_pos hc]
    obtain ⟨h1, h2⟩ := ih hc
    have hni : n ≠ 0 ∧ i ≠ 0 := by simpa [hcond] using hc
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have e1 : n / 2 / 2 ^ j = n / 2 ^ (j + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    have e2 : push (decide (n % 2 = 1)) (n / 2 % 2 ^ j) = n % 2 ^ (j + 1) := by
      rw [push_eq, pow_succ', Nat.mod_mul]
      have hbit : (decide (n % 2 = 1)).toNat = n % 2 := by
        rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;> simp [hn]
      omega
    refine ⟨h1.trans e1, ?_⟩
    intro hs
    have hs' : s ≠ 0 := hs
    obtain ⟨h3, h4⟩ := h2 (push_ne_zero _ hs')
    refine ⟨h3, h4.trans ?_⟩
    show P (n / 2 % 2 ^ j) (push (decide (n % 2 = 1)) s) = P (n % 2 ^ (j + 1)) s
    rw [P_push _ _ hs', e2]
  · rw [if_neg hc]
    have hni : n = 0 ∨ i = 0 := by
      by_contra hcon
      rw [not_or] at hcon
      exact hc (by simp [hcond, hcon.1, hcon.2])
    rcases hni with rfl | rfl
    · simp
    · simp [Nat.mod_one]

theorem shiftRight_polyTime : IsPolyTime (fun p : ℕ × ℕ => p.1 / 2 ^ p.2) := by
  have h : IsPolyTime (fun p : ℕ × ℕ => (W hcond hstep hmu (p, 1)).1.1) :=
    PT.comp PT.fst (PT.comp PT.fst (PT.comp h_pt (PT.pair PT.id' (PT.const 1))))
  refine of_eq h ?_
  intro p
  exact (h_spec (p, 1)).1

theorem testBit_polyTime : IsPolyTime (fun p : ℕ × ℕ => p.1.testBit p.2) := by
  refine of_eq (PT.comp (g := fun n : ℕ => decide (n % 2 = 1)) PT.odd shiftRight_polyTime) ?_
  intro p
  rw [Nat.testBit_eq_decide_div_mod_eq]

theorem lowBits_polyTime : IsPolyTime (fun p : ℕ × ℕ => p.1 % 2 ^ p.2) := by
  have h : IsPolyTime (fun p : ℕ × ℕ => P 0 (W hcond hstep hmu (p, 1)).2) :=
    P_pt (PT.const 0) (PT.comp PT.snd (PT.comp h_pt (PT.pair PT.id' (PT.const 1))))
  refine of_eq h ?_
  intro p
  have := ((h_spec (p, 1)).2 (by simp)).2
  rw [this, P_one]

end Erdos78Arith1
end

section
open ComplexityTheory

namespace Erdos78Arith2

theorem len_nat (n : ℕ) : (BitstringEncoding.bitEncode n).length = Nat.size n := by
  show (Computability.encodeNat n).length = _
  rw [Erdos78Prim2.encodeNat_eq_bits, Nat.size_eq_bits_len]

theorem len_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    (BitstringEncoding.bitEncode (a, b)).length =
      2 * (BitstringEncoding.bitEncode a).length + 1 + (BitstringEncoding.bitEncode b).length := by
  show (BitstringEncoding.delimit (BitstringEncoding.bitEncode a) ++
    BitstringEncoding.bitEncode b).length = _
  simp [BitstringEncoding.length_delimit]

theorem size_mul_pow (a i : ℕ) : Nat.size (a * 2 ^ i) ≤ Nat.size a + i := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self a) (by positivity)

theorem size_div_pow (b i : ℕ) : Nat.size (b / 2 ^ i) ≤ Nat.size b :=
  Nat.size_le_size (Nat.div_le_self _ _)

theorem counterLoop {α : Type} [BitstringEncoding α] (step : α → α) (cnt : α → ℕ)
    (hs : IsPolyTime step) (hc : IsPolyTime cnt) (hcnt : ∀ x, cnt (step x) = cnt x / 2)
    (pB : Polynomial ℕ)
    (hT : ∀ x, Nat.size (cnt x) ≤ (BitstringEncoding.bitEncode x).length)
    (hB : ∀ x i, i ≤ Nat.size (cnt x) →
      (BitstringEncoding.bitEncode (step^[i] x)).length ≤
        pB.eval (BitstringEncoding.bitEncode x).length) :
    IsPolyTime (fun x => step^[Nat.size (cnt x)] x) := by
  have hiter : ∀ x i, cnt (step^[i] x) = cnt x / 2 ^ i := by
    intro x i
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply', hcnt, ih, Nat.div_div_eq_div_mul, pow_succ]
  have hcond : IsPolyTime (fun x : α => if decide (cnt x = 0) then false else true) :=
    PT.ite (PT.comp PT.isZero hc) (PT.const false) (PT.const true)
  refine PT.loop _ step hcond hs Polynomial.X pB _ ?_
  intro x
  refine ⟨Nat.size (cnt x), ?_, hB x, ?_, ?_, rfl⟩
  · simpa using hT x
  · intro i hi
    have h2 : 2 ^ i ≤ cnt x := Nat.lt_size.1 hi
    have h3 : cnt x / 2 ^ i ≠ 0 := (Nat.div_pos h2 (by positivity)).ne'
    simp [hiter, h3]
  · have h3 : cnt x / 2 ^ Nat.size (cnt x) = 0 := Nat.div_eq_of_lt (Nat.lt_size_self _)
    simp [hiter, h3]

def mulStep (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (2 * s.1, s.2.1 / 2, if decide (s.2.1 % 2 = 1) then s.2.2 + s.1 else s.2.2)

theorem mulStep_polyTime (hadd : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2)) :
    IsPolyTime mulStep :=
  PT.pair (PT.comp PT.double PT.fst)
    (PT.pair (PT.comp PT.half (PT.comp PT.fst PT.snd))
      (PT.ite (PT.comp PT.odd (PT.comp PT.fst PT.snd))
        (PT.comp hadd (PT.pair (PT.comp PT.snd PT.snd) PT.fst)) (PT.comp PT.snd PT.snd)))

theorem mulStep_iter (a b acc i : ℕ) :
    mulStep^[i] (a, b, acc) = (a * 2 ^ i, b / 2 ^ i, acc + a * (b % 2 ^ i)) := by
  induction i with
  | zero => simp [Nat.mod_one]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    have h1 : 2 * (a * 2 ^ i) = a * 2 ^ (i + 1) := by ring
    have h2 : b / 2 ^ i / 2 = b / 2 ^ (i + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
    have h3 : b % 2 ^ (i + 1) = b % 2 ^ i + 2 ^ i * (b / 2 ^ i % 2) := Nat.mod_pow_succ
    have h4 : b / 2 ^ i % 2 = 0 ∨ b / 2 ^ i % 2 = 1 := by omega
    simp only [mulStep, h1, h2, h3]
    rcases h4 with h | h
    · simp [h]
    · simp [h]; ring

theorem mulLoop_polyTime (hadd : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2)) :
    IsPolyTime (fun s : ℕ × ℕ × ℕ => mulStep^[Nat.size s.2.1] s) := by
  refine counterLoop mulStep (fun s => s.2.1) (mulStep_polyTime hadd) (PT.comp PT.fst PT.snd)
    (fun _ => rfl) (Polynomial.C 5 * Polynomial.X + Polynomial.C 5) ?_ ?_
  · rintro ⟨a, b, acc⟩
    simp only [len_pair, len_nat]
    omega
  · rintro ⟨a, b, acc⟩ i hi
    rw [mulStep_iter]
    simp only [len_pair, len_nat, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    have h1 := size_mul_pow a i
    have h2 := size_div_pow b i
    have h3 : Nat.size (acc + a * (b % 2 ^ i)) ≤ Nat.size acc + Nat.size a + i + 1 := by
      rw [Nat.size_le]
      have e1 : acc < 2 ^ Nat.size acc := Nat.lt_size_self acc
      have e2 : a * (b % 2 ^ i) < 2 ^ Nat.size a * 2 ^ i :=
        Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.mod_lt _ (by positivity))
      have e3 : 2 ^ Nat.size acc ≤ 2 ^ (Nat.size acc + Nat.size a + i) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have e4 : 2 ^ Nat.size a * 2 ^ i ≤ 2 ^ (Nat.size acc + Nat.size a + i) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have e5 : 2 ^ (Nat.size acc + Nat.size a + i + 1) =
          2 * 2 ^ (Nat.size acc + Nat.size a + i) := by ring
      omega
    simp only at hi
    omega

theorem mulLoop_val (a b : ℕ) :
    mulStep^[Nat.size b] (a, b, 0) = (a * 2 ^ Nat.size b, 0, a * b) := by
  rw [mulStep_iter, Nat.div_eq_of_lt (Nat.lt_size_self b), Nat.mod_eq_of_lt (Nat.lt_size_self b),
    zero_add]

theorem mul_polyTime (hadd : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2)) :
    IsPolyTime (fun p : ℕ × ℕ => p.1 * p.2) := by
  have h := PT.comp (PT.comp PT.snd PT.snd)
    (PT.comp (mulLoop_polyTime hadd) (PT.pair PT.fst (PT.pair PT.snd (PT.const 0))))
  have e : (fun p : ℕ × ℕ => p.1 * p.2) =
      (fun p : ℕ × ℕ => (mulStep^[Nat.size p.2] (p.1, p.2, 0)).2.2) := by
    funext p
    rw [mulLoop_val]
  rw [e]
  exact h

theorem shiftUp_polyTime (hadd : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2)) :
    IsPolyTime (fun p : ℕ × ℕ => p.2 * 2 ^ Nat.size p.1) := by
  have h := PT.comp PT.fst
    (PT.comp (mulLoop_polyTime hadd) (PT.pair PT.snd (PT.pair PT.fst (PT.const 0))))
  have e : (fun p : ℕ × ℕ => p.2 * 2 ^ Nat.size p.1) =
      (fun p : ℕ × ℕ => (mulStep^[Nat.size p.1] (p.2, p.1, 0)).1) := by
    funext p
    rw [mulLoop_val]
  rw [e]
  exact h

def divStep (s : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (if decide (s.1 < s.2.1) then s.1 else s.1 - s.2.1, s.2.1 / 2,
    if decide (s.1 < s.2.1) then 2 * s.2.2.1 else 2 * s.2.2.1 + 1, s.2.2.2 / 2)

theorem divStep_polyTime (hsub : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2))
    (hlt : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2))) : IsPolyTime divStep :=
  have hc : IsPolyTime (fun s : ℕ × ℕ × ℕ × ℕ => decide (s.1 < s.2.1)) :=
    PT.comp hlt (PT.pair PT.fst (PT.comp PT.fst PT.snd))
  have hq : IsPolyTime (fun s : ℕ × ℕ × ℕ × ℕ => s.2.2.1) :=
    PT.comp PT.fst (PT.comp PT.snd PT.snd)
  PT.pair (PT.ite hc PT.fst (PT.comp hsub (PT.pair PT.fst (PT.comp PT.fst PT.snd))))
    (PT.pair (PT.comp PT.half (PT.comp PT.fst PT.snd))
      (PT.pair (PT.ite hc (PT.comp (g := fun n : ℕ => 2 * n) PT.double hq)
        (PT.comp (g := fun n : ℕ => 2 * n + 1) PT.doubleSucc hq))
        (PT.comp PT.half (PT.comp PT.snd (PT.comp PT.snd PT.snd)))))

theorem divStep_bound (r d q c i : ℕ) :
    (divStep^[i] (r, d, q, c)).1 ≤ r ∧ (divStep^[i] (r, d, q, c)).2.1 ≤ d ∧
      (divStep^[i] (r, d, q, c)).2.2.1 + 1 ≤ (q + 1) * 2 ^ i ∧
      (divStep^[i] (r, d, q, c)).2.2.2 ≤ c := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    generalize divStep^[i] (r, d, q, c) = s at ih
    obtain ⟨r', d', q', c'⟩ := s
    obtain ⟨h1, h2, h3, h4⟩ := ih
    simp only at h1 h2 h3 h4
    have e : (q + 1) * 2 ^ (i + 1) = 2 * ((q + 1) * 2 ^ i) := by ring
    simp only [divStep, e]
    refine ⟨?_, ?_, ?_, ?_⟩
    · split <;> omega
    · omega
    · split <;> omega
    · omega

theorem divLoop_polyTime (hsub : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2))
    (hlt : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2))) :
    IsPolyTime (fun s : ℕ × ℕ × ℕ × ℕ => divStep^[Nat.size s.2.2.2] s) := by
  refine counterLoop divStep (fun s => s.2.2.2) (divStep_polyTime hsub hlt)
    (PT.comp PT.snd (PT.comp PT.snd PT.snd))
    (fun _ => rfl) (Polynomial.C 5 * Polynomial.X + Polynomial.C 5) ?_ ?_
  · rintro ⟨r, d, q, c⟩
    simp only [len_pair, len_nat]
    omega
  · rintro ⟨r, d, q, c⟩ i hi
    obtain ⟨h1, h2, h3, h4⟩ := divStep_bound r d q c i
    generalize divStep^[i] (r, d, q, c) = s at h1 h2 h3 h4
    obtain ⟨r', d', q', c'⟩ := s
    simp only at h1 h2 h3 h4 hi
    simp only [len_pair, len_nat, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    have g1 := Nat.size_le_size h1
    have g2 := Nat.size_le_size h2
    have g4 := Nat.size_le_size h4
    have g3 : Nat.size q' ≤ Nat.size q + i := by
      rw [Nat.size_le, pow_add]
      have e1 : q + 1 ≤ 2 ^ Nat.size q := Nat.lt_size_self q
      have e2 : (q + 1) * 2 ^ i ≤ 2 ^ Nat.size q * 2 ^ i := Nat.mul_le_mul_right _ e1
      omega
    omega

theorem divStep_run (b : ℕ) : ∀ j r q c : ℕ, r < b * 2 ^ (j + 1) →
    (divStep^[j + 1] (r, b * 2 ^ j, q, c)).1 < b ∧
      q * (b * 2 ^ (j + 1)) + r =
        (divStep^[j + 1] (r, b * 2 ^ j, q, c)).2.2.1 * b + (divStep^[j + 1] (r, b * 2 ^ j, q, c)).1 := by
  intro j
  induction j with
  | zero =>
    intro r q c hr
    simp only [zero_add, pow_one, pow_zero, mul_one, Function.iterate_one] at hr ⊢
    by_cases h : r < b
    · have e : divStep (r, b, q, c) = (r, b / 2, 2 * q, c / 2) := by simp [divStep, h]
      rw [e]
      exact ⟨h, by ring⟩
    · have e : divStep (r, b, q, c) = (r - b, b / 2, 2 * q + 1, c / 2) := by simp [divStep, h]
      rw [e]
      have e3 : (2 * q + 1) * b = q * (b * 2) + b := by ring
      simp only [e3]
      constructor <;> omega
  | succ j ih =>
    intro r q c hr
    rw [Function.iterate_succ_apply]
    have hd : b * 2 ^ (j + 1) / 2 = b * 2 ^ j := by
      rw [pow_succ, ← mul_assoc]
      exact Nat.mul_div_cancel _ (by norm_num)
    have e2 : b * 2 ^ (j + 1 + 1) = 2 * (b * 2 ^ (j + 1)) := by ring
    by_cases h : r < b * 2 ^ (j + 1)
    · have e : divStep (r, b * 2 ^ (j + 1), q, c) = (r, b * 2 ^ j, 2 * q, c / 2) := by
        simp [divStep, h, hd]
      rw [e]
      obtain ⟨h1, h2⟩ := ih r (2 * q) (c / 2) h
      refine ⟨h1, ?_⟩
      rw [← h2]
      ring
    · have e : divStep (r, b * 2 ^ (j + 1), q, c) =
          (r - b * 2 ^ (j + 1), b * 2 ^ j, 2 * q + 1, c / 2) := by
        simp [divStep, h, hd]
      rw [e]
      obtain ⟨h1, h2⟩ := ih (r - b * 2 ^ (j + 1)) (2 * q + 1) (c / 2) (by omega)
      refine ⟨h1, ?_⟩
      rw [← h2]
      have e3 : (2 * q + 1) * (b * 2 ^ (j + 1)) = q * (2 * (b * 2 ^ (j + 1))) + b * 2 ^ (j + 1) := by
        ring
      rw [e2, e3]
      omega

def divInit (p : ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (p.1, p.2 * 2 ^ Nat.size p.1, 0, 1 * 2 ^ Nat.size p.1)

theorem divInit_polyTime (hadd : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2)) : IsPolyTime divInit :=
  PT.pair PT.fst (PT.pair (shiftUp_polyTime hadd)
    (PT.pair (PT.const 0) (PT.comp (g := fun p : ℕ × ℕ => p.2 * 2 ^ Nat.size p.1)
      (shiftUp_polyTime hadd) (PT.pair PT.fst (PT.const 1)))))

theorem divLoop_val (a b : ℕ) (hb : 0 < b) :
    (divStep^[Nat.size (divInit (a, b)).2.2.2] (divInit (a, b))).2.2.1 = a / b ∧
      (divStep^[Nat.size (divInit (a, b)).2.2.2] (divInit (a, b))).1 = a % b := by
  have hsz : Nat.size (divInit (a, b)).2.2.2 = Nat.size a + 1 := by
    simp only [divInit, one_mul]
    exact Nat.size_pow
  rw [hsz]
  have hr : a < b * 2 ^ (Nat.size a + 1) := by
    have e1 : a < 2 ^ Nat.size a := Nat.lt_size_self a
    have e2 : 2 ^ Nat.size a ≤ b * 2 ^ Nat.size a := Nat.le_mul_of_pos_left _ hb
    have e3 : b * 2 ^ (Nat.size a + 1) = 2 * (b * 2 ^ Nat.size a) := by ring
    omega
  obtain ⟨h1, h2⟩ := divStep_run b (Nat.size a) a 0 (1 * 2 ^ Nat.size a) hr
  simp only [divInit]
  generalize divStep^[Nat.size a + 1] (a, b * 2 ^ Nat.size a, 0, 1 * 2 ^ Nat.size a) = s
    at h1 h2 ⊢
  rw [zero_mul, zero_add] at h2
  have hc := Nat.mul_comm b s.2.2.1
  have key := (Nat.div_mod_unique hb).2 ⟨(by omega : s.1 + b * s.2.2.1 = a), h1⟩
  exact ⟨key.1.symm, key.2.symm⟩

theorem divMod_polyTime (hadd : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2))
    (hsub : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2))
    (hlt : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2))) :
    IsPolyTime (fun p : ℕ × ℕ => p.1 / p.2) ∧ IsPolyTime (fun p : ℕ × ℕ => p.1 % p.2) := by
  have hrun : IsPolyTime (fun p : ℕ × ℕ => divStep^[Nat.size (divInit p).2.2.2] (divInit p)) :=
    PT.comp (divLoop_polyTime hsub hlt) (divInit_polyTime hadd)
  have hz : IsPolyTime (fun p : ℕ × ℕ => decide (p.2 = 0)) := PT.comp PT.isZero PT.snd
  have hq := PT.ite hz (PT.const 0) (PT.comp (PT.comp PT.fst (PT.comp PT.snd PT.snd)) hrun)
  have hr := PT.ite hz PT.fst (PT.comp PT.fst hrun)
  have eq : (fun p : ℕ × ℕ => p.1 / p.2) = (fun p : ℕ × ℕ => if decide (p.2 = 0) then 0 else
      (divStep^[Nat.size (divInit p).2.2.2] (divInit p)).2.2.1) := by
    funext p
    obtain ⟨a, b⟩ := p
    by_cases hb : b = 0
    · simp [hb]
    · simp only [hb, decide_false, Bool.false_eq_true, if_false]
      exact (divLoop_val a b (Nat.pos_of_ne_zero hb)).1.symm
  have er : (fun p : ℕ × ℕ => p.1 % p.2) = (fun p : ℕ × ℕ => if decide (p.2 = 0) then p.1 else
      (divStep^[Nat.size (divInit p).2.2.2] (divInit p)).1) := by
    funext p
    obtain ⟨a, b⟩ := p
    by_cases hb : b = 0
    · simp [hb]
    · simp only [hb, decide_false, Bool.false_eq_true, if_false]
      exact (divLoop_val a b (Nat.pos_of_ne_zero hb)).2.symm
  rw [eq, er]
  exact ⟨hq, hr⟩

end Erdos78Arith2
end
section
open ComplexityTheory

namespace Erdos78Arith

theorem arithFacts : PT.ArithFacts where
  add := Erdos78Arith1.add_polyTime
  sub := Erdos78Arith1.sub_polyTime
  mul := Erdos78Arith2.mul_polyTime Erdos78Arith1.add_polyTime
  div := (Erdos78Arith2.divMod_polyTime Erdos78Arith1.add_polyTime Erdos78Arith1.sub_polyTime
    Erdos78Arith1.lt_polyTime).1
  mod := (Erdos78Arith2.divMod_polyTime Erdos78Arith1.add_polyTime Erdos78Arith1.sub_polyTime
    Erdos78Arith1.lt_polyTime).2
  lt := Erdos78Arith1.lt_polyTime
  eq := Erdos78Arith1.eq_polyTime
  log2 := Erdos78Arith1.log2_polyTime
  testBit := Erdos78Arith1.testBit_polyTime
  shiftRight := Erdos78Arith1.shiftRight_polyTime
  lowBits := Erdos78Arith1.lowBits_polyTime

end Erdos78Arith
end

open Finset ComplexityTheory BitstringEncoding Erdos78Arith1 Erdos78Arith

namespace CohenPT

structure Raw where
  val : List Bool

instance : BitstringEncoding Raw where
  encode w := w.val
  decode v := some ⟨v⟩
  decode_encode _ := rfl

variable {A B C X : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

lemma raw_pt : IsPolyTime (fun x : A => Raw.mk (bitEncode x)) := by
  refine Erdos78Prim2.polyTime_of_phi _ (fun b => b.toList) true ?_
  intro x
  change bitEncode x = Erdos78Prim2.phi _ _ (bitEncode x)
  cases bitEncode x <;> rfl

lemma tail_pt : IsPolyTime (fun x : Raw => Raw.mk x.val.tail) := by
  refine Erdos78Prim2.polyTime_of_phi _ (fun _ => []) true ?_
  intro x
  rfl

lemma nonempty_pt : IsPolyTime (fun x : Raw => !x.val.isEmpty) := by
  refine Erdos78Prim2.polyTime_of_phi _ (fun b => [b.isSome]) false ?_
  rintro ⟨_ | ⟨_,_⟩⟩ <;> rfl

lemma length_pt : IsPolyTime (fun x : A => len x) := by
  let c (z : Raw × ℕ) := !z.1.val.isEmpty
  let d (z : Raw × ℕ) := (Raw.mk z.1.val.tail,z.2+1)
  let m (z : Raw × ℕ) := z.1.val.length
  have hc : IsPolyTime c := PT.comp (g := fun x : Raw => !x.val.isEmpty) nonempty_pt PT.fst
  have hd : IsPolyTime d := PT.pair
    (PT.comp (g := fun x : Raw => Raw.mk x.val.tail) tail_pt PT.fst)
    (PT.comp (g := fun n : ℕ => n + 1) succ_pt PT.snd)
  have hm : ∀ z, c z = true → m (d z) < m z := by
    rintro ⟨⟨_ | ⟨_,_⟩⟩,k⟩ <;> simp [c,m,d]
  have hl (r : Raw) : len r = r.val.length := rfl
  have hp := loopW c d hc hd m 1 hm
    (by rintro ⟨v,k⟩; simp only [m,len_pair,hl]; omega)
    (by
      rintro ⟨v,k⟩ _
      have := size_le_succ (show k+1 ≤ 2*k+1 by omega)
      simp only [d,len_pair,hl,len_nat,List.length_tail]
      omega)
  have spec (z : Raw × ℕ) : (W c d m z).2 = m z + z.2 := by
    refine W_induction hm (motive := fun z => (W c d m z).2 = m z + z.2) ?_ z
    intro a ih
    rw [W_unfold hm]
    by_cases h : c a = true
    · rw [if_pos h,ih h]
      have := hm a h
      simp only [d,m,List.length_tail] at *
      omega
    · rw [if_neg h]
      have e : a.1.val = [] := by simpa [c] using h
      simp [m,e]
  refine of_eq (PT.comp PT.snd (PT.comp hp (PT.pair raw_pt (PT.const 0)))) ?_
  intro x
  exact (spec _).trans (Nat.add_zero _)

lemma len_list (s : List Bool) : len s = 3*s.length := by
  change (((s.map bitEncode).map delimit).flatten).length = 3 * s.length
  induction s with
  | nil => rfl
  | cons b s ih =>
    simp only [List.map_cons,List.flatten_cons,List.length_append,List.length_cons]
    rw [ih,show (delimit (bitEncode b)).length = 3 from rfl]
    omega

lemma unary_pt : IsPolyTime (fun x : List Bool => x.length) := by
  refine of_eq (PT.comp arithFacts.div (PT.pair length_pt (PT.const 3))) ?_
  intro x
  simp [len_list]

def Runs (e : X → A) (f : X → B) : Prop := ∃ g : A → B, IsPolyTime g ∧ ∀ x, g (e x) = f x

variable {e : X → A}

namespace Runs

theorem self (e : X → A) : Runs e e := ⟨_,PT.id',fun _ => rfl⟩

theorem const (c : B) : Runs e (fun _ => c) := ⟨_,PT.const c,fun _ => rfl⟩

theorem comp {f : X → B} (h : Runs e f) {g : B → C} (hg : IsPolyTime g) :
    Runs e (fun x => g (f x)) := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨_,PT.comp hg hp,fun x => congrArg g (he x)⟩

theorem pair {f : X → B} {g : X → C} (h : Runs e f) (k : Runs e g) :
    Runs e (fun x => (f x,g x)) := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨q,hq,hf⟩ := k
  exact ⟨_,PT.pair hp hq,fun x => Prod.ext (he x) (hf x)⟩

theorem eqv {f g : X → B} (h : Runs e f) (hg : ∀ x, f x = g x) : Runs e g := by
  rw [← funext hg]; exact h

theorem branch {b : X → Bool} {f g : X → B} (hb : Runs e b) (hf : Runs e f) (hg : Runs e g) :
    Runs e (fun x => if b x then f x else g x) := by
  obtain ⟨p,hp,h₁⟩ := hb
  obtain ⟨q,hq,h₂⟩ := hf
  obtain ⟨r,hr,h₃⟩ := hg
  refine ⟨_,PT.ite hp hq hr,?_⟩
  intro x
  simp only [h₁,h₂,h₃]

variable {f g : X → ℕ}
theorem add (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => f x + g x) :=
  (hf.pair hg).comp arithFacts.add

theorem sub (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => f x - g x) :=
  (hf.pair hg).comp arithFacts.sub

theorem mul (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => f x * g x) :=
  (hf.pair hg).comp arithFacts.mul

theorem div (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => f x / g x) :=
  (hf.pair hg).comp arithFacts.div

theorem mod (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => f x % g x) :=
  (hf.pair hg).comp arithFacts.mod

theorem lt (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => decide (f x < g x)) :=
  (hf.pair hg).comp arithFacts.lt

theorem eq (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => decide (f x = g x)) :=
  (hf.pair hg).comp arithFacts.eq

theorem bit (hf : Runs e f) (hg : Runs e g) : Runs e (fun x => (f x).testBit (g x)) :=
  (hf.pair hg).comp arithFacts.testBit

theorem size (hf : Runs e f) : Runs e (fun x => (f x).size) := hf.comp size_pt

theorem pow_const (hf : Runs e f) (k : ℕ) : Runs e (fun x => f x ^ k) := by
  induction k with
  | zero => simpa using const (e := e) (1 : ℕ)
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem bin (g : Bool → Bool → Bool) {u v : X → Bool} (h : Runs e u) (k : Runs e v) :
    Runs e (fun x => g (u x) (v x)) :=
  (h.pair k).comp (bool2 g PT.fst PT.snd)

theorem notB {b : X → Bool} (h : Runs e b) : Runs e (fun x => !b x) :=
  h.comp (bool1 _ PT.id')

theorem num {b : X → Bool} (h : Runs e b) : Runs e (fun x => (b x).toNat) := by
  refine (h.branch (const 1) (const 0)).eqv ?_
  intro x
  cases b x <;> rfl

end Runs

abbrev State (A : Type) := A × ℕ × ℕ
def bound (l : ℕ) := (l+1)^2+2

def step (F : State A → ℕ) (s : State A) : State A :=
  (s.1, s.2.1 + 1, F s % 2 ^ bound (len s.1))

lemma get_bound : IsPolyTime (fun x : A => bound (len x)) := by
  have h : IsPolyTime (fun x : A => len x + 1) := PT.comp succ_pt length_pt
  have h' := PT.comp arithFacts.mul (PT.pair h h)
  have b := PT.comp arithFacts.add (PT.pair h' (PT.const 2))
  simpa only [bound,sq] using b

lemma step_pt {F : State A → ℕ} (hf : IsPolyTime F) : IsPolyTime (step F) :=
  PT.pair PT.fst (PT.pair (PT.comp succ_pt (PT.comp PT.fst PT.snd))
    (PT.comp arithFacts.lowBits (PT.pair hf (PT.comp get_bound PT.fst))))

lemma walk (F : State A → ℕ) (x : State A) (i : ℕ) :
    ((step F)^[i] x).1 = x.1 ∧ ((step F)^[i] x).2.1 = x.2.1 + i ∧
    len ((step F)^[i] x).2.2 ≤ len x.2.2 + bound (len x.1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    simp only [step,ih.1,ih.2.1,true_and,Nat.add_assoc]
    apply le_trans _ (Nat.le_add_left ..)
    rw [len_nat,Nat.size_le]
    exact Nat.mod_lt _ (by positivity)

lemma iter_pt (L : A → ℕ) (hL : IsPolyTime L) (F : State A → ℕ) (hf : IsPolyTime F) :
    IsPolyTime (fun s : State A => (step F)^[min (L s.1) (len s.1) - s.2.1] s) := by
  let b x := min (L x) (len x)
  let c (s : State A) := decide (s.2.1 < b s.1)
  have hb : IsPolyTime b := by
    let h := PT.comp arithFacts.lt (PT.pair hL length_pt)
    exact of_eq (PT.ite h hL length_pt) (fun a => by
      simp only [b,decide_eq_true_eq]; split <;> omega)
  have hc : IsPolyTime c :=
    PT.comp arithFacts.lt (PT.pair (PT.comp PT.fst PT.snd) (PT.comp hb PT.fst))
  refine PT.loop c (step F) hc (step_pt hf) Polynomial.X
    (Polynomial.C 8 * (Polynomial.X + 2)^2) _ ?_
  intro x
  have hl : len x.1 ≤ len x := by
    rw [show len x = 2 * len x.1 + 1 + len x.2 from len_pair ..]
    omega
  have h1 : b x.1 ≤ len x.1 := min_le_right ..
  refine ⟨b x.1 - x.2.1, ?_, ?_, ?_, ?_,rfl⟩
  · rw [Polynomial.eval_X]
    exact le_trans (Nat.sub_le _ _) (h1.trans hl)
  · intro i hi
    obtain ⟨hfst,hidx,hval⟩ := walk F x i
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_ofNat]
    change len ((step F)^[i] x) ≤ 8 * (len x + 2)^2
    let y := (step F)^[i] x
    have hlen (s : State A) :
        len s = 2 * len s.1 + 1 + (2 * Nat.size s.2.1 + 1 + len s.2.2) := by
      rcases s with ⟨u,v,w⟩
      simp only [len_pair,len_nat]
    have hidx' : Nat.size (x.2.1+i) ≤ Nat.size x.2.1 + i := by
      clear hi hfst hidx hval y
      induction i with
      | zero => simp
      | succ i ih =>
        have he := size_le_succ (show x.2.1+i+1 ≤ 2*(x.2.1+i)+1 by omega)
        change Nat.size (x.2.1+i+1) ≤ Nat.size x.2.1 + i + 1
        omega
    have ha : i ≤ len x := by omega
    have hh := hlen x
    rw [hlen,hfst,hidx]
    have hh' : bound (len x.1) ≤ (len x+1)^2+2 := by unfold bound; gcongr
    have hx : 2*len x.1 + 1 + (2*(x.2.1+i).size + 1 + len ((step F)^[i] x).2.2) ≤
        3*len x + ((len x+1)^2+2) := by omega
    exact hx.trans (by nlinarith)
  · intro i hi
    have h := walk F x i
    simp only [c,h.1,h.2.1,decide_eq_true_eq]
    omega
  · have h := walk F x (b x.1 - x.2.1)
    simp only [c,h.1,h.2.1,decide_eq_false_iff_not]
    omega

abbrev Domain (N : X → ℕ) := Σ x, Fin (N x)
def extend (e : X → A) (N : X → ℕ) (f : X → ℕ → ℕ) (t : Domain N) : State A :=
  (e t.1, t.2.val, f t.1 t.2.val)

variable {N : X → ℕ} {F : X → ℕ → ℕ}

lemma Runs.up {f : X → B} (h : Runs e f) (N : X → ℕ) (F : X → ℕ → ℕ) :
    Runs (extend e N F) (fun t => f t.1) := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨_,PT.comp hp PT.fst,fun t => he _⟩

lemma axis : Runs (extend e N F) (fun t => t.2.val) := ⟨_,PT.comp PT.fst PT.snd,fun _ => rfl⟩
lemma acc : Runs (extend e N F) (fun t => F t.1 t.2.val) := ⟨_,PT.comp PT.snd PT.snd,fun _ => rfl⟩

lemma extlen (e : X → A) (N : X → ℕ) (F : X → ℕ → ℕ) (t : Domain N) :
    len (e t.1) ≤ len (extend e N F t) := by
  simp only [extend,len_pair]
  omega

lemma Runs.loop {f : X → ℕ → ℕ} (hN : Runs e N) (h : ∀ x, N x ≤ len (e x))
    (h0 : Runs e (fun x => f x 0))
    (hs : Runs (extend e N f) (fun t => f t.1 (t.2.val+1)))
    (hb : ∀ x i, i < N x → f x (i+1) < 2^bound (len (e x))) :
    Runs e (fun x => f x (N x)) := by
  obtain ⟨l,hl,hL⟩ := hN
  obtain ⟨a,ha,hh⟩ := h0
  obtain ⟨p,hp,he⟩ := hs
  have hi := PT.comp (iter_pt l hl p hp) (PT.pair PT.id' (PT.pair (PT.const 0) ha))
  refine ⟨_,PT.comp PT.snd (PT.comp PT.snd hi),?_⟩
  intro x
  have key (i : ℕ) (hi : i ≤ N x) :
      (step p)^[i] (e x,0,a (e x)) = (e x,i,f x i) := by
    induction i with
    | zero => simp [hh]
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih (by omega)]
      have eq : p (e x,i,f x i) = f x (i+1) := he ⟨x,i,hi⟩
      simp only [step,eq,Nat.mod_eq_of_lt (hb x i hi)]
  change ((step p)^[min (l (e x)) (len (e x)) - 0] (e x,0,a (e x))).2.2 = f x (N x)
  rw [hL,min_eq_left (h x),Nat.sub_zero,key _ le_rfl]

def index (e : X → A) (N : X → ℕ) (t : Domain N) := (e t.1,t.2.val)
lemma Runs.weaken {f : X → B} (h : Runs e f) (N : X → ℕ) :
    Runs (index e N) (fun t => f t.1) := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨_,PT.comp hp PT.fst,fun t => he _⟩

lemma ix : Runs (index e N) (fun t => t.2.val) := ⟨_,PT.snd,fun _ => rfl⟩

lemma indlen (e : X → A) (N : X → ℕ) (t : Domain N) :
    len (e t.1) ≤ len (index e N t) := by
  simp only [index,len_pair]
  omega

lemma Runs.extendIndex {f : Domain N → B} (h : Runs (index e N) f) (F : X → ℕ → ℕ) :
    Runs (extend e N F) f := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨_,PT.comp hp (PT.pair PT.fst (PT.comp PT.fst PT.snd)),fun t => he _⟩

lemma bound_large (n : ℕ) : n^2 + 2*n + 2 ≤ bound n := by unfold bound; nlinarith

lemma bound_two (n : ℕ) : 2^(2*n) < 2^bound n := by
  exact Nat.pow_lt_pow_right (by decide) (by have := bound_large n; omega)

lemma bound_self (n : ℕ) : n < 2^bound n :=
  (Nat.lt_two_pow_self (n := n)).trans_le (Nat.pow_le_pow_right (by decide)
    (by have := bound_large n; omega))

lemma Runs.pow {a : X → ℕ} (ha : Runs e a) (hn : Runs e N)
    (h : ∀ x, N x ≤ len (e x)) (h' : ∀ x, a x ≤ 2^len (e x)) :
    Runs e (fun x => a x ^ N x) := by
  apply Runs.loop (f := fun x i => a x ^ i) hn h
  · simp only [pow_zero]; exact const _
  · simp only [pow_succ]
    exact (acc (F := fun x i => a x ^ i)).mul (ha.up _ _)
  · intro x i hi
    apply lt_of_le_of_lt (Nat.pow_le_pow_left (h' x) (i+1))
    rw [← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    have he := Nat.mul_le_mul_left (len (e x)) (show i+1 ≤ len (e x) by have := h x; omega)
    have := bound_large (len (e x))
    rw [sq] at this
    omega

lemma Runs.two (hn : Runs e N) (h : ∀ x, N x ≤ len (e x)) (hp : ∀ x, 0 < len (e x)) :
    Runs e (fun x => 2^N x) :=
  (Runs.const 2).pow hn h (fun x => Nat.pow_le_pow_right (by decide : 0 < 2) (hp x))

lemma Runs.sum (hn : Runs e N) (h : ∀ x, N x ≤ len (e x))
    {g : X → ℕ → ℕ} (hg : Runs (index e N) (fun t => g t.1 t.2.val))
    (hb : ∀ x i, i < N x → g x i ≤ 2^len (e x)) :
    Runs e (fun x => ∑ i ∈ range (N x), g x i) := by
  let f (x : X) (j : ℕ) := ∑ i ∈ range j, g x i
  apply Runs.loop (f := f) hn h
  · simpa [f] using const (e := e) (0:ℕ)
  · refine ((acc (F := f)).add (hg.extendIndex f)).eqv ?_
    intro t
    exact (sum_range_succ _ _).symm
  · intro x i hi
    have h' := h x
    calc
      _ ≤ ∑ _j ∈ range (i+1), 2^len (e x) :=
        sum_le_sum (fun j hj => hb x j (by have := mem_range.mp hj; omega))
      _ = (i+1) * 2^len (e x) := by simp
      _ ≤ 2^len (e x) * 2^len (e x) :=
        Nat.mul_le_mul_right _ (by have := Nat.lt_two_pow_self (n := len (e x)); omega)
      _ < _ := by rw [← pow_add,← two_mul]; exact bound_two _

lemma Runs.count (hn : Runs e N) (h : ∀ x, N x ≤ len (e x))
    {g : X → ℕ → Prop} [∀ x, DecidablePred (g x)]
    (hg : Runs (index e N) (fun t => decide (g t.1 t.2.val))) :
    Runs e (fun x => ((range (N x)).filter (g x)).card) := by
  refine (Runs.sum (g := fun x i => (decide (g x i)).toNat) hn h hg.num ?_).eqv ?_
  · intro x i _
    exact (Bool.toNat_le _).trans (Nat.one_le_pow _ _ (by decide))
  · intro x
    rw [card_filter]
    apply sum_congr rfl
    intro i _
    by_cases hh : g x i <;> simp [hh]

lemma Runs.all (hn : Runs e N) (h : ∀ x, N x ≤ len (e x))
    {g : X → ℕ → Prop} [∀ x, DecidablePred (g x)]
    (hg : Runs (index e N) (fun t => decide (g t.1 t.2.val))) :
    Runs e (fun x => decide (∀ i ∈ range (N x), g x i)) := by
  refine ((hn.count h hg).eq hn).eqv ?_
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have hh := card_filter_eq_iff (s := range (N x)) (p := g x)
  simpa using hh

lemma Runs.find (hn : Runs e N) (h : ∀ x, N x ≤ len (e x))
    {v : X → ℕ} (hv : ∀ x, v x ≤ N x) {g : X → ℕ → Prop} [∀ x, DecidablePred (g x)]
    (hg : Runs (index e N) (fun t => decide (g t.1 t.2.val)))
    (hmin : ∀ x i, i < N x → i ≤ v x → (g x i ↔ v x = i)) : Runs e v := by
  let f (x : X) (j : ℕ) := min (v x) j
  suffices Runs e (fun x => f x (N x)) from this.eqv (fun x => min_eq_left (hv x))
  apply Runs.loop (f := f) hn h
  · simpa [f] using const (e := e) (0:ℕ)
  · have a := acc (e := e) (N := N) (F := f)
    have b := axis (e := e) (N := N) (F := f)
    refine ((a.lt b).branch a ((hg.extendIndex f).branch a (b.add (const 1)))).eqv ?_
    rintro ⟨x,i⟩
    simp only [f,decide_eq_true_eq]
    by_cases hi : i.val ≤ v x
    · simp only [hmin _ _ i.isLt hi]
      split_ifs <;> omega
    · split_ifs <;> omega
  · intro x i hi
    exact lt_of_le_of_lt ((min_le_left _ _).trans ((hv x).trans (h x))) (bound_self _)

end CohenPT
end

-- ===== LeafA_BinField.lean =====
section


open scoped BigOperators
open Finset Polynomial Erdos78CZ16

namespace LeafA

abbrev bfWidth (k : ℕ) : ℕ := 2 * 3 ^ k

lemma bfWidth_pos (k : ℕ) : 0 < bfWidth k := by
  dsimp [bfWidth]; positivity

lemma bfHalf_lt_bfWidth (k : ℕ) : 3 ^ k < bfWidth k := by
  have h : 0 < 3 ^ k := by positivity
  dsimp [bfWidth]
  omega

noncomputable def binFieldOfNat (k u : ℕ) : BinField k :=
  bitsToBinFieldEquiv k (fun i => if u.testBit i.val then 1 else 0)

def natOfBits {b : ℕ} (v : Fin b → ZMod 2) : ℕ :=
  ∑ i : Fin b, (v i).val * 2 ^ i.val

noncomputable def natOfBinField (k : ℕ) (z : BinField k) : ℕ :=
  natOfBits ((bitsToBinFieldEquiv k).symm z)

lemma natOfBits_lt {b : ℕ} (v : Fin b → ZMod 2) : natOfBits v < 2 ^ b := by
  induction b with
  | zero => simp [natOfBits]
  | succ b ih =>
    unfold natOfBits
    rw [Fin.sum_univ_castSucc]
    have h1 : (∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val) < 2 ^ b := by
      simpa [natOfBits] using ih (fun i : Fin b => v i.castSucc)
    have h2 : (v (Fin.last b)).val ≤ 1 := by
      have := (v (Fin.last b)).val_lt
      omega
    have h3 : (v (Fin.last b)).val * 2 ^ b ≤ 2 ^ b := by
      simpa using Nat.mul_le_mul_right (2 ^ b) h2
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [pow_succ']
    omega

lemma natOfBits_testBit {b : ℕ} (v : Fin b → ZMod 2) (j : ℕ) :
    (natOfBits v).testBit j = if h : j < b then decide ((v ⟨j, h⟩).val = 1) else false := by
  induction b generalizing j with
  | zero => simp [natOfBits]
  | succ b ih =>
    unfold natOfBits
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hlow : (∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val) < 2 ^ b :=
      natOfBits_lt (fun x : Fin b => v x.castSucc)
    have hbit_eq :
        (∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val + (v (Fin.last b)).val * 2 ^ b).testBit j =
        if j < b then (∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val).testBit j
        else if j = b then decide ((v (Fin.last b)).val = 1) else false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      by_cases hjb : j < b
      · rw [if_pos hjb]
        have hdvd : 2 ^ (j + 1) ∣ 2 ^ b := Nat.pow_dvd_pow 2 hjb
        obtain ⟨q, hq⟩ := hdvd
        have hdiv :
            (∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val + (v (Fin.last b)).val * 2 ^ b) / 2 ^ j =
            (∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val) / 2 ^ j +
              (v (Fin.last b)).val * (2 * q) := by
          have : (v (Fin.last b)).val * 2 ^ b = ((v (Fin.last b)).val * (2 * q)) * 2 ^ j := by
            rw [hq, pow_succ]; ring
          rw [this, Nat.add_mul_div_right _ _ (by positivity)]
        rw [hdiv, Nat.testBit_eq_decide_div_mod_eq]
        have hmod : ((∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val) / 2 ^ j +
            (v (Fin.last b)).val * (2 * q)) % 2 =
            ((∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val) / 2 ^ j) % 2 := by
          have : (v (Fin.last b)).val * (2 * q) = 2 * ((v (Fin.last b)).val * q) := by ring
          rw [this, Nat.add_mul_mod_self_left]
        rw [hmod]
      · rw [if_neg hjb]
        by_cases hjeq : j = b
        · rw [if_pos hjeq, hjeq]
          have hdiv :
              (∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val + (v (Fin.last b)).val * 2 ^ b) / 2 ^ b =
              (v (Fin.last b)).val := by
            rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlow, zero_add]
          rw [hdiv]
          have hvlt : (v (Fin.last b)).val < 2 := (v (Fin.last b)).val_lt
          interval_cases ((v (Fin.last b)).val) <;> rfl
        · rw [if_neg hjeq]
          have hgt : b + 1 ≤ j := by omega
          have hsum_lt : ∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val + (v (Fin.last b)).val * 2 ^ b < 2 ^ j := by
            have hv1 : (v (Fin.last b)).val ≤ 1 := by have := (v (Fin.last b)).val_lt; omega
            have h1 : ∑ x : Fin b, (v x.castSucc).val * 2 ^ x.val + (v (Fin.last b)).val * 2 ^ b < 2 ^ (b + 1) := by
              rw [pow_succ']
              have : (v (Fin.last b)).val * 2 ^ b ≤ 2 ^ b := by simpa using Nat.mul_le_mul_right (2 ^ b) hv1
              omega
            exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hgt)
          rw [Nat.div_eq_of_lt hsum_lt]
          rfl
    rw [hbit_eq]
    by_cases hjb : j < b
    · rw [if_pos hjb, dif_pos (Nat.lt_succ_of_lt hjb)]
      have hih := ih (fun x : Fin b => v x.castSucc) j
      unfold natOfBits at hih
      rw [hih, dif_pos hjb]
      rfl
    · rw [if_neg hjb]
      by_cases hjeq : j = b
      · subst hjeq
        rw [if_pos rfl, dif_pos (Nat.lt_succ_self j)]
        rfl
      · rw [if_neg hjeq, dif_neg (by omega)]

lemma natOfBinField_lt (k : ℕ) (z : BinField k) : natOfBinField k z < 2 ^ bfWidth k :=
  natOfBits_lt _

lemma natOfBinField_testBit (k : ℕ) (z : BinField k) (j : ℕ) :
    (natOfBinField k z).testBit j =
      if h : j < bfWidth k then decide (((bitsToBinFieldEquiv k).symm z ⟨j, h⟩).val = 1) else false :=
  natOfBits_testBit _ j

lemma binFieldOfNat_natOfBinField (k : ℕ) (z : BinField k) :
    binFieldOfNat k (natOfBinField k z) = z := by
  unfold binFieldOfNat
  have hfun : (fun i : Fin (2 * 3 ^ k) => if (natOfBinField k z).testBit i.val then (1 : ZMod 2) else 0) =
      (bitsToBinFieldEquiv k).symm z := by
    funext i
    rw [natOfBinField_testBit k z i.val, dif_pos i.isLt]
    generalize (bitsToBinFieldEquiv k).symm z i = b
    fin_cases b <;> rfl
  rw [hfun, Equiv.apply_symm_apply]

lemma natOfBinField_binFieldOfNat (k u : ℕ) :
    natOfBinField k (binFieldOfNat k u) = u % 2 ^ bfWidth k := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [natOfBinField_testBit, Nat.testBit_mod_two_pow]
  by_cases hj : j < bfWidth k
  · rw [dif_pos hj, decide_eq_true hj, Bool.true_and]
    unfold binFieldOfNat
    simp only [Equiv.symm_apply_apply]
    cases u.testBit j <;> rfl
  · rw [dif_neg hj, decide_eq_false hj, Bool.false_and]

lemma binFieldOfNat_mod (k u : ℕ) : binFieldOfNat k (u % 2 ^ bfWidth k) = binFieldOfNat k u := by
  unfold binFieldOfNat
  congr 1
  funext i
  rw [Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and]

lemma binFieldOfNat_zero (k : ℕ) : binFieldOfNat k 0 = 0 := by
  unfold binFieldOfNat bitsToBinFieldEquiv
  simp [bitsToPoly]

lemma binFieldOfNat_one (k : ℕ) : binFieldOfNat k 1 = 1 := by
  unfold binFieldOfNat bitsToBinFieldEquiv
  simp only [Equiv.coe_fn_mk]
  have hpoly : bitsToPoly k (fun i : Fin (2 * 3 ^ k) => if (1 : ℕ).testBit i.val then (1 : ZMod 2) else 0) = 1 := by
    unfold bitsToPoly
    rw [Finset.sum_eq_single (⟨0, bfWidth_pos k⟩ : Fin (2 * 3 ^ k))]
    · simp
    · intro i _ hi
      have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
      have htb : (1 : ℕ).testBit i.val = false := by
        cases hval : i.val with
        | zero => exact absurd hval hne
        | succ m => simp [Nat.testBit_succ]
      simp [htb]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hpoly]
  exact map_one _

def gf2Add (L u v : ℕ) : ℕ :=
  ∑ i ∈ Finset.range L, if u.testBit i ≠ v.testBit i then 2 ^ i else 0

lemma gf2Add_eq_natOfBits (L u v : ℕ) :
    gf2Add L u v =
      natOfBits (fun i : Fin L =>
        (if u.testBit i.val then (1 : ZMod 2) else 0) +
        (if v.testBit i.val then (1 : ZMod 2) else 0)) := by
  unfold gf2Add natOfBits
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  dsimp only
  cases u.testBit i.val <;> cases v.testBit i.val <;>
    simp [show (1 : ZMod 2) + 1 = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl]

lemma gf2Add_lt (L u v : ℕ) : gf2Add L u v < 2 ^ L := by
  rw [gf2Add_eq_natOfBits]; exact natOfBits_lt _

lemma gf2Add_testBit (L u v j : ℕ) :
    (gf2Add L u v).testBit j = if j < L then xor (u.testBit j) (v.testBit j) else false := by
  rw [gf2Add_eq_natOfBits, natOfBits_testBit]
  by_cases hj : j < L
  · rw [dif_pos hj, if_pos hj]
    cases u.testBit j <;> cases v.testBit j <;> decide
  · rw [dif_neg hj, if_neg hj]

lemma binFieldOfNat_gf2Add (k u v : ℕ) :
    binFieldOfNat k (gf2Add (bfWidth k) u v) = binFieldOfNat k u + binFieldOfNat k v := by
  unfold binFieldOfNat bitsToBinFieldEquiv
  simp only [Equiv.coe_fn_mk, ← map_add]
  congr 1
  unfold bitsToPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  dsimp only
  rw [gf2Add_testBit, if_pos i.isLt]
  cases u.testBit i.val <;> cases v.testBit i.val
  · simp
  · simp
  · simp
  · rw [← add_mul, ← map_add]
    simp [show (1 : ZMod 2) + 1 = 0 from rfl]

def gf2MulX (k u : ℕ) : ℕ :=
  let L := bfWidth k
  let M := 3 ^ k
  let s := (2 * (u % 2 ^ L)) % 2 ^ L
  if u.testBit (L - 1) then gf2Add L s (2 ^ M + 1) else s

lemma gf2MulX_lt (k u : ℕ) : gf2MulX k u < 2 ^ bfWidth k := by
  unfold gf2MulX
  dsimp only
  split_ifs
  · exact gf2Add_lt _ _ _
  · exact Nat.mod_lt _ (by positivity)

lemma binFieldOfNat_gf2MulX (k u : ℕ) :
    binFieldOfNat k (gf2MulX k u) =
      binFieldOfNat k u * Ideal.Quotient.mk (Ideal.span ({explicitIrredPoly 2 k} : Set _)) Polynomial.X := by
  set L := bfWidth k
  set M := 3 ^ k
  have hL_pos : 0 < L := bfWidth_pos k
  have hML : M < L := bfHalf_lt_bfWidth k
  have hM_pos : 0 < M := by positivity
  let pU : Polynomial (ZMod 2) :=
    bitsToPoly k (fun i : Fin L => if u.testBit i.val then 1 else 0)
  let cTop : ZMod 2 := if u.testBit (L - 1) then 1 else 0
  let pRes : Polynomial (ZMod 2) :=
    bitsToPoly k (fun i : Fin L => if (gf2MulX k u).testBit i.val then 1 else 0)
  have hpoly_eq : pRes = pU * Polynomial.X - Polynomial.C cTop * explicitIrredPoly 2 k := by
    ext j
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have hpUX_c : (pU * Polynomial.X).coeff j = if j = 0 then 0 else pU.coeff (j - 1) := by
      cases j with
      | zero => simp
      | succ m => simp [Polynomial.coeff_mul_X]
    rw [hpUX_c]
    have hpU_c : ∀ n, pU.coeff n = if h : n < L then (if u.testBit n then 1 else 0) else 0 := by
      intro n
      by_cases hn : n < L
      · rw [dif_pos hn]; exact bitsToPoly_coeff k _ ⟨n, hn⟩
      · rw [dif_neg hn]
        unfold pU bitsToPoly
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero (fun i _ => ?_)
        have hi : i.val < L := i.isLt
        have hne : n ≠ i.val := by omega
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne, mul_zero]
    have hpRes_c : ∀ n, pRes.coeff n = if n < L then (if (gf2MulX k u).testBit n then 1 else 0) else 0 := by
      intro n
      by_cases hn : n < L
      · rw [if_pos hn]; exact bitsToPoly_coeff k _ ⟨n, hn⟩
      · rw [if_neg hn]
        unfold pRes bitsToPoly
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero (fun i _ => ?_)
        have hi : i.val < L := i.isLt
        have hne : n ≠ i.val := by omega
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne, mul_zero]
    have hE_c : ∀ n, (explicitIrredPoly 2 k).coeff n =
        (if n = L then (1 : ZMod 2) else 0) + (if n = M then 1 else 0) + (if n = 0 then 1 else 0) := by
      intro n
      unfold explicitIrredPoly
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, L, bfWidth, M]
    have hs_tb : ∀ n, ((2 * (u % 2 ^ L)) % 2 ^ L).testBit n =
        if n < L then (if n = 0 then false else u.testBit (n - 1)) else false := by
      intro n
      rw [Nat.testBit_mod_two_pow]
      by_cases hn : n < L
      · rw [decide_eq_true hn, Bool.true_and, if_pos hn]
        cases n with
        | zero => simp [Nat.testBit_zero]
        | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (2 * (u % 2 ^ L)) / 2 ^ (m + 1) = (u % 2 ^ L) / 2 ^ m := by
            rw [pow_succ', Nat.mul_div_mul_left _ _ (by decide)]
          rw [hdiv]
          have hm : m < L := by omega
          have htb : (u % 2 ^ L).testBit m = u.testBit m := by
            rw [Nat.testBit_mod_two_pow, decide_eq_true hm, Bool.true_and]
          simpa [Nat.testBit_eq_decide_div_mod_eq] using htb
      · rw [decide_eq_false hn, Bool.false_and, if_neg hn]
    have h2M1_tb : ∀ n, (2 ^ M + 1).testBit n = (decide (n = M) || decide (n = 0)) := by
      intro n
      rw [Nat.testBit_eq_decide_div_mod_eq]
      cases n with
      | zero =>
        simp only [pow_zero, Nat.div_one, decide_true, Bool.or_true]
        have heven : 2 ∣ 2 ^ M := dvd_pow_self 2 (Nat.ne_of_gt hM_pos)
        obtain ⟨q, hq⟩ := heven
        rw [hq]; simp
      | succ m =>
        simp only [Nat.succ_ne_zero, decide_false, Bool.or_false]
        by_cases hlt : m + 1 < M
        · have hne : m + 1 ≠ M := by omega
          rw [decide_eq_false hne]
          have hdvd : 2 ^ (m + 2) ∣ 2 ^ M := Nat.pow_dvd_pow 2 hlt
          obtain ⟨q, hq⟩ := hdvd
          have hdiv : (2 ^ M + 1) / 2 ^ (m + 1) = 2 * q := by
            have h1 : 2 ^ M + 1 = 1 + (2 * q) * 2 ^ (m + 1) := by rw [hq, pow_succ]; ring
            rw [h1, Nat.add_mul_div_right _ _ (by positivity)]
            have hlt1 : 1 < 2 ^ (m + 1) := by
              have : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (Nat.succ_ne_zero m) 2
              omega
            rw [Nat.div_eq_of_lt hlt1, zero_add]
          rw [hdiv]; simp
        · by_cases heq : m + 1 = M
          · rw [heq]; simp only [decide_true]
            have h1 : 2 ^ M + 1 = 1 + 1 * 2 ^ M := by ring
            rw [h1, Nat.add_mul_div_right _ _ (by positivity)]
            have hlt1 : 1 < 2 ^ M := by
              have : 2 ≤ 2 ^ M := Nat.le_self_pow (Nat.ne_of_gt hM_pos) 2
              omega
            rw [Nat.div_eq_of_lt hlt1, zero_add]; decide
          · rw [decide_eq_false heq]
            have hgt : M + 1 ≤ m + 1 := by omega
            have hlt2 : 2 ^ M + 1 < 2 ^ (m + 1) := by
              have h2M : 2 ^ M + 1 < 2 ^ (M + 1) := by
                rw [pow_succ']
                have : 2 ≤ 2 ^ M := Nat.le_self_pow (Nat.ne_of_gt hM_pos) 2
                omega
              exact lt_of_lt_of_le h2M (Nat.pow_le_pow_right (by decide) hgt)
            rw [Nat.div_eq_of_lt hlt2]; decide
    rw [hpRes_c, hE_c]
    by_cases hjL : j < L
    · rw [if_pos hjL]
      have hj_ne_L : j ≠ L := by omega
      rw [if_neg hj_ne_L, zero_add]
      unfold gf2MulX
      change (if (if u.testBit (L - 1) then gf2Add L ((2 * (u % 2 ^ L)) % 2 ^ L) (2 ^ M + 1)
          else (2 * (u % 2 ^ L)) % 2 ^ L).testBit j then (1 : ZMod 2) else 0) = _
      cases ht : u.testBit (L - 1)
      · simp only [Bool.false_eq_true, ↓reduceIte, hs_tb, hjL, cTop, ht, zero_mul, sub_zero]
        cases j with
        | zero => simp
        | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hpU_c]
          have hm : m < L := by omega
          rw [dif_pos hm]
      · simp only [↓reduceIte, gf2Add_testBit, hjL, hs_tb, h2M1_tb, cTop, ht, one_mul]
        cases j with
        | zero =>
          have h0neM : (0 : ℕ) ≠ M := by omega
          simp [h0neM]
        | succ m =>
          have hm : m < L := by omega
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, decide_false, Bool.or_false,
            hpU_c, dif_pos hm]
          by_cases hmM : m + 1 = M
          · simp [hmM]
            cases u.testBit m <;> decide
          · simp [hmM]
    · rw [if_neg hjL]
      by_cases hj_eq : j = L
      · subst hj_eq
        have hj0 : L ≠ 0 := by omega
        have hjM : L ≠ M := by omega
        have hprev : L - 1 < L := by omega
        simp only [hj0, hjM, ↓reduceIte, add_zero, hpU_c, dif_pos hprev, cTop]
        cases u.testBit (L - 1) <;> decide
      · have hjgt : L < j := by omega
        have hj0 : j ≠ 0 := by omega
        have hjM : j ≠ M := by omega
        have hprev_ge : ¬ (j - 1 < L) := by omega
        simp [hpU_c, hprev_ge, hj_eq, hjM, hj0]
  change Ideal.Quotient.mk (Ideal.span ({explicitIrredPoly 2 k} : Set _)) pRes =
    Ideal.Quotient.mk _ pU * Ideal.Quotient.mk _ Polynomial.X
  rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine ⟨-Polynomial.C cTop, ?_⟩
  rw [hpoly_eq]
  ring

def gf2MulStep (k v : ℕ) (i state : ℕ) : ℕ :=
  let L := bfWidth k
  let acc := state % 2 ^ L
  let cur := state / 2 ^ L
  let acc' := if v.testBit i then gf2Add L acc cur else acc
  let cur' := gf2MulX k cur
  acc' + 2 ^ L * cur'

def gf2MulLoop (k u v : ℕ) : ℕ → ℕ
  | 0 => 0 + 2 ^ bfWidth k * (u % 2 ^ bfWidth k)
  | i + 1 => gf2MulStep k v i (gf2MulLoop k u v i)

def gf2Mul (k u v : ℕ) : ℕ :=
  (gf2MulLoop k u v (bfWidth k)) % 2 ^ bfWidth k

lemma gf2Mul_lt (k u v : ℕ) : gf2Mul k u v < 2 ^ bfWidth k :=
  Nat.mod_lt _ (by positivity)

lemma gf2MulLoop_spec (k u v : ℕ) :
    ∀ n ≤ bfWidth k,
      let st := gf2MulLoop k u v n
      let acc := st % 2 ^ bfWidth k
      let cur := st / 2 ^ bfWidth k
      cur < 2 ^ bfWidth k ∧
      binFieldOfNat k cur =
        binFieldOfNat k u * (Ideal.Quotient.mk (Ideal.span ({explicitIrredPoly 2 k} : Set _)) Polynomial.X) ^ n ∧
      binFieldOfNat k acc =
        binFieldOfNat k u *
          Ideal.Quotient.mk (Ideal.span ({explicitIrredPoly 2 k} : Set _))
            (∑ i ∈ Finset.range n, Polynomial.C (if v.testBit i then (1 : ZMod 2) else 0) * Polynomial.X ^ i) := by
  intro n hn
  set L := bfWidth k
  set Xbar : BinField k := Ideal.Quotient.mk (Ideal.span ({explicitIrredPoly 2 k} : Set _)) Polynomial.X
  induction n with
  | zero =>
    dsimp only [gf2MulLoop]
    rw [zero_add, Nat.mul_mod_right, Nat.mul_div_right _ (by positivity)]
    refine ⟨Nat.mod_lt _ (by positivity), ?_, ?_⟩
    · rw [pow_zero, mul_one, binFieldOfNat_mod]
    · simp [binFieldOfNat_zero]
  | succ n ih =>
    obtain ⟨hcur_lt, hcur_eq, hacc_eq⟩ := ih (Nat.le_of_succ_le hn)
    dsimp only [gf2MulLoop, gf2MulStep]
    set st := gf2MulLoop k u v n
    set acc := st % 2 ^ L
    set cur := st / 2 ^ L
    set acc' := if v.testBit n then gf2Add L acc cur else acc
    set cur' := gf2MulX k cur
    have hacc'_lt : acc' < 2 ^ L := by
      dsimp only [acc']
      split_ifs
      · exact gf2Add_lt _ _ _
      · exact Nat.mod_lt _ (by positivity)
    have hmod : (acc' + 2 ^ L * cur') % 2 ^ L = acc' := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hacc'_lt]
    have hdiv : (acc' + 2 ^ L * cur') / 2 ^ L = cur' := by
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hacc'_lt, zero_add]
    rw [hmod, hdiv]
    refine ⟨gf2MulX_lt k cur, ?_, ?_⟩
    · rw [binFieldOfNat_gf2MulX, hcur_eq, pow_succ, mul_assoc]
    · rw [Finset.sum_range_succ, map_add, mul_add, ← hacc_eq]
      dsimp only [acc']
      cases ht : v.testBit n
      · simp
      · simp only [↓reduceIte, map_one, one_mul, map_pow]
        rw [binFieldOfNat_gf2Add, hcur_eq]

lemma binFieldOfNat_gf2Mul (k u v : ℕ) :
    binFieldOfNat k (gf2Mul k u v) = binFieldOfNat k u * binFieldOfNat k v := by
  have ⟨_, _, hacc⟩ := gf2MulLoop_spec k u v (bfWidth k) le_rfl
  unfold gf2Mul
  rw [hacc]
  congr 1
  change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ (bitsToPoly k _)
  congr 1
  unfold bitsToPoly
  rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (if v.testBit i then (1 : ZMod 2) else 0) * Polynomial.X ^ i)]

def gf2PolyEvalLoop (k d x r : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    let L := bfWidth k
    let acc := gf2PolyEvalLoop k d x r j
    let coeff := (x / 2 ^ ((d - j) * L)) % 2 ^ L
    gf2Add L (gf2Mul k acc r) coeff

def gf2PolyEval (k d x r : ℕ) : ℕ :=
  gf2PolyEvalLoop k d x r (d + 1)

lemma gf2PolyEval_lt (k d x r : ℕ) : gf2PolyEval k d x r < 2 ^ bfWidth k :=
  gf2Add_lt _ _ _

lemma binFieldOfNat_gf2PolyEval (k d x r : ℕ) :
    binFieldOfNat k (gf2PolyEval k d x r) =
      fieldPolyEval (fun i : Fin (d + 1) => binFieldOfNat k ((x / 2 ^ (i.val * bfWidth k)) % 2 ^ bfWidth k))
        (binFieldOfNat k r) := by
  set L := bfWidth k
  set c : ℕ → BinField k := fun i => binFieldOfNat k ((x / 2 ^ (i * L)) % 2 ^ L)
  set R : BinField k := binFieldOfNat k r
  have hloop : ∀ j ≤ d + 1,
      binFieldOfNat k (gf2PolyEvalLoop k d x r j) =
        ∑ t ∈ Finset.range j, c (d + 1 - j + t) * R ^ t := by
    intro j hj
    induction j with
    | zero => simp [gf2PolyEvalLoop, binFieldOfNat_zero]
    | succ j ih =>
      dsimp only [gf2PolyEvalLoop]
      rw [binFieldOfNat_gf2Add, binFieldOfNat_gf2Mul, ih (Nat.le_of_succ_le hj)]
      rw [Finset.sum_mul, Finset.sum_range_succ']
      have h0 : d + 1 - (j + 1) + 0 = d - j := by omega
      rw [h0, pow_zero, mul_one]
      refine congrArg (· + c (d - j)) (Finset.sum_congr rfl (fun t _ => ?_))
      have ht : d + 1 - j + t = d + 1 - (j + 1) + (t + 1) := by omega
      rw [ht, pow_succ, mul_assoc]
  unfold gf2PolyEval fieldPolyEval
  rw [hloop (d + 1) le_rfl]
  simp only [Nat.sub_self, zero_add]
  exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => c i * R ^ i) (d + 1)).symm

def gf2IP4 (k x y : ℕ) : ℕ :=
  let L := bfWidth k
  let t0 := gf2Mul k (x % 2 ^ L) (y % 2 ^ L)
  let t1 := gf2Mul k ((x / 2 ^ L) % 2 ^ L) ((y / 2 ^ L) % 2 ^ L)
  let t2 := gf2Mul k ((x / 2 ^ (2 * L)) % 2 ^ L) ((y / 2 ^ (2 * L)) % 2 ^ L)
  let t3 := gf2Mul k ((x / 2 ^ (3 * L)) % 2 ^ L) ((y / 2 ^ (3 * L)) % 2 ^ L)
  gf2Add L (gf2Add L t0 t1) (gf2Add L t2 t3)

lemma gf2IP4_lt (k x y : ℕ) : gf2IP4 k x y < 2 ^ bfWidth k :=
  gf2Add_lt _ _ _

lemma binFieldOfNat_gf2IP4 (k x y : ℕ) :
    binFieldOfNat k (gf2IP4 k x y) =
      ∑ i : Fin 4,
        binFieldOfNat k ((x / 2 ^ (i.val * bfWidth k)) % 2 ^ bfWidth k) *
        binFieldOfNat k ((y / 2 ^ (i.val * bfWidth k)) % 2 ^ bfWidth k) := by
  unfold gf2IP4
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl,
    zero_mul, one_mul, pow_zero, Nat.div_one]
  simp only [binFieldOfNat_gf2Add, binFieldOfNat_gf2Mul]
  ring

def gf2TruncExt (k d m_out r a b y : ℕ) : ℕ :=
  (gf2Add (bfWidth k) (gf2Mul k a (gf2PolyEval k d y r)) b) % 2 ^ m_out

lemma gf2TruncExt_lt (k d m_out r a b y : ℕ) : gf2TruncExt k d m_out r a b y < 2 ^ m_out :=
  Nat.mod_lt _ (by positivity)

lemma gf2TruncExt_eq_natOfBits (k d m_out : ℕ) (hm : m_out ≤ bfWidth k) (r a b y : ℕ) :
    gf2TruncExt k d m_out r a b y =
      natOfBits (fieldTruncPolyAffineExt (d := d) (binFieldTrunc k m_out hm)
        (binFieldOfNat k r, (binFieldOfNat k a, binFieldOfNat k b))
        (fun i => binFieldOfNat k ((y / 2 ^ (i.val * bfWidth k)) % 2 ^ bfWidth k))) := by
  unfold gf2TruncExt fieldTruncPolyAffineExt binFieldTrunc
  set z := gf2Add (bfWidth k) (gf2Mul k a (gf2PolyEval k d y r)) b
  have hz_eq : binFieldOfNat k a *
      fieldPolyEval (fun i : Fin (d + 1) => binFieldOfNat k ((y / 2 ^ (i.val * bfWidth k)) % 2 ^ bfWidth k))
        (binFieldOfNat k r) + binFieldOfNat k b = binFieldOfNat k z := by
    rw [← binFieldOfNat_gf2PolyEval, ← binFieldOfNat_gf2Mul, ← binFieldOfNat_gf2Add]
  rw [hz_eq]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, natOfBits_testBit]
  by_cases hj : j < m_out
  · rw [decide_eq_true hj, Bool.true_and, dif_pos hj]
    unfold binFieldOfNat
    simp only [Equiv.symm_apply_apply]
    cases z.testBit j <;> rfl
  · rw [decide_eq_false hj, Bool.false_and, dif_neg hj]

lemma binField_add_self (k : ℕ) (z : BinField k) : z + z = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_add]
  have hp : p + p = 0 := by
    ext i
    rw [Polynomial.coeff_add, Polynomial.coeff_zero]
    generalize p.coeff i = c
    fin_cases c <;> decide
  rw [hp, map_zero]

noncomputable def bfChar (k : ℕ) (z : BinField k) : ℝ :=
  if (bitsToBinFieldEquiv k).symm z ⟨0, bfWidth_pos k⟩ = 0 then 1 else -1

lemma bfChar_zero (k : ℕ) : bfChar k 0 = 1 := by
  unfold bfChar
  have h0 : (bitsToBinFieldEquiv k).symm 0 = 0 := by
    have : bitsToBinFieldEquiv k 0 = 0 := by
      unfold bitsToBinFieldEquiv bitsToPoly
      simp
    rw [← this, Equiv.symm_apply_apply]
  simp [h0]

lemma bfChar_add (k : ℕ) (u v : BinField k) :
    bfChar k (u + v) = bfChar k u * bfChar k v := by
  have hlin : (bitsToBinFieldEquiv k).symm (u + v) ⟨0, bfWidth_pos k⟩ =
      (bitsToBinFieldEquiv k).symm u ⟨0, bfWidth_pos k⟩ +
      (bitsToBinFieldEquiv k).symm v ⟨0, bfWidth_pos k⟩ := by
    have hadd : bitsToBinFieldEquiv k
        ((bitsToBinFieldEquiv k).symm u + (bitsToBinFieldEquiv k).symm v) = u + v := by
      have hpoly : bitsToPoly k ((bitsToBinFieldEquiv k).symm u + (bitsToBinFieldEquiv k).symm v) =
          bitsToPoly k ((bitsToBinFieldEquiv k).symm u) + bitsToPoly k ((bitsToBinFieldEquiv k).symm v) := by
        unfold bitsToPoly
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp [Pi.add_apply, add_mul]
      change Ideal.Quotient.mk _ (bitsToPoly k _) = u + v
      rw [hpoly, map_add]
      exact congrArg₂ (· + ·) ((bitsToBinFieldEquiv k).apply_symm_apply u)
        ((bitsToBinFieldEquiv k).apply_symm_apply v)
    have heq := (bitsToBinFieldEquiv k).symm_apply_eq.mpr hadd.symm
    exact congrFun heq ⟨0, bfWidth_pos k⟩
  unfold bfChar
  rw [hlin]
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by
    fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  set a := (bitsToBinFieldEquiv k).symm u ⟨0, bfWidth_pos k⟩
  set b := (bitsToBinFieldEquiv k).symm v ⟨0, bfWidth_pos k⟩
  rcases hz2 a with ha | ha <;> rcases hz2 b with hb | hb <;>
    rw [ha, hb] <;> simp [h11, h10]

lemma bfChar_sq (k : ℕ) (z : BinField k) : bfChar k z * bfChar k z = 1 := by
  unfold bfChar; split_ifs <;> norm_num

lemma bfChar_sum_mul (k : ℕ) (a : BinField k) :
    ∑ z : BinField k, bfChar k (a * z) = if a = 0 then (Fintype.card (BinField k) : ℝ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [bfChar_zero]
  · rw [if_neg ha]
    let z₀ : BinField k := a⁻¹
    have h1 : (bitsToBinFieldEquiv k).symm 1 ⟨0, bfWidth_pos k⟩ = 1 := by
      rw [← binFieldOfNat_one k]
      unfold binFieldOfNat
      simp
    have hneg : bfChar k (a * z₀) = -1 := by
      unfold bfChar
      rw [mul_inv_cancel₀ ha, h1]
      simp [show (1 : ZMod 2) ≠ 0 from by decide]
    have hshift : ∑ z : BinField k, bfChar k (a * z) =
        ∑ z : BinField k, bfChar k (a * (z + z₀)) :=
      (Equiv.sum_comp (Equiv.addRight z₀) (fun z => bfChar k (a * z))).symm
    have hmul : ∑ z : BinField k, bfChar k (a * (z + z₀)) =
        -(∑ z : BinField k, bfChar k (a * z)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [mul_add, bfChar_add, hneg]; ring
    linarith

lemma bfChar_sum_vec (k m : ℕ) (v : Fin m → BinField k) :
    ∑ x : Fin m → BinField k, bfChar k (∑ i : Fin m, x i * v i) =
      if v = 0 then ((Fintype.card (BinField k)) ^ m : ℝ) else 0 := by
  by_cases hv : v = 0
  · subst hv
    simp [bfChar_zero]
  · rw [if_neg hv]
    have hex : ∃ i₀ : Fin m, v i₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    let δ : Fin m → BinField k := fun i => if i = i₀ then (v i₀)⁻¹ else 0
    have hdot : ∑ i : Fin m, δ i * v i = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp [δ, inv_mul_cancel₀ hi₀]
      · intro i _ hi; simp [δ, hi]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have h1 : (bitsToBinFieldEquiv k).symm 1 ⟨0, bfWidth_pos k⟩ = 1 := by
      rw [← binFieldOfNat_one k]; unfold binFieldOfNat; simp
    have hneg : bfChar k (∑ i : Fin m, δ i * v i) = -1 := by
      rw [hdot]; unfold bfChar; rw [h1]; simp
    have hshift : ∑ x : Fin m → BinField k, bfChar k (∑ i : Fin m, x i * v i) =
        ∑ x : Fin m → BinField k, bfChar k (∑ i : Fin m, (x + δ) i * v i) :=
      (Equiv.sum_comp (Equiv.addRight δ) _).symm
    have hmul : ∑ x : Fin m → BinField k, bfChar k (∑ i : Fin m, (x + δ) i * v i) =
        -(∑ x : Fin m → BinField k, bfChar k (∑ i : Fin m, x i * v i)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have hsplit : ∑ i : Fin m, (x + δ) i * v i =
          (∑ i : Fin m, x i * v i) + (∑ i : Fin m, δ i * v i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp [Pi.add_apply, add_mul]
      rw [hsplit, bfChar_add, hneg]; ring
    linarith

lemma bf_parseval (k : ℕ) (f : BinField k → ℝ) (hsum : ∑ z : BinField k, f z = 1) :
    ∑ z : BinField k, (f z - 1 / (Fintype.card (BinField k) : ℝ)) ^ 2 =
      (1 / (Fintype.card (BinField k) : ℝ)) *
        ∑ a ∈ Finset.univ.filter (fun a : BinField k => a ≠ 0),
          (∑ z : BinField k, f z * bfChar k (a * z)) ^ 2 := by
  set Q : ℝ := (Fintype.card (BinField k) : ℝ)
  have hQ_pos : 0 < Q := Nat.cast_pos.mpr Fintype.card_pos
  have hall : ∑ a : BinField k, (∑ z : BinField k, f z * bfChar k (a * z)) ^ 2 =
      Q * ∑ z : BinField k, f z ^ 2 := by
    have h1 : ∀ a : BinField k, (∑ z : BinField k, f z * bfChar k (a * z)) ^ 2 =
        ∑ z : BinField k, ∑ w : BinField k, f z * f w * bfChar k (a * (z + w)) := by
      intro a
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [mul_add, bfChar_add]; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ z : BinField k, ∑ a : BinField k, ∑ w : BinField k, f z * f w * bfChar k (a * (z + w)) =
        ∑ w : BinField k, f z * f w * (∑ a : BinField k, bfChar k ((z + w) * a)) := by
      intro z
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [← Finset.mul_sum]
      refine congrArg (f z * f w * ·) (Finset.sum_congr rfl (fun a _ => by rw [mul_comm]))
    simp_rw [h2, bfChar_sum_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    have hchar2 : ∀ w : BinField k, (z + w = 0) ↔ w = z := by
      intro w
      constructor
      · intro h
        have hzz : z + z = 0 := binField_add_self k z
        calc w = 0 + w := (zero_add w).symm
          _ = (z + z) + w := by rw [hzz]
          _ = z + (z + w) := add_assoc _ _ _
          _ = z + 0 := by rw [h]
          _ = z := add_zero z
      · intro h; subst h; exact binField_add_self k w
    rw [Finset.sum_eq_single z]
    · simp only [(hchar2 z).mpr rfl, ↓reduceIte]; ring
    · intro w _ hw
      have hne : z + w ≠ 0 := fun h => hw ((hchar2 w).mp h)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hsplit : ∑ a : BinField k, (∑ z : BinField k, f z * bfChar k (a * z)) ^ 2 =
      1 + ∑ a ∈ Finset.univ.filter (fun a : BinField k => a ≠ 0),
            (∑ z : BinField k, f z * bfChar k (a * z)) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : BinField k))]
    have hzero : (∑ z : BinField k, f z * bfChar k (0 * z)) ^ 2 = 1 := by
      simp [bfChar_zero, hsum]
    have herase : (Finset.univ : Finset (BinField k)).erase 0 =
        Finset.univ.filter (fun a : BinField k => a ≠ 0) := by
      ext a; simp
    rw [hzero, herase]
  have hlhs : ∑ z : BinField k, (f z - 1 / Q) ^ 2 = (∑ z : BinField k, f z ^ 2) - 1 / Q := by
    have hexp : ∀ z : BinField k, (f z - 1 / Q) ^ 2 = f z ^ 2 - 2 / Q * f z + 1 / Q ^ 2 := by
      intro z; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (∑ z : BinField k, f z ^ 2) - 2 / Q * 1 + Q * (1 / Q ^ 2) = _
    field_simp [hQ_pos.ne']; ring
  rw [hlhs]
  have hnz : ∑ a ∈ Finset.univ.filter (fun a : BinField k => a ≠ 0),
      (∑ z : BinField k, f z * bfChar k (a * z)) ^ 2 = Q * (∑ z : BinField k, f z ^ 2) - 1 := by
    linarith
  rw [hnz]
  field_simp [hQ_pos.ne']

theorem binFieldIP_strongExt_left (k m : ℕ)
    (μ ν : FinDist (Fin m → BinField k)) (k₁ k₂ : ℝ)
    (hμ : μ.HasMinEntropy k₁) (hν : ν.HasMinEntropy k₂) :
    FinDist.tvd
      ((μ.prod ν).map (fun p => (p.1, ∑ i : Fin m, p.1 i * p.2 i)))
      (μ.prod FinDist.univUniform) ≤
    (1 / 2 : ℝ) * Real.sqrt
      (((Fintype.card (BinField k) : ℝ) ^ (m + 1)) * (2 : ℝ) ^ (-k₁) * (2 : ℝ) ^ (-k₂)) := by
  classical
  set Q : ℝ := (Fintype.card (BinField k) : ℝ)
  have hQ_pos : 0 < Q := Nat.cast_pos.mpr Fintype.card_pos
  let ip (x y : Fin m → BinField k) : BinField k := ∑ i : Fin m, x i * y i
  let condP (x : Fin m → BinField k) (z : BinField k) : ℝ :=
    ∑ y : Fin m → BinField k, if ip x y = z then ν.prob y else 0
  have hcond_sum : ∀ x, ∑ z : BinField k, condP x z = 1 := by
    intro x
    dsimp only [condP]
    rw [Finset.sum_comm]
    have h1 : ∀ y, ∑ z : BinField k, (if ip x y = z then ν.prob y else 0) = ν.prob y := by
      intro y; simp
    simp_rw [h1]; exact ν.sum_eq_one
  have hmap_prob : ∀ x z,
      ((μ.prod ν).map (fun p => (p.1, ip p.1 p.2))).prob (x, z) = μ.prob x * condP x z := by
    intro x z
    simp only [FinDist.map, FinDist.prod, condP, Finset.mul_sum]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases h : ip x y = z <;> simp [h]
    · intro x' _ hx'
      refine Finset.sum_eq_zero (fun y _ => ?_)
      have : (x', ip x' y) ≠ (x, z) := fun h => hx' (congrArg Prod.fst h)
      simp [this]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hl2 : ∑ x : Fin m → BinField k, μ.prob x * ∑ z : BinField k, (condP x z - 1 / Q) ^ 2 ≤
      Q ^ m * (2 : ℝ) ^ (-k₁) * (2 : ℝ) ^ (-k₂) := by
    have hrew : ∀ x, ∑ z : BinField k, (condP x z - 1 / Q) ^ 2 =
        (1 / Q) * ∑ a ∈ Finset.univ.filter (fun a : BinField k => a ≠ 0),
          (∑ y : Fin m → BinField k, ν.prob y * bfChar k (a * ip x y)) ^ 2 := by
      intro x
      rw [bf_parseval k (condP x) (hcond_sum x)]
      congr 1
      refine Finset.sum_congr rfl (fun a _ => ?_)
      congr 1
      dsimp only [condP]
      have h1 : ∑ z : BinField k, (∑ y : Fin m → BinField k, if ip x y = z then ν.prob y else 0) * bfChar k (a * z) =
          ∑ y : Fin m → BinField k, ∑ z : BinField k, (if ip x y = z then ν.prob y * bfChar k (a * z) else 0) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => by split_ifs <;> ring))
      rw [h1]
      refine Finset.sum_congr rfl (fun y _ => by simp)
    simp_rw [hrew]
    calc
      ∑ x : Fin m → BinField k, μ.prob x *
          ((1 / Q) * ∑ a ∈ Finset.univ.filter (fun a : BinField k => a ≠ 0),
            (∑ y : Fin m → BinField k, ν.prob y * bfChar k (a * ip x y)) ^ 2)
        ≤ ∑ x : Fin m → BinField k, (2 : ℝ) ^ (-k₁) *
          ((1 / Q) * ∑ a ∈ Finset.univ.filter (fun a : BinField k => a ≠ 0),
            (∑ y : Fin m → BinField k, ν.prob y * bfChar k (a * ip x y)) ^ 2) := by
          refine Finset.sum_le_sum (fun x _ => ?_)
          exact mul_le_mul_of_nonneg_right (hμ x)
            (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
      _ = (2 : ℝ) ^ (-k₁) * (1 / Q) *
          ∑ a ∈ Finset.univ.filter (fun a : BinField k => a ≠ 0),
            ∑ x : Fin m → BinField k, (∑ y : Fin m → BinField k, ν.prob y * bfChar k (a * ip x y)) ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm, mul_assoc]
      _ ≤ (2 : ℝ) ^ (-k₁) * (1 / Q) *
          ∑ a ∈ Finset.univ.filter (fun a : BinField k => a ≠ 0), (Q ^ m * (2 : ℝ) ^ (-k₂)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a ha => ?_)) (by positivity)
          have ha_ne : a ≠ 0 := (Finset.mem_filter.mp ha).2
          have hexp : ∑ x : Fin m → BinField k, (∑ y : Fin m → BinField k, ν.prob y * bfChar k (a * ip x y)) ^ 2 =
              ∑ y : Fin m → BinField k, ∑ y' : Fin m → BinField k,
                ν.prob y * ν.prob y' * ∑ x : Fin m → BinField k, bfChar k (∑ i : Fin m, x i * (a * (y i + y' i))) := by
            have hsq : ∀ x, (∑ y : Fin m → BinField k, ν.prob y * bfChar k (a * ip x y)) ^ 2 =
                ∑ y : Fin m → BinField k, ∑ y' : Fin m → BinField k,
                  ν.prob y * ν.prob y' * bfChar k (∑ i : Fin m, x i * (a * (y i + y' i))) := by
              intro x
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun y _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun y' _ => ?_)
              have hip : a * ip x y + a * ip x y' = ∑ i : Fin m, x i * (a * (y i + y' i)) := by
                dsimp only [ip]
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl (fun i _ => by ring)
              rw [← hip, bfChar_add]; ring
            simp_rw [hsq]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun y' _ => ?_)
            rw [← Finset.mul_sum]
          rw [hexp]
          simp_rw [bfChar_sum_vec]
          have hcollapse : ∀ y : Fin m → BinField k,
              ∑ y' : Fin m → BinField k,
                ν.prob y * ν.prob y' * (if (fun i => a * (y i + y' i)) = 0 then ((Fintype.card (BinField k)) ^ m : ℝ) else 0) =
              ν.prob y * ν.prob y * Q ^ m := by
            intro y
            have hchar2 : ∀ y' : Fin m → BinField k, (fun i => a * (y i + y' i)) = 0 ↔ y' = y := by
              intro y'
              constructor
              · intro h
                funext i
                have hi := mul_eq_zero.mp (congrFun h i)
                have hsum0 : y i + y' i = 0 := hi.resolve_left ha_ne
                have hyy : y i + y i = 0 := binField_add_self k (y i)
                calc y' i = 0 + y' i := (zero_add _).symm
                  _ = (y i + y i) + y' i := by rw [hyy]
                  _ = y i + (y i + y' i) := add_assoc _ _ _
                  _ = y i + 0 := by rw [hsum0]
                  _ = y i := add_zero _
              · intro h; subst h; funext i; simp [binField_add_self]
            rw [Finset.sum_eq_single y]
            · simp only [(hchar2 y).mpr rfl, ↓reduceIte]; rfl
            · intro y' _ hy'
              have hne : (fun i => a * (y i + y' i)) ≠ 0 := fun h => hy' ((hchar2 y').mp h)
              simp only [hne, ↓reduceIte, mul_zero]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          simp_rw [hcollapse]
          rw [← Finset.sum_mul]
          have hsq_le : ∑ y : Fin m → BinField k, ν.prob y * ν.prob y ≤ (2 : ℝ) ^ (-k₂) := by
            calc ∑ y, ν.prob y * ν.prob y
                ≤ ∑ y, ν.prob y * (2 : ℝ) ^ (-k₂) :=
                  Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hν y) (ν.nonneg y))
              _ = (∑ y, ν.prob y) * (2 : ℝ) ^ (-k₂) := (Finset.sum_mul _ _ _).symm
              _ = (2 : ℝ) ^ (-k₂) := by rw [ν.sum_eq_one, one_mul]
          have := mul_le_mul_of_nonneg_right hsq_le (show 0 ≤ Q ^ m by positivity)
          linarith
      _ ≤ Q ^ m * (2 : ℝ) ^ (-k₁) * (2 : ℝ) ^ (-k₂) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : ((Finset.univ.filter (fun a : BinField k => a ≠ 0)).card : ℝ) ≤ Q := by
            exact Nat.cast_le.mpr (Finset.card_le_univ _)
          have h1 : (2 : ℝ) ^ (-k₁) * (1 / Q) *
              (((Finset.univ.filter (fun a : BinField k => a ≠ 0)).card : ℝ) * (Q ^ m * (2 : ℝ) ^ (-k₂))) ≤
              (2 : ℝ) ^ (-k₁) * (1 / Q) * (Q * (Q ^ m * (2 : ℝ) ^ (-k₂))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (show 0 ≤ Q ^ m * (2 : ℝ) ^ (-k₂) by positivity))
              (show 0 ≤ (2 : ℝ) ^ (-k₁) * (1 / Q) by positivity)
          have h2 : (2 : ℝ) ^ (-k₁) * (1 / Q) * (Q * (Q ^ m * (2 : ℝ) ^ (-k₂))) =
              Q ^ m * (2 : ℝ) ^ (-k₁) * (2 : ℝ) ^ (-k₂) := by
            field_simp [hQ_pos.ne']
          linarith
  unfold FinDist.tvd
  rw [Fintype.sum_prod_type]
  have hsum_eq : ∑ x : Fin m → BinField k, ∑ z : BinField k,
      |((μ.prod ν).map (fun p => (p.1, ip p.1 p.2))).prob (x, z) -
       (μ.prod FinDist.univUniform).prob (x, z)| =
      ∑ x : Fin m → BinField k, ∑ z : BinField k,
        Real.sqrt (μ.prob x) * (Real.sqrt (μ.prob x) * |condP x z - 1 / Q|) := by
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun z _ => ?_))
    rw [hmap_prob]
    change |μ.prob x * condP x z - μ.prob x * (1 / Q)| = _
    rw [← mul_sub, abs_mul, abs_of_nonneg (μ.nonneg x), ← mul_assoc, Real.mul_self_sqrt (μ.nonneg x)]
  rw [hsum_eq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ((Fin m → BinField k) × BinField k))
    (fun p => Real.sqrt (μ.prob p.1))
    (fun p => Real.sqrt (μ.prob p.1) * |condP p.1 p.2 - 1 / Q|)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at hcs
  have hA : ∑ x : Fin m → BinField k, ∑ _z : BinField k, (Real.sqrt (μ.prob x)) ^ 2 = Q := by
    have h1 : ∀ x, ∑ _z : BinField k, (Real.sqrt (μ.prob x)) ^ 2 = Q * μ.prob x := by
      intro x
      rw [Real.sq_sqrt (μ.nonneg x), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [h1, ← Finset.mul_sum, μ.sum_eq_one, mul_one]
  have hB : ∑ x : Fin m → BinField k, ∑ z : BinField k,
      (Real.sqrt (μ.prob x) * |condP x z - 1 / Q|) ^ 2 =
      ∑ x : Fin m → BinField k, μ.prob x * ∑ z : BinField k, (condP x z - 1 / Q) ^ 2 := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [mul_pow, Real.sq_sqrt (μ.nonneg x), sq_abs]
  rw [hA, hB] at hcs
  have hsq_bound :
      (∑ x : Fin m → BinField k, ∑ z : BinField k,
        Real.sqrt (μ.prob x) * (Real.sqrt (μ.prob x) * |condP x z - 1 / Q|)) ^ 2 ≤
      Q ^ (m + 1) * (2 : ℝ) ^ (-k₁) * (2 : ℝ) ^ (-k₂) := by
    calc _ ≤ Q * (∑ x, μ.prob x * ∑ z, (condP x z - 1 / Q) ^ 2) := hcs
      _ ≤ Q * (Q ^ m * (2 : ℝ) ^ (-k₁) * (2 : ℝ) ^ (-k₂)) :=
          mul_le_mul_of_nonneg_left hl2 hQ_pos.le
      _ = Q ^ (m + 1) * (2 : ℝ) ^ (-k₁) * (2 : ℝ) ^ (-k₂) := by rw [pow_succ']; ring
  have hroot := Real.le_sqrt_of_sq_le hsq_bound
  linarith

theorem binFieldIP_strongExt_right (k m : ℕ)
    (μ ν : FinDist (Fin m → BinField k)) (k₁ k₂ : ℝ)
    (hμ : μ.HasMinEntropy k₁) (hν : ν.HasMinEntropy k₂) :
    FinDist.tvd
      ((μ.prod ν).map (fun p => (p.2, ∑ i : Fin m, p.1 i * p.2 i)))
      (ν.prod FinDist.univUniform) ≤
    (1 / 2 : ℝ) * Real.sqrt
      (((Fintype.card (BinField k) : ℝ) ^ (m + 1)) * (2 : ℝ) ^ (-k₁) * (2 : ℝ) ^ (-k₂)) := by
  classical
  have h := binFieldIP_strongExt_left k m ν μ k₂ k₁ hν hμ
  have hprob : ∀ p,
      ((μ.prod ν).map (fun p => (p.2, ∑ i : Fin m, p.1 i * p.2 i))).prob p =
      ((ν.prod μ).map (fun p => (p.1, ∑ i : Fin m, p.1 i * p.2 i))).prob p := by
    rintro ⟨y, z⟩
    simp only [FinDist.map, FinDist.prod]
    rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y' _ => Finset.sum_congr rfl (fun x' _ => ?_))
    have hcomm : (∑ i : Fin m, x' i * y' i) = ∑ i : Fin m, y' i * x' i :=
      Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    rw [hcomm, mul_comm]
  have heq : ((μ.prod ν).map (fun p => (p.2, ∑ i : Fin m, p.1 i * p.2 i))) =
      ((ν.prod μ).map (fun p => (p.1, ∑ i : Fin m, p.1 i * p.2 i))) := by
    cases h1 : ((μ.prod ν).map (fun p => (p.2, ∑ i : Fin m, p.1 i * p.2 i)))
    cases h2 : ((ν.prod μ).map (fun p => (p.1, ∑ i : Fin m, p.1 i * p.2 i)))
    congr 1
    funext p
    have := hprob p
    rwa [h1, h2] at this
  rw [heq]
  have hmul : ((Fintype.card (BinField k) : ℝ) ^ (m + 1)) * (2 : ℝ) ^ (-k₂) * (2 : ℝ) ^ (-k₁) =
      ((Fintype.card (BinField k) : ℝ) ^ (m + 1)) * (2 : ℝ) ^ (-k₁) * (2 : ℝ) ^ (-k₂) := by ring
  rwa [hmul] at h

end LeafA
end

-- ===== LeafA_Math.lean =====
section


open scoped BigOperators
open Finset Filter Erdos78CZ16

namespace LeafA

def nmK1 (c_a n : ℕ) : ℕ := Nat.log 3 (n / (4000 * c_a))

def nmK2 (c_m n : ℕ) : ℕ := Nat.log 3 (((n / 10) / c_m) / 6)

def nmExtFn (c_a c_m : ℕ) (acb : ℕ × ℕ × ℕ × ℕ → ℕ) (p : ℕ × ℕ × ℕ) : ℕ :=
  let n := p.1.size - 1
  if n < 4000 * c_a ∨ (n / 10) / c_m < 6 then 0
  else
    let x := p.2.1
    let y := p.2.2
    let k₁ := nmK1 c_a n
    let L₁ := bfWidth k₁
    let d_code := n / L₁
    let x₁ := x % 2 ^ (4 * L₁)
    let x₂ := x / 2 ^ (4 * L₁)
    let y₁ := y % 2 ^ (4 * L₁)
    let y₂ := y / 2 ^ (4 * L₁)
    let z := gf2IP4 k₁ x₁ y₁
    let x2_h := gf2PolyEval k₁ d_code x₂ z
    let y2_h := gf2PolyEval k₁ d_code y₂ z
    let advice := x₁ + 2 ^ (4 * L₁) * (y₁ + 2 ^ (4 * L₁) * (x2_h + 2 ^ L₁ * y2_h))
    let d := n / 10
    let x₃ := (x / 2 ^ (4 * L₁)) % 2 ^ d
    let y₃ := (y / 2 ^ (4 * L₁)) % 2 ^ d
    let y₄ := (y / 2 ^ (4 * L₁ + d)) % 2 ^ (4 * d)
    let v := acb (2 ^ d, x₃, y₃, advice)
    let k₂ := nmK2 c_m n
    let L₂ := bfWidth k₂
    let d_y4 := (4 * d) / L₂
    let r_s := v % 2 ^ L₂
    let a_s := (v / 2 ^ L₂) % 2 ^ L₂
    let b_s := (v / 2 ^ (2 * L₂)) % 2 ^ L₂
    let m_out := n / (400 * c_m)
    gf2TruncExt k₂ d_y4 m_out r_s a_s b_s y₄

lemma size_two_pow_sub_one (n : ℕ) : (2 ^ n).size - 1 = n := by
  have h1 : (2 ^ n).size ≤ n + 1 :=
    Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n))
  have h2 : n < (2 ^ n).size := Nat.lt_size.mpr le_rfl
  omega

lemma nmExtFn_lt (c_a c_m : ℕ) (acb : ℕ × ℕ × ℕ × ℕ → ℕ) (n x y : ℕ) :
    nmExtFn c_a c_m acb (2 ^ n, x, y) < 2 ^ (n / (400 * c_m)) := by
  unfold nmExtFn
  dsimp only
  rw [size_two_pow_sub_one]
  split_ifs
  · positivity
  · exact gf2TruncExt_lt _ _ _ _ _ _ _

lemma small_cell_sum_le (S : Finset ℕ) (h : ℕ → ℕ) (M T : ℕ) :
    ∑ u ∈ (Finset.range M).filter (fun u => (S.filter fun x => h x = u).card < T),
      (S.filter fun x => h x = u).card ≤ M * T := by
  calc
    ∑ u ∈ (Finset.range M).filter (fun u => (S.filter fun x => h x = u).card < T),
        (S.filter fun x => h x = u).card
      ≤ ∑ _u ∈ (Finset.range M).filter (fun u => (S.filter fun x => h x = u).card < T), T :=
        Finset.sum_le_sum (fun u hu => le_of_lt (Finset.mem_filter.mp hu).2)
    _ = ((Finset.range M).filter (fun u => (S.filter fun x => h x = u).card < T)).card * T := by
        simp
    _ ≤ (Finset.range M).card * T :=
        Nat.mul_le_mul_right T (Finset.card_filter_le _ _)
    _ = M * T := by simp

lemma small_cell_sum_le_real (S : Finset ℕ) (h : ℕ → ℕ) (M : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    ∑ u ∈ (Finset.range M).filter (fun u => ((S.filter fun x => h x = u).card : ℝ) < T),
      ((S.filter fun x => h x = u).card : ℝ) ≤ (M : ℝ) * T := by
  calc
    ∑ u ∈ (Finset.range M).filter (fun u => ((S.filter fun x => h x = u).card : ℝ) < T),
        ((S.filter fun x => h x = u).card : ℝ)
      ≤ ∑ _u ∈ (Finset.range M).filter (fun u => ((S.filter fun x => h x = u).card : ℝ) < T), T :=
        Finset.sum_le_sum (fun u hu => le_of_lt (Finset.mem_filter.mp hu).2)
    _ = (((Finset.range M).filter (fun u => ((S.filter fun x => h x = u).card : ℝ) < T)).card : ℝ) * T := by
        simp
    _ ≤ ((Finset.range M).card : ℝ) * T :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _)) hT
    _ = (M : ℝ) * T := by simp

lemma slice_fiber_card_le (S : Finset ℕ) (n shift width u : ℕ)
    (hS : ∀ x ∈ S, x < 2 ^ n) (hsw : shift + width ≤ n) :
    (S.filter fun x => (x / 2 ^ shift) % 2 ^ width = u).card ≤ 2 ^ (n - width) := by
  let enc (x : ℕ) : ℕ := x % 2 ^ shift + 2 ^ shift * (x / 2 ^ (shift + width))
  have hinj : Set.InjOn enc (S.filter fun x => (x / 2 ^ shift) % 2 ^ width = u) := by
    intro x hx y hy hxy
    have hux := (Finset.mem_filter.mp hx).2
    have huy := (Finset.mem_filter.mp hy).2
    have hmod_x : x % 2 ^ shift < 2 ^ shift := Nat.mod_lt _ (by positivity)
    have hmod_y : y % 2 ^ shift < 2 ^ shift := Nat.mod_lt _ (by positivity)
    have hlo : x % 2 ^ shift = y % 2 ^ shift := by
      have h1 := congrArg (· % 2 ^ shift) hxy
      dsimp only [enc] at h1
      rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hmod_x, Nat.mod_eq_of_lt hmod_y] at h1
    have hhi : x / 2 ^ (shift + width) = y / 2 ^ (shift + width) := by
      have h1 := congrArg (· / 2 ^ shift) hxy
      dsimp only [enc] at h1
      rwa [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt hmod_x, Nat.div_eq_of_lt hmod_y, zero_add, zero_add] at h1
    have hdiv_eq : x / 2 ^ shift = y / 2 ^ shift := by
      have hx2 : x / 2 ^ shift = (x / 2 ^ shift) % 2 ^ width + 2 ^ width * ((x / 2 ^ shift) / 2 ^ width) := by
        rw [Nat.mod_add_div]
      have hy2 : y / 2 ^ shift = (y / 2 ^ shift) % 2 ^ width + 2 ^ width * ((y / 2 ^ shift) / 2 ^ width) := by
        rw [Nat.mod_add_div]
      have hx3 : (x / 2 ^ shift) / 2 ^ width = x / 2 ^ (shift + width) := by
        rw [Nat.div_div_eq_div_mul, ← pow_add]
      have hy3 : (y / 2 ^ shift) / 2 ^ width = y / 2 ^ (shift + width) := by
        rw [Nat.div_div_eq_div_mul, ← pow_add]
      rw [hx2, hy2, hux, huy, hx3, hy3, hhi]
    have hx_rec : x = x % 2 ^ shift + 2 ^ shift * (x / 2 ^ shift) := (Nat.mod_add_div x (2 ^ shift)).symm
    have hy_rec : y = y % 2 ^ shift + 2 ^ shift * (y / 2 ^ shift) := (Nat.mod_add_div y (2 ^ shift)).symm
    rw [hx_rec, hy_rec, hlo, hdiv_eq]
  have himg : (S.filter fun x => (x / 2 ^ shift) % 2 ^ width = u).image enc ⊆
      Finset.range (2 ^ (n - width)) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_range]
    have hx_lt : x < 2 ^ n := hS x (Finset.mem_filter.mp hx).1
    have hlo : x % 2 ^ shift < 2 ^ shift := Nat.mod_lt _ (by positivity)
    have hhi : x / 2 ^ (shift + width) < 2 ^ (n - (shift + width)) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      have : n - (shift + width) + (shift + width) = n := by omega
      rwa [this]
    have h1 : enc x < 2 ^ shift * 2 ^ (n - (shift + width)) := by
      dsimp only [enc]
      have hhi1 : x / 2 ^ (shift + width) + 1 ≤ 2 ^ (n - (shift + width)) := hhi
      have hmul : 2 ^ shift * (x / 2 ^ (shift + width) + 1) ≤ 2 ^ shift * 2 ^ (n - (shift + width)) :=
        Nat.mul_le_mul_left _ hhi1
      rw [mul_add, mul_one] at hmul
      omega
    have hexp : shift + (n - (shift + width)) = n - width := by omega
    rw [← pow_add, hexp] at h1
    exact h1
  calc
    (S.filter fun x => (x / 2 ^ shift) % 2 ^ width = u).card
      = ((S.filter fun x => (x / 2 ^ shift) % 2 ^ width = u).image enc).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (2 ^ (n - width))).card := Finset.card_le_card himg
    _ = 2 ^ (n - width) := Finset.card_range _

lemma chunk_vec_inj {n L x y : ℕ} (hL : 0 < L) (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (heq : ∀ i : Fin (n / L + 1), (x / 2 ^ (i.val * L)) % 2 ^ L = (y / 2 ^ (i.val * L)) % 2 ^ L) :
    x = y := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < n
  · have hi_lt : j / L < n / L + 1 := by
      have : j / L ≤ n / L := Nat.div_le_div_right (le_of_lt hj)
      omega
    have hr_lt : j % L < L := Nat.mod_lt j hL
    have hchunk := heq ⟨j / L, hi_lt⟩
    have htb := congrArg (fun t => t.testBit (j % L)) hchunk
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, decide_eq_true hr_lt,
      Bool.true_and, Bool.true_and] at htb
    have hdiv_tb : ∀ m, (m / 2 ^ (j / L * L)).testBit (j % L) = m.testBit j := by
      intro m
      rw [Nat.testBit_div_two_pow]
      congr 1
      have := Nat.div_add_mod j L
      rw [mul_comm] at this
      omega
    rwa [hdiv_tb x, hdiv_tb y] at htb
  · push Not at hj
    have h1 : x.testBit j = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hj))
    have h2 : y.testBit j = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hj))
    rw [h1, h2]

noncomputable def nmErrSum (A B : Finset ℕ) (W W' : ℕ → ℕ → ℕ) (m : ℕ) : ℝ :=
  ∑ x ∈ A, ∑ w' ∈ Finset.range (2 ^ m), ∑ w ∈ Finset.range (2 ^ m),
    |((2 ^ m : ℝ) * ((B.filter fun y => W x y = w ∧ W' x y = w').card : ℝ)) -
      ((B.filter fun y => W' x y = w').card : ℝ)|

def nmErrSumNat (A B : Finset ℕ) (W W' : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ x ∈ A, ∑ w' ∈ Finset.range (2 ^ m), ∑ w ∈ Finset.range (2 ^ m),
    Int.natAbs
      (((2 ^ m : ℤ) * ((B.filter fun y => W x y = w ∧ W' x y = w').card : ℤ)) -
       ((B.filter fun y => W' x y = w').card : ℤ))

lemma nmErrSumNat_cast (A B : Finset ℕ) (W W' : ℕ → ℕ → ℕ) (m : ℕ) :
    (nmErrSumNat A B W W' m : ℝ) = nmErrSum A B W W' m := by
  unfold nmErrSumNat nmErrSum
  push_cast
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun w' _ => Finset.sum_congr rfl (fun w _ => ?_)))
  have hcast (z : ℤ) : ((Int.natAbs z : ℕ) : ℝ) = |(z : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [hcast]
  push_cast
  rfl

lemma nmErrSum_le_trivial (A B : Finset ℕ) (W W' : ℕ → ℕ → ℕ) (m : ℕ)
    (hW : ∀ x ∈ A, ∀ y ∈ B, W x y < 2 ^ m) (hW' : ∀ x ∈ A, ∀ y ∈ B, W' x y < 2 ^ m) :
    nmErrSum A B W W' m ≤ 2 * (A.card : ℝ) * (B.card : ℝ) * (2 ^ m : ℝ) := by
  unfold nmErrSum
  have hterm : ∀ x ∈ A,
      ∑ w' ∈ Finset.range (2 ^ m), ∑ w ∈ Finset.range (2 ^ m),
        |((2 ^ m : ℝ) * ((B.filter fun y => W x y = w ∧ W' x y = w').card : ℝ)) -
          ((B.filter fun y => W' x y = w').card : ℝ)| ≤ 2 * (B.card : ℝ) * (2 ^ m : ℝ) := by
    intro x hx
    have hinner : ∀ w' ∈ Finset.range (2 ^ m),
        ∑ w ∈ Finset.range (2 ^ m),
          |((2 ^ m : ℝ) * ((B.filter fun y => W x y = w ∧ W' x y = w').card : ℝ)) -
            ((B.filter fun y => W' x y = w').card : ℝ)| ≤
        2 * (2 ^ m : ℝ) * ((B.filter fun y => W' x y = w').card : ℝ) := by
      intro w' _
      calc
        ∑ w ∈ Finset.range (2 ^ m),
            |((2 ^ m : ℝ) * ((B.filter fun y => W x y = w ∧ W' x y = w').card : ℝ)) -
              ((B.filter fun y => W' x y = w').card : ℝ)|
          ≤ ∑ w ∈ Finset.range (2 ^ m),
              (((2 ^ m : ℝ) * ((B.filter fun y => W x y = w ∧ W' x y = w').card : ℝ)) +
               ((B.filter fun y => W' x y = w').card : ℝ)) := by
            refine Finset.sum_le_sum (fun w _ => ?_)
            have ha : 0 ≤ (2 ^ m : ℝ) * ((B.filter fun y => W x y = w ∧ W' x y = w').card : ℝ) := by positivity
            have hb : 0 ≤ ((B.filter fun y => W' x y = w').card : ℝ) := by positivity
            exact (abs_sub _ _).trans (by rw [abs_of_nonneg ha, abs_of_nonneg hb])
        _ = (2 ^ m : ℝ) * (∑ w ∈ Finset.range (2 ^ m), ((B.filter fun y => W x y = w ∧ W' x y = w').card : ℝ)) +
            (2 ^ m : ℝ) * ((B.filter fun y => W' x y = w').card : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast; rfl
        _ = 2 * (2 ^ m : ℝ) * ((B.filter fun y => W' x y = w').card : ℝ) := by
            have hpart : ∑ w ∈ Finset.range (2 ^ m), (B.filter fun y => W x y = w ∧ W' x y = w').card =
                (B.filter fun y => W' x y = w').card := by
              have hrew : ∀ w, (B.filter fun y => W x y = w ∧ W' x y = w') =
                  (B.filter fun y => W' x y = w').filter (fun y => W x y = w) := by
                intro w; ext y; simp only [Finset.mem_filter]; tauto
              simp_rw [hrew]
              rw [← Finset.card_biUnion]
              · congr 1; ext y; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
                exact ⟨fun ⟨_, _, hy, _⟩ => hy, fun hy => ⟨W x y, hW x hx y hy.1, hy, rfl⟩⟩
              · intro w₁ _ w₂ _ hne
                dsimp only [Function.onFun]
                rw [Finset.disjoint_left]; intro y hy₁ hy₂
                exact hne ((Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2)
            have hpartR : ∑ w ∈ Finset.range (2 ^ m), ((B.filter fun y => W x y = w ∧ W' x y = w').card : ℝ) =
                ((B.filter fun y => W' x y = w').card : ℝ) := by
              exact_mod_cast hpart
            rw [hpartR]; ring
    calc
      ∑ w' ∈ Finset.range (2 ^ m), ∑ w ∈ Finset.range (2 ^ m), _
        ≤ ∑ w' ∈ Finset.range (2 ^ m), 2 * (2 ^ m : ℝ) * ((B.filter fun y => W' x y = w').card : ℝ) :=
          Finset.sum_le_sum hinner
      _ = 2 * (2 ^ m : ℝ) * ∑ w' ∈ Finset.range (2 ^ m), ((B.filter fun y => W' x y = w').card : ℝ) := by
          rw [← Finset.mul_sum]
      _ = 2 * (B.card : ℝ) * (2 ^ m : ℝ) := by
          have hpart : ∑ w' ∈ Finset.range (2 ^ m), (B.filter fun y => W' x y = w').card = B.card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext y; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
              exact ⟨fun ⟨_, _, hy, _⟩ => hy, fun hy => ⟨W' x y, hW' x hx y hy, hy, rfl⟩⟩
            · intro w₁ _ w₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]; intro y hy₁ hy₂
              exact hne ((Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2)
          have hpartR : ∑ w' ∈ Finset.range (2 ^ m), ((B.filter fun y => W' x y = w').card : ℝ) = (B.card : ℝ) := by
            exact_mod_cast hpart
          rw [hpartR]; ring
  calc
    ∑ x ∈ A, _ ≤ ∑ _x ∈ A, 2 * (B.card : ℝ) * (2 ^ m : ℝ) := Finset.sum_le_sum hterm
    _ = 2 * (A.card : ℝ) * (B.card : ℝ) * (2 ^ m : ℝ) := by simp; ring

lemma nmErrSum_partition_left (A B : Finset ℕ) (W W' : ℕ → ℕ → ℕ) (m : ℕ)
    (p : ℕ → ℕ) (M : ℕ) (hp : ∀ x ∈ A, p x < M) :
    nmErrSum A B W W' m = ∑ i ∈ Finset.range M, nmErrSum (A.filter fun x => p x = i) B W W' m := by
  unfold nmErrSum
  have hU : A = (Finset.range M).biUnion (fun i => A.filter fun x => p x = i) := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨fun hx => ⟨p x, hp x hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
  conv_lhs => rw [hU]
  rw [Finset.sum_biUnion]
  intro i _ j _ hij
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]; intro x hx₁ hx₂
  exact hij ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)

lemma nmErrSum_partition_right (A B : Finset ℕ) (W W' : ℕ → ℕ → ℕ) (m : ℕ)
    (q : ℕ → ℕ) (M : ℕ) (hq : ∀ y ∈ B, q y < M) :
    nmErrSum A B W W' m ≤ ∑ j ∈ Finset.range M, nmErrSum A (B.filter fun y => q y = j) W W' m := by
  unfold nmErrSum
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun x _ => ?_)
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun w' _ => ?_)
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun w _ => ?_)
  have hpart (P : ℕ → Prop) [DecidablePred P] :
      ((B.filter P).card : ℝ) = ∑ j ∈ Finset.range M, (((B.filter fun y => q y = j).filter P).card : ℝ) := by
    have hnat : (B.filter P).card = ∑ j ∈ Finset.range M, ((B.filter fun y => q y = j).filter P).card := by
      have hU : B.filter P = (Finset.range M).biUnion (fun j => (B.filter fun y => q y = j).filter P) := by
        ext y; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        exact ⟨fun ⟨hy, hP⟩ => ⟨q y, hq y hy, ⟨hy, rfl⟩, hP⟩, fun ⟨_, _, ⟨hy, _⟩, hP⟩ => ⟨hy, hP⟩⟩
      conv_lhs => rw [hU]
      rw [Finset.card_biUnion]
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro y hy₁ hy₂
      exact hij ((Finset.mem_filter.mp (Finset.mem_filter.mp hy₁).1).2.symm.trans
        (Finset.mem_filter.mp (Finset.mem_filter.mp hy₂).1).2)
    exact_mod_cast hnat
  rw [hpart (fun y => W x y = w ∧ W' x y = w'), hpart (fun y => W' x y = w'),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

lemma advice_collision_left {n k₁ : ℕ} (h4L : 4 * bfWidth k₁ ≤ n)
    (A B : Finset ℕ) (hA : ∀ a ∈ A, a < 2 ^ n) (hB : ∀ b ∈ B, b < 2 ^ n)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (f g : ℕ → ℕ) (hf_lt : ∀ x < 2 ^ n, f x < 2 ^ n) (hf_ne : ∀ x < 2 ^ n, f x ≠ x) :
    let L₁ := bfWidth k₁
    let d_code := n / L₁
    let adv (x y : ℕ) : ℕ :=
      let x₁ := x % 2 ^ (4 * L₁)
      let x₂ := x / 2 ^ (4 * L₁)
      let y₁ := y % 2 ^ (4 * L₁)
      let y₂ := y / 2 ^ (4 * L₁)
      let z := gf2IP4 k₁ x₁ y₁
      x₁ + 2 ^ (4 * L₁) * (y₁ + 2 ^ (4 * L₁) * (gf2PolyEval k₁ d_code x₂ z + 2 ^ L₁ * gf2PolyEval k₁ d_code y₂ z))
    (((A ×ˢ B).filter fun p => adv p.1 p.2 = adv (f p.1) (g p.2)).card : ℝ) ≤
      (A.card : ℝ) * (B.card : ℝ) *
        (((d_code : ℝ) / (2 ^ L₁ : ℝ)) +
          Real.sqrt (((2 ^ L₁ : ℝ) ^ 5) *
            ((2 ^ (n - 4 * L₁) : ℝ) / (A.card : ℝ)) *
            ((2 ^ (n - 4 * L₁) : ℝ) / (B.card : ℝ)))) := by
  classical
  set L₁ := bfWidth k₁
  set d_code := n / L₁
  have hL₁_pos : 0 < L₁ := bfWidth_pos k₁
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hAne)
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hBne)
  let toVec (u : ℕ) : Fin 4 → BinField k₁ :=
    fun i => binFieldOfNat k₁ (((u % 2 ^ (4 * L₁)) / 2 ^ (i.val * L₁)) % 2 ^ L₁)
  let A_fin : Finset (Fin (2 ^ n)) := A.attach.image (fun x => ⟨x.1, hA x.1 x.2⟩)
  let B_fin : Finset (Fin (2 ^ n)) := B.attach.image (fun y => ⟨y.1, hB y.1 y.2⟩)
  have hA_fin_card : A_fin.card = A.card := by
    rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)), Finset.card_attach]
  have hB_fin_card : B_fin.card = B.card := by
    rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)), Finset.card_attach]
  have hA_fin_ne : A_fin.Nonempty := Finset.card_pos.mp (hA_fin_card.symm ▸ Finset.card_pos.mpr hAne)
  have hB_fin_ne : B_fin.Nonempty := Finset.card_pos.mp (hB_fin_card.symm ▸ Finset.card_pos.mpr hBne)
  let μ : FinDist (Fin 4 → BinField k₁) := (FinDist.uniform A_fin hA_fin_ne).map (fun x => toVec x.val)
  let ν : FinDist (Fin 4 → BinField k₁) := (FinDist.uniform B_fin hB_fin_ne).map (fun y => toVec y.val)
  have htoVec_eq : ∀ u v, toVec u = toVec v ↔ u % 2 ^ (4 * L₁) = v % 2 ^ (4 * L₁) := by
    intro u v
    constructor
    · intro h
      have hchunks : ∀ i : Fin (4 * L₁ / L₁ + 1),
          ((u % 2 ^ (4 * L₁)) / 2 ^ (i.val * L₁)) % 2 ^ L₁ =
          ((v % 2 ^ (4 * L₁)) / 2 ^ (i.val * L₁)) % 2 ^ L₁ := by
        intro i
        have h4 : 4 * L₁ / L₁ = 4 := Nat.mul_div_cancel 4 hL₁_pos
        by_cases hi4 : i.val < 4
        · have hi := congrFun h ⟨i.val, hi4⟩
          have hn := congrArg (natOfBinField k₁) hi
          dsimp only [toVec] at hn
          rw [natOfBinField_binFieldOfNat, natOfBinField_binFieldOfNat,
            Nat.mod_mod, Nat.mod_mod] at hn
          exact hn
        · have hi_eq : i.val = 4 := by omega
          rw [hi_eq]
          rw [Nat.div_eq_of_lt (Nat.mod_lt u (by positivity)),
              Nat.div_eq_of_lt (Nat.mod_lt v (by positivity))]
      exact chunk_vec_inj hL₁_pos (Nat.mod_lt u (by positivity)) (Nat.mod_lt v (by positivity)) hchunks
    · intro h; funext i; dsimp only [toVec]; rw [h]
  let k_A : ℝ := -Real.logb 2 ((2 ^ (n - 4 * L₁) : ℝ) / (A.card : ℝ))
  let k_B : ℝ := -Real.logb 2 ((2 ^ (n - 4 * L₁) : ℝ) / (B.card : ℝ))
  have h2kA : (2 : ℝ) ^ (-k_A) = (2 ^ (n - 4 * L₁) : ℝ) / (A.card : ℝ) := by
    dsimp only [k_A]; rw [neg_neg, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  have h2kB : (2 : ℝ) ^ (-k_B) = (2 ^ (n - 4 * L₁) : ℝ) / (B.card : ℝ) := by
    dsimp only [k_B]; rw [neg_neg, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  have hμ_ent : μ.HasMinEntropy k_A := by
    intro v
    rw [h2kA]
    dsimp only [μ, FinDist.map, FinDist.uniform]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      hA_fin_card, mul_one_div]
    refine div_le_div_of_nonneg_right ?_ hA_pos.le
    by_cases hne : ((Finset.univ.filter fun a : Fin (2 ^ n) => toVec a.val = v).filter fun a => a ∈ A_fin).Nonempty
    · obtain ⟨a₀, ha₀⟩ := hne
      have hv0 : toVec a₀.val = v := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₀).1).2
      have hcard_le : ((Finset.univ.filter fun a : Fin (2 ^ n) => toVec a.val = v).filter fun a => a ∈ A_fin).card ≤
          (A.filter fun x => (x / 2 ^ 0) % 2 ^ (4 * L₁) = a₀.val % 2 ^ (4 * L₁)).card := by
        refine Finset.card_le_card_of_injOn Fin.val (fun a ha => ?_) (fun a _ b _ h => Fin.ext h)
        have ha1 := Finset.mem_filter.mp ha
        have haA : a.val ∈ A := by
          obtain ⟨x, _, hxv⟩ := Finset.mem_image.mp ha1.2
          have : a.val = x.1 := (congrArg Fin.val hxv).symm
          rw [this]; exact x.2
        have hveq : toVec a.val = toVec a₀.val := (Finset.mem_filter.mp ha1.1).2.trans hv0.symm
        simp only [Finset.mem_coe, Finset.mem_filter]
        exact ⟨haA, by simpa using (htoVec_eq a.val a₀.val).mp hveq⟩
      have hfib := slice_fiber_card_le A n 0 (4 * L₁) (a₀.val % 2 ^ (4 * L₁)) hA (by omega)
      exact_mod_cast hcard_le.trans hfib
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      positivity
  have hν_ent : ν.HasMinEntropy k_B := by
    intro v
    rw [h2kB]
    dsimp only [ν, FinDist.map, FinDist.uniform]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      hB_fin_card, mul_one_div]
    refine div_le_div_of_nonneg_right ?_ hB_pos.le
    by_cases hne : ((Finset.univ.filter fun b : Fin (2 ^ n) => toVec b.val = v).filter fun b => b ∈ B_fin).Nonempty
    · obtain ⟨b₀, hb₀⟩ := hne
      have hv0 : toVec b₀.val = v := (Finset.mem_filter.mp (Finset.mem_filter.mp hb₀).1).2
      have hcard_le : ((Finset.univ.filter fun b : Fin (2 ^ n) => toVec b.val = v).filter fun b => b ∈ B_fin).card ≤
          (B.filter fun y => (y / 2 ^ 0) % 2 ^ (4 * L₁) = b₀.val % 2 ^ (4 * L₁)).card := by
        refine Finset.card_le_card_of_injOn Fin.val (fun b hb => ?_) (fun a _ b _ h => Fin.ext h)
        have hb1 := Finset.mem_filter.mp hb
        have hbB : b.val ∈ B := by
          obtain ⟨y, _, hyv⟩ := Finset.mem_image.mp hb1.2
          have : b.val = y.1 := (congrArg Fin.val hyv).symm
          rw [this]; exact y.2
        have hveq : toVec b.val = toVec b₀.val := (Finset.mem_filter.mp hb1.1).2.trans hv0.symm
        simp only [Finset.mem_coe, Finset.mem_filter]
        exact ⟨hbB, by simpa using (htoVec_eq b.val b₀.val).mp hveq⟩
      have hfib := slice_fiber_card_le B n 0 (4 * L₁) (b₀.val % 2 ^ (4 * L₁)) hB (by omega)
      exact_mod_cast hcard_le.trans hfib
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      positivity
  have hip_tvd := binFieldIP_strongExt_left k₁ 4 μ ν k_A k_B hμ_ent hν_ent
  rw [binField_card k₁, h2kA, h2kB] at hip_tvd
  dsimp only
  let adv (x y : ℕ) : ℕ :=
    let x₁ := x % 2 ^ (4 * L₁)
    let x₂ := x / 2 ^ (4 * L₁)
    let y₁ := y % 2 ^ (4 * L₁)
    let y₂ := y / 2 ^ (4 * L₁)
    let z := gf2IP4 k₁ x₁ y₁
    x₁ + 2 ^ (4 * L₁) * (y₁ + 2 ^ (4 * L₁) * (gf2PolyEval k₁ d_code x₂ z + 2 ^ L₁ * gf2PolyEval k₁ d_code y₂ z))
  have hadv_unpack : ∀ x y, adv x y = adv (f x) (g y) →
      x % 2 ^ (4 * L₁) = f x % 2 ^ (4 * L₁) ∧
      y % 2 ^ (4 * L₁) = g y % 2 ^ (4 * L₁) ∧
      gf2PolyEval k₁ d_code (x / 2 ^ (4 * L₁)) (gf2IP4 k₁ (x % 2 ^ (4 * L₁)) (y % 2 ^ (4 * L₁))) =
      gf2PolyEval k₁ d_code (f x / 2 ^ (4 * L₁)) (gf2IP4 k₁ (x % 2 ^ (4 * L₁)) (y % 2 ^ (4 * L₁))) := by
    intro x y h
    dsimp only [adv] at h
    have hx1 : x % 2 ^ (4 * L₁) = f x % 2 ^ (4 * L₁) := by
      have h1 := congrArg (· % 2 ^ (4 * L₁)) h
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (Nat.mod_lt x (by positivity)),
        Nat.mod_eq_of_lt (Nat.mod_lt (f x) (by positivity))] at h1
      exact h1
    have hrem1 := congrArg (· / 2 ^ (4 * L₁)) h
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (Nat.mod_lt x (by positivity)),
      Nat.div_eq_of_lt (Nat.mod_lt (f x) (by positivity)), zero_add, zero_add] at hrem1
    have hy1 : y % 2 ^ (4 * L₁) = g y % 2 ^ (4 * L₁) := by
      have h1 := congrArg (· % 2 ^ (4 * L₁)) hrem1
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (Nat.mod_lt y (by positivity)),
        Nat.mod_eq_of_lt (Nat.mod_lt (g y) (by positivity))] at h1
      exact h1
    have hrem2 := congrArg (· / 2 ^ (4 * L₁)) hrem1
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (Nat.mod_lt y (by positivity)),
      Nat.div_eq_of_lt (Nat.mod_lt (g y) (by positivity)), zero_add, zero_add] at hrem2
    have hx2h : gf2PolyEval k₁ d_code (x / 2 ^ (4 * L₁)) (gf2IP4 k₁ (x % 2 ^ (4 * L₁)) (y % 2 ^ (4 * L₁))) =
        gf2PolyEval k₁ d_code (f x / 2 ^ (4 * L₁)) (gf2IP4 k₁ (f x % 2 ^ (4 * L₁)) (g y % 2 ^ (4 * L₁))) := by
      have h1 := congrArg (· % 2 ^ L₁) hrem2
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (gf2PolyEval_lt _ _ _ _),
        Nat.mod_eq_of_lt (gf2PolyEval_lt _ _ _ _)] at h1
      exact h1
    rw [← hx1, ← hy1] at hx2h
    exact ⟨hx1, hy1, hx2h⟩
  let toPolyVec (u : ℕ) : Fin (d_code + 1) → BinField k₁ :=
    fun i => binFieldOfNat k₁ ((u / 2 ^ (i.val * L₁)) % 2 ^ L₁)
  let BadZ (x : ℕ) : Finset (BinField k₁) :=
    Finset.univ.filter fun z : BinField k₁ =>
      fieldPolyEval (toPolyVec (x / 2 ^ (4 * L₁))) z = fieldPolyEval (toPolyVec (f x / 2 ^ (4 * L₁))) z
  have hBadZ_card : ∀ x ∈ A, x % 2 ^ (4 * L₁) = f x % 2 ^ (4 * L₁) → (BadZ x).card ≤ d_code := by
    intro x hx hx1
    have hne_div : x / 2 ^ (4 * L₁) ≠ f x / 2 ^ (4 * L₁) := by
      intro heq
      have hx_rec : x = x % 2 ^ (4 * L₁) + 2 ^ (4 * L₁) * (x / 2 ^ (4 * L₁)) := (Nat.mod_add_div _ _).symm
      have hfx_rec : f x = f x % 2 ^ (4 * L₁) + 2 ^ (4 * L₁) * (f x / 2 ^ (4 * L₁)) := (Nat.mod_add_div _ _).symm
      exact hf_ne x (hA x hx) (hfx_rec.trans (by rw [← hx1, ← heq, ← hx_rec]))
    have hne_vec : toPolyVec (x / 2 ^ (4 * L₁)) ≠ toPolyVec (f x / 2 ^ (4 * L₁)) := by
      intro heq
      apply hne_div
      refine chunk_vec_inj hL₁_pos
        ((Nat.div_le_self _ _).trans_lt (hA x hx))
        ((Nat.div_le_self _ _).trans_lt (hf_lt x (hA x hx))) (fun i => ?_)
      have hi := congrArg (natOfBinField k₁) (congrFun heq i)
      dsimp only [toPolyVec] at hi
      rwa [natOfBinField_binFieldOfNat, natOfBinField_binFieldOfNat, Nat.mod_mod, Nat.mod_mod] at hi
    exact fieldPolyEval_collision_card_le _ _ hne_vec
  let ip (u v : Fin 4 → BinField k₁) : BinField k₁ := ∑ i : Fin 4, u i * v i
  let condP (u : Fin 4 → BinField k₁) (z : BinField k₁) : ℝ :=
    ∑ v : Fin 4 → BinField k₁, if ip u v = z then ν.prob v else 0
  have hper_x : ∀ x ∈ A,
      ((B.filter fun y => adv x y = adv (f x) (g y)).card : ℝ) / (B.card : ℝ) ≤
        (d_code : ℝ) / (2 ^ L₁ : ℝ) + ∑ z : BinField k₁, |condP (toVec x) z - 1 / (2 ^ L₁ : ℝ)| := by
    intro x hx
    by_cases hx1 : x % 2 ^ (4 * L₁) = f x % 2 ^ (4 * L₁)
    · -- Every colliding `y ∈ B` maps `(toVec x, toVec y)` into `BadZ x`
      have hsub : (B.filter fun y => adv x y = adv (f x) (g y)).card ≤
          (B.filter fun y => ip (toVec x) (toVec y) ∈ BadZ x).card := by
        refine Finset.card_le_card (fun y hy => ?_)
        obtain ⟨hyB, hadv⟩ := Finset.mem_filter.mp hy
        rw [Finset.mem_filter]
        refine ⟨hyB, ?_⟩
        obtain ⟨_, _, hx2h⟩ := hadv_unpack x y hadv
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hip_eq : ip (toVec x) (toVec y) = binFieldOfNat k₁ (gf2IP4 k₁ (x % 2 ^ (4 * L₁)) (y % 2 ^ (4 * L₁))) :=
          (binFieldOfNat_gf2IP4 k₁ _ _).symm
        rw [hip_eq, ← binFieldOfNat_gf2PolyEval, ← binFieldOfNat_gf2PolyEval, hx2h]
      have hprob_eq : ((B.filter fun y => ip (toVec x) (toVec y) ∈ BadZ x).card : ℝ) / (B.card : ℝ) =
          ∑ z ∈ BadZ x, condP (toVec x) z := by
        have hν_prob : ∀ v, ν.prob v = ((B.filter fun y => toVec y = v).card : ℝ) / (B.card : ℝ) := by
          intro v
          dsimp only [ν, FinDist.map, FinDist.uniform]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            hB_fin_card, mul_one_div]
          congr 2
          refine Finset.card_bij (fun b _ => b.val) (fun b hb => ?_) (fun a _ b _ h => Fin.ext h) (fun y hy => ?_)
          · have hb1 := Finset.mem_filter.mp hb
            have hb2 := Finset.mem_filter.mp hb1.1
            obtain ⟨y, _, hyv⟩ := Finset.mem_image.mp hb1.2
            have hval : b.val = y.1 := (congrArg Fin.val hyv).symm
            rw [Finset.mem_filter]; exact ⟨hval ▸ y.2, hb2.2⟩
          · obtain ⟨hyB, hyv⟩ := Finset.mem_filter.mp hy
            refine ⟨⟨y, hB y hyB⟩, ?_, rfl⟩
            rw [Finset.mem_filter, Finset.mem_filter]
            exact ⟨⟨Finset.mem_univ _, hyv⟩, Finset.mem_image.mpr ⟨⟨y, hyB⟩, Finset.mem_attach _ _, rfl⟩⟩
        have hcond_y : ∀ z : BinField k₁,
            condP (toVec x) z = ((B.filter fun y => ip (toVec x) (toVec y) = z).card : ℝ) / (B.card : ℝ) := by
          intro z
          dsimp only [condP]
          simp_rw [hν_prob]
          rw [← Finset.sum_filter, ← Finset.sum_div]
          congr 1
          have hnat : ∑ v ∈ Finset.univ.filter (fun v => ip (toVec x) v = z),
              (B.filter fun y => toVec y = v).card =
              (B.filter fun y => ip (toVec x) (toVec y) = z).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext y; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨v, hv, hyB, hy⟩ => ⟨hyB, hy.symm ▸ hv⟩,
                fun ⟨hyB, hip⟩ => ⟨toVec y, hip, hyB, rfl⟩⟩
            · intro v₁ _ v₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]; intro y hy₁ hy₂
              exact hne ((Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2)
          exact_mod_cast hnat
        simp_rw [hcond_y, ← Finset.sum_div]
        congr 1
        have hnat : (B.filter fun y => ip (toVec x) (toVec y) ∈ BadZ x).card =
            ∑ z ∈ BadZ x, (B.filter fun y => ip (toVec x) (toVec y) = z).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext y; simp only [Finset.mem_biUnion, Finset.mem_filter]
            exact ⟨fun ⟨hy, hz⟩ => ⟨_, hz, hy, rfl⟩, fun ⟨_, hz, hy, h⟩ => ⟨hy, h ▸ hz⟩⟩
          · intro z₁ _ z₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]; intro y hy₁ hy₂
            exact hne ((Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2)
        exact_mod_cast hnat
      calc
        ((B.filter fun y => adv x y = adv (f x) (g y)).card : ℝ) / (B.card : ℝ)
          ≤ ((B.filter fun y => ip (toVec x) (toVec y) ∈ BadZ x).card : ℝ) / (B.card : ℝ) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr hsub) hB_pos.le
        _ = ∑ z ∈ BadZ x, condP (toVec x) z := hprob_eq
        _ ≤ ∑ z ∈ BadZ x, (1 / (2 ^ L₁ : ℝ) + |condP (toVec x) z - 1 / (2 ^ L₁ : ℝ)|) := by
            refine Finset.sum_le_sum (fun z _ => ?_)
            have := le_abs_self (condP (toVec x) z - 1 / (2 ^ L₁ : ℝ)); linarith
        _ = ((BadZ x).card : ℝ) / (2 ^ L₁ : ℝ) + ∑ z ∈ BadZ x, |condP (toVec x) z - 1 / (2 ^ L₁ : ℝ)| := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ (d_code : ℝ) / (2 ^ L₁ : ℝ) + ∑ z : BinField k₁, |condP (toVec x) z - 1 / (2 ^ L₁ : ℝ)| := by
            have h1 : ((BadZ x).card : ℝ) / (2 ^ L₁ : ℝ) ≤ (d_code : ℝ) / (2 ^ L₁ : ℝ) :=
              div_le_div_of_nonneg_right (Nat.cast_le.mpr (hBadZ_card x hx hx1)) (by positivity)
            have h2 : ∑ z ∈ BadZ x, |condP (toVec x) z - 1 / (2 ^ L₁ : ℝ)| ≤
                ∑ z : BinField k₁, |condP (toVec x) z - 1 / (2 ^ L₁ : ℝ)| :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => abs_nonneg _)
            linarith
    · -- No collisions at all for this `x`!
      have hemp : (B.filter fun y => adv x y = adv (f x) (g y)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro y _ h; exact hx1 (hadv_unpack x y h).1
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
  have hprod_card : (((A ×ˢ B).filter fun p => adv p.1 p.2 = adv (f p.1) (g p.2)).card : ℝ) =
      ∑ x ∈ A, ((B.filter fun y => adv x y = adv (f x) (g y)).card : ℝ) := by
    have hnat : ((A ×ˢ B).filter fun p => adv p.1 p.2 = adv (f p.1) (g p.2)).card =
        ∑ x ∈ A, (B.filter fun y => adv x y = adv (f x) (g y)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.card_filter]
    exact_mod_cast hnat
  have htvd_eq : (1 / (A.card : ℝ)) * ∑ x ∈ A, ∑ z : BinField k₁, |condP (toVec x) z - 1 / (2 ^ L₁ : ℝ)| =
      2 * FinDist.tvd ((μ.prod ν).map (fun p => (p.1, ip p.1 p.2))) (μ.prod FinDist.univUniform) := by
    unfold FinDist.tvd
    rw [← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul, Fintype.sum_prod_type]
    have hQ : (Fintype.card (BinField k₁) : ℝ) = (2 ^ L₁ : ℝ) := by
      rw [binField_card k₁]; push_cast; rfl
    have hmap_p : ∀ u z, ((μ.prod ν).map (fun p => (p.1, ip p.1 p.2))).prob (u, z) = μ.prob u * condP u z := by
      intro u z
      simp only [FinDist.map, FinDist.prod, condP, Finset.mul_sum]
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single u]
      · refine Finset.sum_congr rfl (fun v _ => by by_cases h : ip u v = z <;> simp [h])
      · intro u' _ hu'
        refine Finset.sum_eq_zero (fun v _ => ?_)
        have : (u', ip u' v) ≠ (u, z) := fun h => hu' (congrArg Prod.fst h)
        simp [this]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hrhs : ∑ u : Fin 4 → BinField k₁, ∑ z : BinField k₁,
        |((μ.prod ν).map (fun p => (p.1, ip p.1 p.2))).prob (u, z) -
          (μ.prod FinDist.univUniform).prob (u, z)| =
        ∑ u : Fin 4 → BinField k₁, μ.prob u * ∑ z : BinField k₁, |condP u z - 1 / (2 ^ L₁ : ℝ)| := by
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [hmap_p]
      change |μ.prob u * condP u z - μ.prob u * (1 / (Fintype.card (BinField k₁) : ℝ))| = _
      rw [hQ, ← mul_sub, abs_mul, abs_of_nonneg (μ.nonneg u)]
    rw [hrhs]
    have hμ_prob : ∀ u, μ.prob u = ((A.filter fun x => toVec x = u).card : ℝ) / (A.card : ℝ) := by
      intro u
      dsimp only [μ, FinDist.map, FinDist.uniform]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        hA_fin_card, mul_one_div]
      congr 2
      refine Finset.card_bij (fun a _ => a.val) (fun a ha => ?_) (fun a _ b _ h => Fin.ext h) (fun x hx => ?_)
      · have ha1 := Finset.mem_filter.mp ha
        have ha2 := Finset.mem_filter.mp ha1.1
        obtain ⟨x, _, hxv⟩ := Finset.mem_image.mp ha1.2
        have hval : a.val = x.1 := (congrArg Fin.val hxv).symm
        rw [Finset.mem_filter]; exact ⟨hval ▸ x.2, ha2.2⟩
      · obtain ⟨hxA, hxu⟩ := Finset.mem_filter.mp hx
        refine ⟨⟨x, hA x hxA⟩, ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, hxu⟩, Finset.mem_image.mpr ⟨⟨x, hxA⟩, Finset.mem_attach _ _, rfl⟩⟩
    simp_rw [hμ_prob, div_eq_mul_inv, mul_comm _ (A.card : ℝ)⁻¹, mul_assoc, ← Finset.mul_sum]
    rw [one_mul]
    congr 1
    have hpartA : ∑ x ∈ A, ∑ z : BinField k₁, |condP (toVec x) z - 1 * (2 ^ L₁ : ℝ)⁻¹| =
        ∑ u : Fin 4 → BinField k₁, ∑ x ∈ A.filter (fun x => toVec x = u),
          ∑ z : BinField k₁, |condP (toVec x) z - 1 * (2 ^ L₁ : ℝ)⁻¹| := by
      have hU : A = Finset.univ.biUnion (fun u : Fin 4 → BinField k₁ => A.filter (fun x => toVec x = u)) := by
        ext x; simp
      conv_lhs => rw [hU]
      rw [Finset.sum_biUnion]
      intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro x hx₁ hx₂
      exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
    rw [hpartA]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have hconst : ∑ x ∈ A.filter (fun x => toVec x = u),
        ∑ z : BinField k₁, |condP (toVec x) z - 1 * (2 ^ L₁ : ℝ)⁻¹| =
        ∑ _x ∈ A.filter (fun x => toVec x = u),
          ∑ z : BinField k₁, |condP u z - 1 * (2 ^ L₁ : ℝ)⁻¹| :=
      Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hprod_card]
  have hsum_le : (∑ x ∈ A, ((B.filter fun y => adv x y = adv (f x) (g y)).card : ℝ)) / (B.card : ℝ) ≤
      (A.card : ℝ) * ((d_code : ℝ) / (2 ^ L₁ : ℝ)) +
        ∑ x ∈ A, ∑ z : BinField k₁, |condP (toVec x) z - 1 / (2 ^ L₁ : ℝ)| := by
    rw [Finset.sum_div]
    calc
      ∑ x ∈ A, ((B.filter fun y => adv x y = adv (f x) (g y)).card : ℝ) / (B.card : ℝ)
        ≤ ∑ x ∈ A, ((d_code : ℝ) / (2 ^ L₁ : ℝ) + ∑ z : BinField k₁, |condP (toVec x) z - 1 / (2 ^ L₁ : ℝ)|) :=
          Finset.sum_le_sum hper_x
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have htvd_mul : ∑ x ∈ A, ∑ z : BinField k₁, |condP (toVec x) z - 1 / (2 ^ L₁ : ℝ)| ≤
      (A.card : ℝ) * Real.sqrt (((2 ^ L₁ : ℝ) ^ 5) *
        ((2 ^ (n - 4 * L₁) : ℝ) / (A.card : ℝ)) *
        ((2 ^ (n - 4 * L₁) : ℝ) / (B.card : ℝ))) := by
    have h1 : (1 / (A.card : ℝ)) * ∑ x ∈ A, ∑ z : BinField k₁, |condP (toVec x) z - 1 / (2 ^ L₁ : ℝ)| ≤
        Real.sqrt (((2 ^ L₁ : ℝ) ^ 5) *
          ((2 ^ (n - 4 * L₁) : ℝ) / (A.card : ℝ)) *
          ((2 ^ (n - 4 * L₁) : ℝ) / (B.card : ℝ))) := by
      rw [htvd_eq]
      have hcast : ((2 ^ L₁ : ℕ) : ℝ) = (2 ^ L₁ : ℝ) := by push_cast; rfl
      rw [hcast] at hip_tvd
      linarith
    have := mul_le_mul_of_nonneg_left h1 hA_pos.le
    rwa [← mul_assoc, mul_one_div_cancel hA_pos.ne', one_mul] at this
  have hdiv : (∑ x ∈ A, ((B.filter fun y => adv x y = adv (f x) (g y)).card : ℝ)) / (B.card : ℝ) ≤
      (A.card : ℝ) * (((d_code : ℝ) / (2 ^ L₁ : ℝ)) +
        Real.sqrt (((2 ^ L₁ : ℝ) ^ 5) *
          ((2 ^ (n - 4 * L₁) : ℝ) / (A.card : ℝ)) *
          ((2 ^ (n - 4 * L₁) : ℝ) / (B.card : ℝ)))) := by
    linarith
  have hfinal := mul_le_mul_of_nonneg_right hdiv hB_pos.le
  rw [div_mul_cancel₀ _ hB_pos.ne'] at hfinal
  linarith

lemma advice_collision_right {n k₁ : ℕ} (h4L : 4 * bfWidth k₁ ≤ n)
    (A B : Finset ℕ) (hA : ∀ a ∈ A, a < 2 ^ n) (hB : ∀ b ∈ B, b < 2 ^ n)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (f g : ℕ → ℕ) (hg_lt : ∀ y < 2 ^ n, g y < 2 ^ n) (hg_ne : ∀ y < 2 ^ n, g y ≠ y) :
    let L₁ := bfWidth k₁
    let d_code := n / L₁
    let adv (x y : ℕ) : ℕ :=
      let x₁ := x % 2 ^ (4 * L₁)
      let x₂ := x / 2 ^ (4 * L₁)
      let y₁ := y % 2 ^ (4 * L₁)
      let y₂ := y / 2 ^ (4 * L₁)
      let z := gf2IP4 k₁ x₁ y₁
      x₁ + 2 ^ (4 * L₁) * (y₁ + 2 ^ (4 * L₁) * (gf2PolyEval k₁ d_code x₂ z + 2 ^ L₁ * gf2PolyEval k₁ d_code y₂ z))
    (((A ×ˢ B).filter fun p => adv p.1 p.2 = adv (f p.1) (g p.2)).card : ℝ) ≤
      (A.card : ℝ) * (B.card : ℝ) *
        (((d_code : ℝ) / (2 ^ L₁ : ℝ)) +
          Real.sqrt (((2 ^ L₁ : ℝ) ^ 5) *
            ((2 ^ (n - 4 * L₁) : ℝ) / (A.card : ℝ)) *
            ((2 ^ (n - 4 * L₁) : ℝ) / (B.card : ℝ)))) := by
  set L₁ := bfWidth k₁
  set d_code := n / L₁
  dsimp only
  let adv (x y : ℕ) : ℕ :=
    let x₁ := x % 2 ^ (4 * L₁)
    let x₂ := x / 2 ^ (4 * L₁)
    let y₁ := y % 2 ^ (4 * L₁)
    let y₂ := y / 2 ^ (4 * L₁)
    let z := gf2IP4 k₁ x₁ y₁
    x₁ + 2 ^ (4 * L₁) * (y₁ + 2 ^ (4 * L₁) * (gf2PolyEval k₁ d_code x₂ z + 2 ^ L₁ * gf2PolyEval k₁ d_code y₂ z))
  have hsym := advice_collision_left (k₁ := k₁) h4L B A hB hA hBne hAne g f hg_lt hg_ne
  dsimp only at hsym
  have hgf2IP4_comm : ∀ u v, gf2IP4 k₁ u v = gf2IP4 k₁ v u := by
    intro u v
    have h1 : binFieldOfNat k₁ (gf2IP4 k₁ u v) = binFieldOfNat k₁ (gf2IP4 k₁ v u) := by
      rw [binFieldOfNat_gf2IP4, binFieldOfNat_gf2IP4]
      refine Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    have h2 := congrArg (natOfBinField k₁) h1
    rw [natOfBinField_binFieldOfNat, natOfBinField_binFieldOfNat,
      Nat.mod_eq_of_lt (gf2IP4_lt k₁ u v), Nat.mod_eq_of_lt (gf2IP4_lt k₁ v u)] at h2
    exact h2
  have hadv_iff : ∀ x y, adv x y = adv (f x) (g y) ↔ adv y x = adv (g y) (f x) := by
    have hdec : ∀ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂,
        a₁ < 2 ^ (4 * L₁) → a₂ < 2 ^ (4 * L₁) → b₁ < 2 ^ (4 * L₁) → b₂ < 2 ^ (4 * L₁) →
        c₁ < 2 ^ L₁ → c₂ < 2 ^ L₁ → d₁ < 2 ^ L₁ → d₂ < 2 ^ L₁ →
        (a₁ + 2 ^ (4 * L₁) * (b₁ + 2 ^ (4 * L₁) * (c₁ + 2 ^ L₁ * d₁)) =
         a₂ + 2 ^ (4 * L₁) * (b₂ + 2 ^ (4 * L₁) * (c₂ + 2 ^ L₁ * d₂)) ↔
         a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂) := by
      intro a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ ha₁ ha₂ hb₁ hb₂ hc₁ hc₂ hd₁ hd₂
      constructor
      · intro h
        have ha : a₁ = a₂ := by
          have := congrArg (· % 2 ^ (4 * L₁)) h
          rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt ha₁, Nat.mod_eq_of_lt ha₂] at this
        have h1 := congrArg (· / 2 ^ (4 * L₁)) h
        rw [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_div_left _ _ (by positivity),
          Nat.div_eq_of_lt ha₁, Nat.div_eq_of_lt ha₂, zero_add, zero_add] at h1
        have hb : b₁ = b₂ := by
          have := congrArg (· % 2 ^ (4 * L₁)) h1
          rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hb₁, Nat.mod_eq_of_lt hb₂] at this
        have h2 := congrArg (· / 2 ^ (4 * L₁)) h1
        rw [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_div_left _ _ (by positivity),
          Nat.div_eq_of_lt hb₁, Nat.div_eq_of_lt hb₂, zero_add, zero_add] at h2
        have hc : c₁ = c₂ := by
          have := congrArg (· % 2 ^ L₁) h2
          rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hc₁, Nat.mod_eq_of_lt hc₂] at this
        have hd : d₁ = d₂ := by
          have := congrArg (· / 2 ^ L₁) h2
          rwa [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_div_left _ _ (by positivity),
            Nat.div_eq_of_lt hc₁, Nat.div_eq_of_lt hc₂, zero_add, zero_add] at this
        exact ⟨ha, hb, hc, hd⟩
      · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl
    intro x y
    dsimp only [adv]
    rw [hdec _ _ _ _ _ _ _ _ (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
      (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
      (gf2PolyEval_lt _ _ _ _) (gf2PolyEval_lt _ _ _ _) (gf2PolyEval_lt _ _ _ _) (gf2PolyEval_lt _ _ _ _)]
    rw [hdec _ _ _ _ _ _ _ _ (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
      (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
      (gf2PolyEval_lt _ _ _ _) (gf2PolyEval_lt _ _ _ _) (gf2PolyEval_lt _ _ _ _) (gf2PolyEval_lt _ _ _ _)]
    rw [hgf2IP4_comm (y % 2 ^ (4 * L₁)) (x % 2 ^ (4 * L₁)),
        hgf2IP4_comm (g y % 2 ^ (4 * L₁)) (f x % 2 ^ (4 * L₁))]
    tauto
  have hcard_eq : ((A ×ˢ B).filter fun p => adv p.1 p.2 = adv (f p.1) (g p.2)).card =
      ((B ×ˢ A).filter fun p => adv p.1 p.2 = adv (g p.1) (f p.2)).card := by
    refine Finset.card_bij (fun p _ => p.swap) (fun p hp => ?_) (fun p _ q _ h => Prod.swap_injective h) (fun q hq => ?_)
    · obtain ⟨hpAB, heq⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpA, hpB⟩ := Finset.mem_product.mp hpAB
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hpB, hpA⟩, (hadv_iff p.1 p.2).mp heq⟩
    · obtain ⟨hqBA, heq⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqB, hqA⟩ := Finset.mem_product.mp hqBA
      refine ⟨q.swap, ?_, Prod.swap_swap q⟩
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hqA, hqB⟩, (hadv_iff q.2 q.1).mpr heq⟩
  rw [hcard_eq]
  have hcomm_rhs :
      (B.card : ℝ) * (A.card : ℝ) *
        (((d_code : ℝ) / (2 ^ L₁ : ℝ)) +
          Real.sqrt (((2 ^ L₁ : ℝ) ^ 5) *
            ((2 ^ (n - 4 * L₁) : ℝ) / (B.card : ℝ)) *
            ((2 ^ (n - 4 * L₁) : ℝ) / (A.card : ℝ)))) =
      (A.card : ℝ) * (B.card : ℝ) *
        (((d_code : ℝ) / (2 ^ L₁ : ℝ)) +
          Real.sqrt (((2 ^ L₁ : ℝ) ^ 5) *
            ((2 ^ (n - 4 * L₁) : ℝ) / (A.card : ℝ)) *
            ((2 ^ (n - 4 * L₁) : ℝ) / (B.card : ℝ)))) := by
    have hmul : ((2 ^ L₁ : ℝ) ^ 5) * ((2 ^ (n - 4 * L₁) : ℝ) / (B.card : ℝ)) * ((2 ^ (n - 4 * L₁) : ℝ) / (A.card : ℝ)) =
        ((2 ^ L₁ : ℝ) ^ 5) * ((2 ^ (n - 4 * L₁) : ℝ) / (A.card : ℝ)) * ((2 ^ (n - 4 * L₁) : ℝ) / (B.card : ℝ)) := by ring
    rw [hmul]; ring
  rw [← hcomm_rhs]
  exact hsym

lemma proj_seed_l1_le {A_c : Finset ℕ} {V : ℕ → ℕ} {m_acb M : ℕ}
    (hM : M ≤ m_acb) (hV : ∀ x ∈ A_c, V x < 2 ^ m_acb) :
    (1 / (2 ^ M : ℝ)) * ∑ s ∈ Finset.range (2 ^ M),
      |(2 ^ M : ℝ) * ((A_c.filter fun x => V x % 2 ^ M = s).card : ℝ) - (A_c.card : ℝ)| ≤
    (1 / (2 ^ m_acb : ℝ)) * ∑ v ∈ Finset.range (2 ^ m_acb),
      |(2 ^ m_acb : ℝ) * ((A_c.filter fun x => V x = v).card : ℝ) - (A_c.card : ℝ)| := by
  have hpow : 2 ^ m_acb = 2 ^ M * 2 ^ (m_acb - M) := by
    rw [← pow_add, Nat.add_sub_of_le hM]
  set Q : ℕ := 2 ^ (m_acb - M)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hgroup : ∀ s ∈ Finset.range (2 ^ M),
      (A_c.filter fun x => V x % 2 ^ M = s).card =
        ∑ q ∈ Finset.range Q, (A_c.filter fun x => V x = s + 2 ^ M * q).card := by
    intro s hs
    have hs_lt : s < 2 ^ M := Finset.mem_range.mp hs
    rw [← Finset.card_biUnion]
    · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · rintro ⟨hxA, hmod⟩
        refine ⟨V x / 2 ^ M, ?_, hxA, ?_⟩
        · rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← hpow]
          exact hV x hxA
        · rw [← hmod, Nat.mod_add_div]
      · rintro ⟨q, _, hxA, hv⟩
        exact ⟨hxA, by rw [hv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs_lt]⟩
    · intro q₁ _ q₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro x hx₁ hx₂
      have h1 := (Finset.mem_filter.mp hx₁).2
      have h2 := (Finset.mem_filter.mp hx₂).2
      have h3 : s + 2 ^ M * q₁ = s + 2 ^ M * q₂ := h1.symm.trans h2
      have h4 : 2 ^ M * q₁ = 2 ^ M * q₂ := Nat.add_left_cancel h3
      exact hne (Nat.eq_of_mul_eq_mul_left (by positivity) h4)
  have hstep : ∀ s ∈ Finset.range (2 ^ M),
      |(2 ^ M : ℝ) * ((A_c.filter fun x => V x % 2 ^ M = s).card : ℝ) - (A_c.card : ℝ)| ≤
      (1 / (Q : ℝ)) * ∑ q ∈ Finset.range Q,
        |(2 ^ m_acb : ℝ) * ((A_c.filter fun x => V x = s + 2 ^ M * q).card : ℝ) - (A_c.card : ℝ)| := by
    intro s hs
    have hcardR : ((A_c.filter fun x => V x % 2 ^ M = s).card : ℝ) =
        ∑ q ∈ Finset.range Q, ((A_c.filter fun x => V x = s + 2 ^ M * q).card : ℝ) := by
      exact_mod_cast hgroup s hs
    have hinner : (2 ^ M : ℝ) * ((A_c.filter fun x => V x % 2 ^ M = s).card : ℝ) - (A_c.card : ℝ) =
        (1 / (Q : ℝ)) * ∑ q ∈ Finset.range Q,
          ((2 ^ m_acb : ℝ) * ((A_c.filter fun x => V x = s + 2 ^ M * q).card : ℝ) - (A_c.card : ℝ)) := by
      rw [hcardR, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hpowR : (2 ^ m_acb : ℝ) = (2 ^ M : ℝ) * (Q : ℝ) := by exact_mod_cast hpow
      rw [hpowR]
      field_simp [hQ_pos.ne']
    rw [hinner, abs_mul, abs_of_pos (one_div_pos.mpr hQ_pos)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  calc
    (1 / (2 ^ M : ℝ)) * ∑ s ∈ Finset.range (2 ^ M),
        |(2 ^ M : ℝ) * ((A_c.filter fun x => V x % 2 ^ M = s).card : ℝ) - (A_c.card : ℝ)|
      ≤ (1 / (2 ^ M : ℝ)) * ∑ s ∈ Finset.range (2 ^ M),
          ((1 / (Q : ℝ)) * ∑ q ∈ Finset.range Q,
            |(2 ^ m_acb : ℝ) * ((A_c.filter fun x => V x = s + 2 ^ M * q).card : ℝ) - (A_c.card : ℝ)|) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep) (by positivity)
    _ = (1 / (2 ^ m_acb : ℝ)) * ∑ s ∈ Finset.range (2 ^ M), ∑ q ∈ Finset.range Q,
          |(2 ^ m_acb : ℝ) * ((A_c.filter fun x => V x = s + 2 ^ M * q).card : ℝ) - (A_c.card : ℝ)| := by
        rw [← Finset.mul_sum, ← mul_assoc]
        have hpowR : (2 ^ m_acb : ℝ) = (2 ^ M : ℝ) * (Q : ℝ) := by exact_mod_cast hpow
        rw [hpowR]; ring
    _ = (1 / (2 ^ m_acb : ℝ)) * ∑ v ∈ Finset.range (2 ^ m_acb),
          |(2 ^ m_acb : ℝ) * ((A_c.filter fun x => V x = v).card : ℝ) - (A_c.card : ℝ)| := by
        congr 1
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun p _ => p.1 + 2 ^ M * p.2) (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_) (fun v hv => ?_) (fun _ _ => rfl)
        · obtain ⟨hs, hq⟩ := Finset.mem_product.mp hp
          rw [Finset.mem_range] at hs hq ⊢
          rw [hpow]
          have h1 : 2 ^ M * (p.2 + 1) ≤ 2 ^ M * Q := Nat.mul_le_mul_left _ hq
          rw [mul_add, mul_one] at h1; omega
        · obtain ⟨hs₁, _⟩ := Finset.mem_product.mp hp₁
          obtain ⟨hs₂, _⟩ := Finset.mem_product.mp hp₂
          rw [Finset.mem_range] at hs₁ hs₂
          have h1 : p₁.1 = p₂.1 := by
            have := congrArg (· % 2 ^ M) heq
            rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt hs₁, Nat.mod_eq_of_lt hs₂] at this
          have h2 : p₁.2 = p₂.2 := by
            have := congrArg (· / 2 ^ M) heq
            rwa [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_div_left _ _ (by positivity),
              Nat.div_eq_of_lt hs₁, Nat.div_eq_of_lt hs₂, zero_add, zero_add] at this
          exact Prod.ext h1 h2
        · rw [Finset.mem_range] at hv
          refine ⟨(v % 2 ^ M, v / 2 ^ M), ?_, Nat.mod_add_div v (2 ^ M)⟩
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
          refine ⟨Nat.mod_lt v (by positivity), ?_⟩
          rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← hpow]
          exact hv

lemma seeded_ext_cell_bound {n d k₂ m_acb m_out shift : ℕ}
    (h3L : 3 * bfWidth k₂ ≤ m_acb) (hm : m_out ≤ bfWidth k₂) (hsw : shift + 4 * d ≤ n)
    (A_c B_c : Finset ℕ) (hB_lt : ∀ y ∈ B_c, y < 2 ^ n)
    (V : ℕ → ℕ) (hV : ∀ x ∈ A_c, V x < 2 ^ m_acb) :
    let L₂ := bfWidth k₂
    let d_y4 := (4 * d) / L₂
    let W (x y : ℕ) : ℕ :=
      let v := V x
      let y₄ := (y / 2 ^ shift) % 2 ^ (4 * d)
      gf2TruncExt k₂ d_y4 m_out (v % 2 ^ L₂) ((v / 2 ^ L₂) % 2 ^ L₂) ((v / 2 ^ (2 * L₂)) % 2 ^ L₂) y₄
    ∑ x ∈ A_c, ∑ w ∈ Finset.range (2 ^ m_out),
      |(2 ^ m_out : ℝ) * ((B_c.filter fun y => W x y = w).card : ℝ) - (B_c.card : ℝ)| ≤
    2 * (A_c.card : ℝ) * (B_c.card : ℝ) * (2 ^ m_out : ℝ) *
      ((1 / 2 : ℝ) * Real.sqrt ((2 ^ m_out : ℝ) *
        (((2 ^ (n - 4 * d) : ℝ) / (B_c.card : ℝ)) + (d_y4 : ℝ) / (2 ^ L₂ : ℝ)))) +
    2 * (2 ^ m_out : ℝ) * (B_c.card : ℝ) *
      ((1 / (2 ^ m_acb : ℝ)) * ∑ v ∈ Finset.range (2 ^ m_acb),
        |(2 ^ m_acb : ℝ) * ((A_c.filter fun x => V x = v).card : ℝ) - (A_c.card : ℝ)|) := by
  classical
  by_cases hBne : B_c.Nonempty
  · set L₂ := bfWidth k₂
    set d_y4 := (4 * d) / L₂
    set M := 3 * L₂
    have hL₂_pos : 0 < L₂ := bfWidth_pos k₂
    have hB_pos : (0 : ℝ) < (B_c.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hBne)
    let W_s (s y : ℕ) : ℕ :=
      let y₄ := (y / 2 ^ shift) % 2 ^ (4 * d)
      gf2TruncExt k₂ d_y4 m_out (s % 2 ^ L₂) ((s / 2 ^ L₂) % 2 ^ L₂) ((s / 2 ^ (2 * L₂)) % 2 ^ L₂) y₄
    have hW_eq : ∀ x y,
        gf2TruncExt k₂ d_y4 m_out (V x % 2 ^ L₂) ((V x / 2 ^ L₂) % 2 ^ L₂) ((V x / 2 ^ (2 * L₂)) % 2 ^ L₂)
          ((y / 2 ^ shift) % 2 ^ (4 * d)) = W_s (V x % 2 ^ M) y := by
      intro x y
      dsimp only [W_s]
      have h1 : V x % 2 ^ L₂ = (V x % 2 ^ M) % 2 ^ L₂ := by
        have hdvd : 2 ^ L₂ ∣ 2 ^ M := Nat.pow_dvd_pow 2 (by omega)
        exact (Nat.mod_mod_of_dvd (V x) hdvd).symm
      have h2 : (V x / 2 ^ L₂) % 2 ^ L₂ = ((V x % 2 ^ M) / 2 ^ L₂) % 2 ^ L₂ := by
        apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
          Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
        by_cases hj : j < L₂
        · have hjM : j + L₂ < M := by omega
          simp [hj, hjM]
        · simp [hj]
      have h3 : (V x / 2 ^ (2 * L₂)) % 2 ^ L₂ = ((V x % 2 ^ M) / 2 ^ (2 * L₂)) % 2 ^ L₂ := by
        apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
          Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
        by_cases hj : j < L₂
        · have hjM : j + 2 * L₂ < M := by omega
          simp [hj, hjM]
        · simp [hj]
      rw [h1, h2, h3]
    dsimp only
    have hlhs_rw : ∑ x ∈ A_c, ∑ w ∈ Finset.range (2 ^ m_out),
        |(2 ^ m_out : ℝ) * ((B_c.filter fun y =>
          gf2TruncExt k₂ d_y4 m_out (V x % 2 ^ L₂) ((V x / 2 ^ L₂) % 2 ^ L₂) ((V x / 2 ^ (2 * L₂)) % 2 ^ L₂)
            ((y / 2 ^ shift) % 2 ^ (4 * d)) = w).card : ℝ) - (B_c.card : ℝ)| =
        ∑ x ∈ A_c, ∑ w ∈ Finset.range (2 ^ m_out),
          |(2 ^ m_out : ℝ) * ((B_c.filter fun y => W_s (V x % 2 ^ M) y = w).card : ℝ) - (B_c.card : ℝ)| := by
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun w _ => ?_))
      have hf : (B_c.filter fun y =>
          gf2TruncExt k₂ d_y4 m_out (V x % 2 ^ L₂) ((V x / 2 ^ L₂) % 2 ^ L₂) ((V x / 2 ^ (2 * L₂)) % 2 ^ L₂)
            ((y / 2 ^ shift) % 2 ^ (4 * d)) = w) =
          (B_c.filter fun y => W_s (V x % 2 ^ M) y = w) := by
        ext y; simp only [Finset.mem_filter, hW_eq x y]
      rw [hf]
    rw [hlhs_rw]
    let errS (s : ℕ) : ℝ :=
      ∑ w ∈ Finset.range (2 ^ m_out),
        |(2 ^ m_out : ℝ) * ((B_c.filter fun y => W_s s y = w).card : ℝ) - (B_c.card : ℝ)|
    have herrS_le : ∀ s, errS s ≤ 2 * (B_c.card : ℝ) * (2 ^ m_out : ℝ) := by
      intro s
      dsimp only [errS]
      calc
        ∑ w ∈ Finset.range (2 ^ m_out),
            |(2 ^ m_out : ℝ) * ((B_c.filter fun y => W_s s y = w).card : ℝ) - (B_c.card : ℝ)|
          ≤ ∑ w ∈ Finset.range (2 ^ m_out),
              ((2 ^ m_out : ℝ) * ((B_c.filter fun y => W_s s y = w).card : ℝ) + (B_c.card : ℝ)) := by
            refine Finset.sum_le_sum (fun w _ => ?_)
            have ha : 0 ≤ (2 ^ m_out : ℝ) * ((B_c.filter fun y => W_s s y = w).card : ℝ) := by positivity
            have hb : 0 ≤ (B_c.card : ℝ) := by positivity
            exact (abs_sub _ _).trans (by rw [abs_of_nonneg ha, abs_of_nonneg hb])
        _ = (2 ^ m_out : ℝ) * (∑ w ∈ Finset.range (2 ^ m_out), ((B_c.filter fun y => W_s s y = w).card : ℝ)) +
            (2 ^ m_out : ℝ) * (B_c.card : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast; rfl
        _ = 2 * (B_c.card : ℝ) * (2 ^ m_out : ℝ) := by
            have hpart : ∑ w ∈ Finset.range (2 ^ m_out), (B_c.filter fun y => W_s s y = w).card = B_c.card := by
              rw [← Finset.card_biUnion]
              · congr 1; ext y; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
                exact ⟨fun ⟨_, _, hy, _⟩ => hy, fun hy => ⟨W_s s y, gf2TruncExt_lt _ _ _ _ _ _ _, hy, rfl⟩⟩
              · intro w₁ _ w₂ _ hne
                dsimp only [Function.onFun]
                rw [Finset.disjoint_left]; intro y hy₁ hy₂
                exact hne ((Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2)
            have hpartR : ∑ w ∈ Finset.range (2 ^ m_out), ((B_c.filter fun y => W_s s y = w).card : ℝ) = (B_c.card : ℝ) := by
              exact_mod_cast hpart
            rw [hpartR]; ring
    have hlhs_group : ∑ x ∈ A_c, errS (V x % 2 ^ M) =
        ∑ s ∈ Finset.range (2 ^ M), ((A_c.filter fun x => V x % 2 ^ M = s).card : ℝ) * errS s := by
      have hU : A_c = (Finset.range (2 ^ M)).biUnion (fun s => A_c.filter fun x => V x % 2 ^ M = s) := by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        exact ⟨fun hx => ⟨V x % 2 ^ M, Nat.mod_lt _ (by positivity), hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
      conv_lhs => rw [hU]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl (fun s _ => ?_)
        have hconst : ∑ x ∈ A_c.filter (fun x => V x % 2 ^ M = s), errS (V x % 2 ^ M) =
            ∑ _x ∈ A_c.filter (fun x => V x % 2 ^ M = s), errS s :=
          Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])
        rw [hconst, Finset.sum_const, nsmul_eq_mul]
      · intro s₁ _ s₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro x hx₁ hx₂
        exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
    change ∑ x ∈ A_c, errS (V x % 2 ^ M) ≤ _
    rw [hlhs_group]
    have hsplit : ∑ s ∈ Finset.range (2 ^ M), ((A_c.filter fun x => V x % 2 ^ M = s).card : ℝ) * errS s ≤
        ((A_c.card : ℝ) / (2 ^ M : ℝ)) * (∑ s ∈ Finset.range (2 ^ M), errS s) +
        2 * (2 ^ m_out : ℝ) * (B_c.card : ℝ) *
          ((1 / (2 ^ M : ℝ)) * ∑ s ∈ Finset.range (2 ^ M),
            |(2 ^ M : ℝ) * ((A_c.filter fun x => V x % 2 ^ M = s).card : ℝ) - (A_c.card : ℝ)|) := by
      have hterm : ∀ s ∈ Finset.range (2 ^ M),
          ((A_c.filter fun x => V x % 2 ^ M = s).card : ℝ) * errS s ≤
          ((A_c.card : ℝ) / (2 ^ M : ℝ)) * errS s +
          2 * (2 ^ m_out : ℝ) * (B_c.card : ℝ) *
            ((1 / (2 ^ M : ℝ)) * |(2 ^ M : ℝ) * ((A_c.filter fun x => V x % 2 ^ M = s).card : ℝ) - (A_c.card : ℝ)|) := by
        intro s _
        have herr_nn : 0 ≤ errS s := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        have h2M_pos : (0 : ℝ) < (2 ^ M : ℝ) := by positivity
        have hdiff : ((A_c.filter fun x => V x % 2 ^ M = s).card : ℝ) ≤
            (A_c.card : ℝ) / (2 ^ M : ℝ) +
            (1 / (2 ^ M : ℝ)) * |(2 ^ M : ℝ) * ((A_c.filter fun x => V x % 2 ^ M = s).card : ℝ) - (A_c.card : ℝ)| := by
          have h1 := le_abs_self ((2 ^ M : ℝ) * ((A_c.filter fun x => V x % 2 ^ M = s).card : ℝ) - (A_c.card : ℝ))
          have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / (2 ^ M : ℝ) by positivity)
          have h3 : (1 / (2 ^ M : ℝ)) * ((2 ^ M : ℝ) * ((A_c.filter fun x => V x % 2 ^ M = s).card : ℝ) - (A_c.card : ℝ)) =
              ((A_c.filter fun x => V x % 2 ^ M = s).card : ℝ) - (A_c.card : ℝ) / (2 ^ M : ℝ) := by
            field_simp [h2M_pos.ne']
          linarith
        have hmul := mul_le_mul_of_nonneg_right hdiff herr_nn
        have hcap := mul_le_mul_of_nonneg_left (herrS_le s)
          (show 0 ≤ (1 / (2 ^ M : ℝ)) * |(2 ^ M : ℝ) * ((A_c.filter fun x => V x % 2 ^ M = s).card : ℝ) - (A_c.card : ℝ)| by positivity)
        linarith
      calc
        ∑ s ∈ Finset.range (2 ^ M), ((A_c.filter fun x => V x % 2 ^ M = s).card : ℝ) * errS s
          ≤ ∑ s ∈ Finset.range (2 ^ M), (((A_c.card : ℝ) / (2 ^ M : ℝ)) * errS s +
              2 * (2 ^ m_out : ℝ) * (B_c.card : ℝ) *
                ((1 / (2 ^ M : ℝ)) * |(2 ^ M : ℝ) * ((A_c.filter fun x => V x % 2 ^ M = s).card : ℝ) - (A_c.card : ℝ)|)) :=
            Finset.sum_le_sum hterm
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    let B_fin : Finset (Fin (2 ^ n)) := B_c.attach.image (fun y => ⟨y.1, hB_lt y.1 y.2⟩)
    have hB_fin_card : B_fin.card = B_c.card := by
      rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)), Finset.card_attach]
    have hB_fin_ne : B_fin.Nonempty := Finset.card_pos.mp (hB_fin_card.symm ▸ Finset.card_pos.mpr hBne)
    let toY4 (y : ℕ) : Fin (d_y4 + 1) → BinField k₂ :=
      fun i => binFieldOfNat k₂ ((((y / 2 ^ shift) % 2 ^ (4 * d)) / 2 ^ (i.val * L₂)) % 2 ^ L₂)
    let μ_Y : FinDist (Fin (d_y4 + 1) → BinField k₂) :=
      (FinDist.uniform B_fin hB_fin_ne).map (fun y => toY4 y.val)
    let k_Y : ℝ := -Real.logb 2 ((2 ^ (n - 4 * d) : ℝ) / (B_c.card : ℝ))
    have h2kY : (2 : ℝ) ^ (-k_Y) = (2 ^ (n - 4 * d) : ℝ) / (B_c.card : ℝ) := by
      dsimp only [k_Y]; rw [neg_neg, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    have htoY4_eq : ∀ u v, toY4 u = toY4 v ↔ (u / 2 ^ shift) % 2 ^ (4 * d) = (v / 2 ^ shift) % 2 ^ (4 * d) := by
      intro u v
      constructor
      · intro h
        refine chunk_vec_inj hL₂_pos (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity)) (fun i => ?_)
        have hi := congrArg (natOfBinField k₂) (congrFun h i)
        dsimp only [toY4] at hi
        rwa [natOfBinField_binFieldOfNat, natOfBinField_binFieldOfNat, Nat.mod_mod, Nat.mod_mod] at hi
      · intro h; funext i; dsimp only [toY4]; rw [h]
    have hμY_ent : μ_Y.HasMinEntropy k_Y := by
      intro v
      rw [h2kY]
      dsimp only [μ_Y, FinDist.map, FinDist.uniform]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        hB_fin_card, mul_one_div]
      refine div_le_div_of_nonneg_right ?_ hB_pos.le
      by_cases hne : ((Finset.univ.filter fun b : Fin (2 ^ n) => toY4 b.val = v).filter fun b => b ∈ B_fin).Nonempty
      · obtain ⟨b₀, hb₀⟩ := hne
        have hv0 : toY4 b₀.val = v := (Finset.mem_filter.mp (Finset.mem_filter.mp hb₀).1).2
        have hcard_le : ((Finset.univ.filter fun b : Fin (2 ^ n) => toY4 b.val = v).filter fun b => b ∈ B_fin).card ≤
            (B_c.filter fun y => (y / 2 ^ shift) % 2 ^ (4 * d) = (b₀.val / 2 ^ shift) % 2 ^ (4 * d)).card := by
          refine Finset.card_le_card_of_injOn Fin.val (fun b hb => ?_) (fun a _ b _ h => Fin.ext h)
          have hb1 := Finset.mem_filter.mp hb
          have hbB : b.val ∈ B_c := by
            obtain ⟨y, _, hyv⟩ := Finset.mem_image.mp hb1.2
            have : b.val = y.1 := (congrArg Fin.val hyv).symm
            rw [this]; exact y.2
          have hveq : toY4 b.val = toY4 b₀.val := (Finset.mem_filter.mp hb1.1).2.trans hv0.symm
          simp only [Finset.mem_coe, Finset.mem_filter]
          exact ⟨hbB, (htoY4_eq b.val b₀.val).mp hveq⟩
        have hfib := slice_fiber_card_le B_c n shift (4 * d) ((b₀.val / 2 ^ shift) % 2 ^ (4 * d)) hB_lt hsw
        exact_mod_cast hcard_le.trans hfib
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        positivity
    have hext_tvd := binFieldTruncExt_strongExt k₂ m_out d_y4 hm μ_Y k_Y hμY_ent
    rw [h2kY] at hext_tvd
    let extAlg := fieldTruncPolyAffineExt (d := d_y4) (binFieldTrunc k₂ m_out hm)
    let seedEquiv : Fin (2 ^ M) ≃ BinField k₂ × (BinField k₂ × BinField k₂) :=
      { toFun := fun s =>
          (binFieldOfNat k₂ (s.val % 2 ^ L₂),
            (binFieldOfNat k₂ ((s.val / 2 ^ L₂) % 2 ^ L₂),
             binFieldOfNat k₂ ((s.val / 2 ^ (2 * L₂)) % 2 ^ L₂)))
        invFun := fun p =>
          ⟨natOfBinField k₂ p.1 + 2 ^ L₂ * (natOfBinField k₂ p.2.1 + 2 ^ L₂ * natOfBinField k₂ p.2.2), by
            have h1 : natOfBinField k₂ p.1 < 2 ^ L₂ := natOfBinField_lt k₂ p.1
            have h2 : natOfBinField k₂ p.2.1 < 2 ^ L₂ := natOfBinField_lt k₂ p.2.1
            have h3 : natOfBinField k₂ p.2.2 < 2 ^ L₂ := natOfBinField_lt k₂ p.2.2
            have hpow3 : 2 ^ M = 2 ^ L₂ * (2 ^ L₂ * 2 ^ L₂) := by
              have : M = L₂ + (L₂ + L₂) := by omega
              rw [this, pow_add, pow_add]
            rw [hpow3]
            have h23 : natOfBinField k₂ p.2.1 + 2 ^ L₂ * natOfBinField k₂ p.2.2 < 2 ^ L₂ * 2 ^ L₂ := by
              have : 2 ^ L₂ * (natOfBinField k₂ p.2.2 + 1) ≤ 2 ^ L₂ * 2 ^ L₂ := Nat.mul_le_mul_left _ h3
              rw [mul_add, mul_one] at this; omega
            have : 2 ^ L₂ * (natOfBinField k₂ p.2.1 + 2 ^ L₂ * natOfBinField k₂ p.2.2 + 1) ≤
                2 ^ L₂ * (2 ^ L₂ * 2 ^ L₂) := Nat.mul_le_mul_left _ h23
            rw [mul_add, mul_one] at this; omega⟩
        left_inv := fun s => by
          apply Fin.ext; dsimp only
          rw [natOfBinField_binFieldOfNat, natOfBinField_binFieldOfNat, natOfBinField_binFieldOfNat,
            Nat.mod_mod, Nat.mod_mod, Nat.mod_mod]
          have hhi : s.val / 2 ^ (2 * L₂) < 2 ^ L₂ := by
            rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
            have : L₂ + 2 * L₂ = M := by omega
            rw [this]; exact s.isLt
          rw [Nat.mod_eq_of_lt hhi]
          have h2 : (s.val / 2 ^ L₂) / 2 ^ L₂ = s.val / 2 ^ (2 * L₂) := by
            rw [Nat.div_div_eq_div_mul, ← pow_add, two_mul]
          rw [← h2, Nat.mod_add_div, Nat.mod_add_div]
        right_inv := fun ⟨r, a, b⟩ => by
          dsimp only
          have hr := natOfBinField_lt k₂ r
          have ha := natOfBinField_lt k₂ a
          have hb := natOfBinField_lt k₂ b
          have h1 : (natOfBinField k₂ r + 2 ^ L₂ * (natOfBinField k₂ a + 2 ^ L₂ * natOfBinField k₂ b)) % 2 ^ L₂ =
              natOfBinField k₂ r := by
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
          have h2 : (natOfBinField k₂ r + 2 ^ L₂ * (natOfBinField k₂ a + 2 ^ L₂ * natOfBinField k₂ b)) / 2 ^ L₂ =
              natOfBinField k₂ a + 2 ^ L₂ * natOfBinField k₂ b := by
            rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hr, zero_add]
          have h3 : (natOfBinField k₂ a + 2 ^ L₂ * natOfBinField k₂ b) % 2 ^ L₂ = natOfBinField k₂ a := by
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
          have h4 : (natOfBinField k₂ r + 2 ^ L₂ * (natOfBinField k₂ a + 2 ^ L₂ * natOfBinField k₂ b)) / 2 ^ (2 * L₂) =
              natOfBinField k₂ b := by
            have : 2 ^ (2 * L₂) = 2 ^ L₂ * 2 ^ L₂ := by rw [two_mul, pow_add]
            rw [this, ← Nat.div_div_eq_div_mul, h2, Nat.add_mul_div_left _ _ (by positivity),
              Nat.div_eq_of_lt ha, zero_add]
          rw [h1, h2, h3, h4, Nat.mod_eq_of_lt hb, binFieldOfNat_natOfBinField,
            binFieldOfNat_natOfBinField, binFieldOfNat_natOfBinField] }
    let outEquiv : Fin (2 ^ m_out) ≃ (Fin m_out → ZMod 2) :=
      { toFun := fun w i => if w.val.testBit i.val then 1 else 0
        invFun := fun v => ⟨natOfBits v, natOfBits_lt v⟩
        left_inv := fun w => by
          apply Fin.ext; dsimp only
          apply Nat.eq_of_testBit_eq; intro j
          rw [natOfBits_testBit]
          by_cases hj : j < m_out
          · rw [dif_pos hj]; cases w.val.testBit j <;> rfl
          · rw [dif_neg hj]; exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) (by omega)))).symm
        right_inv := fun v => by
          funext i; dsimp only
          rw [natOfBits_testBit, dif_pos i.isLt]
          generalize v i = c
          fin_cases c <;> rfl }
    have hcard_seed : Fintype.card (BinField k₂ × (BinField k₂ × BinField k₂)) = 2 ^ M := by
      have := Fintype.card_congr seedEquiv; simpa using this.symm
    have hcard_out : Fintype.card (Fin m_out → ZMod 2) = 2 ^ m_out := by
      have := Fintype.card_congr outEquiv; simp [this.symm]
    have hsum_err_eq : ∑ s ∈ Finset.range (2 ^ M), errS s =
        2 * (2 ^ M : ℝ) * (B_c.card : ℝ) * (2 ^ m_out : ℝ) *
          FinDist.tvd (strongExtDist μ_Y extAlg) FinDist.univUniform := by
      unfold FinDist.tvd
      rw [Fintype.sum_prod_type]
      have heq_sum : ∑ s : BinField k₂ × (BinField k₂ × BinField k₂), ∑ y : Fin m_out → ZMod 2,
          |(strongExtDist μ_Y extAlg).prob (s, y) - (FinDist.univUniform (α := _ × _)).prob (s, y)| =
          ∑ s : Fin (2 ^ M), ∑ w : Fin (2 ^ m_out),
            |(strongExtDist μ_Y extAlg).prob (seedEquiv s, outEquiv w) -
              (1 : ℝ) / ((2 ^ M : ℝ) * (2 ^ m_out : ℝ))| := by
        rw [← Equiv.sum_comp seedEquiv]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [← Equiv.sum_comp outEquiv]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        congr 2
        change (1 : ℝ) / (Fintype.card ((BinField k₂ × (BinField k₂ × BinField k₂)) × (Fin m_out → ZMod 2)) : ℝ) = _
        rw [Fintype.card_prod, hcard_seed, hcard_out]
        push_cast; rfl
      rw [heq_sum]
      have hprob_cell : ∀ (s : Fin (2 ^ M)) (w : Fin (2 ^ m_out)),
          (strongExtDist μ_Y extAlg).prob (seedEquiv s, outEquiv w) =
            ((B_c.filter fun y => W_s s.val y = w.val).card : ℝ) / ((2 ^ M : ℝ) * (B_c.card : ℝ)) := by
        intro s w
        rw [strongExtDist_prob, hcard_seed]
        have hμ_prob : ∀ v, μ_Y.prob v = ((B_c.filter fun y => toY4 y = v).card : ℝ) / (B_c.card : ℝ) := by
          intro v
          dsimp only [μ_Y, FinDist.map, FinDist.uniform]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            hB_fin_card, mul_one_div]
          congr 2
          refine Finset.card_bij (fun b _ => b.val) (fun b hb => ?_) (fun a _ b _ h => Fin.ext h) (fun y hy => ?_)
          · have hb1 := Finset.mem_filter.mp hb
            have hb2 := Finset.mem_filter.mp hb1.1
            obtain ⟨y, _, hyv⟩ := Finset.mem_image.mp hb1.2
            have hval : b.val = y.1 := (congrArg Fin.val hyv).symm
            rw [Finset.mem_filter]; exact ⟨hval ▸ y.2, hb2.2⟩
          · obtain ⟨hyB, hyv⟩ := Finset.mem_filter.mp hy
            refine ⟨⟨y, hB_lt y hyB⟩, ?_, rfl⟩
            rw [Finset.mem_filter, Finset.mem_filter]
            exact ⟨⟨Finset.mem_univ _, hyv⟩, Finset.mem_image.mpr ⟨⟨y, hyB⟩, Finset.mem_attach _ _, rfl⟩⟩
        simp_rw [hμ_prob]
        rw [← Finset.sum_div]
        have hnat : ∑ x ∈ Finset.univ.filter (fun x => extAlg (seedEquiv s) x = outEquiv w),
            (B_c.filter fun y => toY4 y = x).card =
            (B_c.filter fun y => W_s s.val y = w.val).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext y; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            have hW_iff : extAlg (seedEquiv s) (toY4 y) = outEquiv w ↔ W_s s.val y = w.val := by
              have hnatW : natOfBits (extAlg (seedEquiv s) (toY4 y)) = W_s s.val y :=
                (gf2TruncExt_eq_natOfBits k₂ d_y4 m_out hm _ _ _ _).symm
              have hnatOut : natOfBits (outEquiv w) = w.val := congrArg Fin.val (outEquiv.left_inv w)
              constructor
              · intro h
                have h1 := congrArg natOfBits h
                rwa [hnatW, hnatOut] at h1
              · intro h
                apply outEquiv.symm.injective
                apply Fin.ext
                change natOfBits (extAlg (seedEquiv s) (toY4 y)) = natOfBits (outEquiv w)
                rw [hnatW, hnatOut, h]
            exact ⟨fun ⟨x, hx, hyB, hxy⟩ => ⟨hyB, hW_iff.mp (hxy.symm ▸ hx)⟩,
              fun ⟨hyB, hW⟩ => ⟨toY4 y, hW_iff.mpr hW, hyB, rfl⟩⟩
          · intro x₁ _ x₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]; intro y hy₁ hy₂
            exact hne ((Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2)
        have hnatR : ∑ x ∈ Finset.univ.filter (fun x => extAlg (seedEquiv s) x = outEquiv w),
            ((B_c.filter fun y => toY4 y = x).card : ℝ) = ((B_c.filter fun y => W_s s.val y = w.val).card : ℝ) := by
          exact_mod_cast hnat
        rw [hnatR]
        have h2M_pos : (0 : ℝ) < (2 ^ M : ℝ) := by positivity
        push_cast
        field_simp [h2M_pos.ne', hB_pos.ne']
      simp_rw [hprob_cell]
      rw [← Fin.sum_univ_eq_sum_range]
      have hscale : (2 * (2 ^ M : ℝ) * (B_c.card : ℝ) * (2 ^ m_out : ℝ)) * (1 / 2 : ℝ) =
          (2 ^ M : ℝ) * (B_c.card : ℝ) * (2 ^ m_out : ℝ) := by ring
      rw [← mul_assoc, hscale, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      dsimp only [errS]
      rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      have hD_pos : (0 : ℝ) < (2 ^ M : ℝ) * (B_c.card : ℝ) * (2 ^ m_out : ℝ) := by positivity
      rw [← abs_of_pos hD_pos, ← abs_mul]
      congr 1
      have h2M_ne : (2 ^ M : ℝ) ≠ 0 := by positivity
      have h2m_ne : (2 ^ m_out : ℝ) ≠ 0 := by positivity
      field_simp [h2M_ne, h2m_ne, hB_pos.ne']
    have hproj := proj_seed_l1_le h3L hV
    have hmain1 : ((A_c.card : ℝ) / (2 ^ M : ℝ)) * (∑ s ∈ Finset.range (2 ^ M), errS s) ≤
        2 * (A_c.card : ℝ) * (B_c.card : ℝ) * (2 ^ m_out : ℝ) *
          ((1 / 2 : ℝ) * Real.sqrt ((2 ^ m_out : ℝ) *
            (((2 ^ (n - 4 * d) : ℝ) / (B_c.card : ℝ)) + (d_y4 : ℝ) / (2 ^ L₂ : ℝ)))) := by
      rw [hsum_err_eq]
      have h2M_ne : (2 ^ M : ℝ) ≠ 0 := by positivity
      have hsimp : ((A_c.card : ℝ) / (2 ^ M : ℝ)) *
          (2 * (2 ^ M : ℝ) * (B_c.card : ℝ) * (2 ^ m_out : ℝ) *
            FinDist.tvd (strongExtDist μ_Y extAlg) FinDist.univUniform) =
          2 * (A_c.card : ℝ) * (B_c.card : ℝ) * (2 ^ m_out : ℝ) *
            FinDist.tvd (strongExtDist μ_Y extAlg) FinDist.univUniform := by
        field_simp [h2M_ne]
      rw [hsimp]
      exact mul_le_mul_of_nonneg_left hext_tvd (by positivity)
    have hmain2 :
        2 * (2 ^ m_out : ℝ) * (B_c.card : ℝ) *
          ((1 / (2 ^ M : ℝ)) * ∑ s ∈ Finset.range (2 ^ M),
            |(2 ^ M : ℝ) * ((A_c.filter fun x => V x % 2 ^ M = s).card : ℝ) - (A_c.card : ℝ)|) ≤
        2 * (2 ^ m_out : ℝ) * (B_c.card : ℝ) *
          ((1 / (2 ^ m_acb : ℝ)) * ∑ v ∈ Finset.range (2 ^ m_acb),
            |(2 ^ m_acb : ℝ) * ((A_c.filter fun x => V x = v).card : ℝ) - (A_c.card : ℝ)|) :=
      mul_le_mul_of_nonneg_left hproj (by positivity)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hBne]
    simp

end LeafA

end

-- ===== LeafA_Security.lean =====
section


open scoped BigOperators
open Finset Filter Erdos78CZ16

namespace LeafA

lemma pack2_lt {a b M₁ M₂ : ℕ} (ha : a < M₁) (hb : b < M₂) :
    a + M₁ * b < M₁ * M₂ := by
  have h1 : M₁ * (b + 1) ≤ M₁ * M₂ := Nat.mul_le_mul_left M₁ hb
  rw [mul_add, mul_one] at h1
  omega

lemma pack2_inj {a₁ b₁ a₂ b₂ M₁ : ℕ} (ha₁ : a₁ < M₁) (ha₂ : a₂ < M₁)
    (h : a₁ + M₁ * b₁ = a₂ + M₁ * b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hM₁ : 0 < M₁ := Nat.zero_lt_of_lt ha₁
  have ha : a₁ = a₂ := by
    have := congrArg (· % M₁) h
    rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha₁, Nat.mod_eq_of_lt ha₂] at this
  have hb : b₁ = b₂ := by
    have := congrArg (· / M₁) h
    rwa [Nat.add_mul_div_left _ _ hM₁, Nat.add_mul_div_left _ _ hM₁,
      Nat.div_eq_of_lt ha₁, Nat.div_eq_of_lt ha₂, zero_add, zero_add] at this
  exact ⟨ha, hb⟩

set_option maxHeartbeats 800000 in
lemma good_cell_nmErrSum_le {n d k₂ m_acb m_out shift τ : ℕ}
    (h3L : 3 * bfWidth k₂ ≤ m_acb) (hm : m_out ≤ bfWidth k₂) (hsw : shift + 4 * d ≤ n)
    (A_c B_c : Finset ℕ) (hB_lt : ∀ y ∈ B_c, y < 2 ^ n)
    (y3 y3' : ℕ → ℕ) (hy3 : ∀ y ∈ B_c, y3 y < 2 ^ d) (hy3' : ∀ y ∈ B_c, y3' y < 2 ^ d)
    (V_of V'_of : ℕ → ℕ → ℕ) -- `V_of r x` and `V'_of r x`, depending on `r = y3 + 2^d * y3'`
    (hV_lt : ∀ r < 2 ^ (2 * d), ∀ x ∈ A_c, V_of r x < 2 ^ m_acb)
    (hV'_lt : ∀ r < 2 ^ (2 * d), ∀ x ∈ A_c, V'_of r x < 2 ^ m_acb)
    (g : ℕ → ℕ)
    (eps_acb delta_ext : ℝ) (hdelta_nn : 0 ≤ delta_ext)
    (hacb :
      ∑ y ∈ B_c, ∑ v' ∈ Finset.range (2 ^ m_acb), ∑ v ∈ Finset.range (2 ^ m_acb),
        |(2 ^ m_acb : ℝ) *
            ((A_c.filter fun x => V_of (y3 y + 2 ^ d * y3' y) x = v ∧ V'_of (y3 y + 2 ^ d * y3' y) x = v').card : ℝ) -
          ((A_c.filter fun x => V'_of (y3 y + 2 ^ d * y3' y) x = v').card : ℝ)| ≤
        2 * (A_c.card : ℝ) * (B_c.card : ℝ) * (2 ^ m_acb : ℝ) * eps_acb)
    (hdelta_ext : ∀ (S : Finset ℕ), S ⊆ B_c →
      ((B_c.card : ℝ) / ((2 ^ (2 * d + m_out + 2 * τ) : ℕ) : ℝ)) ≤ (S.card : ℝ) →
      (1 / 2 : ℝ) * Real.sqrt ((2 ^ m_out : ℝ) *
        (((2 ^ (n - 4 * d) : ℝ) / (S.card : ℝ)) + (((4 * d) / bfWidth k₂ : ℕ) : ℝ) / (2 ^ bfWidth k₂ : ℝ))) ≤
      delta_ext) :
    let L₂ := bfWidth k₂
    let d_y4 := (4 * d) / L₂
    let extOf (v y : ℕ) : ℕ :=
      gf2TruncExt k₂ d_y4 m_out (v % 2 ^ L₂) ((v / 2 ^ L₂) % 2 ^ L₂) ((v / 2 ^ (2 * L₂)) % 2 ^ L₂)
        ((y / 2 ^ shift) % 2 ^ (4 * d))
    let W (x y : ℕ) : ℕ := extOf (V_of (y3 y + 2 ^ d * y3' y) x) y
    let W' (x y : ℕ) : ℕ := extOf (V'_of (y3 y + 2 ^ d * y3' y) x) (g y)
    nmErrSum A_c B_c W W' m_out ≤
      2 * (A_c.card : ℝ) * (B_c.card : ℝ) * (2 ^ m_out : ℝ) *
        (2 / (2 ^ τ : ℝ) + delta_ext + 2 * eps_acb) := by
  classical
  set L₂ := bfWidth k₂
  set d_y4 := (4 * d) / L₂
  let extOf (v y : ℕ) : ℕ :=
    gf2TruncExt k₂ d_y4 m_out (v % 2 ^ L₂) ((v / 2 ^ L₂) % 2 ^ L₂) ((v / 2 ^ (2 * L₂)) % 2 ^ L₂)
      ((y / 2 ^ shift) % 2 ^ (4 * d))
  let rFn (y : ℕ) : ℕ := y3 y + 2 ^ d * y3' y
  let W (x y : ℕ) : ℕ := extOf (V_of (rFn y) x) y
  let W' (x y : ℕ) : ℕ := extOf (V'_of (rFn y) x) (g y)
  have hr_lt : ∀ y ∈ B_c, rFn y < 2 ^ (2 * d) := by
    intro y hy
    have hpow : 2 ^ (2 * d) = 2 ^ d * 2 ^ d := by rw [two_mul, pow_add]
    rw [hpow]
    exact pack2_lt (hy3 y hy) (hy3' y hy)
  have hW_lt : ∀ x y, W x y < 2 ^ m_out := fun _ _ => gf2TruncExt_lt _ _ _ _ _ _ _
  have hW'_lt : ∀ x y, W' x y < 2 ^ m_out := fun _ _ => gf2TruncExt_lt _ _ _ _ _ _ _
  have hpartR := nmErrSum_partition_right A_c B_c W W' m_out rFn (2 ^ (2 * d)) hr_lt
  let B_r (r : ℕ) : Finset ℕ := B_c.filter fun y => rFn y = r
  let acbRowErr (r : ℕ) : ℝ :=
    ∑ v' ∈ Finset.range (2 ^ m_acb), ∑ v ∈ Finset.range (2 ^ m_acb),
      |(2 ^ m_acb : ℝ) * ((A_c.filter fun x => V_of r x = v ∧ V'_of r x = v').card : ℝ) -
        ((A_c.filter fun x => V'_of r x = v').card : ℝ)|
  have hgood_r : ∀ r ∈ Finset.range (2 ^ (2 * d)),
      (B_c.card : ℝ) / (2 ^ (2 * d + τ) : ℝ) ≤ ((B_r r).card : ℝ) →
      nmErrSum A_c (B_r r) W W' m_out ≤
        2 * (A_c.card : ℝ) * ((B_r r).card : ℝ) * (2 ^ m_out : ℝ) * (1 / (2 ^ τ : ℝ) + delta_ext) +
        2 * (2 ^ m_out : ℝ) * ((B_r r).card : ℝ) * ((1 / (2 ^ m_acb : ℝ)) * acbRowErr r) := by
    intro r hr hBr_ge
    have hr_bound : r < 2 ^ (2 * d) := Finset.mem_range.mp hr
    rw [nmErrSum_partition_left A_c (B_r r) W W' m_out (V'_of r) (2 ^ m_acb) (hV'_lt r hr_bound)]
    have hper_v' : ∀ v' ∈ Finset.range (2 ^ m_acb),
        let A_v' := A_c.filter fun x => V'_of r x = v'
        nmErrSum A_v' (B_r r) W W' m_out ≤
          2 * (A_v'.card : ℝ) * ((B_r r).card : ℝ) * (2 ^ m_out : ℝ) * (1 / (2 ^ τ : ℝ) + delta_ext) +
          2 * (2 ^ m_out : ℝ) * ((B_r r).card : ℝ) *
            ((1 / (2 ^ m_acb : ℝ)) * ∑ v ∈ Finset.range (2 ^ m_acb),
              |(2 ^ m_acb : ℝ) * ((A_v'.filter fun x => V_of r x = v).card : ℝ) - (A_v'.card : ℝ)|) := by
      intro v' _
      dsimp only
      set A_v' := A_c.filter fun x => V'_of r x = v'
      unfold nmErrSum
      rw [Finset.sum_comm]
      let B_w' (w' : ℕ) : Finset ℕ := (B_r r).filter fun y => extOf v' (g y) = w'
      have hterm_rew : ∀ w' ∈ Finset.range (2 ^ m_out),
          ∑ x ∈ A_v', ∑ w ∈ Finset.range (2 ^ m_out),
            |(2 ^ m_out : ℝ) * (((B_r r).filter fun y => W x y = w ∧ W' x y = w').card : ℝ) -
              (((B_r r).filter fun y => W' x y = w').card : ℝ)| =
          ∑ x ∈ A_v', ∑ w ∈ Finset.range (2 ^ m_out),
            |(2 ^ m_out : ℝ) * (((B_w' w').filter fun y => extOf (V_of r x) y = w).card : ℝ) -
              ((B_w' w').card : ℝ)| := by
        intro w' _
        refine Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun w _ => ?_))
        have hxv' : V'_of r x = v' := (Finset.mem_filter.mp hx).2
        have hset1 : ((B_r r).filter fun y => W x y = w ∧ W' x y = w') =
            ((B_w' w').filter fun y => extOf (V_of r x) y = w) := by
          ext y; simp only [Finset.mem_filter, B_w', B_r, W, W']
          constructor
          · rintro ⟨⟨hyB, hry⟩, h1, h2⟩
            rw [hry] at h1 h2
            rw [hxv'] at h2
            exact ⟨⟨⟨hyB, hry⟩, h2⟩, h1⟩
          · rintro ⟨⟨⟨hyB, hry⟩, h2⟩, h1⟩
            exact ⟨⟨hyB, hry⟩, by rwa [hry], by rwa [hry, hxv']⟩
        have hset2 : ((B_r r).filter fun y => W' x y = w') = B_w' w' := by
          ext y; simp only [Finset.mem_filter, B_w', B_r, W']
          constructor
          · rintro ⟨⟨hyB, hry⟩, h2⟩; rw [hry, hxv'] at h2; exact ⟨⟨hyB, hry⟩, h2⟩
          · rintro ⟨⟨hyB, hry⟩, h2⟩; exact ⟨⟨hyB, hry⟩, by rwa [hry, hxv']⟩
        rw [hset1, hset2]
      rw [Finset.sum_congr rfl hterm_rew]
      let thresh : ℝ := ((B_r r).card : ℝ) / (2 ^ (m_out + τ) : ℝ)
      let smallW := (Finset.range (2 ^ m_out)).filter (fun w' => ((B_w' w').card : ℝ) < thresh)
      let goodW := (Finset.range (2 ^ m_out)).filter (fun w' => ¬ ((B_w' w').card : ℝ) < thresh)
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 ^ m_out))
        (fun w' => ((B_w' w').card : ℝ) < thresh)]
      have hsmall_sum : ∑ w' ∈ smallW,
          ∑ x ∈ A_v', ∑ w ∈ Finset.range (2 ^ m_out),
            |(2 ^ m_out : ℝ) * (((B_w' w').filter fun y => extOf (V_of r x) y = w).card : ℝ) -
              ((B_w' w').card : ℝ)| ≤
          2 * (A_v'.card : ℝ) * ((B_r r).card : ℝ) * (2 ^ m_out : ℝ) * (1 / (2 ^ τ : ℝ)) := by
        have htriv : ∀ w' ∈ smallW,
            ∑ x ∈ A_v', ∑ w ∈ Finset.range (2 ^ m_out),
              |(2 ^ m_out : ℝ) * (((B_w' w').filter fun y => extOf (V_of r x) y = w).card : ℝ) -
                ((B_w' w').card : ℝ)| ≤ 2 * (A_v'.card : ℝ) * ((B_w' w').card : ℝ) * (2 ^ m_out : ℝ) := by
          intro w' _
          have h1 : ∀ x ∈ A_v', ∑ w ∈ Finset.range (2 ^ m_out),
              |(2 ^ m_out : ℝ) * (((B_w' w').filter fun y => extOf (V_of r x) y = w).card : ℝ) -
                ((B_w' w').card : ℝ)| ≤ 2 * ((B_w' w').card : ℝ) * (2 ^ m_out : ℝ) := by
            intro x _
            calc
              ∑ w ∈ Finset.range (2 ^ m_out), _
                ≤ ∑ w ∈ Finset.range (2 ^ m_out),
                    ((2 ^ m_out : ℝ) * (((B_w' w').filter fun y => extOf (V_of r x) y = w).card : ℝ) + ((B_w' w').card : ℝ)) := by
                  refine Finset.sum_le_sum (fun w _ => ?_)
                  have ha : 0 ≤ (2 ^ m_out : ℝ) * (((B_w' w').filter fun y => extOf (V_of r x) y = w).card : ℝ) := by positivity
                  have hb : 0 ≤ ((B_w' w').card : ℝ) := by positivity
                  exact (abs_sub _ _).trans (by rw [abs_of_nonneg ha, abs_of_nonneg hb])
              _ = (2 ^ m_out : ℝ) * (∑ w ∈ Finset.range (2 ^ m_out), (((B_w' w').filter fun y => extOf (V_of r x) y = w).card : ℝ)) +
                  (2 ^ m_out : ℝ) * ((B_w' w').card : ℝ) := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                  push_cast; rfl
              _ = 2 * ((B_w' w').card : ℝ) * (2 ^ m_out : ℝ) := by
                  have hpart : ∑ w ∈ Finset.range (2 ^ m_out), ((B_w' w').filter fun y => extOf (V_of r x) y = w).card =
                      (B_w' w').card := by
                    rw [← Finset.card_biUnion]
                    · congr 1; ext y; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
                      exact ⟨fun ⟨_, _, hy, _⟩ => hy, fun hy => ⟨extOf (V_of r x) y, gf2TruncExt_lt _ _ _ _ _ _ _, hy, rfl⟩⟩
                    · intro w₁ _ w₂ _ hne
                      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro y hy₁ hy₂
                      exact hne ((Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2)
                  have hpartR : ∑ w ∈ Finset.range (2 ^ m_out), (((B_w' w').filter fun y => extOf (V_of r x) y = w).card : ℝ) =
                      ((B_w' w').card : ℝ) := by exact_mod_cast hpart
                  rw [hpartR]; ring
          calc
            ∑ x ∈ A_v', _ ≤ ∑ _x ∈ A_v', 2 * ((B_w' w').card : ℝ) * (2 ^ m_out : ℝ) := Finset.sum_le_sum h1
            _ = _ := by simp; ring
        calc
          ∑ w' ∈ smallW, _
            ≤ ∑ w' ∈ smallW, 2 * (A_v'.card : ℝ) * ((B_w' w').card : ℝ) * (2 ^ m_out : ℝ) := Finset.sum_le_sum htriv
          _ = 2 * (A_v'.card : ℝ) * (2 ^ m_out : ℝ) * ∑ w' ∈ smallW, ((B_w' w').card : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
          _ ≤ 2 * (A_v'.card : ℝ) * (2 ^ m_out : ℝ) * ((2 ^ m_out : ℝ) * thresh) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hsc := small_cell_sum_le_real (B_r r) (fun y => extOf v' (g y)) (2 ^ m_out) thresh (by positivity)
              simpa [smallW, B_w'] using hsc
          _ = 2 * (A_v'.card : ℝ) * ((B_r r).card : ℝ) * (2 ^ m_out : ℝ) * (1 / (2 ^ τ : ℝ)) := by
              dsimp only [thresh]
              rw [pow_add]
              have h2m_ne : (2 ^ m_out : ℝ) ≠ 0 := by positivity
              have h2t_ne : (2 ^ τ : ℝ) ≠ 0 := by positivity
              field_simp [h2m_ne, h2t_ne]
      have hgood_sum : ∑ w' ∈ goodW,
          ∑ x ∈ A_v', ∑ w ∈ Finset.range (2 ^ m_out),
            |(2 ^ m_out : ℝ) * (((B_w' w').filter fun y => extOf (V_of r x) y = w).card : ℝ) -
              ((B_w' w').card : ℝ)| ≤
          2 * (A_v'.card : ℝ) * ((B_r r).card : ℝ) * (2 ^ m_out : ℝ) * delta_ext +
          2 * (2 ^ m_out : ℝ) * ((B_r r).card : ℝ) *
            ((1 / (2 ^ m_acb : ℝ)) * ∑ v ∈ Finset.range (2 ^ m_acb),
              |(2 ^ m_acb : ℝ) * ((A_v'.filter fun x => V_of r x = v).card : ℝ) - (A_v'.card : ℝ)|) := by
        have hper_good : ∀ w' ∈ goodW,
            ∑ x ∈ A_v', ∑ w ∈ Finset.range (2 ^ m_out),
              |(2 ^ m_out : ℝ) * (((B_w' w').filter fun y => extOf (V_of r x) y = w).card : ℝ) -
                ((B_w' w').card : ℝ)| ≤
            ((B_w' w').card : ℝ) *
              (2 * (A_v'.card : ℝ) * (2 ^ m_out : ℝ) * delta_ext +
               2 * (2 ^ m_out : ℝ) *
                 ((1 / (2 ^ m_acb : ℝ)) * ∑ v ∈ Finset.range (2 ^ m_acb),
                   |(2 ^ m_acb : ℝ) * ((A_v'.filter fun x => V_of r x = v).card : ℝ) - (A_v'.card : ℝ)|)) := by
          intro w' hw'
          have hsubB : B_w' w' ⊆ B_c := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
          have hBw'_lt : ∀ y ∈ B_w' w', y < 2 ^ n := fun y hy => hB_lt y (hsubB hy)
          have hV_Av' : ∀ x ∈ A_v', V_of r x < 2 ^ m_acb := fun x hx =>
            hV_lt r hr_bound x (Finset.mem_filter.mp hx).1
          have hseed := seeded_ext_cell_bound (n := n) (d := d) (k₂ := k₂) (m_acb := m_acb)
            (m_out := m_out) (shift := shift) h3L hm hsw A_v' (B_w' w') hBw'_lt (V_of r) hV_Av'
          dsimp only at hseed
          have hge_thresh : thresh ≤ ((B_w' w').card : ℝ) := not_lt.mp (Finset.mem_filter.mp hw').2
          have hge_Bc : ((B_c.card : ℝ) / ((2 ^ (2 * d + m_out + 2 * τ) : ℕ) : ℝ)) ≤ ((B_w' w').card : ℝ) := by
            have h1 : ((B_c.card : ℝ) / (2 ^ (2 * d + τ) : ℝ)) / (2 ^ (m_out + τ) : ℝ) ≤ thresh :=
              div_le_div_of_nonneg_right hBr_ge (by positivity)
            have h2 : ((B_c.card : ℝ) / (2 ^ (2 * d + τ) : ℝ)) / (2 ^ (m_out + τ) : ℝ) =
                (B_c.card : ℝ) / ((2 ^ (2 * d + m_out + 2 * τ) : ℕ) : ℝ) := by
              rw [div_div, ← pow_add]
              have hexp : 2 * d + τ + (m_out + τ) = 2 * d + m_out + 2 * τ := by omega
              rw [hexp]; push_cast; rfl
            linarith
          have hde := hdelta_ext (B_w' w') hsubB hge_Bc
          have hterm1 : 2 * (A_v'.card : ℝ) * ((B_w' w').card : ℝ) * (2 ^ m_out : ℝ) *
              ((1 / 2 : ℝ) * Real.sqrt ((2 ^ m_out : ℝ) *
                (((2 ^ (n - 4 * d) : ℝ) / ((B_w' w').card : ℝ)) + ((4 * d / L₂ : ℕ) : ℝ) / (2 ^ L₂ : ℝ)))) ≤
              2 * (A_v'.card : ℝ) * ((B_w' w').card : ℝ) * (2 ^ m_out : ℝ) * delta_ext :=
            mul_le_mul_of_nonneg_left hde (by positivity)
          linarith
        have hsum_Bw' : ∑ w' ∈ goodW, ((B_w' w').card : ℝ) ≤ ((B_r r).card : ℝ) := by
          have hle : ∑ w' ∈ goodW, (B_w' w').card ≤ ∑ w' ∈ Finset.range (2 ^ m_out), (B_w' w').card :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          have heq : ∑ w' ∈ Finset.range (2 ^ m_out), (B_w' w').card = (B_r r).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext y; simp only [Finset.mem_biUnion, Finset.mem_range, B_w', Finset.mem_filter]
              exact ⟨fun ⟨_, _, hy, _⟩ => hy, fun hy => ⟨extOf v' (g y), gf2TruncExt_lt _ _ _ _ _ _ _, hy, rfl⟩⟩
            · intro w₁ _ w₂ _ hne
              dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro y hy₁ hy₂
              exact hne ((Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2)
          exact_mod_cast (hle.trans_eq heq)
        have hcoeff_nn : 0 ≤ 2 * (A_v'.card : ℝ) * (2 ^ m_out : ℝ) * delta_ext +
            2 * (2 ^ m_out : ℝ) *
              ((1 / (2 ^ m_acb : ℝ)) * ∑ v ∈ Finset.range (2 ^ m_acb),
                |(2 ^ m_acb : ℝ) * ((A_v'.filter fun x => V_of r x = v).card : ℝ) - (A_v'.card : ℝ)|) := by
          have hsum_nn : 0 ≤ ∑ v ∈ Finset.range (2 ^ m_acb),
              |(2 ^ m_acb : ℝ) * ((A_v'.filter fun x => V_of r x = v).card : ℝ) - (A_v'.card : ℝ)| :=
            Finset.sum_nonneg (fun _ _ => abs_nonneg _)
          positivity
        calc
          ∑ w' ∈ goodW, _
            ≤ ∑ w' ∈ goodW, ((B_w' w').card : ℝ) *
                (2 * (A_v'.card : ℝ) * (2 ^ m_out : ℝ) * delta_ext +
                 2 * (2 ^ m_out : ℝ) *
                   ((1 / (2 ^ m_acb : ℝ)) * ∑ v ∈ Finset.range (2 ^ m_acb),
                     |(2 ^ m_acb : ℝ) * ((A_v'.filter fun x => V_of r x = v).card : ℝ) - (A_v'.card : ℝ)|)) :=
              Finset.sum_le_sum hper_good
          _ = (∑ w' ∈ goodW, ((B_w' w').card : ℝ)) *
                (2 * (A_v'.card : ℝ) * (2 ^ m_out : ℝ) * delta_ext +
                 2 * (2 ^ m_out : ℝ) *
                   ((1 / (2 ^ m_acb : ℝ)) * ∑ v ∈ Finset.range (2 ^ m_acb),
                     |(2 ^ m_acb : ℝ) * ((A_v'.filter fun x => V_of r x = v).card : ℝ) - (A_v'.card : ℝ)|)) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ ((B_r r).card : ℝ) *
                (2 * (A_v'.card : ℝ) * (2 ^ m_out : ℝ) * delta_ext +
                 2 * (2 ^ m_out : ℝ) *
                   ((1 / (2 ^ m_acb : ℝ)) * ∑ v ∈ Finset.range (2 ^ m_acb),
                     |(2 ^ m_acb : ℝ) * ((A_v'.filter fun x => V_of r x = v).card : ℝ) - (A_v'.card : ℝ)|)) :=
              mul_le_mul_of_nonneg_right hsum_Bw' hcoeff_nn
          _ = _ := by ring
      linarith
    have hsum_Av' : ∑ v' ∈ Finset.range (2 ^ m_acb), ((A_c.filter fun x => V'_of r x = v').card : ℝ) = (A_c.card : ℝ) := by
      have hnat : ∑ v' ∈ Finset.range (2 ^ m_acb), (A_c.filter fun x => V'_of r x = v').card = A_c.card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
          exact ⟨fun ⟨_, _, hx, _⟩ => hx, fun hx => ⟨V'_of r x, hV'_lt r hr_bound x hx, hx, rfl⟩⟩
        · intro v₁ _ v₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx₁ hx₂
          exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
      exact_mod_cast hnat
    have hfilter_eq : ∀ v' v,
        ((A_c.filter fun x => V'_of r x = v').filter fun x => V_of r x = v) =
        (A_c.filter fun x => V_of r x = v ∧ V'_of r x = v') := by
      intro v' v; ext x; simp only [Finset.mem_filter]; tauto
    calc
      ∑ v' ∈ Finset.range (2 ^ m_acb), nmErrSum (A_c.filter fun x => V'_of r x = v') (B_r r) W W' m_out
        ≤ ∑ v' ∈ Finset.range (2 ^ m_acb),
            (2 * ((A_c.filter fun x => V'_of r x = v').card : ℝ) * ((B_r r).card : ℝ) * (2 ^ m_out : ℝ) *
                (1 / (2 ^ τ : ℝ) + delta_ext) +
             2 * (2 ^ m_out : ℝ) * ((B_r r).card : ℝ) *
               ((1 / (2 ^ m_acb : ℝ)) * ∑ v ∈ Finset.range (2 ^ m_acb),
                 |(2 ^ m_acb : ℝ) * (((A_c.filter fun x => V'_of r x = v').filter fun x => V_of r x = v).card : ℝ) -
                   ((A_c.filter fun x => V'_of r x = v').card : ℝ)|)) :=
          Finset.sum_le_sum hper_v'
      _ = 2 * (∑ v' ∈ Finset.range (2 ^ m_acb), ((A_c.filter fun x => V'_of r x = v').card : ℝ)) *
            ((B_r r).card : ℝ) * (2 ^ m_out : ℝ) * (1 / (2 ^ τ : ℝ) + delta_ext) +
          2 * (2 ^ m_out : ℝ) * ((B_r r).card : ℝ) * ((1 / (2 ^ m_acb : ℝ)) * acbRowErr r) := by
          rw [Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          · rw [← Finset.mul_sum, ← Finset.mul_sum]
            congr 2
            refine Finset.sum_congr rfl (fun v' _ => Finset.sum_congr rfl (fun v _ => by rw [hfilter_eq]))
      _ = _ := by rw [hsum_Av']
  let threshR : ℝ := (B_c.card : ℝ) / (2 ^ (2 * d + τ) : ℝ)
  let smallR := (Finset.range (2 ^ (2 * d))).filter (fun r => ((B_r r).card : ℝ) < threshR)
  let goodR := (Finset.range (2 ^ (2 * d))).filter (fun r => ¬ ((B_r r).card : ℝ) < threshR)
  have hsplitR : ∑ r ∈ Finset.range (2 ^ (2 * d)), nmErrSum A_c (B_r r) W W' m_out =
      (∑ r ∈ smallR, nmErrSum A_c (B_r r) W W' m_out) +
      (∑ r ∈ goodR, nmErrSum A_c (B_r r) W W' m_out) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hsmallR_le : ∑ r ∈ smallR, nmErrSum A_c (B_r r) W W' m_out ≤
      2 * (A_c.card : ℝ) * (B_c.card : ℝ) * (2 ^ m_out : ℝ) * (1 / (2 ^ τ : ℝ)) := by
    calc
      ∑ r ∈ smallR, nmErrSum A_c (B_r r) W W' m_out
        ≤ ∑ r ∈ smallR, 2 * (A_c.card : ℝ) * ((B_r r).card : ℝ) * (2 ^ m_out : ℝ) :=
          Finset.sum_le_sum (fun r _ => nmErrSum_le_trivial A_c (B_r r) W W' m_out
            (fun x _ y _ => hW_lt x y) (fun x _ y _ => hW'_lt x y))
      _ = 2 * (A_c.card : ℝ) * (2 ^ m_out : ℝ) * ∑ r ∈ smallR, ((B_r r).card : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      _ ≤ 2 * (A_c.card : ℝ) * (2 ^ m_out : ℝ) * ((2 ^ (2 * d) : ℝ) * threshR) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsc := small_cell_sum_le_real B_c rFn (2 ^ (2 * d)) threshR (by positivity)
          simpa [smallR, B_r] using hsc
      _ = 2 * (A_c.card : ℝ) * (B_c.card : ℝ) * (2 ^ m_out : ℝ) * (1 / (2 ^ τ : ℝ)) := by
          dsimp only [threshR]; rw [pow_add]
          have h1 : (2 ^ (2 * d) : ℝ) ≠ 0 := by positivity
          have h2 : (2 ^ τ : ℝ) ≠ 0 := by positivity
          field_simp [h1, h2]
  have hsum_Br_le : ∑ r ∈ goodR, ((B_r r).card : ℝ) ≤ (B_c.card : ℝ) := by
    have hle : ∑ r ∈ goodR, (B_r r).card ≤ ∑ r ∈ Finset.range (2 ^ (2 * d)), (B_r r).card :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have heq : ∑ r ∈ Finset.range (2 ^ (2 * d)), (B_r r).card = B_c.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext y; simp only [Finset.mem_biUnion, Finset.mem_range, B_r, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hy, _⟩ => hy, fun hy => ⟨rFn y, hr_lt y hy, hy, rfl⟩⟩
      · intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro y hy₁ hy₂
        exact hne ((Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2)
    exact_mod_cast (hle.trans_eq heq)
  have hacb_group : ∑ r ∈ goodR, ((B_r r).card : ℝ) * acbRowErr r ≤
      2 * (A_c.card : ℝ) * (B_c.card : ℝ) * (2 ^ m_acb : ℝ) * eps_acb := by
    have hle1 : ∑ r ∈ goodR, ((B_r r).card : ℝ) * acbRowErr r ≤
        ∑ r ∈ Finset.range (2 ^ (2 * d)), ((B_r r).card : ℝ) * acbRowErr r :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun r _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
    have heq : ∑ r ∈ Finset.range (2 ^ (2 * d)), ((B_r r).card : ℝ) * acbRowErr r =
        ∑ y ∈ B_c, acbRowErr (rFn y) := by
      have hU : B_c = (Finset.range (2 ^ (2 * d))).biUnion (fun r => B_r r) := by
        ext y; simp only [Finset.mem_biUnion, Finset.mem_range, B_r, Finset.mem_filter]
        exact ⟨fun hy => ⟨rFn y, hr_lt y hy, hy, rfl⟩, fun ⟨_, _, hy, _⟩ => hy⟩
      conv_rhs => rw [hU]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl (fun r _ => ?_)
        have hconst : ∑ y ∈ B_r r, acbRowErr (rFn y) = ∑ _y ∈ B_r r, acbRowErr r :=
          Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2])
        rw [hconst, Finset.sum_const, nsmul_eq_mul]
      · intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro y hy₁ hy₂
        exact hne ((Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2)
    exact hle1.trans (heq.trans_le hacb)
  have hgoodR_le : ∑ r ∈ goodR, nmErrSum A_c (B_r r) W W' m_out ≤
      2 * (A_c.card : ℝ) * (B_c.card : ℝ) * (2 ^ m_out : ℝ) * (1 / (2 ^ τ : ℝ) + delta_ext) +
      2 * (A_c.card : ℝ) * (B_c.card : ℝ) * (2 ^ m_out : ℝ) * (2 * eps_acb) := by
    calc
      ∑ r ∈ goodR, nmErrSum A_c (B_r r) W W' m_out
        ≤ ∑ r ∈ goodR,
            (2 * (A_c.card : ℝ) * ((B_r r).card : ℝ) * (2 ^ m_out : ℝ) * (1 / (2 ^ τ : ℝ) + delta_ext) +
             2 * (2 ^ m_out : ℝ) * ((B_r r).card : ℝ) * ((1 / (2 ^ m_acb : ℝ)) * acbRowErr r)) :=
          Finset.sum_le_sum (fun r hr => hgood_r r (Finset.mem_filter.mp hr).1 (not_lt.mp (Finset.mem_filter.mp hr).2))
      _ = (∑ r ∈ goodR, ((B_r r).card : ℝ)) * (2 * (A_c.card : ℝ) * (2 ^ m_out : ℝ) * (1 / (2 ^ τ : ℝ) + delta_ext)) +
          2 * (2 ^ m_out : ℝ) * (1 / (2 ^ m_acb : ℝ)) * (∑ r ∈ goodR, ((B_r r).card : ℝ) * acbRowErr r) := by
          rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl (fun _ _ => by ring)
          · refine Finset.sum_congr rfl (fun _ _ => by ring)
      _ ≤ (B_c.card : ℝ) * (2 * (A_c.card : ℝ) * (2 ^ m_out : ℝ) * (1 / (2 ^ τ : ℝ) + delta_ext)) +
          2 * (2 ^ m_out : ℝ) * (1 / (2 ^ m_acb : ℝ)) *
            (2 * (A_c.card : ℝ) * (B_c.card : ℝ) * (2 ^ m_acb : ℝ) * eps_acb) := by
          have h1 := mul_le_mul_of_nonneg_right hsum_Br_le
            (show 0 ≤ 2 * (A_c.card : ℝ) * (2 ^ m_out : ℝ) * (1 / (2 ^ τ : ℝ) + delta_ext) by positivity)
          have h2 := mul_le_mul_of_nonneg_left hacb_group (show 0 ≤ 2 * (2 ^ m_out : ℝ) * (1 / (2 ^ m_acb : ℝ)) by positivity)
          linarith
      _ = _ := by
          have h2m_ne : (2 ^ m_acb : ℝ) ≠ 0 := by positivity
          field_simp [h2m_ne]
  dsimp only
  change nmErrSum A_c B_c W W' m_out ≤ _
  have hpartR' : nmErrSum A_c B_c W W' m_out ≤
      ∑ r ∈ Finset.range (2 ^ (2 * d)), nmErrSum A_c (B_r r) W W' m_out := hpartR
  have hcomb :
      2 * (A_c.card : ℝ) * (B_c.card : ℝ) * (2 ^ m_out : ℝ) * (1 / (2 ^ τ : ℝ)) +
      (2 * (A_c.card : ℝ) * (B_c.card : ℝ) * (2 ^ m_out : ℝ) * (1 / (2 ^ τ : ℝ) + delta_ext) +
       2 * (A_c.card : ℝ) * (B_c.card : ℝ) * (2 ^ m_out : ℝ) * (2 * eps_acb)) =
      2 * (A_c.card : ℝ) * (B_c.card : ℝ) * (2 ^ m_out : ℝ) *
        (2 / (2 ^ τ : ℝ) + delta_ext + 2 * eps_acb) := by ring
  linarith

end LeafA
end

-- ===== LeafA_Main.lean =====
section


open scoped BigOperators
open Finset Filter Erdos78CZ16

namespace LeafA

private lemma two_pow_le_two_pow_real {a b : ℕ} (h : a ≤ b) : (2 ^ a : ℝ) ≤ (2 ^ b : ℝ) := by
  exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) h

private lemma nm_params_ok {c_a c_m c_e n : ℕ}
    (hca : 1 ≤ c_a) (hcm : 1 ≤ c_m) (hce : 1 ≤ c_e)
    (hn : 1000000 * c_a * c_m * c_e + 6200 * c_a * (12400 * c_a + 100) + 100 * c_m * (4 * (1 + 40 * c_m)) ≤ n) :
    let d := n / 10
    let k₁ := nmK1 c_a n
    let L₁ := bfWidth k₁
    let k₂ := nmK2 c_m n
    let L₂ := bfWidth k₂
    let m_acb := d / c_m
    let m_out := n / (400 * c_m)
    let Δ := n / (20000 * c_a)
    let τ := n / (50000 * c_a * c_m * c_e)
    4000 * c_a ≤ n ∧
    6 ≤ m_acb ∧
    L₁ ≤ n / (2000 * c_a) ∧
    n ≤ 6200 * c_a * L₁ ∧
    10 * L₁ ≤ d / c_a ∧
    4 * L₁ + 5 * d ≤ n ∧
    3 * L₂ ≤ m_acb ∧
    n ≤ 100 * c_m * L₂ ∧
    4 * m_out ≤ L₂ ∧
    3 * Δ ≤ L₁ ∧
    Δ + 10 * L₁ + τ ≤ d - 9 * d / 10 ∧
    Δ + 10 * L₁ + m_out + 3 * τ + L₂ ≤ 2 * d ∧
    τ ≤ d / c_e ∧
    4 * τ ≤ L₂ ∧
    2 * τ ≤ L₁ ∧
    n / (100000 * c_a * c_m * c_e) + 4 ≤ τ ∧
    n / L₁ ≤ 2 ^ (L₁ / 2) ∧
    1 + (4 * d) / L₂ ≤ 2 ^ (L₂ / 4) := by
  set M := c_a * c_m * c_e
  have hM : 1 ≤ M := by
    have h1 : 1 ≤ c_a * c_m := Nat.mul_le_mul hca hcm
    exact Nat.mul_le_mul h1 hce
  have hca_le_M : c_a ≤ M := by
    have h1 : 1 ≤ c_m * c_e := Nat.mul_le_mul hcm hce
    calc c_a = c_a * 1 := (mul_one _).symm
      _ ≤ c_a * (c_m * c_e) := Nat.mul_le_mul_left _ h1
      _ = M := by ring
  have hcm_le_M : c_m ≤ M := by
    have h1 : 1 ≤ c_a * c_e := Nat.mul_le_mul hca hce
    calc c_m = c_m * 1 := (mul_one _).symm
      _ ≤ c_m * (c_a * c_e) := Nat.mul_le_mul_left _ h1
      _ = M := by ring
  have hce_le_M : c_e ≤ M := by
    have h1 : 1 ≤ c_a * c_m := Nat.mul_le_mul hca hcm
    calc c_e = 1 * c_e := (one_mul _).symm
      _ ≤ (c_a * c_m) * c_e := Nat.mul_le_mul_right _ h1
      _ = M := rfl
  have hnM : 1000000 * M ≤ n := by
    have : 1000000 * c_a * c_m * c_e = 1000000 * M := by ring
    omega
  set d := n / 10
  set k₁ := nmK1 c_a n
  set L₁ := bfWidth k₁
  set k₂ := nmK2 c_m n
  set L₂ := bfWidth k₂
  set m_acb := d / c_m
  set m_out := n / (400 * c_m)
  set Δ := n / (20000 * c_a)
  set τ := n / (50000 * c_a * c_m * c_e)
  have h50M : 50000 * c_a * c_m * c_e = 50000 * M := by dsimp [M]; ring
  have h4000 : 4000 * c_a ≤ n := by omega
  have hm_acb_ge : 6 ≤ m_acb := by
    have hd_ge : 100000 * c_m ≤ d := by
      have : 10 * (100000 * c_m) ≤ n := by omega
      exact (Nat.le_div_iff_mul_le (by decide)).mpr (by linarith)
    have : 6 * c_m ≤ d := by omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr this
  have hq1_pos : 250 ≤ n / (4000 * c_a) := by
    have : 250 * (4000 * c_a) ≤ n := by omega
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr this
  have h3k1_le : 3 ^ k₁ ≤ n / (4000 * c_a) := Nat.pow_log_le_self 3 (by omega)
  have h3k1_gt : n / (4000 * c_a) < 3 ^ (k₁ + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hL1_le : L₁ ≤ n / (2000 * c_a) := by
    have h1 : L₁ ≤ 2 * (n / (4000 * c_a)) := by dsimp [L₁, bfWidth]; omega
    have h2 : 2 * (n / (4000 * c_a)) * (2000 * c_a) ≤ n := by
      have := Nat.div_mul_le_self n (4000 * c_a)
      calc 2 * (n / (4000 * c_a)) * (2000 * c_a) = (n / (4000 * c_a)) * (4000 * c_a) := by ring
        _ ≤ n := this
    have h3 : 2 * (n / (4000 * c_a)) ≤ n / (2000 * c_a) :=
      (Nat.le_div_iff_mul_le (by positivity)).mpr h2
    omega
  have hL1_ge : n ≤ 6200 * c_a * L₁ := by
    have h1 : 2 * (n / (4000 * c_a)) < 3 * L₁ := by
      have : 3 ^ (k₁ + 1) = 3 * 3 ^ k₁ := by rw [pow_succ']
      dsimp [L₁, bfWidth]; omega
    have h2 : n < (n / (4000 * c_a) + 1) * (4000 * c_a) := by
      have := Nat.div_add_mod n (4000 * c_a)
      have := Nat.mod_lt n (show 0 < 4000 * c_a by positivity)
      nlinarith
    have h3 : 2 * (n / (4000 * c_a) + 1) ≤ 3 * L₁ + 1 := by omega
    have h4 : 2 * n < (3 * L₁ + 1) * (4000 * c_a) := by
      have hmul := Nat.mul_le_mul_right (4000 * c_a) h3
      have h2n : 2 * n < 2 * ((n / (4000 * c_a) + 1) * (4000 * c_a)) := by omega
      have hre : 2 * ((n / (4000 * c_a) + 1) * (4000 * c_a)) = 2 * (n / (4000 * c_a) + 1) * (4000 * c_a) := by ring
      omega
    have hL1_ge100 : 100 ≤ L₁ := by omega
    have h5 : (3 * L₁ + 1) * (4000 * c_a) ≤ 2 * (6200 * c_a * L₁) := by
      have h6000 : (3 * L₁ + 1) * 4000 ≤ 12400 * L₁ := by omega
      have hmul := Nat.mul_le_mul_right c_a h6000
      calc (3 * L₁ + 1) * (4000 * c_a) = (3 * L₁ + 1) * 4000 * c_a := by ring
        _ ≤ 12400 * L₁ * c_a := hmul
        _ = 2 * (6200 * c_a * L₁) := by ring
    omega
  have h10L1 : 10 * L₁ ≤ d / c_a := by
    have hL1n : L₁ * (2000 * c_a) ≤ n :=
      (Nat.mul_le_mul_right _ hL1_le).trans (Nat.div_mul_le_self _ _)
    have h1 : 10 * (10 * L₁ * c_a) ≤ n := by
      have hle : 100 * (L₁ * c_a) ≤ 2000 * (L₁ * c_a) := Nat.mul_le_mul_right _ (by decide)
      calc 10 * (10 * L₁ * c_a) = 100 * (L₁ * c_a) := by ring
        _ ≤ 2000 * (L₁ * c_a) := hle
        _ = L₁ * (2000 * c_a) := by ring
        _ ≤ n := hL1n
    have h2 : 10 * L₁ * c_a ≤ d := (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr (by linarith)
    exact (Nat.le_div_iff_mul_le (by omega)).mpr h2
  have h4L5d : 4 * L₁ + 5 * d ≤ n := by
    have hL1n : L₁ * (2000 * c_a) ≤ n :=
      (Nat.mul_le_mul_right _ hL1_le).trans (Nat.div_mul_le_self _ _)
    have hL1_le_n : 2000 * L₁ ≤ n := by
      calc 2000 * L₁ = (2000 * L₁) * 1 := (mul_one _).symm
        _ ≤ (2000 * L₁) * c_a := Nat.mul_le_mul_left _ hca
        _ = L₁ * (2000 * c_a) := by ring
        _ ≤ n := hL1n
    have hd : 10 * d ≤ n := Nat.mul_div_le n 10
    omega
  have hq2_pos : 10000 ≤ m_acb / 6 := by
    have hd_ge : 100000 * c_m ≤ d := by
      have : 10 * (100000 * c_m) ≤ n := by nlinarith
      exact (Nat.le_div_iff_mul_le (by decide)).mpr (by linarith)
    have hmacb_ge : 100000 ≤ m_acb := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
    omega
  have h3k2_le : 3 ^ k₂ ≤ m_acb / 6 := by
    change 3 ^ Nat.log 3 (m_acb / 6) ≤ m_acb / 6
    exact Nat.pow_log_le_self 3 (by omega)
  have h3k2_gt : m_acb / 6 < 3 ^ (k₂ + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have h3L2_le : 3 * L₂ ≤ m_acb := by
    have h1 : 3 * L₂ ≤ 6 * (m_acb / 6) := by dsimp [L₂, bfWidth]; omega
    have h2 : 6 * (m_acb / 6) ≤ m_acb := Nat.mul_div_le m_acb 6
    omega
  have hL2_ge : n ≤ 100 * c_m * L₂ := by
    have h1 : 2 * (m_acb / 6) < 3 * L₂ := by
      have : 3 ^ (k₂ + 1) = 3 * 3 ^ k₂ := by rw [pow_succ']
      dsimp [L₂, bfWidth]; omega
    have h2 : m_acb < 6 * (m_acb / 6 + 1) := by
      have := Nat.div_add_mod m_acb 6; have := Nat.mod_lt m_acb (by decide : 0 < 6); omega
    have h3 : d < c_m * (m_acb + 1) := by
      have := Nat.div_add_mod d c_m; have := Nat.mod_lt d (show 0 < c_m by omega)
      dsimp only [m_acb]; nlinarith
    have h4 : n < 10 * (d + 1) := by
      have := Nat.div_add_mod n 10; have := Nat.mod_lt n (by decide : 0 < 10); omega
    have h5 : m_acb + 1 ≤ 9 * L₂ + 6 := by omega
    have h6 : d < c_m * (9 * L₂ + 6) := lt_of_lt_of_le h3 (Nat.mul_le_mul_left c_m h5)
    have h7 : n < 10 * (c_m * (9 * L₂ + 6)) := by omega
    have hL2_ge6 : 6 ≤ L₂ := by omega
    have h8 : 10 * (c_m * (9 * L₂ + 6)) ≤ 100 * c_m * L₂ := by
      have : 9 * L₂ + 6 ≤ 10 * L₂ := by omega
      have hmul := Nat.mul_le_mul_left (10 * c_m) this
      linarith
    omega
  have h4mout : 4 * m_out ≤ L₂ := by
    have hm1 : 100 * c_m * (4 * m_out) ≤ n := by
      have := Nat.div_mul_le_self n (400 * c_m)
      dsimp only [m_out]
      linarith
    exact Nat.le_of_mul_le_mul_left (hm1.trans hL2_ge) (by positivity)
  have h3Delta : 3 * Δ ≤ L₁ := by
    have hD1 : 6200 * c_a * (3 * Δ) ≤ n := by
      have hdn : Δ * (20000 * c_a) ≤ n := Nat.div_mul_le_self n (20000 * c_a)
      have h186 : 6200 * 3 ≤ 20000 := by decide
      have hmul := Nat.mul_le_mul_right (Δ * c_a) h186
      calc 6200 * c_a * (3 * Δ) = (6200 * 3) * (Δ * c_a) := by ring
        _ ≤ 20000 * (Δ * c_a) := hmul
        _ = Δ * (20000 * c_a) := by ring
        _ ≤ n := hdn
    exact Nat.le_of_mul_le_mul_left (hD1.trans hL1_ge) (by positivity)
  have htau_n : τ * (50000 * M) ≤ n := by
    rw [← h50M]; exact Nat.div_mul_le_self n (50000 * c_a * c_m * c_e)
  have hD_n : Δ * (20000 * c_a) ≤ n := Nat.div_mul_le_self n (20000 * c_a)
  have hL1_n : L₁ * (2000 * c_a) ≤ n := (Nat.mul_le_mul_right _ hL1_le).trans (Nat.div_mul_le_self _ _)
  have hL2_n : L₂ * (30 * c_m) ≤ n := by
    have h1 : 3 * L₂ * c_m ≤ d := (Nat.mul_le_mul_right _ h3L2_le).trans (Nat.div_mul_le_self _ _)
    have h2 : 10 * d ≤ n := Nat.mul_div_le n 10
    have h3 : 10 * (3 * L₂ * c_m) ≤ 10 * d := Nat.mul_le_mul_left 10 h1
    calc L₂ * (30 * c_m) = 10 * (3 * L₂ * c_m) := by ring
      _ ≤ 10 * d := h3
      _ ≤ n := h2
  have hmout_n : m_out * (400 * c_m) ≤ n := Nat.div_mul_le_self n (400 * c_m)
  have hd_lo : n < 10 * (d + 1) := by
    have := Nat.div_add_mod n 10; have := Nat.mod_lt n (by decide : 0 < 10); omega
  have htau_le : 50000 * τ ≤ n := by
    calc 50000 * τ = (50000 * τ) * 1 := (mul_one _).symm
      _ ≤ (50000 * τ) * M := Nat.mul_le_mul_left _ hM
      _ = τ * (50000 * M) := by ring
      _ ≤ n := htau_n
  have hD_le : 20000 * Δ ≤ n := by
    calc 20000 * Δ = (20000 * Δ) * 1 := (mul_one _).symm
      _ ≤ (20000 * Δ) * c_a := Nat.mul_le_mul_left _ hca
      _ = Δ * (20000 * c_a) := by ring
      _ ≤ n := hD_n
  have hL1_le' : 2000 * L₁ ≤ n := by
    calc 2000 * L₁ = (2000 * L₁) * 1 := (mul_one _).symm
      _ ≤ (2000 * L₁) * c_a := Nat.mul_le_mul_left _ hca
      _ = L₁ * (2000 * c_a) := by ring
      _ ≤ n := hL1_n
  have hL2_le' : 30 * L₂ ≤ n := by
    calc 30 * L₂ = (30 * L₂) * 1 := (mul_one _).symm
      _ ≤ (30 * L₂) * c_m := Nat.mul_le_mul_left _ hcm
      _ = L₂ * (30 * c_m) := by ring
      _ ≤ n := hL2_n
  have hmout_le' : 400 * m_out ≤ n := by
    calc 400 * m_out = (400 * m_out) * 1 := (mul_one _).symm
      _ ≤ (400 * m_out) * c_m := Nat.mul_le_mul_left _ hcm
      _ = m_out * (400 * c_m) := by ring
      _ ≤ n := hmout_n
  have hd_ent : Δ + 10 * L₁ + τ ≤ d - 9 * d / 10 := by
    have h9 : 9 * d / 10 * 10 ≤ 9 * d := Nat.div_mul_le_self (9 * d) 10
    omega
  have hy4_ent : Δ + 10 * L₁ + m_out + 3 * τ + L₂ ≤ 2 * d := by
    omega
  have htau_ce : τ ≤ d / c_e := by
    have h1 : 10 * (τ * c_e) ≤ n := by
      have h10 : 10 * c_e ≤ 50000 * M := by omega
      have hmul := Nat.mul_le_mul_left τ h10
      calc 10 * (τ * c_e) = τ * (10 * c_e) := by ring
        _ ≤ τ * (50000 * M) := hmul
        _ ≤ n := htau_n
    have h2 : τ * c_e ≤ d := (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr (by linarith)
    exact (Nat.le_div_iff_mul_le (by omega)).mpr h2
  have h4tau_L2 : 4 * τ ≤ L₂ := by
    have h1 : 100 * c_m * (4 * τ) ≤ n := by
      have h400 : 400 * c_m ≤ 50000 * M := by omega
      have hmul := Nat.mul_le_mul_left τ h400
      calc 100 * c_m * (4 * τ) = τ * (400 * c_m) := by ring
        _ ≤ τ * (50000 * M) := hmul
        _ ≤ n := htau_n
    exact Nat.le_of_mul_le_mul_left (h1.trans hL2_ge) (by positivity)
  have h2tau_L1 : 2 * τ ≤ L₁ := by
    have h1 : 6200 * c_a * (2 * τ) ≤ n := by
      have h124 : 12400 * c_a ≤ 50000 * M := by omega
      have hmul := Nat.mul_le_mul_left τ h124
      calc 6200 * c_a * (2 * τ) = τ * (12400 * c_a) := by ring
        _ ≤ τ * (50000 * M) := hmul
        _ ≤ n := htau_n
    exact Nat.le_of_mul_le_mul_left (h1.trans hL1_ge) (by positivity)
  have htau_gap : n / (100000 * c_a * c_m * c_e) + 4 ≤ τ := by
    have hrew : 100000 * c_a * c_m * c_e = 2 * (50000 * M) := by ring
    rw [hrew]
    set B := 50000 * M
    have hB : 0 < B := by positivity
    have h1 : n / (2 * B) * (2 * B) ≤ n := Nat.div_mul_le_self n (2 * B)
    have h2 : n < (τ + 1) * B := by
      have hdm := Nat.div_add_mod n B
      have hml := Nat.mod_lt n hB
      have htau_def : n / B = τ := by rw [← h50M]
      rw [htau_def] at hdm
      calc n = B * τ + n % B := hdm.symm
        _ < B * τ + B := by omega
        _ = (τ + 1) * B := by ring
    have htau_ge20 : 20 ≤ τ := by
      have : 20 * B ≤ n := by
        calc 20 * B = 1000000 * M := by dsimp [B]; ring
          _ ≤ n := hnM
      have hdiv : 20 ≤ n / B := (Nat.le_div_iff_mul_le hB).mpr this
      simpa [B, τ, h50M] using hdiv
    have h3 : (2 * (n / (2 * B))) * B < (τ + 1) * B := by
      calc (2 * (n / (2 * B))) * B = n / (2 * B) * (2 * B) := by ring
        _ ≤ n := h1
        _ < (τ + 1) * B := h2
    have h4 : 2 * (n / (2 * B)) < τ + 1 := Nat.lt_of_mul_lt_mul_right h3
    omega
  have hdcode_le : n / L₁ ≤ 2 ^ (L₁ / 2) := by
    have h1 : n / L₁ ≤ 6200 * c_a := Nat.div_le_of_le_mul (by rw [mul_comm]; exact hL1_ge)
    have hL1_big : 12400 * c_a + 100 ≤ L₁ := by
      have hA : 6200 * c_a * (12400 * c_a + 100) ≤ n := by omega
      exact Nat.le_of_mul_le_mul_left (hA.trans hL1_ge) (by positivity)
    have h2 : 6200 * c_a ≤ L₁ / 2 := by omega
    exact (h1.trans h2).trans (Nat.lt_two_pow_self.le)
  have hdy4_le : 1 + (4 * d) / L₂ ≤ 2 ^ (L₂ / 4) := by
    have hd_le : 10 * d ≤ n := Nat.mul_div_le n 10
    have h1 : (4 * d) / L₂ ≤ 40 * c_m := by
      have h4d : 4 * d ≤ 40 * c_m * L₂ := by
        have h10 : 10 * (4 * d) ≤ 10 * (40 * c_m * L₂) := by
          calc 10 * (4 * d) = 4 * (10 * d) := by ring
            _ ≤ 4 * n := Nat.mul_le_mul_left 4 hd_le
            _ ≤ 4 * (100 * c_m * L₂) := Nat.mul_le_mul_left 4 hL2_ge
            _ = 10 * (40 * c_m * L₂) := by ring
        omega
      exact Nat.div_le_of_le_mul (by
        calc 4 * d ≤ 40 * c_m * L₂ := h4d
          _ = L₂ * (40 * c_m) := mul_comm _ _)
    have hL2_big : 4 * (1 + 40 * c_m) ≤ L₂ := by
      have hA : 100 * c_m * (4 * (1 + 40 * c_m)) ≤ n := by omega
      exact Nat.le_of_mul_le_mul_left (hA.trans hL2_ge) (by positivity)
    have h2 : 1 + 40 * c_m ≤ L₂ / 4 := by omega
    exact ((Nat.add_le_add_left h1 1).trans h2).trans (Nat.lt_two_pow_self.le)
  exact ⟨h4000, hm_acb_ge, hL1_le, hL1_ge, h10L1, h4L5d, h3L2_le, hL2_ge, h4mout, h3Delta,
    hd_ent, hy4_ent, htau_ce, h4tau_L2, h2tau_L1, htau_gap, hdcode_le, hdy4_le⟩

set_option maxHeartbeats 1200000 in

theorem nmExt_security_of_acb
    {c_a c_m c_e : ℕ} (hca : 1 ≤ c_a) (hcm : 1 ≤ c_m) (hce : 1 ≤ c_e)
    (acb : ℕ × ℕ × ℕ × ℕ → ℕ)
    (hacb_ev :
      ∀ᶠ d : ℕ in atTop,
        let a := d / c_a
        let m := d / c_m
        (∀ x < 2 ^ d, ∀ y < 2 ^ d, ∀ α < 2 ^ a, acb (2 ^ d, x, y, α) < 2 ^ m) ∧
        ∀ (α α' : ℕ), α < 2 ^ a → α' < 2 ^ a → α ≠ α' →
          ∀ (A B : Finset ℕ) (p₁ p₂ q₁ q₂ : ℕ → ℕ),
            (∀ x ∈ A, p₁ x < 2 ^ d ∧ p₂ x < 2 ^ d) →
            (∀ y ∈ B, q₁ y < 2 ^ d ∧ q₂ y < 2 ^ d) →
            (∀ u, 2 ^ (9 * d / 10) * (A.filter fun x => p₁ x = u).card ≤ A.card) →
            (∀ v, 2 ^ (9 * d / 10) * (B.filter fun y => q₁ y = v).card ≤ B.card) →
            2 ^ (d / c_e) * ∑ y ∈ B, ∑ w' ∈ Finset.range (2 ^ m), ∑ w ∈ Finset.range (2 ^ m),
              Int.natAbs
                (((2 ^ m : ℤ) * ((A.filter fun x =>
                    acb (2 ^ d, p₁ x, q₁ y, α) = w ∧
                    acb (2 ^ d, p₂ x, q₂ y, α') = w').card : ℤ)) -
                 ((A.filter fun x => acb (2 ^ d, p₂ x, q₂ y, α') = w').card : ℤ))
              ≤ 2 * A.card * B.card * 2 ^ m) :
    let c_g := 20000 * c_a
    let c_m' := 400 * c_m
    let c_e' := 100000 * c_a * c_m * c_e
    ∀ᶠ n : ℕ in atTop,
      let m := n / c_m'
      (∀ x < 2 ^ n, ∀ y < 2 ^ n, nmExtFn c_a c_m acb (2 ^ n, x, y) < 2 ^ m) ∧
      ∀ (A B : Finset ℕ),
        (∀ a ∈ A, a < 2 ^ n) → (∀ b ∈ B, b < 2 ^ n) →
        2 ^ (n - n / c_g) ≤ A.card → 2 ^ (n - n / c_g) ≤ B.card →
        ∀ (f g : ℕ → ℕ),
          (∀ x < 2 ^ n, f x < 2 ^ n) → (∀ y < 2 ^ n, g y < 2 ^ n) →
          ((∀ x < 2 ^ n, f x ≠ x) ∨ (∀ y < 2 ^ n, g y ≠ y)) →
          2 ^ (n / c_e') * ∑ x ∈ A, ∑ w' ∈ Finset.range (2 ^ m), ∑ w ∈ Finset.range (2 ^ m),
            Int.natAbs
              (((2 ^ m : ℤ) * ((B.filter fun y =>
                  nmExtFn c_a c_m acb (2 ^ n, x, y) = w ∧
                  nmExtFn c_a c_m acb (2 ^ n, f x, g y) = w').card : ℤ)) -
               ((B.filter fun y => nmExtFn c_a c_m acb (2 ^ n, f x, g y) = w').card : ℤ))
            ≤ 2 * A.card * B.card * 2 ^ m := by
  classical
  obtain ⟨d₀, hd₀⟩ := Filter.eventually_atTop.mp hacb_ev
  set c_g := 20000 * c_a
  set c_m' := 400 * c_m
  set c_e' := 100000 * c_a * c_m * c_e
  let N₀ := max (10 * d₀ + 10)
    (1000000 * c_a * c_m * c_e + 6200 * c_a * (12400 * c_a + 100) + 100 * c_m * (4 * (1 + 40 * c_m)))
  refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn => ?_⟩
  refine ⟨fun x _ y _ => nmExtFn_lt c_a c_m acb n x y, ?_⟩
  intro A B hA hB hAcard hBcard f g hf_lt hg_lt hnofix
  have hn_param : 1000000 * c_a * c_m * c_e + 6200 * c_a * (12400 * c_a + 100) +
      100 * c_m * (4 * (1 + 40 * c_m)) ≤ n :=
    (le_max_right _ _).trans hn
  have hd_ge_d0 : d₀ ≤ n / 10 := by
    have : 10 * d₀ + 10 ≤ n := (le_max_left _ _).trans hn
    omega
  obtain ⟨h4000, hm_acb_ge, hL1_le, hL1_ge, h10L1, h4L5d, h3L2_le, hL2_ge, h4mout, h3Delta,
    hd_ent, hy4_ent, htau_ce, h4tau_L2, h2tau_L1, htau_gap, hdcode_le, hdy4_le⟩ :=
    nm_params_ok hca hcm hce hn_param
  obtain ⟨hacb_lt, hacb_sec⟩ := hd₀ (n / 10) hd_ge_d0
  set d := n / 10
  set k₁ := nmK1 c_a n
  set L₁ := bfWidth k₁
  set d_code := n / L₁
  set k₂ := nmK2 c_m n
  set L₂ := bfWidth k₂
  set d_y4 := (4 * d) / L₂
  set m_acb := d / c_m
  set m_out := n / c_m'
  set Δ := n / c_g
  set τ := n / (50000 * c_a * c_m * c_e)
  have hAne : A.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hAcard)
  have hBne : B.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hBcard)
  let W (x y : ℕ) : ℕ := nmExtFn c_a c_m acb (2 ^ n, x, y)
  let W' (x y : ℕ) : ℕ := nmExtFn c_a c_m acb (2 ^ n, f x, g y)
  let adv (x y : ℕ) : ℕ :=
    let x₁ := x % 2 ^ (4 * L₁)
    let x₂ := x / 2 ^ (4 * L₁)
    let y₁ := y % 2 ^ (4 * L₁)
    let y₂ := y / 2 ^ (4 * L₁)
    let z := gf2IP4 k₁ x₁ y₁
    x₁ + 2 ^ (4 * L₁) * (y₁ + 2 ^ (4 * L₁) * (gf2PolyEval k₁ d_code x₂ z + 2 ^ L₁ * gf2PolyEval k₁ d_code y₂ z))
  let extOf (v y : ℕ) : ℕ :=
    gf2TruncExt k₂ d_y4 m_out (v % 2 ^ L₂) ((v / 2 ^ L₂) % 2 ^ L₂) ((v / 2 ^ (2 * L₂)) % 2 ^ L₂)
      ((y / 2 ^ (4 * L₁ + d)) % 2 ^ (4 * d))
  have hW_unfold : ∀ x y, W x y =
      extOf (acb (2 ^ d, (x / 2 ^ (4 * L₁)) % 2 ^ d, (y / 2 ^ (4 * L₁)) % 2 ^ d, adv x y)) y := by
    intro x y
    unfold W nmExtFn
    dsimp only
    rw [size_two_pow_sub_one]
    have hnot : ¬ (n < 4000 * c_a ∨ (n / 10) / c_m < 6) := by
      change ¬ (n < 4000 * c_a ∨ d / c_m < 6)
      omega
    rw [if_neg hnot]
  have hW_lt : ∀ x y, W x y < 2 ^ m_out := fun x y => nmExtFn_lt c_a c_m acb n x y
  have hW'_lt : ∀ x y, W' x y < 2 ^ m_out := fun x y => nmExtFn_lt c_a c_m acb n (f x) (g y)
  suffices hreal : nmErrSum A B W W' m_out ≤
      2 * (A.card : ℝ) * (B.card : ℝ) * (2 ^ m_out : ℝ) * (1 / (2 ^ (n / c_e') : ℝ)) by
    have hmul := mul_le_mul_of_nonneg_left hreal (show (0 : ℝ) ≤ (2 ^ (n / c_e') : ℝ) by positivity)
    have hne : (2 ^ (n / c_e') : ℝ) ≠ 0 := by positivity
    have hrhs : (2 ^ (n / c_e') : ℝ) * (2 * (A.card : ℝ) * (B.card : ℝ) * (2 ^ m_out : ℝ) * (1 / (2 ^ (n / c_e') : ℝ))) =
        2 * (A.card : ℝ) * (B.card : ℝ) * (2 ^ m_out : ℝ) := by field_simp [hne]
    rw [hrhs, ← nmErrSumNat_cast] at hmul
    have hnat : 2 ^ (n / c_e') * nmErrSumNat A B W W' m_out ≤ 2 * A.card * B.card * 2 ^ m_out := by
      exact_mod_cast hmul
    exact hnat
  let u1Fn (x : ℕ) : ℕ := x % 2 ^ (4 * L₁) + 2 ^ (4 * L₁) * (f x % 2 ^ (4 * L₁))
  let v1Fn (y : ℕ) : ℕ := y % 2 ^ (4 * L₁) + 2 ^ (4 * L₁) * (g y % 2 ^ (4 * L₁))
  have hu1_lt : ∀ x, u1Fn x < 2 ^ (8 * L₁) := fun x => by
    have : 2 ^ (8 * L₁) = 2 ^ (4 * L₁) * 2 ^ (4 * L₁) := by rw [← pow_add]; congr 1; omega
    rw [this]; exact pack2_lt (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
  have hv1_lt : ∀ y, v1Fn y < 2 ^ (8 * L₁) := fun y => by
    have : 2 ^ (8 * L₁) = 2 ^ (4 * L₁) * 2 ^ (4 * L₁) := by rw [← pow_add]; congr 1; omega
    rw [this]; exact pack2_lt (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
  let zOf (u₁ v₁ : ℕ) : ℕ := gf2IP4 k₁ (u₁ % 2 ^ (4 * L₁)) (v₁ % 2 ^ (4 * L₁))
  let z'Of (u₁ v₁ : ℕ) : ℕ := gf2IP4 k₁ (u₁ / 2 ^ (4 * L₁)) (v₁ / 2 ^ (4 * L₁))
  let u2Fn (u₁ v₁ x : ℕ) : ℕ :=
    gf2PolyEval k₁ d_code (x / 2 ^ (4 * L₁)) (zOf u₁ v₁) +
    2 ^ L₁ * gf2PolyEval k₁ d_code (f x / 2 ^ (4 * L₁)) (z'Of u₁ v₁)
  let v2Fn (u₁ v₁ y : ℕ) : ℕ :=
    gf2PolyEval k₁ d_code (y / 2 ^ (4 * L₁)) (zOf u₁ v₁) +
    2 ^ L₁ * gf2PolyEval k₁ d_code (g y / 2 ^ (4 * L₁)) (z'Of u₁ v₁)
  have hu2_lt : ∀ u₁ v₁ x, u2Fn u₁ v₁ x < 2 ^ (2 * L₁) := fun u₁ v₁ x => by
    have : 2 ^ (2 * L₁) = 2 ^ L₁ * 2 ^ L₁ := by rw [two_mul, pow_add]
    rw [this]; exact pack2_lt (gf2PolyEval_lt _ _ _ _) (gf2PolyEval_lt _ _ _ _)
  have hv2_lt : ∀ u₁ v₁ y, v2Fn u₁ v₁ y < 2 ^ (2 * L₁) := fun u₁ v₁ y => by
    have : 2 ^ (2 * L₁) = 2 ^ L₁ * 2 ^ L₁ := by rw [two_mul, pow_add]
    rw [this]; exact pack2_lt (gf2PolyEval_lt _ _ _ _) (gf2PolyEval_lt _ _ _ _)
  let αOf (u₁ v₁ u₂ v₂ : ℕ) : ℕ :=
    (u₁ % 2 ^ (4 * L₁)) + 2 ^ (4 * L₁) * ((v₁ % 2 ^ (4 * L₁)) +
      2 ^ (4 * L₁) * ((u₂ % 2 ^ L₁) + 2 ^ L₁ * (v₂ % 2 ^ L₁)))
  let α'Of (u₁ v₁ u₂ v₂ : ℕ) : ℕ :=
    (u₁ / 2 ^ (4 * L₁)) + 2 ^ (4 * L₁) * ((v₁ / 2 ^ (4 * L₁)) +
      2 ^ (4 * L₁) * ((u₂ / 2 ^ L₁) + 2 ^ L₁ * (v₂ / 2 ^ L₁)))
  have hα_lt : ∀ u₁ < 2 ^ (8 * L₁), ∀ v₁ < 2 ^ (8 * L₁), ∀ u₂ < 2 ^ (2 * L₁), ∀ v₂ < 2 ^ (2 * L₁),
      αOf u₁ v₁ u₂ v₂ < 2 ^ (d / c_a) ∧ α'Of u₁ v₁ u₂ v₂ < 2 ^ (d / c_a) := by
    intro u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂
    have hpow10 : 2 ^ (10 * L₁) = 2 ^ (4 * L₁) * (2 ^ (4 * L₁) * (2 ^ L₁ * 2 ^ L₁)) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    have h10_le : 2 ^ (10 * L₁) ≤ 2 ^ (d / c_a) := Nat.pow_le_pow_right (by decide) h10L1
    have hu1_hi : u₁ / 2 ^ (4 * L₁) < 2 ^ (4 * L₁) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      have : 4 * L₁ + 4 * L₁ = 8 * L₁ := by omega
      rwa [this]
    have hv1_hi : v₁ / 2 ^ (4 * L₁) < 2 ^ (4 * L₁) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      have : 4 * L₁ + 4 * L₁ = 8 * L₁ := by omega
      rwa [this]
    have hu2_hi : u₂ / 2 ^ L₁ < 2 ^ L₁ := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, ← two_mul]; exact hu₂
    have hv2_hi : v₂ / 2 ^ L₁ < 2 ^ L₁ := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, ← two_mul]; exact hv₂
    refine ⟨lt_of_lt_of_le ?_ h10_le, lt_of_lt_of_le ?_ h10_le⟩
    · rw [hpow10]; exact pack2_lt (Nat.mod_lt _ (by positivity))
        (pack2_lt (Nat.mod_lt _ (by positivity)) (pack2_lt (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))))
    · rw [hpow10]; exact pack2_lt hu1_hi (pack2_lt hv1_hi (pack2_lt hu2_hi hv2_hi))
  let A1 (u₁ : ℕ) : Finset ℕ := A.filter fun x => u1Fn x = u₁
  let B1 (v₁ : ℕ) : Finset ℕ := B.filter fun y => v1Fn y = v₁
  let A2 (u₁ v₁ u₂ : ℕ) : Finset ℕ := (A1 u₁).filter fun x => u2Fn u₁ v₁ x = u₂
  let B2 (u₁ v₁ v₂ : ℕ) : Finset ℕ := (B1 v₁).filter fun y => v2Fn u₁ v₁ y = v₂
  have hadv_const : ∀ u₁ v₁ u₂ v₂, ∀ x ∈ A2 u₁ v₁ u₂, ∀ y ∈ B2 u₁ v₁ v₂,
      adv x y = αOf u₁ v₁ u₂ v₂ ∧ adv (f x) (g y) = α'Of u₁ v₁ u₂ v₂ := by
    intro u₁ v₁ u₂ v₂ x hx y hy
    have hx1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    have hx2 := (Finset.mem_filter.mp hx).2
    have hy1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
    have hy2 := (Finset.mem_filter.mp hy).2
    have hu1_lo : u₁ % 2 ^ (4 * L₁) = x % 2 ^ (4 * L₁) := by
      rw [← hx1]; dsimp only [u1Fn]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))]
    have hu1_hi : u₁ / 2 ^ (4 * L₁) = f x % 2 ^ (4 * L₁) := by
      rw [← hx1]; dsimp only [u1Fn]
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), zero_add]
    have hv1_lo : v₁ % 2 ^ (4 * L₁) = y % 2 ^ (4 * L₁) := by
      rw [← hy1]; dsimp only [v1Fn]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))]
    have hv1_hi : v₁ / 2 ^ (4 * L₁) = g y % 2 ^ (4 * L₁) := by
      rw [← hy1]; dsimp only [v1Fn]
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), zero_add]
    have hu2_lo : u₂ % 2 ^ L₁ = gf2PolyEval k₁ d_code (x / 2 ^ (4 * L₁)) (zOf u₁ v₁) := by
      rw [← hx2]; dsimp only [u2Fn]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (gf2PolyEval_lt _ _ _ _)]
    have hu2_hi : u₂ / 2 ^ L₁ = gf2PolyEval k₁ d_code (f x / 2 ^ (4 * L₁)) (z'Of u₁ v₁) := by
      rw [← hx2]; dsimp only [u2Fn]
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (gf2PolyEval_lt _ _ _ _), zero_add]
    have hv2_lo : v₂ % 2 ^ L₁ = gf2PolyEval k₁ d_code (y / 2 ^ (4 * L₁)) (zOf u₁ v₁) := by
      rw [← hy2]; dsimp only [v2Fn]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (gf2PolyEval_lt _ _ _ _)]
    have hv2_hi : v₂ / 2 ^ L₁ = gf2PolyEval k₁ d_code (g y / 2 ^ (4 * L₁)) (z'Of u₁ v₁) := by
      rw [← hy2]; dsimp only [v2Fn]
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (gf2PolyEval_lt _ _ _ _), zero_add]
    constructor
    · dsimp only [adv, αOf]; rw [hu1_lo, hv1_lo, hu2_lo, hv2_lo]; dsimp only [zOf]; rw [hu1_lo, hv1_lo]
    · dsimp only [adv, α'Of]; rw [hu1_hi, hv1_hi, hu2_hi, hv2_hi]; dsimp only [z'Of]; rw [hu1_hi, hv1_hi]
  have hpart_all : nmErrSum A B W W' m_out ≤
      ∑ u₁ ∈ Finset.range (2 ^ (8 * L₁)), ∑ v₁ ∈ Finset.range (2 ^ (8 * L₁)),
      ∑ u₂ ∈ Finset.range (2 ^ (2 * L₁)), ∑ v₂ ∈ Finset.range (2 ^ (2 * L₁)),
        nmErrSum (A2 u₁ v₁ u₂) (B2 u₁ v₁ v₂) W W' m_out := by
    calc
      nmErrSum A B W W' m_out
        = ∑ u₁ ∈ Finset.range (2 ^ (8 * L₁)), nmErrSum (A1 u₁) B W W' m_out :=
          nmErrSum_partition_left A B W W' m_out u1Fn (2 ^ (8 * L₁)) (fun x _ => hu1_lt x)
      _ ≤ ∑ u₁ ∈ Finset.range (2 ^ (8 * L₁)), ∑ v₁ ∈ Finset.range (2 ^ (8 * L₁)),
            nmErrSum (A1 u₁) (B1 v₁) W W' m_out :=
          Finset.sum_le_sum (fun u₁ _ =>
            nmErrSum_partition_right (A1 u₁) B W W' m_out v1Fn (2 ^ (8 * L₁)) (fun y _ => hv1_lt y))
      _ = ∑ u₁ ∈ Finset.range (2 ^ (8 * L₁)), ∑ v₁ ∈ Finset.range (2 ^ (8 * L₁)),
          ∑ u₂ ∈ Finset.range (2 ^ (2 * L₁)), nmErrSum (A2 u₁ v₁ u₂) (B1 v₁) W W' m_out := by
          refine Finset.sum_congr rfl (fun u₁ _ => Finset.sum_congr rfl (fun v₁ _ => ?_))
          exact nmErrSum_partition_left (A1 u₁) (B1 v₁) W W' m_out (u2Fn u₁ v₁) (2 ^ (2 * L₁))
            (fun x _ => hu2_lt u₁ v₁ x)
      _ ≤ ∑ u₁ ∈ Finset.range (2 ^ (8 * L₁)), ∑ v₁ ∈ Finset.range (2 ^ (8 * L₁)),
          ∑ u₂ ∈ Finset.range (2 ^ (2 * L₁)), ∑ v₂ ∈ Finset.range (2 ^ (2 * L₁)),
            nmErrSum (A2 u₁ v₁ u₂) (B2 u₁ v₁ v₂) W W' m_out := by
          refine Finset.sum_le_sum (fun u₁ _ => Finset.sum_le_sum (fun v₁ _ => Finset.sum_le_sum (fun u₂ _ => ?_)))
          exact nmErrSum_partition_right (A2 u₁ v₁ u₂) (B1 v₁) W W' m_out (v2Fn u₁ v₁) (2 ^ (2 * L₁))
            (fun y _ => hv2_lt u₁ v₁ y)
  let threshA : ℝ := (A.card : ℝ) / (2 ^ (10 * L₁ + τ) : ℝ)
  let threshB : ℝ := (B.card : ℝ) / (2 ^ (10 * L₁ + τ) : ℝ)
  let epsGood : ℝ := 5 / (2 ^ τ : ℝ)
  have hcell_bound : ∀ u₁ ∈ Finset.range (2 ^ (8 * L₁)), ∀ v₁ ∈ Finset.range (2 ^ (8 * L₁)),
      ∀ u₂ ∈ Finset.range (2 ^ (2 * L₁)), ∀ v₂ ∈ Finset.range (2 ^ (2 * L₁)),
      nmErrSum (A2 u₁ v₁ u₂) (B2 u₁ v₁ v₂) W W' m_out ≤
        2 * ((A2 u₁ v₁ u₂).card : ℝ) * ((B2 u₁ v₁ v₂).card : ℝ) * (2 ^ m_out : ℝ) *
          (epsGood +
            (if αOf u₁ v₁ u₂ v₂ = α'Of u₁ v₁ u₂ v₂ then 1 else 0) +
            (if ((A2 u₁ v₁ u₂).card : ℝ) < threshA then 1 else 0) +
            (if ((B2 u₁ v₁ v₂).card : ℝ) < threshB then 1 else 0)) := by
    intro u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂
    have htriv := nmErrSum_le_trivial (A2 u₁ v₁ u₂) (B2 u₁ v₁ v₂) W W' m_out
      (fun x _ y _ => hW_lt x y) (fun x _ y _ => hW'_lt x y)
    have hcoeff_nn : (0 : ℝ) ≤ 2 * ((A2 u₁ v₁ u₂).card : ℝ) * ((B2 u₁ v₁ v₂).card : ℝ) * (2 ^ m_out : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (by positivity)
    have heps_nn : (0 : ℝ) ≤ epsGood := by positivity
    have hi1_nn : (0 : ℝ) ≤ (if αOf u₁ v₁ u₂ v₂ = α'Of u₁ v₁ u₂ v₂ then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    have hi2_nn : (0 : ℝ) ≤ (if ((A2 u₁ v₁ u₂).card : ℝ) < threshA then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    have hi3_nn : (0 : ℝ) ≤ (if ((B2 u₁ v₁ v₂).card : ℝ) < threshB then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    by_cases hcol : αOf u₁ v₁ u₂ v₂ = α'Of u₁ v₁ u₂ v₂
    · have hge1 : (1 : ℝ) ≤ epsGood + (if αOf u₁ v₁ u₂ v₂ = α'Of u₁ v₁ u₂ v₂ then 1 else 0) +
          (if ((A2 u₁ v₁ u₂).card : ℝ) < threshA then 1 else 0) +
          (if ((B2 u₁ v₁ v₂).card : ℝ) < threshB then 1 else 0) := by
        rw [if_pos hcol]; linarith
      calc nmErrSum (A2 u₁ v₁ u₂) (B2 u₁ v₁ v₂) W W' m_out
          ≤ 2 * ((A2 u₁ v₁ u₂).card : ℝ) * ((B2 u₁ v₁ v₂).card : ℝ) * (2 ^ m_out : ℝ) * 1 := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hge1 hcoeff_nn
    · by_cases hsmA : ((A2 u₁ v₁ u₂).card : ℝ) < threshA
      · have hge1 : (1 : ℝ) ≤ epsGood + (if αOf u₁ v₁ u₂ v₂ = α'Of u₁ v₁ u₂ v₂ then 1 else 0) +
            (if ((A2 u₁ v₁ u₂).card : ℝ) < threshA then 1 else 0) +
            (if ((B2 u₁ v₁ v₂).card : ℝ) < threshB then 1 else 0) := by
          rw [if_pos hsmA]; linarith
        calc nmErrSum (A2 u₁ v₁ u₂) (B2 u₁ v₁ v₂) W W' m_out
            ≤ 2 * ((A2 u₁ v₁ u₂).card : ℝ) * ((B2 u₁ v₁ v₂).card : ℝ) * (2 ^ m_out : ℝ) * 1 := by linarith
          _ ≤ _ := mul_le_mul_of_nonneg_left hge1 hcoeff_nn
      · by_cases hsmB : ((B2 u₁ v₁ v₂).card : ℝ) < threshB
        · have hge1 : (1 : ℝ) ≤ epsGood + (if αOf u₁ v₁ u₂ v₂ = α'Of u₁ v₁ u₂ v₂ then 1 else 0) +
              (if ((A2 u₁ v₁ u₂).card : ℝ) < threshA then 1 else 0) +
              (if ((B2 u₁ v₁ v₂).card : ℝ) < threshB then 1 else 0) := by
            rw [if_pos hsmB]; linarith
          calc nmErrSum (A2 u₁ v₁ u₂) (B2 u₁ v₁ v₂) W W' m_out
              ≤ 2 * ((A2 u₁ v₁ u₂).card : ℝ) * ((B2 u₁ v₁ v₂).card : ℝ) * (2 ^ m_out : ℝ) * 1 := by linarith
            _ ≤ _ := mul_le_mul_of_nonneg_left hge1 hcoeff_nn
        · -- GOOD CELL! Apply `good_cell_nmErrSum_le` + `hacb_sec`!
          have hgeA : threshA ≤ ((A2 u₁ v₁ u₂).card : ℝ) := not_lt.mp hsmA
          have hgeB : threshB ≤ ((B2 u₁ v₁ v₂).card : ℝ) := not_lt.mp hsmB
          set Ac := A2 u₁ v₁ u₂
          set Bc := B2 u₁ v₁ v₂
          set α := αOf u₁ v₁ u₂ v₂
          set α' := α'Of u₁ v₁ u₂ v₂
          have hsubA : Ac ⊆ A := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
          have hsubB : Bc ⊆ B := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
          have hAc_lt : ∀ x ∈ Ac, x < 2 ^ n := fun x hx => hA x (hsubA hx)
          have hBc_lt : ∀ y ∈ Bc, y < 2 ^ n := fun y hy => hB y (hsubB hy)
          have hAc_min : ∀ u, 2 ^ (9 * d / 10) * (Ac.filter fun x => (x / 2 ^ (4 * L₁)) % 2 ^ d = u).card ≤ Ac.card := by
            intro u
            have hfib := slice_fiber_card_le Ac n (4 * L₁) d u hAc_lt (by omega)
            have h1 : 2 ^ (9 * d / 10) * 2 ^ (n - d) ≤ 2 ^ (n - Δ - (10 * L₁ + τ)) := by
              rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
            have h2 : (2 ^ (n - Δ - (10 * L₁ + τ)) : ℝ) ≤ (Ac.card : ℝ) := by
              have hA_real : (2 ^ (n - Δ) : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hAcard
              have hdiv : (2 ^ (n - Δ) : ℝ) / (2 ^ (10 * L₁ + τ) : ℝ) ≤ threshA :=
                div_le_div_of_nonneg_right hA_real (by positivity)
              have hpow : (2 ^ (n - Δ - (10 * L₁ + τ)) : ℝ) = (2 ^ (n - Δ) : ℝ) / (2 ^ (10 * L₁ + τ) : ℝ) := by
                have hle : 10 * L₁ + τ ≤ n - Δ := by omega
                have : 2 ^ (n - Δ) = 2 ^ (n - Δ - (10 * L₁ + τ)) * 2 ^ (10 * L₁ + τ) := by
                  rw [← pow_add, Nat.sub_add_cancel hle]
                have hR : (2 ^ (n - Δ) : ℝ) = (2 ^ (n - Δ - (10 * L₁ + τ)) : ℝ) * (2 ^ (10 * L₁ + τ) : ℝ) := by
                  exact_mod_cast this
                rw [hR, mul_div_cancel_right₀ _ (by positivity)]
              linarith
            have h2N : 2 ^ (n - Δ - (10 * L₁ + τ)) ≤ Ac.card := by exact_mod_cast h2
            exact (Nat.mul_le_mul_left _ hfib).trans (h1.trans h2N)
          have hBc_min : ∀ v, 2 ^ (9 * d / 10) * (Bc.filter fun y => (y / 2 ^ (4 * L₁)) % 2 ^ d = v).card ≤ Bc.card := by
            intro v
            have hfib := slice_fiber_card_le Bc n (4 * L₁) d v hBc_lt (by omega)
            have h1 : 2 ^ (9 * d / 10) * 2 ^ (n - d) ≤ 2 ^ (n - Δ - (10 * L₁ + τ)) := by
              rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
            have h2 : (2 ^ (n - Δ - (10 * L₁ + τ)) : ℝ) ≤ (Bc.card : ℝ) := by
              have hB_real : (2 ^ (n - Δ) : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hBcard
              have hdiv : (2 ^ (n - Δ) : ℝ) / (2 ^ (10 * L₁ + τ) : ℝ) ≤ threshB :=
                div_le_div_of_nonneg_right hB_real (by positivity)
              have hpow : (2 ^ (n - Δ - (10 * L₁ + τ)) : ℝ) = (2 ^ (n - Δ) : ℝ) / (2 ^ (10 * L₁ + τ) : ℝ) := by
                have hle : 10 * L₁ + τ ≤ n - Δ := by omega
                have : 2 ^ (n - Δ) = 2 ^ (n - Δ - (10 * L₁ + τ)) * 2 ^ (10 * L₁ + τ) := by
                  rw [← pow_add, Nat.sub_add_cancel hle]
                have hR : (2 ^ (n - Δ) : ℝ) = (2 ^ (n - Δ - (10 * L₁ + τ)) : ℝ) * (2 ^ (10 * L₁ + τ) : ℝ) := by
                  exact_mod_cast this
                rw [hR, mul_div_cancel_right₀ _ (by positivity)]
              linarith
            have h2N : 2 ^ (n - Δ - (10 * L₁ + τ)) ≤ Bc.card := by exact_mod_cast h2
            exact (Nat.mul_le_mul_left _ hfib).trans (h1.trans h2N)
          obtain ⟨hα_l, hα'_l⟩ := hα_lt u₁ (Finset.mem_range.mp hu₁) v₁ (Finset.mem_range.mp hv₁)
            u₂ (Finset.mem_range.mp hu₂) v₂ (Finset.mem_range.mp hv₂)
          have hacb_nat := hacb_sec α α' hα_l hα'_l hcol Ac Bc
            (fun x => (x / 2 ^ (4 * L₁)) % 2 ^ d) (fun x => (f x / 2 ^ (4 * L₁)) % 2 ^ d)
            (fun y => (y / 2 ^ (4 * L₁)) % 2 ^ d) (fun y => (g y / 2 ^ (4 * L₁)) % 2 ^ d)
            (fun _ _ => ⟨Nat.mod_lt _ (by positivity), Nat.mod_lt _ (by positivity)⟩)
            (fun _ _ => ⟨Nat.mod_lt _ (by positivity), Nat.mod_lt _ (by positivity)⟩)
            hAc_min hBc_min
          let y3Fn (y : ℕ) : ℕ := (y / 2 ^ (4 * L₁)) % 2 ^ d
          let y3'Fn (y : ℕ) : ℕ := (g y / 2 ^ (4 * L₁)) % 2 ^ d
          let V_of (r x : ℕ) : ℕ := acb (2 ^ d, (x / 2 ^ (4 * L₁)) % 2 ^ d, r % 2 ^ d, α)
          let V'_of (r x : ℕ) : ℕ := acb (2 ^ d, (f x / 2 ^ (4 * L₁)) % 2 ^ d, r / 2 ^ d, α')
          have hV_r : ∀ y x, V_of (y3Fn y + 2 ^ d * y3'Fn y) x = acb (2 ^ d, (x / 2 ^ (4 * L₁)) % 2 ^ d, y3Fn y, α) := by
            intro y x; dsimp only [V_of]
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))]
          have hV'_r : ∀ y x, V'_of (y3Fn y + 2 ^ d * y3'Fn y) x = acb (2 ^ d, (f x / 2 ^ (4 * L₁)) % 2 ^ d, y3'Fn y, α') := by
            intro y x; dsimp only [V'_of]
            rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), zero_add]
          have hacb_real :
              ∑ y ∈ Bc, ∑ v' ∈ Finset.range (2 ^ m_acb), ∑ v ∈ Finset.range (2 ^ m_acb),
                |(2 ^ m_acb : ℝ) *
                    ((Ac.filter fun x => V_of (y3Fn y + 2 ^ d * y3'Fn y) x = v ∧ V'_of (y3Fn y + 2 ^ d * y3'Fn y) x = v').card : ℝ) -
                  ((Ac.filter fun x => V'_of (y3Fn y + 2 ^ d * y3'Fn y) x = v').card : ℝ)| ≤
              2 * (Ac.card : ℝ) * (Bc.card : ℝ) * (2 ^ m_acb : ℝ) * (1 / (2 ^ τ : ℝ)) := by
            have hcast : (2 ^ (d / c_e) : ℝ) *
                (∑ y ∈ Bc, ∑ v' ∈ Finset.range (2 ^ m_acb), ∑ v ∈ Finset.range (2 ^ m_acb),
                  |(2 ^ m_acb : ℝ) *
                      ((Ac.filter fun x => V_of (y3Fn y + 2 ^ d * y3'Fn y) x = v ∧ V'_of (y3Fn y + 2 ^ d * y3'Fn y) x = v').card : ℝ) -
                    ((Ac.filter fun x => V'_of (y3Fn y + 2 ^ d * y3'Fn y) x = v').card : ℝ)|) ≤
                2 * (Ac.card : ℝ) * (Bc.card : ℝ) * (2 ^ m_acb : ℝ) := by
              have hsum_eq : ∑ y ∈ Bc, ∑ v' ∈ Finset.range (2 ^ m_acb), ∑ v ∈ Finset.range (2 ^ m_acb),
                  |(2 ^ m_acb : ℝ) *
                      ((Ac.filter fun x => V_of (y3Fn y + 2 ^ d * y3'Fn y) x = v ∧ V'_of (y3Fn y + 2 ^ d * y3'Fn y) x = v').card : ℝ) -
                    ((Ac.filter fun x => V'_of (y3Fn y + 2 ^ d * y3'Fn y) x = v').card : ℝ)| =
                  ((∑ y ∈ Bc, ∑ v' ∈ Finset.range (2 ^ m_acb), ∑ v ∈ Finset.range (2 ^ m_acb),
                    Int.natAbs (((2 ^ m_acb : ℤ) * ((Ac.filter fun x =>
                      acb (2 ^ d, (x / 2 ^ (4 * L₁)) % 2 ^ d, (y / 2 ^ (4 * L₁)) % 2 ^ d, α) = v ∧
                      acb (2 ^ d, (f x / 2 ^ (4 * L₁)) % 2 ^ d, (g y / 2 ^ (4 * L₁)) % 2 ^ d, α') = v').card : ℤ)) -
                      ((Ac.filter fun x => acb (2 ^ d, (f x / 2 ^ (4 * L₁)) % 2 ^ d, (g y / 2 ^ (4 * L₁)) % 2 ^ d, α') = v').card : ℤ))) : ℝ) := by
                push_cast
                refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun v' _ => Finset.sum_congr rfl (fun v _ => ?_)))
                have hcz (z : ℤ) : ((Int.natAbs z : ℕ) : ℝ) = |(z : ℝ)| := by
                  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
                rw [hcz]; push_cast
                simp_rw [hV_r, hV'_r]; rfl
              rw [hsum_eq]
              exact_mod_cast hacb_nat
            have hdiv := (le_div_iff₀' (show (0 : ℝ) < (2 ^ (d / c_e) : ℝ) by positivity)).mpr hcast
            have hmono : 2 * (Ac.card : ℝ) * (Bc.card : ℝ) * (2 ^ m_acb : ℝ) / (2 ^ (d / c_e) : ℝ) ≤
                2 * (Ac.card : ℝ) * (Bc.card : ℝ) * (2 ^ m_acb : ℝ) * (1 / (2 ^ τ : ℝ)) := by
              rw [mul_one_div]
              exact div_le_div_of_nonneg_left (by positivity) (by positivity) (two_pow_le_two_pow_real htau_ce)
            exact hdiv.trans hmono
          have hdelta_ok : ∀ (S : Finset ℕ), S ⊆ Bc →
              ((Bc.card : ℝ) / ((2 ^ (2 * d + m_out + 2 * τ) : ℕ) : ℝ)) ≤ (S.card : ℝ) →
              (1 / 2 : ℝ) * Real.sqrt ((2 ^ m_out : ℝ) *
                (((2 ^ (n - 4 * d) : ℝ) / (S.card : ℝ)) + ((4 * d / L₂ : ℕ) : ℝ) / (2 ^ L₂ : ℝ))) ≤
              1 / (2 ^ τ : ℝ) := by
            intro S _ hS_ge
            have hS_lo : (2 ^ (n - Δ - 10 * L₁ - 2 * d - m_out - 3 * τ) : ℝ) ≤ (S.card : ℝ) := by
              have hB_real : (2 ^ (n - Δ) : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hBcard
              have hBc_lo : (2 ^ (n - Δ) : ℝ) / (2 ^ (10 * L₁ + τ) : ℝ) ≤ (Bc.card : ℝ) :=
                (div_le_div_of_nonneg_right hB_real (by positivity)).trans hgeB
              have hdiv2 : ((2 ^ (n - Δ) : ℝ) / (2 ^ (10 * L₁ + τ) : ℝ)) / ((2 ^ (2 * d + m_out + 2 * τ) : ℕ) : ℝ) ≤ (S.card : ℝ) :=
                (div_le_div_of_nonneg_right hBc_lo (by positivity)).trans hS_ge
              have hpow : (2 ^ (n - Δ - 10 * L₁ - 2 * d - m_out - 3 * τ) : ℝ) =
                  ((2 ^ (n - Δ) : ℝ) / (2 ^ (10 * L₁ + τ) : ℝ)) / ((2 ^ (2 * d + m_out + 2 * τ) : ℕ) : ℝ) := by
                have hle : (10 * L₁ + τ) + (2 * d + m_out + 2 * τ) ≤ n - Δ := by omega
                have heq : 2 ^ (n - Δ) = 2 ^ (n - Δ - 10 * L₁ - 2 * d - m_out - 3 * τ) *
                    (2 ^ (10 * L₁ + τ) * 2 ^ (2 * d + m_out + 2 * τ)) := by
                  rw [← pow_add, ← pow_add]; congr 1; omega
                have hR : (2 ^ (n - Δ) : ℝ) = (2 ^ (n - Δ - 10 * L₁ - 2 * d - m_out - 3 * τ) : ℝ) *
                    ((2 ^ (10 * L₁ + τ) : ℝ) * ((2 ^ (2 * d + m_out + 2 * τ) : ℕ) : ℝ)) := by
                  exact_mod_cast heq
                rw [hR, div_div, mul_div_cancel_right₀ _ (by positivity)]
              linarith
            have hS_pos : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (by positivity) hS_lo
            have hratio : (2 ^ (n - 4 * d) : ℝ) / (S.card : ℝ) ≤ 1 / (2 ^ L₂ : ℝ) := by
              have h1 : (2 ^ (n - 4 * d) : ℝ) / (S.card : ℝ) ≤
                  (2 ^ (n - 4 * d) : ℝ) / (2 ^ (n - Δ - 10 * L₁ - 2 * d - m_out - 3 * τ) : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hS_lo
              have h2 : (2 ^ (n - 4 * d) : ℝ) * (2 ^ L₂ : ℝ) ≤
                  (2 ^ (n - Δ - 10 * L₁ - 2 * d - m_out - 3 * τ) : ℝ) := by
                rw [← pow_add]; exact two_pow_le_two_pow_real (by omega)
              have h3 : (2 ^ (n - 4 * d) : ℝ) / (2 ^ (n - Δ - 10 * L₁ - 2 * d - m_out - 3 * τ) : ℝ) ≤ 1 / (2 ^ L₂ : ℝ) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact h2
              exact h1.trans h3
            have hrad : (2 ^ m_out : ℝ) * (((2 ^ (n - 4 * d) : ℝ) / (S.card : ℝ)) + ((4 * d / L₂ : ℕ) : ℝ) / (2 ^ L₂ : ℝ)) ≤
                (1 / (2 ^ τ : ℝ)) ^ 2 := by
              have h1 : ((2 ^ (n - 4 * d) : ℝ) / (S.card : ℝ)) + ((4 * d / L₂ : ℕ) : ℝ) / (2 ^ L₂ : ℝ) ≤
                  ((1 + 4 * d / L₂ : ℕ) : ℝ) / (2 ^ L₂ : ℝ) := by
                push_cast; rw [add_div]; linarith
              have h2 : ((1 + 4 * d / L₂ : ℕ) : ℝ) ≤ (2 ^ (L₂ / 4) : ℝ) := by exact_mod_cast hdy4_le
              have h3 : (2 ^ m_out : ℝ) * (((1 + 4 * d / L₂ : ℕ) : ℝ) / (2 ^ L₂ : ℝ)) ≤
                  (2 ^ (m_out + L₂ / 4) : ℝ) / (2 ^ L₂ : ℝ) := by
                rw [mul_div_assoc', pow_add]
                exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
              have h4 : (2 ^ (m_out + L₂ / 4) : ℝ) / (2 ^ L₂ : ℝ) ≤ (1 / (2 ^ τ : ℝ)) ^ 2 := by
                rw [div_pow, one_pow, ← pow_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
                exact two_pow_le_two_pow_real (by omega)
              exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (h3.trans h4)
            have hsq := Real.sqrt_le_sqrt hrad
            rw [Real.sqrt_sq (by positivity)] at hsq
            have htau_nn : (0 : ℝ) ≤ 1 / (2 ^ τ : ℝ) := by positivity
            linarith
          have hgood_cell := good_cell_nmErrSum_le (n := n) (d := d) (k₂ := k₂) (m_acb := m_acb)
            (m_out := m_out) (shift := 4 * L₁ + d) (τ := τ) h3L2_le (by omega) (by omega)
            Ac Bc hBc_lt y3Fn y3'Fn
            (fun _ _ => Nat.mod_lt _ (by positivity)) (fun _ _ => Nat.mod_lt _ (by positivity))
            V_of V'_of
            (fun r hr x _ => hacb_lt _ (Nat.mod_lt _ (by positivity)) _ (Nat.mod_lt _ (by positivity)) α hα_l)
            (fun r hr x _ => hacb_lt _ (Nat.mod_lt _ (by positivity)) _
              (by
                rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, ← two_mul]; exact hr) α' hα'_l)
            g (1 / (2 ^ τ : ℝ)) (1 / (2 ^ τ : ℝ)) (by positivity) hacb_real hdelta_ok
          have hnm_eq : nmErrSum Ac Bc W W' m_out =
              nmErrSum Ac Bc
                (fun x y => extOf (V_of (y3Fn y + 2 ^ d * y3'Fn y) x) y)
                (fun x y => extOf (V'_of (y3Fn y + 2 ^ d * y3'Fn y) x) (g y)) m_out := by
            unfold nmErrSum
            refine Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun w' _ => Finset.sum_congr rfl (fun w _ => ?_)))
            have hf1 : (Bc.filter fun y => W x y = w ∧ W' x y = w') =
                (Bc.filter fun y => extOf (V_of (y3Fn y + 2 ^ d * y3'Fn y) x) y = w ∧
                  extOf (V'_of (y3Fn y + 2 ^ d * y3'Fn y) x) (g y) = w') := by
              ext y; simp only [Finset.mem_filter]
              refine and_congr_right (fun hy => ?_)
              obtain ⟨ha1, ha2⟩ := hadv_const u₁ v₁ u₂ v₂ x hx y hy
              rw [hW_unfold x y, hV_r y x, ha1]
              have hW'u : W' x y = extOf (acb (2 ^ d, (f x / 2 ^ (4 * L₁)) % 2 ^ d, (g y / 2 ^ (4 * L₁)) % 2 ^ d, adv (f x) (g y))) (g y) :=
                hW_unfold (f x) (g y)
              rw [hW'u, hV'_r y x, ha2]
            have hf2 : (Bc.filter fun y => W' x y = w') =
                (Bc.filter fun y => extOf (V'_of (y3Fn y + 2 ^ d * y3'Fn y) x) (g y) = w') := by
              ext y; simp only [Finset.mem_filter]
              refine and_congr_right (fun hy => ?_)
              obtain ⟨_, ha2⟩ := hadv_const u₁ v₁ u₂ v₂ x hx y hy
              have hW'u : W' x y = extOf (acb (2 ^ d, (f x / 2 ^ (4 * L₁)) % 2 ^ d, (g y / 2 ^ (4 * L₁)) % 2 ^ d, adv (f x) (g y))) (g y) :=
                hW_unfold (f x) (g y)
              rw [hW'u, hV'_r y x, ha2]
            rw [hf1, hf2]
          rw [hnm_eq]
          have h5 : (2 / (2 ^ τ : ℝ) + 1 / (2 ^ τ : ℝ) + 2 * (1 / (2 ^ τ : ℝ))) ≤
              epsGood + (if α = α' then 1 else 0) +
                (if (Ac.card : ℝ) < threshA then 1 else 0) +
                (if (Bc.card : ℝ) < threshB then 1 else 0) := by
            have h5eq : (2 : ℝ) / (2 ^ τ : ℝ) + 1 / (2 ^ τ : ℝ) + 2 * (1 / (2 ^ τ : ℝ)) = epsGood := by
              dsimp only [epsGood]; ring
            linarith
          exact hgood_cell.trans (mul_le_mul_of_nonneg_left h5 hcoeff_nn)
  have hsum_A2 : ∀ u₁ v₁, ∑ u₂ ∈ Finset.range (2 ^ (2 * L₁)), ((A2 u₁ v₁ u₂).card : ℝ) = ((A1 u₁).card : ℝ) := by
    intro u₁ v₁
    have hnat : ∑ u₂ ∈ Finset.range (2 ^ (2 * L₁)), (A2 u₁ v₁ u₂).card = (A1 u₁).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, A2]
        exact ⟨fun ⟨_, _, hx, _⟩ => hx, fun hx => ⟨u2Fn u₁ v₁ x, hu2_lt u₁ v₁ x, hx, rfl⟩⟩
      · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
        exact hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    exact_mod_cast hnat
  have hsum_B2 : ∀ u₁ v₁, ∑ v₂ ∈ Finset.range (2 ^ (2 * L₁)), ((B2 u₁ v₁ v₂).card : ℝ) = ((B1 v₁).card : ℝ) := by
    intro u₁ v₁
    have hnat : ∑ v₂ ∈ Finset.range (2 ^ (2 * L₁)), (B2 u₁ v₁ v₂).card = (B1 v₁).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext y; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, B2]
        exact ⟨fun ⟨_, _, hy, _⟩ => hy, fun hy => ⟨v2Fn u₁ v₁ y, hv2_lt u₁ v₁ y, hy, rfl⟩⟩
      · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro y h1 h2
        exact hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    exact_mod_cast hnat
  have hsum_A1 : ∑ u₁ ∈ Finset.range (2 ^ (8 * L₁)), ((A1 u₁).card : ℝ) = (A.card : ℝ) := by
    have hnat : ∑ u₁ ∈ Finset.range (2 ^ (8 * L₁)), (A1 u₁).card = A.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, A1]
        exact ⟨fun ⟨_, _, hx, _⟩ => hx, fun hx => ⟨u1Fn x, hu1_lt x, hx, rfl⟩⟩
      · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
        exact hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    exact_mod_cast hnat
  have hsum_B1 : ∑ v₁ ∈ Finset.range (2 ^ (8 * L₁)), ((B1 v₁).card : ℝ) = (B.card : ℝ) := by
    have hnat : ∑ v₁ ∈ Finset.range (2 ^ (8 * L₁)), (B1 v₁).card = B.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext y; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, B1]
        exact ⟨fun ⟨_, _, hy, _⟩ => hy, fun hy => ⟨v1Fn y, hv1_lt y, hy, rfl⟩⟩
      · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro y h1 h2
        exact hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    exact_mod_cast hnat
  have hsum_all :
      ∑ u₁ ∈ Finset.range (2 ^ (8 * L₁)), ∑ v₁ ∈ Finset.range (2 ^ (8 * L₁)),
      ∑ u₂ ∈ Finset.range (2 ^ (2 * L₁)), ∑ v₂ ∈ Finset.range (2 ^ (2 * L₁)),
        ((A2 u₁ v₁ u₂).card : ℝ) * ((B2 u₁ v₁ v₂).card : ℝ) = (A.card : ℝ) * (B.card : ℝ) := by
    have h1 : ∀ u₁ v₁,
        ∑ u₂ ∈ Finset.range (2 ^ (2 * L₁)), ∑ v₂ ∈ Finset.range (2 ^ (2 * L₁)),
          ((A2 u₁ v₁ u₂).card : ℝ) * ((B2 u₁ v₁ v₂).card : ℝ) = ((A1 u₁).card : ℝ) * ((B1 v₁).card : ℝ) := by
      intro u₁ v₁
      simp_rw [← Finset.mul_sum, hsum_B2, ← Finset.sum_mul, hsum_A2]
    simp_rw [h1, ← Finset.mul_sum, hsum_B1, ← Finset.sum_mul, hsum_A1]
  have hsum_col :
      ∑ u₁ ∈ Finset.range (2 ^ (8 * L₁)), ∑ v₁ ∈ Finset.range (2 ^ (8 * L₁)),
      ∑ u₂ ∈ Finset.range (2 ^ (2 * L₁)), ∑ v₂ ∈ Finset.range (2 ^ (2 * L₁)),
        ((A2 u₁ v₁ u₂).card : ℝ) * ((B2 u₁ v₁ v₂).card : ℝ) *
          (if αOf u₁ v₁ u₂ v₂ = α'Of u₁ v₁ u₂ v₂ then (1 : ℝ) else 0) ≤
      (A.card : ℝ) * (B.card : ℝ) * (2 / (2 ^ τ : ℝ)) := by
    have hcard_eq :
        ∑ u₁ ∈ Finset.range (2 ^ (8 * L₁)), ∑ v₁ ∈ Finset.range (2 ^ (8 * L₁)),
        ∑ u₂ ∈ Finset.range (2 ^ (2 * L₁)), ∑ v₂ ∈ Finset.range (2 ^ (2 * L₁)),
          ((A2 u₁ v₁ u₂).card : ℝ) * ((B2 u₁ v₁ v₂).card : ℝ) *
            (if αOf u₁ v₁ u₂ v₂ = α'Of u₁ v₁ u₂ v₂ then (1 : ℝ) else 0) =
        (((A ×ˢ B).filter fun p => adv p.1 p.2 = adv (f p.1) (g p.2)).card : ℝ) := by
      have hnat :
          ∑ u₁ ∈ Finset.range (2 ^ (8 * L₁)), ∑ v₁ ∈ Finset.range (2 ^ (8 * L₁)),
          ∑ u₂ ∈ Finset.range (2 ^ (2 * L₁)), ∑ v₂ ∈ Finset.range (2 ^ (2 * L₁)),
            (if αOf u₁ v₁ u₂ v₂ = α'Of u₁ v₁ u₂ v₂ then (A2 u₁ v₁ u₂).card * (B2 u₁ v₁ v₂).card else 0) =
          ((A ×ˢ B).filter fun p => adv p.1 p.2 = adv (f p.1) (g p.2)).card := by
        have hstep : ∀ u₁ v₁ u₂ v₂,
            (if αOf u₁ v₁ u₂ v₂ = α'Of u₁ v₁ u₂ v₂ then (A2 u₁ v₁ u₂).card * (B2 u₁ v₁ v₂).card else 0) =
            ((A2 u₁ v₁ u₂ ×ˢ B2 u₁ v₁ v₂).filter fun p => adv p.1 p.2 = adv (f p.1) (g p.2)).card := by
          intro u₁ v₁ u₂ v₂
          by_cases h : αOf u₁ v₁ u₂ v₂ = α'Of u₁ v₁ u₂ v₂
          · rw [if_pos h]
            have hf : ((A2 u₁ v₁ u₂ ×ˢ B2 u₁ v₁ v₂).filter fun p => adv p.1 p.2 = adv (f p.1) (g p.2)) =
                A2 u₁ v₁ u₂ ×ˢ B2 u₁ v₁ v₂ := by
              rw [Finset.filter_eq_self]
              intro p hp
              obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
              obtain ⟨h1, h2⟩ := hadv_const u₁ v₁ u₂ v₂ p.1 hx p.2 hy
              rw [h1, h2, h]
            rw [hf, Finset.card_product]
          · rw [if_neg h]
            have hf : ((A2 u₁ v₁ u₂ ×ˢ B2 u₁ v₁ v₂).filter fun p => adv p.1 p.2 = adv (f p.1) (g p.2)) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro p hp heq
              obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
              obtain ⟨h1, h2⟩ := hadv_const u₁ v₁ u₂ v₂ p.1 hx p.2 hy
              exact h (h1.symm.trans (heq.trans h2))
            rw [hf, Finset.card_empty]
        simp_rw [hstep]
        have hpartP : ∀ (S : Finset (ℕ × ℕ)) (q : ℕ × ℕ → ℕ) (M : ℕ), (∀ p ∈ S, q p < M) →
            ∑ i ∈ Finset.range M, (S.filter fun p => q p = i).card = S.card := by
          intro S q M hq
          rw [← Finset.card_biUnion]
          · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
            exact ⟨fun ⟨_, _, hp, _⟩ => hp, fun hp => ⟨q p, hq p hp, hp, rfl⟩⟩
          · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
            exact hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have h1 : ∀ u₁ v₁ u₂,
            ∑ v₂ ∈ Finset.range (2 ^ (2 * L₁)),
              ((A2 u₁ v₁ u₂ ×ˢ B2 u₁ v₁ v₂).filter fun p => adv p.1 p.2 = adv (f p.1) (g p.2)).card =
            ((A2 u₁ v₁ u₂ ×ˢ B1 v₁).filter fun p => adv p.1 p.2 = adv (f p.1) (g p.2)).card := by
          intro u₁ v₁ u₂
          have hrew : ∀ v₂,
              ((A2 u₁ v₁ u₂ ×ˢ B2 u₁ v₁ v₂).filter fun p => adv p.1 p.2 = adv (f p.1) (g p.2)) =
              (((A2 u₁ v₁ u₂ ×ˢ B1 v₁).filter fun p => adv p.1 p.2 = adv (f p.1) (g p.2)).filter
                fun p => v2Fn u₁ v₁ p.2 = v₂) := by
            intro v₂; ext p; simp only [Finset.mem_filter, Finset.mem_product, B2]
            exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨⟨h1, h2⟩, h4⟩, h3⟩,
                   fun ⟨⟨⟨h1, h2⟩, h4⟩, h3⟩ => ⟨⟨h1, h2, h3⟩, h4⟩⟩
          simp_rw [hrew]
          exact hpartP _ (fun p => v2Fn u₁ v₁ p.2) _ (fun p _ => hv2_lt u₁ v₁ p.2)
        have h2 : ∀ u₁ v₁,
            ∑ u₂ ∈ Finset.range (2 ^ (2 * L₁)),
              ((A2 u₁ v₁ u₂ ×ˢ B1 v₁).filter fun p => adv p.1 p.2 = adv (f p.1) (g p.2)).card =
            ((A1 u₁ ×ˢ B1 v₁).filter fun p => adv p.1 p.2 = adv (f p.1) (g p.2)).card := by
          intro u₁ v₁
          have hrew : ∀ u₂,
              ((A2 u₁ v₁ u₂ ×ˢ B1 v₁).filter fun p => adv p.1 p.2 = adv (f p.1) (g p.2)) =
              (((A1 u₁ ×ˢ B1 v₁).filter fun p => adv p.1 p.2 = adv (f p.1) (g p.2)).filter
                fun p => u2Fn u₁ v₁ p.1 = u₂) := by
            intro u₂; ext p; simp only [Finset.mem_filter, Finset.mem_product, A2]
            exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨⟨⟨h1, h3⟩, h4⟩, h2⟩,
                   fun ⟨⟨⟨h1, h3⟩, h4⟩, h2⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
          simp_rw [hrew]
          exact hpartP _ (fun p => u2Fn u₁ v₁ p.1) _ (fun p _ => hu2_lt u₁ v₁ p.1)
        have h3 : ∀ u₁,
            ∑ v₁ ∈ Finset.range (2 ^ (8 * L₁)),
              ((A1 u₁ ×ˢ B1 v₁).filter fun p => adv p.1 p.2 = adv (f p.1) (g p.2)).card =
            ((A1 u₁ ×ˢ B).filter fun p => adv p.1 p.2 = adv (f p.1) (g p.2)).card := by
          intro u₁
          have hrew : ∀ v₁,
              ((A1 u₁ ×ˢ B1 v₁).filter fun p => adv p.1 p.2 = adv (f p.1) (g p.2)) =
              (((A1 u₁ ×ˢ B).filter fun p => adv p.1 p.2 = adv (f p.1) (g p.2)).filter
                fun p => v1Fn p.2 = v₁) := by
            intro v₁; ext p; simp only [Finset.mem_filter, Finset.mem_product, B1]
            exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨⟨h1, h2⟩, h4⟩, h3⟩,
                   fun ⟨⟨⟨h1, h2⟩, h4⟩, h3⟩ => ⟨⟨h1, h2, h3⟩, h4⟩⟩
          simp_rw [hrew]
          exact hpartP _ (fun p => v1Fn p.2) _ (fun p _ => hv1_lt p.2)
        have h4 :
            ∑ u₁ ∈ Finset.range (2 ^ (8 * L₁)),
              ((A1 u₁ ×ˢ B).filter fun p => adv p.1 p.2 = adv (f p.1) (g p.2)).card =
            ((A ×ˢ B).filter fun p => adv p.1 p.2 = adv (f p.1) (g p.2)).card := by
          have hrew : ∀ u₁,
              ((A1 u₁ ×ˢ B).filter fun p => adv p.1 p.2 = adv (f p.1) (g p.2)) =
              (((A ×ˢ B).filter fun p => adv p.1 p.2 = adv (f p.1) (g p.2)).filter
                fun p => u1Fn p.1 = u₁) := by
            intro u₁; ext p; simp only [Finset.mem_filter, Finset.mem_product, A1]
            exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨⟨⟨h1, h3⟩, h4⟩, h2⟩,
                   fun ⟨⟨⟨h1, h3⟩, h4⟩, h2⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
          simp_rw [hrew]
          exact hpartP _ (fun p => u1Fn p.1) _ (fun p _ => hu1_lt p.1)
        simp_rw [h1, h2, h3, h4]
      rw [← hnat]
      push_cast
      refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
        Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by split_ifs <;> ring))))
    rw [hcard_eq]
    have hcol_raw :
        (((A ×ˢ B).filter fun p => adv p.1 p.2 = adv (f p.1) (g p.2)).card : ℝ) ≤
        (A.card : ℝ) * (B.card : ℝ) *
          (((d_code : ℝ) / (2 ^ L₁ : ℝ)) +
            Real.sqrt (((2 ^ L₁ : ℝ) ^ 5) *
              ((2 ^ (n - 4 * L₁) : ℝ) / (A.card : ℝ)) *
              ((2 ^ (n - 4 * L₁) : ℝ) / (B.card : ℝ)))) := by
      rcases hnofix with hf_ne | hg_ne
      · exact advice_collision_left (k₁ := k₁) (by omega) A B hA hB hAne hBne f g hf_lt hf_ne
      · exact advice_collision_right (k₁ := k₁) (by omega) A B hA hB hAne hBne f g hg_lt hg_ne
    have hterm1 : (d_code : ℝ) / (2 ^ L₁ : ℝ) ≤ 1 / (2 ^ τ : ℝ) := by
      have hd_cast : (d_code : ℝ) ≤ (2 ^ (L₁ / 2) : ℝ) := by exact_mod_cast hdcode_le
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc (d_code : ℝ) * (2 ^ τ : ℝ)
          ≤ (2 ^ (L₁ / 2) : ℝ) * (2 ^ τ : ℝ) := mul_le_mul_of_nonneg_right hd_cast (by positivity)
        _ = (2 ^ (L₁ / 2 + τ) : ℝ) := (pow_add 2 _ _).symm
        _ ≤ (2 ^ L₁ : ℝ) := two_pow_le_two_pow_real (by omega)
    have hterm2 : Real.sqrt (((2 ^ L₁ : ℝ) ^ 5) *
        ((2 ^ (n - 4 * L₁) : ℝ) / (A.card : ℝ)) * ((2 ^ (n - 4 * L₁) : ℝ) / (B.card : ℝ))) ≤ 1 / (2 ^ τ : ℝ) := by
      have hA_R : (2 ^ (n - Δ) : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hAcard
      have hB_R : (2 ^ (n - Δ) : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hBcard
      have h1 : (2 ^ (n - 4 * L₁) : ℝ) / (A.card : ℝ) ≤ (2 ^ (n - 4 * L₁) : ℝ) / (2 ^ (n - Δ) : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hA_R
      have h2 : (2 ^ (n - 4 * L₁) : ℝ) / (B.card : ℝ) ≤ (2 ^ (n - 4 * L₁) : ℝ) / (2 ^ (n - Δ) : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hB_R
      have hrad : ((2 ^ L₁ : ℝ) ^ 5) * ((2 ^ (n - 4 * L₁) : ℝ) / (A.card : ℝ)) *
          ((2 ^ (n - 4 * L₁) : ℝ) / (B.card : ℝ)) ≤ (1 / (2 ^ τ : ℝ)) ^ 2 := by
        calc
          ((2 ^ L₁ : ℝ) ^ 5) * ((2 ^ (n - 4 * L₁) : ℝ) / (A.card : ℝ)) *
              ((2 ^ (n - 4 * L₁) : ℝ) / (B.card : ℝ))
            ≤ ((2 ^ L₁ : ℝ) ^ 5) * ((2 ^ (n - 4 * L₁) : ℝ) / (2 ^ (n - Δ) : ℝ)) *
              ((2 ^ (n - 4 * L₁) : ℝ) / (2 ^ (n - Δ) : ℝ)) := by
              have ha := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2 ^ L₁ : ℝ) ^ 5 by positivity)
              exact mul_le_mul ha h2 (by positivity) (by positivity)
          _ = (2 ^ (5 * L₁ + 2 * (n - 4 * L₁)) : ℝ) / (2 ^ (2 * (n - Δ)) : ℝ) := by
              rw [← pow_mul, mul_assoc, div_mul_div_comm, ← mul_div_assoc, ← pow_add, ← pow_add, ← pow_add]
              congr 1 <;> [congr 1; congr 1] <;> omega
          _ ≤ (1 / (2 ^ τ : ℝ)) ^ 2 := by
              rw [div_pow, one_pow, ← pow_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
              exact two_pow_le_two_pow_real (by omega)
      calc _ ≤ Real.sqrt ((1 / (2 ^ τ : ℝ)) ^ 2) := Real.sqrt_le_sqrt hrad
        _ = 1 / (2 ^ τ : ℝ) := Real.sqrt_sq (by positivity)
    have hsum12 : (d_code : ℝ) / (2 ^ L₁ : ℝ) +
        Real.sqrt (((2 ^ L₁ : ℝ) ^ 5) *
          ((2 ^ (n - 4 * L₁) : ℝ) / (A.card : ℝ)) * ((2 ^ (n - 4 * L₁) : ℝ) / (B.card : ℝ))) ≤
        2 / (2 ^ τ : ℝ) := by
      have h2t : (1 : ℝ) / (2 ^ τ : ℝ) + 1 / (2 ^ τ : ℝ) = 2 / (2 ^ τ : ℝ) := by ring
      linarith
    exact hcol_raw.trans (mul_le_mul_of_nonneg_left hsum12 (by positivity))
  have hsum_smA :
      ∑ u₁ ∈ Finset.range (2 ^ (8 * L₁)), ∑ v₁ ∈ Finset.range (2 ^ (8 * L₁)),
      ∑ u₂ ∈ Finset.range (2 ^ (2 * L₁)), ∑ v₂ ∈ Finset.range (2 ^ (2 * L₁)),
        ((A2 u₁ v₁ u₂).card : ℝ) * ((B2 u₁ v₁ v₂).card : ℝ) *
          (if ((A2 u₁ v₁ u₂).card : ℝ) < threshA then (1 : ℝ) else 0) ≤
      (A.card : ℝ) * (B.card : ℝ) * (1 / (2 ^ τ : ℝ)) := by
    have hinner : ∀ u₁ v₁,
        ∑ u₂ ∈ Finset.range (2 ^ (2 * L₁)), ∑ v₂ ∈ Finset.range (2 ^ (2 * L₁)),
          ((A2 u₁ v₁ u₂).card : ℝ) * ((B2 u₁ v₁ v₂).card : ℝ) *
            (if ((A2 u₁ v₁ u₂).card : ℝ) < threshA then (1 : ℝ) else 0) ≤
        ((2 ^ (2 * L₁) : ℝ) * threshA) * ((B1 v₁).card : ℝ) := by
      intro u₁ v₁
      have h1 : ∀ u₂,
          ∑ v₂ ∈ Finset.range (2 ^ (2 * L₁)),
            ((A2 u₁ v₁ u₂).card : ℝ) * ((B2 u₁ v₁ v₂).card : ℝ) *
              (if ((A2 u₁ v₁ u₂).card : ℝ) < threshA then (1 : ℝ) else 0) =
          (((A2 u₁ v₁ u₂).card : ℝ) * (if ((A2 u₁ v₁ u₂).card : ℝ) < threshA then (1 : ℝ) else 0)) * ((B1 v₁).card : ℝ) := by
        intro u₂
        rw [← hsum_B2 u₁ v₁, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun _ _ => by ring)
      simp_rw [h1, ← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      calc
        ∑ u₂ ∈ Finset.range (2 ^ (2 * L₁)),
            ((A2 u₁ v₁ u₂).card : ℝ) * (if ((A2 u₁ v₁ u₂).card : ℝ) < threshA then (1 : ℝ) else 0)
          ≤ ∑ _u₂ ∈ Finset.range (2 ^ (2 * L₁)), threshA := by
            refine Finset.sum_le_sum (fun u₂ _ => ?_)
            split_ifs with h
            · linarith
            · simp only [mul_zero]; positivity
        _ = (2 ^ (2 * L₁) : ℝ) * threshA := by simp
    calc
      ∑ u₁ ∈ Finset.range (2 ^ (8 * L₁)), ∑ v₁ ∈ Finset.range (2 ^ (8 * L₁)), _
        ≤ ∑ _u₁ ∈ Finset.range (2 ^ (8 * L₁)), ∑ v₁ ∈ Finset.range (2 ^ (8 * L₁)),
            ((2 ^ (2 * L₁) : ℝ) * threshA) * ((B1 v₁).card : ℝ) :=
          Finset.sum_le_sum (fun u₁ _ => Finset.sum_le_sum (fun v₁ _ => hinner u₁ v₁))
      _ = (2 ^ (8 * L₁) : ℝ) * ((2 ^ (2 * L₁) : ℝ) * threshA) * (B.card : ℝ) := by
          simp_rw [← Finset.mul_sum, hsum_B1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; ring
      _ = (A.card : ℝ) * (B.card : ℝ) * (1 / (2 ^ τ : ℝ)) := by
          dsimp only [threshA]
          have hpow : (2 ^ (10 * L₁ + τ) : ℝ) = (2 ^ (8 * L₁) : ℝ) * (2 ^ (2 * L₁) : ℝ) * (2 ^ τ : ℝ) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          rw [hpow]
          have h1 : (2 ^ (8 * L₁) : ℝ) ≠ 0 := by positivity
          have h2 : (2 ^ (2 * L₁) : ℝ) ≠ 0 := by positivity
          have h3 : (2 ^ τ : ℝ) ≠ 0 := by positivity
          field_simp [h1, h2, h3]
  have hsum_smB :
      ∑ u₁ ∈ Finset.range (2 ^ (8 * L₁)), ∑ v₁ ∈ Finset.range (2 ^ (8 * L₁)),
      ∑ u₂ ∈ Finset.range (2 ^ (2 * L₁)), ∑ v₂ ∈ Finset.range (2 ^ (2 * L₁)),
        ((A2 u₁ v₁ u₂).card : ℝ) * ((B2 u₁ v₁ v₂).card : ℝ) *
          (if ((B2 u₁ v₁ v₂).card : ℝ) < threshB then (1 : ℝ) else 0) ≤
      (A.card : ℝ) * (B.card : ℝ) * (1 / (2 ^ τ : ℝ)) := by
    have hinner : ∀ u₁ v₁,
        ∑ u₂ ∈ Finset.range (2 ^ (2 * L₁)), ∑ v₂ ∈ Finset.range (2 ^ (2 * L₁)),
          ((A2 u₁ v₁ u₂).card : ℝ) * ((B2 u₁ v₁ v₂).card : ℝ) *
            (if ((B2 u₁ v₁ v₂).card : ℝ) < threshB then (1 : ℝ) else 0) ≤
        ((A1 u₁).card : ℝ) * ((2 ^ (2 * L₁) : ℝ) * threshB) := by
      intro u₁ v₁
      have h1 : ∀ u₂,
          ∑ v₂ ∈ Finset.range (2 ^ (2 * L₁)),
            ((A2 u₁ v₁ u₂).card : ℝ) * ((B2 u₁ v₁ v₂).card : ℝ) *
              (if ((B2 u₁ v₁ v₂).card : ℝ) < threshB then (1 : ℝ) else 0) ≤
          ((A2 u₁ v₁ u₂).card : ℝ) * ((2 ^ (2 * L₁) : ℝ) * threshB) := by
        intro u₂
        have hrew : ∑ v₂ ∈ Finset.range (2 ^ (2 * L₁)),
            ((A2 u₁ v₁ u₂).card : ℝ) * ((B2 u₁ v₁ v₂).card : ℝ) *
              (if ((B2 u₁ v₁ v₂).card : ℝ) < threshB then (1 : ℝ) else 0) =
            ((A2 u₁ v₁ u₂).card : ℝ) * ∑ v₂ ∈ Finset.range (2 ^ (2 * L₁)),
              ((B2 u₁ v₁ v₂).card : ℝ) * (if ((B2 u₁ v₁ v₂).card : ℝ) < threshB then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
        rw [hrew]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        calc
          ∑ v₂ ∈ Finset.range (2 ^ (2 * L₁)),
              ((B2 u₁ v₁ v₂).card : ℝ) * (if ((B2 u₁ v₁ v₂).card : ℝ) < threshB then (1 : ℝ) else 0)
            ≤ ∑ _v₂ ∈ Finset.range (2 ^ (2 * L₁)), threshB := by
              refine Finset.sum_le_sum (fun v₂ _ => ?_)
              split_ifs with h
              · linarith
              · simp only [mul_zero]; positivity
          _ = (2 ^ (2 * L₁) : ℝ) * threshB := by simp
      calc
        ∑ u₂ ∈ Finset.range (2 ^ (2 * L₁)), _
          ≤ ∑ u₂ ∈ Finset.range (2 ^ (2 * L₁)), ((A2 u₁ v₁ u₂).card : ℝ) * ((2 ^ (2 * L₁) : ℝ) * threshB) :=
            Finset.sum_le_sum (fun u₂ _ => h1 u₂)
        _ = ((A1 u₁).card : ℝ) * ((2 ^ (2 * L₁) : ℝ) * threshB) := by
            rw [← Finset.sum_mul, hsum_A2]
    calc
      ∑ u₁ ∈ Finset.range (2 ^ (8 * L₁)), ∑ v₁ ∈ Finset.range (2 ^ (8 * L₁)), _
        ≤ ∑ u₁ ∈ Finset.range (2 ^ (8 * L₁)), ∑ _v₁ ∈ Finset.range (2 ^ (8 * L₁)),
            ((A1 u₁).card : ℝ) * ((2 ^ (2 * L₁) : ℝ) * threshB) :=
          Finset.sum_le_sum (fun u₁ _ => Finset.sum_le_sum (fun v₁ _ => hinner u₁ v₁))
      _ = (A.card : ℝ) * ((2 ^ (8 * L₁) : ℝ) * ((2 ^ (2 * L₁) : ℝ) * threshB)) := by
          simp_rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [← Finset.mul_sum, ← Finset.sum_mul, hsum_A1]; push_cast; ring
      _ = (A.card : ℝ) * (B.card : ℝ) * (1 / (2 ^ τ : ℝ)) := by
          dsimp only [threshB]
          have hpow : (2 ^ (10 * L₁ + τ) : ℝ) = (2 ^ (8 * L₁) : ℝ) * (2 ^ (2 * L₁) : ℝ) * (2 ^ τ : ℝ) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          rw [hpow]
          have h1 : (2 ^ (8 * L₁) : ℝ) ≠ 0 := by positivity
          have h2 : (2 ^ (2 * L₁) : ℝ) ≠ 0 := by positivity
          have h3 : (2 ^ τ : ℝ) ≠ 0 := by positivity
          field_simp [h1, h2, h3]
  have hcombine : nmErrSum A B W W' m_out ≤
      2 * (A.card : ℝ) * (B.card : ℝ) * (2 ^ m_out : ℝ) * (9 / (2 ^ τ : ℝ)) := by
    have h1 := hpart_all.trans
      (Finset.sum_le_sum fun u₁ hu₁ => Finset.sum_le_sum fun v₁ hv₁ =>
        Finset.sum_le_sum fun u₂ hu₂ => Finset.sum_le_sum fun v₂ hv₂ =>
          hcell_bound u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂)
    have hexpand :
        ∑ u₁ ∈ Finset.range (2 ^ (8 * L₁)), ∑ v₁ ∈ Finset.range (2 ^ (8 * L₁)),
        ∑ u₂ ∈ Finset.range (2 ^ (2 * L₁)), ∑ v₂ ∈ Finset.range (2 ^ (2 * L₁)),
          2 * ((A2 u₁ v₁ u₂).card : ℝ) * ((B2 u₁ v₁ v₂).card : ℝ) * (2 ^ m_out : ℝ) *
            (epsGood +
              (if αOf u₁ v₁ u₂ v₂ = α'Of u₁ v₁ u₂ v₂ then 1 else 0) +
              (if ((A2 u₁ v₁ u₂).card : ℝ) < threshA then 1 else 0) +
              (if ((B2 u₁ v₁ v₂).card : ℝ) < threshB then 1 else 0)) =
        2 * (2 ^ m_out : ℝ) * (
          epsGood * (∑ u₁ ∈ Finset.range (2 ^ (8 * L₁)), ∑ v₁ ∈ Finset.range (2 ^ (8 * L₁)),
            ∑ u₂ ∈ Finset.range (2 ^ (2 * L₁)), ∑ v₂ ∈ Finset.range (2 ^ (2 * L₁)),
              ((A2 u₁ v₁ u₂).card : ℝ) * ((B2 u₁ v₁ v₂).card : ℝ)) +
          (∑ u₁ ∈ Finset.range (2 ^ (8 * L₁)), ∑ v₁ ∈ Finset.range (2 ^ (8 * L₁)),
            ∑ u₂ ∈ Finset.range (2 ^ (2 * L₁)), ∑ v₂ ∈ Finset.range (2 ^ (2 * L₁)),
              ((A2 u₁ v₁ u₂).card : ℝ) * ((B2 u₁ v₁ v₂).card : ℝ) *
                (if αOf u₁ v₁ u₂ v₂ = α'Of u₁ v₁ u₂ v₂ then (1 : ℝ) else 0)) +
          (∑ u₁ ∈ Finset.range (2 ^ (8 * L₁)), ∑ v₁ ∈ Finset.range (2 ^ (8 * L₁)),
            ∑ u₂ ∈ Finset.range (2 ^ (2 * L₁)), ∑ v₂ ∈ Finset.range (2 ^ (2 * L₁)),
              ((A2 u₁ v₁ u₂).card : ℝ) * ((B2 u₁ v₁ v₂).card : ℝ) *
                (if ((A2 u₁ v₁ u₂).card : ℝ) < threshA then (1 : ℝ) else 0)) +
          (∑ u₁ ∈ Finset.range (2 ^ (8 * L₁)), ∑ v₁ ∈ Finset.range (2 ^ (8 * L₁)),
            ∑ u₂ ∈ Finset.range (2 ^ (2 * L₁)), ∑ v₂ ∈ Finset.range (2 ^ (2 * L₁)),
              ((A2 u₁ v₁ u₂).card : ℝ) * ((B2 u₁ v₁ v₂).card : ℝ) *
                (if ((B2 u₁ v₁ v₂).card : ℝ) < threshB then (1 : ℝ) else 0))) := by
      simp_rw [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
        Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))))
    rw [hexpand, hsum_all] at h1
    have hsum4 : epsGood * ((A.card : ℝ) * (B.card : ℝ)) +
        (A.card : ℝ) * (B.card : ℝ) * (2 / (2 ^ τ : ℝ)) +
        (A.card : ℝ) * (B.card : ℝ) * (1 / (2 ^ τ : ℝ)) +
        (A.card : ℝ) * (B.card : ℝ) * (1 / (2 ^ τ : ℝ)) =
        (A.card : ℝ) * (B.card : ℝ) * (9 / (2 ^ τ : ℝ)) := by
      dsimp only [epsGood]; ring
    have hinner_le := add_le_add (add_le_add (add_le_add (le_refl (epsGood * ((A.card : ℝ) * (B.card : ℝ)))) hsum_col) hsum_smA) hsum_smB
    calc nmErrSum A B W W' m_out
        ≤ 2 * (2 ^ m_out : ℝ) * ((A.card : ℝ) * (B.card : ℝ) * (9 / (2 ^ τ : ℝ))) :=
          h1.trans (mul_le_mul_of_nonneg_left (hinner_le.trans_eq hsum4) (by positivity))
      _ = _ := by ring
  have h9_le : 9 / (2 ^ τ : ℝ) ≤ 1 / (2 ^ (n / c_e') : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h16 : (9 : ℝ) * (2 ^ (n / c_e') : ℝ) ≤ (2 ^ 4 : ℝ) * (2 ^ (n / c_e') : ℝ) := by
      have : (9 : ℝ) ≤ (2 ^ 4 : ℝ) := by norm_num
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have hpow : (2 ^ 4 : ℝ) * (2 ^ (n / c_e') : ℝ) ≤ (2 ^ τ : ℝ) := by
      rw [← pow_add]; exact two_pow_le_two_pow_real (by dsimp only [c_e', τ]; omega)
    linarith
  exact hcombine.trans (mul_le_mul_of_nonneg_left h9_le (by positivity))

end LeafA
end

-- ===== LeafA_PT.lean =====
section


open scoped BigOperators
open Finset ComplexityTheory BitstringEncoding Erdos78Arith1 Erdos78Arith CohenPT Erdos78CZ16

namespace LeafA

section GenericRuns

variable {X A : Type} [BitstringEncoding A] {e : X → A}

lemma runs_pow3 {k : X → ℕ} (hk : Runs e k)
    (hle : ∀ x, k x ≤ len (e x)) (hlen2 : ∀ x, 2 ≤ len (e x)) :
    Runs e (fun x => 3 ^ k x) :=
  (Runs.const 3).pow hk hle (fun x => by
    have h1 : 2 ^ 2 ≤ 2 ^ len (e x) := Nat.pow_le_pow_right (by decide) (hlen2 x)
    omega)

lemma runs_bfWidth {k : X → ℕ} (hk : Runs e k)
    (hle : ∀ x, k x ≤ len (e x)) (hlen2 : ∀ x, 2 ≤ len (e x)) :
    Runs e (fun x => bfWidth (k x)) :=
  (Runs.const 2).mul (runs_pow3 hk hle hlen2)

lemma runs_natLog3 {m : X → ℕ} (hm : Runs e m)
    (hle : ∀ x, m x + 1 ≤ len (e x)) (hlen2 : ∀ x, 2 ≤ len (e x)) :
    Runs e (fun x => Nat.log 3 (m x)) := by
  let N : X → ℕ := fun x => m x + 1
  have hN : Runs e N := hm.add (Runs.const 1)
  have hv : ∀ x, Nat.log 3 (m x) ≤ N x := by
    intro x
    have h1 : Nat.log 3 (m x) ≤ m x := Nat.log_le_self 3 (m x)
    dsimp only [N]; omega
  have hpow : Runs (index e N) (fun t => 3 ^ (t.2.val + 1)) := by
    refine runs_pow3 (ix.add (Runs.const 1)) ?_ ?_
    · intro t
      have h1 : t.2.val < m t.1 + 1 := t.2.isLt
      have h2 := hle t.1
      have h3 := indlen e N t
      omega
    · intro t
      exact (hlen2 t.1).trans (indlen e N t)
  have hg : Runs (index e N) (fun t => decide (m t.1 < 3 ^ (t.2.val + 1))) :=
    (hm.weaken N).lt hpow
  refine Runs.find (g := fun x i => m x < 3 ^ (i + 1)) hN hle hv hg ?_
  intro x i _ hi
  constructor
  · intro hlt
    by_contra hne
    have hlt' : i + 1 ≤ Nat.log 3 (m x) := by omega
    have hm_pos : m x ≠ 0 := by
      intro hz; rw [hz, Nat.log_zero_right] at hlt'; omega
    have h1 : 3 ^ (i + 1) ≤ 3 ^ Nat.log 3 (m x) := Nat.pow_le_pow_right (by decide) hlt'
    have h2 : 3 ^ Nat.log 3 (m x) ≤ m x := Nat.pow_log_le_self 3 hm_pos
    omega
  · intro heq
    rw [← heq]
    by_cases hm0 : m x = 0
    · rw [hm0, Nat.log_zero_right]; decide
    · exact Nat.lt_pow_succ_log_self (by decide : 1 < 3) (m x)

lemma runs_gf2Add {L u v : X → ℕ}
    (hL : Runs e L) (hu : Runs e u) (hv : Runs e v)
    (hL_le : ∀ x, L x ≤ len (e x)) (hlen1 : ∀ x, 0 < len (e x)) :
    Runs e (fun x => gf2Add (L x) (u x) (v x)) := by
  unfold gf2Add
  have hbitU : Runs (index e L) (fun t => (u t.1).testBit t.2.val) := (hu.weaken L).bit ix
  have hbitV : Runs (index e L) (fun t => (v t.1).testBit t.2.val) := (hv.weaken L).bit ix
  have hneq : Runs (index e L) (fun t => decide ((u t.1).testBit t.2.val ≠ (v t.1).testBit t.2.val)) :=
    (hbitU.bin (fun a b => xor a b) hbitV).eqv (fun t => by
      cases (u t.1).testBit t.2.val <;> cases (v t.1).testBit t.2.val <;> decide)
  have hpow2 : Runs (index e L) (fun t => 2 ^ t.2.val) :=
    Runs.two ix
      (fun t => le_trans (le_of_lt t.2.isLt) ((hL_le t.1).trans (indlen e L t)))
      (fun t => lt_of_lt_of_le (hlen1 t.1) (indlen e L t))
  have hterm : Runs (index e L) (fun t => if (u t.1).testBit t.2.val ≠ (v t.1).testBit t.2.val then 2 ^ t.2.val else 0) :=
    (hneq.branch hpow2 (Runs.const 0)).eqv (fun t => by simp only [decide_eq_true_eq])
  refine Runs.sum hL hL_le hterm ?_
  intro x i hi
  split_ifs
  · exact Nat.pow_le_pow_right (by decide) (le_trans (le_of_lt hi) (hL_le x))
  · exact Nat.zero_le _

lemma runs_gf2MulX {k u : X → ℕ}
    (hk : Runs e k) (hu : Runs e u)
    (hL_le : ∀ x, bfWidth (k x) ≤ len (e x)) (hlen2 : ∀ x, 2 ≤ len (e x)) :
    Runs e (fun x => gf2MulX (k x) (u x)) := by
  have hk_le : ∀ x, k x ≤ len (e x) := fun x => by
    have h1 : k x < 3 ^ k x := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ k x < bfWidth (k x) := bfHalf_lt_bfWidth (k x)
    have h3 := hL_le x
    omega
  have hM_le : ∀ x, 3 ^ k x ≤ len (e x) := fun x =>
    le_trans (le_of_lt (bfHalf_lt_bfWidth (k x))) (hL_le x)
  have hlen1 : ∀ x, 0 < len (e x) := fun x => by have := hlen2 x; omega
  have hL : Runs e (fun x => bfWidth (k x)) := runs_bfWidth hk hk_le hlen2
  have hM : Runs e (fun x => 3 ^ k x) := runs_pow3 hk hk_le hlen2
  have h2L : Runs e (fun x => 2 ^ bfWidth (k x)) := Runs.two hL hL_le hlen1
  have h2M : Runs e (fun x => 2 ^ (3 ^ k x)) := Runs.two hM hM_le hlen1
  have hs : Runs e (fun x => (2 * (u x % 2 ^ bfWidth (k x))) % 2 ^ bfWidth (k x)) :=
    ((Runs.const 2).mul (hu.mod h2L)).mod h2L
  have hcond : Runs e (fun x => (u x).testBit (bfWidth (k x) - 1)) :=
    hu.bit (hL.sub (Runs.const 1))
  have hadd : Runs e (fun x => gf2Add (bfWidth (k x)) ((2 * (u x % 2 ^ bfWidth (k x))) % 2 ^ bfWidth (k x)) (2 ^ (3 ^ k x) + 1)) :=
    runs_gf2Add hL hs (h2M.add (Runs.const 1)) hL_le hlen1
  exact (hcond.branch hadd hs).eqv (fun x => by rfl)

lemma runs_gf2Mul {k u v : X → ℕ}
    (hk : Runs e k) (hu : Runs e u) (hv : Runs e v)
    (hL_le : ∀ x, bfWidth (k x) ≤ len (e x)) (hlen2 : ∀ x, 2 ≤ len (e x)) :
    Runs e (fun x => gf2Mul (k x) (u x) (v x)) := by
  have hk_le : ∀ x, k x ≤ len (e x) := fun x => by
    have h1 : k x < 3 ^ k x := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ k x < bfWidth (k x) := bfHalf_lt_bfWidth (k x)
    have h3 := hL_le x
    omega
  have hlen1 : ∀ x, 0 < len (e x) := fun x => by have := hlen2 x; omega
  have hL : Runs e (fun x => bfWidth (k x)) := runs_bfWidth hk hk_le hlen2
  have h2L : Runs e (fun x => 2 ^ bfWidth (k x)) := Runs.two hL hL_le hlen1
  let Lfn : X → ℕ := fun x => bfWidth (k x)
  let f : X → ℕ → ℕ := fun x i => gf2MulLoop (k x) (u x) (v x) i
  have hloop : Runs e (fun x => f x (Lfn x)) := by
    refine Runs.loop (f := f) hL hL_le ?_ ?_ ?_
    · exact ((Runs.const 0).add (h2L.mul (hu.mod h2L))).eqv (fun x => by rfl)
    · have hkU : Runs (extend e Lfn f) (fun t => k t.1) := hk.up Lfn f
      have hvU : Runs (extend e Lfn f) (fun t => v t.1) := hv.up Lfn f
      have hLU : Runs (extend e Lfn f) (fun t => bfWidth (k t.1)) := hL.up Lfn f
      have h2LU : Runs (extend e Lfn f) (fun t => 2 ^ bfWidth (k t.1)) := h2L.up Lfn f
      have hL_leU : ∀ t : Domain Lfn, bfWidth (k t.1) ≤ len (extend e Lfn f t) :=
        fun t => (hL_le t.1).trans (extlen e Lfn f t)
      have hlen1U : ∀ t : Domain Lfn, 0 < len (extend e Lfn f t) :=
        fun t => lt_of_lt_of_le (hlen1 t.1) (extlen e Lfn f t)
      have hlen2U : ∀ t : Domain Lfn, 2 ≤ len (extend e Lfn f t) :=
        fun t => (hlen2 t.1).trans (extlen e Lfn f t)
      have hst : Runs (extend e Lfn f) (fun t => f t.1 t.2.val) := acc
      have hacc : Runs (extend e Lfn f) (fun t => f t.1 t.2.val % 2 ^ bfWidth (k t.1)) := hst.mod h2LU
      have hcur : Runs (extend e Lfn f) (fun t => f t.1 t.2.val / 2 ^ bfWidth (k t.1)) := hst.div h2LU
      have hbit : Runs (extend e Lfn f) (fun t => (v t.1).testBit t.2.val) := hvU.bit axis
      have hacc' : Runs (extend e Lfn f) (fun t =>
          if (v t.1).testBit t.2.val then gf2Add (bfWidth (k t.1)) (f t.1 t.2.val % 2 ^ bfWidth (k t.1))
            (f t.1 t.2.val / 2 ^ bfWidth (k t.1))
          else f t.1 t.2.val % 2 ^ bfWidth (k t.1)) :=
        hbit.branch (runs_gf2Add hLU hacc hcur hL_leU hlen1U) hacc
      have hcur' : Runs (extend e Lfn f) (fun t => gf2MulX (k t.1) (f t.1 t.2.val / 2 ^ bfWidth (k t.1))) :=
        runs_gf2MulX hkU hcur hL_leU hlen2U
      exact (hacc'.add (h2LU.mul hcur')).eqv (fun t => by rfl)
    · intro x i hi
      dsimp only [f, gf2MulLoop, gf2MulStep]
      set L := bfWidth (k x)
      set st := gf2MulLoop (k x) (u x) (v x) i
      set acc' := if (v x).testBit i then gf2Add L (st % 2 ^ L) (st / 2 ^ L) else st % 2 ^ L
      set cur' := gf2MulX (k x) (st / 2 ^ L)
      have hacc'_lt : acc' < 2 ^ L := by
        dsimp only [acc']
        split_ifs
        · exact gf2Add_lt _ _ _
        · exact Nat.mod_lt _ (by positivity)
      have hcur'_lt : cur' < 2 ^ L := gf2MulX_lt (k x) _
      have h1 : acc' + 2 ^ L * cur' < 2 ^ (2 * L) := by
        have hmul : 2 ^ L * (cur' + 1) ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul_left _ hcur'_lt
        rw [mul_add, mul_one, ← pow_add, ← two_mul] at hmul
        omega
      have h2 : 2 ^ (2 * L) ≤ 2 ^ (2 * len (e x)) :=
        Nat.pow_le_pow_right (by decide) (by have := hL_le x; omega)
      exact lt_of_lt_of_le h1 (h2.trans_lt (bound_two (len (e x))) |>.le)
  exact (hloop.mod h2L).eqv (fun x => by rfl)

lemma runs_gf2PolyEval {k d x r : X → ℕ}
    (hk : Runs e k) (hd : Runs e d) (hx : Runs e x) (hr : Runs e r)
    (hd_le : ∀ s, d s + 1 ≤ len (e s))
    (hL_le : ∀ s, bfWidth (k s) ≤ len (e s))
    (hdL_le : ∀ s, d s * bfWidth (k s) ≤ len (e s))
    (hlen2 : ∀ s, 2 ≤ len (e s)) :
    Runs e (fun s => gf2PolyEval (k s) (d s) (x s) (r s)) := by
  have hk_le : ∀ s, k s ≤ len (e s) := fun s => by
    have h1 : k s < 3 ^ k s := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ k s < bfWidth (k s) := bfHalf_lt_bfWidth (k s)
    have h3 := hL_le s
    omega
  have hlen1 : ∀ s, 0 < len (e s) := fun s => by have := hlen2 s; omega
  have hL : Runs e (fun s => bfWidth (k s)) := runs_bfWidth hk hk_le hlen2
  have h2L : Runs e (fun s => 2 ^ bfWidth (k s)) := Runs.two hL hL_le hlen1
  let N : X → ℕ := fun s => d s + 1
  let f : X → ℕ → ℕ := fun s j => gf2PolyEvalLoop (k s) (d s) (x s) (r s) j
  have hN : Runs e N := hd.add (Runs.const 1)
  refine (Runs.loop (f := f) hN hd_le ?_ ?_ ?_).eqv (fun s => by rfl)
  · exact (Runs.const 0).eqv (fun s => by rfl)
  · have hkU : Runs (extend e N f) (fun t => k t.1) := hk.up N f
    have hdU : Runs (extend e N f) (fun t => d t.1) := hd.up N f
    have hxU : Runs (extend e N f) (fun t => x t.1) := hx.up N f
    have hrU : Runs (extend e N f) (fun t => r t.1) := hr.up N f
    have hLU : Runs (extend e N f) (fun t => bfWidth (k t.1)) := hL.up N f
    have h2LU : Runs (extend e N f) (fun t => 2 ^ bfWidth (k t.1)) := h2L.up N f
    have hL_leU : ∀ t : Domain N, bfWidth (k t.1) ≤ len (extend e N f t) :=
      fun t => (hL_le t.1).trans (extlen e N f t)
    have hlen1U : ∀ t : Domain N, 0 < len (extend e N f t) :=
      fun t => lt_of_lt_of_le (hlen1 t.1) (extlen e N f t)
    have hlen2U : ∀ t : Domain N, 2 ≤ len (extend e N f t) :=
      fun t => (hlen2 t.1).trans (extlen e N f t)
    have hexp : Runs (extend e N f) (fun t => (d t.1 - t.2.val) * bfWidth (k t.1)) :=
      (hdU.sub axis).mul hLU
    have hexp_le : ∀ t : Domain N, (d t.1 - t.2.val) * bfWidth (k t.1) ≤ len (extend e N f t) := by
      intro t
      have h1 : (d t.1 - t.2.val) * bfWidth (k t.1) ≤ d t.1 * bfWidth (k t.1) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      exact (h1.trans (hdL_le t.1)).trans (extlen e N f t)
    have h2exp : Runs (extend e N f) (fun t => 2 ^ ((d t.1 - t.2.val) * bfWidth (k t.1))) :=
      Runs.two hexp hexp_le hlen1U
    have hcoeff : Runs (extend e N f) (fun t => (x t.1 / 2 ^ ((d t.1 - t.2.val) * bfWidth (k t.1))) % 2 ^ bfWidth (k t.1)) :=
      (hxU.div h2exp).mod h2LU
    have hmul : Runs (extend e N f) (fun t => gf2Mul (k t.1) (f t.1 t.2.val) (r t.1)) :=
      runs_gf2Mul hkU acc hrU hL_leU hlen2U
    exact (runs_gf2Add hLU hmul hcoeff hL_leU hlen1U).eqv (fun t => by rfl)
  · intro s j _
    have h1 : f s (j + 1) < 2 ^ bfWidth (k s) := gf2Add_lt _ _ _
    have h2 : 2 ^ bfWidth (k s) ≤ 2 ^ (2 * len (e s)) :=
      Nat.pow_le_pow_right (by decide) (by have := hL_le s; omega)
    exact lt_of_lt_of_le h1 (le_of_lt (lt_of_le_of_lt h2 (bound_two (len (e s)))))

lemma runs_gf2IP4 {k x y : X → ℕ}
    (hk : Runs e k) (hx : Runs e x) (hy : Runs e y)
    (h3L_le : ∀ s, 3 * bfWidth (k s) ≤ len (e s))
    (hlen2 : ∀ s, 2 ≤ len (e s)) :
    Runs e (fun s => gf2IP4 (k s) (x s) (y s)) := by
  have hL_le : ∀ s, bfWidth (k s) ≤ len (e s) := fun s => by have := h3L_le s; omega
  have h2L_le : ∀ s, 2 * bfWidth (k s) ≤ len (e s) := fun s => by have := h3L_le s; omega
  have hk_le : ∀ s, k s ≤ len (e s) := fun s => by
    have h1 : k s < 3 ^ k s := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ k s < bfWidth (k s) := bfHalf_lt_bfWidth (k s)
    have h3 := hL_le s
    omega
  have hlen1 : ∀ s, 0 < len (e s) := fun s => by have := hlen2 s; omega
  have hL : Runs e (fun s => bfWidth (k s)) := runs_bfWidth hk hk_le hlen2
  have h2L : Runs e (fun s => 2 ^ bfWidth (k s)) := Runs.two hL hL_le hlen1
  have h2_2L : Runs e (fun s => 2 ^ (2 * bfWidth (k s))) := Runs.two ((Runs.const 2).mul hL) h2L_le hlen1
  have h2_3L : Runs e (fun s => 2 ^ (3 * bfWidth (k s))) := Runs.two ((Runs.const 3).mul hL) h3L_le hlen1
  have ht0 := runs_gf2Mul hk (hx.mod h2L) (hy.mod h2L) hL_le hlen2
  have ht1 := runs_gf2Mul hk ((hx.div h2L).mod h2L) ((hy.div h2L).mod h2L) hL_le hlen2
  have ht2 := runs_gf2Mul hk ((hx.div h2_2L).mod h2L) ((hy.div h2_2L).mod h2L) hL_le hlen2
  have ht3 := runs_gf2Mul hk ((hx.div h2_3L).mod h2L) ((hy.div h2_3L).mod h2L) hL_le hlen2
  have ha01 := runs_gf2Add hL ht0 ht1 hL_le hlen1
  have ha23 := runs_gf2Add hL ht2 ht3 hL_le hlen1
  exact (runs_gf2Add hL ha01 ha23 hL_le hlen1).eqv (fun s => by rfl)

lemma runs_gf2TruncExt {k d m r a b y : X → ℕ}
    (hk : Runs e k) (hd : Runs e d) (hm : Runs e m)
    (hr : Runs e r) (ha : Runs e a) (hb : Runs e b) (hy : Runs e y)
    (hd_le : ∀ s, d s + 1 ≤ len (e s))
    (hL_le : ∀ s, bfWidth (k s) ≤ len (e s))
    (hdL_le : ∀ s, d s * bfWidth (k s) ≤ len (e s))
    (hm_le : ∀ s, m s ≤ len (e s))
    (hlen2 : ∀ s, 2 ≤ len (e s)) :
    Runs e (fun s => gf2TruncExt (k s) (d s) (m s) (r s) (a s) (b s) (y s)) := by
  have hk_le : ∀ s, k s ≤ len (e s) := fun s => by
    have h1 : k s < 3 ^ k s := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ k s < bfWidth (k s) := bfHalf_lt_bfWidth (k s)
    have h3 := hL_le s
    omega
  have hlen1 : ∀ s, 0 < len (e s) := fun s => by have := hlen2 s; omega
  have hL : Runs e (fun s => bfWidth (k s)) := runs_bfWidth hk hk_le hlen2
  have hpe := runs_gf2PolyEval hk hd hy hr hd_le hL_le hdL_le hlen2
  have hmul := runs_gf2Mul hk ha hpe hL_le hlen2
  have hadd := runs_gf2Add hL hmul hb hL_le hlen1
  have h2m : Runs e (fun s => 2 ^ m s) := Runs.two hm hm_le hlen1
  exact (hadd.mod h2m).eqv (fun s => by rfl)

end GenericRuns

lemma nmExtFn_isPolyTime (c_a c_m : ℕ) (acb : ℕ × ℕ × ℕ × ℕ → ℕ)
    (hacb : IsPolyTime acb) :
    IsPolyTime (nmExtFn c_a c_m acb) := by
  let P : ℕ × ℕ × ℕ → Prop := fun p =>
    ¬ (p.1.size - 1 < 4000 * c_a ∨ ((p.1.size - 1) / 10) / c_m < 6)
  let X := { p : ℕ × ℕ × ℕ // P p }
  let e : X → ℕ × ℕ × ℕ := Subtype.val
  have hlen_ge : ∀ s : X, 2 * (s.1.1.size - 1) + 2 ≤ len (e s) := by
    intro s
    rcases s with ⟨⟨N, x, y⟩, hP⟩
    change 2 * (N.size - 1) + 2 ≤ len (N, x, y)
    simp only [len_pair, len_nat]
    omega
  have hn_ge60 : ∀ s : X, 60 ≤ s.1.1.size - 1 := by
    intro s
    have hP := s.2
    dsimp only [P] at hP
    push Not at hP
    have h6 : 6 ≤ ((s.1.1.size - 1) / 10) / c_m := hP.2
    have hcm : 1 ≤ c_m := by
      by_contra hc0
      have hc : c_m = 0 := by omega
      rw [hc, Nat.div_zero] at h6
      omega
    have h1 : 6 ≤ (s.1.1.size - 1) / 10 := le_trans h6 (Nat.div_le_self _ _)
    omega
  have hlen2 : ∀ s : X, 2 ≤ len (e s) := fun s => by have := hlen_ge s; omega
  have hlen1 : ∀ s : X, 0 < len (e s) := fun s => by have := hlen2 s; omega
  have hn_le : ∀ s : X, s.1.1.size - 1 ≤ len (e s) := fun s => by have := hlen_ge s; omega
  have hp : Runs e (fun s => s.1) := Runs.self e
  have hN : Runs e (fun s => s.1.1) := hp.comp PT.fst
  have hx : Runs e (fun s => s.1.2.1) := (hp.comp PT.snd).comp PT.fst
  have hy : Runs e (fun s => s.1.2.2) := (hp.comp PT.snd).comp PT.snd
  have hn : Runs e (fun s => s.1.1.size - 1) := hN.size.sub (Runs.const 1)
  have hk1 : Runs e (fun s => nmK1 c_a (s.1.1.size - 1)) := by
    unfold nmK1
    refine runs_natLog3 (hn.div (Runs.const (4000 * c_a))) ?_ hlen2
    intro s
    have h1 : (s.1.1.size - 1) / (4000 * c_a) ≤ s.1.1.size - 1 := Nat.div_le_self _ _
    have h2 := hlen_ge s
    omega
  have h4L1_le_n : ∀ s : X, 4 * bfWidth (nmK1 c_a (s.1.1.size - 1)) ≤ s.1.1.size - 1 := by
    intro s
    set n := s.1.1.size - 1
    have hn60 := hn_ge60 s
    by_cases hca : c_a = 0
    · simp only [nmK1, hca, mul_zero, Nat.div_zero, Nat.log_zero_right, bfWidth, pow_zero, mul_one]
      omega
    · have hP := s.2
      dsimp only [P] at hP
      push Not at hP
      have hdiv_pos : 0 < n / (4000 * c_a) :=
        Nat.div_pos hP.1 (by omega)
      have h3k : 3 ^ nmK1 c_a n ≤ n / (4000 * c_a) :=
        Nat.pow_log_le_self 3 (Nat.ne_of_gt hdiv_pos)
      have hdiv_le : n / (4000 * c_a) ≤ n / 4000 :=
        Nat.div_le_div_left (by omega) (by decide)
      dsimp only [bfWidth]
      omega
  have hL1_le : ∀ s : X, bfWidth (nmK1 c_a (s.1.1.size - 1)) ≤ len (e s) := fun s => by
    have := h4L1_le_n s; have := hn_le s; omega
  have h3L1_le : ∀ s : X, 3 * bfWidth (nmK1 c_a (s.1.1.size - 1)) ≤ len (e s) := fun s => by
    have := h4L1_le_n s; have := hn_le s; omega
  have h4L1_le : ∀ s : X, 4 * bfWidth (nmK1 c_a (s.1.1.size - 1)) ≤ len (e s) := fun s => by
    have := h4L1_le_n s; have := hn_le s; omega
  have hk1_le : ∀ s : X, nmK1 c_a (s.1.1.size - 1) ≤ len (e s) := fun s => by
    have h1 : nmK1 c_a (s.1.1.size - 1) < 3 ^ nmK1 c_a (s.1.1.size - 1) := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ nmK1 c_a (s.1.1.size - 1) < bfWidth (nmK1 c_a (s.1.1.size - 1)) := bfHalf_lt_bfWidth _
    have h3 := hL1_le s
    omega
  have hL1 : Runs e (fun s => bfWidth (nmK1 c_a (s.1.1.size - 1))) := runs_bfWidth hk1 hk1_le hlen2
  have hd_code : Runs e (fun s => (s.1.1.size - 1) / bfWidth (nmK1 c_a (s.1.1.size - 1))) := hn.div hL1
  have h2_L1 : Runs e (fun s => 2 ^ bfWidth (nmK1 c_a (s.1.1.size - 1))) := Runs.two hL1 hL1_le hlen1
  have h2_4L1 : Runs e (fun s => 2 ^ (4 * bfWidth (nmK1 c_a (s.1.1.size - 1)))) :=
    Runs.two ((Runs.const 4).mul hL1) h4L1_le hlen1
  have hx1 := hx.mod h2_4L1
  have hx2 := hx.div h2_4L1
  have hy1 := hy.mod h2_4L1
  have hy2 := hy.div h2_4L1
  have hz := runs_gf2IP4 hk1 hx1 hy1 h3L1_le hlen2
  have hd_code_le : ∀ s : X, (s.1.1.size - 1) / bfWidth (nmK1 c_a (s.1.1.size - 1)) + 1 ≤ len (e s) := by
    intro s
    have h1 : (s.1.1.size - 1) / bfWidth (nmK1 c_a (s.1.1.size - 1)) ≤ s.1.1.size - 1 := Nat.div_le_self _ _
    have h2 := hlen_ge s
    omega
  have hd_code_L1_le : ∀ s : X,
      ((s.1.1.size - 1) / bfWidth (nmK1 c_a (s.1.1.size - 1))) * bfWidth (nmK1 c_a (s.1.1.size - 1)) ≤ len (e s) := by
    intro s
    have h1 : ((s.1.1.size - 1) / bfWidth (nmK1 c_a (s.1.1.size - 1))) * bfWidth (nmK1 c_a (s.1.1.size - 1)) ≤
        s.1.1.size - 1 := Nat.div_mul_le_self _ _
    exact h1.trans (hn_le s)
  have hx2_h := runs_gf2PolyEval hk1 hd_code hx2 hz hd_code_le hL1_le hd_code_L1_le hlen2
  have hy2_h := runs_gf2PolyEval hk1 hd_code hy2 hz hd_code_le hL1_le hd_code_L1_le hlen2
  have hadvice := hx1.add (h2_4L1.mul (hy1.add (h2_4L1.mul (hx2_h.add (h2_L1.mul hy2_h)))))
  have hd : Runs e (fun s => (s.1.1.size - 1) / 10) := hn.div (Runs.const 10)
  have hd_le_n : ∀ s : X, (s.1.1.size - 1) / 10 ≤ len (e s) := fun s => by
    have := hn_le s; omega
  have h2d : Runs e (fun s => 2 ^ ((s.1.1.size - 1) / 10)) := Runs.two hd hd_le_n hlen1
  have h4d_le : ∀ s : X, 4 * ((s.1.1.size - 1) / 10) ≤ len (e s) := fun s => by
    have := hn_le s; omega
  have h2_4d : Runs e (fun s => 2 ^ (4 * ((s.1.1.size - 1) / 10))) :=
    Runs.two ((Runs.const 4).mul hd) h4d_le hlen1
  have hshift_le : ∀ s : X, 4 * bfWidth (nmK1 c_a (s.1.1.size - 1)) + (s.1.1.size - 1) / 10 ≤ len (e s) := by
    intro s
    have h1 := h4L1_le_n s
    have h2 := hlen_ge s
    omega
  have h2_shift : Runs e (fun s => 2 ^ (4 * bfWidth (nmK1 c_a (s.1.1.size - 1)) + (s.1.1.size - 1) / 10)) :=
    Runs.two (((Runs.const 4).mul hL1).add hd) hshift_le hlen1
  have hx3 := hx2.mod h2d
  have hy3 := hy2.mod h2d
  have hy4 := (hy.div h2_shift).mod h2_4d
  have hv := (h2d.pair (hx3.pair (hy3.pair hadvice))).comp hacb
  have hk2 : Runs e (fun s => nmK2 c_m (s.1.1.size - 1)) := by
    unfold nmK2
    refine runs_natLog3 ((hd.div (Runs.const c_m)).div (Runs.const 6)) ?_ hlen2
    intro s
    have h1 : (((s.1.1.size - 1) / 10) / c_m) / 6 ≤ (s.1.1.size - 1) / 10 :=
      (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
    have h2 := hlen_ge s
    omega
  have h3L2_le_n : ∀ s : X, 3 * bfWidth (nmK2 c_m (s.1.1.size - 1)) ≤ s.1.1.size - 1 := by
    intro s
    set n := s.1.1.size - 1
    have hP := s.2
    dsimp only [P] at hP
    push Not at hP
    have hq_pos : 0 < ((n / 10) / c_m) / 6 := Nat.div_pos hP.2 (by decide)
    have h3k : 3 ^ nmK2 c_m n ≤ ((n / 10) / c_m) / 6 :=
      Nat.pow_log_le_self 3 (Nat.ne_of_gt hq_pos)
    have hq_le : ((n / 10) / c_m) / 6 ≤ (n / 10) / 6 :=
      Nat.div_le_div_right (Nat.div_le_self _ _)
    dsimp only [bfWidth]
    omega
  have hL2_le : ∀ s : X, bfWidth (nmK2 c_m (s.1.1.size - 1)) ≤ len (e s) := fun s => by
    have := h3L2_le_n s; have := hn_le s; omega
  have h2L2_le : ∀ s : X, 2 * bfWidth (nmK2 c_m (s.1.1.size - 1)) ≤ len (e s) := fun s => by
    have := h3L2_le_n s; have := hn_le s; omega
  have hk2_le : ∀ s : X, nmK2 c_m (s.1.1.size - 1) ≤ len (e s) := fun s => by
    have h1 : nmK2 c_m (s.1.1.size - 1) < 3 ^ nmK2 c_m (s.1.1.size - 1) := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 3 ^ nmK2 c_m (s.1.1.size - 1) < bfWidth (nmK2 c_m (s.1.1.size - 1)) := bfHalf_lt_bfWidth _
    have h3 := hL2_le s
    omega
  have hL2 : Runs e (fun s => bfWidth (nmK2 c_m (s.1.1.size - 1))) := runs_bfWidth hk2 hk2_le hlen2
  have h2_L2 : Runs e (fun s => 2 ^ bfWidth (nmK2 c_m (s.1.1.size - 1))) := Runs.two hL2 hL2_le hlen1
  have h2_2L2 : Runs e (fun s => 2 ^ (2 * bfWidth (nmK2 c_m (s.1.1.size - 1)))) :=
    Runs.two ((Runs.const 2).mul hL2) h2L2_le hlen1
  have hdy4 : Runs e (fun s => (4 * ((s.1.1.size - 1) / 10)) / bfWidth (nmK2 c_m (s.1.1.size - 1))) :=
    ((Runs.const 4).mul hd).div hL2
  have hdy4_le : ∀ s : X,
      (4 * ((s.1.1.size - 1) / 10)) / bfWidth (nmK2 c_m (s.1.1.size - 1)) + 1 ≤ len (e s) := by
    intro s
    have h1 : (4 * ((s.1.1.size - 1) / 10)) / bfWidth (nmK2 c_m (s.1.1.size - 1)) ≤ 4 * ((s.1.1.size - 1) / 10) :=
      Nat.div_le_self _ _
    have h2 := hlen_ge s
    omega
  have hdy4_L2_le : ∀ s : X,
      ((4 * ((s.1.1.size - 1) / 10)) / bfWidth (nmK2 c_m (s.1.1.size - 1))) *
        bfWidth (nmK2 c_m (s.1.1.size - 1)) ≤ len (e s) := by
    intro s
    have h1 : ((4 * ((s.1.1.size - 1) / 10)) / bfWidth (nmK2 c_m (s.1.1.size - 1))) *
        bfWidth (nmK2 c_m (s.1.1.size - 1)) ≤ 4 * ((s.1.1.size - 1) / 10) :=
      Nat.div_mul_le_self _ _
    exact h1.trans (h4d_le s)
  have hm_out : Runs e (fun s => (s.1.1.size - 1) / (400 * c_m)) := hn.div (Runs.const (400 * c_m))
  have hm_out_le : ∀ s : X, (s.1.1.size - 1) / (400 * c_m) ≤ len (e s) := fun s =>
    (Nat.div_le_self _ _).trans (hn_le s)
  have hrs := hv.mod h2_L2
  have has := (hv.div h2_L2).mod h2_L2
  have hbs := (hv.div h2_2L2).mod h2_L2
  have hbody : Runs e (fun s => nmExtFn c_a c_m acb s.1) := by
    refine (runs_gf2TruncExt hk2 hdy4 hm_out hrs has hbs hy4
      hdy4_le hL2_le hdy4_L2_le hm_out_le hlen2).eqv ?_
    intro s
    unfold nmExtFn
    dsimp only
    rw [if_neg s.2]
  obtain ⟨g, hg_pt, hg_eq⟩ := hbody
  have hcond_runs : Runs (id : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ)
      (fun p => decide (p.1.size - 1 < 4000 * c_a ∨ ((p.1.size - 1) / 10) / c_m < 6)) := by
    have hn_all : Runs (id : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ) (fun p => p.1.size - 1) :=
      ((Runs.self id).comp PT.fst).size.sub (Runs.const 1)
    have hc1 := hn_all.lt (Runs.const (4000 * c_a))
    have hc2 := ((hn_all.div (Runs.const 10)).div (Runs.const c_m)).lt (Runs.const 6)
    exact (hc1.bin (· || ·) hc2).eqv (fun p => by simp)
  obtain ⟨condFn, hcond_pt, hcond_eq⟩ := hcond_runs
  have hfull_pt : IsPolyTime (fun p : ℕ × ℕ × ℕ => if condFn p then 0 else g p) :=
    PT.ite hcond_pt (PT.const 0) hg_pt
  have hfull_eq : (fun p : ℕ × ℕ × ℕ => if condFn p then 0 else g p) = nmExtFn c_a c_m acb := by
    funext p
    have hcp : condFn p = decide (p.1.size - 1 < 4000 * c_a ∨ ((p.1.size - 1) / 10) / c_m < 6) := hcond_eq p
    rw [hcp]
    by_cases h : p.1.size - 1 < 4000 * c_a ∨ ((p.1.size - 1) / 10) / c_m < 6
    · simp only [decide_eq_true h, ↓reduceIte]
      unfold nmExtFn; dsimp only; rw [if_pos h]
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
      exact hg_eq ⟨p, h⟩
  rwa [← hfull_eq]

end LeafA
end

-- ===== Final OMA Target =====
theorem OMA.solution :
    OMA.R_Erdos78_erdos_78_variants_li_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨c_a, c_m, c_e, hca, hcm, hce, acb, hacb_pt, hacb_ev⟩
  refine ⟨20000 * c_a, 400 * c_m, 100000 * c_a * c_m * c_e, ?_, ?_, ?_,
    LeafA.nmExtFn c_a c_m acb, LeafA.nmExtFn_isPolyTime c_a c_m acb hacb_pt,
    LeafA.nmExt_security_of_acb hca hcm hce acb hacb_ev⟩
  · omega
  · omega
  · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hca) hcm) hce
