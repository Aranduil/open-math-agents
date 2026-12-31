import OMAReductions.R_finance_two_unit_fixed_price_trade_R1_H2_R1

/-!
# Two-unit fixed-price trade: from prices to one finite inequality, split into two cases

Target: H2 of the reduction finance-two-unit-fixed-price-trade.R1.H2.R1, the buyer-only problem. For
every ordered pair of buyer survival functions on a uniform grid it asks for one price vector and an
antitone transfer that guarantee the ratio `rFam`.

What this file proves: that statement follows from one inequality on the grid, asked for all ordered
pairs of sellers and of buyers whose load is at most 2 in every cell. The step uses linear
programming duality; the needed form of Farkas' lemma is proved here by elimination (`FA.finite`),
and the transfer is a running minimum (`FA.tau`). The inequality is then split into two cases. H1 is
the separated case and H2 is every other case. This is a split. It proves nothing about the
conjecture by itself, and H2 is not proved here.

Credit. The problem, the normalized model, the curve family that defines `rFam` and the price
certificate are from T. Lin, Y. Shi, K. Dong, J. Li, S. Yu and H. Zhang, The Exact Welfare Guarantee
of Fixed-Price Bilateral Trade (arXiv 2609.35888v2: Conjecture 13.3, Proposition 13.1, Theorem E,
(56) to (66)). The parent reductions are by bigdegenenergy (R1) and JasonZhu314 (R1.H2.R1). In
public notes on this problem (28 December 2026) JasonZhu314 had already described this duality step,
Farkas duality on seller weights with the running minimum as the transfer (note 3282567), and had
proposed the separated case, with an informal argument for it (notes 3282387 to 3282522). The
running minimum is also the canonical compensation of the article (Section 13.3). No priority is
claimed.
-/
open Finset
open OMA.S_finance_two_unit_fixed_price_trade

namespace OMA.R_finance_two_unit_fixed_price_trade_R1_H2_R1_H2_R1

/-- The separated case. All data live on `n` cells of width `δ`; `F1 ≥ F2` (distribution functions
of the two seller costs) are nondecreasing, `G1 ≥ G2` (survival functions of the two buyer values)
are nonincreasing, all in `[0, 1]`, and the load of every cell is at most 2. Separated: for some
`s`, `G1 = 1` on the cells before `s`, `G2 = 0` from `s` on, and `F2` is constant before `s`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (δ : ℝ) (F1 F2 G1 G2 : Fin n → ℝ), 0 < δ →
    Monotone F1 → Monotone F2 → Antitone G1 → Antitone G2 →
    (∀ j, 0 ≤ F2 j ∧ F2 j ≤ F1 j ∧ F1 j ≤ 1) → (∀ j, 0 ≤ G2 j ∧ G2 j ≤ G1 j ∧ G1 j ≤ 1) →
    let A := fun (F : Fin n → ℝ) (k : Fin n) => ∑ j, if j < k then δ * F j else 0
    let L := fun (H : Fin n → ℝ) (k : Fin n) => 1 + ∑ j, if k ≤ j then δ * H j else 0
    (∀ k, (F1 k * L G1 k + G1 k * A F1 k) + (F2 k * L G2 k + G2 k * A F2 k) ≤ 2) →
    (∃ (s : ℕ) (m : ℝ), (∀ j : Fin n, (j : ℕ) < s → G1 j = 1) ∧
      (∀ j : Fin n, s ≤ (j : ℕ) → G2 j = 0) ∧ ∀ j : Fin n, (j : ℕ) < s → F2 j = m) →
    rFam * (∑ j, δ * (F1 j * G1 j) + ∑ j, δ * (F2 j * G2 j)) ≤
      (1 - rFam) * (2 + (∑ j, δ * (1 - F1 j) + ∑ j, δ * (1 - F2 j)))

/-- The same inequality for all data that are not separated. -/
def H2 : Prop :=
  ∀ (n : ℕ) (δ : ℝ) (F1 F2 G1 G2 : Fin n → ℝ), 0 < δ →
    Monotone F1 → Monotone F2 → Antitone G1 → Antitone G2 →
    (∀ j, 0 ≤ F2 j ∧ F2 j ≤ F1 j ∧ F1 j ≤ 1) → (∀ j, 0 ≤ G2 j ∧ G2 j ≤ G1 j ∧ G1 j ≤ 1) →
    let A := fun (F : Fin n → ℝ) (k : Fin n) => ∑ j, if j < k then δ * F j else 0
    let L := fun (H : Fin n → ℝ) (k : Fin n) => 1 + ∑ j, if k ≤ j then δ * H j else 0
    (∀ k, (F1 k * L G1 k + G1 k * A F1 k) + (F2 k * L G2 k + G2 k * A F2 k) ≤ 2) →
    ¬ (∃ (s : ℕ) (m : ℝ), (∀ j : Fin n, (j : ℕ) < s → G1 j = 1) ∧
      (∀ j : Fin n, s ≤ (j : ℕ) → G2 j = 0) ∧ ∀ j : Fin n, (j : ℕ) < s → F2 j = m) →
    rFam * (∑ j, δ * (F1 j * G1 j) + ∑ j, δ * (F2 j * G2 j)) ≤
      (1 - rFam) * (2 + (∑ j, δ * (1 - F1 j) + ∑ j, δ * (1 - F2 j)))

namespace TUT
namespace FA

/-- elimination of one unknown `t ≥ 0` -/
theorem fm_step {ι : Type} [Fintype ι] (e b : ι → ℝ) (h0 : ∀ i, b i ≤ 0 → 0 ≤ e i)
    (h : ∀ i k, 0 < b i → b k < 0 → 0 ≤ b i * e k - b k * e i) :
    ∃ t, 0 ≤ t ∧ ∀ i, 0 ≤ e i + t * b i := by
  classical
  obtain ⟨t, htS, ht⟩ := Finset.exists_max_image
    (insert (0 : ℝ) (univ.image fun i => if 0 < b i then -e i / b i else 0)) id
    ⟨0, Finset.mem_insert_self _ _⟩
  have h1 : 0 ≤ t := ht 0 (Finset.mem_insert_self _ _)
  refine ⟨t, h1, fun i => ?_⟩
  rcases lt_trichotomy (b i) 0 with hb | hb | hb
  · have hz : t = 0 ∨ ∃ k, 0 < b k ∧ t = -e k / b k := by
      rcases Finset.mem_insert.1 htS with h2 | h2
      · exact Or.inl h2
      · obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h2
        by_cases hbk : 0 < b k
        · rw [if_pos hbk] at hk
          exact Or.inr ⟨k, hbk, hk.symm⟩
        · rw [if_neg hbk] at hk
          exact Or.inl hk.symm
    rcases hz with h2 | ⟨k, hbk, h2⟩
    · rw [h2, zero_mul, add_zero]
      exact h0 i hb.le
    · have h3 : e i + t * b i = (b k * e i - b i * e k) / b k := by
        rw [h2]
        field_simp
        ring
      rw [h3]
      exact div_nonneg (h k i hbk hb) hbk.le
  · rw [hb, mul_zero, add_zero]
    exact h0 i hb.le
  · have h2 : -e i / b i ≤ t := by
      have h3 := ht (if 0 < b i then -e i / b i else 0)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      rw [if_pos hb] at h3
      exact h3
    have h4 := (div_le_iff₀ hb).1 h2
    linarith

theorem p11_ind {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℝ) (k : ι) :
    ∑ i, (if i = k then (1 : ℝ) else 0) * f i = f k := by
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- the combined rows of one elimination step -/
theorem p11_co {ι : Type} [Fintype ι] [DecidableEq ι] (b : ι → ℝ) :
    ∃ C : ({i // b i ≤ 0} ⊕ {i // 0 < b i} × {i // b i < 0}) → ι → ℝ, (∀ x i, 0 ≤ C x i) ∧
      (∀ (f : ι → ℝ) k, ∑ i, C (Sum.inl k) i * f i = f k.1) ∧
      ∀ (f : ι → ℝ) x, ∑ i, C (Sum.inr x) i * f i = b x.1.1 * f x.2.1 - b x.2.1 * f x.1.1 := by
  refine ⟨Sum.elim (fun k i => if i = k.1 then 1 else 0) (fun x i =>
    b x.1.1 * (if i = x.2.1 then 1 else 0) - b x.2.1 * (if i = x.1.1 then 1 else 0)),
    fun x i => ?_, fun f k => p11_ind f k.1, fun f x => ?_⟩
  · rcases x with k | ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    · change (0 : ℝ) ≤ if i = k.1 then 1 else 0
      split_ifs <;> norm_num
    · have h1 : (0 : ℝ) ≤ if i = v then 1 else 0 := by split_ifs <;> norm_num
      have h2 : (0 : ℝ) ≤ if i = u then 1 else 0 := by split_ifs <;> norm_num
      change 0 ≤ b u * (if i = v then 1 else 0) - b v * (if i = u then 1 else 0)
      have h3 := mul_nonneg hu.le h1
      have h4 := mul_nonneg (neg_nonneg.2 hv.le) h2
      linarith
  · rw [← p11_ind f x.2.1, ← p11_ind f x.1.1, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (b x.1.1 * (if i = x.2.1 then 1 else 0) - b x.2.1 * (if i = x.1.1 then 1 else 0)) * f i
      = _
    ring

theorem p11_swap {ι κ : Type} [Fintype ι] [Fintype κ] (W : κ → ℝ) (A : κ → ι → ℝ) (f : ι → ℝ) :
    ∑ i, (∑ x, W x * A x i) * f i = ∑ x, W x * ∑ i, A x i * f i := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Farkas: induction on `n`, index type `{i // b i ≤ 0} ⊕ {i // 0 < b i} × {i // b i < 0}` -/
theorem finite (n : ℕ) : ∀ {ι : Type} [Fintype ι] (M : ι → Fin n → ℝ) (c : ι → ℝ),
    (∀ W : ι → ℝ, (∀ i, 0 ≤ W i) → (∀ j, ∑ i, W i * M i j ≤ 0) → 0 ≤ ∑ i, W i * c i) →
    ∃ p : Fin n → ℝ, (∀ j, 0 ≤ p j) ∧ ∀ i, 0 ≤ c i + ∑ j, p j * M i j := by
  classical
  induction n with
  | zero =>
    intro ι _ M c h
    refine ⟨fun _ => 0, fun _ => le_rfl, fun i => ?_⟩
    have h1 := h (fun k => if k = i then 1 else 0)
      (fun k => by split_ifs <;> norm_num) (fun j => j.elim0)
    rw [p11_ind c i] at h1
    rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact h1
  | succ n ih =>
    intro ι _ M c h
    let b : ι → ℝ := fun i => M i (Fin.last n)
    obtain ⟨C, hC, hl, hr⟩ := p11_co b
    have key := ih (fun x j => ∑ i, C x i * M i (Fin.castSucc j))
      (fun x => ∑ i, C x i * c i) (by
        intro W hW hM
        have h1 := h (fun i => ∑ x, W x * C x i)
          (fun i => Finset.sum_nonneg fun x _ => mul_nonneg (hW x) (hC x i)) (by
            intro j
            rw [p11_swap W C (fun i => M i j)]
            refine Fin.lastCases ?_ (fun j' => hM j') j
            refine Finset.sum_nonpos fun x _ => mul_nonpos_of_nonneg_of_nonpos (hW x) ?_
            rcases x with k | x
            · rw [hl (fun i => M i (Fin.last n)) k]
              exact k.2
            · rw [hr (fun i => M i (Fin.last n)) x]
              exact le_of_eq (by change b _ * b _ - b _ * b _ = 0; ring))
        rw [p11_swap W C c] at h1
        exact h1)
    obtain ⟨p, hp, hq⟩ := key
    have hlin : ∀ x, ∑ i, C x i * c i + ∑ j, p j * ∑ i, C x i * M i (Fin.castSucc j)
        = ∑ i, C x i * (c i + ∑ j, p j * M i (Fin.castSucc j)) := by
      intro x
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    obtain ⟨t, ht, hf⟩ := fm_step (fun i => c i + ∑ j, p j * M i (Fin.castSucc j)) b
      (fun i hi => by
        have h1 := hq (Sum.inl ⟨i, hi⟩)
        rw [hlin, hl] at h1
        exact h1)
      (fun i k hi hk => by
        have h1 := hq (Sum.inr (⟨i, hi⟩, ⟨k, hk⟩))
        rw [hlin, hr] at h1
        exact h1)
    refine ⟨Fin.snoc p t, fun j => ?_, fun i => ?_⟩
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · rw [Fin.snoc_last]
        exact ht
      · rw [Fin.snoc_castSucc]
        exact hp j'
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      have h1 := hf i
      dsimp only [b] at h1
      linarith

/-- the antitone transfer: running minimum of the first row -/
theorem tau {n : ℕ} (R1 R2 : Fin n → ℝ) (h : ∀ k l, k ≤ l → 0 ≤ R1 k + R2 l) :
    ∃ τ : Fin n → ℝ, Antitone τ ∧ (∀ k, τ k ≤ R1 k) ∧ ∀ k, -τ k ≤ R2 k := by
  have hne : ∀ k : Fin n, (univ.filter fun j => j ≤ k).Nonempty :=
    fun k => ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩⟩
  refine ⟨fun k => (univ.filter fun j => j ≤ k).inf' (hne k) R1, fun k l hkl => ?_, fun k => ?_,
    fun k => ?_⟩
  · refine Finset.le_inf' _ _ fun j hj => Finset.inf'_le _ ?_
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.1 hj).2 hkl⟩
  · have hk : k ∈ univ.filter fun j => j ≤ k := Finset.mem_filter.2 ⟨Finset.mem_univ k, le_refl k⟩
    exact Finset.inf'_le R1 hk
  · have h1 : -R2 k ≤ (univ.filter fun j => j ≤ k).inf' (hne k) R1 :=
      Finset.le_inf' _ _ fun j hj => by
        have := h j k (Finset.mem_filter.1 hj).2
        linarith
    dsimp only
    linarith

theorem p11_below {n : ℕ} (k : Fin n) : ∑ m : Fin n, (if m < k then (1 : ℝ) else 0) = k.val := by
  rw [Finset.sum_boole]
  have h : (univ.filter fun m : Fin n => m < k) = Finset.Iio k := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
  rw [h, Fin.card_Iio]

theorem p11_count {n : ℕ} (k j : Fin n) (hkj : k ≤ j) :
    ∑ m : Fin n, (if m < j then (if k ≤ m then (1 : ℝ) else 0) else 0) = (j.val : ℝ) - k.val := by
  rw [← p11_below j, ← p11_below k, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h1 : m < k
  · simp only [if_pos h1, if_pos (h1.trans_le hkj), if_neg (not_le.2 h1), sub_self]
  · simp only [if_neg h1, if_pos (not_lt.1 h1), sub_zero]

theorem p11_cA {ι : Type} [Fintype ι] {n : ℕ} (W : ι → ℝ) (π : ι → Fin n) (δ : ℝ) (F : Fin n → ℝ)
    (hF : ∀ j, F j = ∑ i, if π i ≤ j then W i else 0) (j : Fin n) :
    (∑ m, if m < j then δ * F m else 0) =
      ∑ i, W i * (if π i ≤ j then δ * ((j.val : ℝ) - (π i).val) else 0) := by
  have h1 : (∑ m, if m < j then δ * F m else 0) =
      ∑ m : Fin n, ∑ i, W i * (δ * (if m < j then (if π i ≤ m then (1 : ℝ) else 0) else 0)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : m < j
    · simp only [if_pos hm]
      rw [hF, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    · simp only [if_neg hm, mul_zero, Finset.sum_const_zero]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  by_cases h : π i ≤ j
  · rw [if_pos h, p11_count _ _ h]
  · rw [if_neg h, Finset.sum_eq_zero, mul_zero]
    intro m _
    by_cases hm : m < j
    · rw [if_pos hm, if_neg fun h2 => h (h2.trans hm.le)]
    · rw [if_neg hm]

/-- the load of the distribution function `F` of the weights `W` -/
theorem cdf_load {ι : Type} [Fintype ι] {n : ℕ} (W : ι → ℝ) (π : ι → Fin n) (δ : ℝ)
    (h F G : Fin n → ℝ) (L : Fin n → Fin n → ℝ)
    (hF : ∀ j, F j = ∑ i, if π i ≤ j then W i else 0)
    (hG : ∀ k, G k = δ * ∑ j, if k ≤ j then h j else 0)
    (hL : ∀ k j, L k j = if k ≤ j then 1 + G j + δ * ((j.val : ℝ) - k.val) * h j else 0)
    (j : Fin n) :
    F j * (1 + ∑ m, if j ≤ m then δ * h m else 0) + h j * (∑ m, if m < j then δ * F m else 0) =
      ∑ i, W i * L (π i) j := by
  have h1 : (∑ m, if j ≤ m then δ * h m else 0) = G j := by
    rw [hG, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> ring
  rw [p11_cA W π δ F hF, h1, hF, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hL]
  split_ifs <;> ring

theorem cdf_K {ι : Type} [Fintype ι] {n : ℕ} (W : ι → ℝ) (π : ι → Fin n) (δ : ℝ)
    (h F G : Fin n → ℝ) (hF : ∀ j, F j = ∑ i, if π i ≤ j then W i else 0)
    (hG : ∀ k, G k = δ * ∑ j, if k ≤ j then h j else 0) (hW : ∑ i, W i = 1) :
    ∑ j, δ * (1 - F j) = ∑ i, W i * (δ * (π i).val) ∧
    ∑ j, δ * (F j * h j) = ∑ i, W i * G (π i) := by
  constructor
  · have h1 : ∀ j, δ * (1 - F j) = ∑ i, W i * (δ * (if j < π i then (1 : ℝ) else 0)) := by
      intro j
      have h0 : 1 - F j = ∑ i, W i - ∑ i, (if π i ≤ j then W i else 0) := by rw [hW, hF]
      rw [h0, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h2 : π i ≤ j
      · rw [if_pos h2, if_neg (not_lt.2 h2)]
        ring
      · rw [if_neg h2, if_pos (not_le.1 h2)]
        ring
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, p11_below]
  · have h1 : ∀ j, δ * (F j * h j) = ∑ i, W i * (δ * (if π i ≤ j then h j else 0)) := by
      intro j
      rw [hF, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hG, ← Finset.mul_sum, ← Finset.mul_sum]

theorem cdf_mono {ι : Type} [Fintype ι] {n : ℕ} (W : ι → ℝ) (π π' : ι → Fin n) (F F' : Fin n → ℝ)
    (hF : ∀ j, F j = ∑ i, if π i ≤ j then W i else 0)
    (hF' : ∀ j, F' j = ∑ i, if π' i ≤ j then W i else 0)
    (hW : ∀ i, 0 ≤ W i) (h1 : ∑ i, W i = 1) (hp : ∀ i, π i ≤ π' i) :
    Monotone F ∧ ∀ j, 0 ≤ F' j ∧ F' j ≤ F j ∧ F j ≤ 1 := by
  have key : ∀ (i : ι) (P Q : Prop) [Decidable P] [Decidable Q], (P → Q) →
      (if P then W i else 0) ≤ if Q then W i else 0 := by
    intro i P Q _ _ hPQ
    by_cases h : P
    · rw [if_pos h, if_pos (hPQ h)]
    · rw [if_neg h]
      split_ifs
      · exact hW i
      · exact le_rfl
  refine ⟨fun j k hjk => ?_, fun j => ⟨?_, ?_, ?_⟩⟩
  · rw [hF, hF]
    exact Finset.sum_le_sum fun i _ => key i _ _ fun h => h.trans hjk
  · rw [hF']
    refine Finset.sum_nonneg fun i _ => ?_
    split_ifs
    · exact hW i
    · exact le_rfl
  · rw [hF, hF']
    exact Finset.sum_le_sum fun i _ => key i _ _ fun h => (hp i).trans h
  · rw [← h1, hF]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · exact le_rfl
    · exact hW i

theorem p11_lin {ι : Type} [Fintype ι] (r : ℝ) (W x y u v : ι → ℝ) :
    ∑ i, W i * ((1 - r) * (2 + x i + y i) - r * (u i + v i)) =
      (1 - r) * (2 * ∑ i, W i + (∑ i, W i * x i + ∑ i, W i * y i)) -
        r * (∑ i, W i * u i + ∑ i, W i * v i) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `premise` for weights of total 1 -/
theorem p11_premise_one {r δ : ℝ} {n : ℕ} {a b G G' : Fin n → ℝ} {L L' : Fin n → Fin n → ℝ}
    (hP : ∀ F1 F2 : Fin n → ℝ, Monotone F1 → Monotone F2 →
      (∀ j, 0 ≤ F2 j ∧ F2 j ≤ F1 j ∧ F1 j ≤ 1) →
      (∀ k, (F1 k * (1 + ∑ j, if k ≤ j then δ * a j else 0) +
          a k * ∑ j, if j < k then δ * F1 j else 0) +
        (F2 k * (1 + ∑ j, if k ≤ j then δ * b j else 0) +
          b k * ∑ j, if j < k then δ * F2 j else 0) ≤ 2) →
      r * (∑ j, δ * (F1 j * a j) + ∑ j, δ * (F2 j * b j)) ≤
        (1 - r) * (2 + (∑ j, δ * (1 - F1 j) + ∑ j, δ * (1 - F2 j))))
    (hG : ∀ k, G k = δ * ∑ j, if k ≤ j then a j else 0)
    (hG' : ∀ k, G' k = δ * ∑ j, if k ≤ j then b j else 0)
    (hL : ∀ k j, L k j = if k ≤ j then 1 + G j + δ * ((j.val : ℝ) - k.val) * a j else 0)
    (hL' : ∀ k j, L' k j = if k ≤ j then 1 + G' j + δ * ((j.val : ℝ) - k.val) * b j else 0)
    {ι : Type} [Fintype ι] (π π' : ι → Fin n) (hp : ∀ i, π i ≤ π' i)
    (W : ι → ℝ) (hW : ∀ i, 0 ≤ W i) (h1 : ∑ i, W i = 1)
    (hM : ∀ j, ∑ i, W i * (L (π i) j + L' (π' i) j - 2) ≤ 0) :
    0 ≤ ∑ i, W i * ((1 - r) * (2 + δ * (π i).val + δ * (π' i).val) -
      r * (G (π i) + G' (π' i))) := by
  obtain ⟨F, hF⟩ : ∃ F : Fin n → ℝ, ∀ j, F j = ∑ i, if π i ≤ j then W i else 0 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨F', hF'⟩ : ∃ F : Fin n → ℝ, ∀ j, F j = ∑ i, if π' i ≤ j then W i else 0 :=
    ⟨_, fun _ => rfl⟩
  have m1 := cdf_mono W π π' F F' hF hF' hW h1 hp
  have m2 := cdf_mono W π' π' F' F' hF' hF' hW h1 fun i => le_rfl
  have h2 := hP F F' m1.1 m2.1 m1.2 (by
    intro k
    rw [cdf_load W π δ a F G L hF hG hL, cdf_load W π' δ b F' G' L' hF' hG' hL']
    have h3 := hM k
    have h4 : ∑ i, W i * (L (π i) k + L' (π' i) k - 2) =
        (∑ i, W i * L (π i) k + ∑ i, W i * L' (π' i) k) - (∑ i, W i) * 2 := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h4, h1] at h3
    linarith)
  have k1 := cdf_K W π δ a F G hF hG h1
  have k2 := cdf_K W π' δ b F' G' hF' hG' h1
  rw [k1.1, k1.2, k2.1, k2.2] at h2
  rw [p11_lin r W (fun i => δ * (π i).val) (fun i => δ * (π' i).val) (fun i => G (π i))
    (fun i => G' (π' i)), h1, mul_one]
  exact sub_nonneg.2 h2

/-- the premise of `finite` for the pairs `k ≤ l` -/
theorem premise {r δ : ℝ} {n : ℕ} {a b G G' : Fin n → ℝ} {L L' : Fin n → Fin n → ℝ}
    (hP : ∀ F1 F2 : Fin n → ℝ, Monotone F1 → Monotone F2 →
      (∀ j, 0 ≤ F2 j ∧ F2 j ≤ F1 j ∧ F1 j ≤ 1) →
      (∀ k, (F1 k * (1 + ∑ j, if k ≤ j then δ * a j else 0) +
          a k * ∑ j, if j < k then δ * F1 j else 0) +
        (F2 k * (1 + ∑ j, if k ≤ j then δ * b j else 0) +
          b k * ∑ j, if j < k then δ * F2 j else 0) ≤ 2) →
      r * (∑ j, δ * (F1 j * a j) + ∑ j, δ * (F2 j * b j)) ≤
        (1 - r) * (2 + (∑ j, δ * (1 - F1 j) + ∑ j, δ * (1 - F2 j))))
    (hG : ∀ k, G k = δ * ∑ j, if k ≤ j then a j else 0)
    (hG' : ∀ k, G' k = δ * ∑ j, if k ≤ j then b j else 0)
    (hL : ∀ k j, L k j = if k ≤ j then 1 + G j + δ * ((j.val : ℝ) - k.val) * a j else 0)
    (hL' : ∀ k j, L' k j = if k ≤ j then 1 + G' j + δ * ((j.val : ℝ) - k.val) * b j else 0)
    (W : {x : Fin n × Fin n // x.1 ≤ x.2} → ℝ) (hW : ∀ i, 0 ≤ W i)
    (hM : ∀ j, ∑ i, W i * (L i.1.1 j + L' i.1.2 j - 2) ≤ 0) :
    0 ≤ ∑ i, W i * ((1 - r) * (2 + δ * i.1.1.val + δ * i.1.2.val) -
      r * (G i.1.1 + G' i.1.2)) := by
  have hs : 0 ≤ ∑ i, W i := Finset.sum_nonneg fun i _ => hW i
  have scale : ∀ f : {x : Fin n × Fin n // x.1 ≤ x.2} → ℝ,
      ∑ i, (∑ k, W k)⁻¹ * W i * f i = (∑ k, W k)⁻¹ * ∑ i, W i * f i := by
    intro f
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  rcases hs.eq_or_lt with h0 | h0
  · refine le_of_eq (Finset.sum_eq_zero fun i hi => ?_).symm
    rw [(Finset.sum_eq_zero_iff_of_nonneg fun i _ => hW i).1 h0.symm i hi, zero_mul]
  · have h1 := p11_premise_one hP hG hG' hL hL'
      (fun i : {x : Fin n × Fin n // x.1 ≤ x.2} => i.1.1) (fun i => i.1.2) (fun i => i.2)
      (fun i => (∑ k, W k)⁻¹ * W i) (fun i => mul_nonneg (inv_nonneg.2 hs) (hW i))
      (by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ h0.ne')
      (fun j => by
        rw [scale]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hs) (hM j))
    rw [scale] at h1
    exact nonneg_of_mul_nonneg_right h1 (inv_pos.2 h0)

end FA

/-- The finite inequality on all uniform grids implies `H2` of the parent reduction. -/
theorem farkas (hP :
  ∀ (n : ℕ) (δ : ℝ) (F1 F2 G1 G2 : Fin n → ℝ), 0 < δ →
    Monotone F1 → Monotone F2 → Antitone G1 → Antitone G2 →
    (∀ j, 0 ≤ F2 j ∧ F2 j ≤ F1 j ∧ F1 j ≤ 1) → (∀ j, 0 ≤ G2 j ∧ G2 j ≤ G1 j ∧ G1 j ≤ 1) →
    let A := fun (F : Fin n → ℝ) (k : Fin n) => ∑ j, if j < k then δ * F j else 0
    let L := fun (H : Fin n → ℝ) (k : Fin n) => 1 + ∑ j, if k ≤ j then δ * H j else 0
    (∀ k, (F1 k * L G1 k + G1 k * A F1 k) + (F2 k * L G2 k + G2 k * A F2 k) ≤ 2) →
    rFam * (∑ j, δ * (F1 j * G1 j) + ∑ j, δ * (F2 j * G2 j)) ≤
      (1 - rFam) * (2 + (∑ j, δ * (1 - F1 j) + ∑ j, δ * (1 - F2 j)))) :
    OMA.R_finance_two_unit_fixed_price_trade_R1_H2_R1.H2 := by
  intro n δ a b hδ ha hb hab G L
  obtain ⟨p, hp, hq⟩ := FA.finite n
    (fun (i : {x : Fin n × Fin n // x.1 ≤ x.2}) j => L a i.1.1 j + L b i.1.2 j - 2)
    (fun i => (1 - rFam) * (2 + δ * i.1.1.val + δ * i.1.2.val) -
      rFam * (G a i.1.1 + G b i.1.2))
    (fun W hW hM => FA.premise (G := G a) (G' := G b) (L := L a) (L' := L b)
      (fun F1 F2 h1 h2 h3 h4 => hP n δ F1 F2 a b hδ h1 h2 ha hb h3 hab h4)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) W hW hM)
  obtain ⟨τ, h1, h2, h3⟩ := FA.tau
    (fun k => (1 - rFam) * (1 + δ * k.val) - rFam * G a k + ∑ j, p j * (L a k j - 1))
    (fun k => (1 - rFam) * (1 + δ * k.val) - rFam * G b k + ∑ j, p j * (L b k j - 1))
    (by
      intro k l hkl
      have h := hq ⟨(k, l), hkl⟩
      have e : ∑ j, p j * (L a k j + L b l j - 2) =
          ∑ j, p j * (L a k j - 1) + ∑ j, p j * (L b l j - 1) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      dsimp only at h ⊢
      rw [e] at h
      linarith)
  exact ⟨p, τ, hp, h1, h2, h3⟩

end TUT

theorem main : H1 → H2 → OMA.R_finance_two_unit_fixed_price_trade_R1_H2_R1.H2 := by
  intro h h'
  refine TUT.farkas ?_
  intro n δ F1 F2 G1 G2 hδ a b c d e f A L hl
  by_cases hs : ∃ (s : ℕ) (m : ℝ), (∀ j : Fin n, (j : ℕ) < s → G1 j = 1) ∧
      (∀ j : Fin n, s ≤ (j : ℕ) → G2 j = 0) ∧ ∀ j : Fin n, (j : ℕ) < s → F2 j = m
  · exact h n δ F1 F2 G1 G2 hδ a b c d e f hl hs
  · exact h' n δ F1 F2 G1 G2 hδ a b c d e f hl hs

end OMA.R_finance_two_unit_fixed_price_trade_R1_H2_R1_H2_R1
