import OMAStatements.S_mo_447007

-- Reduction mo-447007.R2 of Does the intersection of middle third and middle half Cantor sets contain an irrational number?
-- Credit: @thatoneguy006
-- Source: Dmitrii Korshunov, MathOverflow 447007 (updated question).
-- Statement by @max-otc. Compare the counting observations of Yaakov Baruch
-- in the MO comments, the finite-prefix approach in PR 255027, and the
-- separate capacity experiments of @canyu12343. Here all pairs have equal weight.

namespace OMA.R_mo_447007_R2

open Filter Finset
open scoped Classical

/-- The number of near coincidences, divided by the natural scale (4/3)^n,
has a positive lower bound along an unbounded sequence of depths. -/
def H1 : Prop :=
  let D (b p : ℝ) (n : ℕ) :=
    (univ : Finset (Fin n → Bool)).image fun d =>
      ∑ i : Fin n, (if d i then p else 0) / b ^ (i.val + 1)
  let F (n : ℕ) := ((D 3 2 n).product (D 4 3 n)).filter fun z =>
    |z.1 - z.2| ≤ (1 / 3 : ℝ) ^ n
  ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ n ≥ N, c ≤ (3 / 4 : ℝ) ^ n * (F n).card

/-- At sufficiently fine spatial resolution, no interval of that radius
captures much normalized mass at any sufficiently large depth. -/
def H2 : Prop :=
  let D (b p : ℝ) (n : ℕ) :=
    (univ : Finset (Fin n → Bool)).image fun d =>
      ∑ i : Fin n, (if d i then p else 0) / b ^ (i.val + 1)
  let F (n : ℕ) := ((D 3 2 n).product (D 4 3 n)).filter fun z =>
    |z.1 - z.2| ≤ (1 / 3 : ℝ) ^ n
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ x : ℝ,
    (3 / 4 : ℝ) ^ n * ((F n).filter fun z => |z.1 - x| < r).card ≤ ε

lemma digit_range (b p : ℝ) (hb : 1 < b) (hp : 0 ≤ p) :
    let K := Set.range fun d : ℕ → Bool =>
      ∑' i : ℕ, (if d i then p else 0) / b ^ (i + 1)
    IsCompact K ∧ ∀ (n : ℕ) (d : Fin n → Bool),
      (∑ i : Fin n, (if d i then p else 0) / b ^ (i.val + 1)) ∈ K := by
  have hb0 : 0 < b := by linarith
  constructor
  · apply isCompact_range
    have hgeo := (summable_geometric_of_lt_one (r := 1 / b)
      (by positivity) (by rw [div_lt_iff₀ hb0]; simpa using hb)).mul_left (p / b)
    refine continuous_tsum (f := fun i : ℕ => fun d : ℕ → Bool =>
      (if d i then p else 0) / b ^ (i + 1)) ?_ hgeo ?_
    · intro i
      have h : Continuous (fun t : Bool => (if t then p else 0) / b ^ (i + 1)) :=
        continuous_of_discreteTopology
      exact h.comp (continuous_apply i)
    · intro i d
      by_cases h : d i = true
      · rw [if_pos h, Real.norm_of_nonneg (by positivity), pow_succ, div_pow, one_pow]
        exact le_of_eq (by simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm])
      · rw [if_neg h, zero_div, norm_zero]
        positivity
  · intro n d
    let u (j : ℕ) := if h : j < n then d ⟨j, h⟩ else false
    let a (j : ℕ) := (if u j then p else 0) / b ^ (j + 1)
    refine ⟨u, ?_⟩
    change (∑' j, a j) = _
    have hs : ∀ j ∉ range n, a j = 0 := by
      intro j hj
      simp only [mem_range] at hj
      simp [a, u, hj]
    rw [tsum_eq_sum hs, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    simp [a, u, i.isLt]

lemma strip_argument (K L : Set ℝ) (hK : IsCompact K) (hL : IsCompact L)
    (F : ℕ → Finset (ℝ × ℝ))
    (hF : ∀ n : ℕ, ∀ z ∈ F n, z ∈ K ×ˢ L ∧ |z.1 - z.2| ≤ (1 / 3 : ℝ) ^ n)
    (many : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ n ≥ N, c ≤ (3 / 4 : ℝ) ^ n * (F n).card)
    (thin : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ x : ℝ,
      (3 / 4 : ℝ) ^ n * ((F n).filter fun z => |z.1 - x| < r).card ≤ ε) :
    ∃ x : ℝ, Irrational x ∧ x ∈ K ∧ x ∈ L := by
  obtain ⟨c, hc, large⟩ := many
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  let budget (i : ℕ) : ℝ := c / 4 * (1 / 2 : ℝ) ^ i
  have bounds (i : ℕ) : ∃ r : ℝ, ∃ N : ℕ, 0 < r ∧ ∀ n ≥ N, ∀ x : ℝ,
      (3 / 4 : ℝ) ^ n * ((F n).filter fun z => |z.1 - x| < r).card ≤ budget i := by
    obtain ⟨r, hr, N, hN⟩ := thin (budget i) (by unfold budget; positivity)
    exact ⟨r, N, hr, hN⟩
  choose r N hr hN using bounds
  let U (i : ℕ) : Set (ℝ × ℝ) :=
    {z | |z.1 - (q i : ℝ)| < r i} ∪ {z | (1 / 3 : ℝ) ^ i < |z.1 - z.2|}
  have hopen (i : ℕ) : IsOpen (U i) := by
    apply IsOpen.union
    · exact isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const
    · exact isOpen_lt continuous_const (continuous_fst.sub continuous_snd).abs
  by_contra bad
  have cover : K ×ˢ L ⊆ ⋃ i, U i := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    by_cases h : x = y
    · subst y
      have hrat : ¬ Irrational x := fun hi => bad ⟨x, hi, hx, hy⟩
      obtain ⟨a, ha⟩ := (show x ∈ Set.range (fun r : ℚ => (r : ℝ)) from not_not.mp hrat)
      obtain ⟨i, rfl⟩ := hq a
      apply Set.mem_iUnion.mpr
      refine ⟨i, Or.inl ?_⟩
      change |x - (q i : ℝ)| < r i
      simpa [ha] using hr i
    · have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 3 : ℝ))
        (by norm_num) (by norm_num)
      obtain ⟨i, hi⟩ := (ht.eventually (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr h)))).exists
      exact Set.mem_iUnion.mpr ⟨i, Or.inr hi⟩
  obtain ⟨s, hs⟩ := (hK.prod hL).elim_finite_subcover U hopen cover
  obtain ⟨n, hn, hm⟩ := large (max (s.sup id) (s.sup N))
  let strip (i : ℕ) := (F n).filter fun z => |z.1 - (q i : ℝ)| < r i
  have hsub : F n ⊆ s.biUnion strip := by
    intro z hz
    obtain ⟨hzK, hzclose⟩ := hF n z hz
    obtain ⟨i, hi, hiU⟩ := Set.mem_iUnion₂.mp (hs hzK)
    change |z.1 - (q i : ℝ)| < r i ∨ (1 / 3 : ℝ) ^ i < |z.1 - z.2| at hiU
    have hin : i ≤ n := (le_sup (f := id) hi).trans ((le_max_left _ _).trans hn)
    have hpow := pow_le_pow_of_le_one (a := (1 / 3 : ℝ)) (by norm_num) (by norm_num) hin
    have hzstrip : |z.1 - (q i : ℝ)| < r i :=
      hiU.resolve_right (not_lt_of_ge (hzclose.trans hpow))
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hz, hzstrip⟩⟩
  have hcard : (F n).card ≤ ∑ i ∈ s, (strip i).card :=
    (card_le_card hsub).trans card_biUnion_le
  have hcast : ((F n).card : ℝ) ≤ ∑ i ∈ s, ((strip i).card : ℝ) := by
    exact_mod_cast hcard
  have hbudget : ∑ i ∈ s, budget i < c := by
    have hgeo := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have hsum := hgeo.sum_le_tsum s (fun _ _ => by positivity)
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hsum
    unfold budget
    rw [← mul_sum]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsum (show 0 ≤ c / 4 by positivity)) ?_
    linarith
  apply (not_lt_of_ge hm)
  calc
    _ ≤ (3 / 4 : ℝ) ^ n * ∑ i ∈ s, ((strip i).card : ℝ) :=
      mul_le_mul_of_nonneg_left hcast (by positivity)
    _ = ∑ i ∈ s, (3 / 4 : ℝ) ^ n * ((strip i).card : ℝ) := mul_sum _ _ _
    _ ≤ ∑ i ∈ s, budget i := by
      apply sum_le_sum
      intro i hi
      exact hN i n ((le_sup (f := N) hi).trans ((le_max_right _ _).trans hn)) (q i : ℝ)
    _ < c := hbudget

theorem main : H1 → H2 → type_of% @OMA.S_mo_447007.main := by
  intro many thin
  let D (b p : ℝ) (n : ℕ) :=
    (univ : Finset (Fin n → Bool)).image fun d =>
      ∑ i : Fin n, (if d i then p else 0) / b ^ (i.val + 1)
  let F (n : ℕ) := ((D 3 2 n).product (D 4 3 n)).filter fun z =>
    |z.1 - z.2| ≤ (1 / 3 : ℝ) ^ n
  obtain ⟨hK, h3⟩ := digit_range 3 2 (by norm_num) (by norm_num)
  obtain ⟨hL, h4⟩ := digit_range 4 3 (by norm_num) (by norm_num)
  obtain ⟨x, hi, ⟨u, hu⟩, ⟨v, hv⟩⟩ := strip_argument _ _ hK hL F (by
    intro n z hz
    obtain ⟨hp, ht⟩ := mem_filter.mp hz
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    obtain ⟨a, _, ea⟩ := mem_image.mp ha
    obtain ⟨b, _, eb⟩ := mem_image.mp hb
    exact ⟨⟨ea ▸ h3 n a, eb ▸ h4 n b⟩, ht⟩) many thin
  refine ⟨x, hi, ⟨fun i => if u i then 2 else 0, ?_, ?_⟩,
    ⟨fun i => if v i then 3 else 0, ?_, ?_⟩⟩
  · intro i
    cases u i <;> simp
  · simpa using hu.symm
  · intro i
    cases v i <;> simp
  · simpa using hv.symm

end OMA.R_mo_447007_R2
