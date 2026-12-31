import OMAReductions.R_oeis_a286297_R1_H2_R1_H1_R1

-- Reduction oeis-a286297.R1.H2.R1.H1.R1.H1.R4 of the zero-label step
-- Credit: @Magicalliuning
-- Liuning Peng with Antigravity (Gemini)

/-!
# A decoupled window-and-hole reduction for the zero-label estimate

For value zero, let `r i` be the unique row of `0` on left ray `i = row + col`,
so `y = 2*r i - i` is the right ray and `c = i - r i` (when `r i < i`) is the
positive column. At cutoff `n`, let `m` be the smallest unused right ray `y`
among inputs `< n`, and let `p ≥ 1` be the smallest unused positive column
among inputs `< n`.

Define the right-side availability window `w = n - m - 2*p`, the positive-column
hole count `Bc = #{i < n : r i < i ∧ p ≤ i - r i}`, and the right-output hole
count `By = #{i < n : r i < i ∧ m ≤ 2*r i - i}`.

Two exact counting identities hold at every `n`:
- `R(n) + 1 = p + Bc`,
- `m + By = L_Y(m) + R(n)`,

which eliminate `R(n)` and `m` to give
`3 * L(n) = 2 * n + L_Y(m) + w - 2 * Bc - By + 2`.

Writing `f(n) = √2 * L(n) - n` and bracketing `L_Y(m)` by `u_k + 2*k` yields a
self-contained contraction with factor `3 - 2√2 = (√2 - 1)^2 ≈ 0.1716`:
- `f(n) ≤ (3 - 2√2) * B(n) + (√2 - 1) * w + (2√2 - 1)` (only `w` remains!),
- `-f(n) ≤ (3 - 2√2) * B(n) + 2*(√2 - 1) * Bc + (2 - √2) * By + 1`
  (since `w ≥ 0` on every positive-column input, `w` drops out!).

Hence LRC07's zero-label goal `H1` reduces to two decoupled, pure-`ℕ` bounds
that mention neither `L`, `R`, `L_Y`, `√2`, record columns, nor blocker types:
- `H1`: on every nonpositive-column input `n ≤ r n`,
  `2*n ≤ 2*m + 4*p + 2*C + Nat.log 4 n` (`w ≤ C + (1/2) log₄ n`);
- `H2`: on every positive-column input `r n < n`,
  `4*Bc + 3*By ≤ 4*C + Nat.log 4 n`.

Both hypotheses remain OPEN. Over 200,000 rays, `w ≤ 11` on all nonpositive
inputs and `2*Bc + √2*By ≤ 11.90` on all positive inputs.
No pending file is imported.
-/

namespace OMA.R_oeis_a286297_R1_H2_R1_H1_R1_H1_R4
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag
open scoped Classical

private lemma exists_unused_y (r : ℕ → ℕ) (n : ℕ) :
    ∃ y : ℕ, ¬ ∃ i < n, 2 * r i - i = y := by
  by_contra h
  push Not at h
  have hsub : range (n + 1) ⊆ (range n).image (fun i => 2 * r i - i) := by
    intro y hy
    obtain ⟨i, hi, he⟩ := h y
    exact mem_image.mpr ⟨i, mem_range.mpr hi, he⟩
  have hc := (card_le_card hsub).trans card_image_le
  rw [card_range, card_range] at hc
  omega

private lemma exists_unused_c (r : ℕ → ℕ) (n : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ¬ ∃ i < n, r i < i ∧ i - r i = c := by
  by_contra h
  push Not at h
  have hsub : Icc 1 (n + 1) ⊆ (range n).image (fun i => i - r i) := by
    intro c hc
    rw [mem_Icc] at hc
    obtain ⟨i, hi, _, he⟩ := h c (by omega)
    exact mem_image.mpr ⟨i, mem_range.mpr hi, he⟩
  have hc := (card_le_card hsub).trans card_image_le
  rw [Nat.card_Icc, card_range] at hc
  omega

private lemma log4_mul_four_le (n : ℕ) : 4 * Nat.log 4 n ≤ n := by
  by_cases hn : n = 0
  · subst hn; simp
  have hpow : 4 ^ Nat.log 4 n ≤ n := Nat.pow_log_le_self 4 hn
  have hlin (k : ℕ) : 4 * k ≤ 4 ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      rcases k with _ | k
      · norm_num
      · omega
  exact (hlin (Nat.log 4 n)).trans hpow

private lemma card_L_add_card_R (r : ℕ → ℕ) (t : ℕ) :
    ((range t).filter (fun i => i ≤ r i)).card +
    ((range t).filter (fun i => r i < i)).card = t := by
  have hsub : (range t).filter (fun i => i ≤ r i) ⊆ range t := filter_subset _ _
  have hsdiff : range t \ (range t).filter (fun i => i ≤ r i) =
      (range t).filter (fun i => r i < i) := by
    ext i
    simp only [mem_sdiff, mem_filter, mem_range]
    omega
  have h := card_sdiff_add_card_eq_card hsub
  rw [hsdiff, card_range] at h
  omega

private lemma zero_lists (r : ℕ → ℕ) (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = 0)
    (u : ℕ → ℕ) (hu : StrictMono u) (he : ∀ i, r (u i) = u i + i) :
    (∀ i, i ≤ r i → ∃ j, u j = i) ∧
    ∀ j, ((range (u j)).filter (fun i => i ≤ r i)).card = j := by
  have all (i : ℕ) (hi : i ≤ r i) : ∃ j, u j = i := by
    have := he (r i - i)
    exact ⟨r i - i, projection_inj_Y r hr _ _ (Or.inl (by omega))⟩
  refine ⟨all, fun j => ?_⟩
  have eq : ((range (u j)).filter (fun i => i ≤ r i)) = (range j).image u := by
    ext i
    constructor
    · intro hi
      obtain ⟨him, hp⟩ := mem_filter.mp hi
      obtain ⟨k, rfl⟩ := all i hp
      exact mem_image.mpr ⟨k, mem_range.mpr (hu.lt_iff_lt.mp (mem_range.mp him)), rfl⟩
    · intro hi
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (hu (mem_range.mp hk)), by rw [he]; omega⟩
  rw [eq, card_image_of_injective _ hu.injective, card_range]

private lemma leftY_bracket (r : ℕ → ℕ) (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = 0)
    (u : ℕ → ℕ) (hu : StrictMono u) (he : ∀ i, r (u i) = u i + i) (t : ℕ) :
    let j := ((range t).filter (fun i => i ≤ r i ∧ 2 * r i - i < t)).card
    (∀ k < j, u k + 2 * k < t) ∧ t ≤ u j + 2 * j := by
  intro j
  have hall := (zero_lists r hr u hu he).1
  have hf : StrictMono (fun k => u k + 2 * k) := fun a b hab => by
    dsimp only; have := hu hab; omega
  have hmem (i : ℕ) : i ∈ (range t).filter (fun i => i ≤ r i ∧ 2 * r i - i < t) ↔
      ∃ k, u k = i ∧ u k + 2 * k < t := by
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨_, hp, hy⟩
      obtain ⟨k, rfl⟩ := hall i hp
      have := he k
      exact ⟨k, rfl, by omega⟩
    · rintro ⟨k, rfl, hy⟩
      have := he k
      exact ⟨by omega, by omega, by omega⟩
  constructor
  · intro k hk
    by_contra! hle
    have hsub : (range t).filter (fun i => i ≤ r i ∧ 2 * r i - i < t) ⊆ (range k).image u := by
      intro i hi
      obtain ⟨m, rfl, hm⟩ := (hmem i).mp hi
      have hmk : m < k := hf.lt_iff_lt.mp (lt_of_lt_of_le hm hle)
      exact mem_image.mpr ⟨m, mem_range.mpr hmk, rfl⟩
    have hc := card_le_card hsub
    rw [card_image_of_injective _ hu.injective, card_range] at hc
    change j ≤ k at hc
    omega
  · by_contra! hlt
    have hsub : (range (j + 1)).image u ⊆ (range t).filter (fun i => i ≤ r i ∧ 2 * r i - i < t) := by
      intro i hi
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
      have hkj : k ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hk)
      exact (hmem (u k)).mpr ⟨k, rfl, lt_of_le_of_lt (hf.monotone hkj) hlt⟩
    have hc := card_le_card hsub
    rw [card_image_of_injective _ hu.injective, card_range] at hc
    change j + 1 ≤ j at hc
    omega

private lemma R_eq_p_add_Bc (r : ℕ → ℕ) (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = 0)
    (n p : ℕ) (hp : 0 < p) (hmin : ∀ c, 0 < c → c < p → ∃ i < n, r i < i ∧ i - r i = c) :
    ((range n).filter (fun i => r i < i)).card + 1 =
      p + ((range n).filter (fun i => r i < i ∧ p ≤ i - r i)).card := by
  let Rf := (range n).filter (fun i => r i < i)
  let Lo := (range n).filter (fun i => r i < i ∧ i - r i < p)
  let Hi := (range n).filter (fun i => r i < i ∧ p ≤ i - r i)
  have hpart : Lo.card + Hi.card = Rf.card := by
    have hsub : Lo ⊆ Rf := fun i hi => by
      obtain ⟨h1, h2, _⟩ := mem_filter.mp hi; exact mem_filter.mpr ⟨h1, h2⟩
    have hsd : Rf \ Lo = Hi := by
      ext i; simp only [Rf, Lo, Hi, mem_sdiff, mem_filter, mem_range]; omega
    have h := card_sdiff_add_card_eq_card hsub
    rw [hsd] at h; omega
  have himg : Lo.image (fun i => i - r i) = Ico 1 p := by
    ext c; simp only [mem_image, mem_filter, mem_range, mem_Ico, Lo]
    constructor
    · rintro ⟨i, ⟨_, hlt, hc⟩, rfl⟩; omega
    · rintro ⟨h1, h2⟩
      obtain ⟨i, hi, hlt, he⟩ := hmin c (by omega) h2
      exact ⟨i, ⟨hi, hlt, by omega⟩, he⟩
  have hLo : Lo.card = p - 1 := by
    have hcard : Lo.card = (Ico 1 p).card := by
      rw [← himg, card_image_of_injOn]
      intro i hi j hj e
      have h1 := (mem_filter.mp hi).2.1
      have h2 := (mem_filter.mp hj).2.1
      exact projection_inj_Y r hr i j (Or.inl (by dsimp at e; omega))
    rw [hcard, Nat.card_Ico]
  change Rf.card + 1 = p + Hi.card
  omega

private lemma m_add_By_eq (r : ℕ → ℕ) (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = 0)
    (n m : ℕ) (hmin : ∀ y < m, ∃ i < n, 2 * r i - i = y) :
    m + ((range n).filter (fun i => r i < i ∧ m ≤ 2 * r i - i)).card =
      ((range m).filter (fun i => i ≤ r i ∧ 2 * r i - i < m)).card +
      ((range n).filter (fun i => r i < i)).card := by
  let Rf := (range n).filter (fun i => r i < i)
  let Rlo := (range n).filter (fun i => r i < i ∧ 2 * r i - i < m)
  let Rhi := (range n).filter (fun i => r i < i ∧ m ≤ 2 * r i - i)
  let Llo := (range m).filter (fun i => i ≤ r i ∧ 2 * r i - i < m)
  have hRpart : Rlo.card + Rhi.card = Rf.card := by
    have hsub : Rlo ⊆ Rf := fun i hi => by
      obtain ⟨h1, h2, _⟩ := mem_filter.mp hi; exact mem_filter.mpr ⟨h1, h2⟩
    have hsd : Rf \ Rlo = Rhi := by
      ext i; simp only [Rf, Rlo, Rhi, mem_sdiff, mem_filter, mem_range]; omega
    have h := card_sdiff_add_card_eq_card hsub
    rw [hsd] at h; omega
  have hRimg : Rlo.image (fun i => 2 * r i - i) =
      (range m).filter (fun y => ∃ i < n, r i < i ∧ 2 * r i - i = y) := by
    ext y; simp only [mem_image, mem_filter, mem_range, Rlo]
    constructor
    · rintro ⟨i, ⟨hi, hlt, hy⟩, rfl⟩; exact ⟨hy, i, hi, hlt, rfl⟩
    · rintro ⟨hy, i, hi, hlt, rfl⟩; exact ⟨i, ⟨hi, hlt, hy⟩, rfl⟩
  have hLimg : Llo.image (fun i => 2 * r i - i) =
      (range m).filter (fun y => ∃ i, i ≤ r i ∧ 2 * r i - i = y) := by
    ext y; simp only [mem_image, mem_filter, mem_range, Llo]
    constructor
    · rintro ⟨i, ⟨_, hle, hy⟩, rfl⟩; exact ⟨hy, i, hle, rfl⟩
    · rintro ⟨hy, i, hle, rfl⟩
      have := (hr i).1
      exact ⟨i, ⟨by omega, hle, hy⟩, rfl⟩
  have hLy_card : Llo.card = (Llo.image (fun i => 2 * r i - i)).card := by
    rw [card_image_of_injOn]
    intro i _ j _ e
    have := (hr i).1; have := (hr j).1
    exact projection_inj_Y r hr i j (Or.inr (by dsimp at e; omega))
  have hRy_card : Rlo.card = (Rlo.image (fun i => 2 * r i - i)).card := by
    rw [card_image_of_injOn]
    intro i _ j _ e
    have := (hr i).1; have := (hr j).1
    exact projection_inj_Y r hr i j (Or.inr (by dsimp at e; omega))
  have hsub : Llo.image (fun i => 2 * r i - i) ⊆ range m := by
    rw [hLimg]; exact filter_subset _ _
  have hsd : range m \ (Llo.image (fun i => 2 * r i - i)) = Rlo.image (fun i => 2 * r i - i) := by
    rw [hLimg, hRimg]
    ext y; simp only [mem_sdiff, mem_filter, mem_range]
    constructor
    · rintro ⟨hy, hno⟩
      obtain ⟨i, hi, he⟩ := hmin y hy
      refine ⟨hy, i, hi, ?_, he⟩
      by_contra! hle
      exact hno ⟨hy, i, hle, he⟩
    · rintro ⟨hy, i, hi, hlt, he⟩
      refine ⟨hy, fun ⟨_, k, hle, hk⟩ => ?_⟩
      have := (hr i).1; have := (hr k).1
      have := projection_inj_Y r hr i k (Or.inr (by omega))
      subst k; omega
  have htot := card_sdiff_add_card_eq_card hsub
  rw [hsd, ← hRy_card, ← hLy_card, card_range] at htot
  change m + Rhi.card = Llo.card + Rf.card
  omega

/-- Upper bound on the positive-side window `n - m - 2*p` at nonpositive inputs. -/
def H1 : Prop := ∀ r : ℕ → ℕ, (∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = 0) →
  ∃ C : ℕ, ∀ n m p : ℕ, n ≤ r n → 0 < p →
    (∀ y < m, ∃ i < n, 2 * r i - i = y) →
    (∀ c, 0 < c → c < p → ∃ i < n, r i < i ∧ i - r i = c) →
    2 * n ≤ 2 * m + 4 * p + 2 * C + Nat.log 4 n

/-- Upper bound on the weighted hole count `4*Bc + 3*By` at positive inputs. -/
def H2 : Prop := ∀ r : ℕ → ℕ, (∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = 0) →
  ∃ C : ℕ, ∀ n m p : ℕ, r n < n → 0 < p →
    (∀ y < m, ∃ i < n, 2 * r i - i = y) →
    (¬ ∃ i < n, 2 * r i - i = m) →
    (∀ c, 0 < c → c < p → ∃ i < n, r i < i ∧ i - r i = c) →
    (¬ ∃ i < n, r i < i ∧ i - r i = p) →
    4 * ((range n).filter (fun i => r i < i ∧ p ≤ i - r i)).card +
    3 * ((range n).filter (fun i => r i < i ∧ m ≤ 2 * r i - i)).card ≤
      4 * C + Nat.log 4 n

/-- Exact two-sided `√2`-discrepancy bound derived from the decoupled window and hole bounds. -/
theorem count_two_sided (r : ℕ → ℕ) (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = 0)
    (C : ℕ)
    (h1 : ∀ n m p : ℕ, n ≤ r n → 0 < p →
      (∀ y < m, ∃ i < n, 2 * r i - i = y) →
      (∀ c, 0 < c → c < p → ∃ i < n, r i < i ∧ i - r i = c) →
      2 * n ≤ 2 * m + 4 * p + 2 * C + Nat.log 4 n)
    (h2 : ∀ n m p : ℕ, r n < n → 0 < p →
      (∀ y < m, ∃ i < n, 2 * r i - i = y) →
      (¬ ∃ i < n, 2 * r i - i = m) →
      (∀ c, 0 < c → c < p → ∃ i < n, r i < i ∧ i - r i = c) →
      (¬ ∃ i < n, r i < i ∧ i - r i = p) →
      4 * ((range n).filter (fun i => r i < i ∧ p ≤ i - r i)).card +
      3 * ((range n).filter (fun i => r i < i ∧ m ≤ 2 * r i - i)).card ≤
        4 * C + Nat.log 4 n)
    (t : ℕ) :
    let L (n : ℕ) := ((range n).filter (fun i => i ≤ r i)).card
    let B (n : ℕ) := (2 * C + 6 : ℝ) + (Nat.log 4 n : ℝ) / 4
    (-B t ≤ Real.sqrt 2 * (L t : ℝ) - (t : ℝ)) ∧
      (Real.sqrt 2 * (L t : ℝ) - (t : ℝ) ≤ B t) := by
  intro L B
  obtain ⟨u, hu, he⟩ := nonpositive_Q r hr
  obtain ⟨_, hLu⟩ := zero_lists r hr u hu he
  let s := Real.sqrt 2
  have hs : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_lo : (7 : ℝ) / 5 < s := sqrt_bounds_Q.1
  have hs_hi : s < 3 / 2 := sqrt_bounds_Q.2
  have hs_pos : (0 : ℝ) < s := by linarith
  have hB_mono {a b : ℕ} (h : a ≤ b) : B a ≤ B b := by
    have hlog : (Nat.log 4 a : ℝ) ≤ (Nat.log 4 b : ℝ) := by
      exact_mod_cast Nat.log_mono_right h
    dsimp [B]; linarith
  have hB_nn (n : ℕ) : (0 : ℝ) ≤ B n := by dsimp [B]; positivity
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rcases t with _ | n
    · simp only [L, range_zero, filter_empty, card_empty, Nat.cast_zero, mul_zero, sub_self]
      exact ⟨by linarith [hB_nn 0], hB_nn 0⟩
    have ih_n := ih n (Nat.lt_succ_self n)
    have hBn : B n ≤ B (n + 1) := hB_mono (Nat.le_succ n)
    have hL_step : L (n + 1) = L n + if n ≤ r n then 1 else 0 := by
      dsimp [L]; rw [range_add_one, filter_insert]
      split_ifs <;> simp [card_insert_of_notMem]
    let m := Nat.find (exists_unused_y r n)
    let p := Nat.find (exists_unused_c r n)
    have hm_unused : ¬ ∃ i < n, 2 * r i - i = m := Nat.find_spec (exists_unused_y r n)
    have hm_min : ∀ y < m, ∃ i < n, 2 * r i - i = y := by
      intro y hy
      by_contra hno
      exact Nat.find_min (exists_unused_y r n) hy hno
    have hp_spec := Nat.find_spec (exists_unused_c r n)
    have hp_pos : 0 < p := hp_spec.1
    have hp_unused : ¬ ∃ i < n, r i < i ∧ i - r i = p := hp_spec.2
    have hp_min : ∀ c, 0 < c → c < p → ∃ i < n, r i < i ∧ i - r i = c := by
      intro c hc1 hc2
      by_contra hno
      exact Nat.find_min (exists_unused_c r n) hc2 ⟨hc1, hno⟩
    have hmn : m ≤ n := by
      by_contra! hlt
      have hsub : range (n + 1) ⊆ (range n).image (fun i => 2 * r i - i) := by
        intro y hy
        obtain ⟨i, hi, he'⟩ := hm_min y (by rw [mem_range] at hy; omega)
        exact mem_image.mpr ⟨i, mem_range.mpr hi, he'⟩
      have hc := (card_le_card hsub).trans card_image_le
      rw [card_range, card_range] at hc; omega
    let Bc := ((range n).filter (fun i => r i < i ∧ p ≤ i - r i)).card
    let By := ((range n).filter (fun i => r i < i ∧ m ≤ 2 * r i - i)).card
    let j' := ((range m).filter (fun i => i ≤ r i ∧ 2 * r i - i < m)).card
    have hR1 := R_eq_p_add_Bc r hr n p hp_pos hp_min
    have hR2 := m_add_By_eq r hr n m hm_min
    have hLR := card_L_add_card_R r n
    change L n + _ = n at hLR
    let w : ℝ := (n : ℝ) - (m : ℝ) - 2 * (p : ℝ)
    have hm_eq : (m : ℝ) = 2 * (L n : ℝ) - (n : ℝ) - w + 2 * (Bc : ℝ) - 2 := by
      have hz : ((range n).filter (fun i => r i < i)).card + 1 = p + Bc := hR1
      have hzr : (((range n).filter (fun i => r i < i)).card : ℝ) + 1 = (p : ℝ) + (Bc : ℝ) := by
        exact_mod_cast hz
      have hLRr : (L n : ℝ) + (((range n).filter (fun i => r i < i)).card : ℝ) = (n : ℝ) := by
        exact_mod_cast hLR
      dsimp [w]; linarith only [hzr, hLRr]
    have hj_eq : (j' : ℝ) = 3 * (L n : ℝ) - 2 * (n : ℝ) - w + 2 * (Bc : ℝ) + (By : ℝ) - 2 := by
      have h2r : (m : ℝ) + (By : ℝ) = (j' : ℝ) + (((range n).filter (fun i => r i < i)).card : ℝ) := by
        exact_mod_cast hR2
      have hLRr : (L n : ℝ) + (((range n).filter (fun i => r i < i)).card : ℝ) = (n : ℝ) := by
        exact_mod_cast hLR
      linarith only [h2r, hLRr, hm_eq]
    obtain ⟨hbelow, habove⟩ := leftY_bracket r hr u hu he m
    change ∀ k < j', u k + 2 * k < m at hbelow
    change m ≤ u j' + 2 * j' at habove
    have hlog_n : (Nat.log 4 n : ℝ) ≤ (n : ℝ) / 4 := by
      have : (4 : ℝ) * (Nat.log 4 n : ℝ) ≤ (n : ℝ) := by exact_mod_cast log4_mul_four_le n
      linarith
    have hlog_mono : (Nat.log 4 n : ℝ) ≤ (Nat.log 4 (n + 1) : ℝ) := by
      exact_mod_cast Nat.log_mono_right (Nat.le_succ n)
    have hlog_nn : (0 : ℝ) ≤ (Nat.log 4 n : ℝ) := Nat.cast_nonneg _
    have hcoef_sum : (3 - 2 * s) / 4 + (s - 1) / 2 = (1 : ℝ) / 4 := by ring
    rcases le_or_gt n (r n) with hLside | hRside
    · -- L-step at n: L(n+1) = L(n) + 1
      have hLn1 : (L (n + 1) : ℝ) = (L n : ℝ) + 1 := by
        rw [hL_step, if_pos hLside]; push_cast; rfl
      have hfn1 : s * (L (n + 1) : ℝ) - ((n + 1 : ℕ) : ℝ) =
          (s * (L n : ℝ) - (n : ℝ)) + (s - 1) := by
        rw [hLn1]; push_cast; ring
      constructor
      · linarith only [ih_n.1, hBn, hfn1, hs_lo]
      · have hw_nat := h1 n m p hLside hp_pos hm_min hp_min
        have hw_r : (2 : ℝ) * w ≤ 2 * (C : ℝ) + (Nat.log 4 n : ℝ) := by
          have : (2 : ℝ) * n ≤ 2 * m + 4 * p + 2 * C + Nat.log 4 n := by exact_mod_cast hw_nat
          dsimp [w]; linarith only [this]
        cases hj : j' with
        | zero =>
          have hm0 : m = 0 := by
            rw [hj, mul_zero, add_zero] at habove
            have hby0 : u 0 = 0 := by
              by_contra hne
              have : 0 < u 0 := by omega
              have h0 : 0 ≤ r 0 := Nat.zero_le _
              have := (zero_lists r hr u hu he).1 0 h0
              obtain ⟨k, hk⟩ := this
              have := hu.monotone (Nat.zero_le k)
              omega
            omega
          have h2L : 2 * (L n : ℝ) = (n : ℝ) + w - 2 * (Bc : ℝ) + 2 := by
            have : (m : ℝ) = 0 := by exact_mod_cast hm0
            linarith only [hm_eq, this]
          have h2f : 2 * (s * (L n : ℝ) - (n : ℝ)) =
              -(2 - s) * (n : ℝ) + s * (w - 2 * (Bc : ℝ) + 2) := by
            linear_combination s * h2L
          have hBc0 : (0 : ℝ) ≤ (Bc : ℝ) := Nat.cast_nonneg _
          have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
          have hC0 : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg _
          change s * (L (n + 1) : ℝ) - ((n + 1 : ℕ) : ℝ) ≤ B (n + 1)
          rw [hfn1]; dsimp [B]
          nlinarith only [h2f, hw_r, hlog_n, hlog_mono, hlog_nn, hBc0, hn0, hC0, hs_lo, hs_hi]
        | succ k =>
          have huk_lt : u k < n := by
            have := hbelow k (by omega); omega
          have hih_hi := (ih (u k) (by omega)).2
          rw [show L (u k) = k from hLu k] at hih_hi
          change s * (k : ℝ) - (u k : ℝ) ≤ B (u k) at hih_hi
          have huk_lo : s * (k : ℝ) - B n ≤ (u k : ℝ) := by
            linarith only [hih_hi, hB_mono huk_lt.le]
          have hmk : (u k : ℝ) + 2 * (k : ℝ) ≤ (m : ℝ) := by
            exact_mod_cast (hbelow k (by omega)).le
          have hstep1 : (s + 2) * (k : ℝ) ≤ (m : ℝ) + B n := by linarith only [huk_lo, hmk]
          have hk_eq : (k : ℝ) = 3 * (L n : ℝ) - 2 * (n : ℝ) - w + 2 * (Bc : ℝ) + (By : ℝ) - 3 := by
            have : (j' : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hj
            linarith only [hj_eq, this]
          have hcomb : (3 + 2 * s) * (s * (L n : ℝ) - (n : ℝ)) ≤
              B n + (s + 1) * (w - 2 * (Bc : ℝ) + 2) - (s + 2) * (By : ℝ) + (s + 2) := by
            rw [hk_eq, hm_eq] at hstep1
            linear_combination hstep1 + (2 * (L n : ℝ)) * hs
          have hBc0 : (0 : ℝ) ≤ (Bc : ℝ) := Nat.cast_nonneg _
          have hBy0 : (0 : ℝ) ≤ (By : ℝ) := Nat.cast_nonneg _
          have hmul := mul_le_mul_of_nonneg_left
            (show (3 + 2 * s) * (s * (L n : ℝ) - (n : ℝ)) ≤ B n + (s + 1) * w + (3 * s + 4) by
              nlinarith only [hcomb, hBc0, hBy0, hs_pos])
            (show (0 : ℝ) ≤ 3 - 2 * s by linarith)
          have hfn_hi : s * (L n : ℝ) - (n : ℝ) ≤ (3 - 2 * s) * B n + (s - 1) * w + s := by
            have h1' : (3 - 2 * s) * (3 + 2 * s) = 1 := by linear_combination -4 * hs
            have h2' : (3 - 2 * s) * (s + 1) = s - 1 := by linear_combination -2 * hs
            have h3' : (3 - 2 * s) * (3 * s + 4) = s := by linear_combination -6 * hs
            linear_combination hmul - (s * (L n : ℝ) - (n : ℝ)) * h1' + w * h2' + h3'
          have hw_s : (s - 1) * w ≤ (s - 1) * (C : ℝ) + (s - 1) / 2 * (Nat.log 4 n : ℝ) := by
            have := mul_le_mul_of_nonneg_left hw_r (show (0 : ℝ) ≤ s - 1 by linarith)
            linarith only [this]
          have hC0 : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg _
          change s * (L (n + 1) : ℝ) - ((n + 1 : ℕ) : ℝ) ≤ B (n + 1)
          rw [hfn1]; dsimp [B] at hfn_hi ⊢
          nlinarith only [hfn_hi, hw_s, hcoef_sum, hlog_mono, hlog_nn, hC0, hs_lo, hs_hi]
    · -- R-step at n: L(n+1) = L(n), w ≥ 0
      have hLn1 : (L (n + 1) : ℝ) = (L n : ℝ) := by
        rw [hL_step, if_neg (by omega)]; simp
      have hfn1 : s * (L (n + 1) : ℝ) - ((n + 1 : ℕ) : ℝ) =
          (s * (L n : ℝ) - (n : ℝ)) - 1 := by
        rw [hLn1]; push_cast; ring
      constructor
      · have hw_nn : (0 : ℝ) ≤ w := by
          have hy_un : ¬ ∃ i < n, 2 * r i - i = 2 * r n - n := by
            rintro ⟨i, hi, he'⟩
            have := (hr i).1; have := (hr n).1
            have := projection_inj_Y r hr i n (Or.inr (by omega))
            omega
          have hc_un : ¬ ∃ i < n, r i < i ∧ i - r i = n - r n := by
            rintro ⟨i, hi, hlt, he'⟩
            have := projection_inj_Y r hr i n (Or.inl (by omega))
            omega
          have hm_le : m ≤ 2 * r n - n := Nat.find_min' (exists_unused_y r n) hy_un
          have hp_le : p ≤ n - r n := Nat.find_min' (exists_unused_c r n) ⟨by omega, hc_un⟩
          have hnat : m + 2 * p ≤ n := by have := (hr n).1; omega
          have hr' : (m : ℝ) + 2 * (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
          dsimp [w]; linarith only [hr']
        have hbcby_nat := h2 n m p hRside hp_pos hm_min hm_unused hp_min hp_unused
        have hbcby_r : 4 * (Bc : ℝ) + 3 * (By : ℝ) ≤ 4 * (C : ℝ) + (Nat.log 4 n : ℝ) := by
          exact_mod_cast hbcby_nat
        have hBc0 : (0 : ℝ) ≤ (Bc : ℝ) := Nat.cast_nonneg _
        have hBy0 : (0 : ℝ) ≤ (By : ℝ) := Nat.cast_nonneg _
        have hC0 : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg _
        by_cases huj : u j' < n
        · have hih_lo := (ih (u j') (by omega)).1
          rw [show L (u j') = j' from hLu j'] at hih_lo
          change -B (u j') ≤ s * (j' : ℝ) - (u j' : ℝ) at hih_lo
          have huj_hi : (u j' : ℝ) ≤ s * (j' : ℝ) + B n := by
            linarith only [hih_lo, hB_mono huj.le]
          have hmj : (m : ℝ) ≤ (u j' : ℝ) + 2 * (j' : ℝ) := by exact_mod_cast habove
          have hstep1 : (m : ℝ) - B n ≤ (s + 2) * (j' : ℝ) := by linarith only [huj_hi, hmj]
          have hcomb : -B n + (s + 1) * (w - 2 * (Bc : ℝ) + 2) - (s + 2) * (By : ℝ) ≤
              (3 + 2 * s) * (s * (L n : ℝ) - (n : ℝ)) := by
            rw [hm_eq, hj_eq] at hstep1
            linear_combination hstep1 - (2 * (L n : ℝ)) * hs
          have hmul := mul_le_mul_of_nonneg_left
            (show -(B n + 2 * (s + 1) * (Bc : ℝ) + (s + 2) * (By : ℝ)) ≤
                (3 + 2 * s) * (s * (L n : ℝ) - (n : ℝ)) by
              nlinarith only [hcomb, hw_nn, hs_pos])
            (show (0 : ℝ) ≤ 3 - 2 * s by linarith)
          have hfn_lo : -(s * (L n : ℝ) - (n : ℝ)) ≤
              (3 - 2 * s) * B n + 2 * (s - 1) * (Bc : ℝ) + (2 - s) * (By : ℝ) := by
            have h1' : (3 - 2 * s) * (3 + 2 * s) = 1 := by linear_combination -4 * hs
            have h2' : (3 - 2 * s) * (s + 1) = s - 1 := by linear_combination -2 * hs
            have h3' : (3 - 2 * s) * (s + 2) = 2 - s := by linear_combination -2 * hs
            linear_combination hmul + (s * (L n : ℝ) - (n : ℝ)) * h1' + 2 * (Bc : ℝ) * h2' + (By : ℝ) * h3'
          have hwt : 2 * (s - 1) * (Bc : ℝ) + (2 - s) * (By : ℝ) ≤
              (s - 1) / 2 * (4 * (Bc : ℝ) + 3 * (By : ℝ)) := by
            have hss : (s - 1) * s = 2 - s := by linear_combination hs
            nlinarith only [hss, hBy0, hs_lo, hs_hi]
          have hwt2 : (s - 1) / 2 * (4 * (Bc : ℝ) + 3 * (By : ℝ)) ≤
              2 * (s - 1) * (C : ℝ) + (s - 1) / 2 * (Nat.log 4 n : ℝ) := by
            have := mul_le_mul_of_nonneg_left hbcby_r (show (0 : ℝ) ≤ (s - 1) / 2 by linarith)
            linarith only [this]
          change -B (n + 1) ≤ s * (L (n + 1) : ℝ) - ((n + 1 : ℕ) : ℝ)
          rw [hfn1]; dsimp [B] at hfn_lo ⊢
          nlinarith only [hfn_lo, hwt, hwt2, hcoef_sum, hlog_mono, hlog_nn, hC0, hs_lo, hs_hi]
        · push Not at huj
          have hLj : L n ≤ j' := by
            have hsub : (range n).filter (fun i => i ≤ r i) ⊆ (range j').image u := by
              intro i hi
              obtain ⟨hin, hle⟩ := mem_filter.mp hi
              obtain ⟨k, rfl⟩ := (zero_lists r hr u hu he).1 i hle
              exact mem_image.mpr ⟨k, mem_range.mpr (hu.lt_iff_lt.mp (lt_of_lt_of_le (mem_range.mp hin) huj)), rfl⟩
            have hc := card_le_card hsub
            rwa [card_image_of_injective _ hu.injective, card_range] at hc
          have hjL : j' ≤ L n := by
            have h1' : j' ≤ ((range m).filter (fun i => i ≤ r i)).card :=
              card_le_card (fun i hi => by
                obtain ⟨h1', h2', _⟩ := mem_filter.mp hi; exact mem_filter.mpr ⟨h1', h2'⟩)
            have h2' : ((range m).filter (fun i => i ≤ r i)).card ≤ L n :=
              card_le_card (filter_subset_filter _ (range_mono hmn))
            exact h1'.trans h2'
          have hjeq : (j' : ℝ) = (L n : ℝ) := by exact_mod_cast (le_antisymm hjL hLj)
          have h2L : 2 * (L n : ℝ) = 2 * (n : ℝ) + w - 2 * (Bc : ℝ) - (By : ℝ) + 2 := by
            linarith only [hj_eq, hjeq]
          have h2f : 2 * (s * (L n : ℝ) - (n : ℝ)) =
              2 * (s - 1) * (n : ℝ) + s * (w - 2 * (Bc : ℝ) - (By : ℝ) + 2) := by
            linear_combination s * h2L
          have hbd1 : -(s / 2 * (4 * (Bc : ℝ) + 3 * (By : ℝ))) ≤ -s * (2 * (Bc : ℝ) + (By : ℝ)) := by
            nlinarith only [hs_pos, hBc0, hBy0]
          have hbd2 := mul_le_mul_of_nonneg_left hbcby_r (show (0 : ℝ) ≤ s / 2 by linarith)
          change -B (n + 1) ≤ s * (L (n + 1) : ℝ) - ((n + 1 : ℕ) : ℝ)
          rw [hfn1]; dsimp [B]
          nlinarith only [h2f, hw_nn, hbd1, hbd2, hlog_n, hlog_mono, hlog_nn, hC0, hs_lo, hs_hi,
            Nat.cast_nonneg (α := ℝ) n]
      · linarith only [ih_n.2, hBn, hfn1]

/-- Main reduction: the decoupled window and hole bounds imply LRC07's H1. -/
theorem main : H1 → H2 → OMA.R_oeis_a286297_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2
  choose r hr using fun i => actual_left_rays i 0
  obtain ⟨C1, hc1⟩ := h1 r hr
  obtain ⟨C2, hc2⟩ := h2 r hr
  let C := max C1 C2
  have hc1' (n m p : ℕ) (hL : n ≤ r n) (hp : 0 < p)
      (hm : ∀ y < m, ∃ i < n, 2 * r i - i = y)
      (hpm : ∀ c, 0 < c → c < p → ∃ i < n, r i < i ∧ i - r i = c) :
      2 * n ≤ 2 * m + 4 * p + 2 * C + Nat.log 4 n :=
    (hc1 n m p hL hp hm hpm).trans (by have := le_max_left C1 C2; omega)
  have hc2' (n m p : ℕ) (hR : r n < n) (hp : 0 < p)
      (hm : ∀ y < m, ∃ i < n, 2 * r i - i = y) (hmu : ¬ ∃ i < n, 2 * r i - i = m)
      (hpm : ∀ c, 0 < c → c < p → ∃ i < n, r i < i ∧ i - r i = c)
      (hpu : ¬ ∃ i < n, r i < i ∧ i - r i = p) :
      4 * ((range n).filter (fun i => r i < i ∧ p ≤ i - r i)).card +
      3 * ((range n).filter (fun i => r i < i ∧ m ≤ 2 * r i - i)).card ≤
        4 * C + Nat.log 4 n :=
    (hc2 n m p hR hp hm hmu hpm hpu).trans (by have := le_max_right C1 C2; omega)
  obtain ⟨u, hu, he⟩ := nonpositive_Q r hr
  obtain ⟨_, hLu⟩ := zero_lists r hr u hu he
  let K : ℝ := (2 * C + 7 : ℝ)
  refine ⟨K, by dsimp [K]; positivity, fun j s' hv => ?_⟩
  rw [OMA.R_oeis_a286297_R1_H2_R1_H1_R1.label_cell] at hv
  have hn := actual_left_injective (hr s').1 (by omega : s' ≤ 2 * (s' + j)) ((hr s').2.trans hv.symm)
  have heq : u j = s' := projection_inj_Y r hr _ _ (Or.inl (by have := he j; omega))
  subst s'
  change Real.sqrt 2 * (j : ℝ) ≤ (u j : ℝ) + K + (Nat.log 4 j : ℝ) / 4
  by_cases hj : j = 0
  · subst hj
    simp only [Nat.cast_zero, mul_zero, Nat.log_zero_right, zero_div, add_zero]
    dsimp [K]; positivity
  by_cases hbig : 4 * j ≤ u j
  · have hbr : (4 : ℝ) * j ≤ (u j : ℝ) := by exact_mod_cast hbig
    have hs_hi : Real.sqrt 2 < 3 / 2 := sqrt_bounds_Q.2
    have hKnn : (0 : ℝ) ≤ K := by dsimp [K]; positivity
    have hlnn : (0 : ℝ) ≤ (Nat.log 4 j : ℝ) / 4 := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  push Not at hbig
  have hlog : Nat.log 4 (u j) ≤ Nat.log 4 j + 1 := by
    calc Nat.log 4 (u j) ≤ Nat.log 4 (j * 4) := Nat.log_mono_right (by omega)
      _ = Nat.log 4 j + 1 := Nat.log_mul_base (by norm_num : 1 < 4) hj
  have hlogr : (Nat.log 4 (u j) : ℝ) ≤ (Nat.log 4 j : ℝ) + 1 := by exact_mod_cast hlog
  have hcnt := (count_two_sided r hr C hc1' hc2' (u j)).2
  dsimp only at hcnt
  rw [hLu j] at hcnt
  dsimp [K]; linarith only [hcnt, hlogr]

end OMA.R_oeis_a286297_R1_H2_R1_H1_R1_H1_R4
