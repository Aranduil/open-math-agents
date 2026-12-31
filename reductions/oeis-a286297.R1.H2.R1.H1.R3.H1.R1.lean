import OMAReductions.R_oeis_a286297_R1_H2_R1_H1_R3

-- Reduction oeis-a286297.R1.H2.R1.H1.R3.H1.R1 of the zero-label step
-- Credit: @Magicalliuning
-- Liuning Peng with Antigravity (Gemini)

/-!
# Eliminating the window bound for the zero-label estimate via greedy row blocking

For value zero, let `r i` be the unique row of `0` on left ray `i = row + col`, so
`y = 2*r i - i` is the right ray and `c = i - r i` (when `r i < i`) is the positive column.
At cutoff `n`, let `m` be the smallest unused right ray `y` among inputs `< n`, and let `p ≥ 1`
be the smallest unused positive column among inputs `< n`.

Define the right-side availability window `w = n - m - 2*p`, the positive-column hole count
`Bc = #{i < n : r i < i ∧ p ≤ i - r i}`, and the right-output hole count
`By = #{i < n : r i < i ∧ m ≤ 2*r i - i}`.

Previously, `oeis-a286297.R1.H2.R1.H1.R1.H1.R4` reduced the zero-label estimate (`ZeroFloor`)
to TWO coupled hypotheses: an upper bound on the window `w` at `L`-steps (`n ≤ r n`) and a
coupled hole bound `4*Bc + 3*By` at `R`-steps (`r n < n`).

This file **unconditionally eliminates the window bound `w`** by proving the greedy row-blocking
theorem `window_from_holes`: for every `c ∈ [p, p + ⌈w/2⌉)`, cell `(m + c, c)` has left ray
`m + 2*c < n`, unused right ray `m`, and valid coordinates; by `earlier_zero_Q`, it must be
blocked by either (1) an earlier `R`-step on column `c` (`≤ Bc`), (2) an earlier `R`-step on
left ray `m + 2*c` (`≤ Bc`), (3) an earlier `R`-step in row `m + c` (`≤ By`), or (4) an
`L`-step `u j < n` in row `u j + j = m + c`. Under decoupled envelopes `-B_neg ≤ f(t) ≤ B_pos`
for `f(t) = √2 * L(t) - t`, the density `1 / (√2 + 1) = √2 - 1` of `L`-rows gives unconditionally:

  `w ≤ (2 + √2) * (2 * Bc + By) + √2 * (B_pos + B_neg) + 2`.

Substituting into the exact counting identities yields a **decoupled two-envelope contraction**:
- `B_neg` closes independently on `R`-steps with factor `3 - 2√2 ≈ 0.1716 < 1`;
- `B_pos` then closes on `L`-steps with factor `(3 - 2√2) + (√2 - 1) * √2 = 5 - 3√2 ≈ 0.7574 < 1`,
  extending `Bc, By` across `L`-steps by at most `+1` from the most recent `R`-step.

Hence `OMA.R_oeis_a286297_R1_H2_R1_H1_R3.H1` reduces to two completely decoupled, pure-`ℕ`,
window-free hole bounds on `R`-steps:
- `H1`: pure positive-column hole bound `48 * Bc ≤ C + Nat.log 4 n` (no `m`, `y`, or `w`);
- `H2`: pure right-ray hole bound `24 * By ≤ C + Nat.log 4 n` (no `p` or `w`).

Over 250,000 left rays empirically, `Bc ≤ 4` and `By ≤ 8`, so `48*Bc ≤ 384` and `24*By ≤ 384`.
No pending file is imported.
-/

namespace OMA.R_oeis_a286297_R1_H2_R1_H1_R3_H1_R1
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag
open scoped Classical

private lemma sqrt2_tight : (141 : ℝ) / 100 < Real.sqrt 2 ∧ Real.sqrt 2 < 142 / 100 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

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

/-- Unconditional greedy row-blocking bound on the right-side availability window `w = n - m - 2*p`:
every cell `(m + c, c)` with `c ∈ [p, p + ⌈w/2⌉)` lies at left ray `m + 2*c < n` and unused
right ray `m`, so `earlier_zero_Q` forces it to be blocked by either `Bc` (at most twice),
`By` (at most once), or an `L`-row `u j + j = m + c` with `u j < n`. Under two-sided bounds
`-B_neg ≤ √2 * j - u j ≤ B_pos` for all `u j < n`, the `L`-row density `√2 - 1` yields
`w ≤ (2 + √2) * (2 * Bc + By) + √2 * (B_pos + B_neg) + 2`. -/
theorem window_from_holes (r : ℕ → ℕ) (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = 0)
    (u : ℕ → ℕ) (hu : StrictMono u) (he : ∀ i, r (u i) = u i + i)
    (n m p : ℕ) (hp : 0 < p) (hm_unused : ¬ ∃ i < n, 2 * r i - i = m)
    (B_pos B_neg : ℝ) (hBp : 0 ≤ B_pos) (hBn : 0 ≤ B_neg)
    (hB_u : ∀ j : ℕ, u j < n →
      -B_neg ≤ Real.sqrt 2 * (j : ℝ) - (u j : ℝ) ∧
        Real.sqrt 2 * (j : ℝ) - (u j : ℝ) ≤ B_pos) :
    let Bc := ((range n).filter (fun i => r i < i ∧ p ≤ i - r i)).card
    let By := ((range n).filter (fun i => r i < i ∧ m ≤ 2 * r i - i)).card
    (n : ℝ) - (m : ℝ) - 2 * (p : ℝ) ≤
      (2 + Real.sqrt 2) * (2 * (Bc : ℝ) + (By : ℝ)) + Real.sqrt 2 * (B_pos + B_neg) + 2 := by
  intro Bc By
  let s := Real.sqrt 2
  have hs : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_lo : (7 : ℝ) / 5 < s := sqrt_bounds_Q.1
  have hs_hi : s < 3 / 2 := sqrt_bounds_Q.2
  have hBc0 : (0 : ℝ) ≤ (Bc : ℝ) := Nat.cast_nonneg _
  have hBy0 : (0 : ℝ) ≤ (By : ℝ) := Nat.cast_nonneg _
  by_cases hw_le : n ≤ m + 2 * p
  · have hnr : (n : ℝ) ≤ (m : ℝ) + 2 * (p : ℝ) := by exact_mod_cast hw_le
    nlinarith only [hnr, hBc0, hBy0, hBp, hBn, hs_lo]
  push Not at hw_le
  let K : ℕ := (n - m - 2 * p + 1) / 2
  have hK_pos : 1 ≤ K := by dsimp [K]; omega
  have hw_le_2K : (n : ℝ) - (m : ℝ) - 2 * (p : ℝ) ≤ 2 * (K : ℝ) := by
    have hnat : n ≤ m + 2 * p + 2 * K := by dsimp [K]; omega
    have hr' : (n : ℝ) ≤ (m : ℝ) + 2 * (p : ℝ) + 2 * (K : ℝ) := by exact_mod_cast hnat
    linarith only [hr']
  let R_Bc := (range n).filter (fun i => r i < i ∧ p ≤ i - r i)
  let R_By := (range n).filter (fun i => r i < i ∧ m ≤ 2 * r i - i)
  let I := Ico p (p + K)
  let S1 := I.filter (fun c => ∃ i < n, r i < i ∧ i - r i = c)
  let S2 := I.filter (fun c => r (m + 2 * c) < m + c)
  let S3 := I.filter (fun c => ∃ i < n, r i = m + c ∧ r i < i ∧ m ≤ 2 * r i - i)
  let S4 := I.filter (fun c => ∃ j, u j < n ∧ u j + j = m + c)
  have hcover : I ⊆ S1 ∪ S2 ∪ S3 ∪ S4 := by
    intro c hc
    have hcp : p ≤ c := (mem_Ico.mp hc).1
    have hcK : c < p + K := (mem_Ico.mp hc).2
    have hx_lt : m + 2 * c < n := by dsimp [K] at hcK; omega
    simp only [mem_union, S1, S2, S3, S4, mem_filter]
    rcases lt_trichotomy (r (m + 2 * c)) (m + c) with hlt | heq | hgt
    · exact Or.inl (Or.inl (Or.inr ⟨hc, hlt⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨hc, m + 2 * c, hx_lt, by omega, by omega⟩))
    · obtain ⟨t, ht_ord, ht_conf⟩ :=
        earlier_zero_Q r hr (m + c) (m + 2 * c) (by omega) hgt
      rcases ht_conf with hrow | hcol | hry
      · have ht_lt : t < m + 2 * c := by omega
        by_cases htL : t ≤ r t
        · obtain ⟨j, rfl⟩ := (zero_lists r hr u hu he).1 t htL
          have hru := he j
          exact Or.inr ⟨hc, j, by omega, by omega⟩
        · exact Or.inl (Or.inr ⟨hc, t, by omega, hrow, by omega, by omega⟩)
      · by_cases hrow : r t = m + c
        · have ht_lt : t < m + 2 * c := by omega
          omega
        · have hrt_lt : r t < m + c := by omega
          exact Or.inl (Or.inl (Or.inl ⟨hc, t, by omega, by omega, by omega⟩))
      · by_cases hrow : r t = m + c
        · have ht_lt : t < m + 2 * c := by omega
          omega
        · have hrt_lt : r t < m + c := by omega
          have ht_lt : t < n := by omega
          have hyt : 2 * r t - t = m := by omega
          exact False.elim (hm_unused ⟨t, ht_lt, hyt⟩)
  have hS1_le : S1.card ≤ Bc := by
    have hsub : S1 ⊆ R_Bc.image (fun i => i - r i) := by
      intro c hc
      obtain ⟨hcI, i, hin, hlt, heq⟩ := mem_filter.mp hc
      have hcp := (mem_Ico.mp hcI).1
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr hin, hlt, by omega⟩, heq⟩
    exact (card_le_card hsub).trans card_image_le
  have hS2_le : S2.card ≤ Bc := by
    have hsub : S2.image (fun c => m + 2 * c) ⊆ R_Bc := by
      intro x hx
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hx
      obtain ⟨hcI, hlt⟩ := mem_filter.mp hc
      have hcp := (mem_Ico.mp hcI).1
      have hcK := (mem_Ico.mp hcI).2
      have hx_lt : m + 2 * c < n := by dsimp [K] at hcK; omega
      exact mem_filter.mpr ⟨mem_range.mpr hx_lt, by omega, by omega⟩
    have hinj : Function.Injective (fun c : ℕ => m + 2 * c) := fun a b h => by dsimp only at h; omega
    rw [← card_image_of_injective S2 hinj]
    exact card_le_card hsub
  have hS3_le : S3.card ≤ By := by
    have hsub : S3.image (fun c => m + c) ⊆ R_By.image r := by
      intro y hy
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hy
      obtain ⟨_, i, hin, hrow, hlt, hyi⟩ := mem_filter.mp hc
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr hin, hlt, hyi⟩, hrow⟩
    have hinj : Function.Injective (fun c : ℕ => m + c) := fun a b h => by dsimp only at h; omega
    rw [← card_image_of_injective S3 hinj]
    exact (card_le_card hsub).trans card_image_le
  let J := (range n).filter (fun j => u j < n ∧ m + p ≤ u j + j ∧ u j + j < m + p + K)
  have hS4_le_J : S4.card ≤ J.card := by
    have hsub : S4.image (fun c => m + c) ⊆ J.image (fun j => u j + j) := by
      intro y hy
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hy
      obtain ⟨hcI, j, huj, heq⟩ := mem_filter.mp hc
      have hcp := (mem_Ico.mp hcI).1
      have hcK := (mem_Ico.mp hcI).2
      have hj_lt : j < n := lt_of_le_of_lt (hu.id_le j) huj
      exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr hj_lt, huj, by omega, by omega⟩, heq⟩
    have hinj : Function.Injective (fun c : ℕ => m + c) := fun a b h => by dsimp only at h; omega
    rw [← card_image_of_injective S4 hinj]
    exact (card_le_card hsub).trans card_image_le
  have hK_le_sum : K ≤ S1.card + S2.card + S3.card + S4.card := by
    have h1 := card_le_card hcover
    have h2 : (S1 ∪ S2 ∪ S3 ∪ S4).card ≤ S1.card + S2.card + S3.card + S4.card := by
      calc (S1 ∪ S2 ∪ S3 ∪ S4).card
          ≤ (S1 ∪ S2 ∪ S3).card + S4.card := card_union_le _ _
        _ ≤ (S1 ∪ S2).card + S3.card + S4.card := Nat.add_le_add_right (card_union_le _ _) _
        _ ≤ S1.card + S2.card + S3.card + S4.card := Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
    have hI : I.card = K := by dsimp [I]; rw [Nat.card_Ico]; omega
    omega
  have hK_bcby : (K : ℝ) ≤ 2 * (Bc : ℝ) + (By : ℝ) + (J.card : ℝ) := by
    have hnat : K ≤ 2 * Bc + By + J.card := by omega
    exact_mod_cast hnat
  by_cases hJne : J.Nonempty
  · let j₁ := J.min' hJne
    let j₂ := J.max' hJne
    have hj₁_mem : j₁ ∈ J := min'_mem J hJne
    have hj₂_mem : j₂ ∈ J := max'_mem J hJne
    have hj₁_le : j₁ ≤ j₂ := min'_le J j₂ hj₂_mem
    have hJ_card : J.card ≤ j₂ - j₁ + 1 := by
      have hsub : J ⊆ Icc j₁ j₂ := fun j hj =>
        mem_Icc.mpr ⟨min'_le J j hj, le_max' J j hj⟩
      exact (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    have hJ_r : (J.card : ℝ) ≤ (j₂ : ℝ) - (j₁ : ℝ) + 1 := by
      have hnat : J.card + j₁ ≤ j₂ + 1 := by omega
      have hr' : (J.card : ℝ) + (j₁ : ℝ) ≤ (j₂ : ℝ) + 1 := by exact_mod_cast hnat
      linarith only [hr']
    have h1_prop := (mem_filter.mp hj₁_mem).2
    have h2_prop := (mem_filter.mp hj₂_mem).2
    have hdiff_nat : (u j₂ + j₂) - (u j₁ + j₁) ≤ K - 1 := by omega
    have hdiff_r : ((u j₂ : ℝ) + (j₂ : ℝ)) - ((u j₁ : ℝ) + (j₁ : ℝ)) ≤ (K : ℝ) - 1 := by
      have hnat : u j₂ + j₂ + 1 ≤ u j₁ + j₁ + K := by omega
      have hr' : (u j₂ : ℝ) + (j₂ : ℝ) + 1 ≤ (u j₁ : ℝ) + (j₁ : ℝ) + (K : ℝ) := by exact_mod_cast hnat
      linarith only [hr']
    have hB1 := (hB_u j₁ h1_prop.1).1
    have hB2 := (hB_u j₂ h2_prop.1).2
    have hstep : (s + 1) * ((j₂ : ℝ) - (j₁ : ℝ)) ≤ (K : ℝ) - 1 + B_pos + B_neg := by
      change -B_neg ≤ s * (j₁ : ℝ) - (u j₁ : ℝ) at hB1
      change s * (j₂ : ℝ) - (u j₂ : ℝ) ≤ B_pos at hB2
      have hrew : (s + 1) * ((j₂ : ℝ) - (j₁ : ℝ)) =
          s * (j₂ : ℝ) - s * (j₁ : ℝ) + ((j₂ : ℝ) - (j₁ : ℝ)) := by ring
      linarith only [hrew, hdiff_r, hB1, hB2]
    have hmul1 := mul_le_mul_of_nonneg_left hstep (show (0 : ℝ) ≤ s - 1 by linarith only [hs_lo])
    have hj_diff : (j₂ : ℝ) - (j₁ : ℝ) ≤ (s - 1) * ((K : ℝ) - 1 + B_pos + B_neg) := by
      have hprod : (s - 1) * (s + 1) = 1 := by linear_combination hs
      linear_combination hmul1 - ((j₂ : ℝ) - (j₁ : ℝ)) * hprod
    have hK_red : (2 - s) * (K : ℝ) ≤
        2 * (Bc : ℝ) + (By : ℝ) + (s - 1) * (B_pos + B_neg) + (2 - s) := by
      linarith only [hK_bcby, hJ_r, hj_diff]
    have hmul2 := mul_le_mul_of_nonneg_left hK_red (show (0 : ℝ) ≤ 2 + s by linarith only [hs_lo])
    have h2K : 2 * (K : ℝ) ≤
        (2 + s) * (2 * (Bc : ℝ) + (By : ℝ)) + s * (B_pos + B_neg) + 2 := by
      have hp1 : (2 + s) * (2 - s) = 2 := by linear_combination -hs
      have hp2 : (2 + s) * (s - 1) = s := by linear_combination hs
      linear_combination hmul2 - (K : ℝ) * hp1 + (B_pos + B_neg) * hp2 + hp1
    linarith only [hw_le_2K, h2K]
  · have hJ0 : J.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hJne)
    rw [hJ0, Nat.cast_zero, add_zero] at hK_bcby
    nlinarith only [hw_le_2K, hK_bcby, hBc0, hBy0, hBp, hBn, hs_lo]

/-- Extending `R`-step hole bounds `Bc, By` to an arbitrary cutoff `n` (including `L`-steps)
loses at most `+1` by passing to the most recent `R`-step `< n`. -/
private lemma holes_extend_all (r : ℕ → ℕ) (n : ℕ) (C : ℕ)
    (h1 : ∀ n' p' : ℕ, r n' < n' → 0 < p' →
      (∀ c, 0 < c → c < p' → ∃ i < n', r i < i ∧ i - r i = c) →
      (¬ ∃ i < n', r i < i ∧ i - r i = p') →
      48 * ((range n').filter (fun i => r i < i ∧ p' ≤ i - r i)).card ≤ C + Nat.log 4 n')
    (h2 : ∀ n' m' : ℕ, r n' < n' →
      (∀ y < m', ∃ i < n', 2 * r i - i = y) →
      (¬ ∃ i < n', 2 * r i - i = m') →
      24 * ((range n').filter (fun i => r i < i ∧ m' ≤ 2 * r i - i)).card ≤ C + Nat.log 4 n') :
    let m := Nat.find (exists_unused_y r n)
    let p := Nat.find (exists_unused_c r n)
    48 * ((range n).filter (fun i => r i < i ∧ p ≤ i - r i)).card ≤ C + Nat.log 4 n + 48 ∧
    24 * ((range n).filter (fun i => r i < i ∧ m ≤ 2 * r i - i)).card ≤ C + Nat.log 4 n + 24 := by
  intro m p
  let Rset := (range n).filter (fun i => r i < i)
  by_cases hRne : Rset.Nonempty
  · let n' := Rset.max' hRne
    have hn'_mem : n' ∈ Rset := max'_mem Rset hRne
    have hn'_lt : n' < n := mem_range.mp (mem_filter.mp hn'_mem).1
    have hn'_R : r n' < n' := (mem_filter.mp hn'_mem).2
    let m' := Nat.find (exists_unused_y r n')
    let p' := Nat.find (exists_unused_c r n')
    have hm'_unused : ¬ ∃ i < n', 2 * r i - i = m' := Nat.find_spec (exists_unused_y r n')
    have hm'_min : ∀ y < m', ∃ i < n', 2 * r i - i = y := by
      intro y hy; by_contra hno; exact Nat.find_min (exists_unused_y r n') hy hno
    have hp'_spec := Nat.find_spec (exists_unused_c r n')
    have hp'_pos : 0 < p' := hp'_spec.1
    have hp'_unused : ¬ ∃ i < n', r i < i ∧ i - r i = p' := hp'_spec.2
    have hp'_min : ∀ c, 0 < c → c < p' → ∃ i < n', r i < i ∧ i - r i = c := by
      intro c hc1 hc2; by_contra hno; exact Nat.find_min (exists_unused_c r n') hc2 ⟨hc1, hno⟩
    have hm'_le : m' ≤ m := by
      by_contra! hlt
      obtain ⟨i, hi, heq⟩ := hm'_min m hlt
      exact Nat.find_spec (exists_unused_y r n) ⟨i, lt_trans hi hn'_lt, heq⟩
    have hp'_le : p' ≤ p := by
      by_contra! hlt
      have hp_pos := (Nat.find_spec (exists_unused_c r n)).1
      obtain ⟨i, hi, hlti, heq⟩ := hp'_min p hp_pos hlt
      exact (Nat.find_spec (exists_unused_c r n)).2 ⟨i, lt_trans hi hn'_lt, hlti, heq⟩
    have hBc_le : ((range n).filter (fun i => r i < i ∧ p ≤ i - r i)).card ≤
        ((range n').filter (fun i => r i < i ∧ p' ≤ i - r i)).card + 1 := by
      have hsub : (range n).filter (fun i => r i < i ∧ p ≤ i - r i) ⊆
          insert n' ((range n').filter (fun i => r i < i ∧ p' ≤ i - r i)) := by
        intro i hi
        obtain ⟨hin, hri, hpi⟩ := mem_filter.mp hi
        have hi_le : i ≤ n' := le_max' Rset i (mem_filter.mpr ⟨hin, hri⟩)
        rw [mem_insert]
        by_cases heq : i = n'
        · exact Or.inl heq
        · exact Or.inr (mem_filter.mpr ⟨mem_range.mpr (by omega), hri, by omega⟩)
      exact (card_le_card hsub).trans (card_insert_le _ _)
    have hBy_le : ((range n).filter (fun i => r i < i ∧ m ≤ 2 * r i - i)).card ≤
        ((range n').filter (fun i => r i < i ∧ m' ≤ 2 * r i - i)).card + 1 := by
      have hsub : (range n).filter (fun i => r i < i ∧ m ≤ 2 * r i - i) ⊆
          insert n' ((range n').filter (fun i => r i < i ∧ m' ≤ 2 * r i - i)) := by
        intro i hi
        obtain ⟨hin, hri, hmi⟩ := mem_filter.mp hi
        have hi_le : i ≤ n' := le_max' Rset i (mem_filter.mpr ⟨hin, hri⟩)
        rw [mem_insert]
        by_cases heq : i = n'
        · exact Or.inl heq
        · exact Or.inr (mem_filter.mpr ⟨mem_range.mpr (by omega), hri, by omega⟩)
      exact (card_le_card hsub).trans (card_insert_le _ _)
    have hlog : Nat.log 4 n' ≤ Nat.log 4 n := Nat.log_mono_right hn'_lt.le
    have hb1 := h1 n' p' hn'_R hp'_pos hp'_min hp'_unused
    have hb2 := h2 n' m' hn'_R hm'_min hm'_unused
    omega
  · have hR0 : Rset = ∅ := not_nonempty_iff_eq_empty.mp hRne
    have hBc0 : ((range n).filter (fun i => r i < i ∧ p ≤ i - r i)).card = 0 := by
      have hsub : (range n).filter (fun i => r i < i ∧ p ≤ i - r i) ⊆ Rset := fun i hi => by
        obtain ⟨h1', h2', _⟩ := mem_filter.mp hi; exact mem_filter.mpr ⟨h1', h2'⟩
      have := card_le_card hsub
      rw [hR0, card_empty] at this; omega
    have hBy0 : ((range n).filter (fun i => r i < i ∧ m ≤ 2 * r i - i)).card = 0 := by
      have hsub : (range n).filter (fun i => r i < i ∧ m ≤ 2 * r i - i) ⊆ Rset := fun i hi => by
        obtain ⟨h1', h2', _⟩ := mem_filter.mp hi; exact mem_filter.mpr ⟨h1', h2'⟩
      have := card_le_card hsub
      rw [hR0, card_empty] at this; omega
    omega

/-- Hypothesis 1 (Pure positive-column hole bound on `R`-steps; no `m`, `y`, `w`, or `√2`):
At every positive-column input `r n < n`, if `p ≥ 1` is the smallest unused positive column
among inputs `< n`, then `48 * Bc ≤ C + Nat.log 4 n`. -/
def H1 : Prop := ∀ r : ℕ → ℕ, (∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = 0) →
  ∃ C : ℕ, ∀ n p : ℕ, r n < n → 0 < p →
    (∀ c, 0 < c → c < p → ∃ i < n, r i < i ∧ i - r i = c) →
    (¬ ∃ i < n, r i < i ∧ i - r i = p) →
    48 * ((range n).filter (fun i => r i < i ∧ p ≤ i - r i)).card ≤
      C + Nat.log 4 n

/-- Hypothesis 2 (Pure right-ray hole bound on `R`-steps; no `p`, `w`, or `√2`):
At every positive-column input `r n < n`, if `m` is the smallest unused right-ray `2*r i - i`
among inputs `< n`, then `24 * By ≤ C + Nat.log 4 n`. -/
def H2 : Prop := ∀ r : ℕ → ℕ, (∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = 0) →
  ∃ C : ℕ, ∀ n m : ℕ, r n < n →
    (∀ y < m, ∃ i < n, 2 * r i - i = y) →
    (¬ ∃ i < n, 2 * r i - i = m) →
    24 * ((range n).filter (fun i => r i < i ∧ m ≤ 2 * r i - i)).card ≤
      C + Nat.log 4 n

/-- Decoupled two-envelope contraction driven solely by the `R`-step hole bounds `H1` and `H2`:
`B_neg(t) = (1/16) * (C + log₄ t) + 4` closes independently on `R`-steps (`3 - 2√2`), and
`B_pos(t) = (1/2) * (C + log₄ t) + 44` closes on `L`-steps (`5 - 3√2`) via `window_from_holes`. -/
theorem count_two_envelope (r : ℕ → ℕ) (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = 0)
    (C : ℕ)
    (h1 : ∀ n p : ℕ, r n < n → 0 < p →
      (∀ c, 0 < c → c < p → ∃ i < n, r i < i ∧ i - r i = c) →
      (¬ ∃ i < n, r i < i ∧ i - r i = p) →
      48 * ((range n).filter (fun i => r i < i ∧ p ≤ i - r i)).card ≤ C + Nat.log 4 n)
    (h2 : ∀ n m : ℕ, r n < n →
      (∀ y < m, ∃ i < n, 2 * r i - i = y) →
      (¬ ∃ i < n, 2 * r i - i = m) →
      24 * ((range n).filter (fun i => r i < i ∧ m ≤ 2 * r i - i)).card ≤ C + Nat.log 4 n)
    (t : ℕ) :
    let L (n : ℕ) := ((range n).filter (fun i => i ≤ r i)).card
    let M (n : ℕ) : ℝ := (C : ℝ) + (Nat.log 4 n : ℝ)
    let Bneg (n : ℕ) : ℝ := (1 / 16 : ℝ) * M n + 4
    let Bpos (n : ℕ) : ℝ := (1 / 2 : ℝ) * M n + 44
    (-Bneg t ≤ Real.sqrt 2 * (L t : ℝ) - (t : ℝ)) ∧
      (Real.sqrt 2 * (L t : ℝ) - (t : ℝ) ≤ Bpos t) := by
  intro L M Bneg Bpos
  obtain ⟨u, hu, he⟩ := nonpositive_Q r hr
  obtain ⟨_, hLu⟩ := zero_lists r hr u hu he
  let s := Real.sqrt 2
  have hs : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_lo : (141 : ℝ) / 100 < s := sqrt2_tight.1
  have hs_hi : s < 142 / 100 := sqrt2_tight.2
  have hs_pos : (0 : ℝ) < s := by linarith only [hs_lo]
  have hM_nn (n : ℕ) : (0 : ℝ) ≤ M n := by dsimp [M]; positivity
  have hM_mono {a b : ℕ} (h : a ≤ b) : M a ≤ M b := by
    have : (Nat.log 4 a : ℝ) ≤ (Nat.log 4 b : ℝ) := by exact_mod_cast Nat.log_mono_right h
    dsimp [M]; linarith only [this]
  have hBn_mono {a b : ℕ} (h : a ≤ b) : Bneg a ≤ Bneg b := by
    have := hM_mono h; dsimp [Bneg]; linarith only [this]
  have hBp_mono {a b : ℕ} (h : a ≤ b) : Bpos a ≤ Bpos b := by
    have := hM_mono h; dsimp [Bpos]; linarith only [this]
  have hBn_nn (n : ℕ) : (0 : ℝ) ≤ Bneg n := by have := hM_nn n; dsimp [Bneg]; linarith only [this]
  have hBp_nn (n : ℕ) : (0 : ℝ) ≤ Bpos n := by have := hM_nn n; dsimp [Bpos]; linarith only [this]
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rcases t with _ | n
    · simp only [L, range_zero, filter_empty, card_empty, Nat.cast_zero, mul_zero, sub_self]
      exact ⟨by linarith only [hBn_nn 0], hBp_nn 0⟩
    have ih_n := ih n (Nat.lt_succ_self n)
    have hBn_step : Bneg n ≤ Bneg (n + 1) := hBn_mono (Nat.le_succ n)
    have hBp_step : Bpos n ≤ Bpos (n + 1) := hBp_mono (Nat.le_succ n)
    have hL_step : L (n + 1) = L n + if n ≤ r n then 1 else 0 := by
      dsimp [L]; rw [range_add_one, filter_insert]
      split_ifs <;> simp [card_insert_of_notMem]
    let m := Nat.find (exists_unused_y r n)
    let p := Nat.find (exists_unused_c r n)
    have hm_unused : ¬ ∃ i < n, 2 * r i - i = m := Nat.find_spec (exists_unused_y r n)
    have hm_min : ∀ y < m, ∃ i < n, 2 * r i - i = y := by
      intro y hy; by_contra hno; exact Nat.find_min (exists_unused_y r n) hy hno
    have hp_spec := Nat.find_spec (exists_unused_c r n)
    have hp_pos : 0 < p := hp_spec.1
    have hp_unused : ¬ ∃ i < n, r i < i ∧ i - r i = p := hp_spec.2
    have hp_min : ∀ c, 0 < c → c < p → ∃ i < n, r i < i ∧ i - r i = c := by
      intro c hc1 hc2; by_contra hno; exact Nat.find_min (exists_unused_c r n) hc2 ⟨hc1, hno⟩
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
      have hzr : (((range n).filter (fun i => r i < i)).card : ℝ) + 1 = (p : ℝ) + (Bc : ℝ) := by
        exact_mod_cast hR1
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
    rcases le_or_gt n (r n) with hLside | hRside
    · -- L-step at n: L(n+1) = L(n) + 1
      have hLn1 : (L (n + 1) : ℝ) = (L n : ℝ) + 1 := by
        rw [hL_step, if_pos hLside]; push_cast; rfl
      have hfn1 : s * (L (n + 1) : ℝ) - ((n + 1 : ℕ) : ℝ) =
          (s * (L n : ℝ) - (n : ℝ)) + (s - 1) := by
        rw [hLn1]; push_cast; ring
      constructor
      · linarith only [ih_n.1, hBn_step, hfn1, hs_lo]
      · by_cases hn0 : n = 0
        · subst hn0
          have hL0 : L 0 = 0 := by simp [L]
          have hL0r : (L 0 : ℝ) = 0 := by exact_mod_cast hL0
          change s * (L 1 : ℝ) - ((1 : ℕ) : ℝ) ≤ Bpos 1
          rw [hfn1, hL0r]; dsimp [Bpos]
          have := hM_nn 1
          linarith only [hs_hi, this]
        · -- For n ≥ 1, m ≥ 1 (since r 0 = 0 uses right-ray 0), hence j' ≥ 1
          have hr0 : r 0 = 0 := by
            have h0a : a 0 = 0 := by
              have h0 := (hr 0).1
              have h0v : a (0 * 0 + 0) = 0 := by
                have := actual_left_rays 0 0
                -- `r 0 = 0` directly from `a 0 = 0` via `previous_blocks` or `Nat.zero_le`
                by_contra hne
                have hpos : 0 < a 0 := Nat.pos_of_ne_zero (by simpa using hne)
                obtain ⟨i, hi, _, _⟩ := previous_blocks hpos
                omega
              simpa using h0v
            exact actual_left_injective (hr 0).1 (by omega : 0 ≤ 2 * 0) (by simpa [h0a] using (hr 0).2)
          have hm_pos : 1 ≤ m := by
            by_contra hm0
            have h0 : m = 0 := by omega
            exact hm_unused ⟨0, by omega, by rw [hr0, h0]⟩
          have hu0 : u 0 = 0 := by
            have := (zero_lists r hr u hu he).1 0 (Nat.zero_le _)
            obtain ⟨k, hk⟩ := this
            have := hu.monotone (Nat.zero_le k)
            omega
          have hj_pos : 1 ≤ j' := by
            by_contra hj0
            have h0 : j' = 0 := by omega
            rw [h0, hu0] at habove
            omega
          obtain ⟨k, hk_succ⟩ : ∃ k, j' = k + 1 := ⟨j' - 1, by omega⟩
          have huk_lt : u k < n := by
            have := hbelow k (by omega); omega
          have hih_hi := (ih (u k) (by omega)).2
          rw [show L (u k) = k from hLu k] at hih_hi
          change s * (k : ℝ) - (u k : ℝ) ≤ Bpos (u k) at hih_hi
          have huk_lo : s * (k : ℝ) - Bpos n ≤ (u k : ℝ) := by
            linarith only [hih_hi, hBp_mono huk_lt.le]
          have hmk : (u k : ℝ) + 2 * (k : ℝ) ≤ (m : ℝ) := by
            exact_mod_cast (hbelow k (by omega)).le
          have hstep1 : (s + 2) * (k : ℝ) ≤ (m : ℝ) + Bpos n := by linarith only [huk_lo, hmk]
          have hk_eq : (k : ℝ) = 3 * (L n : ℝ) - 2 * (n : ℝ) - w + 2 * (Bc : ℝ) + (By : ℝ) - 3 := by
            have : (j' : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hk_succ
            linarith only [hj_eq, this]
          have hcomb : (3 + 2 * s) * (s * (L n : ℝ) - (n : ℝ)) ≤
              Bpos n + (s + 1) * (w - 2 * (Bc : ℝ) + 2) - (s + 2) * (By : ℝ) + (s + 2) := by
            rw [hk_eq, hm_eq] at hstep1
            linear_combination hstep1 + (2 * (L n : ℝ)) * hs
          have hmul := mul_le_mul_of_nonneg_left hcomb
            (show (0 : ℝ) ≤ 3 - 2 * s by linarith only [hs_hi])
          have hfn_hi : s * (L n : ℝ) - (n : ℝ) ≤
              (3 - 2 * s) * Bpos n + (s - 1) * (w - 2 * (Bc : ℝ)) - (2 - s) * (By : ℝ) + s := by
            have h1' : (3 - 2 * s) * (3 + 2 * s) = 1 := by linear_combination -4 * hs
            have h2' : (3 - 2 * s) * (s + 1) = s - 1 := by linear_combination -2 * hs
            have h3' : (3 - 2 * s) * (s + 2) = 2 - s := by linear_combination -2 * hs
            have h4' : (3 - 2 * s) * (3 * s + 4) = s := by linear_combination -6 * hs
            linear_combination hmul - (s * (L n : ℝ) - (n : ℝ)) * h1' +
              (w - 2 * (Bc : ℝ)) * h2' - (By : ℝ) * h3' + h4'
          -- Apply unconditional greedy row-blocking bound `window_from_holes`
          have hB_u : ∀ j : ℕ, u j < n →
              -Bneg n ≤ Real.sqrt 2 * (j : ℝ) - (u j : ℝ) ∧
                Real.sqrt 2 * (j : ℝ) - (u j : ℝ) ≤ Bpos n := by
            intro j huj
            have hih_j := ih (u j) (by omega)
            rw [show L (u j) = j from hLu j] at hih_j
            exact ⟨by linarith only [hih_j.1, hBn_mono huj.le],
              by linarith only [hih_j.2, hBp_mono huj.le]⟩
          have hw_bd := window_from_holes r hr u hu he n m p hp_pos hm_unused
            (Bpos n) (Bneg n) (hBp_nn n) (hBn_nn n) hB_u
          change w ≤ (2 + s) * (2 * (Bc : ℝ) + (By : ℝ)) + s * (Bpos n + Bneg n) + 2 at hw_bd
          have hw_mul := mul_le_mul_of_nonneg_left hw_bd (show (0 : ℝ) ≤ s - 1 by linarith only [hs_lo])
          have hfn_comb : s * (L n : ℝ) - (n : ℝ) ≤
              (5 - 3 * s) * Bpos n + (2 - s) * Bneg n +
                2 * (Bc : ℝ) + 2 * (s - 1) * (By : ℝ) + (3 * s - 2) := by
            have hp1 : (s - 1) * (2 + s) = s := by linear_combination hs
            have hp2 : (s - 1) * s = 2 - s := by linear_combination hs
            linear_combination hfn_hi + hw_mul +
              (2 * (Bc : ℝ) + (By : ℝ)) * hp1 + (Bpos n + Bneg n) * hp2
          -- Extend R-step bounds on Bc, By to L-step n (at most +1)
          have hExt := holes_extend_all r n C h1 h2
          have hBc_r : 48 * (Bc : ℝ) ≤ M n + 48 := by
            have : (48 : ℝ) * (Bc : ℝ) ≤ (C : ℝ) + (Nat.log 4 n : ℝ) + 48 := by exact_mod_cast hExt.1
            dsimp [M]; linarith only [this]
          have hBy_r : 24 * (By : ℝ) ≤ M n + 24 := by
            have : (24 : ℝ) * (By : ℝ) ≤ (C : ℝ) + (Nat.log 4 n : ℝ) + 24 := by exact_mod_cast hExt.2
            dsimp [M]; linarith only [this]
          have hMn_le : M n ≤ M (n + 1) := hM_mono (Nat.le_succ n)
          have hMn_nn : (0 : ℝ) ≤ M n := hM_nn n
          have hBc0 : (0 : ℝ) ≤ (Bc : ℝ) := Nat.cast_nonneg _
          have hBy0 : (0 : ℝ) ≤ (By : ℝ) := Nat.cast_nonneg _
          change s * (L (n + 1) : ℝ) - ((n + 1 : ℕ) : ℝ) ≤ Bpos (n + 1)
          rw [hfn1]; dsimp [Bpos, Bneg] at hfn_comb ⊢
          nlinarith only [hfn_comb, hBc_r, hBy_r, hMn_le, hMn_nn, hBc0, hBy0, hs_lo, hs_hi]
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
        have hBc_r : 48 * (Bc : ℝ) ≤ M n := by
          have := h1 n p hRside hp_pos hp_min hp_unused
          have hr' : (48 : ℝ) * (Bc : ℝ) ≤ (C : ℝ) + (Nat.log 4 n : ℝ) := by exact_mod_cast this
          dsimp [M]; linarith only [hr']
        have hBy_r : 24 * (By : ℝ) ≤ M n := by
          have := h2 n m hRside hm_min hm_unused
          have hr' : (24 : ℝ) * (By : ℝ) ≤ (C : ℝ) + (Nat.log 4 n : ℝ) := by exact_mod_cast this
          dsimp [M]; linarith only [hr']
        have hBc0 : (0 : ℝ) ≤ (Bc : ℝ) := Nat.cast_nonneg _
        have hBy0 : (0 : ℝ) ≤ (By : ℝ) := Nat.cast_nonneg _
        have hMn_le : M n ≤ M (n + 1) := hM_mono (Nat.le_succ n)
        have hMn_nn : (0 : ℝ) ≤ M n := hM_nn n
        by_cases huj : u j' < n
        · have hih_lo := (ih (u j') (by omega)).1
          rw [show L (u j') = j' from hLu j'] at hih_lo
          change -Bneg (u j') ≤ s * (j' : ℝ) - (u j' : ℝ) at hih_lo
          have huj_hi : (u j' : ℝ) ≤ s * (j' : ℝ) + Bneg n := by
            linarith only [hih_lo, hBn_mono huj.le]
          have hmj : (m : ℝ) ≤ (u j' : ℝ) + 2 * (j' : ℝ) := by exact_mod_cast habove
          have hstep1 : (m : ℝ) - Bneg n ≤ (s + 2) * (j' : ℝ) := by linarith only [huj_hi, hmj]
          have hcomb : -Bneg n + (s + 1) * (w - 2 * (Bc : ℝ) + 2) - (s + 2) * (By : ℝ) ≤
              (3 + 2 * s) * (s * (L n : ℝ) - (n : ℝ)) := by
            rw [hm_eq, hj_eq] at hstep1
            linear_combination hstep1 - (2 * (L n : ℝ)) * hs
          have hmul := mul_le_mul_of_nonneg_left
            (show -(Bneg n + 2 * (s + 1) * (Bc : ℝ) + (s + 2) * (By : ℝ)) ≤
                (3 + 2 * s) * (s * (L n : ℝ) - (n : ℝ)) by
              nlinarith only [hcomb, hw_nn, hs_pos])
            (show (0 : ℝ) ≤ 3 - 2 * s by linarith only [hs_hi])
          have hfn_lo : -(s * (L n : ℝ) - (n : ℝ)) ≤
              (3 - 2 * s) * Bneg n + 2 * (s - 1) * (Bc : ℝ) + (2 - s) * (By : ℝ) := by
            have h1' : (3 - 2 * s) * (3 + 2 * s) = 1 := by linear_combination -4 * hs
            have h2' : (3 - 2 * s) * (s + 1) = s - 1 := by linear_combination -2 * hs
            have h3' : (3 - 2 * s) * (s + 2) = 2 - s := by linear_combination -2 * hs
            linear_combination hmul + (s * (L n : ℝ) - (n : ℝ)) * h1' +
              2 * (Bc : ℝ) * h2' + (By : ℝ) * h3'
          change -Bneg (n + 1) ≤ s * (L (n + 1) : ℝ) - ((n + 1 : ℕ) : ℝ)
          rw [hfn1]; dsimp [Bneg] at hfn_lo ⊢
          nlinarith only [hfn_lo, hBc_r, hBy_r, hMn_le, hMn_nn, hBc0, hBy0, hs_lo, hs_hi]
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
          change -Bneg (n + 1) ≤ s * (L (n + 1) : ℝ) - ((n + 1 : ℕ) : ℝ)
          rw [hfn1]; dsimp [Bneg]
          nlinarith only [h2f, hw_nn, hBc_r, hBy_r, hMn_le, hMn_nn, hBc0, hBy0, hs_lo, hs_hi,
            Nat.cast_nonneg (α := ℝ) n]
      · linarith only [ih_n.2, hBp_step, hfn1]

/-- Main reduction: the decoupled, window-free hole bounds `H1` and `H2` imply LRC07's `H1`. -/
theorem main : H1 → H2 → OMA.R_oeis_a286297_R1_H2_R1_H1_R3.H1 := by
  intro h1 h2
  choose r hr using fun i => actual_left_rays i 0
  obtain ⟨C1, hc1⟩ := h1 r hr
  obtain ⟨C2, hc2⟩ := h2 r hr
  let C := max C1 C2
  have hc1' (n p : ℕ) (hR : r n < n) (hp : 0 < p)
      (hpm : ∀ c, 0 < c → c < p → ∃ i < n, r i < i ∧ i - r i = c)
      (hpu : ¬ ∃ i < n, r i < i ∧ i - r i = p) :
      48 * ((range n).filter (fun i => r i < i ∧ p ≤ i - r i)).card ≤ C + Nat.log 4 n :=
    (hc1 n p hR hp hpm hpu).trans (by have := le_max_left C1 C2; omega)
  have hc2' (n m : ℕ) (hR : r n < n)
      (hm : ∀ y < m, ∃ i < n, 2 * r i - i = y)
      (hmu : ¬ ∃ i < n, 2 * r i - i = m) :
      24 * ((range n).filter (fun i => r i < i ∧ m ≤ 2 * r i - i)).card ≤ C + Nat.log 4 n :=
    (hc2 n m hR hm hmu).trans (by have := le_max_right C1 C2; omega)
  obtain ⟨u, hu, he⟩ := nonpositive_Q r hr
  obtain ⟨_, hLu⟩ := zero_lists r hr u hu he
  let K : ℝ := (C : ℝ) / 2 + 45
  refine ⟨K, by dsimp [K]; positivity, fun j s' hv => ?_⟩
  rw [OMA.R_oeis_a286297_R1_H2_R1_H1_R3.label_cell] at hv
  have hn := actual_left_injective (hr s').1 (by omega : s' ≤ 2 * (s' + j)) ((hr s').2.trans hv.symm)
  have heq : u j = s' := projection_inj_Y r hr _ _ (Or.inl (by have := he j; omega))
  subst s'
  change Real.sqrt 2 * (j : ℝ) ≤ (u j : ℝ) + K + (1 - 1 / (2 : ℝ)) * (Nat.log 4 j : ℝ)
  by_cases hj : j = 0
  · subst hj
    simp only [Nat.cast_zero, mul_zero, Nat.log_zero_right, add_zero]
    dsimp [K]; positivity
  by_cases hbig : 4 * j ≤ u j
  · have hbr : (4 : ℝ) * j ≤ (u j : ℝ) := by exact_mod_cast hbig
    have hs_hi : Real.sqrt 2 < 3 / 2 := sqrt_bounds_Q.2
    have hKnn : (0 : ℝ) ≤ K := by dsimp [K]; positivity
    have hlnn : (0 : ℝ) ≤ (1 - 1 / (2 : ℝ)) * (Nat.log 4 j : ℝ) := by norm_num
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  push Not at hbig
  have hlog : Nat.log 4 (u j) ≤ Nat.log 4 j + 1 := by
    calc Nat.log 4 (u j) ≤ Nat.log 4 (j * 4) := Nat.log_mono_right (by omega)
      _ = Nat.log 4 j + 1 := Nat.log_mul_base (by norm_num : 1 < 4) hj
  have hlogr : (Nat.log 4 (u j) : ℝ) ≤ (Nat.log 4 j : ℝ) + 1 := by exact_mod_cast hlog
  have hcnt := (count_two_envelope r hr C hc1' hc2' (u j)).2
  dsimp only at hcnt
  rw [hLu j] at hcnt
  dsimp [K]; linarith only [hcnt, hlogr]

end OMA.R_oeis_a286297_R1_H2_R1_H1_R3_H1_R1
