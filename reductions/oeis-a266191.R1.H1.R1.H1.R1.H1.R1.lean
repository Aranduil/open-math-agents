import OMAReductions.R_oeis_a266191_R1_H1_R1_H1_R1

/-!
# A266191. Reducing the odd-value tail R1.H1.R1.H1.R1.H1 via mod-3 track excursions

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R1_H1_R1_H1_R1.H1` (merged PR #400372).
Background credit: @MonMothma1ABY (#392646), @JensFred (#138224),
and @AtTheGallows (#240814), and the step-four bound of #344571.
License: Apache 2.0.

We decompose the odd-value tail `#{x ∈ terms (11^d) | Odd x ∧ 16^d ≤ x} ≤ 5^d` along the
three parallel tracks `n ≡ 0, 1, 2 (mod 3)` using the unconditional greedy step bound
`a (n + 3) ≤ 4 * a n` (`n ≥ 2`). Because no track can jump more than a factor of `4` in a
single track step, every maximal excursion above `16^d` inside `[1, 11^d + 3]` begins at a
unique narrow-band upward crossing `i < 11^d` satisfying
`16^d ≤ 4 * a (i + 1) ∧ a (i + 1) < 16^d ∧ 16^d ≤ a (i + 4) ∧ a (i + 4) < 4 * 16^d`.

Thus the global odd-value count reduces to two independent dynamical hypotheses:
- `H1` (narrow-band crossing sparsity): on arbitrarily large scales `d`, at most `2^d` indices
  `i < 11^d` cross upward through `16^d` inside the narrow band `[16^d / 4, 4 * 16^d)`.
- `H2` (excursion return time): for all sufficiently large `d`, no mod-3 track inside
  `[1, 11^d + 3]` stays `≥ 16^d` for `2^d` consecutive track steps.

Injectively indexing every high position `n = (i + 4) + 3 * k` by its entry crossing `i`
and excursion offset `k < 2^d` yields at most `2^d * 2^d = 4^d ≤ 5^d` high terms (and hence
at most `5^d` distinct large odd values) in `terms (11^d)`. Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R1_H1_R1
open OMA.R_oeis_a266191_R1_H1_R1_H1_R1
open Classical

/-- Narrow-band upward-crossing sparsity across `16^d` on arbitrarily large scales `d`. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ d : ℕ, B ≤ d ∧
    ((Finset.range (11 ^ d)).filter (fun i =>
      16 ^ d ≤ 4 * a (i + 1) ∧ a (i + 1) < 16 ^ d ∧
      16 ^ d ≤ a (i + 4) ∧ a (i + 4) < 4 * 16 ^ d)).card ≤ 2 ^ d

/-- Bounded excursion duration above `16^d` along every mod-3 track inside `terms (11^d)`. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ d : ℕ, D ≤ d → ∀ m : ℕ, m + 3 * 2 ^ d ≤ 11 ^ d + 3 →
    ∃ t : ℕ, t < 2 ^ d ∧ a (m + 1 + 3 * t) < 16 ^ d

section Helpers

private lemma one : a 1 = 1 := rfl

private lemma a_pos {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · have : n = 1 := by omega
    subst this; rw [one]; decide
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h2
    exact positive k

private lemma a_four : a 4 = 6 := by
  have hspec := choice_spec 0
  have h2 : a 2 = 2 := two
  have h3 : a 3 = 3 := three
  have hnot6 : (6 : ℕ) ∉ terms 0 := by simp [terms]
  have hfib6 : IsFibbinary (6 * (a 2 * a 3)) := by
    rw [h2, h3]; unfold IsFibbinary; decide
  have hle6 : a 4 ≤ 6 := (winner (i := 0) (k := 6) (by decide) hnot6 hfib6).2
  have hpos : 0 < a 4 := hspec.1
  have hnot : a 4 ∉ terms 0 := hspec.2.1
  have hfib : IsFibbinary (a 4 * a 3 * a 2) := hspec.2.2
  rw [h2, h3] at hfib
  have hcases : a 4 = 1 ∨ a 4 = 2 ∨ a 4 = 3 ∨ a 4 = 4 ∨ a 4 = 5 ∨ a 4 = 6 := by omega
  rcases hcases with h | h | h | h | h | h
  · exact (hnot (by rw [h]; simp [terms])).elim
  · exact (hnot (by rw [h]; simp [terms])).elim
  · exact (hnot (by rw [h]; simp [terms])).elim
  · rw [h] at hfib; unfold IsFibbinary at hfib
    exact ((by decide : ¬ (4 * 3 * 2 &&& ((4 * 3 * 2) >>> 1) = 0)) hfib).elim
  · rw [h] at hfib; unfold IsFibbinary at hfib
    exact ((by decide : ¬ (5 * 3 * 2 &&& ((5 * 3 * 2) >>> 1) = 0)) hfib).elim
  · exact h

private lemma triple_fib {n : ℕ} (hn : 2 ≤ n) :
    IsFibbinary (a n * (a (n + 1) * a (n + 2))) := by
  have hspec := choice_spec (n - 2)
  have hfib := hspec.2.2
  rw [show n - 2 + 4 = n + 2 by omega, show n - 2 + 2 = n by omega,
    show n - 2 + 3 = n + 1 by omega] at hfib
  rwa [show a n * (a (n + 1) * a (n + 2)) = a (n + 2) * a (n + 1) * a n by ring]

private lemma pow_two_mul_a_not_mem_prev {n e : ℕ} (hn : 2 ≤ n) (he : 1 ≤ e) :
    2 ^ e * a n ∉ terms (n - 3) := by
  by_cases hn4 : n < 4
  · rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl
    · rw [show 2 - 3 = 0 by decide, two]
      have h2e : 2 ≤ 2 ^ e := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) he
        simpa using this
      simp only [terms, List.mem_cons, List.not_mem_nil, or_false]
      omega
    · rw [show 3 - 3 = 0 by decide, three]
      have h2e : 2 ≤ 2 ^ e := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) he
        simpa using this
      simp only [terms, List.mem_cons, List.not_mem_nil, or_false]
      omega
  · have hstep : terms (n - 3) = terms (n - 4) ++ [a n] := by
      rw [show n - 3 = (n - 4) + 1 by omega, terms, ← a_next, show n - 4 + 4 = n by omega]
    rw [hstep, List.mem_append, List.mem_singleton]
    rintro (hmem | heq)
    · have hcore := core_mem (n - 4) (a n) e (a_pos (by omega)) hmem
      have hsp := (choice_spec (n - 4)).2.1
      rw [show n - 4 + 4 = n by omega] at hsp
      exact hsp hcore
    · have h2e : 2 ≤ 2 ^ e := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) he
        simpa using this
      have hpos : 0 < a n := a_pos (by omega)
      nlinarith

/-- Unconditional greedy step bound: `a (n + 3) ≤ 4 * a n` for every `n ≥ 2`. -/
theorem sharp_step_bound_four {n : ℕ} (hn : 2 ≤ n) : a (n + 3) ≤ 4 * a n := by
  have hfib : IsFibbinary (a n * (a (n + 1) * a (n + 2))) := triple_fib hn
  have hfib2 : IsFibbinary ((2 * a n) * (a (n + 1) * a (n + 2))) := by
    rw [show 2 * a n * (a (n + 1) * a (n + 2)) = 2 * (a n * (a (n + 1) * a (n + 2))) by ring]
    exact (fib_double _).mpr hfib
  have hfib4 : IsFibbinary ((4 * a n) * (a (n + 1) * a (n + 2))) := by
    rw [show 4 * a n * (a (n + 1) * a (n + 2)) = (a n * (a (n + 1) * a (n + 2))) * 2 ^ 2 by ring]
    exact (fib_scale _ 2).mpr hfib
  by_cases h2mem : 2 * a n ∈ terms (n - 1)
  · have h4not : 4 * a n ∉ terms (n - 1) := by
      intro h4mem
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp h4mem
      have hlen : i < n - 1 + 3 := by rwa [len] at hi
      have hai : a (i + 1) = 4 * a n := (at_index hi).trans hget
      have h2_before : 2 * a n ∉ terms (n - 3) := by
        simpa only [pow_one] using pow_two_mul_a_not_mem_prev hn (e := 1) (by decide)
      have h4_before : 4 * a n ∉ terms (n - 3) := by
        simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using
          pow_two_mul_a_not_mem_prev hn (e := 2) (by decide)
      obtain ⟨j, hj, hget2⟩ := List.mem_iff_getElem.mp h2mem
      have hlen2 : j < n - 1 + 3 := by rwa [len] at hj
      have haj : a (j + 1) = 2 * a n := (at_index hj).trans hget2
      have hi_ge : n ≤ i := by
        by_contra! hlt
        have hm : a (i + 1) ∈ terms (n - 3) := mem_index (n := n - 3) (i := i) (by omega)
        exact h4_before (hai ▸ hm)
      have hj_ge : n ≤ j := by
        by_contra! hlt
        have hm : a (j + 1) ∈ terms (n - 3) := mem_index (n := n - 3) (i := j) (by omega)
        exact h2_before (haj ▸ hm)
      have hij_ne : i ≠ j := by
        intro heq
        subst heq
        have hp : 0 < a n := a_pos (by omega)
        omega
      have hpair : (i = n ∧ j = n + 1) ∨ (i = n + 1 ∧ j = n) := by omega
      have hmod_n : (a n).divMaxPow 2 % 4 = (a (i + 1)).divMaxPow 2 % 4 := by
        rw [hai, show 4 * a n = 2 ^ 2 * a n by ring]
        have hpos : 0 < a n := a_pos (by omega)
        have hm1 : (2 ^ 2 * a n).divMaxPow 2 = (a n).divMaxPow 2 := by
          rw [core_mul (by positivity) hpos]
          have h22 : (2 ^ 2 : ℕ).divMaxPow 2 = 1 :=
            core_unique (x := 2 ^ 2) (u := 1) (e := 2) (by ring) (by decide)
          rw [h22, one_mul]
        rw [hm1]
      have hmod_n2 : (a n).divMaxPow 2 % 4 = (a (j + 1)).divMaxPow 2 % 4 := by
        rw [haj, show 2 * a n = 2 ^ 1 * a n by ring]
        have hpos : 0 < a n := a_pos (by omega)
        have hm1 : (2 ^ 1 * a n).divMaxPow 2 = (a n).divMaxPow 2 := by
          rw [core_mul (by positivity) hpos]
          have h21 : (2 ^ 1 : ℕ).divMaxPow 2 = 1 :=
            core_unique (x := 2 ^ 1) (u := 1) (e := 1) (by ring) (by decide)
          rw [h21, one_mul]
        rw [hm1]
      have hp0 := (pattern (n - 2)).1
      have hp1 := (pattern (n - 1)).1
      have hp2 := (pattern n).1
      rw [show n - 2 + 2 = n by omega] at hp0
      rw [show n - 1 + 2 = n + 1 by omega] at hp1
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hp0, hp1] at hmod_n
        rw [hp0, hp2] at hmod_n2
        split_ifs at hmod_n hmod_n2 <;> omega
      · rw [hp0, hp2] at hmod_n
        rw [hp0, hp1] at hmod_n2
        split_ifs at hmod_n hmod_n2 <;> omega
    have hw := (winner (i := n - 1) (k := 4 * a n) (by have := a_pos (by omega : 1 ≤ n); omega)
      h4not (by rwa [show n - 1 + 2 = n + 1 by omega, show n - 1 + 3 = n + 2 by omega])).2
    rwa [show n - 1 + 4 = n + 3 by omega] at hw
  · have hw := (winner (i := n - 1) (k := 2 * a n) (by have := a_pos (by omega : 1 ≤ n); omega)
      h2mem (by rwa [show n - 1 + 2 = n + 1 by omega, show n - 1 + 3 = n + 2 by omega])).2
    rw [show n - 1 + 4 = n + 3 by omega] at hw
    omega

/-- Backward excursion decomposition along a mod-3 track: every index `j < 11^d + 3` with
`16^d ≤ a (j + 1)` (for `d ≥ 1`) decomposes uniquely as `j = (i + 3) + 3 * k` where
`i < 11^d` is an upward crossing (`a (i + 1) < 16^d ≤ a (i + 4)`) and every step along
the track from `i + 4` to `j + 1` stays `≥ 16^d`. -/
private lemma excursion_entry {d : ℕ} (hd : 1 ≤ d) :
    ∀ j : ℕ, 16 ^ d ≤ a (j + 1) →
      ∃ i k : ℕ, j = i + 3 + 3 * k ∧
        a (i + 1) < 16 ^ d ∧ 16 ^ d ≤ a (i + 4) ∧
        ∀ t ≤ k, 16 ^ d ≤ a (i + 4 + 3 * t) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hge
    have h16 : 16 ≤ 16 ^ d := by
      have : 16 ^ 1 ≤ 16 ^ d := Nat.pow_le_pow_right (by decide) hd
      simpa using this
    have hj3 : 3 ≤ j := by
      by_contra! hlt
      have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · rw [one] at hge; omega
      · rw [two] at hge; omega
      · rw [three] at hge; omega
    by_cases hprev : a (j - 2) < 16 ^ d
    · refine ⟨j - 3, 0, by omega, ?_, ?_, ?_⟩
      · rwa [show j - 3 + 1 = j - 2 by omega]
      · rwa [show j - 3 + 4 = j + 1 by omega]
      · intro t ht
        have ht0 : t = 0 := by omega
        subst ht0
        rwa [show j - 3 + 4 + 3 * 0 = j + 1 by omega]
    · push Not at hprev
      obtain ⟨i, k, heq, hlt, hge4, hall⟩ := ih (j - 3) (by omega)
        (by rwa [show j - 3 + 1 = j - 2 by omega])
      refine ⟨i, k + 1, by omega, hlt, hge4, ?_⟩
      intro t ht
      rcases Nat.eq_or_lt_of_le ht with rfl | hlt_t
      · rwa [show i + 4 + 3 * (k + 1) = j + 1 by omega]
      · exact hall t (by omega)

end Helpers

/-- `H1` and `H2` imply `OMA.R_oeis_a266191_R1_H1_R1_H1_R1.H1`. -/
theorem main : H1 → H2 → OMA.R_oeis_a266191_R1_H1_R1_H1_R1.H1 := by
  rintro h₁ ⟨D, hD⟩ B
  obtain ⟨d, hd, hcross⟩ := h₁ (max (max B D) 1)
  have hdB : B ≤ d := le_trans (le_trans (le_max_left B D) (le_max_left _ _)) hd
  have hdD : D ≤ d := le_trans (le_trans (le_max_right B D) (le_max_left _ _)) hd
  have hd1 : 1 ≤ d := le_trans (le_max_right _ _) hd
  let C := (Finset.range (11 ^ d)).filter (fun i =>
    16 ^ d ≤ 4 * a (i + 1) ∧ a (i + 1) < 16 ^ d ∧
    16 ^ d ≤ a (i + 4) ∧ a (i + 4) < 4 * 16 ^ d)
  let HighPos := (Finset.range (11 ^ d + 3)).filter (fun j => 16 ^ d ≤ a (j + 1))
  let OddBig := (terms (11 ^ d)).toFinset.filter (fun x => Odd x ∧ 16 ^ d ≤ x)
  have h16 : 16 ≤ 16 ^ d := by
    have : 16 ^ 1 ≤ 16 ^ d := Nat.pow_le_pow_right (by decide) hd1
    simpa using this
  -- Every high position maps injectively into `C ×ˢ Finset.range (2^d)`.
  have hpos_decomp : ∀ j ∈ HighPos,
      ∃ p ∈ C ×ˢ Finset.range (2 ^ d), j = p.1 + 3 + 3 * p.2 := by
    intro j hj
    obtain ⟨hj_rng, hj_ge⟩ := Finset.mem_filter.mp hj
    have hj_lt : j < 11 ^ d + 3 := Finset.mem_range.mp hj_rng
    obtain ⟨i, k, heq, hilt, hige, hall⟩ := excursion_entry hd1 j hj_ge
    have hi_lt : i < 11 ^ d := by omega
    have hi_pos : 1 ≤ i := by
      by_contra! hi0
      have hi0' : i = 0 := by omega
      subst hi0'
      rw [a_four] at hige
      omega
    have hstep4 : a (i + 4) ≤ 4 * a (i + 1) := by
      have h := sharp_step_bound_four (n := i + 1) (by omega)
      rwa [show i + 1 + 3 = i + 4 by omega] at h
    have hi_mem : i ∈ C := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt, ?_, hilt, hige, ?_⟩
      · omega
      · omega
    have hk_lt : k < 2 ^ d := by
      by_contra! hk_ge
      have hbound : (i + 3) + 3 * 2 ^ d ≤ 11 ^ d + 3 := by omega
      obtain ⟨t, ht_lt, ht_small⟩ := hD d hdD (i + 3) hbound
      have ht_ge := hall t (by omega)
      rw [show i + 3 + 1 + 3 * t = i + 4 + 3 * t by omega] at ht_small
      omega
    exact ⟨(i, k), Finset.mem_product.mpr ⟨hi_mem, Finset.mem_range.mpr hk_lt⟩, heq⟩
  have hcard_pos : HighPos.card ≤ (C ×ˢ Finset.range (2 ^ d)).card := by
    have hsub : HighPos ⊆ (C ×ˢ Finset.range (2 ^ d)).image (fun p => p.1 + 3 + 3 * p.2) := by
      intro j hj
      obtain ⟨p, hp, rfl⟩ := hpos_decomp j hj
      exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  -- Every large odd value in `terms (11^d)` is the image of some index in `HighPos`.
  have hsub_odd : OddBig ⊆ HighPos.image (fun j => a (j + 1)) := by
    intro x hx
    obtain ⟨hx_mem, _, hx_ge⟩ := Finset.mem_filter.mp hx
    rw [List.mem_toFinset] at hx_mem
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hx_mem
    have hj_lt : j < 11 ^ d + 3 := by rwa [len] at hj
    have haj : a (j + 1) = x := (at_index hj).trans hget
    exact Finset.mem_image.mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, haj ▸ hx_ge⟩, haj⟩
  have h45 : 4 ^ d ≤ 5 ^ d := Nat.pow_le_pow_left (by decide) d
  have hcard_odd : OddBig.card ≤ 5 ^ d := by
    calc OddBig.card
        ≤ (HighPos.image (fun j => a (j + 1))).card := Finset.card_le_card hsub_odd
      _ ≤ HighPos.card := Finset.card_image_le
      _ ≤ (C ×ˢ Finset.range (2 ^ d)).card := hcard_pos
      _ = C.card * 2 ^ d := by rw [Finset.card_product, Finset.card_range]
      _ ≤ 2 ^ d * 2 ^ d := Nat.mul_le_mul_right _ hcross
      _ = 4 ^ d := by rw [show (4 : ℕ) = 2 * 2 by decide, Nat.mul_pow]
      _ ≤ 5 ^ d := h45
  exact ⟨d, hdB, hcard_odd⟩

end OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H1_R1
