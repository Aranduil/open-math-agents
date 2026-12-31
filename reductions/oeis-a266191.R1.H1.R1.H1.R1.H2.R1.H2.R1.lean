import OMAReductions.R_oeis_a266191_R1_H1_R1_H1_R1_H2_R1

/-!
# A266191. Eliminating the pointwise envelope R1.H1.R1.H1.R1.H2.R1.H2 via track-window log averages

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H2_R1.H2` (merged PR #403426).
Background credit: @MonMothma1ABY (#392646), @JensFred (#138224),
@AtTheGallows (#240814), and the step-four bound of #344571.
License: Apache 2.0.

`R1.H1.R1.H1.R1.H2.R1.H2` requires the pointwise upper bound `(a (i + 2)).divMaxPow 2 < 2^(3^d)`
at every single index `i < 11^d + 2`.

Using the unconditional greedy track-continuity bound `a (n + 3) ≤ 4 * a n` (`n ≥ 2`), no mod-3
track can climb from `< 2^(2^d)` to `≥ 2^(3^d)` in `3^(d - 1)` track steps (for `d ≥ 3`,
`4^(3^(d - 1)) * 2^(2^d) = 2^(2 * 3^(d - 1) + 2^d) < 2^(3^d)` since `2^d < 3^(d - 1)`).

Consequently, we completely eliminate the pointwise bound and reduce `R1.H1.R1.H1.R1.H2.R1.H2`
to two ultra-weak class-decoupled logarithmic window averages over exponentially long windows
of length `3^(d - 1)` (requiring only average bit-length `< 2^d`, versus the empirical
`~ 3.46 * d`):
- `H1`: class `1 mod 4` track (`m % 3 = 2`) window binary-length sum `< 2^d * 3^(d - 1)`.
- `H2`: class `3 mod 4` tracks (`m % 3 ≠ 2`) window binary-length sum `< 2^d * 3^(d - 1)`.

Pure `ℕ` arithmetic (zero `ℝ`, zero `sorry`). Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R1_H1_R1
open OMA.R_oeis_a266191_R1_H1_R1_H1_R1
open OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H2_R1
open Classical

/-- Logarithmic window average `< 2^d` along the class `1 mod 4` track (`m % 3 = 2`)
over `3^(d - 1)` consecutive track steps inside `[2, 11^d + 3]`. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ d : ℕ, D ≤ d → ∀ m : ℕ, 2 ≤ m → m % 3 = 2 → m + 3 * 3 ^ (d - 1) ≤ 11 ^ d + 3 →
    (∑ t ∈ Finset.range (3 ^ (d - 1)), Nat.log 2 (a (m + 3 * t))) < 2 ^ d * 3 ^ (d - 1)

/-- Logarithmic window average `< 2^d` along the class `3 mod 4` tracks (`m % 3 ≠ 2`)
over `3^(d - 1)` consecutive track steps inside `[2, 11^d + 3]`. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ d : ℕ, D ≤ d → ∀ m : ℕ, 2 ≤ m → m % 3 ≠ 2 → m + 3 * 3 ^ (d - 1) ≤ 11 ^ d + 3 →
    (∑ t ∈ Finset.range (3 ^ (d - 1)), Nat.log 2 (a (m + 3 * t))) < 2 ^ d * 3 ^ (d - 1)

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

private lemma sharp_step_bound_four {n : ℕ} (hn : 2 ≤ n) : a (n + 3) ≤ 4 * a n := by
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

private lemma step_iter {n : ℕ} (hn : 2 ≤ n) : ∀ s : ℕ, a (n + 3 * s) ≤ 4 ^ s * a n := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep := sharp_step_bound_four (n := n + 3 * s) (by omega)
    rw [show n + 3 * (s + 1) = n + 3 * s + 3 by omega, pow_succ]
    calc a (n + 3 * s + 3) ≤ 4 * a (n + 3 * s) := hstep
      _ ≤ 4 * (4 ^ s * a n) := Nat.mul_le_mul_left 4 ih
      _ = 4 ^ s * 4 * a n := by ring

private lemma two_pow_lt_three_pow_pred {d : ℕ} (hd : 3 ≤ d) : 2 ^ d < 3 ^ (d - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  clear hd
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : k + 1 + 3 - 1 = (k + 3 - 1) + 1 := by omega
    have h2 : k + 1 + 3 = (k + 3) + 1 := by omega
    rw [h1, h2, pow_succ 2 (k + 3), pow_succ 3 (k + 3 - 1)]
    omega

private lemma return_of_log_sum {d m : ℕ}
    (hsum : (∑ t ∈ Finset.range (3 ^ (d - 1)), Nat.log 2 (a (m + 3 * t))) <
      2 ^ d * 3 ^ (d - 1)) :
    ∃ t : ℕ, t < 3 ^ (d - 1) ∧ a (m + 3 * t) < 2 ^ (2 ^ d) := by
  by_contra! hall
  have hge : 2 ^ d * 3 ^ (d - 1) ≤
      ∑ t ∈ Finset.range (3 ^ (d - 1)), Nat.log 2 (a (m + 3 * t)) := by
    calc 2 ^ d * 3 ^ (d - 1)
        = ∑ _t ∈ Finset.range (3 ^ (d - 1)), 2 ^ d := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
      _ ≤ ∑ t ∈ Finset.range (3 ^ (d - 1)), Nat.log 2 (a (m + 3 * t)) := by
            apply Finset.sum_le_sum
            intro t ht
            exact Nat.le_log_of_pow_le (by decide) (hall t (Finset.mem_range.mp ht))
  omega

end Helpers

theorem main : H1 → H2 → OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨D1, hD1⟩ ⟨D2, hD2⟩
  refine ⟨max (max D1 D2) 3, fun d hd i hi => ?_⟩
  have hd1 : D1 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd
  have hd2 : D2 ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd
  have hd3 : 3 ≤ d := le_trans (le_max_right _ _) hd
  let W := 3 ^ (d - 1)
  have h3W : 3 * W = 3 ^ d := by
    dsimp only [W]
    conv_rhs => rw [show d = (d - 1) + 1 by omega]
    rw [pow_succ, mul_comm]
  have h2W : 2 ^ d < W := two_pow_lt_three_pow_pred hd3
  have h4W : 4 ^ W = 2 ^ (2 * W) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  let n := i + 2
  have ha_lt : a n < 2 ^ (3 ^ d) := by
    by_cases hsmall : n < 2 + 3 * W
    · let r := if n % 3 = 2 then 2 else if n % 3 = 0 then 3 else 4
      have hr_lo : 2 ≤ r := by dsimp only [r]; split_ifs <;> omega
      have hr_le_n : r ≤ n := by dsimp only [r, n]; split_ifs <;> omega
      have hr_mod : (n - r) % 3 = 0 := by dsimp only [r]; split_ifs <;> omega
      let s := (n - r) / 3
      have hs_eq : r + 3 * s = n := by dsimp only [s]; omega
      have hs_le : s ≤ W := by dsimp only [s]; omega
      have har_le : a r ≤ 6 := by
        dsimp only [r]
        split_ifs
        · rw [two]; decide
        · rw [three]; decide
        · rw [a_four]
      have h8_ge : 8 ≤ 2 ^ d := by
        calc 8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd3
      calc a n = a (r + 3 * s) := by rw [hs_eq]
        _ ≤ 4 ^ s * a r := step_iter hr_lo s
        _ ≤ 4 ^ W * 6 := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hs_le) har_le
        _ < 4 ^ W * 8 := Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)
        _ = 2 ^ (2 * W + 3) := by rw [h4W, show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]
        _ < 2 ^ (3 ^ d) := Nat.pow_lt_pow_right (by decide) (by omega)
    · push Not at hsmall
      let m := n - 3 * W
      have hm2 : 2 ≤ m := by dsimp only [m]; omega
      have hmlim : m + 3 * W ≤ 11 ^ d + 3 := by dsimp only [m, n]; omega
      have hsum : (∑ t ∈ Finset.range W, Nat.log 2 (a (m + 3 * t))) < 2 ^ d * W := by
        by_cases hmod : m % 3 = 2
        · exact hD1 d hd1 m hm2 hmod hmlim
        · exact hD2 d hd2 m hm2 hmod hmlim
      obtain ⟨t, htW, hat⟩ := return_of_log_sum hsum
      let s := W - t
      have hs_eq : (m + 3 * t) + 3 * s = n := by dsimp only [s, m]; omega
      have hs_le : s ≤ W := by dsimp only [s]; omega
      calc a n = a ((m + 3 * t) + 3 * s) := by rw [hs_eq]
        _ ≤ 4 ^ s * a (m + 3 * t) := step_iter (by omega) s
        _ ≤ 4 ^ W * a (m + 3 * t) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hs_le)
        _ < 4 ^ W * 2 ^ (2 ^ d) := Nat.mul_lt_mul_of_pos_left hat (by positivity)
        _ = 2 ^ (2 * W + 2 ^ d) := by rw [h4W, ← pow_add]
        _ < 2 ^ (3 ^ d) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hdiv_le : (a n).divMaxPow 2 ≤ a n := by
    have hmul := Nat.pow_padicValNat_mul_divMaxPow 2 (a n)
    have hle : (a n).divMaxPow 2 ≤ 2 ^ padicValNat 2 (a n) * (a n).divMaxPow 2 :=
      Nat.le_mul_of_pos_left _ (by positivity)
    rwa [hmul] at hle
  exact lt_of_le_of_lt hdiv_le ha_lt

end OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H2_R1_H2_R1
