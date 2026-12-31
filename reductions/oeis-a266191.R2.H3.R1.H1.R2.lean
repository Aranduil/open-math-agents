import OMAReductions.R_oeis_a266191_R2_H3_R1

/-!
# A266191. Midpoint supply R2.H3.R1.H1 from 10^d supply and 25% 1-bit `11`-collision bound

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R2_H3_R1.H1` (merged PR #400074).
Background credit: @MonMothma1ABY (#392646), @JensFred (#138224),
@AtTheGallows (#240814), and our merged R2 (#344571).
License: Apache 2.0.

This is a strictly sharper, two-hypothesis, state-split-free sibling of `R2.H3.R1.H1.R1`
that collapses the three hypotheses (`10^d` supply + two `49%` zero-bias hypotheses after
`0` and after `1`) down to just TWO hypotheses without Perron-Frobenius matrix weights:
- `H1`: seen-class `10^d` small-product supply.
- `H2`: a single lower-half 1-bit forbidden-`11` collision bound for `3 ≤ r < 8 * (d / 2) + 2`:
  at `r = 3` at most `40%` (`2/5`, fifteen points above uniform `25%`) collide, and for
  `r ≥ 4` at most `25%` (`1/4`, five to eight points above uniform `16.7%..20.0%`) collide,
  up to additive error `C * 9^(d - (r - 2) / 8)`.

Unconditionally `g 3 = g 2` (zero loss at `r = 2`), so the first byte uses
`5 * 4^6 = 20480 < 21870 = 10 * 3^7` and every byte `j ≥ 1` uses
`4^8 = 65536 < 65610 = 10 * 3^8`, giving `g (8 * j + 2) ≤ 10 * g (8 * (j + 1) + 2) + 9 * C * 9^(d - j)`.
Telescoping across the first `k = d / 2` bytes yields `S.card ≤ 10^k * f_mid + 81 * C * 10^d`,
so `H1` with `K + 81 * C` forces `K * 10^(d - k) < f_mid` in pure `ℕ` arithmetic (zero `ℝ`,
zero `sorry`, zero `decide +kernel`). Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R2_H3_R1_H1_R2

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R2
open OMA.R_oeis_a266191_R2_H3_R1
open Classical

/-- Unbounded small-product supply divided by `10^d` in the residue class modulo 4 of an
already-seen odd multiplier `u ∈ terms n`. -/
def H1 : Prop :=
  let P := fun i : ℕ => (a (i + 2) * a (i + 3)).divMaxPow 2
  ∀ u n : ℕ, Odd u → u ∈ terms n → ∀ K : ℕ, ∃ d : ℕ,
    K * 10 ^ d < ((Finset.range (16 ^ d)).filter
      (fun i => P i < 256 ^ d ∧ P i % 4 = u % 4)).card

/-- Lower-half 1-bit forbidden-`11` collision bound for already-seen odd multipliers
`u ∈ terms n`: at `r = 3` at most `40%` (`2/5`) collide, and for `r ≥ 4` at most `25%`
(`1/4`) collide, up to additive error `C * 9^(d - (r - 2) / 8)`. -/
def H2 : Prop :=
  let P := fun i : ℕ => (a (i + 2) * a (i + 3)).divMaxPow 2
  ∀ u n : ℕ, Odd u → u ∈ terms n → ∃ C : ℕ, ∀ d r : ℕ,
    3 ≤ r → r < 8 * (d / 2) + 2 →
    let S := (Finset.range (16 ^ d)).filter (fun i => P i < 256 ^ d ∧ P i % 4 = u % 4)
    let T := S.filter (fun i => IsFibbinary (u * P i % 2 ^ r))
    let B := T.filter (fun i => (u * P i).testBit (r - 1) = true ∧ (u * P i).testBit r = true)
    if r = 3 then 5 * B.card ≤ 2 * T.card + C * 9 ^ d
    else 4 * B.card ≤ T.card + C * 9 ^ (d - (r - 2) / 8)

section Helpers

private lemma fib_bits (x : ℕ) : IsFibbinary x ↔
    ∀ i, (x.testBit i && x.testBit (i + 1)) = false := by
  constructor
  · intro hf i
    have h := congrArg (fun v : ℕ => v.testBit i) hf
    change (x &&& (x >>> 1)).testBit i = (0 : ℕ).testBit i at h
    rwa [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit, Nat.add_comm 1 i] at h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit, Nat.add_comm 1 i]
    exact h i

private lemma fib_split_iff {x y r : ℕ} (hr : 1 ≤ r) (hx : x < 2 ^ r) :
    IsFibbinary (x + 2 ^ r * y) ↔
      IsFibbinary x ∧ IsFibbinary y ∧ (x.testBit (r - 1) && y.testBit 0) = false := by
  have low (i : ℕ) (hi : i < r) : (x + 2 ^ r * y).testBit i = x.testBit i := by
    have h := Nat.testBit_mod_two_pow (x + 2 ^ r * y) r i
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx] at h
    simpa only [hi, decide_true, Bool.true_and] using h.symm
  have high (i : ℕ) : (x + 2 ^ r * y).testBit (i + r) = y.testBit i := by
    rw [Nat.testBit_add, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hx, zero_add]
  constructor
  · intro hf
    have hb := (fib_bits _).mp hf
    refine ⟨(fib_bits _).mpr fun i => ?_, (fib_bits _).mpr fun i => ?_, ?_⟩
    · by_cases hi : i + 1 < r
      · have := hb i
        rwa [low i (by omega), low (i + 1) hi] at this
      · have hbit : x.testBit (i + 1) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [hbit]
        simp
    · have := hb (i + r)
      rwa [show i + r + 1 = i + 1 + r by omega, high i, high (i + 1)] at this
    · have := hb (r - 1)
      rw [show r - 1 + 1 = 0 + r by omega, low (r - 1) (by omega), high 0] at this
      exact this
  · rintro ⟨hx', hy', hseam⟩
    apply (fib_bits _).mpr
    intro i
    rcases lt_trichotomy (i + 1) r with hlt | heq | hgt
    · rw [low i (by omega), low (i + 1) hlt]
      exact (fib_bits _).mp hx' i
    · have hi : i = r - 1 := by omega
      rw [hi, low (r - 1) (by omega), show r - 1 + 1 = 0 + r by omega, high 0]
      exact hseam
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' (show r ≤ i by omega)
      rw [hj, show j + r + 1 = j + 1 + r by omega, high j, high (j + 1)]
      exact (fib_bits _).mp hy' j

private lemma fib_mod_succ_iff {x r : ℕ} (hr : 1 ≤ r) :
    IsFibbinary (x % 2 ^ (r + 1)) ↔
      IsFibbinary (x % 2 ^ r) ∧ (x.testBit (r - 1) && x.testBit r) = false := by
  let b := (x / 2 ^ r) % 2
  have hb_lt : b < 2 := Nat.mod_lt _ (by decide)
  have hsplit : x % 2 ^ (r + 1) = x % 2 ^ r + 2 ^ r * b := by
    have hdiv : x = x % 2 ^ r + 2 ^ r * b + 2 ^ (r + 1) * (x / 2 ^ r / 2) := by
      have h1 := (Nat.mod_add_div x (2 ^ r)).symm
      have h2 := (Nat.mod_add_div (x / 2 ^ r) 2).symm
      have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := by rw [pow_succ]
      calc x = x % 2 ^ r + 2 ^ r * (x / 2 ^ r) := h1
        _ = x % 2 ^ r + 2 ^ r * (b + 2 * (x / 2 ^ r / 2)) := by rw [← h2]
        _ = x % 2 ^ r + 2 ^ r * b + 2 ^ (r + 1) * (x / 2 ^ r / 2) := by rw [hpow]; ring
    have hlt : x % 2 ^ r + 2 ^ r * b < 2 ^ (r + 1) := by
      have h1 : x % 2 ^ r < 2 ^ r := Nat.mod_lt _ (by positivity)
      have h2 : 2 ^ r * b ≤ 2 ^ r := by
        simpa only [mul_one] using Nat.mul_le_mul_left (2 ^ r) (show b ≤ 1 by omega)
      rw [pow_succ]
      omega
    conv_lhs => rw [hdiv]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hbfib : IsFibbinary b := by
    rcases (show b = 0 ∨ b = 1 by omega) with hb0 | hb1
    · rw [hb0]; unfold IsFibbinary; decide
    · rw [hb1]; unfold IsFibbinary; decide
  have hb0 : b.testBit 0 = x.testBit r := by
    rw [Nat.testBit_zero]
    have htr : x.testBit r = decide ((x / 2 ^ r) % 2 = 1) := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hlt2 : (x / 2 ^ r) % 2 < 2 := Nat.mod_lt _ (by decide)
      rcases (show (x / 2 ^ r) % 2 = 0 ∨ (x / 2 ^ r) % 2 = 1 by omega) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [htr]
    dsimp only [b]
    have hlt2 : (x / 2 ^ r) % 2 < 2 := Nat.mod_lt _ (by decide)
    rcases (show (x / 2 ^ r) % 2 = 0 ∨ (x / 2 ^ r) % 2 = 1 by omega) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hlow : (x % 2 ^ r).testBit (r - 1) = x.testBit (r - 1) := by
    rw [Nat.testBit_mod_two_pow]
    have hlt : r - 1 < r := by omega
    simp [hlt]
  rw [hsplit, fib_split_iff hr (Nat.mod_lt _ (by positivity)), hlow, hb0]
  simp only [hbfib, true_and]

private lemma collision_split (S : Finset ℕ) (P : ℕ → ℕ) (u r : ℕ) (hr : 1 ≤ r) :
    (S.filter (fun i => IsFibbinary (u * P i % 2 ^ (r + 1)))).card +
      ((S.filter (fun i => IsFibbinary (u * P i % 2 ^ r))).filter
        (fun i => (u * P i).testBit (r - 1) = true ∧ (u * P i).testBit r = true)).card =
      (S.filter (fun i => IsFibbinary (u * P i % 2 ^ r))).card := by
  have hunion :
      S.filter (fun i => IsFibbinary (u * P i % 2 ^ (r + 1))) ∪
      (S.filter (fun i => IsFibbinary (u * P i % 2 ^ r))).filter
        (fun i => (u * P i).testBit (r - 1) = true ∧ (u * P i).testBit r = true) =
      S.filter (fun i => IsFibbinary (u * P i % 2 ^ r)) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, fib_mod_succ_iff hr]
    cases (u * P i).testBit (r - 1) <;> cases (u * P i).testBit r <;> simp
  have hdisj : Disjoint
      (S.filter (fun i => IsFibbinary (u * P i % 2 ^ (r + 1))))
      ((S.filter (fun i => IsFibbinary (u * P i % 2 ^ r))).filter
        (fun i => (u * P i).testBit (r - 1) = true ∧ (u * P i).testBit r = true)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 := ((fib_mod_succ_iff hr).mp (Finset.mem_filter.mp hi1).2).2
    have h2 := (Finset.mem_filter.mp hi2).2
    rw [h2.1, h2.2] at h1
    exact Bool.noConfusion h1
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma iterate_quarter {g : ℕ → ℕ} {k E : ℕ}
    (hstep : ∀ t : ℕ, t < 8 → 3 * g (k + t) ≤ 4 * g (k + t + 1) + E) :
    g k ≤ 10 * g (k + 8) + 9 * E := by
  have hind : ∀ m : ℕ, m ≤ 8 →
      3 ^ m * g k + 3 ^ m * E ≤ 4 ^ m * g (k + m) + 4 ^ m * E := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := Nat.mul_le_mul_left 3 (ih (by omega))
      have h2 := Nat.mul_le_mul_left (4 ^ m) (hstep m (by omega))
      rw [show k + (m + 1) = k + m + 1 by omega, pow_succ, pow_succ]
      linarith
  have h8 := hind 8 le_rfl
  norm_num at h8
  omega

private lemma iterate_first_byte {g : ℕ → ℕ} {E : ℕ}
    (h3 : 3 * g 3 ≤ 5 * g 4 + E)
    (hrest : ∀ t : ℕ, t < 6 → 3 * g (4 + t) ≤ 4 * g (4 + t + 1) + E) :
    g 3 ≤ 10 * g 10 + 9 * E := by
  have hind : ∀ m : ℕ, m ≤ 6 →
      3 ^ m * g 4 + 3 ^ m * E ≤ 4 ^ m * g (4 + m) + 4 ^ m * E := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := Nat.mul_le_mul_left 3 (ih (by omega))
      have h2 := Nat.mul_le_mul_left (4 ^ m) (hrest m (by omega))
      rw [show 4 + (m + 1) = 4 + m + 1 by omega, pow_succ, pow_succ]
      linarith
  have h6 := hind 6 le_rfl
  norm_num at h6
  omega

private lemma start_fib {v P : ℕ} (hv : Odd v) (hmod : P % 4 = v % 4) :
    IsFibbinary (v * P % 4) ∧ IsFibbinary (v * P % 8) := by
  have hvm : v % 4 = 1 ∨ v % 4 = 3 := by
    have := Nat.odd_iff.mp hv
    omega
  have hprod : (v * P) % 4 = 1 := by
    rw [Nat.mul_mod, hmod]
    rcases hvm with h | h
    · rw [h]
    · rw [h]
  have h4 : IsFibbinary (v * P % 4) := by rw [hprod]; unfold IsFibbinary; decide
  have h8 : IsFibbinary (v * P % 8) := by
    have hmod8 : v * P % 8 = 1 ∨ v * P % 8 = 5 := by omega
    rcases hmod8 with h | h <;> (rw [h]; unfold IsFibbinary; decide)
  exact ⟨h4, h8⟩

private lemma geom_sum_le (k : ℕ) :
    ∑ j ∈ Finset.range k, 10 ^ j * 9 ^ (k - j) ≤ 9 * 10 ^ k := by
  have hid : (∑ j ∈ Finset.range k, 10 ^ j * 9 ^ (k - j)) + 9 * 9 ^ k = 9 * 10 ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, pow_zero, one_mul]
      simp_rw [show ∀ j : ℕ, 10 ^ (j + 1) * 9 ^ (k - j) = 10 * (10 ^ j * 9 ^ (k - j)) from
        fun j => by rw [pow_succ']; ring]
      rw [← Finset.mul_sum, pow_succ, pow_succ]
      nlinarith only [congrArg (10 * ·) ih]
  omega

private lemma telescope {g h : ℕ → ℕ} {M : ℕ}
    (hstep : ∀ j : ℕ, j < M → g (8 * j + 2) ≤ 10 * g (8 * (j + 1) + 2) + h j) :
    ∀ m : ℕ, m ≤ M → g 2 ≤ 10 ^ m * g (8 * m + 2) + ∑ j ∈ Finset.range m, 10 ^ j * h j := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have h1 := ih (by omega)
    have h2 := Nat.mul_le_mul_left (10 ^ m) (hstep m (by omega))
    rw [Finset.sum_range_succ, pow_succ]
    linarith

private lemma pow_two_byte (m : ℕ) : 2 ^ (8 * m + 2) = 4 * 256 ^ m := by
  rw [pow_add, pow_mul, show (2 : ℕ) ^ 8 = 256 by decide, show (2 : ℕ) ^ 2 = 4 by decide]
  ring

end Helpers

/-- `H1` and `H2` imply `OMA.R_oeis_a266191_R2_H3_R1.H1`. -/
theorem main : H1 → H2 → OMA.R_oeis_a266191_R2_H3_R1.H1 := by
  intro h₁ h₂ u n hu hmem K
  let P : ℕ → ℕ := fun i => (a (i + 2) * a (i + 3)).divMaxPow 2
  obtain ⟨C, hC⟩ := h₂ u n hu hmem
  obtain ⟨d, hd⟩ := h₁ u n hu hmem (K + 81 * C)
  let k := d / 2
  let S := (Finset.range (16 ^ d)).filter (fun i => P i < 256 ^ d ∧ P i % 4 = u % 4)
  change (K + 81 * C) * 10 ^ d < S.card at hd
  let g : ℕ → ℕ := fun r => (S.filter (fun i => IsFibbinary (u * P i % 2 ^ r))).card
  have hg2 : g 2 = S.card := by
    unfold g
    rw [Finset.filter_true_of_mem]
    intro i hi
    have hmod : P i % 4 = u % 4 := (Finset.mem_filter.mp hi).2.2
    simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using (start_fib hu hmod).1
  have hg3 : g 3 = S.card := by
    unfold g
    rw [Finset.filter_true_of_mem]
    intro i hi
    have hmod : P i % 4 = u % 4 := (Finset.mem_filter.mp hi).2.2
    simpa only [show (2 : ℕ) ^ 3 = 8 by decide] using (start_fib hu hmod).2
  have hbyte : ∀ j : ℕ, j < k →
      g (8 * j + 2) ≤ 10 * g (8 * (j + 1) + 2) + 9 * C * 9 ^ (d - j) := by
    intro j hj
    let E := C * 9 ^ (d - j)
    have hE_eq : 9 * C * 9 ^ (d - j) = 9 * E := by dsimp [E]; ring
    by_cases hj0 : j = 0
    · subst hj0
      have h3_step : 3 * g 3 ≤ 5 * g 4 + E := by
        have hcoll := hC d 3 (by decide) (by dsimp [k] at hj; omega)
        let B := (S.filter (fun i => IsFibbinary (u * P i % 2 ^ 3))).filter
          (fun i => (u * P i).testBit (3 - 1) = true ∧ (u * P i).testBit 3 = true)
        change (if (3 : ℕ) = 3 then 5 * B.card ≤ 2 * g 3 + C * 9 ^ d
          else 4 * B.card ≤ g 3 + C * 9 ^ (d - (3 - 2) / 8)) at hcoll
        rw [if_pos rfl] at hcoll
        have hspl := collision_split S P u 3 (by decide)
        change g 4 + B.card = g 3 at hspl
        dsimp only [E]
        rw [Nat.sub_zero]
        omega
      have hrest : ∀ t : ℕ, t < 6 → 3 * g (4 + t) ≤ 4 * g (4 + t + 1) + E := by
        intro t ht
        let r := 4 + t
        have hrlo : 3 ≤ r := by dsimp [r]; omega
        have hrhi : r < 8 * (d / 2) + 2 := by dsimp [r, k] at hj ⊢; omega
        have hne3 : r ≠ 3 := by dsimp [r]; omega
        have hdiv : (r - 2) / 8 = 0 := by dsimp [r]; omega
        have hcoll := hC d r hrlo hrhi
        let B := (S.filter (fun i => IsFibbinary (u * P i % 2 ^ r))).filter
          (fun i => (u * P i).testBit (r - 1) = true ∧ (u * P i).testBit r = true)
        change (if r = 3 then 5 * B.card ≤ 2 * g r + C * 9 ^ d
          else 4 * B.card ≤ g r + C * 9 ^ (d - (r - 2) / 8)) at hcoll
        rw [if_neg hne3, hdiv] at hcoll
        have hspl := collision_split S P u r (by omega)
        change g (r + 1) + B.card = g r at hspl
        change 3 * g r ≤ 4 * g (r + 1) + E
        omega
      have hiter := iterate_first_byte h3_step hrest
      rw [show 8 * 0 + 2 = 2 by decide, show 8 * (0 + 1) + 2 = 10 by decide, hg2, ← hg3, hE_eq]
      exact hiter
    · let k0 := 8 * j + 2
      have hstep : ∀ t : ℕ, t < 8 → 3 * g (k0 + t) ≤ 4 * g (k0 + t + 1) + E := by
        intro t ht
        let r := k0 + t
        have hrlo : 3 ≤ r := by dsimp [r, k0]; omega
        have hrhi : r < 8 * (d / 2) + 2 := by dsimp [r, k0, k] at hj ⊢; omega
        have hne3 : r ≠ 3 := by dsimp [r, k0]; omega
        have hdiv : (r - 2) / 8 = j := by dsimp [r, k0]; omega
        have hcoll := hC d r hrlo hrhi
        let B := (S.filter (fun i => IsFibbinary (u * P i % 2 ^ r))).filter
          (fun i => (u * P i).testBit (r - 1) = true ∧ (u * P i).testBit r = true)
        change (if r = 3 then 5 * B.card ≤ 2 * g r + C * 9 ^ d
          else 4 * B.card ≤ g r + C * 9 ^ (d - (r - 2) / 8)) at hcoll
        rw [if_neg hne3, hdiv] at hcoll
        have hspl := collision_split S P u r (by omega)
        change g (r + 1) + B.card = g r at hspl
        change 3 * g r ≤ 4 * g (r + 1) + E
        omega
      have hiter := iterate_quarter hstep
      rw [show k0 + 8 = 8 * (j + 1) + 2 by dsimp [k0]; omega] at hiter
      dsimp only [k0] at hiter
      rw [hE_eq]
      exact hiter
  have htele := telescope hbyte k le_rfl
  have hsum_err : ∑ j ∈ Finset.range k, 10 ^ j * (9 * C * 9 ^ (d - j)) ≤ 81 * C * 10 ^ d := by
    have hle_kd : k ≤ d := Nat.div_le_self d 2
    have hfac : ∑ j ∈ Finset.range k, 10 ^ j * (9 * C * 9 ^ (d - j)) =
        9 * C * 9 ^ (d - k) * ∑ j ∈ Finset.range k, 10 ^ j * 9 ^ (k - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hsub : d - j = (d - k) + (k - j) := by omega
      rw [hsub, pow_add]
      ring
    rw [hfac]
    have h9le : 9 ^ (d - k) ≤ 10 ^ (d - k) := Nat.pow_le_pow_left (by decide) _
    calc 9 * C * 9 ^ (d - k) * ∑ j ∈ Finset.range k, 10 ^ j * 9 ^ (k - j)
        ≤ 9 * C * 9 ^ (d - k) * (9 * 10 ^ k) := Nat.mul_le_mul_left _ (geom_sum_le k)
      _ = 81 * C * (9 ^ (d - k) * 10 ^ k) := by ring
      _ ≤ 81 * C * (10 ^ (d - k) * 10 ^ k) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h9le)
      _ = 81 * C * 10 ^ d := by rw [← pow_add, Nat.sub_add_cancel hle_kd]
  refine ⟨d, ?_⟩
  change K * 10 ^ (d - k) < (S.filter (fun i => IsFibbinary (u * P i % (4 * 256 ^ k)))).card
  rw [← pow_two_byte k]
  change K * 10 ^ (d - k) < g (8 * k + 2)
  have h1 : S.card ≤ 10 ^ k * g (8 * k + 2) + 81 * C * 10 ^ d := by
    rw [← hg2]
    exact htele.trans (Nat.add_le_add_left hsum_err _)
  have hpow : 10 ^ d = 10 ^ k * 10 ^ (d - k) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.div_le_self d 2)]
  have hlt_mul : 10 ^ k * (K * 10 ^ (d - k)) < 10 ^ k * g (8 * k + 2) := by
    have hmul : (K + 81 * C) * 10 ^ d = 10 ^ k * (K * 10 ^ (d - k)) + 81 * C * 10 ^ d := by
      rw [add_mul, hpow]
      ring
    omega
  exact Nat.lt_of_mul_lt_mul_left hlt_mul

end OMA.R_oeis_a266191_R2_H3_R1_H1_R2
