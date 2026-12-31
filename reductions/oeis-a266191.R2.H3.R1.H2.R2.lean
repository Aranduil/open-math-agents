import OMAReductions.R_oeis_a266191_R2_H3_R1

/-!
# A266191. Upper-half cumulative loss R2.H3.R1.H2 from decoupled 25% 1-bit `11`-collision bounds

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R2_H3_R1.H2` (merged PR #400074).
Background credit: @MonMothma1ABY (#392646), @JensFred (#138224),
@AtTheGallows (#240814), and our merged R2 (#344571).
License: Apache 2.0.

This is a strictly sharper, state-split-free sibling of `R2.H3.R1.H2.R1` that eliminates
both the `0`-ending / `1`-ending prefix split and the `49%` zero-bias threshold in favor
of a single 1-bit `25%` (`1/4`) forbidden-`11` collision bound (versus the stationary uniform
fibbinary collision rate `(3 - √5)/4 ≈ 19.10%`), decoupled into the two dynamically distinct
residue classes modulo 4:
- `H1`: seen odd multipliers `u ≡ 1 (mod 4)` (sampling pairs `P i` of two class-3 terms).
- `H2`: seen odd multipliers `u ≡ 3 (mod 4)` (sampling pairs `P i` of one class-1 and one
  class-3 term).

Because `4 * B.card ≤ T.card + E` is equivalent to `3 * g r ≤ 4 * g (r + 1) + E`, iterating
8 bits uses `4^8 = 65536 < 65610 = 10 * 3^8` and `4^8 - 3^8 < 9 * 3^8` to yield
`f j - 10 * f (j + 1) ≤ 9 * C * 9^(d - (d / 2) - j)` for every byte `j < d - d/2 + L`.
Summing with weights `10^j` gives `2 * ∑ 10^j * (f j - 10 * f (j + 1)) ≤ f 0 + C' * 10^(d - d/2)`
in pure `ℕ` arithmetic (zero `ℝ`, zero `sorry`, zero `decide +kernel`). Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R2_H3_R1_H2_R2

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R2
open OMA.R_oeis_a266191_R2_H3_R1
open Classical

/-- Upper-half 1-bit `25%` (`1/4`) forbidden-`11` collision bound for already-seen odd
multipliers `u ≡ 1 (mod 4)`, with additive error `C * 9^(d - (r - 2) / 8)`. -/
def H1 : Prop :=
  let P := fun i : ℕ => (a (i + 2) * a (i + 3)).divMaxPow 2
  ∀ u n : ℕ, u % 4 = 1 → u ∈ terms n → ∃ C : ℕ, ∀ d r : ℕ,
    8 * (d / 2) + 2 ≤ r → r < 8 * (d + Nat.log 256 u + 1) + 2 →
    let S := (Finset.range (16 ^ d)).filter (fun i => P i < 256 ^ d ∧ P i % 4 = 1)
    let T := S.filter (fun i => IsFibbinary (u * P i % 2 ^ r))
    let B := T.filter (fun i => (u * P i).testBit (r - 1) = true ∧ (u * P i).testBit r = true)
    4 * B.card ≤ T.card + C * 9 ^ (d - (r - 2) / 8)

/-- Upper-half 1-bit `25%` (`1/4`) forbidden-`11` collision bound for already-seen odd
multipliers `u ≡ 3 (mod 4)`, with additive error `C * 9^(d - (r - 2) / 8)`. -/
def H2 : Prop :=
  let P := fun i : ℕ => (a (i + 2) * a (i + 3)).divMaxPow 2
  ∀ u n : ℕ, u % 4 = 3 → u ∈ terms n → ∃ C : ℕ, ∀ d r : ℕ,
    8 * (d / 2) + 2 ≤ r → r < 8 * (d + Nat.log 256 u + 1) + 2 →
    let S := (Finset.range (16 ^ d)).filter (fun i => P i < 256 ^ d ∧ P i % 4 = 3)
    let T := S.filter (fun i => IsFibbinary (u * P i % 2 ^ r))
    let B := T.filter (fun i => (u * P i).testBit (r - 1) = true ∧ (u * P i).testBit r = true)
    4 * B.card ≤ T.card + C * 9 ^ (d - (r - 2) / 8)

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

private lemma pow_ten_sum_le (L : ℕ) :
    ∑ t ∈ Finset.range L, 10 ^ t ≤ 10 ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma pow_two_byte (m : ℕ) : 2 ^ (8 * m + 2) = 4 * 256 ^ m := by
  rw [pow_add, pow_mul, show (2 : ℕ) ^ 8 = 256 by decide, show (2 : ℕ) ^ 2 = 4 by decide]
  ring

end Helpers

/-- `H1` and `H2` imply `OMA.R_oeis_a266191_R2_H3_R1.H2`. -/
theorem main : H1 → H2 → OMA.R_oeis_a266191_R2_H3_R1.H2 := by
  intro h₁ h₂ u n hu hmem
  let P : ℕ → ℕ := fun i => (a (i + 2) * a (i + 3)).divMaxPow 2
  let L := Nat.log 256 u + 1
  have hu_mod : u % 4 = 1 ∨ u % 4 = 3 := by
    have := Nat.odd_iff.mp hu
    omega
  have hC_ex : ∃ C : ℕ, ∀ d r : ℕ,
      8 * (d / 2) + 2 ≤ r → r < 8 * (d + Nat.log 256 u + 1) + 2 →
      let S := (Finset.range (16 ^ d)).filter (fun i => P i < 256 ^ d ∧ P i % 4 = u % 4)
      let T := S.filter (fun i => IsFibbinary (u * P i % 2 ^ r))
      let B := T.filter (fun i => (u * P i).testBit (r - 1) = true ∧ (u * P i).testBit r = true)
      4 * B.card ≤ T.card + C * 9 ^ (d - (r - 2) / 8) := by
    rcases hu_mod with hm1 | hm3
    · obtain ⟨C, hC⟩ := h₁ u n hm1 hmem
      refine ⟨C, fun d r hlo hhi => ?_⟩
      simpa only [hm1] using hC d r hlo hhi
    · obtain ⟨C, hC⟩ := h₂ u n hm3 hmem
      refine ⟨C, fun d r hlo hhi => ?_⟩
      simpa only [hm3] using hC d r hlo hhi
  obtain ⟨C, hC⟩ := hC_ex
  refine ⟨18 * C * (9 + 10 ^ L), fun d => ?_⟩
  let k := d / 2
  let D := d - k
  let S := (Finset.range (16 ^ d)).filter (fun i => P i < 256 ^ d ∧ P i % 4 = u % 4)
  let f : ℕ → ℕ := fun j => (S.filter (fun i => IsFibbinary (u * P i % (4 * 256 ^ (k + j))))).card
  let g : ℕ → ℕ := fun r => (S.filter (fun i => IsFibbinary (u * P i % 2 ^ r))).card
  have hfg : ∀ j : ℕ, f j = g (8 * (k + j) + 2) := fun j => by
    dsimp only [f, g]
    rw [pow_two_byte]
  have hloss : ∀ j : ℕ, j < D + L → f j - 10 * f (j + 1) ≤ 9 * C * 9 ^ (D - j) := by
    intro j hj
    let k0 := 8 * (k + j) + 2
    let E := C * 9 ^ (D - j)
    have hstep : ∀ t : ℕ, t < 8 → 3 * g (k0 + t) ≤ 4 * g (k0 + t + 1) + E := by
      intro t ht
      let r := k0 + t
      have hrlo : 8 * (d / 2) + 2 ≤ r := by dsimp [r, k0, k]; omega
      have hrhi : r < 8 * (d + Nat.log 256 u + 1) + 2 := by dsimp [r, k0, k, D, L] at hj ⊢; omega
      have hdiv : (r - 2) / 8 = k + j := by dsimp [r, k0]; omega
      have hsub : d - (k + j) = D - j := by dsimp [D]; omega
      have hcoll := hC d r hrlo hrhi
      let B := (S.filter (fun i => IsFibbinary (u * P i % 2 ^ r))).filter
        (fun i => (u * P i).testBit (r - 1) = true ∧ (u * P i).testBit r = true)
      change 4 * B.card ≤ g r + C * 9 ^ (d - (r - 2) / 8) at hcoll
      rw [hdiv, hsub] at hcoll
      have hspl := collision_split S P u r (by omega)
      change g (r + 1) + B.card = g r at hspl
      change 3 * g r ≤ 4 * g (r + 1) + E
      omega
    have hiter := iterate_quarter hstep
    rw [show k0 + 8 = 8 * (k + (j + 1)) + 2 by dsimp [k0]; omega] at hiter
    rw [hfg j, hfg (j + 1)]
    have hE_eq : 9 * C * 9 ^ (D - j) = 9 * E := by dsimp [E]; ring
    dsimp only [k0] at hiter
    rw [hE_eq]
    omega
  have hsum_le : ∑ j ∈ Finset.range (D + L), 10 ^ j * (f j - 10 * f (j + 1)) ≤
      9 * C * (9 + 10 ^ L) * 10 ^ D := by
    have h1 : ∑ j ∈ Finset.range (D + L), 10 ^ j * (f j - 10 * f (j + 1)) ≤
        ∑ j ∈ Finset.range (D + L), 10 ^ j * (9 * C * 9 ^ (D - j)) := by
      apply Finset.sum_le_sum
      intro j hj
      exact Nat.mul_le_mul_left _ (hloss j (Finset.mem_range.mp hj))
    have h2 : ∑ j ∈ Finset.range (D + L), 10 ^ j * (9 * C * 9 ^ (D - j)) ≤
        9 * C * (9 + 10 ^ L) * 10 ^ D := by
      rw [Finset.sum_range_add]
      have hlow : ∑ j ∈ Finset.range D, 10 ^ j * (9 * C * 9 ^ (D - j)) ≤ 9 * C * 9 * 10 ^ D := by
        have hfac : ∑ j ∈ Finset.range D, 10 ^ j * (9 * C * 9 ^ (D - j)) =
            9 * C * ∑ j ∈ Finset.range D, 10 ^ j * 9 ^ (D - j) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hfac]
        calc 9 * C * ∑ j ∈ Finset.range D, 10 ^ j * 9 ^ (D - j)
            ≤ 9 * C * (9 * 10 ^ D) := Nat.mul_le_mul_left _ (geom_sum_le D)
          _ = 9 * C * 9 * 10 ^ D := by ring
      have hhigh : ∑ t ∈ Finset.range L, 10 ^ (D + t) * (9 * C * 9 ^ (D - (D + t))) ≤
          9 * C * 10 ^ L * 10 ^ D := by
        have hfac : ∑ t ∈ Finset.range L, 10 ^ (D + t) * (9 * C * 9 ^ (D - (D + t))) =
            9 * C * 10 ^ D * ∑ t ∈ Finset.range L, 10 ^ t := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Nat.sub_eq_zero_of_le (Nat.le_add_right D t), pow_zero, mul_one, pow_add]
          ring
        rw [hfac]
        calc 9 * C * 10 ^ D * ∑ t ∈ Finset.range L, 10 ^ t
            ≤ 9 * C * 10 ^ D * 10 ^ L := Nat.mul_le_mul_left _ (pow_ten_sum_le L)
          _ = 9 * C * 10 ^ L * 10 ^ D := by ring
      linarith
    exact h1.trans h2
  change 2 * ∑ j ∈ Finset.range (D + L), 10 ^ j * (f j - 10 * f (j + 1)) ≤
    f 0 + 18 * C * (9 + 10 ^ L) * 10 ^ D
  have hmul2 := Nat.mul_le_mul_left 2 hsum_le
  have hEq : 2 * (9 * C * (9 + 10 ^ L) * 10 ^ D) = 18 * C * (9 + 10 ^ L) * 10 ^ D := by ring
  omega

end OMA.R_oeis_a266191_R2_H3_R1_H2_R2
