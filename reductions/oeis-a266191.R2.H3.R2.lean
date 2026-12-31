import OMAReductions.R_oeis_a266191_R2

/-!
# A266191. Seen-ray recurrence R2.H3 from 40% 1-bit zero-bias without midpoint splitting

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R2.H3` (merged PR #344571).
Background credit: @MonMothma1ABY (#392646), @JensFred (#138224),
@AtTheGallows (#240814), and our merged R2.H3.R1 (#400074).
License: Apache 2.0.

This is a direct, single-step alternative to `R2.H3.R1` (#400074) that eliminates the
`d / 2` midpoint split and byte-level cumulative loss completely, while sharply relaxing
both the 1-bit zero-bias threshold (from `49/100` down to `2/5 = 40%`, ten percentage
points below the uniform `50%` baseline) and the error decay rate (from `8^(d-j)` / `9^(d-j)`
up to `12^(d-j)`):
- `H1`: seen-class small-product supply `K * 13^d < #{i < 16^d | P i < 256^d ∧ P i % 4 = u % 4}`
  for already-seen odd `u ∈ terms n` (still exponentially weaker than the empirical `~ c * 16^d`).
- `H2`, `H3`: one-sided 1-bit `40%` (`2/5`) zero-bias after a `0` bit and after a `1` bit,
  with `12^(d - (r - 2) / 8)` additive error, across `2 ≤ r < 8 * (d + Nat.log 256 u + 1) + 2`.

Using the exact integer Perron-Frobenius potential `w r = 11 * f0 r + 6 * f1 r`, each bit
step satisfies `8 * w r ≤ 11 * w (r + 1) + 36 * E`. Iterating 8 bits yields
`w (8 * j + 2) ≤ 13 * w (8 * (j + 1) + 2) + 142 * C * 12^(d - j)` (using `11^8 < 13 * 8^8`).
Telescoping across all `d + Nat.log 256 u + 1` bytes in pure `ℕ` arithmetic (zero `ℝ`, zero
`sorry`, zero `decide +kernel`) forces more than `B` exact fibbinary hits `IsFibbinary (u * P i)`
for `i < 16^d`, hence at least one hit with `B ≤ m`. All three hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R2_H3_R2

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R2
open Classical

/-- Unbounded small-product supply divided by `13^d` in the residue class modulo 4 of an
already-seen odd multiplier `u ∈ terms n`. -/
def H1 : Prop :=
  let P := fun i : ℕ => (a (i + 2) * a (i + 3)).divMaxPow 2
  ∀ u n : ℕ, Odd u → u ∈ terms n → ∀ K : ℕ, ∃ d : ℕ,
    K * 13 ^ d < ((Finset.range (16 ^ d)).filter
      (fun i => P i < 256 ^ d ∧ P i % 4 = u % 4)).card

/-- One-sided 1-bit `40%` (`2/5`) zero-bias after a zero bit for an already-seen odd
multiplier `u ∈ terms n`, with additive error `C * 12^(d - (r - 2) / 8)`. -/
def H2 : Prop :=
  let P := fun i : ℕ => (a (i + 2) * a (i + 3)).divMaxPow 2
  ∀ u n : ℕ, Odd u → u ∈ terms n → ∃ C : ℕ, ∀ d r : ℕ,
    2 ≤ r → r < 8 * (d + Nat.log 256 u + 1) + 2 →
    let S := (Finset.range (16 ^ d)).filter (fun i => P i < 256 ^ d ∧ P i % 4 = u % 4)
    let T := S.filter (fun i => IsFibbinary (u * P i % 2 ^ r) ∧ (u * P i).testBit (r - 1) = false)
    let Z := T.filter (fun i => (u * P i).testBit r = false)
    2 * T.card ≤ 5 * Z.card + C * 12 ^ (d - (r - 2) / 8)

/-- One-sided 1-bit `40%` (`2/5`) zero-bias after a one bit for an already-seen odd
multiplier `u ∈ terms n`, with additive error `C * 12^(d - (r - 2) / 8)`. -/
def H3 : Prop :=
  let P := fun i : ℕ => (a (i + 2) * a (i + 3)).divMaxPow 2
  ∀ u n : ℕ, Odd u → u ∈ terms n → ∃ C : ℕ, ∀ d r : ℕ,
    2 ≤ r → r < 8 * (d + Nat.log 256 u + 1) + 2 →
    let S := (Finset.range (16 ^ d)).filter (fun i => P i < 256 ^ d ∧ P i % 4 = u % 4)
    let T := S.filter (fun i => IsFibbinary (u * P i % 2 ^ r) ∧ (u * P i).testBit (r - 1) = true)
    let Z := T.filter (fun i => (u * P i).testBit r = false)
    2 * T.card ≤ 5 * Z.card + C * 12 ^ (d - (r - 2) / 8)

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

private lemma fib_double (x : ℕ) : IsFibbinary (2 * x) ↔ IsFibbinary x := by
  have h : (2 * x) &&& ((2 * x) >>> 1) = 2 * (x &&& (x >>> 1)) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ i =>
      rw [Nat.testBit_shiftRight, Nat.testBit_succ, Nat.add_succ,
        Nat.testBit_succ, Nat.testBit_succ, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
        Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.testBit_and, Nat.testBit_shiftRight]
  unfold IsFibbinary
  rw [h]
  simp

private lemma fib_scale (x r : ℕ) : IsFibbinary (x * 2 ^ r) ↔ IsFibbinary x := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, ← mul_assoc, mul_comm _ 2, fib_double, ih]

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

private lemma bit_step (S : Finset ℕ) (P : ℕ → ℕ) (v r : ℕ) (hr : 1 ≤ r) :
    (S.filter (fun i => IsFibbinary (v * P i % 2 ^ (r + 1)) ∧ (v * P i).testBit r = false)).card =
      (S.filter (fun i => IsFibbinary (v * P i % 2 ^ r) ∧ (v * P i).testBit (r - 1) = false ∧
        (v * P i).testBit r = false)).card +
      (S.filter (fun i => IsFibbinary (v * P i % 2 ^ r) ∧ (v * P i).testBit (r - 1) = true ∧
        (v * P i).testBit r = false)).card ∧
    (S.filter (fun i => IsFibbinary (v * P i % 2 ^ (r + 1)) ∧ (v * P i).testBit r = true)).card +
      (S.filter (fun i => IsFibbinary (v * P i % 2 ^ r) ∧ (v * P i).testBit (r - 1) = false ∧
        (v * P i).testBit r = false)).card =
      (S.filter (fun i => IsFibbinary (v * P i % 2 ^ r) ∧ (v * P i).testBit (r - 1) = false)).card := by
  constructor
  · have hunion :
        S.filter (fun i => IsFibbinary (v * P i % 2 ^ (r + 1)) ∧ (v * P i).testBit r = false) =
        S.filter (fun i => IsFibbinary (v * P i % 2 ^ r) ∧ (v * P i).testBit (r - 1) = false ∧
          (v * P i).testBit r = false) ∪
        S.filter (fun i => IsFibbinary (v * P i % 2 ^ r) ∧ (v * P i).testBit (r - 1) = true ∧
          (v * P i).testBit r = false) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_union, fib_mod_succ_iff hr]
      cases (v * P i).testBit (r - 1) <;> cases (v * P i).testBit r <;> simp
    have hdisj : Disjoint
        (S.filter (fun i => IsFibbinary (v * P i % 2 ^ r) ∧ (v * P i).testBit (r - 1) = false ∧
          (v * P i).testBit r = false))
        (S.filter (fun i => IsFibbinary (v * P i % 2 ^ r) ∧ (v * P i).testBit (r - 1) = true ∧
          (v * P i).testBit r = false)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1 := (Finset.mem_filter.mp hi1).2.2.1
      have h2 := (Finset.mem_filter.mp hi2).2.2.1
      rw [h1] at h2
      exact Bool.noConfusion h2
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  · have hunion :
        S.filter (fun i => IsFibbinary (v * P i % 2 ^ (r + 1)) ∧ (v * P i).testBit r = true) ∪
        S.filter (fun i => IsFibbinary (v * P i % 2 ^ r) ∧ (v * P i).testBit (r - 1) = false ∧
          (v * P i).testBit r = false) =
        S.filter (fun i => IsFibbinary (v * P i % 2 ^ r) ∧ (v * P i).testBit (r - 1) = false) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_union, fib_mod_succ_iff hr]
      cases (v * P i).testBit (r - 1) <;> cases (v * P i).testBit r <;> simp
    have hdisj : Disjoint
        (S.filter (fun i => IsFibbinary (v * P i % 2 ^ (r + 1)) ∧ (v * P i).testBit r = true))
        (S.filter (fun i => IsFibbinary (v * P i % 2 ^ r) ∧ (v * P i).testBit (r - 1) = false ∧
          (v * P i).testBit r = false)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1 := (Finset.mem_filter.mp hi1).2.2
      have h2 := (Finset.mem_filter.mp hi2).2.2.2
      rw [h1] at h2
      exact Bool.noConfusion h2
    rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma potential_step {a0 a1 b0 b1 z0 z1 E : ℕ}
    (h0 : b0 = z0 + z1) (h1 : b1 + z0 = a0)
    (hb0 : 2 * a0 ≤ 5 * z0 + E) (hb1 : 2 * a1 ≤ 5 * z1 + E) :
    8 * (11 * a0 + 6 * a1) ≤ 11 * (11 * b0 + 6 * b1) + 36 * E := by
  omega

private lemma iterate_potential {w : ℕ → ℕ} {k E : ℕ}
    (hstep : ∀ t : ℕ, t < 8 → 8 * w (k + t) ≤ 11 * w (k + t + 1) + 36 * E) :
    w k ≤ 13 * w (k + 8) + 142 * E := by
  have hind : ∀ m : ℕ, m ≤ 8 →
      8 ^ m * w k + 12 * 8 ^ m * E ≤ 11 ^ m * w (k + m) + 12 * 11 ^ m * E := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := Nat.mul_le_mul_left 8 (ih (by omega))
      have h2 := Nat.mul_le_mul_left (11 ^ m) (hstep m (by omega))
      rw [show k + (m + 1) = k + m + 1 by omega, pow_succ, pow_succ]
      linarith
  have h8 := hind 8 le_rfl
  norm_num at h8
  omega

private lemma start_bits {v P : ℕ} (hv : Odd v) (hmod : P % 4 = v % 4) :
    IsFibbinary (v * P % 4) ∧ (v * P).testBit 1 = false := by
  have hvm : v % 4 = 1 ∨ v % 4 = 3 := by
    have := Nat.odd_iff.mp hv
    omega
  have hprod : (v * P) % 4 = 1 := by
    rw [Nat.mul_mod, hmod]
    rcases hvm with h | h
    · rw [h]
    · rw [h]
  constructor
  · rw [hprod]; unfold IsFibbinary; decide
  · rw [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_one]
    have hdiv : (v * P / 2) % 2 = 0 := by omega
    simp [hdiv]

private lemma geom_sum_le (k : ℕ) :
    ∑ j ∈ Finset.range k, 13 ^ j * 12 ^ (k - j) ≤ 12 * 13 ^ k := by
  have hid : (∑ j ∈ Finset.range k, 13 ^ j * 12 ^ (k - j)) + 12 * 12 ^ k = 12 * 13 ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, pow_zero, one_mul]
      simp_rw [show ∀ j : ℕ, 13 ^ (j + 1) * 12 ^ (k - j) = 13 * (13 ^ j * 12 ^ (k - j)) from
        fun j => by rw [pow_succ']; ring]
      rw [← Finset.mul_sum, pow_succ, pow_succ]
      nlinarith only [congrArg (13 * ·) ih]
  omega

private lemma pow_thirteen_sum_le (L : ℕ) :
    ∑ t ∈ Finset.range L, 13 ^ t ≤ 13 ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma telescope_potential {w g : ℕ → ℕ} {M : ℕ}
    (hstep : ∀ j : ℕ, j < M → w (8 * j + 2) ≤ 13 * w (8 * (j + 1) + 2) + g j) :
    ∀ m : ℕ, m ≤ M → w 2 ≤ 13 ^ m * w (8 * m + 2) + ∑ j ∈ Finset.range m, 13 ^ j * g j := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have h1 := ih (by omega)
    have h2 := Nat.mul_le_mul_left (13 ^ m) (hstep m (by omega))
    rw [Finset.sum_range_succ, pow_succ]
    linarith

end Helpers

/-- `H1`, `H2`, and `H3` imply `OMA.R_oeis_a266191_R2.H3`. -/
theorem main : H1 → H2 → H3 → OMA.R_oeis_a266191_R2.H3 := by
  intro h₁ h₂ h₃ u n hu hmem B
  let P : ℕ → ℕ := fun i => (a (i + 2) * a (i + 3)).divMaxPow 2
  let L := Nat.log 256 u + 1
  obtain ⟨C1, hC1⟩ := h₂ u n hu hmem
  obtain ⟨C2, hC2⟩ := h₃ u n hu hmem
  let C := max C1 C2
  let K := B * 13 ^ L + 13 * C * (12 + 13 ^ L) + 1
  obtain ⟨d, hd⟩ := h₁ u n hu hmem K
  let S := (Finset.range (16 ^ d)).filter (fun i => P i < 256 ^ d ∧ P i % 4 = u % 4)
  change K * 13 ^ d < S.card at hd
  let f0 : ℕ → ℕ := fun r =>
    (S.filter (fun i => IsFibbinary (u * P i % 2 ^ r) ∧ (u * P i).testBit (r - 1) = false)).card
  let f1 : ℕ → ℕ := fun r =>
    (S.filter (fun i => IsFibbinary (u * P i % 2 ^ r) ∧ (u * P i).testBit (r - 1) = true)).card
  let w : ℕ → ℕ := fun r => 11 * f0 r + 6 * f1 r
  have hbyte : ∀ j : ℕ, j < d + L →
      w (8 * j + 2) ≤ 13 * w (8 * (j + 1) + 2) + 142 * C * 12 ^ (d - j) := by
    intro j hj
    let k0 := 8 * j + 2
    let E := C * 12 ^ (d - j)
    have hstep : ∀ t : ℕ, t < 8 → 8 * w (k0 + t) ≤ 11 * w (k0 + t + 1) + 36 * E := by
      intro t ht
      let r := k0 + t
      have hrlo : 2 ≤ r := by dsimp [r, k0]; omega
      have hrhi : r < 8 * (d + L) + 2 := by dsimp [r, k0]; omega
      have hdiv : (r - 2) / 8 = j := by dsimp [r, k0]; omega
      have hE1 : C1 * 12 ^ (d - (r - 2) / 8) ≤ E := by
        rw [hdiv]; exact Nat.mul_le_mul_right _ (le_max_left C1 C2)
      have hE2 : C2 * 12 ^ (d - (r - 2) / 8) ≤ E := by
        rw [hdiv]; exact Nat.mul_le_mul_right _ (le_max_right C1 C2)
      have hb0 : 2 * f0 r ≤ 5 * (S.filter (fun i =>
          IsFibbinary (u * P i % 2 ^ r) ∧ (u * P i).testBit (r - 1) = false ∧
          (u * P i).testBit r = false)).card + E := by
        have hfilt :
            (S.filter (fun i => IsFibbinary (u * P i % 2 ^ r) ∧ (u * P i).testBit (r - 1) = false)).filter
              (fun i => (u * P i).testBit r = false) =
            S.filter (fun i => IsFibbinary (u * P i % 2 ^ r) ∧ (u * P i).testBit (r - 1) = false ∧
              (u * P i).testBit r = false) := by
          ext i; simp only [Finset.mem_filter, and_assoc]
        rw [← hfilt]
        exact (hC1 d r hrlo hrhi).trans (Nat.add_le_add_left hE1 _)
      have hb1 : 2 * f1 r ≤ 5 * (S.filter (fun i =>
          IsFibbinary (u * P i % 2 ^ r) ∧ (u * P i).testBit (r - 1) = true ∧
          (u * P i).testBit r = false)).card + E := by
        have hfilt :
            (S.filter (fun i => IsFibbinary (u * P i % 2 ^ r) ∧ (u * P i).testBit (r - 1) = true)).filter
              (fun i => (u * P i).testBit r = false) =
            S.filter (fun i => IsFibbinary (u * P i % 2 ^ r) ∧ (u * P i).testBit (r - 1) = true ∧
              (u * P i).testBit r = false) := by
          ext i; simp only [Finset.mem_filter, and_assoc]
        rw [← hfilt]
        exact (hC2 d r hrlo hrhi).trans (Nat.add_le_add_left hE2 _)
      obtain ⟨hrec0, hrec1⟩ := bit_step S P u r (by omega)
      exact potential_step hrec0 hrec1 hb0 hb1
    have hiter := iterate_potential hstep
    rw [show k0 + 8 = 8 * (j + 1) + 2 by dsimp [k0]; omega] at hiter
    have hE_eq : 142 * C * 12 ^ (d - j) = 142 * E := by dsimp [E]; ring
    dsimp only [k0] at hiter
    rw [hE_eq]
    exact hiter
  have htele := telescope_potential hbyte (d + L) le_rfl
  have hsum_err : ∑ j ∈ Finset.range (d + L), 13 ^ j * (142 * C * 12 ^ (d - j)) ≤
      142 * C * (12 + 13 ^ L) * 13 ^ d := by
    rw [Finset.sum_range_add]
    have hlow : ∑ j ∈ Finset.range d, 13 ^ j * (142 * C * 12 ^ (d - j)) ≤
        142 * C * 12 * 13 ^ d := by
      have hfac : ∑ j ∈ Finset.range d, 13 ^ j * (142 * C * 12 ^ (d - j)) =
          142 * C * ∑ j ∈ Finset.range d, 13 ^ j * 12 ^ (d - j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfac]
      calc 142 * C * ∑ j ∈ Finset.range d, 13 ^ j * 12 ^ (d - j)
          ≤ 142 * C * (12 * 13 ^ d) := Nat.mul_le_mul_left _ (geom_sum_le d)
        _ = 142 * C * 12 * 13 ^ d := by ring
    have hhigh : ∑ t ∈ Finset.range L, 13 ^ (d + t) * (142 * C * 12 ^ (d - (d + t))) ≤
        142 * C * 13 ^ L * 13 ^ d := by
      have hfac : ∑ t ∈ Finset.range L, 13 ^ (d + t) * (142 * C * 12 ^ (d - (d + t))) =
          142 * C * 13 ^ d * ∑ t ∈ Finset.range L, 13 ^ t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Nat.sub_eq_zero_of_le (Nat.le_add_right d t), pow_zero, mul_one, pow_add]
        ring
      rw [hfac]
      calc 142 * C * 13 ^ d * ∑ t ∈ Finset.range L, 13 ^ t
          ≤ 142 * C * 13 ^ d * 13 ^ L := Nat.mul_le_mul_left _ (pow_thirteen_sum_le L)
        _ = 142 * C * 13 ^ L * 13 ^ d := by ring
    linarith
  have hw2 : w 2 = 11 * S.card := by
    have hf0_2 : f0 2 = S.card := by
      unfold f0
      rw [Finset.filter_true_of_mem]
      intro i hi
      have hmod : P i % 4 = u % 4 := (Finset.mem_filter.mp hi).2.2
      simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using start_bits hu hmod
    have hf1_2 : f1 2 = 0 := by
      unfold f1
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi hcond
      have hmod : P i % 4 = u % 4 := (Finset.mem_filter.mp hi).2.2
      have h0 := (start_bits hu hmod).2
      have h1 := hcond.2
      rw [show (2 : ℕ) - 1 = 1 by decide] at h1
      rw [h0] at h1
      exact Bool.noConfusion h1
    dsimp only [w]
    rw [hf0_2, hf1_2]
    ring
  let M := 8 * (d + L) + 2
  let Hits := S.filter (fun i => IsFibbinary (u * P i))
  have hmod_exact : ∀ i ∈ S, u * P i % 2 ^ M = u * P i := by
    intro i hi
    have hPi : P i < 256 ^ d := (Finset.mem_filter.mp hi).2.1
    have hu_lt : u < 256 ^ L := Nat.lt_pow_succ_log_self (by decide : 1 < 256) u
    have hmul : u * P i < 256 ^ (d + L) := by
      rw [pow_add, mul_comm (256 ^ d)]
      exact Nat.mul_lt_mul'' hu_lt hPi
    have hpow : 2 ^ M = 4 * 256 ^ (d + L) := by
      dsimp only [M]
      rw [pow_add, pow_mul, show (2 : ℕ) ^ 8 = 256 by decide, show (2 : ℕ) ^ 2 = 4 by decide]
      ring
    exact Nat.mod_eq_of_lt (by omega)
  have htop_le : w M ≤ 11 * Hits.card := by
    have hunion :
        S.filter (fun i => IsFibbinary (u * P i % 2 ^ M) ∧ (u * P i).testBit (M - 1) = false) ∪
        S.filter (fun i => IsFibbinary (u * P i % 2 ^ M) ∧ (u * P i).testBit (M - 1) = true) =
        Hits := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Hits]
      constructor
      · rintro (⟨hi, hf, _⟩ | ⟨hi, hf, _⟩)
        · exact ⟨hi, by rwa [hmod_exact i hi] at hf⟩
        · exact ⟨hi, by rwa [hmod_exact i hi] at hf⟩
      · rintro ⟨hi, hf⟩
        rw [← hmod_exact i hi] at hf
        cases hb : (u * P i).testBit (M - 1)
        · exact Or.inl ⟨hi, hf, rfl⟩
        · exact Or.inr ⟨hi, hf, rfl⟩
    have hdisj : Disjoint
        (S.filter (fun i => IsFibbinary (u * P i % 2 ^ M) ∧ (u * P i).testBit (M - 1) = false))
        (S.filter (fun i => IsFibbinary (u * P i % 2 ^ M) ∧ (u * P i).testBit (M - 1) = true)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1 := (Finset.mem_filter.mp hi1).2.2
      have h2 := (Finset.mem_filter.mp hi2).2.2
      rw [h1] at h2
      exact Bool.noConfusion h2
    have hsum : f0 M + f1 M = Hits.card := by
      dsimp only [f0, f1]
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    dsimp only [w]
    omega
  have hmain : 11 * S.card ≤ 13 ^ (d + L) * (11 * Hits.card) + 142 * C * (12 + 13 ^ L) * 13 ^ d := by
    have h1 : w 2 ≤ 13 ^ (d + L) * (11 * Hits.card) +
        ∑ j ∈ Finset.range (d + L), 13 ^ j * (142 * C * 12 ^ (d - j)) :=
      htele.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ htop_le) _)
    rw [hw2] at h1
    exact h1.trans (Nat.add_le_add_left hsum_err _)
  have hB_lt : B < Hits.card := by
    by_contra! hle
    have h1 : 13 ^ (d + L) * (11 * Hits.card) ≤ 13 ^ (d + L) * (11 * B) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 11 hle)
    have hpow : 13 ^ (d + L) = 13 ^ d * 13 ^ L := pow_add 13 d L
    have hK : 11 * K * 13 ^ d < 11 * S.card := by
      rw [mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left hd (by decide)
    have hbound : 11 * S.card ≤ 11 * K * 13 ^ d := by
      have hC_le : 142 * C * (12 + 13 ^ L) ≤ 143 * C * (12 + 13 ^ L) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      calc 11 * S.card
          ≤ 13 ^ (d + L) * (11 * B) + 142 * C * (12 + 13 ^ L) * 13 ^ d := by omega
        _ = (11 * B * 13 ^ L + 142 * C * (12 + 13 ^ L)) * 13 ^ d := by rw [hpow]; ring
        _ ≤ (11 * B * 13 ^ L + 143 * C * (12 + 13 ^ L) + 11) * 13 ^ d := by
            apply Nat.mul_le_mul_right
            omega
        _ = 11 * K * 13 ^ d := by dsimp only [K]; ring
    omega
  have hnot_sub : ¬ (Hits ⊆ Finset.range B) := by
    intro hsub
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    omega
  obtain ⟨m, hmHits, hmNot⟩ := Finset.not_subset.mp hnot_sub
  have hmB : B ≤ m := by
    have := Finset.mem_range.not.mp hmNot
    omega
  have hfib_uP : IsFibbinary (u * P m) := (Finset.mem_filter.mp hmHits).2
  refine ⟨m, hmB, ?_⟩
  rw [terms_getLastD, terms_dropLast_getLastD]
  have hpow := Nat.pow_padicValNat_mul_divMaxPow 2 (a (m + 2) * a (m + 3))
  have hmul : u * a (m + 3) * a (m + 2) =
      u * P m * 2 ^ padicValNat 2 (a (m + 2) * a (m + 3)) := by
    dsimp only [P]
    calc u * a (m + 3) * a (m + 2)
        = u * (a (m + 2) * a (m + 3)) := by ring
      _ = u * (2 ^ padicValNat 2 (a (m + 2) * a (m + 3)) * (a (m + 2) * a (m + 3)).divMaxPow 2) := by
          rw [hpow]
      _ = u * (a (m + 2) * a (m + 3)).divMaxPow 2 * 2 ^ padicValNat 2 (a (m + 2) * a (m + 3)) := by
          ring
  rw [hmul, fib_scale]
  exact hfib_uP

end OMA.R_oeis_a266191_R2_H3_R2
