import OMAReductions.R_oeis_a266191_R1_H2_R1

/-!
# A266191. Shifted-copy closure R1.H2.R1.H1 from seen-class supply and sparse 1-bit zero-bias

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R1_H2_R1.H1` (merged PR #400984).
Background credit: @MonMothma1ABY (#392646), @JensFred (#138224),
@AtTheGallows (#240814), and our merged R2 (#344571) and R2.H3.R1 (#400074).
License: Apache 2.0.

We reduce `R1.H2.R1.H1` (existence of arbitrarily long shifted copies `(2^k + 1) * x` of
every observed odd value `x`) to seen-class small-product supply and two one-sided 1-bit
`49/100` zero-bias hypotheses restricted strictly to sparse shifted copies `(2^(B+2) + 1) * x`
of already-observed odd `x`, with relaxed `9^(d - (r - 2) / 8)` additive error in pure `ℕ`
arithmetic (zero `ℝ`, zero `sorry`, zero `decide +kernel`).

Using the exact integer Fibonacci Perron-Frobenius potential `w m = 100 * f0 m + 61 * f1 m`,
each bit step satisfies `4 * w m ≤ 5 * w (m + 1) + 7 * E`. Iterating 8 times gives
`w (8 * j + 2) ≤ 10 * w (8 * (j + 1) + 2) + 35 * C * 9^(d - j)`. Telescoping across all
`d + (Nat.log 256 v + 1)` bytes for `v = (2^(B + 2) + 1) * x` (so `4 * 256^(d + L) > v * 256^d`)
yields `100 * S.card ≤ 10^(d + L) * (100 * F) + 35 * C * (9 + 10^L) * 10^d`, where `F` counts
exact fibbinary hits `IsFibbinary (v * P i)`. Choosing `K` large enough in `H1` forces `v < F`,
and greedy pigeonhole (`force_hit`) forces `v ∈ terms (16^d)`. All three hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R1_H2_R1_H1_R1

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R1_H2_R1
open Classical

/-- Unbounded small-product supply divided by `10^d` in the residue class modulo 4
of any already-observed odd value `x`. -/
def H1 : Prop :=
  let P := fun i : ℕ => (a (i + 2) * a (i + 3)).divMaxPow 2
  ∀ x : ℕ, Odd x → (∃ i : ℕ, 1 ≤ i ∧ a i = x) → ∀ K : ℕ, ∃ d : ℕ,
    K * 10 ^ d < ((Finset.range (16 ^ d)).filter (fun i => P i < 256 ^ d ∧ P i % 4 = x % 4)).card

/-- One-sided 1-bit `49/100` zero-bias after a `0` bit, restricted to sparse shifted copies
`v = (2^(B + 2) + 1) * x` of already-observed odd `x`, with `9^(d - (r - 2) / 8)` error. -/
def H2 : Prop :=
  let P := fun i : ℕ => (a (i + 2) * a (i + 3)).divMaxPow 2
  ∀ x B : ℕ, Odd x → (∃ i : ℕ, 1 ≤ i ∧ a i = x) →
    let v := (2 ^ (B + 2) + 1) * x
    ∃ C : ℕ, ∀ d r : ℕ, 2 ≤ r → r < 8 * (d + (Nat.log 256 v + 1)) + 2 →
      let S := (Finset.range (16 ^ d)).filter (fun i => P i < 256 ^ d ∧ P i % 4 = x % 4)
      let T := S.filter (fun i => IsFibbinary (v * P i % 2 ^ r) ∧ (v * P i).testBit (r - 1) = false)
      let Z := T.filter (fun i => (v * P i).testBit r = false)
      49 * T.card ≤ 100 * Z.card + C * 9 ^ (d - (r - 2) / 8)

/-- One-sided 1-bit `49/100` zero-bias after a `1` bit, restricted to sparse shifted copies
`v = (2^(B + 2) + 1) * x` of already-observed odd `x`, with `9^(d - (r - 2) / 8)` error. -/
def H3 : Prop :=
  let P := fun i : ℕ => (a (i + 2) * a (i + 3)).divMaxPow 2
  ∀ x B : ℕ, Odd x → (∃ i : ℕ, 1 ≤ i ∧ a i = x) →
    let v := (2 ^ (B + 2) + 1) * x
    ∃ C : ℕ, ∀ d r : ℕ, 2 ≤ r → r < 8 * (d + (Nat.log 256 v + 1)) + 2 →
      let S := (Finset.range (16 ^ d)).filter (fun i => P i < 256 ^ d ∧ P i % 4 = x % 4)
      let T := S.filter (fun i => IsFibbinary (v * P i % 2 ^ r) ∧ (v * P i).testBit (r - 1) = true)
      let Z := T.filter (fun i => (v * P i).testBit r = false)
      49 * T.card ≤ 100 * Z.card + C * 9 ^ (d - (r - 2) / 8)

section Helpers

private lemma fib_add_iff {x y r : ℕ} (hr : 1 ≤ r) (hx : x < 2 ^ r) :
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
  · intro h
    have hb := (fib_bits _).mp h
    refine ⟨(fib_bits _).mpr fun i => ?_, (fib_bits _).mpr fun i => ?_, ?_⟩
    · by_cases hi : i + 1 < r
      · rw [← low i (by omega), ← low (i + 1) hi]
        exact hb i
      · have hx0 : x.testBit (i + 1) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [hx0, Bool.and_false]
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
  have hxlast : (x % 2 ^ r).testBit (r - 1) = x.testBit (r - 1) := by
    rw [Nat.testBit_mod_two_pow]
    have hlt : r - 1 < r := by omega
    simp [hlt]
  rw [hsplit, fib_add_iff hr (Nat.mod_lt _ (by positivity)), hxlast, hb0]
  tauto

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
      intro i h1 h2
      have hb1 := (Finset.mem_filter.mp h1).2.2.1
      have hb2 := (Finset.mem_filter.mp h2).2.2.1
      rw [hb1] at hb2
      exact Bool.false_ne_true hb2
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  · have hunion :
        S.filter (fun i => IsFibbinary (v * P i % 2 ^ r) ∧ (v * P i).testBit (r - 1) = false) =
        S.filter (fun i => IsFibbinary (v * P i % 2 ^ (r + 1)) ∧ (v * P i).testBit r = true) ∪
        S.filter (fun i => IsFibbinary (v * P i % 2 ^ r) ∧ (v * P i).testBit (r - 1) = false ∧
          (v * P i).testBit r = false) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_union, fib_mod_succ_iff hr]
      cases (v * P i).testBit (r - 1) <;> cases (v * P i).testBit r <;> simp
    have hdisj : Disjoint
        (S.filter (fun i => IsFibbinary (v * P i % 2 ^ (r + 1)) ∧ (v * P i).testBit r = true))
        (S.filter (fun i => IsFibbinary (v * P i % 2 ^ r) ∧ (v * P i).testBit (r - 1) = false ∧
          (v * P i).testBit r = false)) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have hb1 := (Finset.mem_filter.mp h1).2.2
      have hb2 := (Finset.mem_filter.mp h2).2.2.2
      rw [hb1] at hb2
      exact Bool.noConfusion hb2
    rw [hunion, Finset.card_union_of_disjoint hdisj]

private lemma potential_step {a0 a1 z0 z1 b0 b1 E : ℕ}
    (hb0 : b0 = z0 + z1) (hb1 : b1 + z0 = a0)
    (h0 : 49 * a0 ≤ 100 * z0 + E) (h1 : 49 * a1 ≤ 100 * z1 + E) :
    4 * (100 * a0 + 61 * a1) ≤ 5 * (100 * b0 + 61 * b1) + 7 * E := by
  omega

private lemma iterate_potential {w : ℕ → ℕ} {k0 E : ℕ}
    (hstep : ∀ s : ℕ, s < 8 → 4 * w (k0 + s) ≤ 5 * w (k0 + s + 1) + 7 * E) :
    4 ^ 8 * w k0 ≤ 5 ^ 8 * w (k0 + 8) + 7 * (5 ^ 8 - 4 ^ 8) * E := by
  have haux : ∀ m : ℕ, m ≤ 8 →
      4 ^ m * w k0 ≤ 5 ^ m * w (k0 + m) + 7 * (5 ^ m - 4 ^ m) * E := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hstep m (by omega)
      have hpow : 4 ^ m ≤ 5 ^ m := Nat.pow_le_pow_left (by decide) m
      have hpow' : 4 ^ (m + 1) ≤ 5 ^ (m + 1) := Nat.pow_le_pow_left (by decide) (m + 1)
      have h41 := Nat.mul_le_mul_left 4 h1
      have h52 := Nat.mul_le_mul_left (5 ^ m) h2
      have hsub : 4 * (5 ^ m - 4 ^ m) + 5 ^ m = 5 ^ (m + 1) - 4 ^ (m + 1) := by
        rw [pow_succ', pow_succ']
        omega
      calc 4 ^ (m + 1) * w k0
          = 4 * (4 ^ m * w k0) := by rw [pow_succ']; ring
        _ ≤ 4 * (5 ^ m * w (k0 + m) + 7 * (5 ^ m - 4 ^ m) * E) := h41
        _ = 5 ^ m * (4 * w (k0 + m)) + 4 * (7 * (5 ^ m - 4 ^ m) * E) := by ring
        _ ≤ 5 ^ m * (5 * w (k0 + m + 1) + 7 * E) + 4 * (7 * (5 ^ m - 4 ^ m) * E) :=
            Nat.add_le_add_right h52 _
        _ = 5 ^ (m + 1) * w (k0 + (m + 1)) + 7 * (4 * (5 ^ m - 4 ^ m) + 5 ^ m) * E := by
            rw [pow_succ', show k0 + m + 1 = k0 + (m + 1) by omega]; ring
        _ = 5 ^ (m + 1) * w (k0 + (m + 1)) + 7 * (5 ^ (m + 1) - 4 ^ (m + 1)) * E := by
            rw [hsub]
  exact haux 8 le_rfl

private lemma start_bits {v P : ℕ} (hv : Odd v) (hmod : P % 4 = v % 4) :
    IsFibbinary (v * P % 4) ∧ (v * P).testBit 1 = false := by
  have hvo := Nat.odd_iff.mp hv
  have h1 : (v * P) % 4 = 1 := by
    rw [Nat.mul_mod, hmod]
    rcases (show v % 4 = 1 ∨ v % 4 = 3 by omega) with h | h
    · rw [h]
    · rw [h]
  refine ⟨?_, ?_⟩
  · rw [h1]; unfold IsFibbinary; decide
  · rw [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_one]
    have hdiv : (v * P / 2) % 2 = 0 := by omega
    simp [hdiv]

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

private lemma telescope_potential {w g : ℕ → ℕ} {M : ℕ}
    (hstep : ∀ j : ℕ, j < M → w (8 * j + 2) ≤ 10 * w (8 * (j + 1) + 2) + g j) :
    ∀ m : ℕ, m ≤ M → w 2 ≤ 10 ^ m * w (8 * m + 2) + ∑ j ∈ Finset.range m, 10 ^ j * g j := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have h1 := ih (by omega)
    have h2 := Nat.mul_le_mul_left (10 ^ m) (hstep m (by omega))
    rw [Finset.sum_range_succ, pow_succ]
    linarith

private lemma last_append (L : List ℕ) (x : ℕ) :
    (L ++ [x]).getLastD 0 = x ∧ (L ++ [x]).dropLast.getLastD 0 = L.getLastD 0 := by
  constructor
  · cases L <;> simp [List.getLastD]
  · simp

private lemma stable {n m : ℕ} (hle : n ≤ m) : terms n <+: terms m := by
  induction hle with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (List.prefix_append _ _)

private lemma len (n : ℕ) : (terms n).length = n + 3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

private lemma at_index {n i : ℕ} (hi : i < (terms n).length) : a (i + 1) = (terms n)[i] := by
  simp only [a, Nat.add_sub_cancel]
  have hi' : i < (terms i).length := by rw [len]; omega
  rw [List.getD_eq_getElem _ _ hi']
  rcases le_total n i with h | h
  · exact ((stable h).getElem hi).symm
  · exact (stable h).getElem hi'

private lemma occurs {x n : ℕ} (h : x ∈ terms n) : ∃ i : ℕ, 1 ≤ i ∧ a i = x := by
  obtain ⟨i, hi, hx⟩ := List.mem_iff_getElem.mp h
  exact ⟨i + 1, by omega, (at_index hi).trans hx⟩

private lemma a_next (n : ℕ) : a (n + 4) = next (terms n) := by
  have hi : n + 3 < (terms (n + 1)).length := by rw [len]; omega
  have h := at_index hi
  refine h.trans ?_
  simp [terms, len]

private lemma two : a 2 = 2 := at_index (n := 0) (i := 1) (by decide)
private lemma three : a 3 = 3 := at_index (n := 0) (i := 2) (by decide)

private lemma tail_values (n : ℕ) :
    (terms n).getLastD 0 = a (n + 3) ∧ (terms n).dropLast.getLastD 0 = a (n + 2) := by
  induction n with
  | zero => rw [two, three]; exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [terms, (last_append _ _).1, (last_append _ _).2, ih.1]
    exact ⟨(a_next n).symm, rfl⟩

private lemma mem_index {i n : ℕ} (h : i < n + 3) : a (i + 1) ∈ terms n := by
  have hi : i < (terms n).length := by rwa [len]
  rw [at_index hi]
  exact List.getElem_mem hi

private lemma winner {i k : ℕ} (hk : 0 < k) (hm : k ∉ terms i)
    (hf : IsFibbinary (k * (a (i + 2) * a (i + 3)))) :
    a (i + 4) ∉ terms i ∧ a (i + 4) ≤ k := by
  let S := {v : ℕ | 0 < v ∧ v ∉ terms i ∧
    IsFibbinary (v * (terms i).getLastD 0 * (terms i).dropLast.getLastD 0)}
  have hv : k ∈ S := by
    refine ⟨hk, hm, ?_⟩
    rwa [(tail_values i).1, (tail_values i).2, mul_assoc, mul_comm (a (i + 3))]
  rw [a_next]
  exact ⟨(Nat.sInf_mem (show S.Nonempty from ⟨k, hv⟩)).2.1, Nat.sInf_le hv⟩

private lemma force_hit {N k : ℕ} (hk : 0 < k)
    (h : k < ((Finset.range N).filter (fun i =>
      IsFibbinary (k * (a (i + 2) * a (i + 3))))).card) : k ∈ terms N := by
  by_contra hmiss
  let S := (Finset.range N).filter (fun i =>
    IsFibbinary (k * (a (i + 2) * a (i + 3))))
  have small (i : ℕ) (hi : i ∈ S) : a (i + 4) ∉ terms i ∧ a (i + 4) < k := by
    obtain ⟨hi, hf⟩ := Finset.mem_filter.mp hi
    have ht := Finset.mem_range.mp hi
    obtain ⟨h₁, h₂⟩ := winner hk (fun hm => hmiss ((stable ht.le).subset hm)) hf
    exact ⟨h₁, lt_of_le_of_ne h₂ (fun e => hmiss (e ▸ mem_index (i := i + 3) (by omega)))⟩
  have hb : S.card ≤ (Finset.range k).card := by
    apply Finset.card_le_card_of_injOn (fun i => a (i + 4))
    · intro i hi
      exact Finset.mem_range.mpr (small i hi).2
    · intro i hi j hj he
      change a (i + 4) = a (j + 4) at he
      by_contra hne
      rcases lt_or_gt_of_ne hne with hl | hl
      · exact (small j hj).1 (he ▸ mem_index (i := i + 3) (by omega))
      · exact (small i hi).1 (he.symm ▸ mem_index (i := j + 3) (by omega))
  rw [Finset.card_range] at hb
  exact h.not_ge hb

end Helpers

/-- `H1`, `H2`, and `H3` imply `OMA.R_oeis_a266191_R1_H2_R1.H1`. -/
theorem main : H1 → H2 → H3 → OMA.R_oeis_a266191_R1_H2_R1.H1 := by
  intro hsup h0 h1 x hx hseen B
  let k := B + 2
  let v := (2 ^ k + 1) * x
  have hv_odd : Odd v := by
    have he : Even (2 ^ k) := even_two.pow_of_ne_zero (by unfold k; omega)
    exact (he.add_odd (by decide : Odd 1)).mul hx
  have hv_mod : v % 4 = x % 4 := by
    have h4 : 4 ∣ 2 ^ k := by
      have hpow : 2 ^ 2 ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by unfold k; omega)
      simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using hpow
    obtain ⟨q, hq⟩ := h4
    unfold v
    rw [hq, show (4 * q + 1) * x = 4 * (q * x) + x by ring, Nat.mul_add_mod]
  obtain ⟨C1, hC1⟩ := h0 x B hx hseen
  obtain ⟨C2, hC2⟩ := h1 x B hx hseen
  let C := max C1 C2
  let L := Nat.log 256 v + 1
  let K := v * 10 ^ L + 35 * C * (9 + 10 ^ L) + 1
  obtain ⟨d, hd⟩ := hsup x hx hseen K
  dsimp only at hd hC1 hC2
  let P := fun i : ℕ => (a (i + 2) * a (i + 3)).divMaxPow 2
  let S := (Finset.range (16 ^ d)).filter (fun i => P i < 256 ^ d ∧ P i % 4 = x % 4)
  let f0 := fun m : ℕ => (S.filter (fun i =>
    IsFibbinary (v * P i % 2 ^ m) ∧ (v * P i).testBit (m - 1) = false)).card
  let f1 := fun m : ℕ => (S.filter (fun i =>
    IsFibbinary (v * P i % 2 ^ m) ∧ (v * P i).testBit (m - 1) = true)).card
  let w := fun m : ℕ => 100 * f0 m + 61 * f1 m
  have hbyte : ∀ j : ℕ, j < d + L →
      w (8 * j + 2) ≤ 10 * w (8 * (j + 1) + 2) + 35 * C * 9 ^ (d - j) := by
    intro j hj
    let k0 := 8 * j + 2
    let E := C * 9 ^ (d - j)
    have hstep : ∀ s : ℕ, s < 8 → 4 * w (k0 + s) ≤ 5 * w (k0 + s + 1) + 7 * E := by
      intro s hs
      let r := k0 + s
      have hrlo : 2 ≤ r := by dsimp [r, k0]; omega
      have hrhi : r < 8 * (d + L) + 2 := by dsimp [r, k0]; omega
      have hdiv : (r - 2) / 8 = j := by dsimp [r, k0]; omega
      have hE1 : C1 * 9 ^ (d - (r - 2) / 8) ≤ E := by
        rw [hdiv]; exact Nat.mul_le_mul_right _ (le_max_left C1 C2)
      have hE2 : C2 * 9 ^ (d - (r - 2) / 8) ≤ E := by
        rw [hdiv]; exact Nat.mul_le_mul_right _ (le_max_right C1 C2)
      have hb0 : 49 * f0 r ≤ 100 * (S.filter (fun i =>
          IsFibbinary (v * P i % 2 ^ r) ∧ (v * P i).testBit (r - 1) = false ∧
          (v * P i).testBit r = false)).card + E := by
        have hfilt :
            (S.filter (fun i => IsFibbinary (v * P i % 2 ^ r) ∧ (v * P i).testBit (r - 1) = false)).filter
              (fun i => (v * P i).testBit r = false) =
            S.filter (fun i => IsFibbinary (v * P i % 2 ^ r) ∧ (v * P i).testBit (r - 1) = false ∧
              (v * P i).testBit r = false) := by
          ext i; simp only [Finset.mem_filter, and_assoc]
        rw [← hfilt]
        exact (hC1 d r hrlo hrhi).trans (Nat.add_le_add_left hE1 _)
      have hb1 : 49 * f1 r ≤ 100 * (S.filter (fun i =>
          IsFibbinary (v * P i % 2 ^ r) ∧ (v * P i).testBit (r - 1) = true ∧
          (v * P i).testBit r = false)).card + E := by
        have hfilt :
            (S.filter (fun i => IsFibbinary (v * P i % 2 ^ r) ∧ (v * P i).testBit (r - 1) = true)).filter
              (fun i => (v * P i).testBit r = false) =
            S.filter (fun i => IsFibbinary (v * P i % 2 ^ r) ∧ (v * P i).testBit (r - 1) = true ∧
              (v * P i).testBit r = false) := by
          ext i; simp only [Finset.mem_filter, and_assoc]
        rw [← hfilt]
        exact (hC2 d r hrlo hrhi).trans (Nat.add_le_add_left hE2 _)
      obtain ⟨hrec0, hrec1⟩ := bit_step S P v r (by omega)
      exact potential_step hrec0 hrec1 hb0 hb1
    have hiter := iterate_potential hstep
    rw [show k0 + 8 = 8 * (j + 1) + 2 by dsimp [k0]; omega] at hiter
    norm_num at hiter
    have hE_eq : 35 * C * 9 ^ (d - j) = 35 * E := by dsimp [E]; ring
    dsimp only [k0] at hiter
    rw [hE_eq]
    omega
  have htele := telescope_potential hbyte (d + L) le_rfl
  have hsum_err : ∑ j ∈ Finset.range (d + L), 10 ^ j * (35 * C * 9 ^ (d - j)) ≤
      35 * C * (9 + 10 ^ L) * 10 ^ d := by
    rw [Finset.sum_range_add]
    have hlow : ∑ j ∈ Finset.range d, 10 ^ j * (35 * C * 9 ^ (d - j)) ≤
        35 * C * 9 * 10 ^ d := by
      have hfac : ∑ j ∈ Finset.range d, 10 ^ j * (35 * C * 9 ^ (d - j)) =
          35 * C * ∑ j ∈ Finset.range d, 10 ^ j * 9 ^ (d - j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfac]
      calc 35 * C * ∑ j ∈ Finset.range d, 10 ^ j * 9 ^ (d - j)
          ≤ 35 * C * (9 * 10 ^ d) := Nat.mul_le_mul_left _ (geom_sum_le d)
        _ = 35 * C * 9 * 10 ^ d := by ring
    have hhigh : ∑ t ∈ Finset.range L, 10 ^ (d + t) * (35 * C * 9 ^ (d - (d + t))) ≤
        35 * C * 10 ^ L * 10 ^ d := by
      have hfac : ∑ t ∈ Finset.range L, 10 ^ (d + t) * (35 * C * 9 ^ (d - (d + t))) =
          35 * C * 10 ^ d * ∑ t ∈ Finset.range L, 10 ^ t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Nat.sub_eq_zero_of_le (Nat.le_add_right d t), pow_zero, mul_one, pow_add]
        ring
      rw [hfac]
      calc 35 * C * 10 ^ d * ∑ t ∈ Finset.range L, 10 ^ t
          ≤ 35 * C * 10 ^ d * 10 ^ L := Nat.mul_le_mul_left _ (pow_ten_sum_le L)
        _ = 35 * C * 10 ^ L * 10 ^ d := by ring
    linarith
  have hw2 : w 2 = 100 * S.card := by
    have hf0_2 : f0 2 = S.card := by
      unfold f0
      rw [Finset.filter_true_of_mem]
      intro i hi
      have hmod : P i % 4 = v % 4 := by
        rw [hv_mod]
        exact (Finset.mem_filter.mp hi).2.2
      simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using start_bits hv_odd hmod
    have hf1_2 : f1 2 = 0 := by
      unfold f1
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi hbad
      have hmod : P i % 4 = v % 4 := by
        rw [hv_mod]
        exact (Finset.mem_filter.mp hi).2.2
      have hfalse := (start_bits hv_odd hmod).2
      rw [hfalse] at hbad
      exact Bool.false_ne_true hbad.2
    unfold w
    rw [hf0_2, hf1_2, mul_zero, add_zero]
  let F := ((Finset.range (16 ^ d)).filter (fun i =>
    IsFibbinary (v * (a (i + 2) * a (i + 3))))).card
  have hw_top : w (8 * (d + L) + 2) ≤ 100 * F := by
    let A0 := S.filter (fun i =>
      IsFibbinary (v * P i % 2 ^ (8 * (d + L) + 2)) ∧ (v * P i).testBit (8 * (d + L) + 1) = false)
    let A1 := S.filter (fun i =>
      IsFibbinary (v * P i % 2 ^ (8 * (d + L) + 2)) ∧ (v * P i).testBit (8 * (d + L) + 1) = true)
    let Full := (Finset.range (16 ^ d)).filter (fun i =>
      IsFibbinary (v * (a (i + 2) * a (i + 3))))
    have hdisj : Disjoint A0 A1 := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have hb1 := (Finset.mem_filter.mp h1).2.2
      have hb2 := (Finset.mem_filter.mp h2).2.2
      rw [hb1] at hb2
      exact Bool.false_ne_true hb2
    have hsub : A0 ∪ A1 ⊆ Full := by
      intro i hi
      have hmem : i ∈ S ∧ IsFibbinary (v * P i % 2 ^ (8 * (d + L) + 2)) := by
        rcases Finset.mem_union.mp hi with h1 | h2
        · exact ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h1).2.1⟩
        · exact ⟨(Finset.mem_filter.mp h2).1, (Finset.mem_filter.mp h2).2.1⟩
      obtain ⟨hiS, hfib_mod⟩ := hmem
      obtain ⟨hi_rng, hPlt, _⟩ := Finset.mem_filter.mp hiS
      have hv_lt : v < 256 ^ L := Nat.lt_pow_succ_log_self (by decide) v
      have hprod_lt : v * P i < 2 ^ (8 * (d + L) + 2) := by
        have hpow_eq : 2 ^ (8 * (d + L) + 2) = 4 * 256 ^ (d + L) := by
          rw [pow_add, pow_mul, show (2 : ℕ) ^ 8 = 256 by decide, show (2 : ℕ) ^ 2 = 4 by decide]
          ring
        rw [hpow_eq, pow_add]
        have hmul : v * P i < 256 ^ L * 256 ^ d := Nat.mul_lt_mul'' hv_lt hPlt
        nlinarith
      rw [Nat.mod_eq_of_lt hprod_lt] at hfib_mod
      have hfib_full : IsFibbinary (v * (a (i + 2) * a (i + 3))) := by
        have hsp := Nat.pow_padicValNat_mul_divMaxPow 2 (a (i + 2) * a (i + 3))
        have heq : v * (a (i + 2) * a (i + 3)) =
            (v * P i) * 2 ^ padicValNat 2 (a (i + 2) * a (i + 3)) := by
          dsimp only [P]
          conv_lhs => rw [← hsp]
          ring
        rw [heq, fib_scale]
        exact hfib_mod
      exact Finset.mem_filter.mpr ⟨hi_rng, hfib_full⟩
    have hcard_sum : f0 (8 * (d + L) + 2) + f1 (8 * (d + L) + 2) ≤ F := by
      change A0.card + A1.card ≤ Full.card
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hsub
    unfold w
    omega
  have h100 : 100 * S.card ≤ 10 ^ (d + L) * (100 * F) + 35 * C * (9 + 10 ^ L) * 10 ^ d := by
    calc 100 * S.card = w 2 := hw2.symm
      _ ≤ 10 ^ (d + L) * w (8 * (d + L) + 2) +
            ∑ j ∈ Finset.range (d + L), 10 ^ j * (35 * C * 9 ^ (d - j)) := htele
      _ ≤ 10 ^ (d + L) * (100 * F) + 35 * C * (9 + 10 ^ L) * 10 ^ d :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hw_top) hsum_err
  have hv_lt_F : v < F := by
    by_contra! hFle
    have hbound : 100 * S.card ≤ 100 * (K * 10 ^ d) := by
      have h1 : 10 ^ (d + L) * (100 * F) ≤ 100 * (v * 10 ^ L * 10 ^ d) := by
        rw [pow_add]
        have := Nat.mul_le_mul_left (10 ^ d * 10 ^ L * 100) hFle
        linarith
      have hK : K * 10 ^ d = v * 10 ^ L * 10 ^ d + 35 * C * (9 + 10 ^ L) * 10 ^ d + 10 ^ d := by
        dsimp only [K]; ring
      rw [hK]
      have h2 : 35 * C * (9 + 10 ^ L) * 10 ^ d ≤ 100 * (35 * C * (9 + 10 ^ L) * 10 ^ d) :=
        Nat.le_mul_of_pos_left _ (by decide)
      calc 100 * S.card
          ≤ 10 ^ (d + L) * (100 * F) + 35 * C * (9 + 10 ^ L) * 10 ^ d := h100
        _ ≤ 100 * (v * 10 ^ L * 10 ^ d) + 100 * (35 * C * (9 + 10 ^ L) * 10 ^ d) :=
            Nat.add_le_add h1 h2
        _ ≤ 100 * (v * 10 ^ L * 10 ^ d + 35 * C * (9 + 10 ^ L) * 10 ^ d + 10 ^ d) := by
            have : 100 * (v * 10 ^ L * 10 ^ d + 35 * C * (9 + 10 ^ L) * 10 ^ d + 10 ^ d) =
              100 * (v * 10 ^ L * 10 ^ d) + 100 * (35 * C * (9 + 10 ^ L) * 10 ^ d) + 100 * 10 ^ d := by ring
            rw [this]
            exact Nat.le_add_right _ _
    have : S.card ≤ K * 10 ^ d := by omega
    exact hd.not_ge this
  have hmem : v ∈ terms (16 ^ d) := force_hit hv_odd.pos hv_lt_F
  obtain ⟨i, hi, hia⟩ := occurs hmem
  exact ⟨k, i, by unfold k; omega, hi, hia⟩

end OMA.R_oeis_a266191_R1_H2_R1_H1_R1
