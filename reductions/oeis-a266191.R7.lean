import OMAStatements.S_oeis_a266191
import Mathlib

/-!
# A266191. Two-hypothesis analytic root reduction to 10^d supply and 25% 1-bit `11`-collision bound

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.S_oeis_a266191.main` (the full permutation conjecture).
Background credit: @JensFred (#138224), @AtTheGallows (#240814), @MonMothma1ABY (#392646),
and our merged R2 (#344571), R1.H1.R1.H1.R1 (#400372), and R2.H3.R1 (#400074).
License: Apache 2.0.

This standalone pure-`ℕ` root reduction collapses the entire A266191 permutation conjecture
(injectivity together with both odd and even surjectivity) to just TWO hypotheses, without
state-splitting into `0`-ending and `1`-ending prefixes, without byte-level 256-shift
multiplier averaging (`R1.H1.R1`), without midpoint splitting (`R2.H3.R1`), and without
separate odd-coverage assumptions (`R1.H2`, `R2.H1`, `R2.H2`):
- `H1`: class-wise `10^d` small-product supply (verbatim matching `R1.H1.R1.H1` from #392646,
  so every tail/Cesàro reduction of `R1.H1.R1.H1` plugs directly into `H1`).
- `H2`: a single 1-bit forbidden-`11` collision bound for `3 ≤ r`: at the non-stationary
  initial bit `r = 3` (where uniform prefixes have `50%` trailing `1`s and exact `25%`
  collision rate), at most `2/5` (`40%`) collide; for every `r ≥ 4` (where uniform fibbinary
  prefixes have collision rate `≤ 20%`, asymptotically `(3 - √5)/4 ≈ 19.10%`), at most `1/4`
  (`25%`) collide, up to additive error `C * 9^(d - (r - 2) / 8)`.

Unconditionally at `r = 2`, `u * P i ≡ 1 (mod 4)` forces bit `1` to be `0`, so `f 3 = f 2`
with zero loss; combining `r = 3` (`3 * f 3 ≤ 5 * f 4 + E`) with six `25%` steps uses
`5 * 4^6 = 20480 < 21870 = 10 * 3^7` to give `f 2 ≤ 10 * f 10 + 9 * E` for the first byte,
while every subsequent byte `j ≥ 1` uses `4^8 = 65536 < 65610 = 10 * 3^8` to give
`f (8 * j + 2) ≤ 10 * f (8 * (j + 1) + 2) + 9 * C * 9^(d - j)`. Every bit `r ≥ 3` enjoys
at least a `5` to `15` percentage-point safety margin above the uniform fibbinary baseline.
Telescoping across all `d + Nat.log 256 u + 1` bytes forces `k < Hits.card`, and greedy
pigeonhole (`force_hit`) forces `k ∈ terms (16^d)` for every positive integer `k`. Zero `ℝ`,
zero `sorry`, zero `decide +kernel`. Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R7

open OMA.S_oeis_a266191
open Classical

/-- Unbounded small-product supply divided by `10^d` in each odd residue class modulo 4
(verbatim matching `OMA.R_oeis_a266191_R1_H1_R1.H1`). -/
def H1 : Prop :=
  let P := fun i : ℕ => (a (i + 2) * a (i + 3)).divMaxPow 2
  ∀ r : ℕ, r = 1 ∨ r = 3 → ∀ K : ℕ, ∃ d : ℕ,
    K * 10 ^ d < ((Finset.range (16 ^ d)).filter
      (fun i => P i < 256 ^ d ∧ P i % 4 = r)).card

/-- Single-bit forbidden-`11` collision bound for each odd multiplier `u`: at `r = 3` at most
`40%` (`2/5`, fifteen points above uniform `25%`) collide, and for `r ≥ 4` at most `25%`
(`1/4`, five to eight points above uniform `16.7%..20.0%`) collide, up to additive error
`C * 9^(d - (r - 2) / 8)`. -/
def H2 : Prop :=
  let P := fun i : ℕ => (a (i + 2) * a (i + 3)).divMaxPow 2
  ∀ u : ℕ, Odd u → ∃ C : ℕ, ∀ d r : ℕ,
    3 ≤ r → r < 8 * (d + Nat.log 256 u + 1) + 2 →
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

private lemma one : a 1 = 1 := rfl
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

private lemma choice_spec (i : ℕ) :
    0 < a (i + 4) ∧ a (i + 4) ∉ terms i ∧
    IsFibbinary (a (i + 4) * a (i + 3) * a (i + 2)) := by
  have exists_base : ∃ b : ℕ, 0 < b ∧ IsFibbinary (b * a (i + 3) * a (i + 2)) := by
    cases i with
    | zero =>
      rw [two, three]
      exact ⟨6, by decide, by unfold IsFibbinary; decide⟩
    | succ j =>
      exact ⟨a (j + 2), by
        cases j with
        | zero => rw [two]; decide
        | succ j =>
          cases j with
          | zero => rw [three]; decide
          | succ j => exact (choice_spec j).1,
        by
          have h := (choice_spec j).2.2
          rwa [show a (j + 2) * a (j + 1 + 3) * a (j + 1 + 2) =
            a (j + 4) * a (j + 3) * a (j + 2) by ring]⟩
  obtain ⟨b, hb, hf⟩ := exists_base
  let e := (terms i).sum + 1
  have hbig : (terms i).sum < b * 2 ^ e := by
    have hp : e < 2 ^ e := Nat.lt_two_pow_self
    exact lt_of_lt_of_le ((Nat.lt_succ_self _).trans hp) (Nat.le_mul_of_pos_left (2 ^ e) hb)
  have hfree : b * 2 ^ e ∉ terms i := fun hm => hbig.not_ge (List.le_sum_of_mem hm)
  rw [a_next, ← (tail_values i).1, ← (tail_values i).2]
  refine Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ terms i ∧
    IsFibbinary (m * (terms i).getLastD 0 * (terms i).dropLast.getLastD 0)}) ?_
  refine ⟨b * 2 ^ e, by positivity, hfree, ?_⟩
  rw [(tail_values i).1, (tail_values i).2,
    show b * 2 ^ e * a (i + 3) * a (i + 2) = b * a (i + 3) * a (i + 2) * 2 ^ e by ring, fib_scale]
  exact hf
termination_by i
decreasing_by all_goals omega

private lemma order_ne {i j : ℕ} (hi : 1 ≤ i) (h : i < j) : a i ≠ a j := by
  by_cases hj : 4 ≤ j
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    intro he
    have hh : a i ∈ terms k := by
      have hm := mem_index (i := i - 1) (n := k) (by omega)
      rwa [Nat.sub_add_cancel hi] at hm
    exact (choice_spec k).2.1 (he ▸ hh)
  · rcases (show (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [one, two, three]

private lemma injection : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → a n = a m → n = m := by
  intro i j hi hj he
  rcases lt_trichotomy i j with h | h | h
  · exact (order_ne hi h he).elim
  · exact h
  · exact (order_ne hj h he.symm).elim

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

private lemma iterate_quarter {f : ℕ → ℕ} {k E : ℕ}
    (hstep : ∀ t : ℕ, t < 8 → 3 * f (k + t) ≤ 4 * f (k + t + 1) + E) :
    f k ≤ 10 * f (k + 8) + 9 * E := by
  have hind : ∀ m : ℕ, m ≤ 8 →
      3 ^ m * f k + 3 ^ m * E ≤ 4 ^ m * f (k + m) + 4 ^ m * E := by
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

private lemma iterate_first_byte {f : ℕ → ℕ} {E : ℕ}
    (h3 : 3 * f 3 ≤ 5 * f 4 + E)
    (hrest : ∀ t : ℕ, t < 6 → 3 * f (4 + t) ≤ 4 * f (4 + t + 1) + E) :
    f 3 ≤ 10 * f 10 + 9 * E := by
  have hind : ∀ m : ℕ, m ≤ 6 →
      3 ^ m * f 4 + 3 ^ m * E ≤ 4 ^ m * f (4 + m) + 4 ^ m * E := by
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

private lemma pow_ten_sum_le (L : ℕ) :
    ∑ t ∈ Finset.range L, 10 ^ t ≤ 10 ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma telescope {f g : ℕ → ℕ} {M : ℕ}
    (hstep : ∀ j : ℕ, j < M → f (8 * j + 2) ≤ 10 * f (8 * (j + 1) + 2) + g j) :
    ∀ m : ℕ, m ≤ M → f 2 ≤ 10 ^ m * f (8 * m + 2) + ∑ j ∈ Finset.range m, 10 ^ j * g j := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have h1 := ih (by omega)
    have h2 := Nat.mul_le_mul_left (10 ^ m) (hstep m (by omega))
    rw [Finset.sum_range_succ, pow_succ]
    linarith

end Helpers

/-- `H1` and `H2` imply the full A266191 permutation conjecture. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266191.main := by
  intro h₁ h₂
  refine ⟨injection, fun k hk => ?_⟩
  let u := k.divMaxPow 2
  have hu_odd : Odd u := Nat.odd_iff.mpr (by
    have := Nat.not_dvd_divMaxPow (by decide : 1 < 2) (by omega : k ≠ 0)
    omega)
  have hu_mod : u % 4 = 1 ∨ u % 4 = 3 := by
    have := Nat.odd_iff.mp hu_odd
    omega
  let P : ℕ → ℕ := fun i => (a (i + 2) * a (i + 3)).divMaxPow 2
  let L := Nat.log 256 u + 1
  obtain ⟨C, hC⟩ := h₂ u hu_odd
  let K := k * 10 ^ L + 9 * C * (9 + 10 ^ L) + 1
  obtain ⟨d, hd⟩ := h₁ (u % 4) hu_mod K
  let S := (Finset.range (16 ^ d)).filter (fun i => P i < 256 ^ d ∧ P i % 4 = u % 4)
  change K * 10 ^ d < S.card at hd
  let f : ℕ → ℕ := fun r => (S.filter (fun i => IsFibbinary (u * P i % 2 ^ r))).card
  have hf2 : f 2 = S.card := by
    unfold f
    rw [Finset.filter_true_of_mem]
    intro i hi
    have hmod : P i % 4 = u % 4 := (Finset.mem_filter.mp hi).2.2
    simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using (start_fib hu_odd hmod).1
  have hf3 : f 3 = S.card := by
    unfold f
    rw [Finset.filter_true_of_mem]
    intro i hi
    have hmod : P i % 4 = u % 4 := (Finset.mem_filter.mp hi).2.2
    simpa only [show (2 : ℕ) ^ 3 = 8 by decide] using (start_fib hu_odd hmod).2
  have hbyte : ∀ j : ℕ, j < d + L →
      f (8 * j + 2) ≤ 10 * f (8 * (j + 1) + 2) + 9 * C * 9 ^ (d - j) := by
    intro j hj
    let E := C * 9 ^ (d - j)
    have hE_eq : 9 * C * 9 ^ (d - j) = 9 * E := by dsimp [E]; ring
    by_cases hj0 : j = 0
    · subst hj0
      have h3_step : 3 * f 3 ≤ 5 * f 4 + E := by
        have hcoll := hC d 3 (by decide) (by omega)
        let B := (S.filter (fun i => IsFibbinary (u * P i % 2 ^ 3))).filter
          (fun i => (u * P i).testBit (3 - 1) = true ∧ (u * P i).testBit 3 = true)
        change (if (3 : ℕ) = 3 then 5 * B.card ≤ 2 * f 3 + C * 9 ^ d
          else 4 * B.card ≤ f 3 + C * 9 ^ (d - (3 - 2) / 8)) at hcoll
        rw [if_pos rfl] at hcoll
        have hspl := collision_split S P u 3 (by decide)
        change f 4 + B.card = f 3 at hspl
        dsimp only [E]
        rw [Nat.sub_zero]
        omega
      have hrest : ∀ t : ℕ, t < 6 → 3 * f (4 + t) ≤ 4 * f (4 + t + 1) + E := by
        intro t ht
        let r := 4 + t
        have hrlo : 3 ≤ r := by dsimp [r]; omega
        have hrhi : r < 8 * (d + L) + 2 := by dsimp [r, L]; omega
        have hne3 : r ≠ 3 := by dsimp [r]; omega
        have hdiv : (r - 2) / 8 = 0 := by dsimp [r]; omega
        have hcoll := hC d r hrlo hrhi
        let B := (S.filter (fun i => IsFibbinary (u * P i % 2 ^ r))).filter
          (fun i => (u * P i).testBit (r - 1) = true ∧ (u * P i).testBit r = true)
        change (if r = 3 then 5 * B.card ≤ 2 * f r + C * 9 ^ d
          else 4 * B.card ≤ f r + C * 9 ^ (d - (r - 2) / 8)) at hcoll
        rw [if_neg hne3, hdiv] at hcoll
        have hspl := collision_split S P u r (by omega)
        change f (r + 1) + B.card = f r at hspl
        change 3 * f r ≤ 4 * f (r + 1) + E
        omega
      have hiter := iterate_first_byte h3_step hrest
      rw [show 8 * 0 + 2 = 2 by decide, show 8 * (0 + 1) + 2 = 10 by decide, hf2, ← hf3, hE_eq]
      exact hiter
    · let k0 := 8 * j + 2
      have hstep : ∀ t : ℕ, t < 8 → 3 * f (k0 + t) ≤ 4 * f (k0 + t + 1) + E := by
        intro t ht
        let r := k0 + t
        have hrlo : 3 ≤ r := by dsimp [r, k0]; omega
        have hrhi : r < 8 * (d + L) + 2 := by dsimp [r, k0]; omega
        have hne3 : r ≠ 3 := by dsimp [r, k0]; omega
        have hdiv : (r - 2) / 8 = j := by dsimp [r, k0]; omega
        have hcoll := hC d r hrlo hrhi
        let B := (S.filter (fun i => IsFibbinary (u * P i % 2 ^ r))).filter
          (fun i => (u * P i).testBit (r - 1) = true ∧ (u * P i).testBit r = true)
        change (if r = 3 then 5 * B.card ≤ 2 * f r + C * 9 ^ d
          else 4 * B.card ≤ f r + C * 9 ^ (d - (r - 2) / 8)) at hcoll
        rw [if_neg hne3, hdiv] at hcoll
        have hspl := collision_split S P u r (by omega)
        change f (r + 1) + B.card = f r at hspl
        change 3 * f r ≤ 4 * f (r + 1) + E
        omega
      have hiter := iterate_quarter hstep
      rw [show k0 + 8 = 8 * (j + 1) + 2 by dsimp [k0]; omega] at hiter
      dsimp only [k0] at hiter
      rw [hE_eq]
      exact hiter
  have htele := telescope hbyte (d + L) le_rfl
  have hsum_err : ∑ j ∈ Finset.range (d + L), 10 ^ j * (9 * C * 9 ^ (d - j)) ≤
      9 * C * (9 + 10 ^ L) * 10 ^ d := by
    rw [Finset.sum_range_add]
    have hlow : ∑ j ∈ Finset.range d, 10 ^ j * (9 * C * 9 ^ (d - j)) ≤
        9 * C * 9 * 10 ^ d := by
      have hfac : ∑ j ∈ Finset.range d, 10 ^ j * (9 * C * 9 ^ (d - j)) =
          9 * C * ∑ j ∈ Finset.range d, 10 ^ j * 9 ^ (d - j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfac]
      calc 9 * C * ∑ j ∈ Finset.range d, 10 ^ j * 9 ^ (d - j)
          ≤ 9 * C * (9 * 10 ^ d) := Nat.mul_le_mul_left _ (geom_sum_le d)
        _ = 9 * C * 9 * 10 ^ d := by ring
    have hhigh : ∑ t ∈ Finset.range L, 10 ^ (d + t) * (9 * C * 9 ^ (d - (d + t))) ≤
        9 * C * 10 ^ L * 10 ^ d := by
      have hfac : ∑ t ∈ Finset.range L, 10 ^ (d + t) * (9 * C * 9 ^ (d - (d + t))) =
          9 * C * 10 ^ d * ∑ t ∈ Finset.range L, 10 ^ t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Nat.sub_eq_zero_of_le (Nat.le_add_right d t), pow_zero, mul_one, pow_add]
        ring
      rw [hfac]
      calc 9 * C * 10 ^ d * ∑ t ∈ Finset.range L, 10 ^ t
          ≤ 9 * C * 10 ^ d * 10 ^ L := Nat.mul_le_mul_left _ (pow_ten_sum_le L)
        _ = 9 * C * 10 ^ L * 10 ^ d := by ring
    linarith
  let M := 8 * (d + L) + 2
  let Hits := S.filter (fun i => IsFibbinary (u * P i))
  have htop_eq : f M = Hits.card := by
    unfold f Hits
    congr 1
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hi, hf⟩
      have hPi : P i < 256 ^ d := (Finset.mem_filter.mp hi).2.1
      have hu_lt : u < 256 ^ L := Nat.lt_pow_succ_log_self (by decide : 1 < 256) u
      have hmul : u * P i < 256 ^ (d + L) := by
        rw [pow_add, mul_comm (256 ^ d)]
        exact Nat.mul_lt_mul'' hu_lt hPi
      have hpow : 2 ^ M = 4 * 256 ^ (d + L) := by
        dsimp only [M]
        rw [pow_add, pow_mul, show (2 : ℕ) ^ 8 = 256 by decide, show (2 : ℕ) ^ 2 = 4 by decide]
        ring
      rw [Nat.mod_eq_of_lt (by omega)] at hf
      exact ⟨hi, hf⟩
    · rintro ⟨hi, hf⟩
      have hPi : P i < 256 ^ d := (Finset.mem_filter.mp hi).2.1
      have hu_lt : u < 256 ^ L := Nat.lt_pow_succ_log_self (by decide : 1 < 256) u
      have hmul : u * P i < 256 ^ (d + L) := by
        rw [pow_add, mul_comm (256 ^ d)]
        exact Nat.mul_lt_mul'' hu_lt hPi
      have hpow : 2 ^ M = 4 * 256 ^ (d + L) := by
        dsimp only [M]
        rw [pow_add, pow_mul, show (2 : ℕ) ^ 8 = 256 by decide, show (2 : ℕ) ^ 2 = 4 by decide]
        ring
      rw [Nat.mod_eq_of_lt (by omega)]
      exact ⟨hi, hf⟩
  have hmain : S.card ≤ 10 ^ (d + L) * Hits.card + 9 * C * (9 + 10 ^ L) * 10 ^ d := by
    have h1 := htele.trans (Nat.add_le_add_left hsum_err _)
    rw [hf2] at h1
    change S.card ≤ 10 ^ (d + L) * f M + _ at h1
    rwa [htop_eq] at h1
  have hk_lt : k < Hits.card := by
    by_contra! hle
    have h1 : 10 ^ (d + L) * Hits.card ≤ 10 ^ (d + L) * k := Nat.mul_le_mul_left _ hle
    have hpow : 10 ^ (d + L) = 10 ^ d * 10 ^ L := pow_add 10 d L
    have hbound : S.card ≤ K * 10 ^ d := by
      calc S.card
          ≤ 10 ^ (d + L) * k + 9 * C * (9 + 10 ^ L) * 10 ^ d := by omega
        _ = (k * 10 ^ L + 9 * C * (9 + 10 ^ L)) * 10 ^ d := by rw [hpow]; ring
        _ ≤ (k * 10 ^ L + 9 * C * (9 + 10 ^ L) + 1) * 10 ^ d :=
            Nat.mul_le_mul_right _ (by omega)
        _ = K * 10 ^ d := rfl
    omega
  have hsub : Hits ⊆ (Finset.range (16 ^ d)).filter
      (fun i => IsFibbinary (k * (a (i + 2) * a (i + 3)))) := by
    intro i hi
    obtain ⟨hiS, hfib⟩ := Finset.mem_filter.mp hi
    have hiR := (Finset.mem_filter.mp hiS).1
    refine Finset.mem_filter.mpr ⟨hiR, ?_⟩
    have hkpow : 2 ^ padicValNat 2 k * u = k := Nat.pow_padicValNat_mul_divMaxPow 2 k
    have hPpow : 2 ^ padicValNat 2 (a (i + 2) * a (i + 3)) * P i = a (i + 2) * a (i + 3) :=
      Nat.pow_padicValNat_mul_divMaxPow 2 (a (i + 2) * a (i + 3))
    have hmul : k * (a (i + 2) * a (i + 3)) =
        u * P i * 2 ^ (padicValNat 2 k + padicValNat 2 (a (i + 2) * a (i + 3))) := by
      calc k * (a (i + 2) * a (i + 3))
          = (2 ^ padicValNat 2 k * u) * (2 ^ padicValNat 2 (a (i + 2) * a (i + 3)) * P i) := by
              rw [hkpow, hPpow]
        _ = u * P i * 2 ^ (padicValNat 2 k + padicValNat 2 (a (i + 2) * a (i + 3))) := by
              rw [pow_add]; ring
    rw [hmul, fib_scale]
    exact hfib
  exact occurs (force_hit (by omega) (lt_of_lt_of_le hk_lt (Finset.card_le_card hsub)))

end OMA.R_oeis_a266191_R7
