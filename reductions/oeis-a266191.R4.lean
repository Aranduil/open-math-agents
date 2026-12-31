import OMAStatements.S_oeis_a266191
import Mathlib

/-!
# A266191. Unified root reduction: finite odd-part liminf and local radius-8 compatibility transfer

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.S_oeis_a266191.main` (the full permutation conjecture).
Background credit: @JensFred (#138224), @AtTheGallows (#240814), @MonMothma1ABY (#392646),
@IvanTrendafilov (#324556), @drdedge (#373742), @er3s56 (#163224), and our merged R2 (#344571),
R1.H1.R1.H1.R1 (#400372), and R3 (#400585).
License: Apache 2.0.

This standalone root reduction collapses the entire permutation conjecture for A266191 (both
even and odd surjectivity, together with unconditional injectivity) to two purely local,
necessary-and-sufficient hypotheses with zero analytic growth rates and zero shifted copies:
- `H1` (non-divergence of odd parts): in each odd residue class `r ∈ {1, 3} mod 4`, the odd
  parts `(a n).divMaxPow 2` have a finite `lim inf`.
- `H2` (local radius-8 cofinal compatibility transfer): across any pair `x ≠ y` of odd
  integers in the same residue class mod 4 with `|x - y| ≤ 8` sharing a positive fibbinary
  multiplier `t`, cofinal compatibility of `x` with consecutive pairs `a(m+2) * a(m+3)`
  transfers to `y`.

By finite pigeonhole (`H1`), each residue class mod 4 contains at least one odd seed whose
ray recurs infinitely often, hence is cofinally compatible. The four-apart carry-redirect
theorem together with the two bypasses `5 ↔ 13` (`t = 13`) and `7 ↔ 15` (`t = 39`) shows
that each residue class mod 4 is connected by common-multiplier edges of radius `≤ 8` (and
`sharp_radius` proves radius `8` cannot be lowered to `7`, since `(9, 13)` and `(11, 15)`
admit no common positive fibbinary multiplier). Propagating cofinal compatibility via `H2`
yields every odd and even positive integer by greedy pigeonhole (`force_hit`). We also prove
`necessary` (`type_of% @OMA.S_oeis_a266191.main → H1 ∧ H2`). Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R4

open OMA.S_oeis_a266191
open Classical

/-- Non-divergence (finite `lim inf`) of odd parts in each residue class `r ∈ {1, 3} mod 4`. -/
def H1 : Prop :=
  ∀ r : ℕ, r = 1 ∨ r = 3 → ∃ M : ℕ, ∀ B : ℕ, ∃ n : ℕ,
    B ≤ n ∧ 1 ≤ n ∧ (a n).divMaxPow 2 % 4 = r ∧ (a n).divMaxPow 2 ≤ M

/-- Local radius-8 transfer of cofinal compatibility across common-multiplier edges
within a residue class modulo 4. -/
def H2 : Prop :=
  ∀ x y : ℕ, Odd x → Odd y → x ≠ y → x % 4 = y % 4 → x ≤ y + 8 → y ≤ x + 8 →
    (∃ t : ℕ, 0 < t ∧ IsFibbinary (x * t) ∧ IsFibbinary (y * t)) →
    (∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ IsFibbinary (x * (a (m + 2) * a (m + 3)))) →
    ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ IsFibbinary (y * (a (m + 2) * a (m + 3)))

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

private lemma fib_join {x y r : ℕ} (hx : IsFibbinary x) (hy : IsFibbinary y)
    (hg : 2 * x < 2 ^ r) : IsFibbinary (x + 2 ^ r * y) := by
  have hlt : x < 2 ^ r := by omega
  have low (i : ℕ) (hi : i < r) : (x + 2 ^ r * y).testBit i = x.testBit i := by
    have h := Nat.testBit_mod_two_pow (x + 2 ^ r * y) r i
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt] at h
    simpa only [hi, decide_true, Bool.true_and] using h.symm
  have high (i : ℕ) : (x + 2 ^ r * y).testBit (i + r) = y.testBit i := by
    rw [Nat.testBit_add, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hlt, zero_add]
  apply (fib_bits _).mpr
  intro i
  rcases lt_trichotomy (i + 1) r with h | h | h
  · rw [low _ (by omega), low _ h]
    exact (fib_bits _).mp hx i
  · rw [← h, pow_succ] at hg
    rw [low _ (by omega), Nat.testBit_lt_two_pow (show x < 2 ^ i by omega)]
    rfl
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show r ≤ i by omega)
    rw [high, show j + r + 1 = j + 1 + r by omega, high]
    exact (fib_bits _).mp hy j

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
private lemma two : a 2 = 2 := at_index (n := 0) (i := 1) (by decide +kernel)
private lemma three : a 3 = 3 := at_index (n := 0) (i := 2) (by decide +kernel)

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

-- Four-apart carry-redirect theorem and radius-8 connectivity.
private lemma mulFour {a : ℕ} (ha : IsFibbinary a) : IsFibbinary (4 * a) :=
  (fib_scale a 2).mpr ha |> fun h => by rwa [show a * 2 ^ 2 = 4 * a by ring] at h

private lemma mulFourAdd {a : ℕ} (ha : IsFibbinary a) : IsFibbinary (4 * a + 1) := by
  rw [add_comm]
  exact fib_join (r := 2) (x := 1) (by unfold IsFibbinary; decide) ha (by decide)

private def P (n m : ℕ) (c : ℤ) : Prop :=
  ∃ a b : ℕ, IsFibbinary a ∧ IsFibbinary b ∧ (n : ℤ) * a + c = (m : ℤ) * b

section Carry

variable {n m : ℕ} {c : ℤ}

private lemma twice (h : P n m c) : P n m (2 * c) := by
  obtain ⟨a, b, ha, hb, e⟩ := h
  refine ⟨2 * a, 2 * b, (fib_double _).mpr ha, (fib_double _).mpr hb, ?_⟩
  push_cast
  linear_combination 2 * e

private lemma leftOne (h : P n m c) : P n m (4 * c - n) := by
  obtain ⟨a, b, ha, hb, e⟩ := h
  refine ⟨4 * a + 1, 4 * b, mulFourAdd ha, mulFour hb, ?_⟩
  push_cast
  linear_combination 4 * e

private lemma rightOne (h : P n m c) : P n m (4 * c + m) := by
  obtain ⟨a, b, ha, hb, e⟩ := h
  refine ⟨4 * a, 4 * b + 1, mulFour ha, mulFourAdd hb, ?_⟩
  push_cast
  linear_combination 4 * e

private lemma bothOne (eq : n = m + 4) (h : P n m (c + 1)) : P n m (4 * c) := by
  obtain ⟨a, b, ha, hb, e⟩ := h
  refine ⟨4 * a + 1, 4 * b + 1, mulFourAdd ha, mulFourAdd hb, ?_⟩
  subst n
  push_cast at e ⊢
  linear_combination 4 * e

private def turn (n m : ℕ) (z : ℤ) : ℤ :=
  if 3 * z + 8 = n then ((n : ℤ) + 1) / 6
  else if z % 2 = 0 then z / 2
  else if (z - m) % 4 = 0 then (z - m) / 4 else (z + n) / 4

private def Inside (n m : ℕ) (z : ℤ) : Prop :=
  -(m : ℤ) ≤ 3 * z ∧ 3 * z ≤ n ∧ 3 * z + 2 ≠ n

private lemma turn_back (eq : n = m + 4) (odd : m % 2 = 1)
    (h : P n m (turn n m c)) : P n m c := by
  unfold turn at h
  split_ifs at h
  · obtain ⟨a, b, ha, hb, e⟩ := h
    refine ⟨2 * (4 * a + 1), 4 * (2 * b) + 1, (fib_double _).mpr (mulFourAdd ha),
      mulFourAdd ((fib_double _).mpr hb), ?_⟩
    have he : 2 * (n : ℤ) + c = 8 * (((n : ℤ) + 1) / 6) + m := by omega
    push_cast
    linear_combination 8 * e + he
  · have := twice h
    rwa [show 2 * (c / 2) = c by omega] at this
  · have := rightOne h
    rwa [show 4 * ((c - m) / 4) + m = c by omega] at this
  · have := leftOne h
    rwa [show 4 * ((c + n) / 4) - n = c by omega] at this

private lemma turn_in (eq : n = m + 4) (odd : m % 2 = 1)
    (hi : Inside n m c) : Inside n m (turn n m c) := by
  unfold turn Inside at *
  split_ifs <;> omega

private lemma turn_inj (eq : n = m + 4) (odd : m % 2 = 1)
    {x y : ℤ} (hx : Inside n m x) (hy : Inside n m y)
    (h : turn n m x = turn n m y) : x = y := by
  unfold Inside at hx hy
  unfold turn at h
  split_ifs at h <;> omega

private lemma turn_fwd (eq : n = m + 4) (odd : m % 2 = 1)
    (hi : Inside n m c) (hp : P n m c) : P n m (turn n m c) := by
  let bad := {z : ℤ | Inside n m z ∧ ¬ P n m z}
  have finite : bad.Finite := by
    refine (Set.finite_Icc (-(m : ℤ)) (n : ℤ)).subset ?_
    intro z hz
    have h : Inside n m z := hz.1
    unfold Inside at h
    exact ⟨by omega, by omega⟩
  have maps : Set.MapsTo (turn n m) bad bad := fun _ hz =>
    ⟨turn_in eq odd hz.1, fun h => hz.2 (turn_back eq odd h)⟩
  have inj : Set.InjOn (turn n m) bad :=
    fun _ hx _ hy h => turn_inj eq odd hx.1 hy.1 h
  have onto := ((finite.injOn_iff_bijOn_of_mapsTo maps).mp inj).surjOn
  by_contra badc
  obtain ⟨z, hz, h⟩ := onto (show turn n m c ∈ bad from ⟨turn_in eq odd hi, badc⟩)
  exact hz.2 ((turn_inj eq odd hz.1 hi h).symm ▸ hp)

private lemma decrement (eq : n = m + 4) (odd : m % 2 = 1)
    (lo : -(m : ℤ) ≤ 12 * c) (hi : 12 * c ≤ n) (h : P n m (c + 1)) : P n m c := by
  have h₂ := turn_fwd eq odd (by unfold Inside; omega) (bothOne eq h)
  rw [show turn n m (4 * c) = 2 * c by unfold turn; split_ifs <;> omega] at h₂
  have h₁ := turn_fwd eq odd (by unfold Inside; omega) h₂
  rwa [show turn n m (2 * c) = c by unfold turn; split_ifs <;> omega] at h₁

private lemma retreat (eq : n = m + 4) (odd : m % 2 = 1)
    (h : P n m c) (hi : 12 * c ≤ n) (k : ℕ) (lo : -(m : ℤ) ≤ 12 * (c - k)) :
    P n m (c - k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply decrement eq odd lo (by omega)
    rw [show c - (k.succ : ℤ) + 1 = c - (k : ℤ) by omega]
    exact ih (by omega)

private lemma carry_one (eq : n = m + 4) (hm : 200 < m) (odd : m % 2 = 1) :
    P n m 1 := by
  have h₀ : P n m 0 := by
    have z : IsFibbinary 0 := by unfold IsFibbinary; decide
    exact ⟨0, 0, z, z, by simp⟩
  have h := retreat eq odd h₀ (by omega) (m / 16) (by omega)
  have t := rightOne (twice (twice h))
  rw [show 4 * (2 * (2 * (0 - ((m / 16 : ℕ) : ℤ)))) + (m : ℤ) = ((m % 16 : ℕ) : ℤ) by omega] at t
  have ht := retreat eq odd t (by omega) (m % 16 - 1) (by omega)
  rwa [show ((m % 16 : ℕ) : ℤ) - ((m % 16 - 1 : ℕ) : ℤ) = 1 by omega] at ht

private theorem shared_large {n m : ℕ} (eq : n = m + 4) (hm : 200 < m)
    (odd : m % 2 = 1) :
    ∃ t : ℕ, 0 < t ∧ IsFibbinary (m * t) ∧ IsFibbinary (n * t) := by
  obtain ⟨a, b, ha, hb, e⟩ := carry_one eq hm odd
  have rel : n * a + 1 = m * b := by exact_mod_cast e
  have lt : a < b := by
    by_contra! ge
    have hle := Nat.mul_le_mul (show m ≤ n by omega) ge
    omega
  have l : m * (b - a) = 4 * a + 1 := by
    rw [Nat.mul_sub, ← rel, eq, add_mul]
    omega
  have r : n * (b - a) = 4 * b + 1 := by
    rw [eq, add_mul, l, Nat.mul_sub]
    omega
  exact ⟨b - a, by omega, l.symm ▸ mulFourAdd ha, r.symm ▸ mulFourAdd hb⟩

end Carry

private def small : List ℕ := [
  1, 3, 1, 3, 0, 0, 5, 71, 1, 7,
  13, 3, 41, 11, 5, 75, 1, 119, 1, 15,
  13, 3151, 53, 187, 97, 1491, 45, 159, 9, 4767,
  9, 279, 1, 131, 1, 495, 57, 111, 57, 7,
  1, 51, 13, 3, 29, 1823, 5749, 11, 2801, 343,
  13, 51, 25, 79, 313, 187, 145, 147, 45, 355,
  2237, 43, 21, 1323, 1, 323, 1, 19, 249, 303,
  121, 231, 1, 7, 141, 451, 861, 15, 53, 1675,
  1, 227, 1, 51, 1753, 15, 949, 59, 1681, 1479,
  3645, 23843, 809, 1599, 361, 27, 97, 3, 3037, 47]

private def checkTable : ℕ → List ℕ → Bool
  | _, [] => true
  | m, z :: rest =>
    (m == 9 || m == 11 || (decide (0 < z) && ((m * z &&& ((m * z) >>> 1)) == 0) &&
      (((m + 4) * z &&& (((m + 4) * z) >>> 1)) == 0))) &&
    checkTable (m + 2) rest

private lemma checkTable_ok : checkTable 1 small = true := by decide +kernel

private lemma checkTable_spec :
    ∀ (L : List ℕ) (m j : ℕ), checkTable m L = true → (hj : j < L.length) →
      m + 2 * j ≠ 9 → m + 2 * j ≠ 11 →
      let z := L[j]'hj
      0 < z ∧ IsFibbinary ((m + 2 * j) * z) ∧ IsFibbinary ((m + 2 * j + 4) * z)
  | [], _, _, _, hj, _, _ => by simp at hj
  | z :: rest, m, 0, hc, _, h9, h11 => by
    simp only [checkTable, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hc
    simp only [Nat.mul_zero, Nat.add_zero] at h9 h11 ⊢
    rcases hc.1 with (rfl | rfl) | ⟨⟨hz, h1⟩, h2⟩
    · exact (h9 rfl).elim
    · exact (h11 rfl).elim
    · exact ⟨hz, h1, h2⟩
  | _ :: rest, m, j + 1, hc, hj, h9, h11 => by
    simp only [checkTable, Bool.and_eq_true] at hc
    have hstep := checkTable_spec rest (m + 2) j hc.2 (by simp at hj; omega) (by omega) (by omega)
    simpa only [show m + 2 + 2 * j = m + 2 * (j + 1) by omega,
      List.getElem_cons_succ] using hstep

private lemma neighbors (m : ℕ) (ho : Odd m) (h9 : m ≠ 9) (h11 : m ≠ 11) :
    ∃ t : ℕ, 0 < t ∧ IsFibbinary (m * t) ∧ IsFibbinary ((m + 4) * t) := by
  have hm := Nat.odd_iff.mp ho
  by_cases hbig : 200 < m
  · exact shared_large rfl hbig hm
  · have hj : m / 2 < small.length := by
      have hlen : small.length = 100 := by decide
      omega
    have hm_eq : 1 + 2 * (m / 2) = m := by omega
    have h := checkTable_spec small 1 (m / 2) checkTable_ok hj (by omega) (by omega)
    rw [hm_eq] at h
    exact ⟨small[m / 2], h⟩

private lemma drop_bit {n : ℕ} (hf : IsFibbinary n) :
    IsFibbinary (n / 2) ∧ (n / 2 % 2 = 1 → n % 2 = 0) := by
  have h := (fib_bits n).mp hf
  constructor
  · apply (fib_bits _).mpr
    intro i
    have hh := h (i + 1)
    rw [Nat.testBit_add n i 1, Nat.testBit_add n (i + 1) 1, pow_one] at hh
    exact hh
  · intro he
    have hh := h 0
    rw [Nat.testBit_add n 0 1, pow_one, Nat.testBit_zero, Nat.testBit_zero] at hh
    by_contra hn
    simp [he, show n % 2 = 1 by omega] at hh

private lemma leading (k x : ℕ) (hx : x < 2 ^ k) (hf : IsFibbinary x) : 3 * x < 2 * 2 ^ k := by
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    match k with
    | 0 => simp at hx; omega
    | 1 => norm_num at hx ⊢; omega
    | k + 2 =>
      rw [pow_succ, pow_succ] at hx ⊢
      obtain ⟨hh, hbit⟩ := drop_bit hf
      rcases Nat.mod_two_eq_zero_or_one x with he | ho
      · have h := ih (k + 1) (by omega) (x / 2) (by rw [pow_succ]; omega) hh
        rw [pow_succ] at h
        omega
      · have h := ih k (by omega) (x / 2 / 2) (by omega) (drop_bit hh).1
        omega

private lemma ratio_gap {u v t : ℕ} (hu : 0 < u) (ht : 0 < t)
    (lo : 4 * u ≤ 3 * v) (hi : 2 * v ≤ 3 * u) :
    ¬ (IsFibbinary (u * t) ∧ IsFibbinary (v * t)) := by
  rintro ⟨hf, hg⟩
  let k := Nat.log 2 (u * t)
  have hb : 2 ^ k ≤ u * t := Nat.pow_log_le_self 2 (Nat.mul_pos hu ht).ne'
  have ha := leading (k + 1) (u * t) (Nat.lt_pow_succ_log_self (by decide) _) hf
  have hhi : 2 * (v * t) ≤ 3 * (u * t) := by
    simpa only [mul_assoc] using Nat.mul_le_mul_right t hi
  have hlo : 4 * (u * t) ≤ 3 * (v * t) := by
    simpa only [mul_assoc] using Nat.mul_le_mul_right t lo
  have hv : v * t < 2 ^ (k + 1) := by omega
  have hh := leading (k + 1) (v * t) hv hg
  rw [pow_succ] at hh
  omega

/-- Radius `8` is sharp in both residue classes modulo 4: neither `(9, 13)` nor `(11, 15)`
admits a common positive fibbinary multiplier. -/
theorem sharp_radius :
    (¬ ∃ t : ℕ, 0 < t ∧ IsFibbinary (9 * t) ∧ IsFibbinary (13 * t)) ∧
    (¬ ∃ t : ℕ, 0 < t ∧ IsFibbinary (11 * t) ∧ IsFibbinary (15 * t)) := by
  constructor
  · rintro ⟨t, ht, hf, hg⟩
    exact ratio_gap (u := 9) (v := 13) (by decide) ht (by decide) (by decide) ⟨hf, hg⟩
  · rintro ⟨t, ht, hf, hg⟩
    exact ratio_gap (u := 11) (v := 15) (by decide) ht (by decide) (by decide) ⟨hf, hg⟩

private def Edge8 (x y : ℕ) : Prop :=
  Odd x ∧ Odd y ∧ x % 4 = y % 4 ∧ x ≤ y + 8 ∧ y ≤ x + 8 ∧
    ∃ t : ℕ, 0 < t ∧ IsFibbinary (x * t) ∧ IsFibbinary (y * t)

private lemma edge8_symm {x y : ℕ} (h : Edge8 x y) : Edge8 y x := by
  obtain ⟨hx, hy, hm, h1, h2, t, ht, hf, hg⟩ := h
  exact ⟨hy, hx, hm.symm, h2, h1, t, ht, hg, hf⟩

private lemma descent {y : ℕ} (hy : Odd y) (h : 3 < y) :
    ∃ x : ℕ, x < y ∧ Edge8 x y := by
  by_cases h13 : y = 13
  · subst y
    exact ⟨5, by decide, by decide, by decide, rfl, by decide, by decide,
      13, by decide, by unfold IsFibbinary; decide, by unfold IsFibbinary; decide⟩
  by_cases h15 : y = 15
  · subst y
    exact ⟨7, by decide, by decide, by decide, rfl, by decide, by decide,
      39, by decide, by unfold IsFibbinary; decide, by unfold IsFibbinary; decide⟩
  have ho : Odd (y - 4) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hy; omega)
  refine ⟨y - 4, by omega, ho, hy, by omega, by omega, by omega, ?_⟩
  have ht := neighbors (y - 4) ho (by omega) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 4 ≤ y)] at ht

private lemma connected (x y : ℕ) (hx : Odd x) (hy : Odd y) (h : x % 4 = y % 4) :
    Relation.ReflTransGen Edge8 x y := by
  have reach (u : ℕ) (hu : Odd u) : Relation.ReflTransGen Edge8 (u % 4) u := by
    induction u using Nat.strong_induction_on with
    | h u ih =>
      by_cases hl : 3 < u
      · obtain ⟨v, hv, he⟩ := descent hu hl
        rw [← he.2.2.1]
        exact (ih v hv he.1).tail he
      · rw [Nat.mod_eq_of_lt (by omega : u < 4)]
  have rev {a b} (hab : Relation.ReflTransGen Edge8 a b) : Relation.ReflTransGen Edge8 b a := by
    induction hab with
    | refl => exact .refl
    | tail _ he ih => exact ih.head (edge8_symm he)
  have hr := reach x hx
  rw [h] at hr
  exact (rev hr).trans (reach y hy)

private def Late (x : ℕ) : Prop :=
  ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ IsFibbinary (x * (a (m + 2) * a (m + 3)))

private lemma seed_late_of_liminf {r M : ℕ} (hr : r = 1 ∨ r = 3)
    (hM : ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ 1 ≤ n ∧ (a n).divMaxPow 2 % 4 = r ∧ (a n).divMaxPow 2 ≤ M) :
    ∃ x : ℕ, Odd x ∧ x % 4 = r ∧ Late x := by
  have hex : ∃ x : ℕ, x % 4 = r ∧ x ≤ M ∧
      ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ 1 ≤ n ∧ (a n).divMaxPow 2 = x := by
    by_contra hnone
    push Not at hnone
    have hfin : ∀ idx : Fin (M + 1), ∃ B : ℕ, ∀ n : ℕ, B ≤ n → 1 ≤ n →
        idx.val % 4 = r → (a n).divMaxPow 2 ≠ idx.val := by
      intro idx
      by_cases hxr : idx.val % 4 = r
      · obtain ⟨B, hB⟩ := hnone idx.val hxr (by omega)
        exact ⟨B, fun n hn hn1 _ => hB n hn hn1⟩
      · exact ⟨0, fun _ _ _ hc => (hxr hc).elim⟩
    choose f hf using hfin
    let B := Finset.univ.sup f + 1
    obtain ⟨n, hnB, hn1, hnr, hle⟩ := hM B
    let idx : Fin (M + 1) := ⟨(a n).divMaxPow 2, Nat.lt_succ_of_le hle⟩
    have hfb : f idx ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ idx)
    exact hf idx n (by omega) hn1 hnr rfl
  obtain ⟨x, hxr, _, hinf⟩ := hex
  have hxodd : Odd x := Nat.odd_iff.mpr (by omega)
  refine ⟨x, hxodd, hxr, fun B => ?_⟩
  obtain ⟨n, hnB, _, hdiv⟩ := hinf (B + 4)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ n by omega)
  refine ⟨m, by omega, ?_⟩
  have hspec := (choice_spec m).2.2
  have hpow := Nat.pow_padicValNat_mul_divMaxPow 2 (a (m + 4))
  rw [hdiv] at hpow
  rw [← hpow, show 2 ^ padicValNat 2 (a (m + 4)) * x * a (m + 3) * a (m + 2) =
    x * (a (m + 2) * a (m + 3)) * 2 ^ padicValNat 2 (a (m + 4)) by ring, fib_scale] at hspec
  exact hspec

private lemma hit_of_late {k : ℕ} (hk : 1 ≤ k) (hl : Late (k.divMaxPow 2)) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = k := by
  let u := k.divMaxPow 2
  have hpow : 2 ^ padicValNat 2 k * u = k := Nat.pow_padicValNat_mul_divMaxPow 2 k
  let ok : ℕ → Prop := fun i => IsFibbinary (k * (a (i + 2) * a (i + 3)))
  have hmany : ∀ t : ℕ, ∃ N : ℕ, t ≤ ((Finset.range N).filter ok).card := by
    intro t
    induction t with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ t ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨i, hi, hf⟩ := hl N
      have hv : ok i := by
        unfold ok
        rw [← hpow, show 2 ^ padicValNat 2 k * u * (a (i + 2) * a (i + 3)) =
          u * (a (i + 2) * a (i + 3)) * 2 ^ padicValNat 2 k by ring, fib_scale]
        exact hf
      have hsub : insert i ((Finset.range N).filter ok) ⊆ (Finset.range (i + 1)).filter ok := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hv⟩
        · obtain ⟨hj, hg⟩ := Finset.mem_filter.mp hj
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le (by omega)), hg⟩
      have hh := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by
        intro hm
        have := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
        omega)] at hh
      exact ⟨i + 1, by omega⟩
  obtain ⟨N, hN⟩ := hmany (k + 1)
  exact occurs (force_hit (by omega) (N := N) hN)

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
  obtain ⟨M, hM⟩ := h₁ (u % 4) hu_mod
  obtain ⟨x, hxodd, hxmod, hxlate⟩ := seed_late_of_liminf hu_mod hM
  have hprop : ∀ {y : ℕ}, Relation.ReflTransGen Edge8 x y → Late y := by
    intro y hpath
    induction hpath with
    | refl => exact hxlate
    | @tail a' b' _ hab ih =>
      by_cases heq : a' = b'
      · exact heq ▸ ih
      · obtain ⟨ha', hb', hmod, hle1, hle2, ht⟩ := hab
        exact h₂ a' b' ha' hb' heq hmod hle1 hle2 ht ih
  exact hit_of_late hk (hprop (connected x u hxodd hu_odd hxmod))

/-- Both hypotheses are also necessary for the permutation conjecture. -/
theorem necessary (h : type_of% @OMA.S_oeis_a266191.main) : H1 ∧ H2 := by
  have hsurj := h.2
  have odd_divMaxPow_pow (e u : ℕ) (hu : Odd u) : (2 ^ e * u).divMaxPow 2 = u := by
    have h2 : ¬ 2 ∣ u := by obtain ⟨k, rfl⟩ := hu; omega
    have hval : padicValNat 2 (2 ^ e * u) = e := by
      rw [padicValNat.mul (by positivity) hu.pos.ne', padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd h2, add_zero]
    have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 (2 ^ e * u)
    rw [hval] at hspec
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ e) hspec
  refine ⟨?_, ?_⟩
  · intro r hr
    have hr_odd : Odd r := Nat.odd_iff.mpr (by omega)
    refine ⟨r, fun B => ?_⟩
    let e := (terms B).sum + 1
    have hpos : 1 ≤ 2 ^ e * r := by
      have : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      have : 1 ≤ r := hr_odd.pos
      nlinarith
    obtain ⟨n, hn1, hna⟩ := hsurj (2 ^ e * r) hpos
    have hgt : (terms B).sum < a n := by
      rw [hna]
      have hp : e < 2 ^ e := Nat.lt_two_pow_self
      have hr1 : 1 ≤ r := hr_odd.pos
      have : 2 ^ e ≤ 2 ^ e * r := Nat.le_mul_of_pos_right _ hr1
      omega
    have hnB : B ≤ n := by
      by_contra! hlt
      have hmem : a n ∈ terms B := by
        have hm := mem_index (i := n - 1) (n := B) (by omega)
        rwa [Nat.sub_add_cancel hn1] at hm
      exact hgt.not_ge (List.le_sum_of_mem hmem)
    refine ⟨n, hnB, hn1, ?_, ?_⟩
    · rw [hna, odd_divMaxPow_pow e r hr_odd]
      omega
    · rw [hna, odd_divMaxPow_pow e r hr_odd]
  · intro _ y _ hy _ _ _ _ _ _ B
    let e := (terms (B + 4)).sum + 1
    have hpos : 1 ≤ 2 ^ e * y := by
      have : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      have : 1 ≤ y := hy.pos
      nlinarith
    obtain ⟨n, hn1, hna⟩ := hsurj (2 ^ e * y) hpos
    have hgt : (terms (B + 4)).sum < a n := by
      rw [hna]
      have hp : e < 2 ^ e := Nat.lt_two_pow_self
      have hy1 : 1 ≤ y := hy.pos
      have : 2 ^ e ≤ 2 ^ e * y := Nat.le_mul_of_pos_right _ hy1
      omega
    have hnB : B + 4 ≤ n := by
      by_contra! hlt
      have hmem : a n ∈ terms (B + 4) := by
        have hm := mem_index (i := n - 1) (n := B + 4) (by omega)
        rwa [Nat.sub_add_cancel hn1] at hm
      exact hgt.not_ge (List.le_sum_of_mem hmem)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ n by omega)
    refine ⟨m, by omega, ?_⟩
    have hspec := (choice_spec m).2.2
    rw [hna, show 2 ^ e * y * a (m + 3) * a (m + 2) =
      y * (a (m + 2) * a (m + 3)) * 2 ^ e by ring, fib_scale] at hspec
    exact hspec

end OMA.R_oeis_a266191_R4
