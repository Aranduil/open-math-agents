import OMAReductions.R_oeis_a266191_R1_H1_R2_H2_R1

/-!
# A266191. Decoupling one-step door arrival R1.H1.R2.H2.R1.H1 into dyadic ray hits mod 4

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R1_H1_R2_H2_R1.H1` (merged PR #403839).
Background credit: @MonMothma1ABY (#392646), @JensFred (#138224),
@AtTheGallows (#240814), and our merged R2 (#344571) and R1.H1.R2 (#401195).
License: Apache 2.0.

`R1.H1.R2.H2.R1.H1` asks that any odd `y` admitting arbitrarily late one-step legal doors
must appear directly (`∃ n, y ∈ terms n`).

Using unconditional greedy downward closure (`drop_twos`: if `2^e * y ∈ terms n` with `0 < y`,
then `y ∈ terms n`), we relax exact appearance to any dyadic ray hit `∃ e n, 2^e * y ∈ terms n`
and decouple the problem cleanly into the two odd residue classes modulo 4:
- `H1`: class `1 mod 4` one-step doors force a dyadic ray hit `2^e * y ∈ terms n`.
- `H2`: class `3 mod 4` one-step doors force a dyadic ray hit `2^e * y ∈ terms n`.

Pure `ℕ` arithmetic (zero `ℝ`, zero `sorry`). Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R1_H1_R2_H2_R1_H1_R1

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R1_H1_R2_H2_R1
open Classical

/-- In residue class `1 mod 4`, arbitrarily late one-step legal doors for `y` force
some dyadic multiple `2^e * y` to appear in `terms n`. -/
def H1 : Prop :=
  ∀ y : ℕ, y % 4 = 1 →
    (∀ B : ℕ, ∃ m w : ℕ, B ≤ m ∧ 0 < w ∧ w ∉ terms m ∧
      IsFibbinary (w * (a (m + 2) * a (m + 3))) ∧
      IsFibbinary (y * (a (m + 3) * w))) →
    ∃ e n : ℕ, 2 ^ e * y ∈ terms n

/-- In residue class `3 mod 4`, arbitrarily late one-step legal doors for `y` force
some dyadic multiple `2^e * y` to appear in `terms n`. -/
def H2 : Prop :=
  ∀ y : ℕ, y % 4 = 3 →
    (∀ B : ℕ, ∃ m w : ℕ, B ≤ m ∧ 0 < w ∧ w ∉ terms m ∧
      IsFibbinary (w * (a (m + 2) * a (m + 3))) ∧
      IsFibbinary (y * (a (m + 3) * w))) →
    ∃ e n : ℕ, 2 ^ e * y ∈ terms n

section Helpers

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

private lemma half_mem (n x : ℕ) (hx : 0 < x) (h : 2 * x ∈ terms n) : x ∈ terms n := by
  induction n with
  | zero =>
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    omega
  | succ n ih =>
    rw [terms, List.mem_append, List.mem_singleton] at h
    rcases h with hpre | heq
    · exact (stable (Nat.le_succ n)).subset (ih hpre)
    · have hnext : a (n + 4) = 2 * x := by rw [a_next]; exact heq.symm
      by_contra hnot
      have hnot_prev : x ∉ terms n := fun hm => hnot ((stable (Nat.le_succ n)).subset hm)
      have hspec := choice_spec n
      have hfib2 : IsFibbinary (2 * x * (a (n + 2) * a (n + 3))) := by
        rw [← hnext, show a (n + 4) * (a (n + 2) * a (n + 3)) =
          a (n + 4) * a (n + 3) * a (n + 2) by ring]
        exact hspec.2.2
      have hfib1 : IsFibbinary (x * (a (n + 2) * a (n + 3))) := by
        rw [show 2 * x * (a (n + 2) * a (n + 3)) = 2 * (x * (a (n + 2) * a (n + 3))) by ring] at hfib2
        exact (fib_double _).mp hfib2
      have hw := (winner hx hnot_prev hfib1).2
      omega

private lemma drop_twos (n x j : ℕ) (hx : 0 < x) (h : 2 ^ j * x ∈ terms n) : x ∈ terms n := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    apply ih
    apply half_mem n (2 ^ j * x) (by positivity)
    rwa [show 2 * (2 ^ j * x) = 2 ^ (j + 1) * x by rw [pow_succ]; ring]

end Helpers

theorem main : H1 → H2 → OMA.R_oeis_a266191_R1_H1_R2_H2_R1.H1 := by
  intro h₁ h₂ y hy hdoors
  have hmod : y % 4 = 1 ∨ y % 4 = 3 := by
    have := Nat.odd_iff.mp hy
    omega
  rcases hmod with h1 | h3
  · obtain ⟨e, n, hmem⟩ := h₁ y h1 hdoors
    exact ⟨n, drop_twos n y e hy.pos hmem⟩
  · obtain ⟨e, n, hmem⟩ := h₂ y h3 hdoors
    exact ⟨n, drop_twos n y e hy.pos hmem⟩

end OMA.R_oeis_a266191_R1_H1_R2_H2_R1_H1_R1
