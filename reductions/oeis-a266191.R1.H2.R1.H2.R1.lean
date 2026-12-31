import OMAReductions.R_oeis_a266191_R1_H2_R1

/-!
# A266191. Reducing multiplier saturation R1.H2.R1.H2 to decoupled one-step legal doors

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R1_H2_R1.H2` (merged PR #400984).
Background credit: @JensFred (#138224), @AtTheGallows (#240814), @MonMothma1ABY (#392646),
and our merged R2 (#344571).
License: Apache 2.0.

`R1.H2.R1.H2` asks that for every positive multiplier `t`, if unbounded observed odd terms
`a i` satisfy `IsFibbinary (a i * t)`, then every odd `y` with `IsFibbinary (y * t)` appears.

We prove the unconditional Euler-theorem one-step door lemma `door_of_unbounded_joint`:
whenever unbounded observed odd values `a i` satisfy `IsFibbinary (a i * t)` and odd `y`
satisfies `IsFibbinary (y * t)`, at arbitrarily late stages `m` there exists an unused legal
choice `w ∉ terms m` whose adoption opens `y` at stage `m + 1` (`IsFibbinary (w * (a (m+2) * a (m+3)))`
and `IsFibbinary (y * (a (m+3) * w))`). This eliminates the multiplier `t` and the unbounded
sequence `a i` completely.

Combined with unconditional greedy downward closure (`drop_twos`, pulling any dyadic ray hit
`2^e * y` down to the exact odd appearance `y`), `R1.H2.R1.H2` reduces to two decoupled
residue-class one-step door hypotheses:
- `H1` (class `1 mod 4`): arbitrarily late one-step legal doors for `y ≡ 1 (mod 4)` force
  some dyadic multiple `2^e * y` to appear.
- `H2` (class `3 mod 4`): arbitrarily late one-step legal doors for `y ≡ 3 (mod 4)` force
  some dyadic multiple `2^e * y` to appear.

Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R1_H2_R1_H2_R1

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R1_H2_R1
open Classical

/-- In residue class `1 mod 4`, arbitrarily late one-step legal doors for `y` force
some dyadic multiple `2^e * y` to appear in A266191. -/
def H1 : Prop :=
  ∀ y : ℕ, y % 4 = 1 →
    (∀ B : ℕ, ∃ m w : ℕ, B ≤ m ∧ 0 < w ∧ w ∉ terms m ∧
      IsFibbinary (w * (a (m + 2) * a (m + 3))) ∧
      IsFibbinary (y * (a (m + 3) * w))) →
    ∃ e i : ℕ, 1 ≤ i ∧ a i = 2 ^ e * y

/-- In residue class `3 mod 4`, arbitrarily late one-step legal doors for `y` force
some dyadic multiple `2^e * y` to appear in A266191. -/
def H2 : Prop :=
  ∀ y : ℕ, y % 4 = 3 →
    (∀ B : ℕ, ∃ m w : ℕ, B ≤ m ∧ 0 < w ∧ w ∉ terms m ∧
      IsFibbinary (w * (a (m + 2) * a (m + 3))) ∧
      IsFibbinary (y * (a (m + 3) * w))) →
    ∃ e i : ℕ, 1 ≤ i ∧ a i = 2 ^ e * y

section Helpers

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

private lemma a_pos {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  rcases Nat.lt_or_ge n 4 with hlt | hge
  · rcases (show n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl
    · rw [one]; decide
    · rw [two]; decide
    · rw [three]; decide
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hge
    exact (choice_spec i).1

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
        rw [← hnext, show a (n + 4) * (a (n + 2) * a (n + 3)) = a (n + 4) * a (n + 3) * a (n + 2) by ring]
        exact hspec.2.2
      have hfib1 : IsFibbinary (x * (a (n + 2) * a (n + 3))) := by
        rw [show 2 * x * (a (n + 2) * a (n + 3)) = 2 * (x * (a (n + 2) * a (n + 3))) by ring] at hfib2
        exact (fib_double _).mp hfib2
      have hw := winner hx hnot_prev hfib1
      omega

private lemma drop_twos (n x e : ℕ) (hx : 0 < x) (h : 2 ^ e * x ∈ terms n) : x ∈ terms n := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    apply ih
    apply half_mem n (2 ^ e * x) (by positivity)
    rwa [show 2 * (2 ^ e * x) = 2 ^ (e + 1) * x by rw [pow_succ']; ring]

private lemma geom_fib_and_bound {c M : ℕ} (hgap : 2 * c < 2 ^ M) (hfib : IsFibbinary c) :
    ∀ k : ℕ, 2 * ((∑ j ∈ Finset.range k, 2 ^ (j * M)) * c) < 2 ^ (k * M) ∧
      IsFibbinary ((∑ j ∈ Finset.range k, 2 ^ (j * M)) * c) := by
  intro k
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_mul, mul_zero, pow_zero]
    exact ⟨by decide, by unfold IsFibbinary; decide⟩
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul]
    refine ⟨?_, ?_⟩
    · calc 2 * ((∑ j ∈ Finset.range k, 2 ^ (j * M)) * c + 2 ^ (k * M) * c)
          = 2 * ((∑ j ∈ Finset.range k, 2 ^ (j * M)) * c) + 2 ^ (k * M) * (2 * c) := by ring
        _ < 2 ^ (k * M) + 2 ^ (k * M) * (2 * c) := by omega
        _ ≤ 2 ^ (k * M) * (2 * c + 1) := by linarith
        _ ≤ 2 ^ (k * M) * 2 ^ M := Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ ((k + 1) * M) := by rw [← pow_add, show k * M + M = (k + 1) * M by ring]
    · exact fib_join ih.2 hfib ih.1

private lemma geom_dvd_of_odd {b M : ℕ} (hb : Odd b) :
    let d := Nat.totient b
    1 ≤ d ∧ b ∣ ∑ j ∈ Finset.range b, 2 ^ (j * (M * d)) := by
  intro d
  have hb_pos : 0 < b := hb.pos
  have hd_pos : 1 ≤ d := Nat.totient_pos.mpr hb_pos
  have hcop : Nat.Coprime (2 ^ M) b := Nat.Coprime.pow_left M (Nat.coprime_two_left.mpr hb)
  have hpow : (2 ^ M) ^ d ≡ 1 [MOD b] := Nat.ModEq.pow_totient hcop
  have hstep : ∀ j : ℕ, 2 ^ (j * (M * d)) ≡ 1 [MOD b] := by
    intro j
    rw [show j * (M * d) = (M * d) * j by ring, pow_mul, pow_mul]
    simpa only [one_pow] using hpow.pow j
  have hsum : (∑ j ∈ Finset.range b, 2 ^ (j * (M * d))) ≡ ∑ _j ∈ Finset.range b, 1 [MOD b] :=
    Nat.ModEq.sum fun j _ => hstep j
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hsum
  have hmod0 : (∑ j ∈ Finset.range b, 2 ^ (j * (M * d))) % b = 0 := by
    rw [Nat.ModEq] at hsum
    simpa only [Nat.mod_self] using hsum
  exact ⟨hd_pos, Nat.dvd_of_mod_eq_zero hmod0⟩

/-- Unconditional one-step door theorem from unbounded compatible odd terms:
if unbounded observed odd values `a i` satisfy `IsFibbinary (a i * t)` and odd `y`
satisfies `IsFibbinary (y * t)`, then `y` has arbitrarily late legal one-step doors. -/
theorem door_of_unbounded_joint {t y : ℕ} (ht : 0 < t)
    (hunb : ∀ B : ℕ, ∃ i : ℕ, 1 ≤ i ∧ Odd (a i) ∧ B < a i ∧ IsFibbinary (a i * t))
    (_hy : Odd y) (hfy : IsFibbinary (y * t)) :
    ∀ B : ℕ, ∃ m w : ℕ, B ≤ m ∧ 0 < w ∧ w ∉ terms m ∧
      IsFibbinary (w * (a (m + 2) * a (m + 3))) ∧
      IsFibbinary (y * (a (m + 3) * w)) := by
  intro B
  obtain ⟨i, hi1, _hodd, hgt, hfx⟩ := hunb (terms (B + 2)).sum
  have hi_ge : B + 2 ≤ i := by
    by_contra! hlt
    have hmem : a i ∈ terms (B + 2) := by
      have hm := mem_index (i := i - 1) (n := B + 2) (by omega)
      rwa [Nat.sub_add_cancel hi1] at hm
    exact hgt.not_ge (List.le_sum_of_mem hmem)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
  have hmB : B ≤ m := by omega
  let x := a (m + 2)
  have ha3_pos : 0 < a (m + 3) := a_pos (by omega)
  let b := (a (m + 3)).divMaxPow 2
  let v := padicValNat 2 (a (m + 3))
  have hb_spec : 2 ^ v * b = a (m + 3) := Nat.pow_padicValNat_mul_divMaxPow 2 (a (m + 3))
  have hb_odd : Odd b := Nat.odd_iff.mpr (by
    have := Nat.not_dvd_divMaxPow (by decide : 1 < 2) ha3_pos.ne'
    omega)
  let L := Nat.log 2 (max (x * t) (y * t)) + 2
  have hgap_max : 2 * max (x * t) (y * t) < 2 ^ L := by
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (max (x * t) (y * t))
    rw [show L = (Nat.log 2 (max (x * t) (y * t)) + 1) + 1 by unfold L; omega, pow_succ]
    omega
  obtain ⟨hd_pos, hdvd⟩ := geom_dvd_of_odd hb_odd (M := L)
  let d := Nat.totient b
  let M := L * d
  have hLM : L ≤ M := Nat.le_mul_of_pos_right L hd_pos
  have hpowLM : 2 ^ L ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hLM
  have hgap_x : 2 * (x * t) < 2 ^ M := lt_of_le_of_lt (by omega) (lt_of_lt_of_le hgap_max hpowLM)
  have hgap_y : 2 * (y * t) < 2 ^ M := lt_of_le_of_lt (by omega) (lt_of_lt_of_le hgap_max hpowLM)
  let Q := ∑ j ∈ Finset.range b, 2 ^ (j * M)
  have hQ_pos : 0 < Q := by
    have h0 : 0 ∈ Finset.range b := Finset.mem_range.mpr hb_odd.pos
    have hle : 2 ^ (0 * M) ≤ Q :=
      Finset.single_le_sum (f := fun j => 2 ^ (j * M)) (fun _ _ => Nat.zero_le _) h0
    have h1 : 1 ≤ Q := by simpa using hle
    omega
  obtain ⟨q, hq⟩ := hdvd
  change Q = b * q at hq
  have hq_pos : 0 < q := by
    by_contra! h0
    have hq0 : q = 0 := by omega
    have hQ0 : Q = 0 := by rw [hq, hq0, mul_zero]
    omega
  have hQx : IsFibbinary (Q * (x * t)) := (geom_fib_and_bound hgap_x hfx b).2
  have hQy : IsFibbinary (Q * (y * t)) := (geom_fib_and_bound hgap_y hfy b).2
  let w₀ := q * t
  have hw₀_pos : 0 < w₀ := Nat.mul_pos hq_pos ht
  let e' := (terms m).sum + 1
  let w := 2 ^ e' * w₀
  have hw_pos : 0 < w := by positivity
  have hw_not : w ∉ terms m := by
    intro hmem
    have hbig : (terms m).sum < w := by
      have hp : e' < 2 ^ e' := Nat.lt_two_pow_self
      have hle : 2 ^ e' ≤ 2 ^ e' * w₀ := Nat.le_mul_of_pos_right _ hw₀_pos
      unfold w e' at *
      omega
    exact hbig.not_ge (List.le_sum_of_mem hmem)
  have hw_x : IsFibbinary (w * (a (m + 2) * a (m + 3))) := by
    have heq : w * (a (m + 2) * a (m + 3)) = (Q * (x * t)) * 2 ^ (e' + v) := by
      rw [← hb_spec]
      unfold w w₀ x
      calc 2 ^ e' * (q * t) * (a (m + 2) * (2 ^ v * b))
          = ((b * q) * (a (m + 2) * t)) * (2 ^ e' * 2 ^ v) := by ring
        _ = (Q * (a (m + 2) * t)) * 2 ^ (e' + v) := by rw [← hq, ← pow_add]
    rw [heq, fib_scale]
    exact hQx
  have hw_y : IsFibbinary (y * (a (m + 3) * w)) := by
    have heq : y * (a (m + 3) * w) = (Q * (y * t)) * 2 ^ (e' + v) := by
      rw [← hb_spec]
      unfold w w₀
      calc y * (2 ^ v * b * (2 ^ e' * (q * t)))
          = ((b * q) * (y * t)) * (2 ^ e' * 2 ^ v) := by ring
        _ = (Q * (y * t)) * 2 ^ (e' + v) := by rw [← hq, ← pow_add]
    rw [heq, fib_scale]
    exact hQy
  exact ⟨m, w, hmB, hw_pos, hw_not, hw_x, hw_y⟩

end Helpers

/-- `H1` and `H2` imply `OMA.R_oeis_a266191_R1_H2_R1.H2`. -/
theorem main : H1 → H2 → OMA.R_oeis_a266191_R1_H2_R1.H2 := by
  intro h₁ h₂ t ht hunb y hy hfy
  have hdoor := door_of_unbounded_joint ht hunb hy hfy
  have hmod : y % 4 = 1 ∨ y % 4 = 3 := by
    have := Nat.odd_iff.mp hy
    omega
  have hray : ∃ e i : ℕ, 1 ≤ i ∧ a i = 2 ^ e * y := by
    rcases hmod with h1 | h3
    · exact h₁ y h1 hdoor
    · exact h₂ y h3 hdoor
  obtain ⟨e, i, hi, hia⟩ := hray
  have hmem : 2 ^ e * y ∈ terms i := by
    have hm := mem_index (i := i - 1) (n := i) (by omega)
    rwa [Nat.sub_add_cancel hi, hia] at hm
  exact occurs (drop_twos i y e hy.pos hmem)

end OMA.R_oeis_a266191_R1_H2_R1_H2_R1
