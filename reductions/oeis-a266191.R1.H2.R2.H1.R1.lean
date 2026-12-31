import OMAReductions.R_oeis_a266191_R1_H2_R2

/-!
# A266191. Eliminating radius-8 shared multipliers in R1.H2.R2.H1 via class-1 recurrence and one-step doors

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R1_H2_R2.H1` (merged PR #404021).
Background credit: @JensFred (#138224), @AtTheGallows (#240814), @MonMothma1ABY (#392646),
and our merged R2 (#344571), R1.H1.R2 (#401195), and R5 (#404010).
License: Apache 2.0.

`R1.H2.R2.H1` asks for local radius-8 shared-multiplier ray transfer within residue class
`1 mod 4`. Using greedy fairness (`force_hit`) to upgrade seen-ray cofinal compatibility of
`x` to all positive even levels `2^(e+1) * x`, and then applying our unconditional Euler-theorem
one-step door lemma (`door_of_high_joint`, absorbing `oddP (a (m + 3))` via separated binary
block sums of `t`), we completely eliminate `x`, the shared multiplier `t`, and radius `8`:
- `H1`: class `1 mod 4` seen-ray cofinal compatibility (`x ∈ terms n → ∀ B, ∃ m ≥ B, IsFibbinary (x * (a(m+2)*a(m+3)))`).
- `H2`: class `1 mod 4` one-step legal doors force a dyadic ray hit `∃ j n, 2^j * y ∈ terms n`.

Pure `ℕ` arithmetic (zero `ℝ`, zero `sorry`). Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R1_H2_R2_H1_R1

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R1_H2_R2
open Classical

/-- Class `1 mod 4` seen-ray cofinal compatibility: every already-seen `x ≡ 1 (mod 4)`
in `terms n` is compatible with `a (m + 2) * a (m + 3)` at arbitrarily late stages `m`. -/
def H1 : Prop :=
  ∀ x n : ℕ, x % 4 = 1 → x ∈ terms n →
    ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ IsFibbinary (x * (a (m + 2) * a (m + 3)))

/-- Class `1 mod 4` one-step legal doors force a dyadic ray hit `∃ j n, 2^j * y ∈ terms n`. -/
def H2 : Prop :=
  ∀ y : ℕ, y % 4 = 1 →
    (∀ B : ℕ, ∃ m w : ℕ, B ≤ m ∧ 0 < w ∧ w ∉ terms m ∧
      IsFibbinary (w * (a (m + 2) * a (m + 3))) ∧
      IsFibbinary (y * (a (m + 3) * w))) →
    ∃ j n : ℕ, 2 ^ j * y ∈ terms n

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

private lemma fib_join {x y M : ℕ} (hx : IsFibbinary x) (hy : IsFibbinary y)
    (hgap : 2 * x < 2 ^ M) : IsFibbinary (x + 2 ^ M * y) := by
  by_cases hM : M = 0
  · subst hM
    have hx0 : x = 0 := by omega
    subst hx0
    simpa using hy
  · have hM1 : 1 ≤ M := by omega
    have hx_half : x < 2 ^ (M - 1) := by
      have hpow : 2 ^ M = 2 * 2 ^ (M - 1) := by
        conv_lhs => rw [show M = (M - 1) + 1 by omega]
        rw [pow_succ, mul_comm]
      omega
    have hx_lt : x < 2 ^ M := by omega
    have low (i : ℕ) (hi : i < M) : (x + 2 ^ M * y).testBit i = x.testBit i := by
      have h := Nat.testBit_mod_two_pow (x + 2 ^ M * y) M i
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx_lt] at h
      simpa only [hi, decide_true, Bool.true_and] using h.symm
    have high (i : ℕ) : (x + 2 ^ M * y).testBit (i + M) = y.testBit i := by
      rw [Nat.testBit_add, Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt hx_lt, zero_add]
    apply (fib_bits _).mpr
    intro i
    rcases lt_trichotomy (i + 1) M with hlt | heq | hgt
    · rw [low i (by omega), low (i + 1) hlt]
      exact (fib_bits _).mp hx i
    · have hi : i = M - 1 := by omega
      rw [hi, low (M - 1) (by omega), Nat.testBit_lt_two_pow hx_half]
      simp
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' (show M ≤ i by omega)
      rw [hj, show j + M + 1 = j + 1 + M by omega, high j, high (j + 1)]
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

private lemma many_hits_of_cofinal {P : ℕ → Prop} (hcof : ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ P m) :
    ∀ t : ℕ, ∃ N : ℕ, t ≤ ((Finset.range N).filter P).card := by
  intro t
  induction t with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ t ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨m, hmN, hPm⟩ := hcof N
    refine ⟨m + 1, ?_⟩
    have hsub : (Finset.range N).filter P ⊆ (Finset.range (m + 1)).filter P :=
      Finset.filter_subset_filter _ (Finset.range_mono (by omega))
    have hmem : m ∈ (Finset.range (m + 1)).filter P :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self m), hPm⟩
    have hnot : m ∉ (Finset.range N).filter P := fun hm =>
      (Nat.not_lt_of_ge hmN) (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
    have hssub : (Finset.range N).filter P ⊂ (Finset.range (m + 1)).filter P :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hnot (heq ▸ hmem)⟩
    have hlt := Finset.card_lt_card hssub
    omega

private lemma high_of_cofinal {x : ℕ} (hx : 0 < x)
    (hcof : ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ IsFibbinary (x * (a (m + 2) * a (m + 3)))) :
    ∀ e : ℕ, ∃ i : ℕ, 1 ≤ i ∧ a i = 2 ^ (e + 1) * x := by
  intro e
  let k := 2 ^ (e + 1) * x
  have hk_pos : 0 < k := by positivity
  have hcof_k : ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ IsFibbinary (k * (a (m + 2) * a (m + 3))) := by
    intro B
    obtain ⟨m, hmB, hf⟩ := hcof B
    refine ⟨m, hmB, ?_⟩
    have heq : k * (a (m + 2) * a (m + 3)) = x * (a (m + 2) * a (m + 3)) * 2 ^ (e + 1) := by
      dsimp only [k]; ring
    rw [heq, fib_scale]
    exact hf
  obtain ⟨N, hN⟩ := many_hits_of_cofinal hcof_k (k + 1)
  have hmem : k ∈ terms N := force_hit hk_pos (by omega)
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
  exact ⟨j + 1, by omega, (at_index hj).trans hget⟩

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

private lemma door_of_high_joint {x y t : ℕ} (hx : Odd x) (ht : 0 < t)
    (hfx : IsFibbinary (x * t)) (hfy : IsFibbinary (y * t))
    (hhigh : ∀ e : ℕ, ∃ i : ℕ, 1 ≤ i ∧ a i = 2 ^ (e + 1) * x) :
    ∀ B : ℕ, ∃ m w : ℕ, B ≤ m ∧ 0 < w ∧ w ∉ terms m ∧
      IsFibbinary (w * (a (m + 2) * a (m + 3))) ∧
      IsFibbinary (y * (a (m + 3) * w)) := by
  intro B
  let e := (terms (B + 2)).sum + 1
  obtain ⟨i, hi1, hia⟩ := hhigh e
  have hgt : (terms (B + 2)).sum < a i := by
    rw [hia]
    have hp : e + 1 < 2 ^ (e + 1) := Nat.lt_two_pow_self
    have hle : 2 ^ (e + 1) ≤ 2 ^ (e + 1) * x := Nat.le_mul_of_pos_right _ hx.pos
    exact lt_of_lt_of_le (lt_trans (by dsimp only [e]; omega) hp) hle
  have hi_ge : B + 2 ≤ i := by
    by_contra! hlt
    have hmem : a i ∈ terms (B + 2) := by
      have hm := mem_index (i := i - 1) (n := B + 2) (by omega)
      rwa [Nat.sub_add_cancel hi1] at hm
    exact hgt.not_ge (List.le_sum_of_mem hmem)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
  have hmB : B ≤ m := by omega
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
      exact lt_of_lt_of_le (lt_trans (Nat.lt_succ_self _) hp) hle
    exact hbig.not_ge (List.le_sum_of_mem hmem)
  have hw_x : IsFibbinary (w * (a (m + 2) * a (m + 3))) := by
    have heq : w * (a (m + 2) * a (m + 3)) = (Q * (x * t)) * 2 ^ (e' + (e + 1) + v) := by
      rw [hia, ← hb_spec]
      unfold w w₀
      calc 2 ^ e' * (q * t) * (2 ^ (e + 1) * x * (2 ^ v * b))
          = ((b * q) * (x * t)) * (2 ^ e' * 2 ^ (e + 1) * 2 ^ v) := by ring
        _ = (Q * (x * t)) * 2 ^ (e' + (e + 1) + v) := by
            rw [← hq, ← pow_add 2 e', ← pow_add 2 (e' + (e + 1))]
    rw [heq, fib_scale]
    exact hQx
  have hw_y : IsFibbinary (y * (a (m + 3) * w)) := by
    have heq : y * (a (m + 3) * w) = (Q * (y * t)) * 2 ^ (e' + v) := by
      rw [← hb_spec]
      unfold w w₀
      calc y * (2 ^ v * b * (2 ^ e' * (q * t)))
          = ((b * q) * (y * t)) * (2 ^ e' * 2 ^ v) := by ring
        _ = (Q * (y * t)) * 2 ^ (e' + v) := by rw [← hq, ← pow_add 2 e']
    rw [heq, fib_scale]
    exact hQy
  exact ⟨m, w, hmB, hw_pos, hw_not, hw_x, hw_y⟩

end Helpers

theorem main : H1 → H2 → OMA.R_oeis_a266191_R1_H2_R2.H1 := by
  intro h₁ h₂ x y hx1 hy1 _ _ _ ⟨t, ht, hfx, hfy⟩ ⟨n, hmem⟩
  have hx_odd : Odd x := Nat.odd_iff.mpr (by omega)
  have hhigh := high_of_cofinal hx_odd.pos (h₁ x n hx1 hmem)
  exact h₂ y hy1 (door_of_high_joint hx_odd ht hfx hfy hhigh)

end OMA.R_oeis_a266191_R1_H2_R2_H1_R1
