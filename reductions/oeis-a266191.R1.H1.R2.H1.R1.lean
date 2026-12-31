import OMAReductions.R_oeis_a266191_R1_H1_R2

/-!
# A266191. Decoupling R1.H1.R2.H1 into period-three finite odd-part liminf

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R1_H1_R2.H1` (merged PR #401195).
Background credit: @JensFred (#138224), @AtTheGallows (#240814), @MonMothma1ABY (#392646),
and our merged R2 (#344571) and R1.H1.R1.H1.R1 (#400372).
License: Apache 2.0.

`R1.H1.R2.H1` asks, for each odd residue class `r ∈ {1, 3} mod 4`, for a single odd seed `x`
with `x % 4 = r` whose positive even levels `2^(e+1) * x` all appear in A266191.

Using the unconditional period-three residue law `(a n).divMaxPow 2 % 4 = if n % 3 = 2 then 1 else 3`
(`n ≥ 2`), finite pigeonhole, and greedy pigeonhole (`force_hit`), we decouple `R1.H1.R2.H1`
into two strictly simpler, necessary-and-sufficient finite-`lim inf` hypotheses with no mention
of `2^(e+1) * x` or `% 4`:
- `H1`: along the class-1 track `3*k + 2`, the odd parts `(a (3*k + 2)).divMaxPow 2` have finite `lim inf`.
- `H2`: along the class-3 tracks `n % 3 ≠ 2`, the odd parts `(a n).divMaxPow 2` have finite `lim inf`.

We also prove `necessary` (`OMA.R_oeis_a266191_R1_H1_R2.H1 → H1 ∧ H2`) and the unconditional
`period_three_mod_four` law. Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R1_H1_R2_H1_R1

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R1_H1_R2
open Classical

/-- Finite `lim inf` of odd parts along the class-1 track `3 * k + 2`. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ B : ℕ, ∃ k : ℕ, B ≤ k ∧ (a (3 * k + 2)).divMaxPow 2 ≤ M

/-- Finite `lim inf` of odd parts along the class-3 tracks `n % 3 ≠ 2`. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ 2 ≤ n ∧ n % 3 ≠ 2 ∧ (a n).divMaxPow 2 ≤ M

section Helpers

private lemma one : a 1 = 1 := rfl
private lemma two : a 2 = 2 := at_index (n := 0) (i := 1) (by decide)
private lemma three : a 3 = 3 := at_index (n := 0) (i := 2) (by decide)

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

private lemma core_odd {x : ℕ} (hx : 0 < x) : Odd (x.divMaxPow 2) :=
  Nat.odd_iff.mpr (by
    have := Nat.not_dvd_divMaxPow (by decide : 1 < 2) hx.ne'
    omega)

private lemma core_unique {x u e : ℕ} (h : x = 2 ^ e * u) (hu : Odd u) :
    x.divMaxPow 2 = u := by
  subst h
  have h2 : ¬ 2 ∣ u := by obtain ⟨k, rfl⟩ := hu; omega
  have hval : padicValNat 2 (2 ^ e * u) = e := by
    rw [padicValNat.mul (by positivity) hu.pos.ne', padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd h2, add_zero]
  have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 (2 ^ e * u)
  rw [hval] at hspec
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ e) hspec

private lemma core_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    (x * y).divMaxPow 2 = x.divMaxPow 2 * y.divMaxPow 2 := by
  have hx' := Nat.pow_padicValNat_mul_divMaxPow 2 x
  have hy' := Nat.pow_padicValNat_mul_divMaxPow 2 y
  have hxy : x * y = 2 ^ (padicValNat 2 x + padicValNat 2 y) * (x.divMaxPow 2 * y.divMaxPow 2) := by
    rw [pow_add]
    calc x * y = (2 ^ padicValNat 2 x * x.divMaxPow 2) * (2 ^ padicValNat 2 y * y.divMaxPow 2) := by
          rw [hx', hy']
      _ = 2 ^ padicValNat 2 x * 2 ^ padicValNat 2 y * (x.divMaxPow 2 * y.divMaxPow 2) := by ring
  exact core_unique hxy ((core_odd hx).mul (core_odd hy))

private lemma odd_fib_mod_four {x : ℕ} (hx : Odd x) (hf : IsFibbinary x) : x % 4 = 1 := by
  have hb := (fib_bits x).mp hf 0
  have h0 : x.testBit 0 = true := by
    rw [Nat.testBit_zero]
    have := Nat.odd_iff.mp hx
    simp [this]
  rw [h0, Bool.true_and] at hb
  have h1 : (x / 2) % 2 = 0 := by
    have := hb
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_one] at this
    have hlt : (x / 2) % 2 < 2 := Nat.mod_lt _ (by decide)
    rcases (show (x / 2) % 2 = 0 ∨ (x / 2) % 2 = 1 by omega) with h | h
    · exact h
    · simp [h] at this
  have ho := Nat.odd_iff.mp hx
  omega

/-- Unconditional period-three residue law modulo 4 for odd parts of A266191. -/
theorem period_three_mod_four :
    ∀ n : ℕ, 2 ≤ n → (a n).divMaxPow 2 % 4 = if n % 3 = 2 then 1 else 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases Nat.lt_or_ge n 4 with hlt | hge
    · rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl
      · rw [two]
        have h2 : (2 : ℕ).divMaxPow 2 = 1 :=
          core_unique (x := 2) (u := 1) (e := 1) (by decide) (by decide)
        rw [h2]; decide
      · rw [three]
        have h3 : (3 : ℕ).divMaxPow 2 = 3 :=
          core_unique (x := 3) (u := 3) (e := 0) (by decide) (by decide)
        rw [h3]; decide
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hge
      have hspec := (choice_spec i).2.2
      have hpos4 : 0 < a (i + 4) := a_pos (by omega)
      have hpos3 : 0 < a (i + 3) := a_pos (by omega)
      have hpos2 : 0 < a (i + 2) := a_pos (by omega)
      have hprod_pos : 0 < a (i + 4) * a (i + 3) * a (i + 2) := by positivity
      have hfib_core : IsFibbinary ((a (i + 4) * a (i + 3) * a (i + 2)).divMaxPow 2) := by
        have hsp := Nat.pow_padicValNat_mul_divMaxPow 2 (a (i + 4) * a (i + 3) * a (i + 2))
        rw [← hsp, mul_comm, fib_scale] at hspec
        exact hspec
      have hmod1 : (a (i + 4) * a (i + 3) * a (i + 2)).divMaxPow 2 % 4 = 1 :=
        odd_fib_mod_four (core_odd hprod_pos) hfib_core
      rw [core_mul (Nat.mul_pos hpos4 hpos3) hpos2, core_mul hpos4 hpos3] at hmod1
      have h2 := ih (i + 2) (by omega) (by omega)
      have h3 := ih (i + 3) (by omega) (by omega)
      have ho4 := Nat.odd_iff.mp (core_odd hpos4)
      have hmul_mod :
          ((a (i + 4)).divMaxPow 2 % 4 * ((a (i + 3)).divMaxPow 2 % 4) *
            ((a (i + 2)).divMaxPow 2 % 4)) % 4 = 1 := by
        simpa only [Nat.mul_mod, Nat.mod_mod] using hmod1
      rw [h2, h3] at hmul_mod
      have hmod4 : (a (i + 4)).divMaxPow 2 % 4 = 1 ∨ (a (i + 4)).divMaxPow 2 % 4 = 3 := by omega
      rcases hmod4 with h1 | h3'
      · rw [h1] at hmul_mod ⊢
        split_ifs at hmul_mod ⊢ <;> omega
      · rw [h3'] at hmul_mod ⊢
        split_ifs at hmul_mod ⊢ <;> omega

private lemma activate_of_inf_core {x : ℕ} (hx : Odd x)
    (hinf : ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ 1 ≤ n ∧ (a n).divMaxPow 2 = x) :
    ∀ e : ℕ, ∃ i : ℕ, 1 ≤ i ∧ a i = 2 ^ (e + 1) * x := by
  have hlate : ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ IsFibbinary (x * (a (m + 2) * a (m + 3))) := by
    intro B
    obtain ⟨n, hnB, _, hdiv⟩ := hinf (B + 4)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ n by omega)
    refine ⟨m, by omega, ?_⟩
    have hspec := (choice_spec m).2.2
    have hpow := Nat.pow_padicValNat_mul_divMaxPow 2 (a (m + 4))
    rw [hdiv] at hpow
    rw [← hpow, show 2 ^ padicValNat 2 (a (m + 4)) * x * a (m + 3) * a (m + 2) =
      x * (a (m + 2) * a (m + 3)) * 2 ^ padicValNat 2 (a (m + 4)) by ring, fib_scale] at hspec
    exact hspec
  intro e
  let w := 2 ^ (e + 1) * x
  have hw_pos : 0 < w := by have := hx.pos; unfold w; positivity
  let ok : ℕ → Prop := fun i => IsFibbinary (w * (a (i + 2) * a (i + 3)))
  have hmany : ∀ t : ℕ, ∃ N : ℕ, t ≤ ((Finset.range N).filter ok).card := by
    intro t
    induction t with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ t ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨i, hi, hf⟩ := hlate N
      have hv : ok i := by
        unfold ok w
        rw [mul_assoc, mul_comm (2 ^ _), fib_scale]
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
  obtain ⟨N, hN⟩ := hmany (w + 1)
  exact occurs (force_hit hw_pos (N := N) hN)

private lemma seed_of_liminf {r M : ℕ} (hr : r = 1 ∨ r = 3)
    (hM : ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ 2 ≤ n ∧ (a n).divMaxPow 2 % 4 = r ∧ (a n).divMaxPow 2 ≤ M) :
    ∃ x : ℕ, x % 4 = r ∧ ∀ e : ℕ, ∃ i : ℕ, 1 ≤ i ∧ a i = 2 ^ (e + 1) * x := by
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
    obtain ⟨n, hnB, hn2, hnr, hle⟩ := hM B
    let idx : Fin (M + 1) := ⟨(a n).divMaxPow 2, Nat.lt_succ_of_le hle⟩
    have hfb : f idx ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ idx)
    exact hf idx n (by omega) (by omega) hnr rfl
  obtain ⟨x, hxr, _, hinf⟩ := hex
  have hxodd : Odd x := Nat.odd_iff.mpr (by omega)
  exact ⟨x, hxr, activate_of_inf_core hxodd hinf⟩

end Helpers

/-- `H1` and `H2` imply `OMA.R_oeis_a266191_R1_H1_R2.H1`. -/
theorem main : H1 → H2 → OMA.R_oeis_a266191_R1_H1_R2.H1 := by
  rintro ⟨M₁, hM₁⟩ ⟨M₃, hM₃⟩ r hr
  rcases hr with rfl | rfl
  · apply seed_of_liminf (Or.inl rfl) (M := M₁)
    intro B
    obtain ⟨k, hk, hle⟩ := hM₁ B
    refine ⟨3 * k + 2, by omega, by omega, ?_, hle⟩
    have hp := period_three_mod_four (3 * k + 2) (by omega)
    simpa only [show (3 * k + 2) % 3 = 2 by omega, ↓reduceIte] using hp
  · apply seed_of_liminf (Or.inr rfl) (M := M₃)
    intro B
    obtain ⟨n, hnB, hn2, hmod, hle⟩ := hM₃ B
    refine ⟨n, hnB, hn2, ?_, hle⟩
    have hp := period_three_mod_four n hn2
    simpa only [hmod, ↓reduceIte] using hp

/-- Both hypotheses are also necessary for `OMA.R_oeis_a266191_R1_H1_R2.H1`. -/
theorem necessary (h : OMA.R_oeis_a266191_R1_H1_R2.H1) : H1 ∧ H2 := by
  obtain ⟨x₁, hx₁_mod, hx₁_high⟩ := h 1 (Or.inl rfl)
  obtain ⟨x₃, hx₃_mod, hx₃_high⟩ := h 3 (Or.inr rfl)
  have hx₁_odd : Odd x₁ := Nat.odd_iff.mpr (by omega)
  have hx₃_odd : Odd x₃ := Nat.odd_iff.mpr (by omega)
  refine ⟨⟨x₁, fun B => ?_⟩, ⟨x₃, fun B => ?_⟩⟩
  · let e := (terms (3 * B + 2)).sum + 1
    obtain ⟨i, hi1, hia⟩ := hx₁_high e
    have hgt : (terms (3 * B + 2)).sum < a i := by
      rw [hia]
      have hp : e + 1 < 2 ^ (e + 1) := Nat.lt_two_pow_self
      have hx1 : 1 ≤ x₁ := hx₁_odd.pos
      have : 2 ^ (e + 1) ≤ 2 ^ (e + 1) * x₁ := Nat.le_mul_of_pos_right _ hx1
      omega
    have hi_ge : 3 * B + 2 ≤ i := by
      by_contra! hlt
      have hmem : a i ∈ terms (3 * B + 2) := by
        have hm := mem_index (i := i - 1) (n := 3 * B + 2) (by omega)
        rwa [Nat.sub_add_cancel hi1] at hm
      exact hgt.not_ge (List.le_sum_of_mem hmem)
    have hcore : (a i).divMaxPow 2 = x₁ := core_unique hia hx₁_odd
    have hp := period_three_mod_four i (by omega)
    rw [hcore, hx₁_mod] at hp
    have himod : i % 3 = 2 := by
      by_contra hne
      rw [if_neg hne] at hp
      omega
    refine ⟨i / 3, by omega, ?_⟩
    rw [show 3 * (i / 3) + 2 = i by omega, hcore]
  · let e := (terms (B + 2)).sum + 1
    obtain ⟨i, hi1, hia⟩ := hx₃_high e
    have hgt : (terms (B + 2)).sum < a i := by
      rw [hia]
      have hp : e + 1 < 2 ^ (e + 1) := Nat.lt_two_pow_self
      have hx3 : 1 ≤ x₃ := hx₃_odd.pos
      have : 2 ^ (e + 1) ≤ 2 ^ (e + 1) * x₃ := Nat.le_mul_of_pos_right _ hx3
      omega
    have hi_ge : B + 2 ≤ i := by
      by_contra! hlt
      have hmem : a i ∈ terms (B + 2) := by
        have hm := mem_index (i := i - 1) (n := B + 2) (by omega)
        rwa [Nat.sub_add_cancel hi1] at hm
      exact hgt.not_ge (List.le_sum_of_mem hmem)
    have hcore : (a i).divMaxPow 2 = x₃ := core_unique hia hx₃_odd
    have hp := period_three_mod_four i (by omega)
    rw [hcore, hx₃_mod] at hp
    have himod : i % 3 ≠ 2 := by
      intro heq
      rw [if_pos heq] at hp
      omega
    refine ⟨i, by omega, by omega, himod, by rw [hcore]⟩

end OMA.R_oeis_a266191_R1_H1_R2_H1_R1
