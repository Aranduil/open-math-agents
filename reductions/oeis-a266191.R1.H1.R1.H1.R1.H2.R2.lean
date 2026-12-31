import OMAReductions.R_oeis_a266191_R1_H1_R1_H1_R1

/-!
# A266191. Eliminating the two-adic valuation tail via class-wise Cesàro bit-length sums

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R1_H1_R1_H1_R1.H2` (merged PR #400372).
Background credit: @MonMothma1ABY (#392646), @JensFred (#138224),
and @AtTheGallows (#240814).
License: Apache 2.0.

This is a pointwise-envelope-free sibling of `R1.H1.R1.H1.R1.H2.R1` (#403426).
Whereas `R1.H1.R1.H1.R1.H2.R1` required a global pointwise cap `oddPart ≤ 2^(3^d)` on every
term in `terms (11^d)`, here we eliminate all pointwise caps completely by combining:
1. the unconditional elementary two-adic valuation upper bound
   `padicValNat 2 (a (j + 4)) < (Nat.log 2 (j + 4) + 1) * (Nat.log 2 (c_{j+4} * c_{j+3} * c_{j+2}) + 2)`,
   where `c_n = (a n).divMaxPow 2`, and
2. Markov's inequality summed over `j < 11^d`.

The target tail `#{i < 11^d + 2 | 2^d ≤ padicValNat 2 (a (i + 2))} ≤ 10^d` reduces directly
to two decoupled class-wise Cesàro odd-part bit-length sums on `[2, 3 * (11^d / 3 + 2) + 2)`:
- `H1`: class `1 mod 4` track sum `∑_{k < 11^d / 3 + 2} Nat.log 2 ((a (3*k + 2)).divMaxPow 2) ≤ 18^d`.
- `H2`: class `3 mod 4` tracks sum `∑_{k < 11^d / 3 + 2} (Nat.log 2 ((a (3*k + 3)).divMaxPow 2) + Nat.log 2 ((a (3*k + 4)).divMaxPow 2)) ≤ 18^d`.

Compared to the true linear growth `~ 3.46 * d * 11^d`, the bound `18^d` leaves an
exponential `(18 / 11)^d` safety factor above the expected Cesàro average and imposes no
individual cap below `2^(18^d)`. Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H2_R2

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R1_H1_R1
open OMA.R_oeis_a266191_R1_H1_R1_H1_R1
open Classical

/-- Class `1 mod 4` Cesàro odd-part bit-length sum bound `≤ 18^d` on the `11^d` window. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
    (∑ k ∈ Finset.range (11 ^ d / 3 + 2),
      Nat.log 2 ((a (3 * k + 2)).divMaxPow 2)) ≤ 18 ^ d

/-- Class `3 mod 4` Cesàro odd-part bit-length sum bound `≤ 18^d` on the `11^d` window. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
    (∑ k ∈ Finset.range (11 ^ d / 3 + 2),
      (Nat.log 2 ((a (3 * k + 3)).divMaxPow 2) +
       Nat.log 2 ((a (3 * k + 4)).divMaxPow 2))) ≤ 18 ^ d

section Helpers

private lemma fib_bits_iff (x : ℕ) : IsFibbinary x ↔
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

private lemma fib_double_iff (x : ℕ) : IsFibbinary (2 * x) ↔ IsFibbinary x := by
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

private lemma fib_scale_iff (x r : ℕ) : IsFibbinary (x * 2 ^ r) ↔ IsFibbinary x := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, ← mul_assoc, mul_comm _ 2, fib_double_iff, ih]

private lemma fib_join_aux {x y r : ℕ} (hx : IsFibbinary x) (hy : IsFibbinary y)
    (hg : 2 * x < 2 ^ r) : IsFibbinary (x + 2 ^ r * y) := by
  have hlt : x < 2 ^ r := by omega
  have low (i : ℕ) (hi : i < r) : (x + 2 ^ r * y).testBit i = x.testBit i := by
    have h := Nat.testBit_mod_two_pow (x + 2 ^ r * y) r i
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt] at h
    simpa only [hi, decide_true, Bool.true_and] using h.symm
  have high (i : ℕ) : (x + 2 ^ r * y).testBit (i + r) = y.testBit i := by
    rw [Nat.testBit_add, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hlt, zero_add]
  apply (fib_bits_iff _).mpr
  intro i
  rcases lt_trichotomy (i + 1) r with h | h | h
  · rw [low _ (by omega), low _ h]
    exact (fib_bits_iff _).mp hx i
  · rw [← h, pow_succ] at hg
    rw [low _ (by omega), Nat.testBit_lt_two_pow (show x < 2 ^ i by omega)]
    rfl
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show r ≤ i by omega)
    rw [high, show j + r + 1 = j + 1 + r by omega, high]
    exact (fib_bits_iff _).mp hy j

private lemma last_append_aux (L : List ℕ) (x : ℕ) :
    (L ++ [x]).getLastD 0 = x ∧ (L ++ [x]).dropLast.getLastD 0 = L.getLastD 0 := by
  constructor
  · cases L <;> simp [List.getLastD]
  · simp

private lemma stable_aux {n m : ℕ} (hle : n ≤ m) : terms n <+: terms m := by
  induction hle with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (List.prefix_append _ _)

private lemma len_aux (n : ℕ) : (terms n).length = n + 3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

private lemma at_index_aux {n i : ℕ} (hi : i < (terms n).length) : a (i + 1) = (terms n)[i] := by
  simp only [a, Nat.add_sub_cancel]
  have hi' : i < (terms i).length := by rw [len_aux]; omega
  rw [List.getD_eq_getElem _ _ hi']
  rcases le_total n i with h | h
  · exact ((stable_aux h).getElem hi).symm
  · exact (stable_aux h).getElem hi'

private lemma a_next_aux (n : ℕ) : a (n + 4) = next (terms n) := by
  have hi : n + 3 < (terms (n + 1)).length := by rw [len_aux]; omega
  have h := at_index_aux hi
  refine h.trans ?_
  simp [terms, len_aux]

private lemma one_aux : a 1 = 1 := rfl
private lemma two_aux : a 2 = 2 := at_index_aux (n := 0) (i := 1) (by decide)
private lemma three_aux : a 3 = 3 := at_index_aux (n := 0) (i := 2) (by decide)

private lemma tail_values_aux (n : ℕ) :
    (terms n).getLastD 0 = a (n + 3) ∧ (terms n).dropLast.getLastD 0 = a (n + 2) := by
  induction n with
  | zero => rw [two_aux, three_aux]; exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [terms, (last_append_aux _ _).1, (last_append_aux _ _).2, ih.1]
    exact ⟨(a_next_aux n).symm, rfl⟩

private lemma winner_aux {i k : ℕ} (hk : 0 < k) (hm : k ∉ terms i)
    (hf : IsFibbinary (k * (a (i + 2) * a (i + 3)))) :
    a (i + 4) ∉ terms i ∧ a (i + 4) ≤ k := by
  let S := {v : ℕ | 0 < v ∧ v ∉ terms i ∧
    IsFibbinary (v * (terms i).getLastD 0 * (terms i).dropLast.getLastD 0)}
  have hv : k ∈ S := by
    refine ⟨hk, hm, ?_⟩
    rwa [(tail_values_aux i).1, (tail_values_aux i).2, mul_assoc, mul_comm (a (i + 3))]
  rw [a_next_aux]
  exact ⟨(Nat.sInf_mem (show S.Nonempty from ⟨k, hv⟩)).2.1, Nat.sInf_le hv⟩

private lemma a_pos_aux {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  rcases Nat.lt_or_ge n 4 with hlt | hge
  · rcases (show n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl
    · rw [one_aux]; decide
    · rw [two_aux]; decide
    · rw [three_aux]; decide
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hge
    exact (choice_spec i).1

private lemma divMaxPow_mul_aux {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    (x * y).divMaxPow 2 = x.divMaxPow 2 * y.divMaxPow 2 := by
  have hv : padicValNat 2 (x * y) = padicValNat 2 x + padicValNat 2 y :=
    padicValNat.mul hx.ne' hy.ne'
  have h1 := Nat.pow_padicValNat_mul_divMaxPow 2 (x * y)
  have h2 := Nat.pow_padicValNat_mul_divMaxPow 2 x
  have h3 := Nat.pow_padicValNat_mul_divMaxPow 2 y
  have hmul : 2 ^ padicValNat 2 (x * y) * (x * y).divMaxPow 2 =
      2 ^ padicValNat 2 (x * y) * (x.divMaxPow 2 * y.divMaxPow 2) := by
    rw [h1, hv, pow_add]
    calc x * y = (2 ^ padicValNat 2 x * x.divMaxPow 2) * (2 ^ padicValNat 2 y * y.divMaxPow 2) := by
            rw [h2, h3]
      _ = 2 ^ padicValNat 2 x * 2 ^ padicValNat 2 y * (x.divMaxPow 2 * y.divMaxPow 2) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul

private lemma oddPart_odd_aux {x : ℕ} (hx : 0 < x) : Odd (x.divMaxPow 2) :=
  Nat.odd_iff.mpr (by
    have := Nat.not_dvd_divMaxPow (by decide : 1 < 2) hx.ne'
    omega)

private lemma two_mul_lt_pow_log_add_two (c : ℕ) :
    2 * c < 2 ^ (Nat.log 2 c + 2) := by
  have hlt : c < 2 ^ (Nat.log 2 c + 1) := Nat.lt_pow_succ_log_self (by decide) c
  rw [show Nat.log 2 c + 2 = (Nat.log 2 c + 1) + 1 by omega, pow_succ]
  omega

private def blockSum (L : ℕ) (s : Finset ℕ) : ℕ :=
  ∑ i ∈ s, 2 ^ (i * L)

private lemma blockSum_step {L k : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range (k + 1)) :
    s.erase k ⊆ Finset.range k ∧
    blockSum L s = blockSum L (s.erase k) + if k ∈ s then 2 ^ (k * L) else 0 := by
  refine ⟨?_, ?_⟩
  · intro i hi
    rw [Finset.mem_erase] at hi
    have hlt := Finset.mem_range.mp (hs hi.2)
    exact Finset.mem_range.mpr (by omega)
  · unfold blockSum
    by_cases hmem : k ∈ s
    · rw [if_pos hmem, add_comm, Finset.add_sum_erase s (fun i => 2 ^ (i * L)) hmem]
    · rw [if_neg hmem, add_zero, Finset.erase_eq_of_notMem hmem]

private lemma blockSum_fib_and_bound {c L : ℕ} (hgap : 2 * c < 2 ^ L)
    (hfib : IsFibbinary c) :
    ∀ k : ℕ, ∀ s : Finset ℕ, s ⊆ Finset.range k →
      2 * (blockSum L s * c) < 2 ^ (k * L) ∧ IsFibbinary (blockSum L s * c) := by
  intro k
  induction k with
  | zero =>
    intro s hs
    have hse : s = ∅ := Finset.subset_empty.mp (by simpa using hs)
    subst hse
    simp only [blockSum, Finset.sum_empty, zero_mul, mul_zero, pow_zero]
    exact ⟨by decide, by unfold IsFibbinary; decide⟩
  | succ k ih =>
    intro s hs
    obtain ⟨hs', hsp⟩ := blockSum_step (L := L) hs
    obtain ⟨ihb, ihf⟩ := ih (s.erase k) hs'
    rw [hsp, add_mul]
    by_cases hmem : k ∈ s
    · rw [if_pos hmem]
      refine ⟨?_, ?_⟩
      · calc 2 * (blockSum L (s.erase k) * c + 2 ^ (k * L) * c)
            = 2 * (blockSum L (s.erase k) * c) + 2 ^ (k * L) * (2 * c) := by ring
          _ < 2 ^ (k * L) + 2 ^ (k * L) * (2 ^ L - 1) := by
              have h1 : 2 * c ≤ 2 ^ L - 1 := by omega
              have h2 := Nat.mul_le_mul_left (2 ^ (k * L)) h1
              omega
          _ = 2 ^ ((k + 1) * L) := by
              have hpow : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
              rw [add_mul, one_mul, pow_add]
              zify [hpow]
              ring
      · exact fib_join_aux ihf hfib ihb
    · rw [if_neg hmem, zero_mul, add_zero]
      refine ⟨?_, ihf⟩
      exact lt_of_lt_of_le ihb
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right L (by omega)))

/-- Unconditional elementary two-adic valuation upper bound at every step `i + 4`. -/
private lemma v2_pow_bound (i : ℕ) :
    padicValNat 2 (a (i + 4)) <
      (Nat.log 2 (i + 4) + 1) *
        (Nat.log 2 ((a (i + 4)).divMaxPow 2 * (a (i + 3)).divMaxPow 2 *
          (a (i + 2)).divMaxPow 2) + 2) := by
  let u := (a (i + 4)).divMaxPow 2
  let P := (a (i + 3)).divMaxPow 2 * (a (i + 2)).divMaxPow 2
  let L := Nat.log 2 (u * P) + 2
  change padicValNat 2 (a (i + 4)) <
    (Nat.log 2 (i + 4) + 1) *
      (Nat.log 2 (u * (a (i + 3)).divMaxPow 2 * (a (i + 2)).divMaxPow 2) + 2)
  rw [mul_assoc]
  by_contra! hle
  set m := Nat.log 2 (i + 4) + 1
  have hu_pos : 0 < u := (oddPart_odd_aux (a_pos_aux (by omega))).pos
  have hc_pos : 0 < u * P :=
    Nat.mul_pos hu_pos (Nat.mul_pos (oddPart_odd_aux (a_pos_aux (by omega))).pos
      (oddPart_odd_aux (a_pos_aux (by omega))).pos)
  have hgap : 2 * (u * P) < 2 ^ L := two_mul_lt_pow_log_add_two (u * P)
  have hfib_base : IsFibbinary (u * P) := by
    have hspec := (choice_spec i).2.2
    have hp := Nat.pow_padicValNat_mul_divMaxPow 2 (a (i + 4) * a (i + 3) * a (i + 2))
    rw [← hp, mul_comm] at hspec
    have hfo := (fib_scale_iff _ _).mp hspec
    rw [divMaxPow_mul_aux (Nat.mul_pos (a_pos_aux (by omega)) (a_pos_aux (by omega)))
        (a_pos_aux (by omega)),
      divMaxPow_mul_aux (a_pos_aux (by omega)) (a_pos_aux (by omega)), mul_assoc] at hfo
    exact hfo
  have hlt_pow : ∀ k : ℕ, ∀ s : Finset ℕ, s ⊆ Finset.range k → blockSum L s < 2 ^ (k * L) := by
    intro k s hs
    have h := (blockSum_fib_and_bound hgap hfib_base k s hs).1
    have h1 : 1 ≤ u * P := hc_pos
    have h2 : blockSum L s ≤ blockSum L s * (u * P) := Nat.le_mul_of_pos_right _ h1
    omega
  have hinj_bs : ∀ k : ℕ, Set.InjOn (blockSum L) ((Finset.range k).powerset : Set (Finset ℕ)) := by
    intro k
    induction k with
    | zero =>
      intro s1 h1 s2 h2 _
      have hs1 := Finset.mem_powerset.mp h1
      have hs2 := Finset.mem_powerset.mp h2
      ext x
      constructor
      · intro hx; exact (Finset.notMem_empty x (by simpa using hs1 hx)).elim
      · intro hx; exact (Finset.notMem_empty x (by simpa using hs2 hx)).elim
    | succ k ih =>
      intro s1 h1 s2 h2 heq
      have hs1 := Finset.mem_powerset.mp h1
      have hs2 := Finset.mem_powerset.mp h2
      obtain ⟨hs1', hsp1⟩ := blockSum_step (L := L) hs1
      obtain ⟨hs2', hsp2⟩ := blockSum_step (L := L) hs2
      have hb1 := hlt_pow k (s1.erase k) hs1'
      have hb2 := hlt_pow k (s2.erase k) hs2'
      rw [hsp1, hsp2] at heq
      have hiff : k ∈ s1 ↔ k ∈ s2 := by
        constructor
        · intro hm1; by_contra hm2; rw [if_pos hm1, if_neg hm2] at heq; omega
        · intro hm2; by_contra hm1; rw [if_neg hm1, if_pos hm2] at heq; omega
      have herase_eq : blockSum L (s1.erase k) = blockSum L (s2.erase k) := by
        by_cases hm1 : k ∈ s1
        · have hm2 := hiff.mp hm1
          rw [if_pos hm1, if_pos hm2] at heq; omega
        · have hm2 : k ∉ s2 := fun h => hm1 (hiff.mpr h)
          rw [if_neg hm1, if_neg hm2] at heq; omega
      have hs_eq : s1.erase k = s2.erase k :=
        ih (Finset.mem_powerset.mpr hs1') (Finset.mem_powerset.mpr hs2') herase_eq
      ext x
      by_cases hxk : x = k
      · subst hxk; exact hiff
      · have := congrArg (fun t : Finset ℕ => x ∈ t) hs_eq
        simpa [Finset.mem_erase, hxk] using this
  let F : Finset (Finset ℕ) := (Finset.range m).powerset.erase ∅
  let g : Finset ℕ → ℕ := fun s => blockSum L s * u
  have hmaps : ∀ s ∈ F, g s ∈ (terms i).toFinset := by
    intro s hs
    have hs_mem := Finset.mem_erase.mp hs
    have hs_sub : s ⊆ Finset.range m := Finset.mem_powerset.mp hs_mem.2
    have hs_ne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs_mem.1
    obtain ⟨j0, hj0⟩ := hs_ne
    have hbs_pos : 0 < blockSum L s := by
      have h1 : 2 ^ (j0 * L) ≤ blockSum L s :=
        Finset.single_le_sum (f := fun j => 2 ^ (j * L)) (fun _ _ => Nat.zero_le _) hj0
      exact lt_of_lt_of_le (by positivity) h1
    have hg_pos : 0 < g s := Nat.mul_pos hbs_pos hu_pos
    have hg_lt : g s < a (i + 4) := by
      have hbs_lt : blockSum L s < 2 ^ (m * L) := hlt_pow m s hs_sub
      have hpow_le : 2 ^ (m * L) ≤ 2 ^ padicValNat 2 (a (i + 4)) :=
        Nat.pow_le_pow_right (by decide) hle
      have hspec : 2 ^ padicValNat 2 (a (i + 4)) * u = a (i + 4) :=
        Nat.pow_padicValNat_mul_divMaxPow 2 (a (i + 4))
      calc g s = blockSum L s * u := rfl
        _ < 2 ^ (m * L) * u := Nat.mul_lt_mul_of_pos_right hbs_lt hu_pos
        _ ≤ 2 ^ padicValNat 2 (a (i + 4)) * u := Nat.mul_le_mul_right u hpow_le
        _ = a (i + 4) := hspec
    have hg_fib : IsFibbinary (g s * (a (i + 2) * a (i + 3))) := by
      have hfib_s := (blockSum_fib_and_bound hgap hfib_base m s hs_sub).2
      have hprod : g s * (a (i + 2) * a (i + 3)) =
          (blockSum L s * (u * P)) *
            2 ^ (padicValNat 2 (a (i + 2)) + padicValNat 2 (a (i + 3))) := by
        have h2 := Nat.pow_padicValNat_mul_divMaxPow 2 (a (i + 2))
        have h3 := Nat.pow_padicValNat_mul_divMaxPow 2 (a (i + 3))
        calc g s * (a (i + 2) * a (i + 3))
            = (blockSum L s * u) *
              ((2 ^ padicValNat 2 (a (i + 2)) * (a (i + 2)).divMaxPow 2) *
               (2 ^ padicValNat 2 (a (i + 3)) * (a (i + 3)).divMaxPow 2)) := by
                rw [h2, h3]
          _ = (blockSum L s * (u * ((a (i + 3)).divMaxPow 2 * (a (i + 2)).divMaxPow 2))) *
              (2 ^ padicValNat 2 (a (i + 2)) * 2 ^ padicValNat 2 (a (i + 3))) := by ring
          _ = (blockSum L s * (u * P)) *
              2 ^ (padicValNat 2 (a (i + 2)) + padicValNat 2 (a (i + 3))) := by
                rw [pow_add]
      rw [hprod, fib_scale_iff]
      exact hfib_s
    refine List.mem_toFinset.mpr ?_
    by_contra hnot
    have hle_a := (winner_aux hg_pos hnot hg_fib).2
    omega
  have hinj_g : Set.InjOn g F := by
    intro s1 h1 s2 h2 heq
    have hbs_eq : blockSum L s1 = blockSum L s2 := Nat.mul_right_cancel hu_pos heq
    exact hinj_bs m (Finset.mem_erase.mp h1).2 (Finset.mem_erase.mp h2).2 hbs_eq
  have hF_card : F.card = 2 ^ m - 1 := by
    have hemp : (∅ : Finset ℕ) ∈ (Finset.range m).powerset :=
      Finset.mem_powerset.mpr (Finset.empty_subset _)
    rw [Finset.card_erase_of_mem hemp, Finset.card_powerset, Finset.card_range]
  have hpow_gt : i + 4 < 2 ^ m := Nat.lt_pow_succ_log_self (by decide) (i + 4)
  have hcard_le : F.card ≤ i + 3 := by
    calc F.card = (F.image g).card := (Finset.card_image_of_injOn hinj_g).symm
      _ ≤ (terms i).toFinset.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
      _ ≤ (terms i).length := List.toFinset_card_le _
      _ = i + 3 := len_aux i
  omega

private lemma log2_mul_le (x y : ℕ) : Nat.log 2 (x * y) ≤ Nat.log 2 x + Nat.log 2 y + 1 := by
  by_cases hxy : x * y = 0
  · rw [hxy]; simp
  · have hx : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by decide) x
    have hy : y < 2 ^ (Nat.log 2 y + 1) := Nat.lt_pow_succ_log_self (by decide) y
    have hlt : x * y < 2 ^ (Nat.log 2 x + Nat.log 2 y + 2) := by
      calc x * y < 2 ^ (Nat.log 2 x + 1) * 2 ^ (Nat.log 2 y + 1) := Nat.mul_lt_mul'' hx hy
        _ = 2 ^ (Nat.log 2 x + Nat.log 2 y + 2) := by rw [← pow_add]; congr 1; omega
    have hlog := Nat.log_lt_of_lt_pow hxy hlt
    omega

private lemma log2_add_four_le (d j : ℕ) (hd : 1 ≤ d) (hj : j < 11 ^ d) :
    Nat.log 2 (j + 4) + 1 ≤ 4 * d + 2 := by
  have hpow11 : 11 ^ d ≤ 16 ^ d := Nat.pow_le_pow_left (by decide) d
  have h16_ge : 16 ≤ 16 ^ d := by
    calc 16 = 16 ^ 1 := by decide
      _ ≤ 16 ^ d := Nat.pow_le_pow_right (by decide) hd
  have hlt : j + 4 < 2 ^ (4 * d + 1) := by
    have h16 : 16 ^ d = 2 ^ (4 * d) := by
      rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul]
    rw [pow_succ, ← h16]
    omega
  have hlog : Nat.log 2 (j + 4) < 4 * d + 1 := Nat.log_lt_of_lt_pow (by omega) hlt
  omega

private lemma sum_ico_three_blocks (f : ℕ → ℕ) (M : ℕ) :
    ∑ n ∈ Finset.Ico 2 (3 * M + 2), f n =
      ∑ k ∈ Finset.range M, (f (3 * k + 2) + f (3 * k + 3) + f (3 * k + 4)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 3 * (M + 1) + 2 = (3 * M + 4) + 1 by omega,
      Finset.sum_Ico_succ_top (by omega),
      show 3 * M + 4 = (3 * M + 3) + 1 by omega,
      Finset.sum_Ico_succ_top (by omega),
      show 3 * M + 3 = (3 * M + 2) + 1 by omega,
      Finset.sum_Ico_succ_top (by omega),
      ih, Finset.sum_range_succ]
    ring

private lemma shifted_sum_le_ico (f : ℕ → ℕ) (d t : ℕ) (ht2 : 2 ≤ t) (ht4 : t ≤ 4) :
    (∑ j ∈ Finset.range (11 ^ d), f (j + t)) ≤
      ∑ n ∈ Finset.Ico 2 (3 * (11 ^ d / 3 + 2) + 2), f n := by
  have himg : (∑ j ∈ Finset.range (11 ^ d), f (j + t)) =
      ∑ n ∈ (Finset.range (11 ^ d)).image (fun j => j + t), f n := by
    symm
    exact Finset.sum_image (fun _ _ _ _ h => by omega)
  rw [himg]
  refine Finset.sum_le_sum_of_subset ?_
  intro n hn
  rcases Finset.mem_image.mp hn with ⟨j, hj, rfl⟩
  have hjlt := Finset.mem_range.mp hj
  exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩

private lemma exp_40d_le_pow : ∀ d : ℕ, 80 ≤ d → (40 * d + 20) * 9 ^ d ≤ 10 ^ d := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    calc (40 * (d + 1) + 20) * 9 ^ (d + 1)
        = (360 * d + 540) * 9 ^ d := by ring
      _ ≤ (400 * d + 200) * 9 ^ d := Nat.mul_le_mul_right _ (by omega)
      _ = 10 * ((40 * d + 20) * 9 ^ d) := by ring
      _ ≤ 10 * 10 ^ d := Nat.mul_le_mul_left 10 ih
      _ = 10 ^ (d + 1) := by ring

end Helpers

theorem main : H1 → H2 → OMA.R_oeis_a266191_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2
  rcases h1 with ⟨D1, hD1⟩
  rcases h2 with ⟨D2, hD2⟩
  refine ⟨max (max D1 D2) 80, fun d hd => ?_⟩
  have hd1 : D1 ≤ d := (le_max_left _ _).trans ((le_max_left _ _).trans hd)
  have hd2 : D2 ≤ d := (le_max_right _ _).trans ((le_max_left _ _).trans hd)
  have hd80 : 80 ≤ d := (le_max_right _ _).trans hd
  let L : ℕ → ℕ := fun n => Nat.log 2 ((a n).divMaxPow 2)
  let S := (Finset.range (11 ^ d + 2)).filter (fun i => 2 ^ d ≤ padicValNat 2 (a (i + 2)))
  let T := (Finset.range (11 ^ d)).filter (fun j => 2 ^ d ≤ padicValNat 2 (a (j + 4)))
  have hge2_of_mem : ∀ i ∈ S, 2 ≤ i := by
    intro i hi
    have hif := (Finset.mem_filter.mp hi).2
    by_contra hlt
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · have hv : padicValNat 2 (a (0 + 2)) = 1 := by
        rw [show (0 : ℕ) + 2 = 2 by rfl, two_aux]; exact padicValNat.self (by decide)
      have hpow : 2 ≤ 2 ^ d := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have hv : padicValNat 2 (a (1 + 2)) = 0 := by
        rw [show (1 : ℕ) + 2 = 3 by rfl, three_aux]; exact padicValNat.eq_zero_of_not_dvd (by decide)
      have hpow : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
      omega
  have hST : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun i => i - 2) ?_ ?_
    · intro i hi
      have him : i ∈ S := Finset.mem_coe.mp hi
      have hif := Finset.mem_filter.mp him
      have hir := Finset.mem_range.mp hif.1
      have hge2 := hge2_of_mem i him
      apply Finset.mem_coe.mpr
      dsimp only
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      have heq : i - 2 + 4 = i + 2 := by omega
      rw [heq]
      exact hif.2
    · intro i1 h1i i2 h2i heq
      dsimp only at heq
      have hi1 := hge2_of_mem i1 (Finset.mem_coe.mp h1i)
      have hi2 := hge2_of_mem i2 (Finset.mem_coe.mp h2i)
      omega
  have hmarkov : 2 ^ d * T.card ≤ ∑ j ∈ Finset.range (11 ^ d), padicValNat 2 (a (j + 4)) := by
    calc 2 ^ d * T.card = ∑ _j ∈ T, 2 ^ d := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ T, padicValNat 2 (a (j + 4)) :=
          Finset.sum_le_sum (fun j hj => (Finset.mem_filter.mp hj).2)
      _ ≤ ∑ j ∈ Finset.range (11 ^ d), padicValNat 2 (a (j + 4)) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hpoint : ∀ j ∈ Finset.range (11 ^ d),
      padicValNat 2 (a (j + 4)) ≤ (4 * d + 2) * (L (j + 4) + L (j + 3) + L (j + 2) + 4) := by
    intro j hj
    have hjlt := Finset.mem_range.mp hj
    have hv := v2_pow_bound j
    have hl1 := log2_add_four_le d j (by omega) hjlt
    have hl2 : Nat.log 2 ((a (j + 4)).divMaxPow 2 * (a (j + 3)).divMaxPow 2 *
        (a (j + 2)).divMaxPow 2) ≤ L (j + 4) + L (j + 3) + L (j + 2) + 2 := by
      have h1 := log2_mul_le ((a (j + 4)).divMaxPow 2 * (a (j + 3)).divMaxPow 2)
        ((a (j + 2)).divMaxPow 2)
      have h2 := log2_mul_le ((a (j + 4)).divMaxPow 2) ((a (j + 3)).divMaxPow 2)
      dsimp only [L]
      omega
    have hmul := Nat.mul_le_mul hl1 (show Nat.log 2 ((a (j + 4)).divMaxPow 2 *
        (a (j + 3)).divMaxPow 2 * (a (j + 2)).divMaxPow 2) + 2 ≤
        L (j + 4) + L (j + 3) + L (j + 2) + 4 by omega)
    omega
  have hsum_v2 :
      (∑ j ∈ Finset.range (11 ^ d), padicValNat 2 (a (j + 4))) ≤
        (4 * d + 2) *
          ((∑ j ∈ Finset.range (11 ^ d), L (j + 4)) +
           (∑ j ∈ Finset.range (11 ^ d), L (j + 3)) +
           (∑ j ∈ Finset.range (11 ^ d), L (j + 2)) + 4 * 11 ^ d) := by
    calc (∑ j ∈ Finset.range (11 ^ d), padicValNat 2 (a (j + 4)))
        ≤ ∑ j ∈ Finset.range (11 ^ d),
            (4 * d + 2) * (L (j + 4) + L (j + 3) + L (j + 2) + 4) := Finset.sum_le_sum hpoint
      _ = (4 * d + 2) *
            ∑ j ∈ Finset.range (11 ^ d), (L (j + 4) + L (j + 3) + L (j + 2) + 4) := by
            rw [Finset.mul_sum]
      _ = (4 * d + 2) *
            ((∑ j ∈ Finset.range (11 ^ d), L (j + 4)) +
             (∑ j ∈ Finset.range (11 ^ d), L (j + 3)) +
             (∑ j ∈ Finset.range (11 ^ d), L (j + 2)) + 4 * 11 ^ d) := by
            congr 1
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
            ring
  have hico : ∑ n ∈ Finset.Ico 2 (3 * (11 ^ d / 3 + 2) + 2), L n ≤ 2 * 18 ^ d := by
    rw [sum_ico_three_blocks L (11 ^ d / 3 + 2)]
    have hsplit :
        (∑ k ∈ Finset.range (11 ^ d / 3 + 2), (L (3 * k + 2) + L (3 * k + 3) + L (3 * k + 4))) =
          (∑ k ∈ Finset.range (11 ^ d / 3 + 2), L (3 * k + 2)) +
          (∑ k ∈ Finset.range (11 ^ d / 3 + 2), (L (3 * k + 3) + L (3 * k + 4))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [hsplit]
    have hb1 := hD1 d hd1
    have hb2 := hD2 d hd2
    dsimp only [L]
    omega
  have hs4 := (shifted_sum_le_ico L d 4 (by decide) (by decide)).trans hico
  have hs3 := (shifted_sum_le_ico L d 3 (by decide) (by decide)).trans hico
  have hs2 := (shifted_sum_le_ico L d 2 (by decide) (by decide)).trans hico
  have h11_le : 11 ^ d ≤ 18 ^ d := Nat.pow_le_pow_left (by decide) d
  have htotal : 2 ^ d * S.card ≤ 2 ^ d * 10 ^ d := by
    have h18 : 18 ^ d = 2 ^ d * 9 ^ d := by
      rw [← mul_pow]; norm_num
    have hstep1 : 2 ^ d * S.card ≤ (40 * d + 20) * 18 ^ d := by
      calc 2 ^ d * S.card ≤ 2 ^ d * T.card := Nat.mul_le_mul_left _ hST
        _ ≤ ∑ j ∈ Finset.range (11 ^ d), padicValNat 2 (a (j + 4)) := hmarkov
        _ ≤ (4 * d + 2) *
              ((∑ j ∈ Finset.range (11 ^ d), L (j + 4)) +
               (∑ j ∈ Finset.range (11 ^ d), L (j + 3)) +
               (∑ j ∈ Finset.range (11 ^ d), L (j + 2)) + 4 * 11 ^ d) := hsum_v2
        _ ≤ (4 * d + 2) * (2 * 18 ^ d + 2 * 18 ^ d + 2 * 18 ^ d + 4 * 18 ^ d) :=
              Nat.mul_le_mul_left _ (by omega)
        _ = (40 * d + 20) * 18 ^ d := by ring
    calc 2 ^ d * S.card ≤ (40 * d + 20) * 18 ^ d := hstep1
      _ = 2 ^ d * ((40 * d + 20) * 9 ^ d) := by rw [h18]; ring
      _ ≤ 2 ^ d * 10 ^ d := Nat.mul_le_mul_left _ (exp_40d_le_pow d hd80)
  exact Nat.le_of_mul_le_mul_left htotal (by positivity)

end OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H2_R2
