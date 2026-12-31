import OMAReductions.R_oeis_a266191_R4

/-!
# A266191. Reducing odd-part non-divergence R4.H1 to cofinal compatibility of seeds 1 and 3

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R4.H1` (merged PR #403770).
Background credit: @JensFred (#138224), @AtTheGallows (#240814), @MonMothma1ABY (#392646),
and our merged R2 (#344571).
License: Apache 2.0.

`R4.H1` asks for a finite `lim inf` of odd parts in each residue class `r ∈ {1, 3} (mod 4)`.
We eliminate the unknown bound `M`, the residue-class quantifier, and all winner/valuation
constraints completely, reducing `R4.H1` to cofinal compatibility of the two concrete base
seeds `u = 1` and `u = 3`:
- `H1`: arbitrarily late consecutive products `a (m + 2) * a (m + 3)` are themselves
  fibbinary (`u = 1`), which by greedy pigeonhole (`force_hit`) forces every power of two
  `2^e` to appear in `a`, yielding arbitrarily large indices `n` with `(a n).divMaxPow 2 = 1`.
- `H2`: arbitrarily late triples `3 * (a (m + 2) * a (m + 3))` are fibbinary (`u = 3`),
  forcing every `3 * 2^e` to appear in `a` and yielding arbitrarily large indices `n` with
  `(a n).divMaxPow 2 = 3`.

Both hypotheses remain open (and both are necessary for the full permutation conjecture).
-/

namespace OMA.R_oeis_a266191_R4_H1_R1

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R4
open Classical

/-- Cofinally many consecutive products `a (m + 2) * a (m + 3)` are fibbinary (`u = 1`). -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ IsFibbinary (a (m + 2) * a (m + 3))

/-- Cofinally many consecutive products satisfy `IsFibbinary (3 * (a (m + 2) * a (m + 3)))`
(`u = 3`). -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ IsFibbinary (3 * (a (m + 2) * a (m + 3)))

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

private lemma cofinal_hits {P : ℕ → Prop} (hcof : ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ P m) :
    ∀ t : ℕ, ∃ N : ℕ, t ≤ ((Finset.range N).filter P).card := by
  intro t
  induction t with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ t ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨m, hmN, hPm⟩ := hcof N
    refine ⟨m + 1, ?_⟩
    have hsub : insert m ((Finset.range N).filter P) ⊆ (Finset.range (m + 1)).filter P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hPm⟩
      · obtain ⟨hxR, hxP⟩ := Finset.mem_filter.mp hx'
        have hxlt := Finset.mem_range.mp hxR
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hxP⟩
    have hnot : m ∉ (Finset.range N).filter P := by
      intro hm
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
      omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at hcard
    omega

private lemma odd_divMaxPow_pow (e u : ℕ) (hu : Odd u) : (2 ^ e * u).divMaxPow 2 = u := by
  have h2 : ¬ 2 ∣ u := by obtain ⟨k, rfl⟩ := hu; omega
  have hval : padicValNat 2 (2 ^ e * u) = e := by
    rw [padicValNat.mul (by positivity) hu.pos.ne', padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd h2, add_zero]
  have hspec := Nat.pow_padicValNat_mul_divMaxPow 2 (2 ^ e * u)
  rw [hval] at hspec
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ e) hspec

private lemma late_seed_of_cofinal {u : ℕ} (hu : Odd u)
    (hcof : ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ IsFibbinary (u * (a (m + 2) * a (m + 3)))) :
    ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ 1 ≤ n ∧ (a n).divMaxPow 2 = u := by
  intro B
  let e := (terms B).sum + 1
  let k := 2 ^ e * u
  have hk_pos : 0 < k := Nat.mul_pos (by positivity) hu.pos
  have hk_big : (terms B).sum < k := by
    have hpow : e < 2 ^ e := Nat.lt_two_pow_self
    have hle : 2 ^ e ≤ k := Nat.le_mul_of_pos_right (2 ^ e) hu.pos
    have hsum : (terms B).sum < 2 ^ e := lt_trans (Nat.lt_succ_self _) hpow
    exact lt_of_lt_of_le hsum hle
  have hk_not : k ∉ terms B := fun hm => hk_big.not_ge (List.le_sum_of_mem hm)
  have hcof_k : ∀ B' : ℕ, ∃ m : ℕ, B' ≤ m ∧ IsFibbinary (k * (a (m + 2) * a (m + 3))) := by
    intro B'
    obtain ⟨m, hmB, hfib⟩ := hcof B'
    refine ⟨m, hmB, ?_⟩
    have heq : k * (a (m + 2) * a (m + 3)) = (u * (a (m + 2) * a (m + 3))) * 2 ^ e := by
      dsimp only [k]; ring
    rw [heq, fib_scale]
    exact hfib
  obtain ⟨N, hN⟩ := cofinal_hits hcof_k (k + 1)
  have hmem : k ∈ terms N := force_hit hk_pos (by omega)
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
  have hai : a (i + 1) = k := (at_index hi).trans hget
  have hgeB : B ≤ i + 1 := by
    by_contra hlt
    have hmB : a (i + 1) ∈ terms B := mem_index (i := i) (n := B) (by omega)
    exact hk_not (hai ▸ hmB)
  refine ⟨i + 1, hgeB, by omega, ?_⟩
  rw [hai]
  exact odd_divMaxPow_pow e u hu

end Helpers

theorem main : H1 → H2 → OMA.R_oeis_a266191_R4.H1 := by
  intro h1 h2 r hr
  rcases hr with rfl | rfl
  · refine ⟨1, fun B => ?_⟩
    have hcof1 : ∀ B' : ℕ, ∃ m : ℕ, B' ≤ m ∧ IsFibbinary (1 * (a (m + 2) * a (m + 3))) := by
      intro B'
      obtain ⟨m, hm, hf⟩ := h1 B'
      exact ⟨m, hm, by simpa using hf⟩
    obtain ⟨n, hnB, hn1, hodd⟩ := late_seed_of_cofinal (by decide : Odd 1) hcof1 B
    exact ⟨n, hnB, hn1, by rw [hodd], by omega⟩
  · refine ⟨3, fun B => ?_⟩
    obtain ⟨n, hnB, hn1, hodd⟩ := late_seed_of_cofinal (by decide : Odd 3) h2 B
    exact ⟨n, hnB, hn1, by rw [hodd], by omega⟩

end OMA.R_oeis_a266191_R4_H1_R1
