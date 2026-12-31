import OMAReductions.R_oeis_a266191_R1_H2_R1_H2_R1

/-!
# A266191. Reducing class-3 one-step door arrival R1.H2.R1.H2.R1.H2 to mod-8 cofinal compatibility

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R1_H2_R1_H2_R1.H2` (merged PR #403842).
Background credit: @JensFred (#138224), @AtTheGallows (#240814), @MonMothma1ABY (#392646),
and our merged R2 (#344571).
License: Apache 2.0.

`R1.H2.R1.H2.R1.H2` asks that every `y ≡ 3 (mod 4)` admitting arbitrarily late one-step legal
doors `(m, w)` must place some dyadic multiple `2^e * y` in the sequence (`a i = 2^e * y`).

By unconditional greedy fairness (`force_hit`), whenever a positive integer `y` is compatible
with consecutive pairs `a (m + 2) * a (m + 3)` at arbitrarily late stages `m`, `y` itself MUST
appear in `terms N`, hence `a i = 2^0 * y` for some `1 ≤ i`. This eliminates both the dyadic
exponent `2^e` and the appearance existential `∃ i, a i = 2^e * y` from the conclusion,
reducing `R1.H2.R1.H2.R1.H2` to two decoupled bit-2 residue hypotheses (`y % 8 = 3` vs
`y % 8 = 7`, separating bit-2 `0` vs `1`) stating that arbitrarily late one-step doors produce
cofinal compatibility of `y`.

Pure `ℕ` arithmetic (zero `ℝ`, zero `sorry`). Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R1_H2_R1
open OMA.R_oeis_a266191_R1_H2_R1_H2_R1
open Classical

/-- In residue class `3 mod 8`, arbitrarily late one-step legal doors for `y` imply
cofinal compatibility of `y` with consecutive pairs `a (m + 2) * a (m + 3)`. -/
def H1 : Prop :=
  ∀ y : ℕ, y % 8 = 3 →
    (∀ B : ℕ, ∃ m w : ℕ, B ≤ m ∧ 0 < w ∧ w ∉ terms m ∧
      IsFibbinary (w * (a (m + 2) * a (m + 3))) ∧
      IsFibbinary (y * (a (m + 3) * w))) →
    ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ IsFibbinary (y * (a (m + 2) * a (m + 3)))

/-- In residue class `7 mod 8`, arbitrarily late one-step legal doors for `y` imply
cofinal compatibility of `y` with consecutive pairs `a (m + 2) * a (m + 3)`. -/
def H2 : Prop :=
  ∀ y : ℕ, y % 8 = 7 →
    (∀ B : ℕ, ∃ m w : ℕ, B ≤ m ∧ 0 < w ∧ w ∉ terms m ∧
      IsFibbinary (w * (a (m + 2) * a (m + 3))) ∧
      IsFibbinary (y * (a (m + 3) * w))) →
    ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ IsFibbinary (y * (a (m + 2) * a (m + 3)))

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

private lemma exists_a_of_mem_terms {N y : ℕ} (hy : y ∈ terms N) :
    ∃ i : ℕ, 1 ≤ i ∧ a i = y := by
  obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hy
  refine ⟨idx + 1, by omega, ?_⟩
  rw [at_index hidx, heq]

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

private lemma occurs_of_cofinal {y : ℕ} (hy : 0 < y)
    (hcof : ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ IsFibbinary (y * (a (m + 2) * a (m + 3)))) :
    ∃ e i : ℕ, 1 ≤ i ∧ a i = 2 ^ e * y := by
  obtain ⟨N, hN⟩ := many_hits_of_cofinal hcof (y + 1)
  have hmem : y ∈ terms N := force_hit hy (by omega)
  obtain ⟨i, hi1, hai⟩ := exists_a_of_mem_terms hmem
  exact ⟨0, i, hi1, by simpa using hai⟩

end Helpers

theorem main : H1 → H2 → OMA.R_oeis_a266191_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ y hy4 hdoors
  have hy_pos : 0 < y := by omega
  have hmod8 : y % 8 = 3 ∨ y % 8 = 7 := by omega
  rcases hmod8 with hy3 | hy7
  · exact occurs_of_cofinal hy_pos (h₁ y hy3 hdoors)
  · exact occurs_of_cofinal hy_pos (h₂ y hy7 hdoors)

end OMA.R_oeis_a266191_R1_H2_R1_H2_R1_H2_R1
