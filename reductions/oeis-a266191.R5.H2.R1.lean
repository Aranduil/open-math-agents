import OMAReductions.R_oeis_a266191_R5

/-!
# A266191. Reducing one-step door arrival R5.H2 to decoupled cofinal compatibility via greedy fairness

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R5.H2` (merged PR #404010).
Background credit: @JensFred (#138224), @AtTheGallows (#240814), @MonMothma1ABY (#392646),
and our merged R2 (#344571).
License: Apache 2.0.

`R5.H2` asks that any odd `u` admitting arbitrarily late one-step legal doors must place
some dyadic multiple `2^j * u` in `terms n`.

By unconditional greedy fairness (`force_hit` / `occurs_of_cofinally_fibbinary`), whenever
a positive integer `u` is compatible with consecutive pairs `a (m + 2) * a (m + 3)` at
arbitrarily late stages `m`, `u` itself MUST appear (`u ∈ terms N`, hence `2^0 * u ∈ terms N`).
This eliminates both `terms` and the dyadic exponent `2^j` from the conclusion of `R5.H2`,
reducing it to two decoupled residue-class dynamical hypotheses (`u % 4 = 1` and `u % 4 = 3`)
stating that arbitrarily late one-step doors produce cofinal compatibility of `u`.

Pure `ℕ` arithmetic (zero `ℝ`, zero `sorry`). Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R5_H2_R1

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R5
open Classical

/-- In residue class `1 mod 4`, arbitrarily late one-step legal doors for `u` imply
cofinal fibbinary compatibility of `u` with consecutive pairs `a (m + 2) * a (m + 3)`. -/
def H1 : Prop :=
  ∀ u : ℕ, u % 4 = 1 →
    (∀ B : ℕ, ∃ m w : ℕ, B ≤ m ∧ 0 < w ∧ w ∉ terms m ∧
      IsFibbinary (w * (a (m + 2) * a (m + 3))) ∧
      IsFibbinary (u * (a (m + 3) * w))) →
    ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ IsFibbinary (u * (a (m + 2) * a (m + 3)))

/-- In residue class `3 mod 4`, arbitrarily late one-step legal doors for `u` imply
cofinal fibbinary compatibility of `u` with consecutive pairs `a (m + 2) * a (m + 3)`. -/
def H2 : Prop :=
  ∀ u : ℕ, u % 4 = 3 →
    (∀ B : ℕ, ∃ m w : ℕ, B ≤ m ∧ 0 < w ∧ w ∉ terms m ∧
      IsFibbinary (w * (a (m + 2) * a (m + 3))) ∧
      IsFibbinary (u * (a (m + 3) * w))) →
    ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ IsFibbinary (u * (a (m + 2) * a (m + 3)))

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

private lemma occurs_of_cofinal {u : ℕ} (hu : 0 < u)
    (hcof : ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ IsFibbinary (u * (a (m + 2) * a (m + 3)))) :
    ∃ n : ℕ, u ∈ terms n := by
  obtain ⟨N, hN⟩ := many_hits_of_cofinal hcof (u + 1)
  exact ⟨N, force_hit hu (by omega)⟩

end Helpers

theorem main : H1 → H2 → OMA.R_oeis_a266191_R5.H2 := by
  intro h₁ h₂ u hu hdoors
  have hmod : u % 4 = 1 ∨ u % 4 = 3 := by
    have := Nat.odd_iff.mp hu
    omega
  have hcof : ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ IsFibbinary (u * (a (m + 2) * a (m + 3))) := by
    rcases hmod with h1 | h3
    · exact h₁ u h1 hdoors
    · exact h₂ u h3 hdoors
  obtain ⟨n, hn⟩ := occurs_of_cofinal hu.pos hcof
  exact ⟨0, n, by simpa only [pow_zero, one_mul] using hn⟩

end OMA.R_oeis_a266191_R5_H2_R1
