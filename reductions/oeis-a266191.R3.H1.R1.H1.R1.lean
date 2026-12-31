import OMAReductions.R_oeis_a266191_R3_H1_R1

/-!
# A266191. Timely shifted-copy arrival R3.H1.R1.H1 from decoupled greedy compatibility stages

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R3_H1_R1.H1` (merged PR #403771).
Background credit: @MonMothma1ABY (#392646), @JensFred (#138224),
@AtTheGallows (#240814), and our merged R3 (#400585).
License: Apache 2.0.

`R3.H1.R1.H1` asks, for every odd `u`, for `C` such that arbitrarily large shifts `n` place
some dyadic multiple `2^j * ((2^(n+1) + 1) * u)` inside `terms (C * 2^(n+1))`.

By the unconditional greedy-minimality lemma `hit_of_compatible_and_ge`, whenever a positive
integer `v` is compatible at a single stage `m < N` (`IsFibbinary (v * (a (m + 2) * a (m + 3)))`)
whose actual greedy winner satisfies `v ≤ a (m + 4)`, we immediately obtain `v ∈ terms N`
(either `v ∈ terms m ⊆ terms N`, or greedy minimality forces `a (m + 4) ≤ v`, hence
`a (m + 4) = v ∈ terms N`).

This eliminates both the dyadic exponent `j` and list membership `terms` completely, reducing
`R3.H1.R1.H1` to two decoupled residue-class compatibility-stage hypotheses (`u % 4 = 1` and
`u % 4 = 3`) requiring only a single non-dip compatible stage `m < C * 2^(n + 1)`.
Pure `ℕ` arithmetic (zero `ℝ`, zero `sorry`). Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R3_H1_R1_H1_R1

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R3
open OMA.R_oeis_a266191_R3_H1_R1
open Classical

/-- In residue class `u % 4 = 1`, arbitrarily large shifted copies `v = (2^(n+1) + 1) * u`
meet at least one compatible stage `m < C * 2^(n + 1)` with `v ≤ a (m + 4)`. -/
def H1 : Prop :=
  ∀ u : ℕ, u % 4 = 1 → ∃ C : ℕ, ∀ B : ℕ, ∃ n m : ℕ,
    B ≤ n ∧ m < C * 2 ^ (n + 1) ∧
    (2 ^ (n + 1) + 1) * u ≤ a (m + 4) ∧
    IsFibbinary (((2 ^ (n + 1) + 1) * u) * (a (m + 2) * a (m + 3)))

/-- In residue class `u % 4 = 3`, arbitrarily large shifted copies `v = (2^(n+1) + 1) * u`
meet at least one compatible stage `m < C * 2^(n + 1)` with `v ≤ a (m + 4)`. -/
def H2 : Prop :=
  ∀ u : ℕ, u % 4 = 3 → ∃ C : ℕ, ∀ B : ℕ, ∃ n m : ℕ,
    B ≤ n ∧ m < C * 2 ^ (n + 1) ∧
    (2 ^ (n + 1) + 1) * u ≤ a (m + 4) ∧
    IsFibbinary (((2 ^ (n + 1) + 1) * u) * (a (m + 2) * a (m + 3)))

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

private lemma hit_of_compatible_and_ge {N m v : ℕ} (hv : 0 < v) (hm : m < N)
    (hge : v ≤ a (m + 4)) (hf : IsFibbinary (v * (a (m + 2) * a (m + 3)))) :
    v ∈ terms N := by
  by_cases hmem : v ∈ terms m
  · exact (stable hm.le).subset hmem
  · have hle : a (m + 4) ≤ v := (winner hv hmem hf).2
    have heq : a (m + 4) = v := le_antisymm hle hge
    rw [← heq]
    exact mem_index (i := m + 3) (by omega)

end Helpers

theorem main : H1 → H2 → OMA.R_oeis_a266191_R3_H1_R1.H1 := by
  intro h₁ h₂ u hu
  have hu_pos : 0 < u := hu.pos
  have hmod : u % 4 = 1 ∨ u % 4 = 3 := by
    have := Nat.odd_iff.mp hu
    omega
  have hbuild : ∀ {C : ℕ},
      (∀ B : ℕ, ∃ n m : ℕ, B ≤ n ∧ m < C * 2 ^ (n + 1) ∧
        (2 ^ (n + 1) + 1) * u ≤ a (m + 4) ∧
        IsFibbinary (((2 ^ (n + 1) + 1) * u) * (a (m + 2) * a (m + 3)))) →
      ∃ C' : ℕ, ∀ B : ℕ, ∃ n j : ℕ,
        B ≤ n ∧ 2 ^ j * ((2 ^ (n + 1) + 1) * u) ∈ terms (C' * 2 ^ (n + 1)) := by
    intro C hC
    refine ⟨C, fun B => ?_⟩
    obtain ⟨n, m, hnB, hm, hge, hf⟩ := hC B
    have hv_pos : 0 < (2 ^ (n + 1) + 1) * u := Nat.mul_pos (by positivity) hu_pos
    have hmem := hit_of_compatible_and_ge hv_pos hm hge hf
    exact ⟨n, 0, hnB, by simpa only [pow_zero, one_mul] using hmem⟩
  rcases hmod with h1 | h3
  · obtain ⟨C, hC⟩ := h₁ u h1
    exact hbuild hC
  · obtain ⟨C, hC⟩ := h₂ u h3
    exact hbuild hC

end OMA.R_oeis_a266191_R3_H1_R1_H1_R1
