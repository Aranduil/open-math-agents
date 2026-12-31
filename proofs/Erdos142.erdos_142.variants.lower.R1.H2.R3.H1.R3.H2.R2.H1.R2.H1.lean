import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H1_R2
import Mathlib

/-!
# Two lower bounds for `r k N` (steps `H1`)

* `h1_zmod`: a subset `E` of `ZMod p` without nontrivial `k`-term progressions has `|E| ≤ r k p`. The set
  `{x.val + 1 : x ∈ E} ⊆ [1, p]` has `|E|` elements, and a progression `a + i d` in it (`d > 0`) has `d < p`, so
  its residues are a nontrivial progression in `E`.
* `h1_behrend`: `N exp(-4 sqrt(log N)) ≤ r 3 N` for all `N`. Mathlib's `Behrend.roth_lower_bound` gives this for
  `rothNumberNat N`, the largest three-term-progression-free subset of `range N`; shifting by `1` gives a subset
  of `[1, N]` (`roth_le_r`).

The lemmas `apFree_iff`, `exists_maximizer`, `card_le_r` are taken from the merged proof of
`Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R1.H2.R3.H1` (credit: @DPS0340).
-/

namespace E142RLower

open Erdos142

lemma apFree_of {A : Set ℕ} {k : ℕ} (hk : 1 < k)
    (hno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) : A.IsAPOfLengthFree k := by
  intro T hsub ⟨a, d, hcard, hterms⟩
  have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
    rw [hterms]; exact ⟨i, by exact_mod_cast hi, by simp⟩
  rcases Nat.eq_zero_or_pos d with he | hd
  · have hs : T = {a} := by
      apply Set.Subset.antisymm
      · rw [hterms, he]; rintro _ ⟨i, -, rfl⟩; simp
      · apply Set.singleton_subset_iff.mpr; simpa using hmem 0 (by omega)
    rw [hs] at hcard
    exact ((show (1 : ℕ∞) < k by exact_mod_cast hk).ne (by simpa using hcard)).elim
  exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

theorem roth_le_r (N : ℕ) : rothNumberNat N ≤ r 3 N := by
  obtain ⟨t, ht, hcard, hfree⟩ := rothNumberNat_spec N
  rw [← hcard, ← Finset.card_image_of_injective _ (add_left_injective 1)]
  refine card_le_r (k := 3) (fun n hn => ?_) (apFree_of (by norm_num) ?_)
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    have := Finset.mem_range.mp (ht hx)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rintro ⟨a, d, hd, h⟩
  obtain ⟨x0, hx0, e0⟩ := Finset.mem_image.mp (h 0 (by norm_num))
  obtain ⟨x1, hx1, e1⟩ := Finset.mem_image.mp (h 1 (by norm_num))
  obtain ⟨x2, hx2, e2⟩ := Finset.mem_image.mp (h 2 (by norm_num))
  have := hfree (Finset.mem_coe.mpr hx0) (Finset.mem_coe.mpr hx1) (Finset.mem_coe.mpr hx2) (by omega)
  omega

end E142RLower

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H1_R2.H1 :=
  ⟨4, by norm_num, .of_forall fun N =>
    Behrend.roth_lower_bound.trans (by exact_mod_cast E142RLower.roth_le_r N)⟩
