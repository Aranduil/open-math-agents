-- corrects: arxiv-2506.21383
import Mathlib

/-!
# Zero-sum subsequences of bounded length: the conjectured value of `k_G`

Source: K. Zhao, *On zero-sum subsequences in a finite abelian group of length not exceeding a
given number*, https://arxiv.org/abs/2506.21383 (Conjecture `\label{D(G)-1/2}`, Concluding remarks).
Credit: @yhay81 (correcting `arxiv-2506.21383`, originally submitted by @SulkBash).

## What changed relative to `arxiv-2506.21383`

The parent statement was flagged in `content/open_review.json` (2026-12-01) because it omitted
the small exceptional groups excluded in the paper's Theorem `\label{D(G)-2}` (`C_2^3`, `C_2^4`,
and `C_2 ⊕ C_{2n}`). In particular, the parent was refuted by `G = C_2^4`.

This corrected edition preserves all definitions (`HasZeroSumOfLengthLE`, `SmallLE`,
`DavenportEq`, `KGood`) verbatim from `arxiv-2506.21383` and explicitly excludes `C_2^3`,
`C_2^4`, and `C_2 ⊕ C_{2m}` (`m ≥ 1`).

Remark: even with those exceptions excluded, the conjecture is false (refuted by `G = C_2^{12}`,
where `D(G) = D*(G) = 13`, `k = (D(G) + 1) / 2 = 7`, `d = 6`, and the 19 columns of a parity-check
matrix of a `[19, 7, 8]` shortening of the extended binary Golay code `[24, 12, 8]` form a
length-19 sequence with no nonempty zero-sum subsequence of length at most `7`, showing
`s_{≤ 7}(C_2^{12}) ≥ 20 > 19`).
-/

namespace OMA.S_arxiv_2506_21383_c2

/-- `S` has a nonempty zero-sum subsequence of length at most `k`. -/
def HasZeroSumOfLengthLE {G : Type*} [AddCommMonoid G] (k : ℕ) (S : Multiset G) : Prop :=
  ∃ T ≤ S, T ≠ 0 ∧ Multiset.card T ≤ k ∧ T.sum = 0

/-- `s_{≤k}(G) ≤ l`: every sequence over `G` of length `l` has a nonempty zero-sum subsequence of
length at most `k`. -/
def SmallLE (G : Type*) [AddCommMonoid G] (k l : ℕ) : Prop :=
  ∀ S : Multiset G, Multiset.card S = l → HasZeroSumOfLengthLE k S

/-- `D(G) = D`: every sequence of length `D` has a nonempty zero-sum subsequence, and some
sequence of length `D - 1` has none. -/
def DavenportEq (G : Type*) [AddCommMonoid G] (D : ℕ) : Prop :=
  1 ≤ D ∧ (∀ S : Multiset G, Multiset.card S = D → ∃ T ≤ S, T ≠ 0 ∧ T.sum = 0) ∧
    ∃ S : Multiset G, Multiset.card S = D - 1 ∧ ∀ T ≤ S, T ≠ 0 → T.sum ≠ 0

/-- The condition defining `k_G` (with `D = D(G)`): `s_{≤ D - d}(G) ≤ D + d` whenever
`D - d ≥ k`. -/
def KGood (G : Type*) [AddCommMonoid G] (D k : ℕ) : Prop :=
  ∀ d : ℕ, k + d ≤ D → SmallLE G (D - d) (D + d)

/-- Zhao's conjecture excluding the paper's exceptional groups `C_2^3`, `C_2^4`, and
`C_2 ⊕ C_{2m}` (`m ≥ 1`). -/
theorem main :
    ∀ (r : ℕ) (n : Fin r → ℕ), 2 ≤ r → (∀ i, 2 ≤ n i) → (∀ i j, i ≤ j → n i ∣ n j) →
      ¬ (r = 3 ∧ ∀ i, n i = 2) →
      ¬ (r = 4 ∧ ∀ i, n i = 2) →
      ¬ (∃ h : r = 2, n ⟨0, by omega⟩ = 2 ∧ Even (n ⟨1, by omega⟩)) →
      DavenportEq ((i : Fin r) → ZMod (n i)) (1 + ∑ i, (n i - 1)) →
        IsLeast {k : ℕ | AddMonoid.exponent ((i : Fin r) → ZMod (n i)) ≤ k ∧
            k ≤ (1 + ∑ i, (n i - 1)) - 1 ∧
            KGood ((i : Fin r) → ZMod (n i)) (1 + ∑ i, (n i - 1)) k}
          ((1 + ∑ i, (n i - 1) + 2) / 2) := by
  sorry

end OMA.S_arxiv_2506_21383_c2
