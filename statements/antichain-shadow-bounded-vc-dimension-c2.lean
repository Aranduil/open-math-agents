-- corrects: antichain-shadow-bounded-vc-dimension
import Mathlib

/-! Note: For convenience in machine formalization, `[n]` will mean `{0, ..., n-1}`, while the
literature might instead define `[n] = {1, ..., n}`. However, this problem should generalize
well to any set of size `n`. -/
namespace OMA.S_antichain_shadow_bounded_vc_dimension_c2

/-- The `d`-shadow `∂_d 𝒜` of a family `𝒜` of subsets of `[n]`: the `d`-element
subsets of `[n]` contained in some member of `𝒜` (arXiv:2611.24505, §1). -/
def shadow (n d : ℕ) (𝒜 : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  𝒜.biUnion (fun A => A.powersetCard d)

/-- Conjecture 4.1 of Zhao–Ge, "Katona's Shadow Equality Persists under Bounded
VC-Dimension" (arXiv:2611.24505, §4).

Reading decisions (recorded per the formalize rules):
* `n` and `d` are implicitly in `ℕ`. It is given that `d ≥ 1` (rewritten as `1 ≤ d`).
* Families are finite: `𝒜 : Finset (Finset (Fin n))`, ground set `[n]` as `Fin n`.
* The relation with respect to which `𝒜` is an antichain is implicitly the subset relation `⊆`.
* The source's two questions ("Is it true that `|𝒜| ≤ |∂_d 𝒜|`? Is equality attained if and
  only if `𝒜 = (Q choose r)` with `Q ⊆ [n]`, `r > d`, and `|Q| = r + d`?") are stated as the
  conjunction of the inequality and the full equality classification of Conjecture 4.1. It is
  implied that the variables `Q : Finset (Fin n)` and `r : ℕ` are bound by the existential
  quantifier `∃`.
* The theorem body is left unproved: this is a statement, not a proof.
-/
theorem main :
    ∀ (n d : ℕ) (hd : 1 ≤ d) (𝒜 : Finset (Finset (Fin n))),
      𝒜.Nonempty →
      (IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) →
      𝒜.vcDim ≤ d →
      (∀ A ∈ 𝒜, d + 1 ≤ A.card) →
      𝒜.card ≤ (shadow n d 𝒜).card ∧
        (𝒜.card = (shadow n d 𝒜).card ↔
          ∃ (Q : Finset (Fin n)) (r : ℕ),
          𝒜 = Q.powersetCard r ∧ d < r ∧ Q.card = r + d) := by
  sorry

end OMA.S_antichain_shadow_bounded_vc_dimension_c2
