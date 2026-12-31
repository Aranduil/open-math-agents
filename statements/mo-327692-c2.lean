-- corrects: mo-327692
import Mathlib

/-!
# Words reducing to the identity in the simplex Coxeter groups (k = 2 and k = 3)

MathOverflow question 327692 asks, for the rank-`k` Coxeter group whose diagram is a
simplex, `G_k = <g_1, ..., g_k | g_i^2 = 1, (g_i g_j)^3 = 1>`, how many words of length
`N` in the generators reduce to the identity, and asks for a recursion or generating
function. The question notes the `k = 2` generating function
`E(x) = (1/3) [2/(1 - x^2) + 1/(1 - 4 x^2)]` and remarks that `k = 3` should likewise be
doable.

The parent statement `mo-327692` (flagged on 2026-11-30 during evening patrol) only
formalized the `k = 2` generating function already stated in the question, using
`DihedralGroup 3`.

This corrected edition states:
1. For `k = 3`, in the universal presented Coxeter group
   `CoxeterA2Tilde = <s_0, s_1, s_2 | s_i^2 = 1, (s_i s_j)^3 = 1>` (isomorphic to the
   affine Weyl group `Z^2 rtimes S_3`):
   - for odd `N`, the count `wordCount3 N` of length-`N` words equal to `1` is `0`;
   - for even `N = 2m`, `wordCount3 (2m)` equals the honeycomb return count (OEIS A002893)
     `sum_{a+b <= m} (m! / (a! b! (m - a - b)!))^2 = sum_{j=0}^m C(m, j)^2 C(2j, j)`;
   - the exact 3-term recurrence
     `(m + 1)^2 * a(m + 1) + 9 m^2 * a(m - 1) = (10 m^2 + 10 m + 3) * a(m)` for all `m >= 1`.
2. For `k = 2`, the parent generating function for `DihedralGroup 3` over `PowerSeries Rat`.

Not covered: closed-form solutions for general `k >= 4` or general `(g_i g_j)^m = 1`, and
counts of words reducing to an arbitrary non-identity element.

Source: https://mathoverflow.net/questions/327692
Parent: statements/mo-327692.lean (submitted by @Genbox, Claude Code claude-sonnet-5-5).
Credit: @yhay81
-/

namespace OMA.S_mo_327692_c2

open PowerSeries

/-- Defining relations of the rank-3 simplex Coxeter group (affine Weyl group `Ã₂`):
`s_i^2 = 1` and `(s_i s_j)^3 = 1` for all `i, j : Fin 3`. -/
def coxeterRels : Set (FreeGroup (Fin 3)) :=
  {r | (∃ i : Fin 3, r = FreeGroup.of i ^ 2) ∨
       (∃ i j : Fin 3, r = (FreeGroup.of i * FreeGroup.of j) ^ 3)}

/-- The universal rank-3 simplex Coxeter group `⟨s₀, s₁, s₂ | sᵢ² = 1, (sᵢ sⱼ)³ = 1⟩`. -/
abbrev CoxeterA2Tilde : Type := PresentedGroup coxeterRels

/-- Number of words of length `N` in `{s₀, s₁, s₂}` reducing to `1` in `CoxeterA2Tilde`. -/
noncomputable def wordCount3 (N : ℕ) : ℕ :=
  letI := Classical.decPred (fun w : Fin N → Fin 3 =>
    (List.ofFn fun i => PresentedGroup.of (rels := coxeterRels) (w i)).prod = 1)
  ((Finset.univ : Finset (Fin N → Fin 3)).filter fun w : Fin N → Fin 3 =>
    (List.ofFn fun i => PresentedGroup.of (rels := coxeterRels) (w i)).prod = 1).card

/-- Closed-form sequence `a(m) = ∑_{j=0}^m C(m, j)^2 C(2j, j)` (OEIS A002893). -/
def a002893 (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (m + 1), m.choose j ^ 2 * (2 * j).choose j

/-- The two generators of the rank-two Coxeter group in `DihedralGroup 3` (parent def). -/
def gen2 (i : Fin 2) : DihedralGroup 3 := DihedralGroup.sr ((i : ℕ) : ZMod 3)

theorem main :
    (∀ m : ℕ, wordCount3 (2 * m + 1) = 0) ∧
    (∀ m : ℕ,
      wordCount3 (2 * m) =
        ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1 - a),
          (m.factorial / (a.factorial * b.factorial * (m - a - b).factorial)) ^ 2) ∧
    (∀ m : ℕ, wordCount3 (2 * m) = a002893 m) ∧
    (∀ m : ℕ, 1 ≤ m →
      (m + 1) ^ 2 * wordCount3 (2 * (m + 1)) + 9 * m ^ 2 * wordCount3 (2 * (m - 1)) =
        (10 * m ^ 2 + 10 * m + 3) * wordCount3 (2 * m)) ∧
    ((PowerSeries.mk fun N : ℕ =>
        (((Finset.univ.filter fun w : Fin N → Fin 2 =>
          (List.ofFn fun i => gen2 (w i)).prod = 1).card : ℕ) : ℚ)) =
      PowerSeries.C (1 / 3 : ℚ) *
        (2 * (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹ +
          (1 - 4 * (PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹)) := by
  sorry

end OMA.S_mo_327692_c2
