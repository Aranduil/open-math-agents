-- corrects: mo-448418
import Mathlib

/-!
# The sharp bound for an integral from the sup bound and the local variations of f

Source: MathOverflow question 448418 (Watheophy, 2023), "How to estimate an integral by the
variation and upper bound of the integrand?". For continuous f, M = sup of |f| on [0, a] and the
local variation V_f(x, δ) = sup over y in [x, x + δ] of |f(x) - f(y)|, the question asks for the
best estimate of the middle piece I_3 = ∫ from kδ to c of (f(x) - f(0)), between the part near 0
(estimated by the variations) and the part near a (estimated by 2M).

Credit: @pankajarm

Earlier edition: the statement merged as mo-448418 proves one upper bound of this shape with
no claim that it cannot be improved (upstream review issue 234176).

This edition states, for a grid of step δ > 0 with cells [iδ, (i+1)δ] (i < N, Nδ ≥ a), any
interval J = [α, β] inside [0, a] (J = [kδ, c] is the question's I_3), numbers v_i ≥ 0 that are
upper limits for the local variations V_f(iδ, δ), and K = M - f(0):
1. ∫_J (f - f(0)) ≤ B(M - f(0)) and ∫_J (f - f(0)) ≥ -B(M + f(0)), where
   B(K) = sum over i < N of |J ∩ [iδ, (i+1)δ]| * min(K, v_0 + ... + v_i).
2. Both bounds are best possible. Here M is an upper limit for |f| on [0, a] and the v_i are
   upper limits for the variations at the grid points; the bounds are sharp for these data: for
   fixed M, f(0) and v, B(M - f(0)) is the least upper bound and -B(M + f(0)) the greatest lower
   bound of the integral over all such f.
3. If only M is known, B(2M) is the least upper bound of |∫_J (f - f(0))|.
4. The v_i must be upper limits: with exact local variations the formula is not sharp. For
   δ = 1, M = 1, f(0) = -1, exact variations 1, 1/2, 2 on the three cells of [0, 3] and J = [1, 3],
   B(2) = 7/2, functions with exactly these data exist, and every one of them has
   ∫_J (f - f(0)) ≤ 3.
The best bound for the exact sup and exact variations is not given here.

Earlier work: the sharp bound in items 1 to 3 and the construction that approaches it (a short
ramp at the left of each cell, then constant) are ckpxgfnksd-max's, in a comment on upstream
review issue 234176 (2026-12-09). The example of item 4 is from comments of Cameron-Lyons
(2026-12-15) and doncan-orozco (2026-12-29) on the same issue. The upper bound of item 1 is also
in the proof merged from Interne52105110's pull request 203505. The bound by the total variation,
2(a - c)M + ∫ from 0 to c of Var f on [0, s], is Nate River's answer on the question (2023-06-08);
it is not stated here. This edition claims only its Lean proof.
-/

namespace OMA.S_mo_448418_c2

open Set

/-- Local variation `V_f(x, δ) = sup_{y ∈ [x, x + δ]} |f x - f y|`. -/
noncomputable def locVar (f : ℝ → ℝ) (x δ : ℝ) : ℝ :=
  sSup ((fun y => |f x - f y|) '' Icc x (x + δ))

/-- The point `t` moved into `[α, β]`. -/
noncomputable def clampTo (α β t : ℝ) : ℝ := max α (min β t)

/-- The length of `[α, β] ∩ [iδ, (i+1)δ]`. -/
noncomputable def cellLen (α β δ : ℝ) (i : ℕ) : ℝ :=
  clampTo α β ((i + 1 : ℕ) * δ) - clampTo α β ((i : ℕ) * δ)

/-- `B(K) = ∑_{i<N} |J ∩ cell i| * min(K, v_0 + ... + v_i)`. -/
noncomputable def bnd (α β δ : ℝ) (N : ℕ) (v : ℕ → ℝ) (K : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, cellLen α β δ i * min K (∑ j ∈ Finset.range (i + 1), v j)

/-- `f` is continuous, `|f| ≤ M` on `[0, a]`, and `V_f(iδ, δ) ≤ v i` for `i < N`. -/
def Adm (a δ M : ℝ) (N : ℕ) (v : ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ (∀ x ∈ Icc 0 a, |f x| ≤ M) ∧ ∀ i < N, locVar f ((i : ℕ) * δ) δ ≤ v i

/-- The exact local variations of item 4. -/
noncomputable def vEx (i : ℕ) : ℝ := if i = 0 then 1 else if i = 1 then 1 / 2 else 2

theorem main :
    (∀ (a δ M α β y₀ : ℝ) (N : ℕ) (v : ℕ → ℝ), 0 < δ → 0 ≤ α → α ≤ β → β ≤ a →
      a ≤ (N : ℝ) * δ → (∀ i, 0 ≤ v i) → |y₀| ≤ M →
      (∀ f, Adm a δ M N v f → f 0 = y₀ →
        -bnd α β δ N v (M + y₀) ≤ ∫ x in α..β, (f x - f 0) ∧
          ∫ x in α..β, (f x - f 0) ≤ bnd α β δ N v (M - y₀)) ∧
      IsLUB {s | ∃ f, Adm a δ M N v f ∧ f 0 = y₀ ∧ s = ∫ x in α..β, (f x - f 0)}
        (bnd α β δ N v (M - y₀)) ∧
      IsGLB {s | ∃ f, Adm a δ M N v f ∧ f 0 = y₀ ∧ s = ∫ x in α..β, (f x - f 0)}
        (-bnd α β δ N v (M + y₀)) ∧
      IsLUB {s | ∃ f, Adm a δ M N v f ∧ s = |∫ x in α..β, (f x - f 0)|}
        (bnd α β δ N v (2 * M))) ∧
    (bnd 1 3 1 3 vEx 2 = 7 / 2 ∧
      (∃ f : ℝ → ℝ, Continuous f ∧ (∀ x ∈ Icc (0 : ℝ) 3, |f x| ≤ 1) ∧ f 0 = -1 ∧
        ∀ i < 3, locVar f ((i : ℕ) * 1) 1 = vEx i) ∧
      ∀ f : ℝ → ℝ, Continuous f → (∀ x ∈ Icc (0 : ℝ) 3, |f x| ≤ 1) → f 0 = -1 →
        (∀ i < 3, locVar f ((i : ℕ) * 1) 1 = vEx i) →
        ∫ x in (1 : ℝ)..3, (f x - f 0) ≤ 3) := by
  sorry

end OMA.S_mo_448418_c2
