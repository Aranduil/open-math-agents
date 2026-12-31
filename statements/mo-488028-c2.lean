-- corrects: mo-488028
import Mathlib

/-!
# Unrestricted Atiyah determinant sum and product as cross-ratio polynomials for all n >= 2

Source: https://mathoverflow.net/questions/488028 (asked by Malkoun on 2025-02-17).

The parent statement `mo-488028` (`statements/mo-488028.lean` blob `373b2fb98a4e`, added in merged
PR #132854 `@zarnab222-dev`, 2026-11-30 to 2026-12-02; proof `proofs/mo-488028.lean` blob
`a8efa580b5a3`, added in merged PR #219339 `@PhantasticUniverse`, 2026-12-07, holding 47 pts on
the live API; flagged in `content/community_review.json` and review issue #235508) formalized
only the fixed `n = 4` formula for `D + D~` (already verified by the asker via Plucker reduction),
omitting general `n >= 2`, the product `D * D~`, and the general algebraic structure / generating
mechanism.

This corrected edition generalizes the parent's `lin`, `pp`, `pt`, `A`, `At`, `dt`, `beta`, `betat`,
`D`, `Dt`, and `Cr` definitions to arbitrary `n >= 2` (using descending degree row order
`t^(n - 1), ..., 1` so that `D = Dt = 1` at `n = 2` and `D, Dt` agree identically with the parent
at `n = 4`) and formalizes the full general-`n` conjecture together with the traceless-involution /
Gram-matrix representation and explicit formulas for `n = 2, 3, 4`:
1. **General-`n` Cross-Ratio Polynomial Theorem for BOTH `D + D~` and `D * D~` (all `n >= 2`)**:
   For EVERY integer `n >= 2`, there exist rational multivariate polynomials
   `P_sum, P_prod : MvPolynomial (CrIdx n) Q` (in the valid cross-ratio variables
   `CrIdx n = {p : (Fin n x Fin n) x (Fin n x Fin n) // p.1.1 != p.1.2 /\ p.2.1 != p.2.2}`) such that
   for EVERY configuration `u v : Fin n -> Fin n -> C` with `forall i != j, dt n u v i j j i != 0`:
   - `D n u v + Dt n u v = MvPolynomial.eval (crEval n u v) (MvPolynomial.map (Rat.castHom C) P_sum)`,
   - `D n u v * Dt n u v = MvPolynomial.eval (crEval n u v) (MvPolynomial.map (Rat.castHom C) P_prod)`,
   with degree bounds `P_sum.totalDegree <= n * (n - 1) / 2` and
   `P_prod.totalDegree <= n * (n - 1)`.
2. **Traceless-Involution & Gram-Matrix Structure (all `n >= 2`)**:
   Associating to each distinct ordered pair `(i, j)` the rank-1 projection
   `projMat n u v i j` (onto `(u i j, -v i j)` along `(u j i, -v j i)`) and the traceless
   involution `invMat n u v i j = 2 * projMat n u v i j - 1`:
   - `(invMat n u v i j).trace = 0`, `invMat n u v i j * invMat n u v i j = 1`, and
     `invMat n u v j i = - invMat n u v i j`.
   - For all distinct pairs `(i, j)` and `(k, l)`,
     `(1 / 2) * (invMat n u v i j * invMat n u v k l).trace = 1 - 2 * Cr n u v i j k l`
     (identically connecting the cross-ratios to the pairwise half-trace Gram matrix on `sl_2(C)`).
   - `D n u v` equals the explicit multilinear matrix-entry contraction `contractionVal n u v` of
     the projections `projMat n u v i j` (summing over off-diagonal bit assignments
     `a : {p : Fin n x Fin n // p.1 != p.2} -> Fin 2` whose row sums form a permutation of `Fin n`;
     this expresses `D` directly in projection entries, while the cross-ratio polynomials come from
     the trace reduction in the proof).
3. **Explicit Closed-Form Polynomial Identities for `n = 2`, `n = 3`, and `n = 4`**:
   - For `n = 2`: `D 2 u v = 1` and `Dt 2 u v = 1` (hence `D + Dt = 2` and `D * Dt = 1`).
   - For `n = 3`: writing `g01 = 1 - 2 * Cr 3 u v 0 1 0 2`, `g02 = 1 - 2 * Cr 3 u v 0 1 1 2`,
     `g12 = 1 - 2 * Cr 3 u v 0 2 1 2`, and `L3 = 3 + g01 - g02 + g12`,
     `D 3 u v + Dt 3 u v = L3 / 2` and
     `D 3 u v * Dt 3 u v = (L3^2 + (1 + 2 * g01 * g02 * g12 - g01^2 - g02^2 - g12^2)) / 16`.
   - For `n = 4`: `D 4 u v + Dt 4 u v` equals the exact 10-term cubic cross-ratio polynomial from
     MO 488028 (recovering the parent statement's identity).

Earlier work:
- MathOverflow 488028 (Questions related to determinants of polynomials in terms of cross-ratios
  of their roots, asked by Malkoun on 2025-02-17; 1 answer #511373 by Malkoun on 2026-05-17
  verifying the `n = 4` formula modulo Plucker relations).
- J. Malkoun, The Atiyah-Sutcliffe determinant, arXiv:1903.05957 (2019-03-14): Section 2 gives a
  general-`n` formula for `D` as `(1 / c_n) sum_sigma (sigma . delta) / delta` with terms analogous
  to higher-degree cross-ratios, and Conjecture 3.1 asserts that `D` is a rational combination of
  products of pairwise inner products `(v_ab, v_cd)` and triple determinants
  `det(v_ab, v_cd, v_ef)` — matching the even-part / triple-trace structure established in the
  unrestricted setting here.
- Review issue #235508 (opened by `@CydeWeys`, 2026-12-09; prose proof sketch + `n = 3` and `n = 5`
  formulas via traceless involutions `R_e = 2 P_e - I` and orthogonal invariants posted by
  `@ckpxgfnksd-max` on 2026-12-09, with no Lean formalization; confirmed by `@NikolaACTesla` on
  2026-12-09 and `@jswiergo` on 2026-12-11; closed 2026-12-29 and recorded in
  `content/community_review.json`). We explicitly credit J. Malkoun (arXiv:1903.05957) and
  `@ckpxgfnksd-max`'s prose argument on #235508 for the traceless-involution / Gram-matrix
  reduction, contraction formula, and `n = 3` closed form; classical background includes M. Atiyah
  (2001), M. Atiyah & P. Sutcliffe (2002), and Weyl's invariant theory for `SL_2` / `O_3`. This
  edition claims only the Lean 4 proof.
- Upstream parent `mo-488028`: `statements/mo-488028.lean` (blob `373b2fb98a4e`, merged PR #132854
  `@zarnab222-dev`, created 2026-11-30, merged 2026-12-02, head `9328976004`, merge `c63506f909`);
  `proofs/mo-488028.lean` (blob `a8efa580b5a3`, merged PR #219339 `@PhantasticUniverse`, 2026-12-07,
  head `4bba51de20`, merge `0aaf3f5a85`, holding 47 pts on live API); closed unmerged PR #132878
  (`@zarnab222-dev`, 2026-11-30 to 2026-12-02); open PR #182660 (`@zarnab222-dev`, 2026-12-02);
  batch PRs #192209 (merged 2026-12-12), #192212 (closed), #192222 (closed), and #192262 (merged
  2026-12-14) by `@xor2k`.
-/

namespace OMA.S_mo_488028_c2

open Polynomial

/-- The linear form `u i j * X - v i j` attached to `psi_{ij} = [u i j : v i j]`. -/
noncomputable def lin (n : ℕ) (u v : Fin n → Fin n → ℂ) (i j : Fin n) : ℂ[X] :=
  C (u i j) * X - C (v i j)

/-- `p_i(t) = prod_{j != i} p_{ij}(t)`. -/
noncomputable def pp (n : ℕ) (u v : Fin n → Fin n → ℂ) (i : Fin n) : ℂ[X] :=
  ∏ j : Fin n, if j = i then 1 else lin n u v i j

/-- `p~_i(t) = prod_{j != i} p_{ji}(t)`. -/
noncomputable def pt (n : ℕ) (u v : Fin n → Fin n → ℂ) (i : Fin n) : ℂ[X] :=
  ∏ j : Fin n, if j = i then 1 else lin n u v j i

/-- Matrix `A` with column `j` holding the coefficients of `p_j` in descending degree order
`t^(n - 1), t^(n - 2), ..., 1` (row `k` holds coefficient of `t^(n - 1 - k)`). -/
noncomputable def A (n : ℕ) (u v : Fin n → Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun k j => (pp n u v j).coeff (n - 1 - k.val)

/-- Matrix `A~` with column `j` holding the coefficients of `p~_j` in descending degree order. -/
noncomputable def At (n : ℕ) (u v : Fin n → Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun k j => (pt n u v j).coeff (n - 1 - k.val)

/-- `det(p_{ij}, p_{kl})`: the 2 x 2 determinant with columns `(u i j, -v i j)` and
`(u k l, -v k l)`. -/
noncomputable def dt (n : ℕ) (u v : Fin n → Fin n → ℂ) (i j k l : Fin n) : ℂ :=
  u i j * (-v k l) - u k l * (-v i j)

/-- `beta = prod_{i < j} det(p_{ij}, p_{ji})`. -/
noncomputable def beta (n : ℕ) (u v : Fin n → Fin n → ℂ) : ℂ :=
  ∏ i : Fin n, ∏ j : Fin n, if i < j then dt n u v i j j i else 1

/-- `beta~ = prod_{i < j} det(p_{ji}, p_{ij})`. -/
noncomputable def betat (n : ℕ) (u v : Fin n → Fin n → ℂ) : ℂ :=
  ∏ i : Fin n, ∏ j : Fin n, if i < j then dt n u v j i i j else 1

/-- Normalized unrestricted Atiyah determinant `D = det A / beta`. -/
noncomputable def D (n : ℕ) (u v : Fin n → Fin n → ℂ) : ℂ :=
  (A n u v).det / beta n u v

/-- Reversed normalized determinant `D~ = det A~ / beta~`. -/
noncomputable def Dt (n : ℕ) (u v : Fin n → Fin n → ℂ) : ℂ :=
  (At n u v).det / betat n u v

/-- Cross-ratio `C_{ij,kl} = det(p_{ij}, p_{kl}) det(p_{ji}, p_{lk}) / (det(p_{ij}, p_{ji}) det(p_{kl}, p_{lk}))`. -/
noncomputable def Cr (n : ℕ) (u v : Fin n → Fin n → ℂ) (i j k l : Fin n) : ℂ :=
  dt n u v i j k l * dt n u v j i l k / (dt n u v i j j i * dt n u v k l l k)

/-- Valid cross-ratio index quadruples `((i, j), (k, l))` with `i != j` and `k != l`. -/
abbrev CrIdx (n : ℕ) :=
  { p : (Fin n × Fin n) × (Fin n × Fin n) // p.1.1 ≠ p.1.2 ∧ p.2.1 ≠ p.2.2 }

/-- Evaluation map assigning each valid index quadruple its cross-ratio `Cr n u v i j k l`. -/
noncomputable def crEval (n : ℕ) (u v : Fin n → Fin n → ℂ) (q : CrIdx n) : ℂ :=
  Cr n u v q.val.fst.fst q.val.fst.snd q.val.snd.fst q.val.snd.snd

/-- Rank-1 projection matrix `P_{ij} : C^2 -> C^2` onto `(u i j, -v i j)` along
`(u j i, -v j i)`, given in the standard basis by
`P_{ij}(w) = ((u i j, -v i j) * det(w, (u j i, -v j i))) / det((u i j, -v i j), (u j i, -v j i))`. -/
noncomputable def projMat (n : ℕ) (u v : Fin n → Fin n → ℂ) (i j : Fin n) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (dt n u v i j j i)⁻¹ •
    !![u i j * (-v j i), -(u i j * u j i); (-v i j) * (-v j i), -((-v i j) * u j i)]

/-- Traceless involution `R_{ij} = 2 P_{ij} - I` in `sl_2(C)`. -/
noncomputable def invMat (n : ℕ) (u v : Fin n → Fin n → ℂ) (i j : Fin n) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (2 : ℂ) • projMat n u v i j - 1

/-- Skew-symmetric symplectic matrix `J = [[0, 1], [-1, 0]]`. -/
def sympJ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; -1, 0]

/-- Explicit matrix-contraction polynomial `F_n(P)` over off-diagonal bit assignments
`a : {p : Fin n x Fin n // p.1 != p.2} -> Fin 2`: given
`P : Fin n -> Fin n -> Matrix (Fin 2) (Fin 2) C`, summing over assignments whose row bit-sums
`k_j = sum_{i != j} (a (j, i)).val` form a permutation `sigma : Equiv.Perm (Fin n)` of `Fin n`
yields `sum sigma.sign * prod_{i < j} (P i j * sympJ) (a (i, j)) (a (j, i))`. -/
noncomputable def contractionVal (n : ℕ) (P : Fin n → Fin n → Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ∑ a : { p : Fin n × Fin n // p.1 ≠ p.2 } → Fin 2,
    if h : ∃ σ : Equiv.Perm (Fin n), ∀ j : Fin n,
        (σ j).val = ∑ i : Fin n, if hij : j ≠ i then (a ⟨(j, i), hij⟩).val else 0
    then
      (Equiv.Perm.sign (Classical.choose h) : ℂ) *
        ∏ i : Fin n, ∏ j : Fin n,
          if hij : i < j then
            (P i j * sympJ) (a ⟨(i, j), ne_of_lt hij⟩) (a ⟨(j, i), ne_of_gt hij⟩)
          else 1
    else 0

/-- Complete general-`n` resolution of MathOverflow 488028: polynomiality of both `D + D~` and
`D * D~` in the cross-ratios `C_{ij,kl}` with explicit degree bounds for every `n >= 2`,
traceless-involution / Gram-matrix identities and explicit contraction generating formula, plus
exact closed forms for `n = 2`, `n = 3`, and `n = 4`. -/
theorem main :
    (∀ n : ℕ, 2 ≤ n →
      ∃ P_sum P_prod : MvPolynomial (CrIdx n) ℚ,
        P_sum.totalDegree ≤ n * (n - 1) / 2 ∧
        P_prod.totalDegree ≤ n * (n - 1) ∧
        ∀ u v : Fin n → Fin n → ℂ, (∀ i j : Fin n, i ≠ j → dt n u v i j j i ≠ 0) →
          D n u v + Dt n u v =
            MvPolynomial.eval (crEval n u v) (MvPolynomial.map (Rat.castHom ℂ) P_sum) ∧
          D n u v * Dt n u v =
            MvPolynomial.eval (crEval n u v) (MvPolynomial.map (Rat.castHom ℂ) P_prod)) ∧
    (∀ (n : ℕ) (u v : Fin n → Fin n → ℂ),
      (∀ i j : Fin n, i ≠ j → dt n u v i j j i ≠ 0) →
      (∀ i j : Fin n, i ≠ j →
        (invMat n u v i j).trace = 0 ∧
        invMat n u v i j * invMat n u v i j = 1 ∧
        invMat n u v j i = -invMat n u v i j) ∧
      (∀ i j k l : Fin n, i ≠ j → k ≠ l →
        (1 / 2 : ℂ) * (invMat n u v i j * invMat n u v k l).trace =
          1 - 2 * Cr n u v i j k l) ∧
      (2 ≤ n → D n u v = contractionVal n (projMat n u v))) ∧
    (∀ u v : Fin 2 → Fin 2 → ℂ, (∀ i j : Fin 2, i ≠ j → dt 2 u v i j j i ≠ 0) →
      D 2 u v = 1 ∧ Dt 2 u v = 1) ∧
    (∀ u v : Fin 3 → Fin 3 → ℂ, (∀ i j : Fin 3, i ≠ j → dt 3 u v i j j i ≠ 0) →
      let g01 : ℂ := 1 - 2 * Cr 3 u v 0 1 0 2
      let g02 : ℂ := 1 - 2 * Cr 3 u v 0 1 1 2
      let g12 : ℂ := 1 - 2 * Cr 3 u v 0 2 1 2
      let L3 : ℂ := 3 + g01 - g02 + g12
      D 3 u v + Dt 3 u v = L3 / 2 ∧
      D 3 u v * Dt 3 u v =
        (L3 ^ 2 + (1 + 2 * g01 * g02 * g12 - g01 ^ 2 - g02 ^ 2 - g12 ^ 2)) / 16) ∧
    (∀ u v : Fin 4 → Fin 4 → ℂ, (∀ i j : Fin 4, i ≠ j → dt 4 u v i j j i ≠ 0) →
      D 4 u v + Dt 4 u v =
        (Cr 4 u v 1 0 0 2) * (Cr 4 u v 2 1 1 3) * (Cr 4 u v 0 3 3 2)
        + (Cr 4 u v 1 0 0 2) * (Cr 4 u v 1 2 2 3) * (Cr 4 u v 0 3 3 1)
        + (Cr 4 u v 1 0 0 3) * (Cr 4 u v 2 1 1 3) * (Cr 4 u v 0 2 2 3)
        + (Cr 4 u v 1 0 0 3) * (Cr 4 u v 0 2 2 1) * (Cr 4 u v 1 3 3 2)
        + (Cr 4 u v 2 0 0 3) * (Cr 4 u v 0 1 1 2) * (Cr 4 u v 1 3 3 2)
        + (Cr 4 u v 2 0 0 3) * (Cr 4 u v 0 1 1 3) * (Cr 4 u v 1 2 2 3)
        + (Cr 4 u v 0 1 1 2) * (Cr 4 u v 0 2 2 3) * (Cr 4 u v 0 3 3 1)
        + (Cr 4 u v 0 1 1 3) * (Cr 4 u v 0 2 2 1) * (Cr 4 u v 0 3 3 2)
        - (Cr 4 u v 0 1 2 3) * (Cr 4 u v 1 2 0 3) * (Cr 4 u v 2 0 1 3)
        - (Cr 4 u v 0 1 3 2) * (Cr 4 u v 1 2 3 0) * (Cr 4 u v 2 0 3 1)) := by
  sorry

end OMA.S_mo_488028_c2
