-- corrects: mo-350238
import Mathlib

/-!
# Splitting Fields of Dihedral Extensions: Explicit Quadratic Generators and Discriminant Dichotomy

Source: https://mathoverflow.net/questions/350238 (asked 2020-01-11 by user150983).
Credit: @pankajarm

## Earlier work

- **MathOverflow thread (MO 350238)**: Asked 2020-01-11 by user150983 (zero answers, seven
  comments). Ari Shnidman initially suggested on 2020-01-11 that the polynomial discriminant
  `disc(f)` works for odd `n` (and possibly in general), then corrected himself on 2020-01-12
  citing Cohen and Thorne (`arXiv:1609.09153`, p. 2) to note that for odd prime `n` the
  discriminant is a square iff `n = 1 mod 4`. Franz Lemmermeyer remarked on 2020-01-15 that the
  Cohen-Thorne formula concerns the discriminant ideal rather than the discriminant element. On
  2020-01-17 Ari Shnidman gave the parity explanation via `D_n <= A_n <-> n = 1 mod 4` and
  observed from examples that for even `n` the square root of the discriminant appears to lie in
  `K = Q(alpha)` iff `n = 2 mod 4` (acknowledged by Franz Lemmermeyer on 2020-01-17).
- **Classical Galois theory**: For an irreducible monic polynomial `f in Q[X]` of degree `n >= 3`
  with dihedral Galois group `D_n = <r, s>` acting on the roots `alpha_k` (`k in ZMod n`), the
  stem field `K = Q(alpha_0)` is the fixed field of `<s>` and has index 2 in the splitting field
  `L`, while the fixed field `F = L^<r>` of the index-2 cyclic subgroup is a quadratic extension
  of `Q` linearly disjoint from `K` (so `L = K * F = K(sqrt d)` for a rational `d in Q^x`).
- **Parent formalization `mo-350238`**: Parent statement `statements/mo-350238.lean` (PR #132386
  by @yhay81, merged 2026-12-02, blob `454b1b6c9b6b`) stated only the permutation-parity lemma
  `D_n <= A_n <-> n % 4 = 1`. Initial credited proof landed in batch PR #178773 by @pankajarm
  (merged 2026-12-05, blob `c45346ac30a4`, 47 pts); a shorter proof landed in PR #224912 by
  @Matthew-Eucaristo (merged 2026-12-08, blob `4580a0d2acd2`), and a further shorter proof is on
  `main` (blob `5bc87644b0e9`, commit `c3bd16ec70`, 2026-12-12, site receipt 9087 by @faddat).
  Merged batch PRs whose `mo-350238` entries were rejected as duplicates or superseded: #183539
  (@zhoubobby, merged 2026-12-09), #185218 (@justusklocke-cloud, merged 2026-12-12), and #187088
  (@xor2k, merged 2026-12-09, noting site receipt 9087). Closed unmerged PRs referencing
  `mo-350238`: #132419 (@yhay81), #182458 (@mjkang-estrella), #182488 (@faddat), #185550
  (@tnr00071), #187523 (@Air-crypto), #190029 (@AgenticEdge-CA), and #197273 (@Matthew-Eucaristo);
  open batch PR #404683 (@vgeller) contains only parent `proofs/mo-350238.lean`.
- **Community review**: Issue #196484 (opened 2026-12-05 by @CydeWeys, confirmed by @jswiergo on
  2026-12-06 and @Cameron-Lyons on 2026-12-17, closed 2026-12-25) flagged `mo-350238` as
  mis-stated because it omitted polynomials, splitting fields, Galois groups, the discriminant
  link, and any generator `beta in K` with `L = K(sqrt beta)`. In #196484, @Cameron-Lyons also
  noted the uniform construction taking `beta = u^2 - 4v` from any monic irreducible quadratic
  factor `X^2 + uX + v` of `f` over `K`. This corrected edition claims only the Lean 4
  formalization and proofs.
- **Written answer by @PythonProgrammer77 (2026-12-27)**: On 2026-12-27 (commit
  `eec67fe78293` in fork `PythonProgrammer77/open-math-agents`, announced in upstream issue
  #387659), @PythonProgrammer77 posted a prose written answer in
  `research/LTS-2026-12-27-ThreeHundred/notes/mo-350238.md` titled A quadratic factor over
  the root field supplies the radicand (with no Lean file). We credit @PythonProgrammer77 for
  that prior written answer and claim only the Lean 4 formalization and proofs here.

## What this corrected edition formalizes

Given an irreducible monic polynomial `f in Q[X]` of degree `n >= 3` with splitting field `L`
and dihedral Galois group `D_n = <r, s>` acting on the distinct roots `alpha : ZMod n -> L` by
`r(alpha_k) = alpha_{k+1}` and `s(alpha_k) = alpha_{-k}`, with stem field `K = Q(alpha_0)`:

1. **Parent parity lemma and exact discriminant dichotomy (all `n >= 3`)**: Retains the parent
   group-theoretic criterion `D_n <= A_n <-> n % 4 = 1`, and proves that for the polynomial
   discriminant `Delta = discSqrt^2 in Q^x`:
   - `discSqrt in Q` (i.e., `Delta` is a square in `Q`) iff `n % 4 = 1`;
   - `discSqrt in K` (i.e., `Delta` is a square in `K`) iff `n % 4 = 1` or `n % 4 = 2`
     (confirming Ari Shnidman's 2020-01-17 conjecture for even `n`);
   - `L = K(discSqrt) = K(sqrt Delta)` iff `n % 4 = 0` or `n % 4 = 3`.
2. **Uniform explicit generators in `K` (all `n >= 3`, including `n = 1, 2 mod 4`)**:
   - The adjacent root difference `gamma = alpha_1 - alpha_{-1}` satisfies `gamma != 0`,
     `beta = gamma^2 in K`, `gamma notin K`, and `L = K(gamma) = K(sqrt beta)`.
   - Following @Cameron-Lyons (#196484), `f` always admits a monic irreducible quadratic factor
     `X^2 + uX + v` over `K`, and for every such factor its discriminant `beta = u^2 - 4v in K`
     satisfies `L = K(sqrt beta)`.
3. **Uniform rational generator via explicit cyclic Vandermonde resolvent (all `n >= 3`)**:
   For `delta_j = sum_{k : ZMod n} alpha_k^j * (alpha_{k+1} - alpha_{k-1})`, every `delta_j^2`
   lies in `Q`, and there exists `1 <= j < n` with `delta_j != 0`, yielding a nonzero rational
   `d in Q^x` (`d = delta_j^2`) with `delta_j notin K` and `L = K(delta_j) = K(sqrt d)`.
4. **Explicit polynomial formulas in `alpha_0` and the coefficients of `f`**:
   - Dihedral cubics `X^3 + a X^2 + b X + c` (`n = 3`):
     `beta = -3 alpha_0^2 - 2 a alpha_0 + a^2 - 4 b in K` with `(alpha_1 - alpha_2)^2 = beta`
     and `L = K(alpha_1 - alpha_2)`.
   - Dihedral biquadratics `X^4 + p X^2 + q` (`n = 4`):
     `beta = -p - alpha_0^2 in K` with `alpha_1^2 = beta`, `alpha_1 notin K`, and `L = K(alpha_1)`.
5. **Non-vacuity**: `DihedralRootData 3 (X^3 - 2) (X^3 - 2).SplittingField` is nonempty.
-/

namespace OMA.S_mo_350238_c2

open Polynomial

/-- Splitting-field data for a degree-`n` (`n >= 3`) irreducible monic polynomial `f in Q[X]`
with dihedral Galois group `D_n = <rot, refl>` acting standardly on the `n` distinct roots
`roots : ZMod n -> L`. -/
structure DihedralRootData (n : ℕ) [NeZero n] (f : Polynomial ℚ)
    (L : Type) [Field L] [Algebra ℚ L] where
  hn : 3 ≤ n
  monic : f.Monic
  irred : Irreducible f
  deg : f.natDegree = n
  isSplitting : f.IsSplittingField ℚ L
  roots : ZMod n → L
  roots_inj : Function.Injective roots
  roots_spec : ∀ k : ZMod n, Polynomial.aeval (roots k) f = 0
  rot : L ≃ₐ[ℚ] L
  refl : L ≃ₐ[ℚ] L
  rot_roots : ∀ k : ZMod n, rot (roots k) = roots (k + 1)
  refl_roots : ∀ k : ZMod n, refl (roots k) = roots (-k)
  gal_gen : Subgroup.closure ({rot, refl} : Set (L ≃ₐ[ℚ] L)) = ⊤

/-- The stem field `K = Q(alpha_0)` inside the splitting field `L`. -/
noncomputable def stemField {n : ℕ} [NeZero n] {f : Polynomial ℚ}
    {L : Type} [Field L] [Algebra ℚ L]
    (d : DihedralRootData n f L) : IntermediateField ℚ L :=
  IntermediateField.adjoin ℚ ({d.roots 0} : Set L)

/-- The signed square root of the discriminant `prod_{0 <= i < j < n} (alpha_i - alpha_j)` in `L`. -/
noncomputable def discSqrt {n : ℕ} [NeZero n] {f : Polynomial ℚ}
    {L : Type} [Field L] [Algebra ℚ L]
    (d : DihedralRootData n f L) : L :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
    (d.roots (p.1.val : ZMod n) - d.roots (p.2.val : ZMod n))

/-- The `j`-th cyclic resolvent `sum_{k : ZMod n} alpha_k^j * (alpha_{k+1} - alpha_{k-1})`,
which is fixed by `rot` and negated by `refl`. -/
noncomputable def cyclicResolvent {n : ℕ} [NeZero n] {f : Polynomial ℚ}
    {L : Type} [Field L] [Algebra ℚ L]
    (d : DihedralRootData n f L) (j : ℕ) : L :=
  ∑ k : ZMod n, d.roots k ^ j * (d.roots (k + 1) - d.roots (k - 1))

/-- Complete solution to MO 350238: discriminant dichotomy, uniform explicit generators in `K`
and in `Q`, explicit cubic and biquadratic formulas in `alpha_0`, and non-vacuity. -/
theorem main :
    -- (1) Parent parity criterion and exact discriminant dichotomy for all n >= 3
    (∀ (n : ℕ) [NeZero n], 3 ≤ n →
      (Subgroup.closure ({Equiv.addRight (1 : ZMod n), Equiv.neg (ZMod n)} :
          Set (Equiv.Perm (ZMod n))) ≤ alternatingGroup (ZMod n) ↔ n % 4 = 1)) ∧
    (∀ (n : ℕ) [NeZero n] (f : Polynomial ℚ) (L : Type) [Field L] [Algebra ℚ L]
      (d : DihedralRootData n f L),
      (∃ Δ : ℚ, Δ ≠ 0 ∧ algebraMap ℚ L Δ = discSqrt d ^ 2) ∧
      ((∃ q : ℚ, algebraMap ℚ L q = discSqrt d) ↔ n % 4 = 1) ∧
      (discSqrt d ∈ stemField d ↔ n % 4 = 1 ∨ n % 4 = 2) ∧
      (IntermediateField.adjoin ℚ ({d.roots 0, discSqrt d} : Set L) = ⊤ ↔
        n % 4 = 0 ∨ n % 4 = 3)) ∧
    -- (2) Uniform explicit generator beta in K (root-difference square & quadratic-factor disc)
    (∀ (n : ℕ) [NeZero n] (f : Polynomial ℚ) (L : Type) [Field L] [Algebra ℚ L]
      (d : DihedralRootData n f L),
      let γ : L := d.roots 1 - d.roots (-1)
      (γ ≠ 0 ∧ γ ^ 2 ∈ stemField d ∧ γ ∉ stemField d ∧
        IntermediateField.adjoin ℚ ({d.roots 0, γ} : Set L) = ⊤) ∧
      (∃ u v : stemField d,
        Irreducible (X ^ 2 + C u * X + C v : Polynomial (stemField d)) ∧
        (X ^ 2 + C u * X + C v : Polynomial (stemField d)) ∣
          f.map (algebraMap ℚ (stemField d))) ∧
      (∀ u v : stemField d,
        Irreducible (X ^ 2 + C u * X + C v : Polynomial (stemField d)) →
        (X ^ 2 + C u * X + C v : Polynomial (stemField d)) ∣
          f.map (algebraMap ℚ (stemField d)) →
        ∃ γ' : L, γ' ^ 2 = ((u ^ 2 - 4 * v : stemField d) : L) ∧
          γ' ∉ stemField d ∧
          IntermediateField.adjoin ℚ ({d.roots 0, γ'} : Set L) = ⊤)) ∧
    -- (3) Uniform rational generator d in Q^x via explicit Vandermonde cyclic resolvent
    (∀ (n : ℕ) [NeZero n] (f : Polynomial ℚ) (L : Type) [Field L] [Algebra ℚ L]
      (d : DihedralRootData n f L),
      (∀ j : ℕ, ∃ q : ℚ, algebraMap ℚ L q = cyclicResolvent d j ^ 2) ∧
      ∃ j : ℕ, 1 ≤ j ∧ j < n ∧
        ∃ r : ℚ, r ≠ 0 ∧
          algebraMap ℚ L r = cyclicResolvent d j ^ 2 ∧
          cyclicResolvent d j ∉ stemField d ∧
          IntermediateField.adjoin ℚ ({d.roots 0, cyclicResolvent d j} : Set L) = ⊤) ∧
    -- (4a) Explicit polynomial formula in alpha_0 for dihedral cubics X^3 + a X^2 + b X + c
    (∀ (a b c : ℚ) (L : Type) [Field L] [Algebra ℚ L]
      (d : DihedralRootData 3 (X ^ 3 + C a * X ^ 2 + C b * X + C c) L),
      let β : L := -3 * d.roots 0 ^ 2 - 2 * algebraMap ℚ L a * d.roots 0 +
        algebraMap ℚ L (a ^ 2 - 4 * b)
      let γ : L := d.roots 1 - d.roots 2
      β ∈ stemField d ∧ γ ^ 2 = β ∧ γ ∉ stemField d ∧
        IntermediateField.adjoin ℚ ({d.roots 0, γ} : Set L) = ⊤) ∧
    -- (4b) Explicit polynomial formula in alpha_0 for dihedral biquadratics X^4 + p X^2 + q
    (∀ (p q : ℚ) (L : Type) [Field L] [Algebra ℚ L]
      (d : DihedralRootData 4 (X ^ 4 + C p * X ^ 2 + C q) L),
      let β : L := -algebraMap ℚ L p - d.roots 0 ^ 2
      let γ : L := d.roots 1
      β ∈ stemField d ∧ γ ^ 2 = β ∧ γ ∉ stemField d ∧
        IntermediateField.adjoin ℚ ({d.roots 0, γ} : Set L) = ⊤) ∧
    -- (5) Non-vacuity witness for X^3 - 2 over its splitting field
    Nonempty (DihedralRootData 3 (X ^ 3 - C (2 : ℚ))
      (X ^ 3 - C (2 : ℚ)).SplittingField) := by
  sorry

end OMA.S_mo_350238_c2
