-- corrects: mo-181578
import Mathlib

/-!
# A tropical Positivstellensatz with certificates in the input polynomials

Source: https://mathoverflow.net/questions/181578 (Tadashi, 2014-09-23).
Credit: @pankajarm

The problem as the site states it (upstream content/rewrites/s0280.json.gz, entry mo-181578,
word for word):

> Is there a tropical Positivstellensatz: a theorem that characterizes, by algebraic certificates,
> the tropical polynomial inequalities that hold on a given tropical semialgebraic set? If not,
> what are the main obstructions?
>
> **Definitions**
> - Tropical semialgebraic set: a subset of $\mathbb R^n$ defined by a finite sequence of tropical
>   polynomial equations and tropical polynomial inequalities, or a finite union of such sets.
> - Classical model: in real algebraic geometry, Stengle's Positivstellensatz can be used to
>   characterize the polynomials that are positive on a semialgebraic set.
>
> **What counts as a solution**: a precise statement and proof of a tropical analogue of Stengle's
> theorem for these sets, or a proof that a natural formulation fails.
>
> **Notes**: the source fixes neither the form of the certificate nor the convention (max-plus or
> min-plus). A solution must state both.

Convention: max-plus (`⊕ = max`, `⊙ = +`, `-∞` the tropical zero), solutions in `ℝⁿ`.

Answer stated here (Akian, Béreau and Gaubert, "The Nullstellensatz and Positivstellensatz for
sparse tropical polynomial systems", arXiv:2312.05859, Theorem 4.1 and Remark 4.2): yes. A
two-sided system `f⁺ᵢ(x) ⊲ᵢ f⁻ᵢ(x)` with `⊲ᵢ ∈ {≥, =, >}` has a real solution exactly when its
linearization has one: the tropical linear system read off from the truncated Macaulay
matrices of the input, whose rows are the shifted copies `X^α f^±ᵢ` supported in the truncation
set and whose unknowns `y_β` stand for the monomials `⟨β, x⟩`. Form of the certificate: a
tropical polynomial relation `h⁺ ⊲ h⁻` holds on a tropical semialgebraic set exactly when, for
each basic piece and each relation of the negation of `h⁺ ⊲ h⁻` (one relation for `≥` and `>`,
two for `=`), the truncated linearization of the piece together with that relation has no real
solution. Positivity of `g` is the case `g > 0`, certified with the relation `0 ≥ g`.

The truncation set used here is `E_N = {β ∈ ℕⁿ : |β| ≤ N}` with `N ≥ (n + 2)·∑ᵢ deg(f⁺ᵢ ⊕ f⁻ᵢ)`.
Since `N ≥ (n + 2)·∑ᵢ deg ≥ (n + 1)·∑ᵢ deg ≥ ∑ᵢ rᵢ·deg(f⁺ᵢ ⊕ f⁻ᵢ)`, `E_N` contains
`(r₁Q₁ + ⋯ + r_kQ_k) ∩ ℤⁿ`, where `Qᵢ` is the Newton polytope of `f⁺ᵢ ⊕ f⁻ᵢ` and `rᵢ ≤ n + 1` are the
paper's dilation factors, hence a nonempty Canny-Emiris set; Theorem 4.1 allows any finite superset
of such a set. The paper's own truncation is smaller: `(n + 1)·∑ᵢ deg` already suffices, and
`∑ᵢ rᵢ Qᵢ` with the exact `rᵢ` less. This edition uses the weaker `(n + 2)·∑ᵢ deg`, the truncation of
Grigoriev and Podolskii's tropical dual Nullstellensatz (cited in the paper's Remark 3.9), and so
claims the equivalence for fewer `N` than Theorem 4.1 gives.

Earlier work:
- MathOverflow 181578 has one answer (Grigoriev, #193906, 2015-01-14) pointing to his tropical
  dual Nullstellensatz; Grigoriev and Podolskii, "Tropical effective primary and dual Nullstellensätze",
  Discrete Comput. Geom. 59 (2018) 507-552, proved it in general.
- The parent `mo-181578` (`@Volkopat`, landed 2026-12-06, commit `45e853fef5`) was invalidated
  by review issue #235025 (`@CydeWeys`, 2026-12-09, confirmed by `@jswiergo` and
  `@Cameron-Lyons`, closed 2026-12-29), which named arXiv:2312.05859 and asked for genuine
  certificates.
- Two earlier filings for the same parent: `@Volkopat`'s open PR #162920 (2026-11-30) adds the
  parent statement `statements/mo-181578.lean` and says a proof was checked locally; `@bigdegenenergy`'s
  closed PR #216069 (2026-12-06) holds a 119-line proof of that parent statement. The parent says
  that a tropical semialgebraic set is a finite union of integer polyhedra and that `f > 0` holds on
  it iff each polyhedron together with `f ≤ 0` is empty; its certificates live on a decomposition
  chosen inside the proof, not on the input polynomials, and neither filing has the Macaulay
  linearization or the truncation bound stated here.
- The theorem below is Theorem 4.1 of arXiv:2312.05859 (with Remark 4.2 for the inclusion
  form); only the Lean proof is new.
-/

namespace OMA.S_mo_181578_c2

/-- A max-plus tropical monomial `c + ∑ j, a j * x j`. -/
abbrev TropMon (n : ℕ) := ℝ × (Fin n → ℕ)

/-- A max-plus tropical polynomial as a finite set of monomials (empty set = `-∞`). -/
abbrev TropPoly (n : ℕ) := Finset (TropMon n)

/-- Evaluation of a monomial at `x : Fin n → ℝ`. -/
noncomputable def monEval {n : ℕ} (m : TropMon n) (x : Fin n → ℝ) : ℝ :=
  m.1 + ∑ j, (m.2 j : ℝ) * x j

/-- Max-plus evaluation of a tropical polynomial. -/
noncomputable def tropEval {n : ℕ} (f : TropPoly n) (x : Fin n → ℝ) : WithBot ℝ :=
  f.sup fun m => (monEval m x : WithBot ℝ)

/-- The three relations `≥`, `=`, `>` of a two-sided system. -/
inductive Rel where
  | ge | eq | gt

/-- `Rel.holds r a b` means `a r b`. -/
def Rel.holds : Rel → WithBot ℝ → WithBot ℝ → Prop
  | .ge, a, b => b ≤ a
  | .eq, a, b => a = b
  | .gt, a, b => b < a

/-- A two-sided tropical system: relations `f⁺ ⊲ f⁻`. -/
abbrev TropSystem (n : ℕ) := List (TropPoly n × TropPoly n × Rel)

/-- The system has a solution in `ℝⁿ`. -/
def Solvable {n : ℕ} (S : TropSystem n) : Prop :=
  ∃ x : Fin n → ℝ, ∀ r ∈ S, r.2.2.holds (tropEval r.1 x) (tropEval r.2.1 x)

/-- Total degree of a tropical polynomial (`0` for the empty one). -/
def deg {n : ℕ} (f : TropPoly n) : ℕ :=
  f.sup fun m => ∑ j, m.2 j

/-- The degree budget `(n + 2) · ∑ᵢ deg (f⁺ᵢ ⊕ f⁻ᵢ)` of a system (the paper allows `n + 1`). -/
noncomputable def budget {n : ℕ} (S : TropSystem n) : ℕ :=
  (n + 2) * (S.map fun r => deg (r.1 ∪ r.2.1)).sum

/-- Membership of an integer vector in the truncation set `{β ∈ ℕⁿ : |β| ≤ N}`. -/
def InTrunc {n : ℕ} (N : ℕ) (v : Fin n → ℤ) : Prop :=
  (∀ j, 0 ≤ v j) ∧ ∑ j, v j ≤ (N : ℤ)

/-- The shift `α + a` of an exponent vector `a` by `α ∈ ℤⁿ`. -/
def shift {n : ℕ} (α : Fin n → ℤ) (a : Fin n → ℕ) : Fin n → ℤ :=
  fun j => α j + (a j : ℤ)

/-- Row `(f, α)` of the tropical Macaulay matrix applied to `y`:
`max_{m ∈ f} (m.1 + y (α + m.2))`, the linearization of `X^α ⊙ f`. -/
noncomputable def linEval {n : ℕ} (f : TropPoly n) (α : Fin n → ℤ) (y : (Fin n → ℤ) → ℝ) :
    WithBot ℝ :=
  f.sup fun m => ((m.1 + y (shift α m.2) : ℝ) : WithBot ℝ)

/-- The linearization of `S` truncated at degree `N` has a real solution: there is `y` with
`M⁺ ⊙ y ⊲ M⁻ ⊙ y` on every row `(i, α)` whose support `α + supp (f⁺ᵢ ⊕ f⁻ᵢ)` lies in the
truncation set (only the values of `y` on that set enter). -/
def LinSolvable {n : ℕ} (S : TropSystem n) (N : ℕ) : Prop :=
  ∃ y : (Fin n → ℤ) → ℝ, ∀ r ∈ S, ∀ α : Fin n → ℤ,
    (∀ m ∈ r.1 ∪ r.2.1, InTrunc N (shift α m.2)) →
      r.2.2.holds (linEval r.1 α y) (linEval r.2.1 α y)

/-- A tropical semialgebraic set as a finite union of basic sets, each a two-sided system. -/
abbrev TropSemialg (n : ℕ) := List (TropSystem n)

/-- The subset of `ℝⁿ` it defines. -/
def semialgSet {n : ℕ} (s : TropSemialg n) : Set (Fin n → ℝ) :=
  {x | ∃ S ∈ s, ∀ r ∈ S, r.2.2.holds (tropEval r.1 x) (tropEval r.2.1 x)}

/-- The relations whose disjunction is the negation of `h⁺ ⊲ h⁻`: `h⁺ < h⁻` for `≥`, `h⁺ ≤ h⁻`
for `>`, and `h⁺ > h⁻` or `h⁺ < h⁻` for `=`. -/
def negations {n : ℕ} : Rel → TropPoly n → TropPoly n → List (TropPoly n × TropPoly n × Rel)
  | .ge, hp, hm => [(hm, hp, Rel.gt)]
  | .gt, hp, hm => [(hm, hp, Rel.ge)]
  | .eq, hp, hm => [(hp, hm, Rel.gt), (hm, hp, Rel.gt)]

/-- Akian-Béreau-Gaubert's tropical Positivstellensatz (arXiv:2312.05859, Thm 4.1, Rem. 4.2),
with the truncation `(n + 2)·∑ᵢ deg` (the paper allows `(n + 1)·∑ᵢ deg`):
(1) a two-sided system is solvable iff its truncated linearization is, for every truncation
degree `N ≥ (n + 2)·∑ᵢ deg (f⁺ᵢ ⊕ f⁻ᵢ)`;
(2) a tropical polynomial relation `h⁺ ⊲ h⁻` (`⊲` one of `≥`, `=`, `>`) holds on a tropical
semialgebraic set iff for every basic piece `S` and every negated relation `r` of `h⁺ ⊲ h⁻`, the
linearization of `S` together with `r` has no solution at every such degree. Positivity of `g`
is the case `h⁺ = g`, `h⁻ = 0`, `⊲ = >`. -/
theorem main :
    (∀ {n : ℕ} (S : TropSystem n) (N : ℕ), budget S ≤ N →
      (Solvable S ↔ LinSolvable S N)) ∧
    (∀ {n : ℕ} (s : TropSemialg n) (hp hm : TropPoly n) (ρ : Rel),
      (∀ x ∈ semialgSet s, ρ.holds (tropEval hp x) (tropEval hm x)) ↔
        ∀ S ∈ s, ∀ r ∈ negations ρ hp hm, ∀ N : ℕ, budget (S ++ [r]) ≤ N →
          ¬ LinSolvable (S ++ [r]) N) := by
  sorry

end OMA.S_mo_181578_c2
