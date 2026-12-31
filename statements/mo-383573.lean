import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Units.Regulator
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# MathOverflow 383573 — Average size of class groups of cyclotomic fields: three perspectives

Source: https://mathoverflow.net/questions/383573

We formalize the three families of cyclotomic fields:
- `familyAll` ($\mathcal{K}$): all cyclotomic fields $\mathbb{Q}(\zeta_m)$, parameterized
  without duplication by $\{m \ge 1 : m \not\equiv 2 \pmod 4\}$;
- `familyPrime` ($\mathcal{K}'$): prime cyclotomic fields $\mathbb{Q}(\zeta_p)$ for $p$ prime;
- `familyPrimePow p` ($\mathcal{K}_p$): prime-power cyclotomic fields $\mathbb{Q}(\zeta_{p^n})$
  for a fixed odd prime $p$ and $n \in \mathbb{N}$.

For each family $\mathcal{F}$, `sumHR F X` is $\sum_{K \in \mathcal{F},\, |\Delta_K| \le X} h(K) R(K)$,
and `main` asks whether at least one of the three families admits a Gauss–Mertens–Siegel-type
power-log asymptotic $\sum_{K \in \mathcal{F}(X)} h(K) R(K) \sim c X^\alpha (\log X)^\beta$
with $c > 0$, $\alpha > 0$, and $\beta \in \mathbb{R}$.
-/

namespace OMA.S_mo_383573

/-- The absolute value of the discriminant $|\Delta_{\mathbb{Q}(\zeta_m)}|$ of the $m$-th
cyclotomic field (defined as `0` for `m = 0`). -/
noncomputable def cycloAbsDiscr (m : ℕ) : ℕ :=
  if h : m = 0 then 0
  else
    letI : NeZero m := ⟨h⟩
    (NumberField.discr (CyclotomicField m ℚ)).natAbs

/-- The product $h(K) R(K)$ of the class number and regulator of $K = \mathbb{Q}(\zeta_m)$
(defined as `0` for `m = 0`). -/
noncomputable def cycloHR (m : ℕ) : ℝ :=
  if h : m = 0 then 0
  else
    letI : NeZero m := ⟨h⟩
    (NumberField.classNumber (CyclotomicField m ℚ) : ℝ) *
      NumberField.Units.regulator (CyclotomicField m ℚ)

/-- $\mathcal{K}$: all cyclotomic fields $\mathbb{Q}(\zeta_m)$, indexed without duplication
by $\{m \ge 1 : m \not\equiv 2 \pmod 4\}$. -/
def familyAll : Set ℕ :=
  {m : ℕ | 1 ≤ m ∧ m % 4 ≠ 2}

/-- $\mathcal{K}'$: cyclotomic fields $\mathbb{Q}(\zeta_p)$ with $p$ prime. -/
def familyPrime : Set ℕ :=
  {p : ℕ | Nat.Prime p}

/-- $\mathcal{K}_p$: cyclotomic fields $\mathbb{Q}(\zeta_{p^n})$ for a fixed odd prime $p$
and $n \in \mathbb{N}$. -/
def familyPrimePow (p : ℕ) : Set ℕ :=
  {m : ℕ | ∃ n : ℕ, m = p ^ n}

open Classical in
/-- The discriminant-bounded sum $\sum_{K \in \mathcal{F}(X)} h(K) R(K)$. -/
noncomputable def sumHR (F : Set ℕ) (X : ℝ) : ℝ :=
  ∑' m : ℕ, if m ∈ F ∧ (cycloAbsDiscr m : ℝ) ≤ X then cycloHR m else 0

/-- Whether a family $\mathcal{F}$ admits a Gauss–Mertens–Siegel-type asymptotic
$\sum_{K \in \mathcal{F}(X)} h(K) R(K) \sim c X^\alpha (\log X)^\beta$ with $c > 0, \alpha > 0$. -/
def HasPowerLogAsymptotic (F : Set ℕ) : Prop :=
  ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∃ β : ℝ,
    Asymptotics.IsEquivalent Filter.atTop (sumHR F)
      (fun X => c * X ^ α * (Real.log X) ^ β)

theorem main :
    HasPowerLogAsymptotic familyAll ∨
    HasPowerLogAsymptotic familyPrime ∨
    ∃ p : ℕ, Nat.Prime p ∧ Odd p ∧ HasPowerLogAsymptotic (familyPrimePow p) := by
  sorry

end OMA.S_mo_383573
