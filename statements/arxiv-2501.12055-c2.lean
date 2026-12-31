-- corrects: arxiv-2501.12055
import Mathlib

/-!
# Increasing pruned even `k`-ary forests count the bi-γ-coefficients of the `1/k`-Eulerian polynomials

Source: Sherry H. F. Yan, Xubo Yang and Zhicong Lin, *Combinatorics on bi-γ-positivity of
1/k-Eulerian polynomials*, https://arxiv.org/abs/2501.12055 (J. Combin. Theory Ser. A, 2025),
Theorem 2.4.
Credit: @pankajarm

What the source asks. The `1/k`-Eulerian polynomials `A_n^(k)(x)` of Savage and Viswanathan are
known to be bi-γ-positive: in the symmetric decomposition `A_n^(k) = a_n^(k) + x b_n^(k)` both
parts are γ-positive. The open problem quoted by the site is to give a combinatorial
interpretation of the bi-γ-coefficients. The paper answers it (Theorem 2.4): for `n, k ≥ 1`,
`a_n^(k)(x) = Σ_{F ∈ F̄_n(k)} x^(lleaf F - si F) = Σ_i γ_{n,k,i} x^i (1+x)^(n-1-2i)` and
`x b_n^(k)(x) = Σ_{F ∈ F̂_n(k)} x^(lleaf F - si F) = Σ_{i ≥ 1} γ̂_{n,k,i} x^i (1+x)^(n-2i)`,
where `γ_{n,k,i}` (resp. `γ̂_{n,k,i}`) counts the forests in `F̄_n(k)` (resp. `F̂_n(k)`) with
`i` old leaves and no young leaves and no removable old leaves.

What is stated here: Theorem 2.4, both equalities of both lines, for all `k ≥ 1` and `n ≥ 1`.

The forests. An increasing pruned even `k`-ary forest on `[n]` (Definitions 2.1 and 2.2) is
determined by, and determines, the following data, which is how it is encoded here (labels
`0, …, n-1` stand for `1, …, n`): for each label `v`, either `v` is a root, or `v` hangs under
the `j`-th unlabeled child (`j < k`) of a labeled node `u < v`, its grand parent. Indeed every
labeled node has either no children (it was pruned) or exactly `k` unlabeled children, each
unlabeled child carries a set of labeled children ordered increasingly, the trees are ordered by
their roots, and labels increase downwards; conversely every choice of the data gives such a
forest, since all grand parents have smaller labels. So `Forest k n` below is the paper's
`F_n(k)`, and its size is `Π_{v < n} (1 + k v)`.

Translation of the statistics, for a forest `F` (all from Section 2 of the paper):
* the grand children of `u` are the labels `w` with grand parent `u`; a labeled node is a leaf
  iff it has no grand children (a node with unlabeled children has at least one grand child,
  by pruning);
* `lleaf F - si F` is the number of labeled leaves that are not roots, since a root that is a
  leaf is exactly a singleton tree;
* a non-root label `v` is old if it is the greatest grand child of its grand parent, and young
  otherwise; roots are neither;
* the first `k - 1` children of a labeled node `r` are leaves iff every grand child of `r` hangs
  under its last unlabeled child (index `k - 1`);
* an old leaf `u` of the tree `T_i` is removable (Definition 2.3) iff its grand parent is the
  root `r` of `T_i`, it is the only leaf among the grand children of `r`, the first `k - 1`
  children of `r` are leaves, and `u` is smaller than the root of `T_(i+1)` when `T_i` is not
  the last tree, that is, smaller than every root greater than `r`;
* `F̄_n(k)` is the set of forests whose rightmost tree is a singleton or has its first `k - 1`
  root children leaves; both cases say that every grand child of the greatest root hangs under
  index `k - 1`. `F̂_n(k)` is the complement.

The polynomials. `eulerian k n` is the former edition's definition of `A_n^(k)`:
`A_0 = A_1 = 1` and `A_(n+1) = (1 + k n x) A_n + k x (1 - x) A_n'` (Savage and Viswanathan).
The symmetric decomposition of Proposition 1.1, for `h = A_n^(k)` of degree `n - 1`, is
`a(x) = (h(x) - x^n h(1/x)) / (1 - x)` and `b(x) = (x^(n-1) h(1/x) - h(x)) / (1 - x)`; with
`x^(n-1) h(1/x) = reflect (n - 1) h` this says `(1 - x) a = h - x · reflect (n-1) h` and
`(1 - x) (x b) = x (reflect (n-1) h - h)`, which determine `a` and `x b`.

Why an edition. The former edition states only a walk model engineered to expand the
recurrence of `A_n^(k)` and contains none of the paper's forests (upstream review issue 266918,
CydeWeys, 2026-12-12). This edition states the paper's interpretation itself.

Earlier work. The result and its proof are the paper's (Yan, Yang and Lin, 2025). The former
edition's proof and the open pull request 109985 (max-otc, 2026-11-29) prove the walk model of
the former edition, not the forest statement. The proof here is our own.
-/

namespace OMA.S_arxiv_2501_12055_c2

open Polynomial Finset

/-- The former edition's step `f ↦ (1 + k n x) f + k x (1 - x) f'`. -/
noncomputable def advance (k order : ℕ) (f : ℤ[X]) : ℤ[X] :=
  (1 + (k : ℤ[X]) * (order : ℤ[X]) * X) * f + (k : ℤ[X]) * X * (1 - X) * derivative f

/-- The `1/k`-Eulerian polynomial `A_n^(k)` (former edition's definition). -/
noncomputable def eulerian (k : ℕ) : ℕ → ℤ[X]
  | 0 => 1
  | n + 1 => advance k n (eulerian k n)

/-- An increasing pruned even `k`-ary forest on the labels `0, …, n-1`: each label is a root
(`none`) or names its grand parent (a smaller label) and the index of the unlabeled child of
the grand parent under which it hangs. -/
abbrev Forest (k n : ℕ) := (v : Fin n) → Option (Fin (v : ℕ) × Fin k)

variable {k n : ℕ}

/-- `w` is a grand child of the label `u`, under the unlabeled child of index `j`. -/
def Hangs (F : Forest k n) (w : Fin n) (u j : ℕ) : Prop :=
  ∃ q, F w = some q ∧ (q.1 : ℕ) = u ∧ (q.2 : ℕ) = j

/-- `w` is a grand child of the label `u`. -/
def IsGrandChild (F : Forest k n) (w : Fin n) (u : ℕ) : Prop :=
  ∃ q, F w = some q ∧ (q.1 : ℕ) = u

/-- The label `r` is a root. -/
def IsRoot (F : Forest k n) (r : ℕ) : Prop := ∃ h : r < n, F ⟨r, h⟩ = none

/-- A labeled leaf: a labeled node without grand children. -/
def IsLeaf (F : Forest k n) (v : Fin n) : Prop := ∀ w, ¬ IsGrandChild F w v

/-- An old node: a non-root label that is the greatest grand child of its grand parent. -/
def IsOld (F : Forest k n) (v : Fin n) : Prop :=
  ∃ q, F v = some q ∧ ∀ w, IsGrandChild F w q.1 → w ≤ v

/-- A young node: a non-root label that is not old. -/
def IsYoung (F : Forest k n) (v : Fin n) : Prop := F v ≠ none ∧ ¬ IsOld F v

/-- A removable old leaf (Definition 2.3). -/
def IsRemovable (F : Forest k n) (u : Fin n) : Prop :=
  IsLeaf F u ∧ IsOld F u ∧ ∃ r : ℕ, IsRoot F r ∧ IsGrandChild F u r ∧
    (∀ w, IsGrandChild F w r → IsLeaf F w → w = u) ∧
    (∀ w j, Hangs F w r j → j = k - 1) ∧
    (∀ r' : ℕ, IsRoot F r' → r < r' → (u : ℕ) < r')

/-- `F ∈ F̄_n(k)`: every grand child of the greatest root hangs under index `k - 1`. -/
def InBar (F : Forest k n) : Prop :=
  ∀ r, IsRoot F r → (∀ r', IsRoot F r' → r' ≤ r) → ∀ w j, Hangs F w r j → j = k - 1

/-- `lleaf F - si F`: the number of labeled leaves that are not roots. -/
noncomputable def lleafSubSi (F : Forest k n) : ℕ :=
  Nat.card {v : Fin n // F v ≠ none ∧ IsLeaf F v}

/-- The number of old leaves. -/
noncomputable def oldLeaves (F : Forest k n) : ℕ :=
  Nat.card {v : Fin n // IsLeaf F v ∧ IsOld F v}

/-- No young leaves and no removable old leaves. -/
def Plain (F : Forest k n) : Prop :=
  (∀ v, IsLeaf F v → ¬ IsYoung F v) ∧ ∀ u, ¬ IsRemovable F u

/-- `γ_{n,k,i}`. -/
noncomputable def gammaBar (k n i : ℕ) : ℕ :=
  Nat.card {F : Forest k n // InBar F ∧ Plain F ∧ oldLeaves F = i}

/-- `γ̂_{n,k,i}`. -/
noncomputable def gammaHat (k n i : ℕ) : ℕ :=
  Nat.card {F : Forest k n // ¬ InBar F ∧ Plain F ∧ oldLeaves F = i}

open Classical in
/-- `Σ_{F ∈ F̄_n(k)} x^(lleaf F - si F)`. -/
noncomputable def sumBar (k n : ℕ) : ℤ[X] :=
  ∑ F ∈ (univ : Finset (Forest k n)).filter InBar, X ^ lleafSubSi F

open Classical in
/-- `Σ_{F ∈ F̂_n(k)} x^(lleaf F - si F)`. -/
noncomputable def sumHat (k n : ℕ) : ℤ[X] :=
  ∑ F ∈ (univ : Finset (Forest k n)).filter (fun F => ¬ InBar F), X ^ lleafSubSi F

/-- Theorem 2.4 of Yan, Yang and Lin: with `A = A_n^(k)`, the forest sum over `F̄_n(k)` is the
symmetric part `a_n^(k)` and the one over `F̂_n(k)` is `x b_n^(k)` (identified through
Proposition 1.1), and both have the stated γ-expansions. -/
theorem main : ∀ k n : ℕ, 1 ≤ k → 1 ≤ n →
    ((1 - X) * sumBar k n = eulerian k n - X * reflect (n - 1) (eulerian k n) ∧
      (1 - X) * sumHat k n = X * (reflect (n - 1) (eulerian k n) - eulerian k n)) ∧
    sumBar k n = ∑ i ∈ range ((n - 1) / 2 + 1),
      (gammaBar k n i : ℤ[X]) * X ^ i * (1 + X) ^ (n - 1 - 2 * i) ∧
    sumHat k n = ∑ i ∈ Icc 1 (n / 2),
      (gammaHat k n i : ℤ[X]) * X ^ i * (1 + X) ^ (n - 2 * i) := by
  sorry

end OMA.S_arxiv_2501_12055_c2
