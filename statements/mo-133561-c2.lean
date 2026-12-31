-- corrects: mo-133561
import Mathlib

/-!
# Pairwise spectral recovery says nothing about the global eigenvector

Source: https://mathoverflow.net/questions/133561 (Jeff, asked 2013-06-12).
Credit: @pankajarm

## The question

The question, word for word from MathOverflow (the site has no rewrite of it):

> Let $G$ be a weighted graph with vertices $V$. Let $W$ be its real-valued, non-negative,
> $|V|\times|V|$ adjacency/affinity matrix. Let $L = \mathrm{diag}(W\mathbf1)-W$ be the
> (unnormalized) graph Laplacian.
>
> Let $P$ be a partition of $V$. $|P|$ is the number of parts in $P$. For convenience, $P$ may be
> expressed as a binary $|V|\times|P|$ matrix $Y$, with 1s indicating membership. ($P$ and $Y$
> aren't directly observed; our goal is to approximate them.)
>
> Let $G_{[ij]}$ be the subgraph of $G$ containing just the vertices contained in two parts of $P$
> --- $P_i$ and $P_j$ --- and just the edges between those vertices. Let $W_{[ij]}$ be the
> submatrix of $W$ that is the affinity matrix of $G_{[ij]}$. Let $L_{[ij]}$ be the graph Laplacian
> of $G_{[ij]}$. Let $Y_{[ij]}$ be the submatrix composed of the $i^\text{th}$ and $j^\text{th}$
> columns of $Y$.
>
> Let $z_{[ij]} = \arg \min_x x^T L_{[ij]}x$, where $x$ is a vector with $x \perp \mathbf 1$ and
> $x^Tx = 1$. The minimizer $z_{[ij]}$ is then the eigenvector of $L_{[ij]}$ corresponding to the
> smallest positive eigenvalue of $L_{[ij]}$. Suppose for all $i,j$, $z_{[ij]}$ is "good" at
> recovering parts $P_i$ and $P_j$, in the following sense:
> $\|z_{[ij]}-Y_{[ij]}c_{[ij]}\|^2_2 \le \epsilon_{ij}$, where
> $c_{[ij]}=(Y_{[ij]}^TY_{[ij]})^{-1}Y_{[ij]}^Tz_{[ij]}$ (i.e. each entry in the vector $c_{[ij]}$
> is the mean of the elements of $z_{[ij]}$ corresponding to the vertices contained in a
> particular part of $P$).
>
> How good then is $z = \arg \min_x x^T Lx=\arg \min_x \sum_{ij} W_{ij}(x_i - x_j)^2$ at
> recovering the parts of $P$? For instance, for $c =(Y^TY)^{-1}Y^Tz$, is there a non-trivial
> upper bound on $\|z - Yc\|^2_2$ in terms of the $\epsilon_{ij}$?

## What is stated

No. For every number of parts `m ≥ 3` there is a graph on `m` parts of two vertices each
(vertices `(i, s)`, `i : Fin m`, `s : Bool`; weight 5 between `(i, false)` and `(i, true)`,
weight 4 between `(i, s)` and `(j, s)` for `i ≠ j`, no other edges) such that
* for every pair of parts `i ≠ j`, the minimizer `z_[ij]` of `xᵀ L_[ij] x` over `x ⊥ 1`,
  `xᵀx = 1` is unique up to sign, with minimum 8, and it is constant on each part, so every
  `ε_ij` can be taken to be 0;
* the global minimizer `z` is unique up to sign, with minimum 10, and `‖z - Yc‖² = 1`;
* `‖x - Yc(x)‖² ≤ 1` for every unit `x ⊥ 1`, so 1 is the largest possible value.

So any upper bound valid for all graphs takes a value of at least 1 when all `ε_ij` are 0, which is
already the trivial bound. Here `Yc` is written out as the vector of part means, as the question
says, and `G_[ij]` is read as the induced subgraph on `P_i ∪ P_j` (the question takes the
principal submatrix of `W`), relabelled as two parts `Fin 2`.

## Credit and earlier work

* The MathOverflow page has no answer (read 2026-12-31). Its two comments are a question on a
  term ("What is an entity?") and the asker's reply that the question was revised to drop it.
* The parent statement `mo-133561` claims that no recovery map from the Laplacian can guarantee a
  small error count. The site's community review file flags it (27 December 2026): "Community
  review (issue 208133): ... V, k, m range over all values including V = Fin 0, k = m = 0, ...
  the proof just instantiates `Fin 0`. The "no Laplacian-only method" claim is thus a
  degenerate-case artifact, and it also differs from the
  question (bound on ‖z−Yc‖ for the global eigenvector)."
* Related: chalu72's upstream report, issue 346567 (23 December 2026), uses the 3 by 3 rook graph
  with two partitions sharing one `W`, and leaves the global-eigenvector question open.
* The construction and its proof were found with Codex.

## How it is settled

Write `x(i, s) = a_i ± b_i`. With `m` parts the Laplacian form is
`8m Σ a_i² + 20 Σ b_i² + 8 Σ_{i<j} (b_i - b_j)²`, the constraints are `Σ a_i = 0` and
`2 Σ (a_i² + b_i²) = 1`, and the error is `2 Σ b_i²`. For two parts the form minus 8 is
`4(b_0² + b_1²) + 8(b_0 - b_1)² ≥ 0`, so the minimizers have `b = 0`; for `m ≥ 3` the form minus 10 is
`(8m - 20) Σ a_i² + 8 Σ_{i<j} (b_i - b_j)² ≥ 0`, so the minimizers have `a = 0` and all `b_i` equal,
`b_i = ±1/√(2m)`, with error 1.
-/

namespace OMA.S_mo_133561_c2

open scoped BigOperators

/-- Vertex `(i, s)`: side `s` of part `i`. Every part has two vertices. -/
abbrev V (m : ℕ) := Fin m × Bool

/-- Weight 5 inside a part, 4 between equal sides of different parts, 0 otherwise. -/
def weights (m : ℕ) (u v : V m) : ℝ :=
  if u.1 = v.1 then (if u.2 = v.2 then 0 else 5)
  else if u.2 = v.2 then 4 else 0

/-- The unnormalized Laplacian `L = diag(W 1) - W`. -/
noncomputable def lap {U : Type} [Fintype U] [DecidableEq U] (W : U → U → ℝ) (u v : U) : ℝ :=
  (if u = v then ∑ w, W u w else 0) - W u v

/-- The quadratic form `xᵀ L x`. -/
noncomputable def quad {U : Type} [Fintype U] [DecidableEq U] (W : U → U → ℝ) (x : U → ℝ) : ℝ :=
  ∑ u, ∑ v, x u * lap W u v * x v

/-- `x ⊥ 1` and `xᵀ x = 1`. -/
def unit {U : Type} [Fintype U] (x : U → ℝ) : Prop :=
  (∑ u, x u) = 0 ∧ (∑ u, x u ^ 2) = 1

/-- `‖x - Y c‖²`, where `Y c` replaces each entry by the mean of `x` over its part. -/
noncomputable def err {m : ℕ} (x : V m → ℝ) : ℝ :=
  ∑ u, (x u - (x (u.1, false) + x (u.1, true)) / 2) ^ 2

/-- `x` minimizes `xᵀ L x` over unit vectors perpendicular to `1`. -/
def IsMin {U : Type} [Fintype U] [DecidableEq U] (W : U → U → ℝ) (x : U → ℝ) : Prop :=
  unit x ∧ ∀ y, unit y → quad W x ≤ quad W y

/-- The minimizer is unique up to sign, the minimum is `val`, and its error is `loss`. -/
def MinWith {m : ℕ} (W : V m → V m → ℝ) (val loss : ℝ) : Prop :=
  ∃ z, IsMin W z ∧ quad W z = val ∧ err z = loss ∧ ∀ y, IsMin W y → y = z ∨ y = -z

/-- The induced subgraph on parts `i` and `j`, with part `i` relabelled `0` and part `j` `1`. -/
def pairW {m : ℕ} (i j : Fin m) (u v : V 2) : ℝ :=
  weights m (if u.1 = 0 then i else j, u.2) (if v.1 = 0 then i else j, v.2)

theorem main : ∀ m : ℕ, 3 ≤ m →
    (∀ u v : V m, 0 ≤ weights m u v ∧ weights m u v = weights m v u) ∧
    (∀ i j : Fin m, i ≠ j → MinWith (pairW i j) 8 0) ∧
    MinWith (weights m) 10 1 ∧
    (∀ x : V m → ℝ, unit x → err x ≤ 1) := by
  sorry

end OMA.S_mo_133561_c2
