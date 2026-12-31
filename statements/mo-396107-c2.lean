-- corrects: mo-396107
import Mathlib

/-!
# A Gaussian coefficient identity from Delsarte's work on `t`-designs

Source: https://mathoverflow.net/questions/396107
Credit: @Genbox (parent statement mo-396107).

The question asks to prove, for the Gaussian (`q`-binomial) coefficients `[n, k]_q`,
`sum_{j=0}^{r} [r, j]_q M(j,r) pi(j,r,s) = [m-r, m-s]_q [v-s-r, v-m-r]_q q^{r(m-s)}`
where `M(j,r) = (-1)^{r-j} q^{C(r-j,2)}` and
`pi(j,r,s) = sum_{i=0}^{j} [j, i]_q [m-j, s-i]_q q^{(j-i)(s-i)} [v-r-s+i, v-m]_q`,
with `v >= m >= s` and `q` a prime power.

The parent statement mo-396107 checked only the finite range `q in {2, 3, 4}`,
`s <= m <= v <= 6`, `r <= m`, `r + m <= v`. This corrected edition removes the finite
bounds and states the identity for all natural numbers `q, v, m, s, r` with `s <= m`,
`r <= m`, and `r + m <= v` (which in particular covers all prime powers `q` and avoids
the degenerate `r + m > v` range noted in the source comment), using the parent
definitions `qbN`, `qb`, `Mob`, `pi'`, and `Ident` verbatim.
-/

namespace OMA.S_mo_396107_c2

/-- Gaussian binomial coefficient `[n, k]_q` on naturals via the `q`-Pascal recursion. -/
def qbN (q : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => qbN q n k + q ^ (k + 1) * qbN q n (k + 1)

/-- Gaussian binomial on integers: `0` unless `n, k >= 0` (and `0` when `k > n`). -/
def qb (q : ℕ) (n k : ℤ) : ℤ :=
  if 0 ≤ n ∧ 0 ≤ k then (qbN q n.toNat k.toNat : ℤ) else 0

/-- `M(j, r) = (-1)^(r-j) q^(C(r-j, 2))`. -/
def Mob (q r j : ℕ) : ℤ := (-1) ^ (r - j) * (q : ℤ) ^ ((r - j) * (r - j - 1) / 2)

/-- `pi(j, r, s)`. -/
def pi' (q v m r s j : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (j + 1),
    qb q j i * qb q ((m : ℤ) - j) ((s : ℤ) - i) * (q : ℤ) ^ ((j - i) * (s - i)) *
      qb q ((v : ℤ) - r - s + i) ((v : ℤ) - m)

/-- The identity of the question for given `q, v, m, s, r`. -/
abbrev Ident (q v m s r : ℕ) : Prop :=
  ∑ j ∈ Finset.range (r + 1), qb q r j * Mob q r j * pi' q v m r s j =
    qb q ((m : ℤ) - r) ((m : ℤ) - s) * qb q ((v : ℤ) - s - r) ((v : ℤ) - m - r) *
      (q : ℤ) ^ (r * (m - s))

/-- The general identity for all `q, v, m, s, r` with `s <= m`, `r <= m`, `r + m <= v`. -/
theorem main : ∀ (q v m s r : ℕ), s ≤ m → r ≤ m → r + m ≤ v → Ident q v m s r := by
  sorry

end OMA.S_mo_396107_c2
