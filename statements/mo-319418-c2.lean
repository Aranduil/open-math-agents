-- corrects: mo-319418
import Mathlib

/-!
# Linear upper and lower bounds for the no-three-in-line, no-four-on-a-circle grid problem

Source: https://mathoverflow.net/questions/319418 (Joseph O'Rourke, 2018-12-24).
Credit: @pankajarm

For `n : ℕ`, let `g₄(n)` be the maximum size of a subset `S ⊆ {1, ..., n}²` such that no three
distinct points of `S` are collinear and no four distinct points of `S` lie on a common Euclidean
circle. The question asks for proved lower and upper bounds on `g₄(n)` (for all `n` or as
`n → ∞`, ideally of matching order).

This edition states matching-order `Θ(n)` upper and lower bounds for all `n`, together with the
stronger prime-grid bounds from Thiele's (1995) modular parabola and a degree-2 rational curve over
`𝔽_p` (`p ≡ 1 mod 4`):

1. **Universal linear upper bound**: `g₄(n) ≤ 2 * n` for every `n : ℕ` (at most two points per
   horizontal line).
2. **Universal linear lower bound**: `n ≤ 8 * g₄(n)` for every `n : ℕ` (matching the `Θ(n)`
   order for all `n`, obtained from Thiele's 1995 prime bound via Bertrand's postulate).
3. **Thiele's (1995) prime-grid lower bound**: `p ≤ 4 * g₄(p)` for every prime `p` (via the
   modular parabola `{(t + 1, (t² mod p) + 1) : 0 ≤ t < (p + 9) / 4}` for `p ≥ 5`).
4. **Full-density prime-grid lower bound for `p ≡ 1 (mod 4)`**: `p ≤ g₄(p)` for every prime
   `p ≡ 1 (mod 4)` (via the `𝔽_p`-rational curve `t ↦ ((t + t²)/2, (t - t²)/(2α))` with
   `α² = -1` in `𝔽_p`, whose collinearity and cocircularity determinants reduce to `3 × 3` and
   `4 × 4` Vandermonde determinants modulo `p`).

Earlier work:
- MathOverflow 319418 (Joseph O'Rourke, 2018-12-24; comments by Boris Bukh, Aaron Meyerowitz,
  Joseph O'Rourke, and Manfred Weis; answer #319526 by Manfred Weis, 2018-12-26).
- Torsten Thiele (1995), The no-four-on-circle problem, J. Combin. Theory Ser. A 71 (1995),
  332-334 (and Dissertation, Freie Universitaet Berlin, 1995), proved the `n/4` lower bound for
  no four concyclic or collinear grid points via a modular parabola construction.
- Zichao Dong and Zijian Xu, Large grid subsets without many cospherical points, arXiv:2506.18113
  (June 2025), prove for every dimension d ≥ 2 that the largest subset of `{1, ..., n}^d` with no
  d + 1 points on a hyperplane and no d + 2 on a sphere has at least `n/(d+1) - o(n)` points; for
  d = 2 this is `g₄(n) ≥ n/3 - o(n)` for this very function. (Their `n - o(n)` bound is for the
  weaker condition of no four on a line or circle.) This is already proved in Lean: Google
  DeepMind's formal-papers-2025 repository, folder arxiv/2506.18113 (github.com/google-deepmind/
  formal-papers-2025, there by 2026-12-14), theorem `exists_isLittleO_div_sub_le_exPlaneSphere`
  with d = 2. That bound is asymptotically stronger than parts 2 and 3, so they are not claimed as
  new. What is new in Lean here is part 4, `p ≤ g₄(p)` for every prime `p ≡ 1 (mod 4)`, together
  with the explicit constants of parts 1 to 3 for every `n`.
- Upstream parent `mo-319418` (`statements/mo-319418.lean` & `proofs/mo-319418.lean`, merged PR
  #182203 `@mjkang-estrella`, created 2026-12-02, merged 2026-12-05, PR head `7800013f32`, merge
  commit `4469f7e95a`, live `main` proof blob `00b6a605d4`) stated and proved only the single
  finite case `g₄(6) ≥ 10`.
- Review issue #195548 (opened by `@CydeWeys`, 2026-12-05; confirmed by `@jswiergo`, 2026-12-05,
  and `@vmancier`, 2026-12-25; also maintainer-flagged in `content/open_review.json`) flagged this
  omission of general bounds on `g₄(n)`. No Lean proof of a corrected statement was posted.
-/
namespace OMA.S_mo_319418_c2

/-- A point `p` lies in the `n × n` integer grid `{1, ..., n}²`. -/
def InGrid (n : ℕ) (p : ℤ × ℤ) : Prop :=
  1 ≤ p.1 ∧ p.1 ≤ n ∧ 1 ≤ p.2 ∧ p.2 ≤ n

/-- Three integer points `p, q, r` lie on a common Euclidean line. -/
def Collinear3 (p q r : ℤ × ℤ) : Prop :=
  (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1)

/-- Four integer points `a, b, c, d` lie on a common Euclidean circle in `ℝ²`. -/
def Cocircular4 (a b c d : ℤ × ℤ) : Prop :=
  ∃ (cx cy r2 : ℝ),
    ((a.1 : ℝ) - cx) ^ 2 + ((a.2 : ℝ) - cy) ^ 2 = r2 ∧
    ((b.1 : ℝ) - cx) ^ 2 + ((b.2 : ℝ) - cy) ^ 2 = r2 ∧
    ((c.1 : ℝ) - cx) ^ 2 + ((c.2 : ℝ) - cy) ^ 2 = r2 ∧
    ((d.1 : ℝ) - cx) ^ 2 + ((d.2 : ℝ) - cy) ^ 2 = r2

/-- A finite grid subset `S ⊆ {1, ..., n}²` with no three points collinear and no four points
cocircular. -/
def IsValid (n : ℕ) (S : Finset (ℤ × ℤ)) : Prop :=
  (∀ p ∈ S, InGrid n p) ∧
  (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → ¬ Collinear3 p q r) ∧
  (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → ¬ Cocircular4 a b c d)

/-- `g₄(n)`: the maximum cardinality of a valid subset of `{1, ..., n}²`. -/
noncomputable def g4 (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset (ℤ × ℤ), IsValid n S ∧ S.card = k}

theorem main :
    (∀ n : ℕ, g4 n ≤ 2 * n) ∧
    (∀ n : ℕ, n ≤ 8 * g4 n) ∧
    (∀ p : ℕ, Nat.Prime p → p ≤ 4 * g4 p) ∧
    (∀ p : ℕ, Nat.Prime p → p % 4 = 1 → p ≤ g4 p) := by
  sorry

end OMA.S_mo_319418_c2
