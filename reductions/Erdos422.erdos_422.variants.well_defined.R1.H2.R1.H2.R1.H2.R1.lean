import OMAReductions.R_Erdos422_erdos_422_variants_well_defined_R1_H2_R1_H2_R1

-- Reduction Erdos422.erdos_422.variants.well_defined.R1.H2.R1.H2.R1.H2.R1
-- of step Erdos422.erdos_422.variants.well_defined.R1.H2.R1.H2.R1.H2
-- Credit: @granaria

/-
Zero-constant termwise recurrence split of
`OMA.R_Erdos422_erdos_422_variants_well_defined_R1_H2_R1_H2_R1.H2`.

Under `0 < q (n - 1)` and the piecewise recurrence on `q`, positivity propagates
backwards across `[1, n)`: if `q k = 0` for any `1 ≤ k < n`, then the recurrence
forces `q m = 0` for every `k < m < n`, contradicting `0 < q (n - 1)`. Hence
every `k` with `2 < k < n` satisfies the active recurrence branch
  `q k = q (k - q (k - 1)) + q (k - q (k - 2))`.

Let `b = n - q (n - 2)`. Since `q (n - 1) + q (n - 2) < n` and `0 < q (n - 1)`,
we have `2 ≤ b < n`.
- If `b = 2`, then `q 2 - q 1 = 1 - 1 = 0 ≤ q (n - 1 - q (n - 3))` directly.
- If `2 < b`, expanding `q b = q (b - q (b - 1)) + q (b - q (b - 2))` splits the
  target `q b - q (b - 1) ≤ q (n - 1 - q (n - 3))` cleanly into two parameter-free
  termwise inequalities:
    H1: `q (b - q (b - 1)) ≤ q (b - 1)`   (max ratio 0.9065 up to n = 5,000,000)
    H2: `q (b - q (b - 2)) ≤ q (n - 1 - q (n - 3))` (max ratio 0.8836 up to n = 5,000,000)
-/

namespace OMA.R_Erdos422_erdos_422_variants_well_defined_R1_H2_R1_H2_R1_H2_R1

/-- First recurrence summand at `b = n - q (n - 2)` is bounded by `q (b - 1)`. -/
def H1 : Prop :=
  ∀ q : ℕ → ℕ, q 1 = 1 → q 2 = 1 → (∀ n : ℕ, 2 < n → q n =
    if 0 < q (n - 1) ∧ q (n - 1) < n ∧ 0 < q (n - 2) ∧ q (n - 2) < n then
      q (n - q (n - 1)) + q (n - q (n - 2)) else 0) → ∀ n : ℕ, 16 < n →
    (∀ k : ℕ, 0 < k → k < n → q k ≤ k) →
    (0 < q (n - 1) ∧ q (n - 1) < n ∧ 0 < q (n - 2) ∧ q (n - 2) < n) →
    q (n - 1) + q (n - 2) < n →
    let b := n - q (n - 2)
    2 < b → q (b - q (b - 1)) ≤ q (b - 1)

/-- Second recurrence summand at `b = n - q (n - 2)` is bounded by `q (n - 1 - q (n - 3))`. -/
def H2 : Prop :=
  ∀ q : ℕ → ℕ, q 1 = 1 → q 2 = 1 → (∀ n : ℕ, 2 < n → q n =
    if 0 < q (n - 1) ∧ q (n - 1) < n ∧ 0 < q (n - 2) ∧ q (n - 2) < n then
      q (n - q (n - 1)) + q (n - q (n - 2)) else 0) → ∀ n : ℕ, 16 < n →
    (∀ k : ℕ, 0 < k → k < n → q k ≤ k) →
    (0 < q (n - 1) ∧ q (n - 1) < n ∧ 0 < q (n - 2) ∧ q (n - 2) < n) →
    q (n - 1) + q (n - 2) < n →
    let b := n - q (n - 2)
    2 < b → q (b - q (b - 2)) ≤ q (n - 1 - q (n - 3))

theorem main :
    H1 → H2 → OMA.R_Erdos422_erdos_422_variants_well_defined_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 q q1 q2 recq n hn hprior hg hlow
  dsimp only
  set b : ℕ := n - q (n - 2)
  have hb_ge2 : 2 ≤ b := by omega
  have hb_lt : b < n := by omega
  by_cases hb2 : b = 2
  · rw [hb2, q2, show 2 - 1 = 1 by decide, q1]
    exact Nat.zero_le _
  have hb3 : 2 < b := by omega
  have hzero_prop : ∀ k : ℕ, 1 ≤ k → q k = 0 → ∀ d : ℕ, q (k + d) = 0 := by
    intro k hk hqk d
    induction d with
    | zero => simpa using hqk
    | succ d ih =>
      have hgt2 : 2 < k + d + 1 := by
        by_contra hle
        have hkd : k + d = 1 := by omega
        have : q 1 = 0 := by simpa [hkd] using ih
        omega
      rw [show k + (d + 1) = k + d + 1 by omega, recq (k + d + 1) hgt2,
        show k + d + 1 - 1 = k + d by omega, ih]
      simp
  have hpos : ∀ k : ℕ, 0 < k → k < n → 0 < q k := by
    intro k hk hkn
    by_contra hnp
    have hqk : q k = 0 := by omega
    have hnm1 : q (n - 1) = 0 := by
      have h := hzero_prop k (by omega) hqk (n - 1 - k)
      rwa [show k + (n - 1 - k) = n - 1 by omega] at h
    omega
  have hqb_pos : 0 < q b := hpos b (by omega) hb_lt
  have hqb_rec := recq b hb3
  have hqb_eq : q b = q (b - q (b - 1)) + q (b - q (b - 2)) := by
    split at hqb_rec
    · exact hqb_rec
    · omega
  have h1b : q (b - q (b - 1)) ≤ q (b - 1) := h1 q q1 q2 recq n hn hprior hg hlow hb3
  have h2b : q (b - q (b - 2)) ≤ q (n - 1 - q (n - 3)) := h2 q q1 q2 recq n hn hprior hg hlow hb3
  omega

end OMA.R_Erdos422_erdos_422_variants_well_defined_R1_H2_R1_H2_R1_H2_R1
