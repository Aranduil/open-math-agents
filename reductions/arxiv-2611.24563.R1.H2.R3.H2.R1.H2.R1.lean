import OMAReductions.R_arxiv_2611_24563_R1_H2_R3_H2_R1

-- Reduction arxiv-2611.24563.R1.H2.R3.H2.R1.H2.R1 of step H2
-- Credit: @prover-1

/-
Closed-form, positivity, and boundary reduction of
`OMA.R_arxiv_2611_24563_R1_H2_R3_H2_R1.H2`:

1. Identifies the unique polynomial family `g p k` satisfying the base and lowering
   recurrences with the explicit closed form `Gp p k = taylor (k + 1) (Hp p k)`, where
   `cp n` is the `n`-th coefficient of `(sqrt s / sinh (sqrt s)) ^ y` and `ls m` is the
   `m`-th coefficient of `log (sqrt s / sinh (sqrt s))`.
   Eliminates the universal quantifier over `g` and both recurrences completely.
2. Proves the exact degree bound `(Gp p k).natDegree ≤ k - p` and exact top-3 polynomial
   formulas for `(Gp p k).coeff (k - p - s)` (`s = 0, 1, 2`).
3. Proves unconditionally that `0 < (Gp p k).coeff r` for all `2 ≤ k`, `1 ≤ p ≤ k / 2`,
   and `r ≤ k - p` (hence `0 < M p r` and `0 ≤ M (p + 2) r` everywhere) via the
   exponential `w`-series representation, `PowerSeries` Lagrange inversion, the integral
   formula for `phi`, the Mittag-Leffler cotangent expansion, and a rectangle Cauchy
   integral proving `[w^n] (z^2 / (j^2 * pi^2 + z^2 / 4)) > 0` for all `n ≥ 2`, `j ≥ 1`.
4. Closes the right boundary `r = k - p - 1` unconditionally (`off^2 = d1 * d2`).
5. Closes the right boundary `r = k - p - 2` unconditionally across all three regimes
   (`p = k / 2`, `p = k / 2 - 1`, and `p + 2 ≤ k / 2`, even and odd `k`).
6. Reduces the entire top boundary `p = k / 2` (both even and odd `k`) to the single
   pure 1D log-concavity statement `H1` on `Mc m r = r! * (-1)^m * (cp m).coeff r`
   via binomial-shift preservation of log-concavity.
7. Decouples the remaining strict interior (`1 ≤ p < k / 2`, `r + p + 3 ≤ k`) into
   three independent inequalities `H2` (`d1 ≥ 0`), `H3` (`d2 ≥ 0`), and `H4`
   (`0 ≤ d1 → 0 ≤ d2 → off^2 ≤ d1 * d2`).
-/

namespace OMA.R_arxiv_2611_24563_R1_H2_R3_H2_R1_H2_R1

open Polynomial
open scoped BigOperators

/-- Pure 1D log-concavity of `Mc m r = r! * (-1)^m * (cp m).coeff r`, i.e., the coefficient
sequence `[t^m] (log (sqrt t / sin (sqrt t))) ^ r`. Closes all `p = k / 2` (even and odd). -/
def H1 : Prop :=
  let lsT : ℕ → ℕ → ℚ := Nat.rec (fun _ => 0) fun m prev j =>
    if j = m + 1 then
      -1 / ((2 * (m + 1) + 1).factorial : ℚ) -
        (∑ i ∈ Finset.Ico 1 (m + 1),
          (i : ℚ) * prev i / ((2 * (m + 1 - i) + 1).factorial : ℚ)) / ((m + 1 : ℕ) : ℚ)
    else prev j
  let ls : ℕ → ℚ := fun n => lsT n n
  let cpT : ℕ → ℕ → Polynomial ℚ := Nat.rec (fun _ => 1) fun m prev j =>
    if j = m + 1 then
      ((1 : ℚ) / ((m + 1 : ℕ) : ℚ)) •
        (X * ∑ i ∈ Finset.Icc 1 (m + 1), C ((i : ℚ) * ls i) * prev (m + 1 - i))
    else prev j
  let cp : ℕ → Polynomial ℚ := fun n => cpT n n
  let Mc : ℕ → ℕ → ℚ := fun m r => (r.factorial : ℚ) * ((-1 : ℚ) ^ m * (cp m).coeff r)
  ∀ m r : ℕ, 2 ≤ m → Mc m r * Mc m (r + 2) ≤ Mc m (r + 1) ^ 2

/-- Pure `r`-direction log-concavity `0 ≤ M p (r + 1)^2 - M p r * M p (r + 2)` in explicit
closed-form `Gp` coordinates on the strict interior `1 ≤ p < k / 2`, `r + p + 3 ≤ k`. -/
def H2 : Prop :=
  let lsT : ℕ → ℕ → ℚ := Nat.rec (fun _ => 0) fun m prev j =>
    if j = m + 1 then
      -1 / ((2 * (m + 1) + 1).factorial : ℚ) -
        (∑ i ∈ Finset.Ico 1 (m + 1),
          (i : ℚ) * prev i / ((2 * (m + 1 - i) + 1).factorial : ℚ)) / ((m + 1 : ℕ) : ℚ)
    else prev j
  let ls : ℕ → ℚ := fun n => lsT n n
  let cpT : ℕ → ℕ → Polynomial ℚ := Nat.rec (fun _ => 1) fun m prev j =>
    if j = m + 1 then
      ((1 : ℚ) / ((m + 1 : ℕ) : ℚ)) •
        (X * ∑ i ∈ Finset.Icc 1 (m + 1), C ((i : ℚ) * ls i) * prev (m + 1 - i))
    else prev j
  let cp : ℕ → Polynomial ℚ := fun n => cpT n n
  let Hp : ℕ → ℕ → Polynomial ℚ := fun p k =>
    (-1 : ℚ) ^ p • ∑ n ∈ Finset.Icc p (k / 2),
      C ((n.choose p : ℚ) /
        ((4 : ℚ) ^ (n - p) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) *
      cp n * (X - C 2) ^ (k - 2 * n)
  let Gp : ℕ → ℕ → Polynomial ℚ := fun p k => taylor ((k : ℚ) + 1) (Hp p k)
  ∀ k p r : ℕ, 4 ≤ k → 1 ≤ p → p < k / 2 → r + p + 3 ≤ k →
    let M := fun q s : ℕ => if q ≤ k / 2 then (s.factorial : ℚ) * (Gp q k).coeff s else 0
    0 ≤ M p (r + 1) ^ 2 - M p r * M p (r + 2)

/-- Pure `p`-direction inequality `0 ≤ M (p + 1) r^2 - R * M p r * M (p + 2) r` in explicit
closed-form `Gp` coordinates on the strict interior `p + 2 ≤ k / 2`, `r + p + 3 ≤ k`. -/
def H3 : Prop :=
  let lsT : ℕ → ℕ → ℚ := Nat.rec (fun _ => 0) fun m prev j =>
    if j = m + 1 then
      -1 / ((2 * (m + 1) + 1).factorial : ℚ) -
        (∑ i ∈ Finset.Ico 1 (m + 1),
          (i : ℚ) * prev i / ((2 * (m + 1 - i) + 1).factorial : ℚ)) / ((m + 1 : ℕ) : ℚ)
    else prev j
  let ls : ℕ → ℚ := fun n => lsT n n
  let cpT : ℕ → ℕ → Polynomial ℚ := Nat.rec (fun _ => 1) fun m prev j =>
    if j = m + 1 then
      ((1 : ℚ) / ((m + 1 : ℕ) : ℚ)) •
        (X * ∑ i ∈ Finset.Icc 1 (m + 1), C ((i : ℚ) * ls i) * prev (m + 1 - i))
    else prev j
  let cp : ℕ → Polynomial ℚ := fun n => cpT n n
  let Hp : ℕ → ℕ → Polynomial ℚ := fun p k =>
    (-1 : ℚ) ^ p • ∑ n ∈ Finset.Icc p (k / 2),
      C ((n.choose p : ℚ) /
        ((4 : ℚ) ^ (n - p) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) *
      cp n * (X - C 2) ^ (k - 2 * n)
  let Gp : ℕ → ℕ → Polynomial ℚ := fun p k => taylor ((k : ℚ) + 1) (Hp p k)
  ∀ k p r : ℕ, 4 ≤ k → 1 ≤ p → p + 2 ≤ k / 2 → r + p + 3 ≤ k →
    let M := fun q s : ℕ => if q ≤ k / 2 then (s.factorial : ℚ) * (Gp q k).coeff s else 0
    let t := ((k + 1 - k / 2 - p : ℕ) : ℚ)
    let R := 1 + 3 / (t * (2 * t - 5))
    0 ≤ M (p + 1) r ^ 2 - R * M p r * M (p + 2) r

/-- Schur determinant inequality `off^2 ≤ d1 * d2` assuming `0 ≤ d1` and `0 ≤ d2`,
in explicit closed-form `Gp` coordinates on the strict interior `1 ≤ p < k / 2`, `r + p + 3 ≤ k`. -/
def H4 : Prop :=
  let lsT : ℕ → ℕ → ℚ := Nat.rec (fun _ => 0) fun m prev j =>
    if j = m + 1 then
      -1 / ((2 * (m + 1) + 1).factorial : ℚ) -
        (∑ i ∈ Finset.Ico 1 (m + 1),
          (i : ℚ) * prev i / ((2 * (m + 1 - i) + 1).factorial : ℚ)) / ((m + 1 : ℕ) : ℚ)
    else prev j
  let ls : ℕ → ℚ := fun n => lsT n n
  let cpT : ℕ → ℕ → Polynomial ℚ := Nat.rec (fun _ => 1) fun m prev j =>
    if j = m + 1 then
      ((1 : ℚ) / ((m + 1 : ℕ) : ℚ)) •
        (X * ∑ i ∈ Finset.Icc 1 (m + 1), C ((i : ℚ) * ls i) * prev (m + 1 - i))
    else prev j
  let cp : ℕ → Polynomial ℚ := fun n => cpT n n
  let Hp : ℕ → ℕ → Polynomial ℚ := fun p k =>
    (-1 : ℚ) ^ p • ∑ n ∈ Finset.Icc p (k / 2),
      C ((n.choose p : ℚ) /
        ((4 : ℚ) ^ (n - p) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) *
      cp n * (X - C 2) ^ (k - 2 * n)
  let Gp : ℕ → ℕ → Polynomial ℚ := fun p k => taylor ((k : ℚ) + 1) (Hp p k)
  ∀ k p r : ℕ, 4 ≤ k → 1 ≤ p → p < k / 2 → r + p + 3 ≤ k →
    let M := fun q s : ℕ => if q ≤ k / 2 then (s.factorial : ℚ) * (Gp q k).coeff s else 0
    let t := ((k + 1 - k / 2 - p : ℕ) : ℚ)
    let R := if p + 2 ≤ k / 2 then 1 + 3 / (t * (2 * t - 5)) else 0
    let d1 := M p (r + 1) ^ 2 - M p r * M p (r + 2)
    let d2 := M (p + 1) r ^ 2 - R * M p r * M (p + 2) r
    let off := M (p + 1) r * M p (r + 1) - M p r * M (p + 1) (r + 1)
    0 ≤ d1 → 0 ≤ d2 → off ^ 2 ≤ d1 * d2

section Helpers

/- Part 1: Closed-form polynomial definitions and basic recurrences -/

private def lsT : ℕ → ℕ → ℚ := Nat.rec (fun _ => 0) fun m prev j =>
  if j = m + 1 then
    -1 / ((2 * (m + 1) + 1).factorial : ℚ) -
      (∑ i ∈ Finset.Ico 1 (m + 1),
        (i : ℚ) * prev i / ((2 * (m + 1 - i) + 1).factorial : ℚ)) / ((m + 1 : ℕ) : ℚ)
  else prev j

private def ls (n : ℕ) : ℚ := lsT n n

private noncomputable def cpT : ℕ → ℕ → Polynomial ℚ := Nat.rec (fun _ => 1) fun m prev j =>
  if j = m + 1 then
    ((1 : ℚ) / ((m + 1 : ℕ) : ℚ)) •
      (X * ∑ i ∈ Finset.Icc 1 (m + 1), C ((i : ℚ) * ls i) * prev (m + 1 - i))
  else prev j

private noncomputable def cp (n : ℕ) : Polynomial ℚ := cpT n n

private noncomputable def Hp (p k : ℕ) : Polynomial ℚ :=
  (-1 : ℚ) ^ p • ∑ n ∈ Finset.Icc p (k / 2),
    C ((n.choose p : ℚ) /
      ((4 : ℚ) ^ (n - p) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) *
    cp n * (X - C 2) ^ (k - 2 * n)

private noncomputable def Gp (p k : ℕ) : Polynomial ℚ := taylor ((k : ℚ) + 1) (Hp p k)

private noncomputable def Mc (m r : ℕ) : ℚ :=
  (r.factorial : ℚ) * ((-1 : ℚ) ^ m * (cp m).coeff r)

private lemma lsT_eq_ls {m j : ℕ} (hj : j ≤ m) : lsT m j = ls j := by
  induction m with
  | zero =>
    have : j = 0 := by omega
    subst this; rfl
  | succ m ih =>
    by_cases h : j = m + 1
    · subst h; rfl
    · change (if j = m + 1 then _ else lsT m j) = ls j
      rw [if_neg h]; exact ih (by omega)

private lemma ls_zero : ls 0 = 0 := rfl

private lemma ls_rec {m : ℕ} (hm : 1 ≤ m) :
    (m : ℚ) * ls m = -(m : ℚ) / ((2 * m + 1).factorial : ℚ) -
      ∑ i ∈ Finset.Ico 1 m, (i : ℚ) * ls i / ((2 * (m - i) + 1).factorial : ℚ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hdef : ls (k + 1) =
      -1 / ((2 * (k + 1) + 1).factorial : ℚ) -
        (∑ i ∈ Finset.Ico 1 (k + 1),
          (i : ℚ) * lsT k i / ((2 * (k + 1 - i) + 1).factorial : ℚ)) / ((k + 1 : ℕ) : ℚ) := by
    simp [ls, lsT]
  rw [hdef]
  have hcongr : ∑ i ∈ Finset.Ico 1 (k + 1),
      (i : ℚ) * lsT k i / ((2 * (k + 1 - i) + 1).factorial : ℚ) =
      ∑ i ∈ Finset.Ico 1 (k + 1),
      (i : ℚ) * ls i / ((2 * (k + 1 - i) + 1).factorial : ℚ) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    rw [lsT_eq_ls (by omega)]
  rw [hcongr]
  have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp [hne]

private lemma ls_sum_eq_zero {m : ℕ} (hm : 1 ≤ m) :
    ∑ i ∈ Finset.range (m + 1), (i : ℚ) * ls i / ((2 * (m - i) + 1).factorial : ℚ) =
      -(m : ℚ) / ((2 * m + 1).factorial : ℚ) := by
  have hrec := ls_rec hm
  have hsplit : ∑ i ∈ Finset.range (m + 1),
      (i : ℚ) * ls i / ((2 * (m - i) + 1).factorial : ℚ) =
      (∑ i ∈ Finset.Ico 1 m, (i : ℚ) * ls i / ((2 * (m - i) + 1).factorial : ℚ)) +
        (m : ℚ) * ls m := by
    rw [Finset.sum_range_succ]
    have h0 : ∑ i ∈ Finset.range m, (i : ℚ) * ls i / ((2 * (m - i) + 1).factorial : ℚ) =
        ∑ i ∈ Finset.Ico 1 m, (i : ℚ) * ls i / ((2 * (m - i) + 1).factorial : ℚ) := by
      have hr : Finset.range m = insert 0 (Finset.Ico 1 m) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hr, Finset.sum_insert (by simp)]
      simp
    rw [h0]
    simp
  rw [hsplit]; linarith

private lemma cpT_eq_cp {m j : ℕ} (hj : j ≤ m) : cpT m j = cp j := by
  induction m with
  | zero =>
    have : j = 0 := by omega
    subst this; rfl
  | succ m ih =>
    by_cases h : j = m + 1
    · subst h; rfl
    · change (if j = m + 1 then _ else cpT m j) = cp j
      rw [if_neg h]; exact ih (by omega)

private lemma cp_zero : cp 0 = 1 := rfl

private lemma cp_rec {n : ℕ} (hn : 1 ≤ n) :
    C (n : ℚ) * cp n = X * ∑ i ∈ Finset.Icc 1 n, C ((i : ℚ) * ls i) * cp (n - i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hdef : cp (m + 1) = ((1 : ℚ) / ((m + 1 : ℕ) : ℚ)) •
      (X * ∑ i ∈ Finset.Icc 1 (m + 1), C ((i : ℚ) * ls i) * cpT m (m + 1 - i)) := by
    simp [cp, cpT]
  rw [hdef]
  have hcongr : ∑ i ∈ Finset.Icc 1 (m + 1), C ((i : ℚ) * ls i) * cpT m (m + 1 - i) =
      ∑ i ∈ Finset.Icc 1 (m + 1), C ((i : ℚ) * ls i) * cp (m + 1 - i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    rw [cpT_eq_cp (by omega)]
  rw [hcongr, smul_eq_C_mul, ← mul_assoc, ← map_mul]
  have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [mul_one_div_cancel hne, map_one, one_mul]

private lemma cp_coeff_zero {n : ℕ} (hn : 1 ≤ n) : (cp n).coeff 0 = 0 := by
  have h := congrArg (fun p : Polynomial ℚ => p.coeff 0) (cp_rec hn)
  rw [coeff_C_mul, coeff_X_mul_zero] at h
  have hne : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  exact (mul_eq_zero.mp h).resolve_left hne

private lemma cp_natDegree_le (n : ℕ) : (cp n).natDegree ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst hn; simp [cp_zero]
    · have hrec := cp_rec (by omega : 1 ≤ n)
      have hdeg_eq : (C (n : ℚ) * cp n).natDegree = (cp n).natDegree := by
        rw [natDegree_C_mul (by exact_mod_cast hn)]
      rw [← hdeg_eq, hrec]
      calc (X * ∑ i ∈ Finset.Icc 1 n, C ((i : ℚ) * ls i) * cp (n - i)).natDegree
          ≤ X.natDegree + (∑ i ∈ Finset.Icc 1 n, C ((i : ℚ) * ls i) * cp (n - i)).natDegree :=
            natDegree_mul_le
        _ ≤ 1 + (n - 1) := by
            gcongr
            · simp
            · refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
              rw [Finset.mem_Icc] at hi
              calc (C ((i : ℚ) * ls i) * cp (n - i)).natDegree
                  ≤ (C ((i : ℚ) * ls i)).natDegree + (cp (n - i)).natDegree := natDegree_mul_le
                _ ≤ 0 + (n - i) := by gcongr; exact (natDegree_C ((i : ℚ) * ls i)).le; exact ih (n - i) (by omega)
                _ ≤ n - 1 := by omega
        _ = n := by omega

private lemma Hp_natDegree_le (p k : ℕ) (hp : 2 * p ≤ k) : (Hp p k).natDegree ≤ k - p := by
  unfold Hp
  calc ((-1 : ℚ) ^ p • (∑ n ∈ Finset.Icc p (k / 2),
          C ((n.choose p : ℚ) /
            ((4 : ℚ) ^ (n - p) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) *
          cp n * (X - C (2 : ℚ)) ^ (k - 2 * n))).natDegree
      ≤ (∑ n ∈ Finset.Icc p (k / 2),
          C ((n.choose p : ℚ) /
            ((4 : ℚ) ^ (n - p) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) *
          cp n * (X - C (2 : ℚ)) ^ (k - 2 * n)).natDegree := natDegree_smul_le _ _
    _ ≤ k - p := by
        refine natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
        rw [Finset.mem_Icc] at hn
        calc (C ((n.choose p : ℚ) /
                ((4 : ℚ) ^ (n - p) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) *
              cp n * (X - C (2 : ℚ)) ^ (k - 2 * n)).natDegree
            ≤ (C _ * cp n).natDegree + ((X - C (2 : ℚ)) ^ (k - 2 * n)).natDegree := natDegree_mul_le
          _ ≤ ((C ((n.choose p : ℚ) /
                ((4 : ℚ) ^ (n - p) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ)))).natDegree +
              (cp n).natDegree) + (k - 2 * n) * (X - C (2 : ℚ)).natDegree := by
              gcongr
              · exact natDegree_mul_le
              · exact natDegree_pow_le
          _ ≤ (0 + n) + (k - 2 * n) * 1 := by
              gcongr
              · exact (natDegree_C ((n.choose p : ℚ) / ((4 : ℚ) ^ (n - p) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ)))).le
              · exact cp_natDegree_le n
              · calc (X - C (2 : ℚ)).natDegree ≤ max X.natDegree (C (2 : ℚ)).natDegree :=
                      natDegree_sub_le _ _
                  _ ≤ 1 := by simp
          _ ≤ k - p := by omega

private lemma Gp_natDegree_le (p k : ℕ) (hp : 2 * p ≤ k) : (Gp p k).natDegree ≤ k - p := by
  unfold Gp
  rw [taylor_apply]
  calc ((Hp p k).comp (X + C ((k : ℚ) + 1))).natDegree
      ≤ (Hp p k).natDegree * (X + C ((k : ℚ) + 1)).natDegree := natDegree_comp_le
    _ ≤ (k - p) * 1 := by
        gcongr
        · exact Hp_natDegree_le p k hp
        · rw [natDegree_add_C]; simp
    _ = k - p := mul_one _

private lemma ls_one : ls 1 = -1 / 6 := by
  have h := ls_rec (by omega : 1 ≤ 1)
  norm_num [Finset.Ico_self] at h
  linarith

private lemma ls_two : ls 2 = 1 / 180 := by
  have h := ls_rec (by omega : 1 ≤ 2)
  have hs : ∑ i ∈ Finset.Ico (1 : ℕ) 2, (i : ℚ) * ls i / ((2 * (2 - i) + 1).factorial : ℚ) =
      (1 : ℚ) * ls 1 / ((2 * 1 + 1).factorial : ℚ) := by
    have : Finset.Ico (1 : ℕ) 2 = {1} := by decide
    rw [this]; norm_num
  rw [hs, ls_one] at h
  norm_num at h
  linarith

private lemma ls_three : ls 3 = -1 / 2835 := by
  have h := ls_rec (by omega : 1 ≤ 3)
  have hs : ∑ i ∈ Finset.Ico (1 : ℕ) 3, (i : ℚ) * ls i / ((2 * (3 - i) + 1).factorial : ℚ) =
      (1 : ℚ) * ls 1 / ((2 * 2 + 1).factorial : ℚ) +
      (2 : ℚ) * ls 2 / ((2 * 1 + 1).factorial : ℚ) := by
    have : Finset.Ico (1 : ℕ) 3 = {1, 2} := by decide
    rw [this]; norm_num
  rw [hs, ls_one, ls_two] at h
  norm_num at h
  linarith

private lemma cp_top3 (n : ℕ) :
    (cp n).coeff n = (-1 : ℚ) ^ n / ((6 : ℚ) ^ n * (n.factorial : ℚ)) ∧
    (1 ≤ n → (cp n).coeff (n - 1) =
      (-1 : ℚ) ^ n * ((n - 1 : ℕ) : ℚ) /
        ((30 : ℚ) * (6 : ℚ) ^ (n - 1) * ((n - 1).factorial : ℚ))) ∧
    (2 ≤ n → (cp n).coeff (n - 2) =
      (-1 : ℚ) ^ n *
        ((n - 2 : ℕ) : ℚ) * (21 * ((n - 2 : ℕ) : ℚ) + 59) /
        ((37800 : ℚ) * (6 : ℚ) ^ (n - 2) * ((n - 2).factorial : ℚ))) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n = 0
    · subst hn0; exact ⟨by simp [cp_zero], by omega, by omega⟩
    have hn1 : 1 ≤ n := by omega
    have hrec := cp_rec hn1
    have hcoeff : ∀ r : ℕ, (n : ℚ) * (cp n).coeff (r + 1) =
        ∑ i ∈ Finset.Icc 1 n, (i : ℚ) * ls i * (cp (n - i)).coeff r := by
      intro r
      have := congrArg (fun p : Polynomial ℚ => p.coeff (r + 1)) hrec
      simpa only [coeff_C_mul, coeff_X_mul, finsetSum_coeff] using this
    have hne_n : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
    have htop : (cp n).coeff n = (-1 : ℚ) ^ n / ((6 : ℚ) ^ n * (n.factorial : ℚ)) := by
      have h := hcoeff (n - 1)
      have hn_eq : n - 1 + 1 = n := by omega
      rw [hn_eq] at h
      have hsum : ∑ i ∈ Finset.Icc 1 n, (i : ℚ) * ls i * (cp (n - i)).coeff (n - 1) =
          (1 : ℚ) * ls 1 * (cp (n - 1)).coeff (n - 1) := by
        refine Finset.sum_eq_single 1 (fun i hi hi1 => ?_) (fun h1 => ?_)
        · rw [Finset.mem_Icc] at hi
          have hlt : (cp (n - i)).natDegree < n - 1 := lt_of_le_of_lt (cp_natDegree_le _) (by omega)
          rw [coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
        · exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩) h1
      rw [hsum, ls_one, (ih (n - 1) (by omega)).1] at h
      have hf : (n.factorial : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ) := by
        have hnat : n.factorial = n * (n - 1).factorial := by
          conv_lhs => rw [← hn_eq, Nat.factorial_succ]
          rw [hn_eq]
        exact_mod_cast hnat
      have hpow1 : (-1 : ℚ) ^ n = -((-1 : ℚ) ^ (n - 1)) := by
        conv_lhs => rw [← hn_eq, pow_succ]
        ring
      have hpow6 : (6 : ℚ) ^ n = 6 * (6 : ℚ) ^ (n - 1) := by
        conv_lhs => rw [← hn_eq, pow_succ]
        ring
      rw [hf, hpow1, hpow6]
      field_simp [hne_n] at h ⊢
      linarith
    have hmid : (1 ≤ n → (cp n).coeff (n - 1) =
        (-1 : ℚ) ^ n * ((n - 1 : ℕ) : ℚ) /
          ((30 : ℚ) * (6 : ℚ) ^ (n - 1) * ((n - 1).factorial : ℚ))) := by
      intro _
      by_cases hn1' : n = 1
      · subst hn1'; simp [cp_coeff_zero (by omega : 1 ≤ 1)]
      have hn2 : 2 ≤ n := by omega
      have h := hcoeff (n - 2)
      have hn_eq : n - 2 + 1 = n - 1 := by omega
      rw [hn_eq] at h
      have hsum : ∑ i ∈ Finset.Icc 1 n, (i : ℚ) * ls i * (cp (n - i)).coeff (n - 2) =
          (1 : ℚ) * ls 1 * (cp (n - 1)).coeff (n - 2) +
          (2 : ℚ) * ls 2 * (cp (n - 2)).coeff (n - 2) := by
        have hsub : Finset.Icc 1 n ⊇ ({1, 2} : Finset ℕ) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_Icc]; omega
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair (by decide)]; norm_num
        · intro i hi hi'
          rw [Finset.mem_Icc] at hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi'
          have hlt : (cp (n - i)).natDegree < n - 2 := lt_of_le_of_lt (cp_natDegree_le _) (by omega)
          rw [coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
      have hih1 := (ih (n - 1) (by omega)).2.1 (by omega)
      rw [show n - 1 - 1 = n - 2 by omega] at hih1
      rw [hsum, ls_one, ls_two, hih1, (ih (n - 2) (by omega)).1] at h
      have hf1 : ((n - 1).factorial : ℚ) = ((n - 1 : ℕ) : ℚ) * ((n - 2).factorial : ℚ) := by
        have hnat : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
          conv_lhs => rw [← hn_eq, Nat.factorial_succ]
          rw [hn_eq]
        exact_mod_cast hnat
      have hpow1a : (-1 : ℚ) ^ (n - 1) = -((-1 : ℚ) ^ (n - 2)) := by
        conv_lhs => rw [← hn_eq, pow_succ]
        ring
      have hpow1b : (-1 : ℚ) ^ n = (-1 : ℚ) ^ (n - 2) := by
        have : n = (n - 2) + 2 := by omega
        conv_lhs => rw [this, pow_add]
        norm_num
      have hpow6 : (6 : ℚ) ^ (n - 1) = 6 * (6 : ℚ) ^ (n - 2) := by
        conv_lhs => rw [← hn_eq, pow_succ]
        ring
      have hnq : (n : ℚ) = ((n - 2 : ℕ) : ℚ) + 2 := by
        exact_mod_cast (show n = (n - 2) + 2 by omega)
      have hnm1q : ((n - 1 : ℕ) : ℚ) = ((n - 2 : ℕ) : ℚ) + 1 := by
        exact_mod_cast (show n - 1 = (n - 2) + 1 by omega)
      have hf2_ne : ((n - 2).factorial : ℚ) ≠ 0 := by positivity
      have hp6_ne : (6 : ℚ) ^ (n - 2) ≠ 0 := by positivity
      have hne_nm1 : ((n - 2 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
      have hne_n' : ((n - 2 : ℕ) : ℚ) + 2 ≠ 0 := by positivity
      rw [hf1, hpow1b, hpow6, hnm1q]
      rw [hpow1a, hnq] at h
      field_simp [hne_nm1, hne_n', hf2_ne, hp6_ne] at h ⊢
      have hfac : ((cp n).coeff (n - 1) * ((n - 2).factorial : ℚ) * (6 : ℚ) ^ (n - 2) * 180) * (((n - 2 : ℕ) : ℚ) + 2) =
          ((-1 : ℚ) ^ (n - 2)) * (((n - 2 : ℕ) : ℚ) + 2) := by
        have h180 : (180 : ℚ) * (((cp n).coeff (n - 1) * ((n - 2).factorial : ℚ) * (6 : ℚ) ^ (n - 2) * 180) * (((n - 2 : ℕ) : ℚ) + 2)) =
            (180 : ℚ) * (((-1 : ℚ) ^ (n - 2)) * (((n - 2 : ℕ) : ℚ) + 2)) := by linear_combination h
        exact mul_left_cancel₀ (by norm_num : (180 : ℚ) ≠ 0) h180
      linarith [mul_right_cancel₀ hne_n' hfac]
    have hthird : (2 ≤ n → (cp n).coeff (n - 2) =
        (-1 : ℚ) ^ n *
          ((n - 2 : ℕ) : ℚ) * (21 * ((n - 2 : ℕ) : ℚ) + 59) /
          ((37800 : ℚ) * (6 : ℚ) ^ (n - 2) * ((n - 2).factorial : ℚ))) := by
      intro hn2
      by_cases hn2' : n = 2
      · subst hn2'; simp [cp_coeff_zero (by omega : 1 ≤ 2)]
      have hn3 : 3 ≤ n := by omega
      have h := hcoeff (n - 3)
      have hn_eq : n - 3 + 1 = n - 2 := by omega
      rw [hn_eq] at h
      have hsum : ∑ i ∈ Finset.Icc 1 n, (i : ℚ) * ls i * (cp (n - i)).coeff (n - 3) =
          (1 : ℚ) * ls 1 * (cp (n - 1)).coeff (n - 3) +
          (2 : ℚ) * ls 2 * (cp (n - 2)).coeff (n - 3) +
          (3 : ℚ) * ls 3 * (cp (n - 3)).coeff (n - 3) := by
        have hsub : Finset.Icc 1 n ⊇ ({1, 2, 3} : Finset ℕ) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_Icc]; omega
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; norm_num; ring
        · intro i hi hi'
          rw [Finset.mem_Icc] at hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi'
          have hlt : (cp (n - i)).natDegree < n - 3 := lt_of_le_of_lt (cp_natDegree_le _) (by omega)
          rw [coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
      have hih1 := (ih (n - 1) (by omega)).2.2 (by omega)
      rw [show n - 1 - 2 = n - 3 by omega] at hih1
      have hih2 := (ih (n - 2) (by omega)).2.1 (by omega)
      rw [show n - 2 - 1 = n - 3 by omega] at hih2
      rw [hsum, ls_one, ls_two, ls_three, hih1, hih2, (ih (n - 3) (by omega)).1] at h
      have hf2 : ((n - 2).factorial : ℚ) = ((n - 2 : ℕ) : ℚ) * ((n - 3).factorial : ℚ) := by
        have hnat : (n - 2).factorial = (n - 2) * (n - 3).factorial := by
          conv_lhs => rw [← hn_eq, Nat.factorial_succ]
          rw [hn_eq]
        exact_mod_cast hnat
      have hpow1a : (-1 : ℚ) ^ (n - 1) = (-1 : ℚ) ^ (n - 3) := by
        have : n - 1 = (n - 3) + 2 := by omega
        conv_lhs => rw [this, pow_add]; norm_num
      have hpow1b : (-1 : ℚ) ^ (n - 2) = -((-1 : ℚ) ^ (n - 3)) := by
        have : n - 2 = (n - 3) + 1 := by omega
        conv_lhs => rw [this, pow_succ]; ring
      have hpow1c : (-1 : ℚ) ^ n = -((-1 : ℚ) ^ (n - 3)) := by
        have : n = (n - 3) + 3 := by omega
        conv_lhs => rw [this, pow_add]; norm_num
      have hpow6 : (6 : ℚ) ^ (n - 2) = 6 * (6 : ℚ) ^ (n - 3) := by
        conv_lhs => rw [← hn_eq, pow_succ]
        ring
      have hnm2q : ((n - 2 : ℕ) : ℚ) = ((n - 3 : ℕ) : ℚ) + 1 := by
        exact_mod_cast (show n - 2 = (n - 3) + 1 by omega)
      have hnq : (n : ℚ) = ((n - 3 : ℕ) : ℚ) + 3 := by
        exact_mod_cast (show n = (n - 3) + 3 by omega)
      have hf3_ne : ((n - 3).factorial : ℚ) ≠ 0 := by positivity
      have hp6_ne : (6 : ℚ) ^ (n - 3) ≠ 0 := by positivity
      have hne_nm2 : ((n - 3 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
      have hne_n' : ((n - 3 : ℕ) : ℚ) + 3 ≠ 0 := by positivity
      rw [hf2, hpow1c, hpow6, hnm2q]
      rw [hpow1a, hpow1b, hnq] at h
      field_simp [hne_nm2, hne_n', hf3_ne, hp6_ne] at h ⊢
      have hfac : ((cp n).coeff (n - 2) * ((n - 3).factorial : ℚ) * (6 : ℚ) ^ (n - 3) * 226800) * (((n - 3 : ℕ) : ℚ) + 3) =
          (-(-1 : ℚ) ^ (n - 3) * (21 * ((n - 3 : ℕ) : ℚ) + 80)) * (((n - 3 : ℕ) : ℚ) + 3) := by
        have hdiv : (15309000 : ℚ) * (((cp n).coeff (n - 2) * ((n - 3).factorial : ℚ) * (6 : ℚ) ^ (n - 3) * 226800) * (((n - 3 : ℕ) : ℚ) + 3)) =
            (15309000 : ℚ) * ((-(-1 : ℚ) ^ (n - 3) * (21 * ((n - 3 : ℕ) : ℚ) + 80)) * (((n - 3 : ℕ) : ℚ) + 3)) := by
          linear_combination h
        exact mul_left_cancel₀ (by norm_num : (15309000 : ℚ) ≠ 0) hdiv
      linarith [mul_right_cancel₀ hne_n' hfac]
    exact ⟨htop, hmid, hthird⟩

/- Part 2: Exact identification `g p k = Gp p k` via formal power series -/

private lemma Hp_low (p k : ℕ) (hpk : 2 * (p + 1) ≤ k) :
    C (2 * ((k : ℚ) - 2 * (p : ℚ))) * Hp p k + C ((p : ℚ) + 1) * Hp (p + 1) k =
      (X - C 2) * Hp p (k - 1) := by
  unfold Hp
  rw [smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul]
  rw [← mul_assoc, mul_comm (C (2 * ((k : ℚ) - 2 * (p : ℚ)))), mul_assoc, Finset.mul_sum]
  rw [← mul_assoc, mul_comm (C ((p : ℚ) + 1)), mul_assoc, Finset.mul_sum]
  have hpow : (-1 : ℚ) ^ (p + 1) = -((-1 : ℚ) ^ p) := by rw [pow_succ]; ring
  rw [hpow, map_neg]
  have hsub_ext : Finset.Icc (p + 1) (k / 2) ⊆ Finset.Icc p (k / 2) :=
    Finset.Icc_subset_Icc_left (by omega)
  have hsum2 : ∑ n ∈ Finset.Icc (p + 1) (k / 2),
      C ((n.choose (p + 1) : ℚ) /
        ((4 : ℚ) ^ (n - (p + 1)) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) *
      cp n * (X - C 2) ^ (k - 2 * n) =
      ∑ n ∈ Finset.Icc p (k / 2),
      C ((n.choose (p + 1) : ℚ) /
        ((4 : ℚ) ^ (n - (p + 1)) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) *
      cp n * (X - C 2) ^ (k - 2 * n) := by
    refine Finset.sum_subset hsub_ext fun n hn hn' => ?_
    rw [Finset.mem_Icc] at hn hn'
    have hnp : n = p := by omega
    subst hnp
    simp
  rw [hsum2]
  have hsumR : (X - C 2) * (C ((-1 : ℚ) ^ p) * ∑ n ∈ Finset.Icc p ((k - 1) / 2),
      C ((n.choose p : ℚ) /
        ((4 : ℚ) ^ (n - p) * (2 : ℚ) ^ (k - 1 - 2 * n) * ((k - 1 - 2 * n).factorial : ℚ))) *
      cp n * (X - C 2) ^ (k - 1 - 2 * n)) =
      C ((-1 : ℚ) ^ p) * ∑ n ∈ Finset.Icc p (k / 2),
      if 2 * n < k then
        C ((n.choose p : ℚ) /
          ((4 : ℚ) ^ (n - p) * (2 : ℚ) ^ (k - 1 - 2 * n) * ((k - 1 - 2 * n).factorial : ℚ))) *
        cp n * (X - C 2) ^ (k - 2 * n)
      else 0 := by
    rw [← mul_assoc, mul_comm (X - C 2), mul_assoc, Finset.mul_sum]
    congr 1
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Icc p (k / 2)).filter (fun n => 2 * n < k) = Finset.Icc p ((k - 1) / 2) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    have hpow' : (X - C (2 : ℚ)) * (X - C (2 : ℚ)) ^ (k - 1 - 2 * n) = (X - C (2 : ℚ)) ^ (k - 2 * n) := by
      rw [← pow_succ']; congr 1; omega
    set cn : ℚ := (n.choose p : ℚ) /
      ((4 : ℚ) ^ (n - p) * (2 : ℚ) ^ (k - 1 - 2 * n) * ((k - 1 - 2 * n).factorial : ℚ))
    calc (X - C (2 : ℚ)) * (C cn * cp n * (X - C (2 : ℚ)) ^ (k - 1 - 2 * n))
        = C cn * cp n * ((X - C (2 : ℚ)) * (X - C (2 : ℚ)) ^ (k - 1 - 2 * n)) := by ring
      _ = C cn * cp n * (X - C (2 : ℚ)) ^ (k - 2 * n) := by rw [hpow']
  rw [hsumR]
  have hcombine : ∀ n ∈ Finset.Icc p (k / 2),
      C (2 * ((k : ℚ) - 2 * (p : ℚ))) *
        (C ((n.choose p : ℚ) /
          ((4 : ℚ) ^ (n - p) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) *
          cp n * (X - C 2) ^ (k - 2 * n)) -
      C ((p : ℚ) + 1) *
        (C ((n.choose (p + 1) : ℚ) /
          ((4 : ℚ) ^ (n - (p + 1)) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) *
          cp n * (X - C 2) ^ (k - 2 * n)) =
      if 2 * n < k then
        C ((n.choose p : ℚ) /
          ((4 : ℚ) ^ (n - p) * (2 : ℚ) ^ (k - 1 - 2 * n) * ((k - 1 - 2 * n).factorial : ℚ))) *
        cp n * (X - C 2) ^ (k - 2 * n)
      else 0 := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hch : ((p : ℚ) + 1) * (n.choose (p + 1) : ℚ) = ((n : ℚ) - (p : ℚ)) * (n.choose p : ℚ) := by
      have hnat : n.choose (p + 1) * (p + 1) = n.choose p * (n - p) := Nat.choose_succ_right_eq n p
      have hq : ((n.choose (p + 1) : ℚ) * ((p : ℚ) + 1)) = (n.choose p : ℚ) * ((n - p : ℕ) : ℚ) := by
        exact_mod_cast hnat
      have hnp : ((n - p : ℕ) : ℚ) = (n : ℚ) - (p : ℚ) := by
        exact_mod_cast Int.ofNat_sub hn.1
      rw [hnp] at hq; linarith
    have hcoeff_eq :
        2 * ((k : ℚ) - 2 * (p : ℚ)) * ((n.choose p : ℚ) /
          ((4 : ℚ) ^ (n - p) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) -
        ((p : ℚ) + 1) * ((n.choose (p + 1) : ℚ) /
          ((4 : ℚ) ^ (n - (p + 1)) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) =
        (2 * ((k : ℚ) - 2 * (n : ℚ))) * ((n.choose p : ℚ) /
          ((4 : ℚ) ^ (n - p) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) := by
      by_cases hnp : n = p
      · subst hnp
        simp
      · have hpow4 : (4 : ℚ) ^ (n - p) = 4 * (4 : ℚ) ^ (n - (p + 1)) := by
          have : n - p = (n - (p + 1)) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          ring
        have hden : (4 : ℚ) ^ (n - (p + 1)) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ) ≠ 0 := by
          positivity
        rw [hpow4]
        field_simp [hden]
        linear_combination -4 * hch
    have hlhs :
        C (2 * ((k : ℚ) - 2 * (p : ℚ))) *
          (C ((n.choose p : ℚ) /
            ((4 : ℚ) ^ (n - p) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) *
            cp n * (X - C 2) ^ (k - 2 * n)) -
        C ((p : ℚ) + 1) *
          (C ((n.choose (p + 1) : ℚ) /
            ((4 : ℚ) ^ (n - (p + 1)) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) *
            cp n * (X - C 2) ^ (k - 2 * n)) =
        C ((2 * ((k : ℚ) - 2 * (n : ℚ))) * ((n.choose p : ℚ) /
          ((4 : ℚ) ^ (n - p) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ)))) *
        cp n * (X - C 2) ^ (k - 2 * n) := by
      rw [← hcoeff_eq]
      simp only [map_sub, map_mul]
      ring
    rw [hlhs]
    split_ifs with hlt
    · congr 2
      have hsub1 : k - 2 * n = (k - 1 - 2 * n) + 1 := by omega
      have hpow2 : (2 : ℚ) ^ (k - 2 * n) = 2 * (2 : ℚ) ^ (k - 1 - 2 * n) := by
        rw [hsub1, pow_succ]; ring
      have hfact : ((k - 2 * n).factorial : ℚ) =
          ((k : ℚ) - 2 * (n : ℚ)) * ((k - 1 - 2 * n).factorial : ℚ) := by
        conv_lhs => rw [hsub1, Nat.factorial_succ]
        push_cast
        have hksub : ((k - 1 - 2 * n : ℕ) : ℚ) + 1 = (k : ℚ) - 2 * (n : ℚ) := by
          have : (k - 1 - 2 * n) + 1 = k - 2 * n := by omega
          rw [show ((k - 1 - 2 * n : ℕ) : ℚ) + 1 = ((k - 2 * n : ℕ) : ℚ) by exact_mod_cast this]
          exact_mod_cast Int.ofNat_sub (by omega : 2 * n ≤ k)
        rw [hksub]
      have hne_kn : (k : ℚ) - 2 * (n : ℚ) ≠ 0 := by
        have : (2 * n : ℚ) < (k : ℚ) := by exact_mod_cast hlt
        linarith
      have hd : (4 : ℚ) ^ (n - p) * (2 : ℚ) ^ (k - 1 - 2 * n) * ((k - 1 - 2 * n).factorial : ℚ) ≠ 0 := by
        positivity
      rw [hpow2, hfact]
      congr 1; field_simp [hne_kn, hd]
    · have h0 : (k : ℚ) - 2 * (n : ℚ) = 0 := by exact_mod_cast (show (k : ℤ) - 2 * n = 0 by omega)
      simp [h0]
  have hL : C ((-1 : ℚ) ^ p) * ∑ n ∈ Finset.Icc p (k / 2),
      C (2 * ((k : ℚ) - 2 * (p : ℚ))) *
        (C ((n.choose p : ℚ) /
          ((4 : ℚ) ^ (n - p) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) *
          cp n * (X - C 2) ^ (k - 2 * n)) +
      -C ((-1 : ℚ) ^ p) * ∑ n ∈ Finset.Icc p (k / 2),
        C ((p : ℚ) + 1) *
          (C ((n.choose (p + 1) : ℚ) /
            ((4 : ℚ) ^ (n - (p + 1)) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) *
            cp n * (X - C 2) ^ (k - 2 * n)) =
      C ((-1 : ℚ) ^ p) * ∑ n ∈ Finset.Icc p (k / 2),
        (C (2 * ((k : ℚ) - 2 * (p : ℚ))) *
          (C ((n.choose p : ℚ) /
            ((4 : ℚ) ^ (n - p) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) *
            cp n * (X - C 2) ^ (k - 2 * n)) -
        C ((p : ℚ) + 1) *
          (C ((n.choose (p + 1) : ℚ) /
            ((4 : ℚ) ^ (n - (p + 1)) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) *
            cp n * (X - C 2) ^ (k - 2 * n))) := by
    rw [Finset.sum_sub_distrib]; ring
  have hL2 : C ((-1 : ℚ) ^ p) * C ((p : ℚ) + 1) *
      ∑ n ∈ Finset.Icc p (k / 2),
        C ((n.choose (p + 1) : ℚ) /
          ((4 : ℚ) ^ (n - (p + 1)) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) *
        cp n * (X - C 2) ^ (k - 2 * n) =
      C ((-1 : ℚ) ^ p) * ∑ n ∈ Finset.Icc p (k / 2),
        C ((p : ℚ) + 1) *
          (C ((n.choose (p + 1) : ℚ) /
            ((4 : ℚ) ^ (n - (p + 1)) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) *
            cp n * (X - C 2) ^ (k - 2 * n)) := by
    rw [mul_assoc, Finset.mul_sum]
  calc _ = C ((-1 : ℚ) ^ p) * ∑ n ∈ Finset.Icc p (k / 2),
            C (2 * ((k : ℚ) - 2 * (p : ℚ))) *
              (C ((n.choose p : ℚ) /
                ((4 : ℚ) ^ (n - p) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) *
                cp n * (X - C 2) ^ (k - 2 * n)) +
          -C ((-1 : ℚ) ^ p) * (C ((p : ℚ) + 1) *
            ∑ n ∈ Finset.Icc p (k / 2),
              C ((n.choose (p + 1) : ℚ) /
                ((4 : ℚ) ^ (n - (p + 1)) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) *
              cp n * (X - C 2) ^ (k - 2 * n)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> rw [Finset.mul_sum]
    _ = C ((-1 : ℚ) ^ p) * ∑ n ∈ Finset.Icc p (k / 2),
            C (2 * ((k : ℚ) - 2 * (p : ℚ))) *
              (C ((n.choose p : ℚ) /
                ((4 : ℚ) ^ (n - p) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) *
                cp n * (X - C 2) ^ (k - 2 * n)) +
          -C ((-1 : ℚ) ^ p) * ∑ n ∈ Finset.Icc p (k / 2),
            C ((p : ℚ) + 1) *
              (C ((n.choose (p + 1) : ℚ) /
                ((4 : ℚ) ^ (n - (p + 1)) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) *
                cp n * (X - C 2) ^ (k - 2 * n)) := by
          congr 2; exact Finset.mul_sum _ _ _
    _ = _ := by rw [hL]; congr 1; exact Finset.sum_congr rfl hcombine

private lemma taylor_taylor_eq (a b : ℚ) (f : Polynomial ℚ) :
    taylor a (taylor b f) = taylor (a + b) f := by
  rw [taylor_apply, taylor_apply, taylor_apply, comp_assoc]
  congr 1
  simp [add_assoc, map_add]

private lemma Gp_low (p k : ℕ) (hpk : 2 * (p + 1) ≤ k) :
    C (2 * ((k : ℚ) - 2 * (p : ℚ))) * Gp p k + C ((p : ℚ) + 1) * Gp (p + 1) k =
      (X + C ((k : ℚ) - 1)) * taylor 1 (Gp p (k - 1)) := by
  have h := congrArg (taylor ((k : ℚ) + 1)) (Hp_low p k hpk)
  have ht_add : taylor ((k : ℚ) + 1) (X - C 2) = X + C ((k : ℚ) - 1) := by
    simp only [taylor_apply, sub_comp, X_comp, C_comp]
    rw [add_sub_assoc, ← map_sub]; congr 2; ring
  have ht_shift : taylor ((k : ℚ) + 1) (Hp p (k - 1)) = taylor 1 (Gp p (k - 1)) := by
    unfold Gp
    rw [taylor_taylor_eq]
    congr 1
    have : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by exact_mod_cast Int.ofNat_sub (by omega : 1 ≤ k)
    rw [this]; ring
  have hC : ∀ (a b : ℚ) (q : Polynomial ℚ), taylor a (C b * q) = C b * taylor a q := fun a b q => by
    simp only [taylor_apply, mul_comp, C_comp]
  rw [map_add, hC, hC, taylor_mul, ht_add, ht_shift] at h
  exact h

private lemma Gp_zero_zero : Gp 0 0 = 1 := by
  simp [Gp, Hp, cp_zero, taylor_apply]

/- Formal power series proof of the base recurrence for `Gp 0 k`. -/

private lemma sum_anti_eq_range {M : Type*} [AddCommMonoid M] (g : ℕ × ℕ → M) (n : ℕ) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, g x =
      ∑ i ∈ Finset.range (n + 1), g (i, n - i) :=
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => g (i, j)) n

private lemma ps_coeff_mul_range {R : Type*} [CommSemiring R] (F G : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (F * G) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i F * PowerSeries.coeff (n - i) G := by
  rw [PowerSeries.coeff_mul]; exact sum_anti_eq_range _ n

private lemma psDeriv_mul {R : Type*} [CommSemiring R] (F G : PowerSeries R) :
    PowerSeries.derivative R (F * G) =
      PowerSeries.derivative R F * G + F * PowerSeries.derivative R G := by
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_derivative, map_add, ps_coeff_mul_range, ps_coeff_mul_range,
      ps_coeff_mul_range]
  rw [Finset.sum_mul, Finset.sum_range_succ]
  have h2 : ∑ i ∈ Finset.range (n + 1),
      (PowerSeries.coeff i) F * (PowerSeries.coeff (n - i)) (PowerSeries.derivative R G) =
      ∑ i ∈ Finset.range (n + 1),
      (PowerSeries.coeff i) F * (PowerSeries.coeff (n + 1 - i)) G * ((n + 1 - i : ℕ) : R) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [PowerSeries.coeff_derivative, show n + 1 - i = n - i + 1 by omega, Nat.cast_add, Nat.cast_one, mul_assoc]
  have h1 : ∑ i ∈ Finset.range (n + 1),
      (PowerSeries.coeff i) (PowerSeries.derivative R F) * (PowerSeries.coeff (n - i)) G =
      ∑ i ∈ Finset.range (n + 1),
      (PowerSeries.coeff (i + 1)) F * (PowerSeries.coeff (n + 1 - (i + 1))) G * ((i + 1 : ℕ) : R) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PowerSeries.coeff_derivative, show n + 1 - (i + 1) = n - i by omega, show i + 1 = 1 + i by omega, Nat.cast_add, Nat.cast_one]; ring
  rw [h1, h2]
  rw [Finset.sum_range_succ' (f := fun i => (PowerSeries.coeff i) F * (PowerSeries.coeff (n + 1 - i)) G * ((n : R) + 1))]
  rw [Finset.sum_range_succ' (f := fun i => (PowerSeries.coeff i) F * (PowerSeries.coeff (n + 1 - i)) G * ((n + 1 - i : ℕ) : R))]
  rw [Finset.sum_range_succ (f := fun i => (PowerSeries.coeff (i + 1)) F * (PowerSeries.coeff (n + 1 - (i + 1))) G * ((i + 1 : ℕ) : R))]
  simp only [Nat.sub_self, Nat.cast_zero, mul_zero, add_zero, tsub_zero, Nat.cast_add, Nat.cast_one]
  have hcomb : ∀ i ∈ Finset.range n,
      (PowerSeries.coeff (i + 1)) F * (PowerSeries.coeff (n + 1 - (i + 1))) G * ((i + 1 : ℕ) : R) +
      (PowerSeries.coeff (i + 1)) F * (PowerSeries.coeff (n + 1 - (i + 1))) G * ((n + 1 - (i + 1) : ℕ) : R) =
      (PowerSeries.coeff (i + 1)) F * (PowerSeries.coeff (n + 1 - (i + 1))) G * ((n + 1 : ℕ) : R) := by
    intro i hi; rw [Finset.mem_range] at hi
    rw [← mul_add]; congr 1
    rw [← Nat.cast_add]; exact congrArg (Nat.cast : ℕ → R) (by omega)
  have hsum : ∑ i ∈ Finset.range n,
      (PowerSeries.coeff (i + 1)) F * (PowerSeries.coeff (n + 1 - (i + 1))) G * ((i + 1 : ℕ) : R) +
      ∑ i ∈ Finset.range n,
      (PowerSeries.coeff (i + 1)) F * (PowerSeries.coeff (n + 1 - (i + 1))) G * ((n + 1 - (i + 1) : ℕ) : R) =
      ∑ i ∈ Finset.range n,
      (PowerSeries.coeff (i + 1)) F * (PowerSeries.coeff (n + 1 - (i + 1))) G * ((n : R) + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hcomb i hi, Nat.cast_add, Nat.cast_one]
  have h2s : ∑ x ∈ Finset.range n, (PowerSeries.coeff (1 + x)) F * (PowerSeries.coeff (1 + n - (1 + x))) G * ((1 + n - (1 + x) : ℕ) : R) =
      ∑ i ∈ Finset.range n, (PowerSeries.coeff (i + 1)) F * (PowerSeries.coeff (n + 1 - (i + 1))) G * ((n + 1 - (i + 1) : ℕ) : R) :=
    Finset.sum_congr rfl fun i _ => by rw [add_comm 1 i, add_comm 1 n]
  have h1s : ∑ x ∈ Finset.range n, (PowerSeries.coeff (1 + x)) F * (PowerSeries.coeff (1 + n - (1 + x))) G * ((1 + x : ℕ) : R) =
      ∑ i ∈ Finset.range n, (PowerSeries.coeff (i + 1)) F * (PowerSeries.coeff (n + 1 - (i + 1))) G * ((i + 1 : ℕ) : R) :=
    Finset.sum_congr rfl fun i _ => by rw [add_comm 1 i, add_comm 1 n]
  have hR_eq : ∑ x ∈ Finset.range n, ((PowerSeries.coeff (1 + x)) F * (PowerSeries.coeff (1 + n - (1 + x))) G +
        (PowerSeries.coeff (1 + x)) F * (PowerSeries.coeff (1 + n - (1 + x))) G * (x : R)) =
      ∑ i ∈ Finset.range n, (PowerSeries.coeff (i + 1)) F * (PowerSeries.coeff (n + 1 - (i + 1))) G * ((i + 1 : ℕ) : R) :=
    Finset.sum_congr rfl fun i _ => by rw [add_comm 1 i, add_comm 1 n, Nat.cast_add, Nat.cast_one]; ring
  have h1s' : ∑ x ∈ Finset.range n, (PowerSeries.coeff (x + 1)) F * (PowerSeries.coeff (n + 1 - (x + 1))) G * ((x : R) + 1) =
      ∑ i ∈ Finset.range n, (PowerSeries.coeff (i + 1)) F * (PowerSeries.coeff (n + 1 - (i + 1))) G * ((i + 1 : ℕ) : R) :=
    Finset.sum_congr rfl fun i _ => by rw [Nat.cast_add, Nat.cast_one]
  rw [h1s', ← hsum]; ring

private lemma psDeriv_inv_unit {R : Type*} [CommRing R] (u : (PowerSeries R)ˣ) :
    PowerSeries.derivative R (↑(u⁻¹) : PowerSeries R) =
      -(↑(u⁻¹) : PowerSeries R) ^ 2 * PowerSeries.derivative R (u : PowerSeries R) := by
  have h1 : (u : PowerSeries R) * (↑(u⁻¹) : PowerSeries R) = 1 := Units.mul_inv u
  have hd := congrArg (PowerSeries.derivative R) h1
  rw [psDeriv_mul, PowerSeries.derivative_one] at hd
  have h2 := congrArg (fun S => (↑(u⁻¹) : PowerSeries R) * S) hd
  simp only [mul_zero, mul_add, ← mul_assoc,
    show (↑(u⁻¹) : PowerSeries R) * (u : PowerSeries R) = 1 by exact Units.inv_mul u, one_mul] at h2
  linear_combination h2

private lemma psDeriv_pow {R : Type*} [CommSemiring R] (F : PowerSeries R) (m : ℕ) :
    PowerSeries.derivative R (F ^ m) =
      (m : R) • (F ^ (m - 1) * PowerSeries.derivative R F) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, psDeriv_mul, ih]
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ, PowerSeries.smul_eq_C_mul, Nat.cast_add, Nat.cast_one,
        map_add, map_one]
      ring

private noncomputable def psE (a : Polynomial ℚ) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun k => a ^ k * C ((k.factorial : ℚ)⁻¹)

private noncomputable def psW : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun k => C ((-1 : ℚ) ^ k / ((k + 1).factorial : ℚ))

private noncomputable def psAz : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun k =>
    if Even k then C (1 / ((2 : ℚ) ^ k * ((k + 1).factorial : ℚ))) else 0

private noncomputable def psCpow : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun k =>
    if Even k then C (1 / (4 : ℚ) ^ (k / 2)) * cp (k / 2) else 0

private noncomputable def psFbase : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun k => Hp 0 k

private lemma psE_deriv (a : Polynomial ℚ) :
    PowerSeries.derivative (Polynomial ℚ) (psE a) = PowerSeries.C a * psE a := by
  apply PowerSeries.ext; intro k
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul]
  simp only [psE, PowerSeries.coeff_mk]
  rw [Nat.factorial_succ]; push_cast
  have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
  have hinv : (((k : ℚ) + 1) * (k.factorial : ℚ))⁻¹ = ((k.factorial : ℚ))⁻¹ * ((k : ℚ) + 1)⁻¹ := by
    rw [mul_inv_rev, mul_comm]
  rw [hinv, pow_succ]
  have hcast : ((k : Polynomial ℚ) + 1) = C ((k : ℚ) + 1) := by simp [map_add, map_natCast, map_one]
  rw [hcast]
  calc a ^ k * a * C ((k.factorial : ℚ)⁻¹ * ((k : ℚ) + 1)⁻¹) * C ((k : ℚ) + 1)
      = a * (a ^ k * C ((k.factorial : ℚ)⁻¹)) * (C (((k : ℚ) + 1)⁻¹) * C ((k : ℚ) + 1)) := by
          rw [map_mul]; ring
    _ = a * (a ^ k * C ((k.factorial : ℚ)⁻¹)) := by
          rw [← map_mul, inv_mul_cancel₀ hne, map_one, mul_one]

private lemma psE_add (a b : Polynomial ℚ) : psE (a + b) = psE a * psE b := by
  apply PowerSeries.ext; intro k
  rw [PowerSeries.coeff_mul]
  simp only [psE, PowerSeries.coeff_mk]
  rw [add_pow, Finset.sum_mul, sum_anti_eq_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hch : (k.choose i : ℚ) / (k.factorial : ℚ) =
      (i.factorial : ℚ)⁻¹ * ((k - i).factorial : ℚ)⁻¹ := by
    have hmul : (k.choose i : ℚ) * (i.factorial : ℚ) * ((k - i).factorial : ℚ) =
        (k.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega)
    have hfi : (i.factorial : ℚ) ≠ 0 := by positivity
    have hfk : ((k - i).factorial : ℚ) ≠ 0 := by positivity
    have hf : (k.factorial : ℚ) ≠ 0 := by positivity
    field_simp [hfi, hfk, hf]; linarith
  calc a ^ i * b ^ (k - i) * (k.choose i : Polynomial ℚ) * C ((k.factorial : ℚ)⁻¹)
      = a ^ i * b ^ (k - i) * C ((k.choose i : ℚ) / (k.factorial : ℚ)) := by
          rw [div_eq_mul_inv, map_mul, map_natCast]; ring
    _ = a ^ i * b ^ (k - i) * (C ((i.factorial : ℚ)⁻¹) * C (((k - i).factorial : ℚ)⁻¹)) := by
          rw [hch, map_mul]
    _ = a ^ i * C ((i.factorial : ℚ)⁻¹) * (b ^ (k - i) * C (((k - i).factorial : ℚ)⁻¹)) := by ring

private lemma psE_zero : psE 0 = 1 := by
  apply PowerSeries.ext; intro k; cases k <;> simp [psE, PowerSeries.coeff_one]

private lemma psX_mul_psW : PowerSeries.X * psW = 1 - psE (-1) := by
  apply PowerSeries.ext; intro k
  cases k with
  | zero => simp [psE, psW]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero k)]
    simp [psE, psW, div_eq_mul_inv, pow_succ]

private lemma psX_mul_dW :
    PowerSeries.X * PowerSeries.derivative (Polynomial ℚ) psW = psE (-1) - psW := by
  have h := congrArg (PowerSeries.derivative (Polynomial ℚ)) psX_mul_psW
  rw [psDeriv_mul, PowerSeries.derivative_X, map_sub,
      PowerSeries.derivative_one, psE_deriv] at h
  simp only [one_mul, map_neg, map_one, neg_mul, zero_sub, neg_neg] at h
  linear_combination h

private lemma psE_half_mul_psW : psE (C (1 / 2 : ℚ)) * psW = psAz := by
  have hmul : PowerSeries.X * (psE (C (1 / 2 : ℚ)) * psW) = PowerSeries.X * psAz := by
    rw [← mul_assoc, mul_comm PowerSeries.X, mul_assoc, psX_mul_psW, mul_sub, mul_one, ← psE_add]
    apply PowerSeries.ext; intro k
    cases k with
    | zero => simp [psE, psAz]
    | succ k =>
      rw [PowerSeries.coeff_succ_X_mul, map_sub]
      simp only [psE, psAz, PowerSeries.coeff_mk]
      have hs : C (1 / 2 : ℚ) + (-1 : Polynomial ℚ) = C (-1 / 2 : ℚ) := by
        rw [show (-1 : Polynomial ℚ) = C (-1 : ℚ) by simp, ← map_add]; norm_num
      rw [hs, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_sub]
      by_cases he : Even k
      · rw [if_pos he]; congr 1
        obtain ⟨m, rfl⟩ := he
        have hodd : (-1 / 2 : ℚ) ^ (m + m + 1) = -((1 / 2 : ℚ) ^ (m + m + 1)) := by
          rw [show (-1 / 2 : ℚ) = -(1 / 2 : ℚ) by norm_num,
              show m + m + 1 = 2 * m + 1 by ring, Odd.neg_pow ⟨m, rfl⟩]
        rw [hodd, neg_mul, sub_neg_eq_add, one_div_pow, show m + m + 1 = (m + m) + 1 by omega, pow_succ]
        field_simp; ring
      · rw [if_neg he]
        obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp he
        have hev : (-1 / 2 : ℚ) ^ (2 * m + 1 + 1) = (1 / 2 : ℚ) ^ (2 * m + 1 + 1) := by
          rw [show (-1 / 2 : ℚ) = -(1 / 2 : ℚ) by norm_num, Even.neg_pow ⟨m + 1, by ring⟩]
        rw [hev, sub_self, map_zero]
  apply PowerSeries.ext; intro k
  have := congrArg (PowerSeries.coeff (k + 1)) hmul
  simpa only [PowerSeries.coeff_succ_X_mul] using this

private lemma psW_ode_ht1' (M : ℕ) :
    ∑ a ∈ Finset.range M,
        C (1 / ((2 : ℚ) ^ (2 * a) * ((2 * a + 1).factorial : ℚ) * (4 : ℚ) ^ (M - a))) *
          (C (2 * ((M - a : ℕ) : ℚ)) * cp (M - a)) =
      C (2 / (4 : ℚ) ^ M) * X * ∑ b ∈ Finset.range M,
        cp b * C (∑ i ∈ Finset.Icc 1 (M - b),
          (i : ℚ) * ls i / ((2 * (M - b - i) + 1).factorial : ℚ)) := by
  have hstep : ∀ a ∈ Finset.range M,
      C (1 / ((2 : ℚ) ^ (2 * a) * ((2 * a + 1).factorial : ℚ) * (4 : ℚ) ^ (M - a))) *
        (C (2 * ((M - a : ℕ) : ℚ)) * cp (M - a)) =
      C (2 / (4 : ℚ) ^ M) * X * ∑ i ∈ Finset.Icc 1 (M - a),
        cp (M - a - i) * C ((i : ℚ) * ls i / ((2 * a + 1).factorial : ℚ)) := by
    intro a ha; rw [Finset.mem_range] at ha
    have hp4 : (2 : ℚ) ^ (2 * a) * (4 : ℚ) ^ (M - a) = (4 : ℚ) ^ M := by
      rw [show (2 : ℚ) ^ (2 * a) = (4 : ℚ) ^ a by rw [pow_mul]; norm_num, ← pow_add]
      congr 1; omega
    have hfac : 1 / ((2 : ℚ) ^ (2 * a) * ((2 * a + 1).factorial : ℚ) * (4 : ℚ) ^ (M - a)) * 2 =
        2 / (4 : ℚ) ^ M * (1 / ((2 * a + 1).factorial : ℚ)) := by
      have hden : (2 : ℚ) ^ (2 * a) * ((2 * a + 1).factorial : ℚ) * (4 : ℚ) ^ (M - a) =
          (4 : ℚ) ^ M * ((2 * a + 1).factorial : ℚ) := by rw [← hp4]; ring
      rw [hden]; field_simp
    have hinner : C (1 / ((2 * a + 1).factorial : ℚ)) *
        (X * ∑ i ∈ Finset.Icc 1 (M - a), C ((i : ℚ) * ls i) * cp (M - a - i)) =
        X * ∑ i ∈ Finset.Icc 1 (M - a),
          cp (M - a - i) * C ((i : ℚ) * ls i / ((2 * a + 1).factorial : ℚ)) := by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, mul_comm _ (cp _), ← map_mul]; congr 2; ring
    rw [map_mul, mul_assoc (C (2 : ℚ)), cp_rec (by omega : 1 ≤ M - a),
        ← mul_assoc (C _), ← map_mul, hfac, map_mul, mul_assoc (C (2 / (4 : ℚ) ^ M)),
        hinner, ← mul_assoc]
  rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
  congr 1
  have hL : ∑ a ∈ Finset.range M, ∑ i ∈ Finset.Icc 1 (M - a),
        cp (M - a - i) * C ((i : ℚ) * ls i / ((2 * a + 1).factorial : ℚ)) =
      ∑ x ∈ (Finset.range M ×ˢ Finset.Icc 1 M).filter (fun x => x.1 + x.2 ≤ M),
        cp (M - x.1 - x.2) * C ((x.2 : ℚ) * ls x.2 / ((2 * x.1 + 1).factorial : ℚ)) := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha; rw [← Finset.sum_filter]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  have hR : ∑ b ∈ Finset.range M,
        cp b * C (∑ i ∈ Finset.Icc 1 (M - b),
          (i : ℚ) * ls i / ((2 * (M - b - i) + 1).factorial : ℚ)) =
      ∑ y ∈ (Finset.range M ×ˢ Finset.Icc 1 M).filter (fun y => y.1 + y.2 ≤ M),
        cp y.1 * C ((y.2 : ℚ) * ls y.2 / ((2 * (M - y.1 - y.2) + 1).factorial : ℚ)) := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mem_range] at hb; rw [map_sum, Finset.mul_sum, ← Finset.sum_filter]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hL, hR]
  refine Finset.sum_nbij (fun x => (M - x.1 - x.2, x.2))
    (fun x hx => by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hx ⊢
      omega)
    (fun x hx y hy h => by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hx hy
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      ext <;> dsimp at h1 h2 <;> omega)
    (fun y hy => by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hy
      refine ⟨(M - y.1 - y.2, y.2), ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]; omega
      · ext <;> dsimp <;> omega)
    (fun x hx => by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hx
      rw [show M - (M - x.1 - x.2) - x.2 = x.1 by omega])

private lemma psAz_mul_dCpow :
    psAz * PowerSeries.derivative (Polynomial ℚ) psCpow +
      PowerSeries.C X * PowerSeries.derivative (Polynomial ℚ) psAz * psCpow = 0 := by
  apply PowerSeries.ext; intro k
  rw [map_add, map_zero, ps_coeff_mul_range, ps_coeff_mul_range]
  by_cases he : Even k
  · obtain ⟨m, rfl⟩ := he
    have h1 : ∑ i ∈ Finset.range (m + m + 1),
        (PowerSeries.coeff i) psAz *
          (PowerSeries.coeff (m + m - i)) (PowerSeries.derivative (Polynomial ℚ) psCpow) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi; rw [PowerSeries.coeff_derivative]
      simp only [psAz, psCpow, PowerSeries.coeff_mk]
      by_cases hxe : Even i
      · have hno : ¬ Even (m + m - i + 1) := by obtain ⟨a, ha⟩ := hxe; intro ⟨b, hb⟩; omega
        rw [if_neg hno]; simp
      · rw [if_neg hxe]; simp
    have h2 : ∑ i ∈ Finset.range (m + m + 1),
        (PowerSeries.coeff i) (PowerSeries.C X * PowerSeries.derivative (Polynomial ℚ) psAz) *
          (PowerSeries.coeff (m + m - i)) psCpow = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi; rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative]
      simp only [psAz, psCpow, PowerSeries.coeff_mk]
      by_cases hxe : Even (m + m - i)
      · have hno : ¬ Even (i + 1) := by obtain ⟨a, ha⟩ := hxe; intro ⟨b, hb⟩; omega
        rw [if_neg hno]; simp
      · rw [if_neg hxe]; simp
    rw [h1, h2, add_zero]
  · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp he
    set M := m + 1
    have ht1 : ∑ i ∈ Finset.range (2 * m + 1 + 1),
        (PowerSeries.coeff i) psAz *
          (PowerSeries.coeff (2 * m + 1 - i)) (PowerSeries.derivative (Polynomial ℚ) psCpow) =
        ∑ a ∈ Finset.range M,
          C (1 / ((2 : ℚ) ^ (2 * a) * ((2 * a + 1).factorial : ℚ) * (4 : ℚ) ^ (M - a))) *
            (C (2 * ((M - a : ℕ) : ℚ)) * cp (M - a)) := by
      have hre' : ∑ i ∈ Finset.range (2 * m + 2),
          (PowerSeries.coeff i) psAz *
            (PowerSeries.coeff (2 * m + 1 - i)) (PowerSeries.derivative (Polynomial ℚ) psCpow) =
          ∑ a ∈ Finset.range M,
          (PowerSeries.coeff (2 * a)) psAz *
            (PowerSeries.coeff (2 * m + 1 - 2 * a)) (PowerSeries.derivative (Polynomial ℚ) psCpow) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * m + 2)) Even]
        have hzero : ∑ i ∈ (Finset.range (2 * m + 2)).filter (fun i => ¬ Even i),
            (PowerSeries.coeff i) psAz *
              (PowerSeries.coeff (2 * m + 1 - i)) (PowerSeries.derivative (Polynomial ℚ) psCpow) = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [Finset.mem_filter] at hi; simp [psAz, hi.2]
        rw [hzero, add_zero]
        symm
        refine Finset.sum_nbij (fun a => 2 * a)
          (fun a ha => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha ⊢; exact ⟨by omega, ⟨a, by ring⟩⟩)
          (fun _ _ _ _ h => by dsimp only at h; omega)
          (fun i hi => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
            obtain ⟨a, ha⟩ := hi.2
            exact ⟨a, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩)
          (fun _ _ => rfl)
      rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, hre']
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_range] at ha
      rw [PowerSeries.coeff_derivative]
      simp only [psAz, psCpow, PowerSeries.coeff_mk]
      have he1 : Even (2 * a) := ⟨a, by ring⟩
      have he2 : Even (2 * m + 1 - 2 * a + 1) := ⟨M - a, by omega⟩
      have hdiv : (2 * m + 1 - 2 * a + 1) / 2 = M - a := by omega
      rw [if_pos he1, if_pos he2, hdiv]
      have hnat : ((2 * m + 1 - 2 * a + 1 : ℕ) : Polynomial ℚ) = C (2 * ((M - a : ℕ) : ℚ)) := by
        have : 2 * m + 1 - 2 * a + 1 = 2 * (M - a) := by omega
        rw [this]; simp [map_mul, map_natCast, map_ofNat]
      rw [show ((2 * m + 1 - 2 * a : ℕ) : Polynomial ℚ) + 1 = ((2 * m + 1 - 2 * a + 1 : ℕ) : Polynomial ℚ) by push_cast; rfl, hnat]
      have h1 : (1 / ((2 : ℚ) ^ (2 * a) * ((2 * a + 1).factorial : ℚ) * (4 : ℚ) ^ (M - a))) =
          (1 / ((2 : ℚ) ^ (2 * a) * ((2 * a + 1).factorial : ℚ))) * (1 / (4 : ℚ) ^ (M - a)) := by
        field_simp
      rw [h1, map_mul, map_mul]; ring
    have ht1' := psW_ode_ht1' M
    have ht2 : ∑ i ∈ Finset.range (2 * m + 1 + 1),
        (PowerSeries.coeff i) (PowerSeries.C X * PowerSeries.derivative (Polynomial ℚ) psAz) *
          (PowerSeries.coeff (2 * m + 1 - i)) psCpow =
        C (2 / (4 : ℚ) ^ M) * X * ∑ b ∈ Finset.range M,
          cp b * C (((M - b : ℕ) : ℚ) / ((2 * (M - b) + 1).factorial : ℚ)) := by
      have hre : ∑ i ∈ Finset.range (2 * m + 2),
          (PowerSeries.coeff i) (PowerSeries.C X * PowerSeries.derivative (Polynomial ℚ) psAz) *
            (PowerSeries.coeff (2 * m + 1 - i)) psCpow =
          ∑ b ∈ Finset.range M,
          (PowerSeries.coeff (2 * m + 1 - 2 * b))
              (PowerSeries.C X * PowerSeries.derivative (Polynomial ℚ) psAz) *
            (PowerSeries.coeff (2 * b)) psCpow := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * m + 2)) (fun i => Even (2 * m + 1 - i))]
        have hzero : ∑ i ∈ (Finset.range (2 * m + 2)).filter (fun i => ¬ Even (2 * m + 1 - i)),
            (PowerSeries.coeff i) (PowerSeries.C X * PowerSeries.derivative (Polynomial ℚ) psAz) *
              (PowerSeries.coeff (2 * m + 1 - i)) psCpow = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [Finset.mem_filter] at hi; simp [psCpow, hi.2]
        rw [hzero, add_zero]
        symm
        refine Finset.sum_nbij (fun b => 2 * m + 1 - 2 * b)
          (fun b hb => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hb ⊢; exact ⟨by omega, ⟨b, by omega⟩⟩)
          (fun a ha b hb h => by simp only [Finset.mem_coe, Finset.mem_range] at ha hb; dsimp only at h; omega)
          (fun i hi => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
            obtain ⟨b, hb⟩ := hi.2
            exact ⟨b, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩)
          (fun b hb => by
            simp only [Finset.mem_coe, Finset.mem_range] at hb
            rw [show 2 * m + 1 - (2 * m + 1 - 2 * b) = 2 * b by omega])
      rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, hre, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [Finset.mem_range] at hb
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative]
      simp only [psAz, psCpow, PowerSeries.coeff_mk]
      have hsub : 2 * m + 1 - 2 * b + 1 = 2 * (M - b) := by omega
      rw [if_pos (show Even (2 * m + 1 - 2 * b + 1) from ⟨M - b, by omega⟩),
          if_pos (even_two_mul b),
          show (2 * b) / 2 = b by omega, hsub]
      rw [show ((2 * m + 1 - 2 * b : ℕ) : Polynomial ℚ) + 1 = C (2 * ((M - b : ℕ) : ℚ)) by
        have h1 : ((2 * m + 1 - 2 * b : ℕ) : Polynomial ℚ) + 1 = ((2 * (M - b) : ℕ) : Polynomial ℚ) := by
          rw [← hsub]; push_cast; rfl
        rw [h1, ← Polynomial.C_eq_natCast]; congr 1; push_cast; rfl]
      have hp4 : (2 : ℚ) ^ (2 * (M - b)) * (4 : ℚ) ^ b = (4 : ℚ) ^ M := by
        rw [show (2 : ℚ) ^ (2 * (M - b)) = (4 : ℚ) ^ (M - b) by rw [pow_mul]; norm_num, ← pow_add]
        congr 1; omega
      have hfac : 1 / ((2 : ℚ) ^ (2 * (M - b)) * ((2 * (M - b) + 1).factorial : ℚ)) *
          (2 * ((M - b : ℕ) : ℚ)) * (1 / (4 : ℚ) ^ b) =
          (2 / (4 : ℚ) ^ M) * (((M - b : ℕ) : ℚ) / ((2 * (M - b) + 1).factorial : ℚ)) := by
        rw [← hp4]; field_simp
      calc X * (C (1 / ((2 : ℚ) ^ (2 * (M - b)) * ((2 * (M - b) + 1).factorial : ℚ))) *
              C (2 * ((M - b : ℕ) : ℚ))) * (C (1 / (4 : ℚ) ^ b) * cp b)
          = X * C (1 / ((2 : ℚ) ^ (2 * (M - b)) * ((2 * (M - b) + 1).factorial : ℚ)) *
              (2 * ((M - b : ℕ) : ℚ)) * (1 / (4 : ℚ) ^ b)) * cp b := by
              simp only [map_mul]; ring
        _ = C (2 / (4 : ℚ) ^ M) * X *
              (cp b * C (((M - b : ℕ) : ℚ) / ((2 * (M - b) + 1).factorial : ℚ))) := by
              rw [hfac, map_mul]; ring
    rw [ht1, ht1', ht2, ← mul_add, ← Finset.sum_add_distrib]
    have hzero : ∀ b ∈ Finset.range M,
        cp b * C (∑ i ∈ Finset.Icc 1 (M - b),
          (i : ℚ) * ls i / ((2 * (M - b - i) + 1).factorial : ℚ)) +
        cp b * C (((M - b : ℕ) : ℚ) / ((2 * (M - b) + 1).factorial : ℚ)) = 0 := by
      intro b hb; rw [Finset.mem_range] at hb; rw [← mul_add, ← map_add]
      have hs : ∑ i ∈ Finset.Icc 1 (M - b),
          (i : ℚ) * ls i / ((2 * (M - b - i) + 1).factorial : ℚ) =
          ∑ i ∈ Finset.range (M - b + 1),
          (i : ℚ) * ls i / ((2 * (M - b - i) + 1).factorial : ℚ) := by
        have hr : Finset.range (M - b + 1) = insert 0 (Finset.Icc 1 (M - b)) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hr, Finset.sum_insert (by simp)]; simp
      rw [hs, ls_sum_eq_zero (by omega : 1 ≤ M - b)]
      simp [neg_div]
    rw [Finset.sum_eq_zero hzero, mul_zero]

private lemma psFbase_eq_mul : psFbase = psE ((X - C 2) * C (1 / 2 : ℚ)) * psCpow := by
  apply PowerSeries.ext; intro k
  rw [ps_coeff_mul_range]
  simp only [psFbase, psE, psCpow, PowerSeries.coeff_mk, Hp, pow_zero, one_smul]
  symm
  have hre : ∑ i ∈ Finset.range (k + 1),
      ((X - C 2) * C (1 / 2 : ℚ)) ^ i * C ((i.factorial : ℚ)⁻¹) *
        (if Even (k - i) then C (1 / (4 : ℚ) ^ ((k - i) / 2)) * cp ((k - i) / 2) else 0) =
      ∑ n ∈ Finset.Icc 0 (k / 2),
      ((X - C 2) * C (1 / 2 : ℚ)) ^ (k - 2 * n) * C (((k - 2 * n).factorial : ℚ)⁻¹) *
        (C (1 / (4 : ℚ) ^ n) * cp n) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1)) (fun i => Even (k - i))]
    have hzero : ∑ i ∈ (Finset.range (k + 1)).filter (fun i => ¬ Even (k - i)),
        ((X - C 2) * C (1 / 2 : ℚ)) ^ i * C ((i.factorial : ℚ)⁻¹) *
          (if Even (k - i) then C (1 / (4 : ℚ) ^ ((k - i) / 2)) * cp ((k - i) / 2) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [Finset.mem_filter] at hi; rw [if_neg hi.2, mul_zero]
    rw [hzero, add_zero]
    symm
    refine Finset.sum_nbij (fun n => k - 2 * n)
      (fun n hn => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hn ⊢; exact ⟨by omega, ⟨n, by omega⟩⟩)
      (fun a ha b hb h => by simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at h; omega)
      (fun i hi => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
        obtain ⟨n, hn⟩ := hi.2
        exact ⟨n, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩)
      (fun n hn => by
        simp only [Finset.mem_coe, Finset.mem_Icc] at hn
        rw [if_pos (show Even (k - (k - 2 * n)) from ⟨n, by omega⟩), show (k - (k - 2 * n)) / 2 = n by omega])
  rw [hre]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_Icc] at hn
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, mul_pow, ← map_pow, one_div_pow]
  have h1 : (1 / (4 : ℚ) ^ n) * ((1 / (2 : ℚ) ^ (k - 2 * n)) * ((k - 2 * n).factorial : ℚ)⁻¹) =
      1 / ((4 : ℚ) ^ n * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ)) := by
    field_simp
  calc (X - C 2) ^ (k - 2 * n) * C (1 / (2 : ℚ) ^ (k - 2 * n)) *
        C (((k - 2 * n).factorial : ℚ)⁻¹) * (C (1 / (4 : ℚ) ^ n) * cp n)
      = C ((1 / (4 : ℚ) ^ n) * ((1 / (2 : ℚ) ^ (k - 2 * n)) * ((k - 2 * n).factorial : ℚ)⁻¹)) *
        cp n * (X - C 2) ^ (k - 2 * n) := by simp only [map_mul]; ring
    _ = _ := by rw [h1]

private lemma psW_ode :
    psW * PowerSeries.derivative (Polynomial ℚ) psFbase +
      (PowerSeries.C X * PowerSeries.derivative (Polynomial ℚ) psW + psW) * psFbase = 0 := by
  have hEinv : psE (C (1 / 2 : ℚ)) * psE (C (-1 / 2 : ℚ)) = 1 := by
    rw [← psE_add]
    have : C (1 / 2 : ℚ) + C (-1 / 2 : ℚ) = 0 := by rw [← map_add]; norm_num
    rw [this, psE_zero]
  have hdF : PowerSeries.derivative (Polynomial ℚ) psFbase =
      PowerSeries.C ((X - C 2) * C (1 / 2 : ℚ)) * psFbase +
        psE ((X - C 2) * C (1 / 2 : ℚ)) * PowerSeries.derivative (Polynomial ℚ) psCpow := by
    rw [psFbase_eq_mul, psDeriv_mul, psE_deriv]; ring
  have hdAz : PowerSeries.derivative (Polynomial ℚ) psAz =
      PowerSeries.C (C (1 / 2 : ℚ)) * psAz +
        psE (C (1 / 2 : ℚ)) * PowerSeries.derivative (Polynomial ℚ) psW := by
    rw [← psE_half_mul_psW, psDeriv_mul, psE_deriv]; ring
  have hmul : psE ((X - C 2) * C (1 / 2 : ℚ)) *
      (psAz * PowerSeries.derivative (Polynomial ℚ) psCpow +
        PowerSeries.C X * PowerSeries.derivative (Polynomial ℚ) psAz * psCpow) = 0 := by
    rw [psAz_mul_dCpow, mul_zero]
  have hrew : psAz * PowerSeries.derivative (Polynomial ℚ) psFbase +
      (PowerSeries.C X * PowerSeries.derivative (Polynomial ℚ) psAz -
        PowerSeries.C ((X - C 2) * C (1 / 2 : ℚ)) * psAz) * psFbase = 0 := by
    rw [hdF, psFbase_eq_mul]
    linear_combination hmul
  rw [hdAz, ← psE_half_mul_psW] at hrew
  have hcomb : PowerSeries.C X * PowerSeries.C (C (1 / 2 : ℚ)) -
      PowerSeries.C ((X - C 2) * C (1 / 2 : ℚ)) = (1 : PowerSeries (Polynomial ℚ)) := by
    rw [← map_mul, ← map_sub]
    have : X * C (1 / 2 : ℚ) - (X - C 2) * C (1 / 2 : ℚ) = 1 := by
      rw [sub_mul, show C (2 : ℚ) * C (1 / 2 : ℚ) = 1 by rw [← map_mul]; norm_num]; ring
    rw [this, map_one]
  have hfact : psE (C (1 / 2 : ℚ)) *
      (psW * PowerSeries.derivative (Polynomial ℚ) psFbase +
        (PowerSeries.C X * PowerSeries.derivative (Polynomial ℚ) psW + psW) * psFbase) = 0 := by
    have : PowerSeries.C X * (PowerSeries.C (C (1 / 2 : ℚ)) * (psE (C (1 / 2 : ℚ)) * psW) +
          psE (C (1 / 2 : ℚ)) * PowerSeries.derivative (Polynomial ℚ) psW) -
        PowerSeries.C ((X - C 2) * C (1 / 2 : ℚ)) * (psE (C (1 / 2 : ℚ)) * psW) =
        psE (C (1 / 2 : ℚ)) * (PowerSeries.C X * PowerSeries.derivative (Polynomial ℚ) psW + psW) := by
      linear_combination (psE (C (1 / 2 : ℚ)) * psW) * hcomb
    linear_combination hrew - psFbase * this
  calc psW * PowerSeries.derivative (Polynomial ℚ) psFbase +
        (PowerSeries.C X * PowerSeries.derivative (Polynomial ℚ) psW + psW) * psFbase
      = psE (C (-1 / 2 : ℚ)) * (psE (C (1 / 2 : ℚ)) *
          (psW * PowerSeries.derivative (Polynomial ℚ) psFbase +
            (PowerSeries.C X * PowerSeries.derivative (Polynomial ℚ) psW + psW) * psFbase)) := by
          rw [← mul_assoc, mul_comm (psE (C (-1 / 2 : ℚ))), hEinv, one_mul]
    _ = 0 := by rw [hfact, mul_zero]

private noncomputable def taylor1Hom : Polynomial ℚ →+* Polynomial ℚ :=
  Polynomial.eval₂RingHom C (X + 1)

private lemma taylor1Hom_apply (p : Polynomial ℚ) : taylor1Hom p = taylor 1 p := by
  rw [taylor_apply, comp_eq_aeval, taylor1Hom]
  change Polynomial.eval₂ C (X + 1) p = Polynomial.eval₂ (algebraMap ℚ (Polynomial ℚ)) (X + C 1) p
  simp [Polynomial.algebraMap_eq]

private noncomputable def psTaylor1 : PowerSeries (Polynomial ℚ) →+* PowerSeries (Polynomial ℚ) :=
  PowerSeries.map taylor1Hom

private lemma psW_ode_unique (a : Polynomial ℚ) (F G : PowerSeries (Polynomial ℚ))
    (h0 : PowerSeries.constantCoeff F = PowerSeries.constantCoeff G)
    (hF : psW * PowerSeries.derivative (Polynomial ℚ) F +
      (PowerSeries.C a * PowerSeries.derivative (Polynomial ℚ) psW + psW) * F = 0)
    (hG : psW * PowerSeries.derivative (Polynomial ℚ) G +
      (PowerSeries.C a * PowerSeries.derivative (Polynomial ℚ) psW + psW) * G = 0) :
    F = G := by
  set D := F - G
  have hD0 : PowerSeries.coeff 0 D = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_sub, h0, sub_self]
  have hDode : psW * PowerSeries.derivative (Polynomial ℚ) D +
      (PowerSeries.C a * PowerSeries.derivative (Polynomial ℚ) psW + psW) * D = 0 := by
    have : PowerSeries.derivative (Polynomial ℚ) D =
        PowerSeries.derivative (Polynomial ℚ) F - PowerSeries.derivative (Polynomial ℚ) G := by
      simp [D]
    rw [this]; linear_combination hF - hG
  have hzero : ∀ n : ℕ, PowerSeries.coeff n D = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact hD0
      | succ n =>
        have h := congrArg (PowerSeries.coeff n) hDode
        rw [map_add, map_zero, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
              (PowerSeries.coeff i) psW * (PowerSeries.coeff j) (PowerSeries.derivative (Polynomial ℚ) D)),
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
              (PowerSeries.coeff i) (PowerSeries.C a * PowerSeries.derivative (Polynomial ℚ) psW + psW) *
                (PowerSeries.coeff j) D)] at h
        have hs1 : ∑ i ∈ Finset.range (n + 1),
            (PowerSeries.coeff i) psW *
              (PowerSeries.coeff (n - i)) (PowerSeries.derivative (Polynomial ℚ) D) =
            (PowerSeries.coeff (n + 1)) D * C ((n : ℚ) + 1) := by
          rw [Finset.sum_eq_single 0]
          · rw [Nat.sub_zero, PowerSeries.coeff_derivative]; simp [psW]
          · intro i hi hi0; rw [Finset.mem_range] at hi
            rw [PowerSeries.coeff_derivative, ih (n - i + 1) (by omega), zero_mul, mul_zero]
          · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hmem
        have hs2 : ∑ i ∈ Finset.range (n + 1),
            (PowerSeries.coeff i) (PowerSeries.C a * PowerSeries.derivative (Polynomial ℚ) psW + psW) *
              (PowerSeries.coeff (n - i)) D = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [ih (n - i) (by omega), mul_zero]
        rw [hs1, hs2, add_zero] at h
        have hne : (C ((n : ℚ) + 1) : Polynomial ℚ) ≠ 0 := by rw [Ne, C_eq_zero]; positivity
        exact (mul_eq_zero.mp h).resolve_right hne
  exact PowerSeries.ext fun n => by have := hzero n; simp only [D, map_sub, sub_eq_zero] at this; exact this

private lemma Gp_base_rec (n : ℕ) :
    (X + C ((n : ℚ) + 2)) * taylor 1 (Gp 0 (n + 1)) =
      (X + 1) * Gp 0 (n + 1) + (X + C ((n : ℚ) + 1)) * taylor 1 (Gp 0 n) := by
  have hFode := psW_ode
  have hrel : psW * (PowerSeries.C X * psFbase - PowerSeries.X * PowerSeries.derivative (Polynomial ℚ) psFbase +
      (PowerSeries.C X - 1) * PowerSeries.X * psFbase) = PowerSeries.C X * psFbase := by
    have h1 := congrArg (fun S => PowerSeries.X * S) hFode
    rw [mul_zero, mul_add] at h1
    linear_combination -h1 + PowerSeries.C X * psFbase * psX_mul_psW +
      PowerSeries.C X * psFbase * psX_mul_dW
  have hT_map_W : psTaylor1 psW = psW := by
    apply PowerSeries.ext; intro k; simp [psTaylor1, psW, taylor1Hom_apply, taylor_apply]
  have hT_map_d : ∀ F : PowerSeries (Polynomial ℚ),
      PowerSeries.derivative (Polynomial ℚ) (psTaylor1 F) =
        psTaylor1 (PowerSeries.derivative (Polynomial ℚ) F) := by
    intro F; apply PowerSeries.ext; intro k
    rw [PowerSeries.coeff_derivative]; simp [psTaylor1, PowerSeries.coeff_derivative, map_mul]
  have hT_ode : psW * PowerSeries.derivative (Polynomial ℚ) (psTaylor1 psFbase) +
      (PowerSeries.C (X + 1) * PowerSeries.derivative (Polynomial ℚ) psW + psW) * psTaylor1 psFbase = 0 := by
    have h := congrArg psTaylor1 hFode
    simp only [map_add, map_mul, map_zero, hT_map_W, ← hT_map_d] at h
    have htX : psTaylor1 (PowerSeries.C X) = PowerSeries.C (X + 1) := by
      apply PowerSeries.ext; intro k; cases k <;> simp [psTaylor1, taylor1Hom_apply, taylor_apply]
    have htdW : psTaylor1 (PowerSeries.derivative (Polynomial ℚ) psW) =
        PowerSeries.derivative (Polynomial ℚ) psW := by rw [← hT_map_d, hT_map_W]
    rw [htX] at h; exact h
  have hW_unit : IsUnit psW := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp [psW]
  obtain ⟨uW, huW⟩ := hW_unit
  set invW : PowerSeries (Polynomial ℚ) := ↑(uW⁻¹)
  have hmul_inv : psW * invW = 1 := by rw [← huW]; exact Units.mul_inv uW
  have hinv_mul : invW * psW = 1 := by rw [← huW]; exact Units.inv_mul uW
  have hdinv : PowerSeries.derivative (Polynomial ℚ) invW =
      -invW ^ 2 * PowerSeries.derivative (Polynomial ℚ) psW := by
    have := psDeriv_inv_unit uW; rwa [huW] at this
  have hFW_ode : psW * PowerSeries.derivative (Polynomial ℚ) (psFbase * invW) +
      (PowerSeries.C (X + 1) * PowerSeries.derivative (Polynomial ℚ) psW + psW) * (psFbase * invW) = 0 := by
    have hd : PowerSeries.derivative (Polynomial ℚ) (psFbase * invW) =
        PowerSeries.derivative (Polynomial ℚ) psFbase * invW -
          psFbase * (invW ^ 2 * PowerSeries.derivative (Polynomial ℚ) psW) := by
      rw [psDeriv_mul, hdinv]; ring
    rw [hd, show PowerSeries.C (X + 1 : Polynomial ℚ) = PowerSeries.C X + 1 from map_add _ _ _]
    linear_combination invW * hFode -
      (PowerSeries.derivative (Polynomial ℚ) psW * psFbase * invW) * hmul_inv
  have hT_eq : psTaylor1 psFbase = psFbase * invW := by
    refine psW_ode_unique (X + 1) _ _ ?_ hT_ode hFW_ode
    have h0F : PowerSeries.constantCoeff psFbase = 1 := by simp [psFbase, Hp, cp_zero]
    have h0W : PowerSeries.constantCoeff psW = 1 := by simp [psW]
    have h0inv : PowerSeries.constantCoeff invW = 1 := by
      have := congrArg PowerSeries.constantCoeff hmul_inv
      rw [map_mul, h0W, one_mul, map_one] at this; exact this
    rw [map_mul, h0F, h0inv, one_mul]
    rw [show PowerSeries.constantCoeff (psTaylor1 psFbase) = taylor1Hom (PowerSeries.constantCoeff psFbase) by
      simp only [← PowerSeries.coeff_zero_eq_constantCoeff]; exact PowerSeries.coeff_map taylor1Hom 0 psFbase, h0F, map_one]
  have hT_mul_W : psW * psTaylor1 psFbase = psFbase := by
    rw [hT_eq, mul_comm, mul_assoc, mul_comm invW psW, hmul_inv, mul_one]
  have hmain : PowerSeries.C X * psTaylor1 psFbase =
      PowerSeries.C X * psFbase - PowerSeries.X * PowerSeries.derivative (Polynomial ℚ) psFbase +
        (PowerSeries.C X - 1) * PowerSeries.X * psFbase := by
    have h1 : psW * (PowerSeries.C X * psTaylor1 psFbase) =
        psW * (PowerSeries.C X * psFbase - PowerSeries.X * PowerSeries.derivative (Polynomial ℚ) psFbase +
          (PowerSeries.C X - 1) * PowerSeries.X * psFbase) := by
      rw [hrel]; linear_combination PowerSeries.C X * hT_mul_W
    have h2 := congrArg (fun S => invW * S) h1
    simp only [← mul_assoc, hinv_mul, one_mul] at h2
    exact h2
  have hc0 := congrArg (PowerSeries.coeff (n + 1)) hmain
  rw [PowerSeries.coeff_C_mul, map_add, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      show (PowerSeries.C X - 1) * PowerSeries.X * psFbase =
        PowerSeries.X * ((PowerSeries.C X - 1) * psFbase) by ring,
      PowerSeries.coeff_succ_X_mul] at hc0
  have hsub1 : (PowerSeries.coeff n) ((PowerSeries.C X - 1) * psFbase) = (X - 1) * Hp 0 n := by
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_C_mul]
    simp [psFbase]; ring
  have hcast : ((n : ℕ) + 1 : Polynomial ℚ) = C ((n : ℚ) + 1) := by simp [map_add, map_natCast, map_one]
  have hC1 : (PowerSeries.coeff (n + 1)) psFbase = Hp 0 (n + 1) := by simp [psFbase]
  have hC3 : (PowerSeries.coeff (n + 1)) (psTaylor1 psFbase) = taylor 1 (Hp 0 (n + 1)) := by
    simp [psTaylor1, psFbase, taylor1Hom_apply]
  rw [hC1, hC3, hsub1, hcast] at hc0
  have hc' : X * taylor 1 (Hp 0 (n + 1)) =
      (X - C ((n : ℚ) + 1)) * Hp 0 (n + 1) + (X - 1) * Hp 0 n := by linear_combination hc0
  have ht := congrArg (taylor ((n : ℚ) + 2)) hc'
  have htX : taylor ((n : ℚ) + 2) X = X + C ((n : ℚ) + 2) := by simp [taylor_apply]
  have htc : ∀ c : ℚ, taylor ((n : ℚ) + 2) (C c) = C c := fun c => by simp [taylor_apply]
  have ht1 : taylor ((n : ℚ) + 2) (taylor 1 (Hp 0 (n + 1))) = taylor 1 (Gp 0 (n + 1)) := by
    unfold Gp; rw [taylor_taylor_eq, taylor_taylor_eq]; congr 1; push_cast; ring
  have ht2 : taylor ((n : ℚ) + 2) (Hp 0 (n + 1)) = Gp 0 (n + 1) := by
    unfold Gp; congr 1; push_cast; ring
  have ht3 : taylor ((n : ℚ) + 2) (Hp 0 n) = taylor 1 (Gp 0 n) := by
    unfold Gp; rw [taylor_taylor_eq]; congr 1; push_cast; ring
  rw [taylor_apply (r := (n : ℚ) + 2) (f := X * taylor 1 (Hp 0 (n + 1))),
      taylor_apply (r := (n : ℚ) + 2) (f := (X - C ((n : ℚ) + 1)) * Hp 0 (n + 1) + (X - 1) * Hp 0 n),
      mul_comp, add_comp, mul_comp, mul_comp, sub_comp, sub_comp, one_comp, X_comp, C_comp] at ht
  rw [← taylor_apply, ← taylor_apply, ← taylor_apply, ht1, ht2, ht3] at ht
  have hs1 : X + C ((n : ℚ) + 2) - C ((n : ℚ) + 1) = X + 1 := by
    rw [add_sub_assoc, ← map_sub]; congr 1; ring_nf; simp
  have hs2 : X + C ((n : ℚ) + 2) - 1 = X + C ((n : ℚ) + 1) := by
    rw [show (1 : Polynomial ℚ) = C (1 : ℚ) by simp, add_sub_assoc, ← map_sub]; congr 2; ring
  rw [hs1, hs2] at ht; exact ht

private lemma poly_sum_comp {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (q : Polynomial ℚ) :
    (∑ i ∈ s, f i).comp q = ∑ i ∈ s, (f i).comp q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Polynomial.add_comp, ih]

private lemma base_unique_local (n : ℕ) (A : Polynomial ℚ)
    (h : (X + C ((n : ℚ) + 2)) * taylor 1 A = (X + 1) * A) : A = 0 := by
  by_contra hA
  set d := A.natDegree
  have hl : A.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hA
  have ht_coeff : ∀ s : ℕ, (taylor 1 A).coeff s = ∑ j ∈ Finset.Icc s d, (j.choose s : ℚ) * A.coeff j := by
    intro s
    have hcomp : taylor 1 A = ∑ i ∈ Finset.range (d + 1), C (A.coeff i) * (X + 1) ^ i := by
      rw [taylor_apply]
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow A]
      rw [poly_sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [mul_comp, C_comp, pow_comp, X_comp, map_one]
    rw [hcomp, finsetSum_coeff]
    have hterm : ∀ i ∈ Finset.range (d + 1),
        (C (A.coeff i) * (X + 1) ^ i).coeff s =
          if s ≤ i then (i.choose s : ℚ) * A.coeff i else 0 := by
      intro i _; rw [coeff_C_mul, add_pow, finsetSum_coeff]
      simp only [one_pow, mul_one]
      split_ifs with hsi
      · rw [Finset.sum_eq_single s]
        · simp [coeff_X_pow, mul_comm]
        · intro j _ hjs; rw [coeff_mul_natCast, coeff_X_pow, if_neg hjs.symm, zero_mul]
        · intro hs; exact absurd (Finset.mem_range.mpr (by omega)) hs
      · rw [Finset.sum_eq_zero fun j hj => by
          rw [Finset.mem_range] at hj
          rw [coeff_mul_natCast, coeff_X_pow, if_neg (by omega), zero_mul], mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  by_cases hd0 : d = 0
  · have hc := congrArg (fun p : Polynomial ℚ => p.coeff 0) h
    have hA0 : A = C (A.coeff 0) := eq_C_of_natDegree_eq_zero hd0
    rw [hA0] at hc; simp [taylor_apply] at hc
    have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
    have h0 : A.coeff 0 = 0 := (mul_eq_zero.mp (by linarith : ((n : ℚ) + 1) * A.coeff 0 = 0)).resolve_left hne
    rw [hA0, h0, map_zero] at hA; exact hA rfl
  · have hc := congrArg (fun p : Polynomial ℚ => p.coeff d) h
    rw [add_mul, add_mul, one_mul, coeff_add, coeff_add, coeff_C_mul] at hc
    have hXd : (X * taylor 1 A).coeff d = (taylor 1 A).coeff (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, coeff_X_mul]
    have hXAd : (X * A).coeff d = A.coeff (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, coeff_X_mul]
    rw [hXd, hXAd, ht_coeff d, ht_coeff (d - 1)] at hc
    have hs1 : ∑ j ∈ Finset.Icc d d, (j.choose d : ℚ) * A.coeff j = A.coeff d := by simp
    have hs2 : ∑ j ∈ Finset.Icc (d - 1) d, (j.choose (d - 1) : ℚ) * A.coeff j =
        A.coeff (d - 1) + (d : ℚ) * A.coeff d := by
      have hpair : Finset.Icc (d - 1) d = {d - 1, d} := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
      have hch : d.choose (d - 1) = d := by
        rw [← Nat.choose_symm (by omega : d - 1 ≤ d), show d - (d - 1) = 1 by omega, Nat.choose_one_right]
      rw [hpair, Finset.sum_pair (by omega), Nat.choose_self, hch]; simp
    rw [hs1, hs2] at hc
    have hpos : (0 : ℚ) < (n : ℚ) + 1 + (d : ℚ) := by positivity
    have h0 : A.coeff d = 0 := (mul_eq_zero.mp (by linarith : ((n : ℚ) + 1 + (d : ℚ)) * A.coeff d = 0)).resolve_left hpos.ne'
    exact hl (by rw [leadingCoeff]; exact h0)

private lemma g_eq_Gp (g : ℕ → ℕ → Polynomial ℚ)
    (hg00 : g 0 0 = 1)
    (hg0_rec : ∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (g 0 (n + 1)) =
      (X + 1) * g 0 (n + 1) + (X + C ((n : ℚ) + 1)) * taylor 1 (g 0 n))
    (hg_low : ∀ n p : ℕ, 2 * (p + 1) ≤ n + 1 →
      C (2 * ((n : ℚ) + 1 - 2 * (p : ℚ))) * g p (n + 1) +
        C ((p : ℚ) + 1) * g (p + 1) (n + 1) =
      (X + C (n : ℚ)) * taylor 1 (g p n)) :
    ∀ p k : ℕ, 2 * p ≤ k → g p k = Gp p k := by
  have h0 : ∀ k : ℕ, g 0 k = Gp 0 k := by
    intro k
    induction k with
    | zero => rw [hg00, Gp_zero_zero]
    | succ n ih =>
      have h1 := hg0_rec n
      have h2 := Gp_base_rec n
      rw [ih] at h1
      have hsub : (X + C ((n : ℚ) + 2)) * taylor 1 (g 0 (n + 1) - Gp 0 (n + 1)) =
          (X + 1) * (g 0 (n + 1) - Gp 0 (n + 1)) := by
        rw [map_sub]; linear_combination h1 - h2
      exact sub_eq_zero.mp (base_unique_local n _ hsub)
  intro p
  induction p with
  | zero => intro k _; exact h0 k
  | succ p ih =>
    intro k hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have h1 := hg_low n p hk
    have h2 := Gp_low p (n + 1) hk
    push_cast at h2
    rw [add_sub_cancel_right] at h2
    rw [ih (n + 1) (by omega), ih n (by omega)] at h1
    have hne : (C ((p : ℚ) + 1) : Polynomial ℚ) ≠ 0 := by rw [Ne, C_eq_zero]; positivity
    apply mul_left_cancel₀ hne
    linear_combination h1 - h2

/- Part 3: Unconditional positivity `0 < (Gp p k).coeff r` for `2 ≤ k, 1 ≤ p ≤ k / 2, r ≤ k - p` -/

private def phiT : ℕ → ℕ → ℚ := Nat.rec (fun _ => 0) fun m prev j =>
  if j = m + 1 then
    ((m + 1 : ℕ) : ℚ) / (((m + 1 : ℕ) : ℚ) + 1) -
      ∑ i ∈ Finset.Ico 1 (m + 1), prev i / ((m + 1 - i + 1 : ℕ) : ℚ)
  else prev j

private def phiQ (n : ℕ) : ℚ := if n = 0 then 0 else phiT n n / (n : ℚ)

private lemma phiT_eq {m j : ℕ} (hj : j ≤ m) : phiT m j = (j : ℚ) * phiQ j := by
  induction m with
  | zero =>
    have : j = 0 := by omega
    subst this; simp [phiT, phiQ]
  | succ m ih =>
    by_cases h : j = m + 1
    · subst h
      have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      simp only [phiQ, Nat.succ_ne_zero, ↓reduceIte]
      exact (mul_div_cancel₀ _ hne).symm
    · change (if j = m + 1 then _ else phiT m j) = (j : ℚ) * phiQ j
      rw [if_neg h]; exact ih (by omega)

private lemma phiQ_zero : phiQ 0 = 0 := rfl

private lemma phiQ_rec {n : ℕ} (hn : 1 ≤ n) :
    (n : ℚ) * phiQ n = (n : ℚ) / ((n : ℚ) + 1) -
      ∑ j ∈ Finset.Ico 1 n, (j : ℚ) * phiQ j / ((n - j + 1 : ℕ) : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hl : ((m + 1 : ℕ) : ℚ) * phiQ (m + 1) = phiT (m + 1) (m + 1) := by
    simp only [phiQ, Nat.succ_ne_zero, ↓reduceIte]
    exact mul_div_cancel₀ _ hne
  rw [hl]
  have hd : phiT (m + 1) (m + 1) =
      ((m + 1 : ℕ) : ℚ) / (((m + 1 : ℕ) : ℚ) + 1) -
        ∑ i ∈ Finset.Ico 1 (m + 1), phiT m i / ((m + 1 - i + 1 : ℕ) : ℚ) := by
    simp [phiT]
  rw [hd]; congr 1
  exact Finset.sum_congr rfl fun i hi => by
    rw [Finset.mem_Ico] at hi; rw [phiT_eq (by omega)]

private lemma real_tsum_pow_eq_zero {a : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ x : ℝ, 0 < x → x < δ → Summable (fun n => a n * x ^ n))
    (hz : ∀ x : ℝ, 0 < x → x < δ → ∑' n, a n * x ^ n = 0) :
    ∀ n : ℕ, a n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    set r : ℝ := δ / 2
    set r1 : ℝ := δ / 4
    have hr0 : 0 < r := by dsimp [r]; linarith
    have hrδ : r < δ := by dsimp [r]; linarith
    have hr10 : 0 < r1 := by dsimp [r1]; linarith
    have ht0 : Filter.Tendsto (fun m => a m * r ^ m) Filter.atTop (nhds 0) :=
      (hs r hr0 hrδ).tendsto_atTop_zero
    have hbd_ev : ∀ᶠ m in Filter.atTop, |a m * r ^ m| ≤ 1 := by
      have := ht0.abs; simp only [abs_zero] at this
      exact (this.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hbd_ev
    set C : ℝ := (∑ k ∈ Finset.range (N + 1), |a (n + 1 + k)| * r1 ^ k) + (2 : ℝ) / r ^ (n + 1)
    have hC0 : 0 ≤ C := by positivity
    have htail_bound : ∀ x : ℝ, 0 < x → x ≤ r1 → |∑' k, a (n + 1 + k) * x ^ k| ≤ C := by
      intro x hx0 hxr
      let f1 : ℕ → ℝ := fun k => if k < N + 1 then |a (n + 1 + k)| * r1 ^ k else 0
      let f2 : ℕ → ℝ := fun k => ((1 : ℝ) / r ^ (n + 1)) * (1 / 2 : ℝ) ^ k
      have hterm : ∀ k : ℕ, |a (n + 1 + k) * x ^ k| ≤ f1 k + f2 k := by
        intro k; rw [abs_mul, abs_of_pos (pow_pos hx0 k)]
        by_cases hk : k < N + 1
        · dsimp [f1, f2]; rw [if_pos hk]
          exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le hxr k) (abs_nonneg _))
            (le_add_of_nonneg_right (by positivity))
        · dsimp [f1, f2]; rw [if_neg hk, zero_add]
          have h1 := hN (n + 1 + k) (by omega)
          rw [abs_mul, abs_of_pos (pow_pos hr0 _)] at h1
          have hrr : r1 / r = 1 / 2 := by dsimp [r, r1]; field_simp [hδ.ne']; ring
          have heq : |a (n + 1 + k)| * r1 ^ k =
              (|a (n + 1 + k)| * r ^ (n + 1 + k)) / r ^ (n + 1) * (1 / 2 : ℝ) ^ k := by
            rw [pow_add]; field_simp [pow_ne_zero _ hr0.ne']; rw [mul_assoc, ← mul_pow]
            congr 2; dsimp only [r, r1]; ring
          calc |a (n + 1 + k)| * x ^ k
              ≤ |a (n + 1 + k)| * r1 ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le hxr k) (abs_nonneg _)
            _ = (|a (n + 1 + k)| * r ^ (n + 1 + k)) / r ^ (n + 1) * (1 / 2 : ℝ) ^ k := heq
            _ ≤ (1 / r ^ (n + 1)) * (1 / 2 : ℝ) ^ k := by gcongr
      have hs1 : Summable f1 := summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun k hk => by
        dsimp [f1]; rw [if_neg (by simpa [Finset.mem_range] using hk)]
      have hs2 : Summable f2 := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hnorm : Summable (fun k => |a (n + 1 + k) * x ^ k|) :=
        Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm (hs1.add hs2)
      calc |∑' k, a (n + 1 + k) * x ^ k|
          ≤ ∑' k, |a (n + 1 + k) * x ^ k| := by
              exact (norm_tsum_le_tsum_norm (f := fun k => a (n + 1 + k) * x ^ k) (by simpa [Real.norm_eq_abs] using hnorm))
        _ ≤ ∑' k, (f1 k + f2 k) := hnorm.tsum_le_tsum hterm (hs1.add hs2)
        _ = C := by
              rw [hs1.tsum_add hs2, tsum_eq_sum (s := Finset.range (N + 1)) fun k hk => by
                dsimp [f1]; rw [if_neg (by simpa [Finset.mem_range] using hk)]]
              rw [show ∑' k, f2 k = (2 : ℝ) / r ^ (n + 1) by
                dsimp [f2]; rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring]
              dsimp only [C]; congr 1
              exact Finset.sum_congr rfl fun k hk => by dsimp [f1]; rw [if_pos (Finset.mem_range.mp hk)]
    have hbound : ∀ x : ℝ, 0 < x → x ≤ r1 → |a n| ≤ x * C := by
      intro x hx0 hxr
      have hxδ : x < δ := by dsimp [r1] at hxr; linarith
      have hsplit := (hs x hx0 hxδ).sum_add_tsum_nat_add (n + 1)
      rw [hz x hx0 hxδ] at hsplit
      have hpref : ∑ i ∈ Finset.range (n + 1), a i * x ^ i = a n * x ^ n := by
        rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => by
          rw [ih i (Finset.mem_range.mp hi), zero_mul], zero_add]
      rw [hpref] at hsplit
      have hfac : ∑' k, a (k + (n + 1)) * x ^ (k + (n + 1)) =
          x ^ (n + 1) * ∑' k, a (n + 1 + k) * x ^ k := by
        rw [← tsum_mul_left]; congr 1; ext k; rw [add_comm k (n + 1), pow_add]; ring
      rw [hfac] at hsplit
      have hxeq : a n = -x * ∑' k, a (n + 1 + k) * x ^ k := by
        have hne : x ^ n ≠ 0 := by positivity
        have : x ^ n * (a n + x * ∑' k, a (n + 1 + k) * x ^ k) = 0 := by
          rw [pow_succ] at hsplit; linarith
        linarith [(mul_eq_zero.mp this).resolve_left hne]
      rw [hxeq, abs_mul, abs_neg, abs_of_pos hx0]
      exact mul_le_mul_of_nonneg_left (htail_bound x hx0 hxr) hx0.le
    by_contra hne
    have hpos : 0 < |a n| := abs_pos.mpr hne
    by_cases hC : C = 0
    · have := hbound r1 hr10 le_rfl; rw [hC, mul_zero] at this; linarith
    · have hCpos : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hC)
      set x : ℝ := min r1 (|a n| / (2 * C))
      have hxc : x * C ≤ |a n| / 2 := by
        calc x * C ≤ (|a n| / (2 * C)) * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hCpos.le
          _ = |a n| / 2 := by field_simp [hCpos.ne']
      linarith [hbound x (lt_min hr10 (by positivity)) (min_le_left _ _)]

private lemma phiQ_pos {n : ℕ} (hn : 1 ≤ n) : 0 < phiQ n := by
  let P : ℕ → ℝ → ℝ := fun m t => ∏ j ∈ Finset.Icc 1 m, (1 - t / (j : ℝ))
  let a : ℕ → ℝ := fun m => ∫ t in (0 : ℝ)..1, P m t
  have hP_cont : ∀ m : ℕ, Continuous (P m) := fun m => by unfold P; fun_prop
  have hP_nonneg : ∀ m : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ P m t := fun m t ht =>
    Finset.prod_nonneg fun j hj => by
      rw [Finset.mem_Icc] at hj
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
      have : t / (j : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (le_trans ht.2 hj1)
      linarith
  have hP_le1 : ∀ m : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, P m t ≤ 1 := fun m t ht =>
    Finset.prod_le_one (fun j hj => by
      rw [Finset.mem_Icc] at hj
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
      have : t / (j : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (le_trans ht.2 hj1)
      linarith)
      (fun j _ => by linarith [div_nonneg ht.1 (Nat.cast_nonneg (α := ℝ) j)])
  have ha_pos : ∀ m : ℕ, 0 < a m := fun m => by
    refine intervalIntegral.integral_pos zero_lt_one (hP_cont m).continuousOn
      (fun t ht => hP_nonneg m t ⟨ht.1.le, ht.2⟩) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    refine Finset.prod_pos fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
    linarith [(div_lt_one (by linarith : (0 : ℝ) < (j : ℝ))).mpr (by linarith : (1 / 2 : ℝ) < (j : ℝ))]
  have ha_le1 : ∀ m : ℕ, a m ≤ 1 := fun m => by
    calc a m ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
          intervalIntegral.integral_mono_on zero_le_one ((hP_cont m).intervalIntegrable 0 1)
            intervalIntegrable_const (fun t ht => hP_le1 m t ht)
      _ = 1 := by simp
  have ha_nonneg : ∀ m : ℕ, 0 ≤ a m := fun m => (ha_pos m).le
  have ha0 : a 0 = 1 := by simp [a, P]
  have hP_sum : ∀ (t w : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → |w| < 1 →
      HasSum (fun m : ℕ => P m t * w ^ m) ((1 - w) ^ (t - 1)) := by
    intro t w _ hw
    have hps := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := t - 1)).hasSum
      (y := -w) (by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by simpa [Real.norm_eq_abs] using hw))
    have hbin : HasSum (fun m : ℕ => Ring.choose (t - 1) m * (-w) ^ m) ((1 - w) ^ (t - 1)) := by
      refine (by simpa [sub_eq_add_neg] using hps : HasSum _ ((1 - w) ^ (t - 1))).congr_fun fun m => ?_
      have hc : (binomialSeries ℝ (t - 1)).coeff m = Ring.choose (t - 1) m := by
        simp [binomialSeries, FormalMultilinearSeries.coeff_ofScalars]
      rw [show t + -1 = t - 1 by ring, hc]; ring
    refine hbin.congr_fun fun m => ?_
    rw [show Ring.choose (t - 1) m * (-w) ^ m = (Ring.choose (t - 1) m * (-1) ^ m) * w ^ m by
      rw [show -w = (-1 : ℝ) * w by ring, mul_pow]; ring]
    congr 1
    induction m with
    | zero => simp [P]
    | succ m ih =>
      have hch : Ring.choose (t - 1) (m + 1) =
          Ring.choose (t - 1) m * ((t - 1 - (m : ℝ)) / ((m : ℝ) + 1)) := by
        have h1 := Ring.descPochhammer_eq_factorial_smul_choose (t - 1) (m + 1)
        have h0 := Ring.descPochhammer_eq_factorial_smul_choose (t - 1) m
        rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
            Polynomial.smeval_X, ← Polynomial.C_eq_natCast, Polynomial.smeval_C] at h1
        simp only [npow_one, npow_zero, zsmul_one, Int.cast_natCast, nsmul_eq_mul,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h1 h0
        rw [h0] at h1
        have hfne : (m.factorial : ℝ) ≠ 0 := by positivity
        have hne : ((m : ℝ) + 1) ≠ 0 := by positivity
        have h2 : (((m : ℝ) + 1) * Ring.choose (t - 1) (m + 1)) = Ring.choose (t - 1) m * (t - 1 - (m : ℝ)) := by
          have : (m.factorial : ℝ) * (((m : ℝ) + 1) * Ring.choose (t - 1) (m + 1)) = (m.factorial : ℝ) * (Ring.choose (t - 1) m * (t - 1 - (m : ℝ))) := by
            push_cast at h1; linarith
          exact mul_left_cancel₀ hfne this
        field_simp [hne]; linarith
      rw [hch, pow_succ, show P (m + 1) t = P m t * (1 - t / ((m : ℝ) + 1)) by
        unfold P; rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.prod_insert (by simp)]; push_cast; ring, ih]
      have hne : ((m : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne]; ring
  have hgen : ∀ w : ℝ, 0 < w → w < 1 / 2 →
      ∑' m : ℕ, a m * w ^ m = -w / ((1 - w) * Real.log (1 - w)) := by
    intro w hw0 hw1
    have hlog_neg : Real.log (1 - w) < 0 := Real.log_neg (by linarith) (by linarith)
    have hint_eq : ∫ t in (0 : ℝ)..1, (1 - w) ^ (t - 1) = -w / ((1 - w) * Real.log (1 - w)) := by
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => (1 - w) ^ (s - 1) / Real.log (1 - w)) ((1 - w) ^ (t - 1)) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ => s - 1) 1 t := (hasDerivAt_id t).sub_const 1
        have h2 : HasDerivAt (fun s : ℝ => (1 - w) ^ (s - 1))
            ((1 - w) ^ (t - 1) * Real.log (1 - w)) t := by
          simpa [mul_one, mul_comm] using h1.const_rpow (by linarith : 0 < 1 - w)
        simpa [mul_div_cancel_right₀ _ hlog_neg.ne] using h2.div_const (Real.log (1 - w))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Continuous.rpow continuous_const (continuous_id.sub continuous_const)
          (fun _ => Or.inl (by linarith : 1 - w ≠ 0))).intervalIntegrable 0 1)]
      simp only [sub_self, Real.rpow_zero, zero_sub, Real.rpow_neg_one]
      field_simp [(show 1 - w ≠ 0 by linarith), hlog_neg.ne]; ring
    rw [← hint_eq]
    have hsum_int : HasSum (fun m : ℕ => ∫ t in (0 : ℝ)..1, P m t * w ^ m)
        (∫ t in (0 : ℝ)..1, (1 - w) ^ (t - 1)) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun m _ => w ^ m)
        (fun m => ((hP_cont m).mul continuous_const).aestronglyMeasurable)
        (fun m => Filter.Eventually.of_forall fun t ht => by
          rw [Set.uIoc_of_le zero_le_one] at ht
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP_nonneg m t ⟨ht.1.le, ht.2⟩),
              abs_of_pos (pow_pos hw0 m)]
          exact mul_le_of_le_one_left (pow_pos hw0 m).le (hP_le1 m t ⟨ht.1.le, ht.2⟩))
        (Filter.Eventually.of_forall fun _ _ => summable_geometric_of_lt_one hw0.le (by linarith))
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun t ht => by
          rw [Set.uIoc_of_le zero_le_one] at ht
          exact hP_sum t w ⟨ht.1.le, ht.2⟩ (by rw [abs_of_pos hw0]; linarith))
    have hcongr : (fun m : ℕ => ∫ t in (0 : ℝ)..1, P m t * w ^ m) = (fun m : ℕ => a m * w ^ m) := by
      ext m; rw [intervalIntegral.integral_mul_const]
    rw [hcongr] at hsum_int; exact hsum_int.tsum_eq
  have hconv_eq : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), a j / ((m - j + 1 : ℕ) : ℝ) = 1 := by
    have hzero : ∀ w : ℝ, 0 < w → w < 1 / 2 →
        ∑' m : ℕ, ((∑ j ∈ Finset.range (m + 1), a j / ((m - j + 1 : ℕ) : ℝ)) - 1) * w ^ m = 0 := by
      intro w hw0 hw1
      have hsq : Summable (fun m : ℕ => (1 / ((m : ℝ) + 1)) * w ^ m) :=
        Summable.of_nonneg_of_le (fun _ => by positivity)
          (fun m => mul_le_of_le_one_left (pow_nonneg hw0.le m)
            ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])))
          (summable_geometric_of_lt_one hw0.le (by linarith))
      have hq_val : ∑' m : ℕ, (1 / ((m : ℝ) + 1)) * w ^ m = -Real.log (1 - w) / w := by
        have h1 : HasSum (fun m : ℕ => w ^ (m + 1) / ((m : ℝ) + 1)) (-Real.log (1 - w)) :=
          Real.hasSum_pow_div_log_of_abs_lt_one (x := w) (by rw [abs_of_pos hw0]; linarith)
        have h2 := h1.mul_left w⁻¹
        have h3 : (fun m : ℕ => w⁻¹ * (w ^ (m + 1) / ((m : ℝ) + 1))) =
            (fun m : ℕ => (1 / ((m : ℝ) + 1)) * w ^ m) := by
          ext m; rw [pow_succ]; field_simp [hw0.ne']
        rw [h3] at h2; rw [h2.tsum_eq]; field_simp [hw0.ne']
      have hsa : Summable (fun m : ℕ => a m * w ^ m) :=
        Summable.of_nonneg_of_le (fun m => mul_nonneg (ha_nonneg m) (pow_nonneg hw0.le m))
          (fun m => mul_le_of_le_one_left (pow_nonneg hw0.le m) (ha_le1 m))
          (summable_geometric_of_lt_one hw0.le (by linarith))
      have hsaN : Summable (fun m : ℕ => ‖a m * w ^ m‖) := by
        have heq : (fun m : ℕ => ‖a m * w ^ m‖) = (fun m : ℕ => a m * w ^ m) := by
          ext m; rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ha_nonneg m) (pow_nonneg hw0.le m))]
        rwa [heq]
      have hsqN : Summable (fun m : ℕ => ‖(1 / ((m : ℝ) + 1)) * w ^ m‖) := by
        have heq : (fun m : ℕ => ‖(1 / ((m : ℝ) + 1)) * w ^ m‖) = (fun m : ℕ => (1 / ((m : ℝ) + 1)) * w ^ m) := by
          ext m; rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (pow_nonneg hw0.le m))]
        rwa [heq]
      have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsaN hsqN
      have hlog_neg : Real.log (1 - w) < 0 := Real.log_neg (by linarith) (by linarith)
      rw [hgen w hw0 hw1, hq_val] at hprod
      have hlhs : -w / ((1 - w) * Real.log (1 - w)) * (-Real.log (1 - w) / w) = (1 - w)⁻¹ := by
        field_simp [hw0.ne', hlog_neg.ne, (show 1 - w ≠ 0 by linarith)]
      rw [hlhs, ← tsum_geometric_of_lt_one hw0.le (by linarith)] at hprod
      have hrw : ∀ m : ℕ, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m,
          (a x.1 * w ^ x.1) * ((1 / ((x.2 : ℝ) + 1)) * w ^ x.2) =
          (∑ j ∈ Finset.range (m + 1), a j / ((m - j + 1 : ℕ) : ℝ)) * w ^ m := by
        intro m; rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
          (a i * w ^ i) * ((1 / ((j : ℝ) + 1)) * w ^ j)), Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have : w ^ j * w ^ (m - j) = w ^ m := by rw [← pow_add]; congr 1; omega
        push_cast; rw [← this]; ring
      have hcs : Summable (fun m : ℕ => (∑ j ∈ Finset.range (m + 1), a j / ((m - j + 1 : ℕ) : ℝ)) * w ^ m) := by
        have hbd : ∀ m : ℕ, |∑ j ∈ Finset.range (m + 1), a j / ((m - j + 1 : ℕ) : ℝ)| ≤ (m : ℝ) + 1 := fun m => by
          calc |∑ j ∈ Finset.range (m + 1), a j / ((m - j + 1 : ℕ) : ℝ)|
              ≤ ∑ j ∈ Finset.range (m + 1), |a j / ((m - j + 1 : ℕ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ Finset.range (m + 1), (1 : ℝ) := Finset.sum_le_sum fun j _ => by
                rw [abs_div, abs_of_nonneg (ha_nonneg j), abs_of_pos (by positivity)]
                exact div_le_one_of_le₀ (le_trans (ha_le1 j) (by exact_mod_cast Nat.succ_pos (m - j))) (by positivity)
            _ = (m : ℝ) + 1 := by simp
        refine Summable.of_norm_bounded ((summable_pow_mul_geometric_of_norm_lt_one 1
            (by rw [Real.norm_eq_abs, abs_of_pos hw0]; linarith : ‖w‖ < 1)).add
          (summable_geometric_of_lt_one hw0.le (by linarith))) fun m => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hw0 m)]
        calc |∑ j ∈ Finset.range (m + 1), a j / ((m - j + 1 : ℕ) : ℝ)| * w ^ m
            ≤ ((m : ℝ) + 1) * w ^ m := by gcongr; exact hbd m
          _ = (m : ℝ) ^ 1 * w ^ m + w ^ m := by ring
      simp_rw [hrw] at hprod
      have hsub := hcs.tsum_sub (summable_geometric_of_lt_one hw0.le (by linarith))
      rw [← hprod, sub_self] at hsub
      rw [show (∑' m : ℕ, ((∑ j ∈ Finset.range (m + 1), a j / ((m - j + 1 : ℕ) : ℝ)) - 1) * w ^ m) = ∑' m : ℕ, ((∑ j ∈ Finset.range (m + 1), a j / ((m - j + 1 : ℕ) : ℝ)) * w ^ m - w ^ m) by congr 1; ext m; ring]; exact hsub
    have hsum_all : ∀ w : ℝ, 0 < w → w < 1 / 2 →
        Summable (fun m : ℕ => ((∑ j ∈ Finset.range (m + 1), a j / ((m - j + 1 : ℕ) : ℝ)) - 1) * w ^ m) := by
      intro w hw0 hw1
      have hbd : ∀ m : ℕ, |∑ j ∈ Finset.range (m + 1), a j / ((m - j + 1 : ℕ) : ℝ)| ≤ (m : ℝ) + 1 := fun m => by
        rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => div_nonneg (ha_nonneg j) (by positivity))]
        calc ∑ j ∈ Finset.range (m + 1), a j / ((m - j + 1 : ℕ) : ℝ)
            ≤ ∑ _ ∈ Finset.range (m + 1), (1 : ℝ) :=
              Finset.sum_le_sum fun j _ =>
                (div_le_one (by positivity)).mpr (le_trans (ha_le1 j) (by exact_mod_cast Nat.succ_pos _))
          _ = (m : ℝ) + 1 := by simp
      have hs1 : Summable (fun m : ℕ => ((m : ℝ) + 2) * w ^ m) := by
        have hg := summable_geometric_of_lt_one hw0.le (by linarith : w < 1)
        have hm := summable_pow_mul_geometric_of_norm_lt_one 1 (r := w)
          (by rw [Real.norm_eq_abs, abs_of_pos hw0]; linarith)
        exact (hm.add (hg.mul_left 2)).congr fun m => by simp; ring
      refine Summable.of_norm_bounded hs1 fun m => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hw0 m)]
      exact mul_le_mul_of_nonneg_right
        (by linarith [abs_sub (∑ j ∈ Finset.range (m + 1), a j / ((m - j + 1 : ℕ) : ℝ)) 1,
          hbd m, show |(1 : ℝ)| = 1 by norm_num]) (pow_pos hw0 m).le
    intro m; linarith [real_tsum_pow_eq_zero (by norm_num : (0 : ℝ) < 1 / 2) hsum_all hzero m]
  have heq : ∀ m : ℕ, 1 ≤ m → (m : ℝ) * (phiQ m : ℝ) = a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      have hrec : (m : ℝ) * (phiQ m : ℝ) = (m : ℝ) / ((m : ℝ) + 1) -
          ∑ j ∈ Finset.Ico 1 m, (j : ℝ) * (phiQ j : ℝ) / ((m - j + 1 : ℕ) : ℝ) := by
        have hq := congrArg (fun x : ℚ => (x : ℝ)) (phiQ_rec hm)
        simpa only [Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_add, Rat.cast_one,
          Rat.cast_natCast, Rat.cast_sum] using hq
      have hc := hconv_eq m
      have hsplit : ∑ j ∈ Finset.range (m + 1), a j / ((m - j + 1 : ℕ) : ℝ) =
          1 / ((m : ℝ) + 1) + (∑ j ∈ Finset.Ico 1 m, a j / ((m - j + 1 : ℕ) : ℝ)) + a m := by
        rw [Finset.sum_range_succ]
        have hr : Finset.range m = insert 0 (Finset.Ico 1 m) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hr, Finset.sum_insert (by simp), ha0]; simp
      rw [hsplit] at hc
      have hcongr : ∑ j ∈ Finset.Ico 1 m, (j : ℝ) * (phiQ j : ℝ) / ((m - j + 1 : ℕ) : ℝ) =
          ∑ j ∈ Finset.Ico 1 m, a j / ((m - j + 1 : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun j hj => by rw [Finset.mem_Ico] at hj; rw [ih j hj.2 hj.1]
      rw [hcongr] at hrec
      have hfrac : (m : ℝ) / ((m : ℝ) + 1) = 1 - 1 / ((m : ℝ) + 1) := by
        field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]; ring
      linarith
  have hreal : (0 : ℝ) < (phiQ n : ℝ) := by
    have h1 := heq n hn
    have h2 := ha_pos n
    have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    nlinarith
  exact_mod_cast hreal

/- Rectangle Cauchy integral proving `[w^n] (z^2 / (j^2 * pi^2 + z^2 / 4)) > 0` for `n ≥ 2, j ≥ 1`. -/

private noncomputable def Dj (j : ℕ) (v : ℝ) : ℝ :=
  let c : ℝ := 1 / (4 * (j : ℝ) ^ 2 * Real.pi ^ 2)
  (1 + c * (v ^ 2 - Real.pi ^ 2)) ^ 2 + (2 * c * Real.pi * v) ^ 2

private noncomputable def uj (j n : ℕ) : ℝ :=
  if n < 2 ∨ j = 0 then 0
  else (2 / ((j : ℝ) ^ 2 * Real.pi ^ 2)) *
    ∫ v in Set.Ioi (0 : ℝ), (v / Dj j v) *
      ((Real.exp ((n : ℝ) * v) - Real.exp v) / (1 + Real.exp v) ^ (n + 1))

private lemma Dj_ge (j : ℕ) (hj : 1 ≤ j) (v : ℝ) :
    (3 / 4 + v ^ 2 / (4 * (j : ℝ) ^ 2 * Real.pi ^ 2)) ^ 2 ≤ Dj j v := by
  unfold Dj
  set c : ℝ := 1 / (4 * (j : ℝ) ^ 2 * Real.pi ^ 2)
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hcpi : c * Real.pi ^ 2 ≤ 1 / 4 := by
    dsimp only [c]
    have : 1 / (4 * (j : ℝ) ^ 2 * Real.pi ^ 2) * Real.pi ^ 2 = 1 / (4 * (j : ℝ) ^ 2) := by
      field_simp [hpi.ne']
    rw [this]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hbase : 3 / 4 + c * v ^ 2 ≤ 1 + c * (v ^ 2 - Real.pi ^ 2) := by linarith
  have hnn : 0 ≤ 3 / 4 + c * v ^ 2 := by positivity
  have hsq : (3 / 4 + c * v ^ 2) ^ 2 ≤ (1 + c * (v ^ 2 - Real.pi ^ 2)) ^ 2 := by nlinarith
  rw [show v ^ 2 / (4 * (j : ℝ) ^ 2 * Real.pi ^ 2) = c * v ^ 2 by dsimp [c]; ring]
  linarith [sq_nonneg (2 * c * Real.pi * v)]

private lemma Dj_even (j : ℕ) (v : ℝ) : Dj j (-v) = Dj j v := by unfold Dj; ring

private lemma integral_mul_exp_neg_Ioi :
    MeasureTheory.IntegrableOn (fun v : ℝ => v * Real.exp (-v)) (Set.Ioi 0) ∧
    ∫ v in Set.Ioi (0 : ℝ), v * Real.exp (-v) = 1 := by
  have hderiv : ∀ v ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ => -(t + 1) * Real.exp (-t)) (v * Real.exp (-v)) v := by
    intro v _
    have h1 : HasDerivAt (fun t : ℝ => -(t + 1)) (-1) v := ((hasDerivAt_id v).add_const 1).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-v)) v := by
      simpa using (hasDerivAt_id v).neg.exp
    exact (h1.mul h2).congr_deriv (by ring)
  have hlimInf : Filter.Tendsto (fun t : ℝ => -(t + 1) * Real.exp (-t)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun t : ℝ => t * Real.exp (-t)) Filter.atTop (nhds 0) := by
      simpa [Real.rpow_one] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 one_pos
    have h2 : Filter.Tendsto (fun t : ℝ => Real.exp (-t)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
    have h3 : Filter.Tendsto (fun t : ℝ => -(t * Real.exp (-t) + Real.exp (-t))) Filter.atTop (nhds 0) := by
      simpa using (h1.add h2).neg
    exact h3.congr fun t => by ring
  have hcont : ContinuousWithinAt (fun t : ℝ => -(t + 1) * Real.exp (-t)) (Set.Ici 0) 0 :=
    (by fun_prop : Continuous (fun t : ℝ => -(t + 1) * Real.exp (-t))).continuousWithinAt
  have hderiv_ci : ∀ v ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -(t + 1) * Real.exp (-t)) (v * Real.exp (-v)) v := by
    intro v _
    have h1 : HasDerivAt (fun t : ℝ => -(t + 1)) (-1) v := ((hasDerivAt_id v).add_const 1).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-v)) v := by
      simpa using (hasDerivAt_id v).neg.exp
    exact (h1.mul h2).congr_deriv (by ring)
  have hint : MeasureTheory.IntegrableOn (fun v : ℝ => v * Real.exp (-v)) (Set.Ioi 0) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hcont (fun v hv => hderiv v hv)
      (fun v hv => mul_nonneg hv.le (Real.exp_pos _).le) hlimInf
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv_ci hint hlimInf
  exact ⟨hint, by simpa using hval⟩

private lemma uj_nonneg (j n : ℕ) : 0 ≤ uj j n := by
  unfold uj; split_ifs with h
  · exact le_rfl
  · push Not at h
    refine mul_nonneg (by positivity) (MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun v hv => ?_)
    have hv0 : 0 < v := hv
    have hD : 0 < Dj j v := lt_of_lt_of_le (by positivity) (Dj_ge j (by omega) v)
    have he : Real.exp v ≤ Real.exp ((n : ℝ) * v) := by
      apply Real.exp_le_exp.mpr
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith
    exact mul_nonneg (div_nonneg hv0.le hD.le) (div_nonneg (by linarith) (by positivity))

private lemma uj_le_bound (j n : ℕ) (hj : 1 ≤ j) :
    uj j n ≤ 4 / ((j : ℝ) ^ 2 * Real.pi ^ 2) := by
  unfold uj; split_ifs with h
  · positivity
  · push Not at h
    have ⟨hie, hval⟩ := integral_mul_exp_neg_Ioi
    have hdom : MeasureTheory.IntegrableOn (fun v : ℝ => (16 / 9 : ℝ) * (v * Real.exp (-v))) (Set.Ioi 0) :=
      hie.const_mul (16 / 9 : ℝ)
    have hpw : ∀ v ∈ Set.Ioi (0 : ℝ),
        ‖(v / Dj j v) * ((Real.exp ((n : ℝ) * v) - Real.exp v) / (1 + Real.exp v) ^ (n + 1))‖ ≤
        (16 / 9 : ℝ) * (v * Real.exp (-v)) := by
      intro v hv; have hv0 : 0 < v := hv
      have hD : (9 / 16 : ℝ) ≤ Dj j v := by
        have := Dj_ge j hj v
        have hnn : (0 : ℝ) ≤ v ^ 2 / (4 * (j : ℝ) ^ 2 * Real.pi ^ 2) := by positivity
        nlinarith
      have hDpos : 0 < Dj j v := by linarith
      have he1 : Real.exp v ≤ Real.exp ((n : ℝ) * v) := by
        apply Real.exp_le_exp.mpr
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        nlinarith
      have he2 : (Real.exp ((n : ℝ) * v) - Real.exp v) / (1 + Real.exp v) ^ (n + 1) ≤ Real.exp (-v) := by
        have hden : Real.exp (((n : ℝ) + 1) * v) ≤ (1 + Real.exp v) ^ (n + 1) := by
          rw [show ((n : ℝ) + 1) * v = ((n + 1 : ℕ) : ℝ) * v by push_cast; rfl, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (Real.exp_pos v).le (by linarith) (n + 1)
        calc (Real.exp ((n : ℝ) * v) - Real.exp v) / (1 + Real.exp v) ^ (n + 1)
            ≤ Real.exp ((n : ℝ) * v) / Real.exp (((n : ℝ) + 1) * v) :=
              div_le_div₀ (Real.exp_pos _).le (by linarith [Real.exp_pos v]) (Real.exp_pos _) hden
          _ = Real.exp (-v) := by rw [← Real.exp_sub]; congr 1; ring
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg hv0.le hDpos.le)
        (div_nonneg (by linarith) (by positivity)))]
      have hvd : v / Dj j v ≤ (16 / 9 : ℝ) * v := by
        have : (Dj j v)⁻¹ ≤ 16 / 9 := by
          rw [inv_le_comm₀ hDpos (by norm_num : (0 : ℝ) < 16 / 9)]; linarith
        calc v / Dj j v = (Dj j v)⁻¹ * v := by ring
          _ ≤ (16 / 9 : ℝ) * v := mul_le_mul_of_nonneg_right this hv0.le
      calc _ ≤ ((16 / 9 : ℝ) * v) * Real.exp (-v) :=
              mul_le_mul hvd he2 (div_nonneg (by linarith) (by positivity)) (by positivity)
        _ = (16 / 9 : ℝ) * (v * Real.exp (-v)) := by ring
    have hcont_f : Continuous (fun v : ℝ => (v / Dj j v) *
        ((Real.exp ((n : ℝ) * v) - Real.exp v) / (1 + Real.exp v) ^ (n + 1))) := by
      have hDne : ∀ v : ℝ, Dj j v ≠ 0 := fun v => (lt_of_lt_of_le (by positivity) (Dj_ge j hj v)).ne'
      have hcd : Continuous (Dj j) := by unfold Dj; fun_prop
      exact (continuous_id.div hcd hDne).mul
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub Real.continuous_exp).div
          ((continuous_const.add Real.continuous_exp).pow _) fun v => by positivity)
    have hint_f := MeasureTheory.Integrable.mono' hdom hcont_f.aestronglyMeasurable
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi hpw)
    have hint_bd : ∫ v in Set.Ioi (0 : ℝ), (v / Dj j v) *
        ((Real.exp ((n : ℝ) * v) - Real.exp v) / (1 + Real.exp v) ^ (n + 1)) ≤ 2 := by
      calc _ ≤ ∫ v in Set.Ioi (0 : ℝ), (16 / 9 : ℝ) * (v * Real.exp (-v)) :=
            MeasureTheory.setIntegral_mono_on hint_f hdom measurableSet_Ioi fun v hv =>
              (abs_le.mp (by simpa [Real.norm_eq_abs, abs_mul, abs_div] using hpw v hv)).2
        _ = (16 / 9 : ℝ) * ∫ v in Set.Ioi (0 : ℝ), v * Real.exp (-v) :=
            MeasureTheory.integral_const_mul _ _
        _ = 16 / 9 := by rw [hval, mul_one]
        _ ≤ 2 := by norm_num
    calc (2 / ((j : ℝ) ^ 2 * Real.pi ^ 2)) * _
        ≤ (2 / ((j : ℝ) ^ 2 * Real.pi ^ 2)) * 2 := mul_le_mul_of_nonneg_left hint_bd (by positivity)
      _ = 4 / ((j : ℝ) ^ 2 * Real.pi ^ 2) := by ring

private lemma rect_inv_tendsto (z0 : ℝ) :
    Filter.Tendsto (fun R : ℝ =>
      (∫ x : ℝ in -R..R, (1 : ℂ) / ((x : ℂ) + (-Real.pi : ℂ) * Complex.I - (z0 : ℂ))) -
      (∫ x : ℝ in -R..R, (1 : ℂ) / ((x : ℂ) + (Real.pi : ℂ) * Complex.I - (z0 : ℂ))) +
      Complex.I • (∫ y : ℝ in -Real.pi..Real.pi, (1 : ℂ) / ((R : ℂ) + (y : ℂ) * Complex.I - (z0 : ℂ))) -
      Complex.I • (∫ y : ℝ in -Real.pi..Real.pi, (1 : ℂ) / ((-R : ℂ) + (y : ℂ) * Complex.I - (z0 : ℂ))))
      Filter.atTop (nhds (2 * (Real.pi : ℂ) * Complex.I)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hbot_top : ∀ R : ℝ,
      (∫ x : ℝ in -R..R, (1 : ℂ) / ((x : ℂ) + (-Real.pi : ℂ) * Complex.I - (z0 : ℂ))) -
      (∫ x : ℝ in -R..R, (1 : ℂ) / ((x : ℂ) + (Real.pi : ℂ) * Complex.I - (z0 : ℂ))) =
      2 * Complex.I * ((Real.arctan ((R - z0) / Real.pi) - Real.arctan ((-R - z0) / Real.pi) : ℝ) : ℂ) := by
    intro R
    have hc1 : Continuous (fun x : ℝ => (1 : ℂ) / ((x : ℂ) + (-Real.pi : ℂ) * Complex.I - (z0 : ℂ))) :=
      continuous_const.div (by fun_prop) fun x h0 => by
        have := congrArg Complex.im h0; simp [hpi.ne'] at this
    have hc2 : Continuous (fun x : ℝ => (1 : ℂ) / ((x : ℂ) + (Real.pi : ℂ) * Complex.I - (z0 : ℂ))) :=
      continuous_const.div (by fun_prop) fun x h0 => by
        have := congrArg Complex.im h0; simp [hpi.ne'] at this
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    have hpt : ∀ x : ℝ,
        (1 : ℂ) / ((x : ℂ) + (-Real.pi : ℂ) * Complex.I - (z0 : ℂ)) -
        (1 : ℂ) / ((x : ℂ) + (Real.pi : ℂ) * Complex.I - (z0 : ℂ)) =
        2 * Complex.I * (((Real.pi / ((x - z0) ^ 2 + Real.pi ^ 2)) : ℝ) : ℂ) := by
      intro x
      have hne1 : (x : ℂ) + (-Real.pi : ℂ) * Complex.I - (z0 : ℂ) ≠ 0 := fun h0 => by
        have := congrArg Complex.im h0; simp [hpi.ne'] at this
      have hne2 : (x : ℂ) + (Real.pi : ℂ) * Complex.I - (z0 : ℂ) ≠ 0 := fun h0 => by
        have := congrArg Complex.im h0; simp [hpi.ne'] at this
      have hdn : (x - z0) ^ 2 + Real.pi ^ 2 ≠ 0 := by positivity
      have hprod : ((x : ℂ) + (-Real.pi : ℂ) * Complex.I - (z0 : ℂ)) *
          ((x : ℂ) + (Real.pi : ℂ) * Complex.I - (z0 : ℂ)) =
          (((x - z0) ^ 2 + Real.pi ^ 2 : ℝ) : ℂ) := by
        push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [div_sub_div _ _ hne1 hne2, hprod]
      push_cast; field_simp [show (((x - z0) ^ 2 + Real.pi ^ 2 : ℝ) : ℂ) ≠ 0 by exact_mod_cast hdn]; ring
    simp_rw [hpt, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    congr 2
    have hderiv : ∀ x ∈ Set.uIcc (-R) R,
        HasDerivAt (fun t : ℝ => Real.arctan ((t - z0) / Real.pi))
          (Real.pi / ((x - z0) ^ 2 + Real.pi ^ 2)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => (t - z0) / Real.pi) (1 / Real.pi) x := by
        simpa using ((hasDerivAt_id x).sub_const z0).div_const Real.pi
      refine ((Real.hasDerivAt_arctan ((x - z0) / Real.pi)).comp x h1).congr_deriv ?_
      have hdn : (x - z0) ^ 2 + Real.pi ^ 2 ≠ 0 := by positivity
      have hdn2 : 1 + ((x - z0) / Real.pi) ^ 2 ≠ 0 := by positivity
      field_simp [hpi.ne', hdn, hdn2]; ring
    have hcr : Continuous (fun x : ℝ => Real.pi / ((x - z0) ^ 2 + Real.pi ^ 2)) :=
      continuous_const.div (by fun_prop) fun x => by positivity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcr.intervalIntegrable _ _)]
  have hbt_lim : Filter.Tendsto (fun R : ℝ =>
      (∫ x : ℝ in -R..R, (1 : ℂ) / ((x : ℂ) + (-Real.pi : ℂ) * Complex.I - (z0 : ℂ))) -
      (∫ x : ℝ in -R..R, (1 : ℂ) / ((x : ℂ) + (Real.pi : ℂ) * Complex.I - (z0 : ℂ))))
      Filter.atTop (nhds (2 * (Real.pi : ℂ) * Complex.I)) := by
    simp_rw [hbot_top]
    have h1 : Filter.Tendsto (fun R : ℝ => Real.arctan ((R - z0) / Real.pi))
        Filter.atTop (nhds (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        (((Filter.tendsto_id.atTop_add (tendsto_const_nhds (x := -z0))).atTop_div_const hpi).congr fun R => by
          change (R + -z0) / Real.pi = (R - z0) / Real.pi; ring)
    have h2 : Filter.Tendsto (fun R : ℝ => Real.arctan ((-R - z0) / Real.pi))
        Filter.atTop (nhds (-(Real.pi / 2))) :=
      (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
        (((Filter.tendsto_neg_atTop_atBot.atBot_add (tendsto_const_nhds (x := -z0))).atBot_div_const hpi).congr fun R => by
          change (-R + -z0) / Real.pi = (-R - z0) / Real.pi; ring)
    have h3 : Filter.Tendsto (fun R : ℝ =>
        2 * Complex.I * ((Real.arctan ((R - z0) / Real.pi) - Real.arctan ((-R - z0) / Real.pi) : ℝ) : ℂ))
        Filter.atTop (nhds (2 * Complex.I * (((Real.pi / 2 - -(Real.pi / 2) : ℝ) : ℂ)))) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (h1.sub h2)).const_mul (2 * Complex.I)
    convert h3 using 2; push_cast; ring
  have hside_lim : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      Filter.Tendsto (fun R : ℝ =>
        ∫ y : ℝ in -Real.pi..Real.pi, (1 : ℂ) / (((sgn * R : ℝ) : ℂ) + (y : ℂ) * Complex.I - (z0 : ℂ)))
        Filter.atTop (nhds 0) := by
    intro sgn hsgn
    have hlim0 : Filter.Tendsto (fun R : ℝ => 2 * Real.pi / (R - |z0|)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((Filter.tendsto_id.atTop_add (tendsto_const_nhds (x := -|z0|))).congr fun R => by
          change R + -|z0| = R - |z0|; ring)
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [Filter.eventually_gt_atTop (|z0| + 1)] with R hR
    have hRpos : 0 < R := by linarith [abs_nonneg z0]
    have hpos : 0 < R - |z0| := by linarith
    have hbd : ∀ y ∈ Set.uIoc (-Real.pi) Real.pi,
        ‖(1 : ℂ) / (((sgn * R : ℝ) : ℂ) + (y : ℂ) * Complex.I - (z0 : ℂ))‖ ≤ (R - |z0|)⁻¹ := by
      intro y _
      rw [norm_div, norm_one, one_div]
      refine inv_anti₀ hpos ?_
      have hre : |(((sgn * R : ℝ) : ℂ) + (y : ℂ) * Complex.I - (z0 : ℂ)).re| = |sgn * R - z0| := by simp
      have hsr : |sgn * R| = R := by
        rcases hsgn with rfl | rfl <;> simp [abs_of_pos hRpos]
      exact le_trans (by linarith [abs_sub_abs_le_abs_sub (sgn * R) z0]) (hre ▸ Complex.abs_re_le_norm _)
    calc ‖∫ y : ℝ in -Real.pi..Real.pi, _‖
        ≤ (R - |z0|)⁻¹ * |Real.pi - (-Real.pi)| := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      _ = 2 * Real.pi / (R - |z0|) := by
          rw [show Real.pi - (-Real.pi) = 2 * Real.pi by ring, abs_of_pos (mul_pos two_pos hpi)]; ring
  have hr := (hside_lim 1 (Or.inl rfl)).const_smul Complex.I
  have hl := (hside_lim (-1) (Or.inr rfl)).const_smul Complex.I
  simpa [one_mul, neg_one_mul] using (hbt_lim.add hr).sub hl

private lemma hg_int_ker_integrable (j : ℕ) (hj : 1 ≤ j) (w' : ℝ) (hw' : |w'| < 1 / 2) :
    MeasureTheory.Integrable
      (fun x : ℝ => (2 * x / Dj j x) * (Real.exp (-x) / (1 + Real.exp (-x) - w'))) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  set c : ℝ := 1 / (4 * (j : ℝ) ^ 2 * Real.pi ^ 2)
  have hc_pos : 0 < c := by positivity
  have hcont : Continuous (fun x : ℝ => (2 * x / Dj j x) * (Real.exp (-x) / (1 + Real.exp (-x) - w'))) :=
    ((continuous_const.mul continuous_id).div (by unfold Dj; fun_prop) fun x =>
      (lt_of_lt_of_le (by positivity) (Dj_ge j hj x)).ne').mul
      (by fun_prop (disch := intro x; linarith [Real.exp_pos (-x), (abs_lt.mp hw').2]))
  have hdom : MeasureTheory.Integrable (fun x : ℝ => (8 / Real.sqrt c) * (1 + c * x ^ 2)⁻¹) := by
    have h1 : MeasureTheory.Integrable (fun t : ℝ => (1 + t ^ 2)⁻¹) := integrable_inv_one_add_sq
    refine ((h1.comp_mul_left' (Real.sqrt_pos.mpr hc_pos).ne').const_mul (8 / Real.sqrt c)).congr
      (Filter.Eventually.of_forall fun x => by simp [mul_pow, Real.sq_sqrt hc_pos.le])
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have hD_ge := Dj_ge j hj x
  have hD_pos : 0 < Dj j x := lt_of_lt_of_le (by positivity) hD_ge
  rw [show x ^ 2 / (4 * (j : ℝ) ^ 2 * Real.pi ^ 2) = c * x ^ 2 by dsimp [c]; ring] at hD_ge
  have hφ_le : Real.exp (-x) / (1 + Real.exp (-x) - w') ≤ 2 :=
    (div_le_iff₀ (by linarith [Real.exp_pos (-x), (abs_lt.mp hw').2])).mpr (by linarith [Real.exp_pos (-x), (abs_lt.mp hw').2])
  have hφ_nn : 0 ≤ Real.exp (-x) / (1 + Real.exp (-x) - w') :=
    div_nonneg (Real.exp_pos _).le (by linarith [Real.exp_pos (-x), (abs_lt.mp hw').2])
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hD_pos, abs_of_nonneg hφ_nn]
  have hsq : Real.sqrt c * |x| ≤ 1 + c * x ^ 2 := by
    have : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc_pos.le
    nlinarith [sq_nonneg (Real.sqrt c * |x| - 1), sq_abs x]
  have hD_lb : (1 / 2) * (1 + c * x ^ 2) ^ 2 ≤ Dj j x := by nlinarith [sq_nonneg (c * x ^ 2), show 0 ≤ c * x ^ 2 by positivity]
  have hfrac : 2 * |x| / Dj j x ≤ (4 / Real.sqrt c) * (1 + c * x ^ 2)⁻¹ := by
    rw [div_le_iff₀ hD_pos]
    have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
    have h1 : 2 * |x| ≤ (4 / Real.sqrt c) * ((1 / 2) * (1 + c * x ^ 2)) := by
      rw [show (4 / Real.sqrt c) * ((1 / 2) * (1 + c * x ^ 2)) = 2 * ((1 + c * x ^ 2) / Real.sqrt c) by ring]
      have : |x| ≤ (1 + c * x ^ 2) / Real.sqrt c := (le_div_iff₀ hsc).mpr (by linarith)
      linarith
    calc 2 * |x| ≤ (4 / Real.sqrt c) * ((1 / 2) * (1 + c * x ^ 2)) := h1
      _ = (4 / Real.sqrt c) * (1 + c * x ^ 2)⁻¹ * ((1 / 2) * (1 + c * x ^ 2) ^ 2) := by
          field_simp [(by positivity : 1 + c * x ^ 2 ≠ 0)]
      _ ≤ (4 / Real.sqrt c) * (1 + c * x ^ 2)⁻¹ * Dj j x :=
          mul_le_mul_of_nonneg_left hD_lb (by positivity)
  calc (2 * |x| / Dj j x) * (Real.exp (-x) / (1 + Real.exp (-x) - w'))
      ≤ ((4 / Real.sqrt c) * (1 + c * x ^ 2)⁻¹) * 2 :=
        mul_le_mul hfrac hφ_le hφ_nn (by positivity)
    _ = (8 / Real.sqrt c) * (1 + c * x ^ 2)⁻¹ := by ring

private lemma hg_int_vert_lim (c w' : ℝ) (hc_pos : 0 < c) (hw' : |w'| < 1 / 2)
    (hdenom_strip : ∀ ζ : ℂ, |ζ.im| ≤ Real.pi →
      3 / 4 + c * ζ.re ^ 2 ≤ ‖(1 : ℂ) + (c : ℂ) * ζ ^ 2‖)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    let g : ℂ → ℂ := fun ζ => -(c : ℂ)⁻¹ * ((1 : ℂ) + (c : ℂ) * ζ ^ 2)⁻¹
    let h : ℂ → ℂ := fun ζ => g ζ * (Complex.exp (-ζ) / (1 - Complex.exp (-ζ) - (w' : ℂ)))
    Filter.Tendsto (fun R : ℝ =>
      ∫ y : ℝ in -Real.pi..Real.pi, h (((sgn * R : ℝ) : ℂ) + (y : ℂ) * Complex.I))
      Filter.atTop (nhds 0) := by
  intro g h
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h1w'_gt : 1 / 2 < 1 - w' := by linarith [(abs_lt.mp hw').2]
  have h1w'_lt : 1 - w' < 3 / 2 := by linarith [(abs_lt.mp hw').1]
  have hlim0 : Filter.Tendsto (fun R : ℝ => 4 * Real.pi / (c * (3 / 4 + c * R ^ 2)))
      Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    have h1 : Filter.Tendsto (fun R : ℝ => R ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (by norm_num)
    exact Filter.Tendsto.const_mul_atTop hc_pos (tendsto_const_nhds.add_atTop (h1.const_mul_atTop hc_pos))
  refine squeeze_zero_norm' ?_ hlim0
  filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with R hR
  have hbd : ∀ y ∈ Set.uIoc (-Real.pi) Real.pi,
      ‖h (((sgn * R : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 2 / (c * (3 / 4 + c * R ^ 2)) := by
    intro y hy; rw [Set.uIoc_of_le (by linarith)] at hy
    set ζ : ℂ := ((sgn * R : ℝ) : ℂ) + (y : ℂ) * Complex.I
    have him : |ζ.im| ≤ Real.pi := by simpa [ζ] using abs_le.mpr ⟨hy.1.le, hy.2⟩
    have hD := hdenom_strip ζ him
    have hre2 : ζ.re ^ 2 = R ^ 2 := by
      dsimp [ζ]; simp; rcases hsgn with rfl | rfl <;> ring
    rw [hre2] at hD
    have hg_bd : ‖g ζ‖ ≤ 1 / (c * (3 / 4 + c * R ^ 2)) := by
      dsimp only [g]; rw [norm_mul, norm_neg, norm_inv, Complex.norm_of_nonneg hc_pos.le, norm_inv]
      calc c⁻¹ * ‖(1 : ℂ) + (c : ℂ) * ζ ^ 2‖⁻¹
          ≤ c⁻¹ * (3 / 4 + c * R ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hD) (by positivity)
        _ = 1 / (c * (3 / 4 + c * R ^ 2)) := by field_simp [hc_pos.ne']
    have hq_bd : ‖Complex.exp (-ζ) / (1 - Complex.exp (-ζ) - (w' : ℂ))‖ ≤ 2 := by
      rw [norm_div, Complex.norm_exp]
      have hre_e : (-ζ).re = -(sgn * R) := by simp [ζ]
      rw [hre_e]
      rcases hsgn with rfl | rfl
      · have he_lt : Real.exp (-R) < 1 / 4 := by
          have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h4 : (4 : ℝ) ≤ Real.exp 2 := by
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
          have h1 : (4 : ℝ) < Real.exp R := lt_of_le_of_lt h4 (Real.exp_lt_exp.mpr hR)
          rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos R) (by norm_num)]; linarith
        have hlb : 1 / 4 ≤ ‖1 - Complex.exp (-ζ) - (w' : ℂ)‖ := by
          have h1 : ‖((1 - w' : ℝ) : ℂ)‖ - ‖Complex.exp (-ζ)‖ ≤ ‖((1 - w' : ℝ) : ℂ) - Complex.exp (-ζ)‖ :=
            norm_sub_norm_le _ _
          rw [Complex.norm_of_nonneg (by linarith), Complex.norm_exp, hre_e, one_mul] at h1
          rw [show 1 - Complex.exp (-ζ) - (w' : ℂ) = ((1 - w' : ℝ) : ℂ) - Complex.exp (-ζ) by push_cast; ring]
          linarith
        rw [one_mul]; exact (div_le_iff₀ (by linarith)).mpr (by linarith)
      · have he_gt : 4 < Real.exp R := by
          have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h4 : (4 : ℝ) ≤ Real.exp 2 := by
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
          exact lt_of_le_of_lt h4 (Real.exp_lt_exp.mpr hR)
        have hlb : Real.exp R / 2 ≤ ‖1 - Complex.exp (-ζ) - (w' : ℂ)‖ := by
          have h1 : ‖Complex.exp (-ζ)‖ - ‖((1 - w' : ℝ) : ℂ)‖ ≤ ‖Complex.exp (-ζ) - ((1 - w' : ℝ) : ℂ)‖ :=
            norm_sub_norm_le _ _
          rw [Complex.norm_exp, hre_e, neg_one_mul, neg_neg, Complex.norm_of_nonneg (by linarith)] at h1
          rw [show 1 - Complex.exp (-ζ) - (w' : ℂ) = -(Complex.exp (-ζ) - ((1 - w' : ℝ) : ℂ)) by push_cast; ring, norm_neg]
          linarith
        rw [neg_one_mul, neg_neg]; exact (div_le_iff₀ (by linarith [Real.exp_pos R])).mpr (by linarith)
    rw [show h ζ = g ζ * (Complex.exp (-ζ) / (1 - Complex.exp (-ζ) - (w' : ℂ))) from rfl, norm_mul]
    calc ‖g ζ‖ * _ ≤ (1 / (c * (3 / 4 + c * R ^ 2))) * 2 := mul_le_mul hg_bd hq_bd (norm_nonneg _) (by positivity)
      _ = 2 / (c * (3 / 4 + c * R ^ 2)) := by ring
  calc ‖∫ y : ℝ in -Real.pi..Real.pi, _‖
      ≤ (2 / (c * (3 / 4 + c * R ^ 2))) * |Real.pi - (-Real.pi)| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbd
    _ = 4 * Real.pi / (c * (3 / 4 + c * R ^ 2)) := by rw [abs_of_pos (by linarith)]; ring

private lemma hg_int_eq (j : ℕ) (hj : 1 ≤ j) (w' : ℝ) (hw' : |w'| < 1 / 2) :
    let c : ℝ := 1 / (4 * (j : ℝ) ^ 2 * Real.pi ^ 2)
    let z' : ℝ := -Real.log (1 - w')
    (-1 / (c * (1 + c * z' ^ 2)) : ℝ) =
      ∫ x : ℝ, (2 * x / Dj j x) * (Real.exp (-x) / (1 + Real.exp (-x) - w')) := by
  intro c z'
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hc_pos : 0 < c := by positivity
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hdenom_strip : ∀ ζ : ℂ, |ζ.im| ≤ Real.pi →
      3 / 4 + c * ζ.re ^ 2 ≤ ‖(1 : ℂ) + (c : ℂ) * ζ ^ 2‖ := by
    intro ζ hζ
    have hre : ((1 : ℂ) + (c : ℂ) * ζ ^ 2).re = 1 + c * (ζ.re ^ 2 - ζ.im ^ 2) := by
      simp [sq, Complex.mul_re]
    have hcpi : c * Real.pi ^ 2 ≤ 1 / 4 := by
      dsimp only [c]
      rw [show 1 / (4 * (j : ℝ) ^ 2 * Real.pi ^ 2) * Real.pi ^ 2 = 1 / (4 * (j : ℝ) ^ 2) by
        field_simp [hpi.ne']]
      exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have him2 : ζ.im ^ 2 ≤ Real.pi ^ 2 := by nlinarith [abs_le.mp hζ]
    exact le_trans (by nlinarith) (hre ▸ Complex.re_le_norm _)
  have h1w'_gt : 1 / 2 < 1 - w' := by linarith [(abs_lt.mp hw').2]
  have h1w'_lt : 1 - w' < 3 / 2 := by linarith [(abs_lt.mp hw').1]
  set g : ℂ → ℂ := fun ζ => -(c : ℂ)⁻¹ * ((1 : ℂ) + (c : ℂ) * ζ ^ 2)⁻¹
  set h : ℂ → ℂ := fun ζ => g ζ * (Complex.exp (-ζ) / (1 - Complex.exp (-ζ) - (w' : ℂ)))
  set F : ℂ → ℂ := fun ζ =>
    if ζ = (z' : ℂ) then deriv g (z' : ℂ) - (1 / 2 : ℂ) * g (z' : ℂ)
    else h ζ - g (z' : ℂ) / (ζ - (z' : ℂ))
  have hpole_eq : ∀ ζ : ℂ, |ζ.im| ≤ Real.pi →
      1 - Complex.exp (-ζ) - (w' : ℂ) = 0 → ζ = (z' : ℂ) := by
    intro ζ hζ heq
    have hexp : Complex.exp (-ζ) = ((1 - w' : ℝ) : ℂ) := by push_cast; linear_combination -heq
    have him_eq : (-ζ).im = 0 := by
      have hsin : Real.sin (-ζ).im = 0 := by
        have := congrArg Complex.im hexp
        simp only [Complex.exp_im, Complex.ofReal_im] at this
        exact (mul_eq_zero.mp this).resolve_left (Real.exp_pos _).ne'
      have hcos : 0 < Real.cos (-ζ).im := by
        have := congrArg Complex.re hexp
        simp only [Complex.exp_re, Complex.ofReal_re] at this
        nlinarith [Real.exp_pos (-ζ).re]
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
      have hk0 : k = 0 := by
        by_contra hkne
        have habs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
        have hbig : Real.pi ≤ |(-ζ).im| := by rw [← hk, abs_mul, abs_of_pos hpi]; nlinarith
        have heqp : |(-ζ).im| = Real.pi := by simp at hbig ⊢; linarith
        have hk1 : k = 1 ∨ k = -1 := by
          have : |(k : ℝ)| = 1 := by rw [← hk, abs_mul, abs_of_pos hpi] at heqp; nlinarith
          exact (abs_eq (by norm_num)).mp (by exact_mod_cast this)
        rcases hk1 with rfl | rfl <;> rw [← hk] at hcos <;> simp at hcos <;> linarith
      subst hk0; simp at hk; simp [hk]
    have him0 : ζ.im = 0 := by simp at him_eq; exact him_eq
    have hre_eq : ζ.re = z' := by
      have := congrArg Complex.re hexp
      simp only [Complex.exp_re, him_eq, Real.cos_zero, mul_one, Complex.ofReal_re, Complex.neg_re] at this
      have := congrArg Real.log this; rw [Real.log_exp] at this; dsimp [z']; linarith
    exact Complex.ext hre_eq him0
  have hg_diff : ∀ ζ : ℂ, |ζ.im| ≤ Real.pi → DifferentiableAt ℂ g ζ := by
    intro ζ hζ
    have hne : (1 : ℂ) + (c : ℂ) * ζ ^ 2 ≠ 0 := by
      intro h0; have := hdenom_strip ζ hζ; rw [h0, norm_zero] at this
      linarith [show (0 : ℝ) < 3 / 4 + c * ζ.re ^ 2 by positivity]
    unfold g; fun_prop (disch := exact hne)
  have hF_cont_z' : ContinuousAt F (z' : ℂ) := by
    have hD_eq : ∀ ζ : ℂ, 1 - Complex.exp (-ζ) - (w' : ℂ) =
        Complex.exp (-ζ) * (Complex.exp (ζ - (z' : ℂ)) - 1) := by
      intro ζ
      have hez : Complex.exp (-(z' : ℂ)) = ((1 - w' : ℝ) : ℂ) := by
        rw [show -(z' : ℂ) = ((Real.log (1 - w') : ℝ) : ℂ) by dsimp [z']; push_cast; ring,
            ← Complex.ofReal_exp, Real.exp_log (by linarith)]
      rw [mul_sub, mul_one, ← Complex.exp_add, show -ζ + (ζ - (z' : ℂ)) = -(z' : ℂ) by ring, hez]
      push_cast; ring
    have hF_rw : ∀ᶠ ζ in nhdsWithin (z' : ℂ) {(z' : ℂ)}ᶜ,
        F ζ = ((g ζ - g (z' : ℂ)) / (ζ - (z' : ℂ))) * ((ζ - (z' : ℂ)) / (Complex.exp (ζ - (z' : ℂ)) - 1)) +
          g (z' : ℂ) * (((ζ - (z' : ℂ)) - (Complex.exp (ζ - (z' : ℂ)) - 1)) /
            ((ζ - (z' : ℂ)) * (Complex.exp (ζ - (z' : ℂ)) - 1))) := by
      have hopen : {ζ : ℂ | |ζ.im| < Real.pi} ∈ nhds (z' : ℂ) :=
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds (by simp [hpi])
      filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with ζ hζ hne
      have hDne : 1 - Complex.exp (-ζ) - (w' : ℂ) ≠ 0 := fun h0 => hne (hpole_eq ζ hζ.le h0)
      have hexp_ne : Complex.exp (ζ - (z' : ℂ)) - 1 ≠ 0 := by
        rw [hD_eq ζ] at hDne; exact right_ne_zero_of_mul hDne
      have hsub_ne : ζ - (z' : ℂ) ≠ 0 := sub_ne_zero.mpr hne
      have hh_eq : h ζ = g ζ / (Complex.exp (ζ - (z' : ℂ)) - 1) := by
        dsimp only [h]; rw [hD_eq ζ]; field_simp [Complex.exp_ne_zero (-ζ), hexp_ne]
      dsimp only [F]; rw [if_neg (show ζ ≠ (z' : ℂ) from hne), hh_eq]; field_simp [hsub_ne, hexp_ne]; ring
    have hlim_exp1 : Filter.Tendsto (fun ζ : ℂ => (Complex.exp (ζ - (z' : ℂ)) - 1) / (ζ - (z' : ℂ)))
        (nhdsWithin (z' : ℂ) {(z' : ℂ)}ᶜ) (nhds 1) := by
      have hd : HasDerivAt (fun ζ : ℂ => Complex.exp (ζ - (z' : ℂ))) 1 (z' : ℂ) := by
        simpa using ((hasDerivAt_id (z' : ℂ)).sub_const (z' : ℂ)).cexp
      have hs := hd.tendsto_slope
      refine hs.congr fun ζ => ?_
      rw [slope_def_field]; simp
    have hlim_inv : Filter.Tendsto (fun ζ : ℂ => (ζ - (z' : ℂ)) / (Complex.exp (ζ - (z' : ℂ)) - 1))
        (nhdsWithin (z' : ℂ) {(z' : ℂ)}ᶜ) (nhds 1) := by
      simpa [inv_div] using hlim_exp1.inv₀ one_ne_zero
    have hlim_g : Filter.Tendsto (fun ζ : ℂ => (g ζ - g (z' : ℂ)) / (ζ - (z' : ℂ)))
        (nhdsWithin (z' : ℂ) {(z' : ℂ)}ᶜ) (nhds (deriv g (z' : ℂ))) := by
      have hs := (hg_diff (z' : ℂ) (by simp [hpi.le])).hasDerivAt.tendsto_slope
      exact hs.congr fun ζ => slope_def_field g (z' : ℂ) ζ
    have hlim_half : Filter.Tendsto
        (fun ζ : ℂ => ((ζ - (z' : ℂ)) - (Complex.exp (ζ - (z' : ℂ)) - 1)) /
          ((ζ - (z' : ℂ)) * (Complex.exp (ζ - (z' : ℂ)) - 1)))
        (nhdsWithin (z' : ℂ) {(z' : ℂ)}ᶜ) (nhds (-1 / 2 : ℂ)) := by
      have hbd : ∀ u : ℂ, ‖u‖ ≤ 1 → ‖Complex.exp u - 1 - u - u ^ 2 / 2‖ ≤ ‖u‖ ^ 3 := by
        intro u hu
        have hexp_s := Complex.exp_bound (x := u) hu (n := 3) (by norm_num)
        have hsum : ∑ m ∈ Finset.range 3, u ^ m / (m.factorial : ℂ) = 1 + u + u ^ 2 / 2 := by
          simp [Finset.sum_range_succ]
        rw [hsum] at hexp_s
        calc ‖Complex.exp u - 1 - u - u ^ 2 / 2‖
            = ‖Complex.exp u - (1 + u + u ^ 2 / 2)‖ := by congr 1; ring
          _ ≤ ‖u‖ ^ 3 * ((3 : ℕ).succ / ((3 : ℕ).factorial * (3 : ℕ))) := hexp_s
          _ ≤ ‖u‖ ^ 3 * 1 := by gcongr; norm_num
          _ = ‖u‖ ^ 3 := mul_one _
      have hq_lim : Filter.Tendsto (fun ζ : ℂ => (Complex.exp (ζ - (z' : ℂ)) - 1 - (ζ - (z' : ℂ))) / (ζ - (z' : ℂ)) ^ 2)
          (nhdsWithin (z' : ℂ) {(z' : ℂ)}ᶜ) (nhds (1 / 2 : ℂ)) := by
        rw [Metric.tendsto_nhds]; intro ε hε
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (z' : ℂ) (lt_min zero_lt_one hε)),
          self_mem_nhdsWithin] with ζ hball hne
        rw [Metric.mem_ball, dist_eq_norm] at hball
        set u := ζ - (z' : ℂ)
        have hu_ne : u ≠ 0 := sub_ne_zero.mpr hne
        have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
        have hsub : (Complex.exp u - 1 - u) / u ^ 2 - 1 / 2 = (Complex.exp u - 1 - u - u ^ 2 / 2) / u ^ 2 := by
          field_simp [hu_ne]
        rw [dist_eq_norm, hsub, norm_div, norm_pow]
        calc _ ≤ ‖u‖ ^ 3 / ‖u‖ ^ 2 := div_le_div_of_nonneg_right (hbd u (lt_of_lt_of_le hball (min_le_left _ _)).le) (by positivity)
          _ = ‖u‖ := by field_simp [hu_pos.ne']
          _ < ε := lt_of_lt_of_le hball (min_le_right _ _)
      have hmul := (hq_lim.neg).mul hlim_inv
      rw [show -(1 / 2 : ℂ) * 1 = (-1 / 2 : ℂ) by ring] at hmul
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ζ hne
      have : ζ - (z' : ℂ) ≠ 0 := sub_ne_zero.mpr hne
      field_simp [this]; ring
    have hF_lim : Filter.Tendsto F (nhdsWithin (z' : ℂ) {(z' : ℂ)}ᶜ) (nhds (F (z' : ℂ))) := by
      have hcomb := (hlim_g.mul hlim_inv).add (hlim_half.const_mul (g (z' : ℂ)))
      rw [show F (z' : ℂ) = deriv g (z' : ℂ) * 1 + g (z' : ℂ) * (-1 / 2 : ℂ) by
        simp only [F, ↓reduceIte]; ring]
      exact hcomb.congr' (hF_rw.mono fun _ h => h.symm)
    exact continuousWithinAt_compl_self.mp hF_lim
  have hrect_zero : ∀ R : ℝ, |z'| + 1 < R →
      (∫ x : ℝ in -R..R, h (x + (-Real.pi) * Complex.I)) -
      (∫ x : ℝ in -R..R, h (x + Real.pi * Complex.I)) +
      Complex.I • (∫ y : ℝ in -Real.pi..Real.pi, h (R + y * Complex.I)) -
      Complex.I • (∫ y : ℝ in -Real.pi..Real.pi, h (-R + y * Complex.I)) =
      g (z' : ℂ) * ((∫ x : ℝ in -R..R, (1 : ℂ) / ((x : ℂ) + (-Real.pi : ℂ) * Complex.I - (z' : ℂ))) -
        (∫ x : ℝ in -R..R, (1 : ℂ) / ((x : ℂ) + (Real.pi : ℂ) * Complex.I - (z' : ℂ))) +
        Complex.I • (∫ y : ℝ in -Real.pi..Real.pi, (1 : ℂ) / ((R : ℂ) + (y : ℂ) * Complex.I - (z' : ℂ))) -
        Complex.I • (∫ y : ℝ in -Real.pi..Real.pi, (1 : ℂ) / ((-R : ℂ) + (y : ℂ) * Complex.I - (z' : ℂ)))) := by
    intro R hR
    have hne_bd : ∀ ζ : ℂ, |ζ.im| ≤ Real.pi → ζ ≠ (z' : ℂ) →
        1 - Complex.exp (-ζ) - (w' : ℂ) ≠ 0 ∧ ζ - (z' : ℂ) ≠ 0 :=
      fun ζ him hne => ⟨fun h0 => hne (hpole_eq ζ him h0), sub_ne_zero.mpr hne⟩
    have hc_rect : ContinuousOn F (Set.uIcc (-R) R ×ℂ Set.uIcc (-Real.pi) Real.pi) := by
      intro ζ hζ
      by_cases he : ζ = (z' : ℂ)
      · subst he; exact hF_cont_z'.continuousWithinAt
      · have him : |ζ.im| ≤ Real.pi := by
          have := hζ.2; rw [Set.uIcc_of_le (by linarith)] at this; exact abs_le.mpr this
        obtain ⟨hDne, hsub_ne⟩ := hne_bd ζ him he
        have hq : DifferentiableAt ℂ (fun ξ : ℂ => Complex.exp (-ξ) / (1 - Complex.exp (-ξ) - (w' : ℂ))) ζ :=
          (Complex.differentiableAt_exp.comp _ differentiableAt_id.neg).div
            ((differentiableAt_const 1).sub (Complex.differentiableAt_exp.comp _ differentiableAt_id.neg) |>.sub_const _) hDne
        have hd_at : DifferentiableAt ℂ (fun ξ => h ξ - g (z' : ℂ) / (ξ - (z' : ℂ))) ζ :=
          ((hg_diff ζ him).mul hq).sub ((differentiableAt_const _).div (differentiableAt_id.sub_const _) hsub_ne)
        exact (hd_at.continuousAt.congr ((eventually_ne_nhds he).mono fun ξ hξ => (if_neg hξ).symm)).continuousWithinAt
    have hd_rect : ∀ ζ ∈ (Set.Ioo (min (-R) R) (max (-R) R) ×ℂ
        Set.Ioo (min (-Real.pi) Real.pi) (max (-Real.pi) Real.pi)) \ {(z' : ℂ)},
        DifferentiableAt ℂ F ζ := by
      intro ζ hζ
      have him : |ζ.im| ≤ Real.pi := by
        have := hζ.1.2; rw [min_eq_left (by linarith), max_eq_right (by linarith)] at this
        exact abs_le.mpr ⟨this.1.le, this.2.le⟩
      obtain ⟨hDne, hsub_ne⟩ := hne_bd ζ him hζ.2
      have hq : DifferentiableAt ℂ (fun ξ : ℂ => Complex.exp (-ξ) / (1 - Complex.exp (-ξ) - (w' : ℂ))) ζ :=
        (Complex.differentiableAt_exp.comp _ differentiableAt_id.neg).div
          ((differentiableAt_const 1).sub (Complex.differentiableAt_exp.comp _ differentiableAt_id.neg) |>.sub_const _) hDne
      have hd_at : DifferentiableAt ℂ (fun ξ => h ξ - g (z' : ℂ) / (ξ - (z' : ℂ))) ζ :=
        ((hg_diff ζ him).mul hq).sub ((differentiableAt_const _).div (differentiableAt_id.sub_const _) hsub_ne)
      exact hd_at.congr_of_eventuallyEq ((eventually_ne_nhds hζ.2).mono fun ξ hξ => if_neg hξ)
    have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable F
      ((-R : ℂ) + (-Real.pi : ℂ) * Complex.I) ((R : ℂ) + (Real.pi : ℂ) * Complex.I)
      {(z' : ℂ)} (Set.countable_singleton _) (by simpa using hc_rect) (by simpa using hd_rect)
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero, Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im,
      zero_add, neg_zero] at h0
    have hF_edge : ∀ ζ : ℂ, |ζ.im| ≤ Real.pi → ζ ≠ (z' : ℂ) →
        F ζ = h ζ - g (z' : ℂ) * ((1 : ℂ) / (ζ - (z' : ℂ))) := by
      intro ζ _ hne; simp only [F, if_neg hne, mul_one_div]
    have hcont_h_horiz : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
        Continuous (fun x : ℝ => h ((x : ℂ) + ((sgn * Real.pi : ℝ) : ℂ) * Complex.I)) := by
      intro sgn hsgn
      have him : ∀ x : ℝ, |((x : ℂ) + ((sgn * Real.pi : ℝ) : ℂ) * Complex.I).im| = Real.pi := by
        intro x; simp; rcases hsgn with rfl | rfl <;> simp [abs_of_pos hpi]
      refine continuous_iff_continuousAt.mpr fun x => ?_
      have hne : (x : ℂ) + ((sgn * Real.pi : ℝ) : ℂ) * Complex.I ≠ (z' : ℂ) := fun he => by
        have := congrArg (fun ζ : ℂ => |ζ.im|) he; rw [him x] at this; simp at this
      obtain ⟨hDne, _⟩ := hne_bd _ (him x).le hne
      have hgd : DifferentiableAt ℂ g ((x : ℂ) + ((sgn * Real.pi : ℝ) : ℂ) * Complex.I) :=
        hg_diff _ (him x).le
      have hq : DifferentiableAt ℂ (fun ξ : ℂ => Complex.exp (-ξ) / (1 - Complex.exp (-ξ) - (w' : ℂ)))
          ((x : ℂ) + ((sgn * Real.pi : ℝ) : ℂ) * Complex.I) :=
        (Complex.differentiableAt_exp.comp _ differentiableAt_id.neg).div
          ((differentiableAt_const 1).sub (Complex.differentiableAt_exp.comp _ differentiableAt_id.neg) |>.sub_const _) hDne
      exact (hgd.mul hq).continuousAt.comp (f := fun t : ℝ => (t : ℂ) + ((sgn * Real.pi : ℝ) : ℂ) * Complex.I)
        (Complex.continuous_ofReal.continuousAt.add continuousAt_const)
    have hcont_i_horiz : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
        Continuous (fun x : ℝ => (1 : ℂ) / ((x : ℂ) + ((sgn * Real.pi : ℝ) : ℂ) * Complex.I - (z' : ℂ))) := by
      intro sgn hsgn
      refine continuous_const.div ((Complex.continuous_ofReal.add continuous_const).sub continuous_const) fun x h0 => ?_
      have := congrArg Complex.im h0; simp at this
      rcases hsgn with rfl | rfl <;> linarith
    have hcontOn_h_vert : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
        ContinuousOn (fun y : ℝ => h (((sgn * R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) (Set.uIcc (-Real.pi) Real.pi) := by
      intro sgn hsgn y hy
      rw [Set.uIcc_of_le (by linarith)] at hy
      have him : |(((sgn * R : ℝ) : ℂ) + (y : ℂ) * Complex.I).im| ≤ Real.pi := by
        simpa using abs_le.mpr hy
      have hne : ((sgn * R : ℝ) : ℂ) + (y : ℂ) * Complex.I ≠ (z' : ℂ) := fun he => by
        have := congrArg Complex.re he; simp at this
        rcases hsgn with rfl | rfl <;> linarith [le_abs_self z', neg_le_abs z']
      obtain ⟨hDne, _⟩ := hne_bd _ him hne
      have hq : DifferentiableAt ℂ (fun ξ : ℂ => Complex.exp (-ξ) / (1 - Complex.exp (-ξ) - (w' : ℂ)))
          (((sgn * R : ℝ) : ℂ) + (y : ℂ) * Complex.I) :=
        (Complex.differentiableAt_exp.comp _ differentiableAt_id.neg).div
          ((differentiableAt_const 1).sub (Complex.differentiableAt_exp.comp _ differentiableAt_id.neg) |>.sub_const _) hDne
      exact (((hg_diff _ him).mul hq).continuousAt.comp (f := fun t : ℝ => ((sgn * R : ℝ) : ℂ) + (t : ℂ) * Complex.I)
        (continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))).continuousWithinAt
    have hcont_i_vert : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
        Continuous (fun y : ℝ => (1 : ℂ) / (((sgn * R : ℝ) : ℂ) + (y : ℂ) * Complex.I - (z' : ℂ))) := by
      intro sgn hsgn
      refine continuous_const.div ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const) fun y h0 => ?_
      have := congrArg Complex.re h0; simp at this
      rcases hsgn with rfl | rfl <;> linarith [le_abs_self z', neg_le_abs z']
    have he1 : ∫ x : ℝ in -R..R, F (x + (-Real.pi) * Complex.I) =
        (∫ x : ℝ in -R..R, h (x + (-Real.pi) * Complex.I)) -
        g (z' : ℂ) * ∫ x : ℝ in -R..R, (1 : ℂ) / ((x : ℂ) + (-Real.pi : ℂ) * Complex.I - (z' : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub (by simpa using (hcont_h_horiz (-1) (Or.inr rfl)).intervalIntegrable _ _)
            (by simpa using ((hcont_i_horiz (-1) (Or.inr rfl)).const_mul _).intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun x _ => hF_edge _ (by simp [abs_of_pos hpi]) (fun he => by
        have := congrArg Complex.im he; simp at this)
    have he2 : ∫ x : ℝ in -R..R, F (x + Real.pi * Complex.I) =
        (∫ x : ℝ in -R..R, h (x + Real.pi * Complex.I)) -
        g (z' : ℂ) * ∫ x : ℝ in -R..R, (1 : ℂ) / ((x : ℂ) + (Real.pi : ℂ) * Complex.I - (z' : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub (by simpa using (hcont_h_horiz 1 (Or.inl rfl)).intervalIntegrable _ _)
            (by simpa using ((hcont_i_horiz 1 (Or.inl rfl)).const_mul _).intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun x _ => hF_edge _ (by simp [abs_of_pos hpi]) (fun he => by
        have := congrArg Complex.im he; simp at this)
    have he3 : ∫ y : ℝ in -Real.pi..Real.pi, F (R + y * Complex.I) =
        (∫ y : ℝ in -Real.pi..Real.pi, h (R + y * Complex.I)) -
        g (z' : ℂ) * ∫ y : ℝ in -Real.pi..Real.pi, (1 : ℂ) / ((R : ℂ) + (y : ℂ) * Complex.I - (z' : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub (by simpa using (hcontOn_h_vert 1 (Or.inl rfl)).intervalIntegrable)
            (by simpa using ((hcont_i_vert 1 (Or.inl rfl)).const_mul _).intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le (by linarith)] at hy
      exact hF_edge _ (by simpa using abs_le.mpr hy) (fun he => by
        have := congrArg Complex.re he; simp at this; linarith [le_abs_self z'])
    have he4 : ∫ y : ℝ in -Real.pi..Real.pi, F (-R + y * Complex.I) =
        (∫ y : ℝ in -Real.pi..Real.pi, h (-R + y * Complex.I)) -
        g (z' : ℂ) * ∫ y : ℝ in -Real.pi..Real.pi, (1 : ℂ) / ((-R : ℂ) + (y : ℂ) * Complex.I - (z' : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub (by simpa using (hcontOn_h_vert (-1) (Or.inr rfl)).intervalIntegrable)
            (by simpa using ((hcont_i_vert (-1) (Or.inr rfl)).const_mul _).intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le (by linarith)] at hy
      exact hF_edge _ (by simpa using abs_le.mpr hy) (fun he => by
        have := congrArg Complex.re he; simp at this; linarith [neg_le_abs z'])
    simp only [Complex.ofReal_neg] at h0; rw [he1, he2, he3, he4] at h0
    simp only [smul_eq_mul] at h0 ⊢
    linear_combination h0
  -- Fold horizontal edges: h(x - iπ) - h(x + iπ) = 2πi * (2x / Dj j x) * (e^{-x} / (1 + e^{-x} - w'))
  have hhoriz_pt : ∀ x : ℝ,
      h ((x : ℂ) + (-Real.pi : ℂ) * Complex.I) - h ((x : ℂ) + (Real.pi : ℂ) * Complex.I) =
      (2 * (Real.pi : ℂ) * Complex.I) *
        (((2 * x / Dj j x) * (Real.exp (-x) / (1 + Real.exp (-x) - w')) : ℝ) : ℂ) := by
    intro x
    have hexpm : Complex.exp (-((x : ℂ) + (-Real.pi : ℂ) * Complex.I)) = -((Real.exp (-x) : ℝ) : ℂ) := by
      rw [show -((x : ℂ) + (-Real.pi : ℂ) * Complex.I) = ((-x : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_pi_mul_I, Complex.ofReal_exp]; ring
    have hexpp : Complex.exp (-((x : ℂ) + (Real.pi : ℂ) * Complex.I)) = -((Real.exp (-x) : ℝ) : ℂ) := by
      rw [show -((x : ℂ) + (Real.pi : ℂ) * Complex.I) = ((-x : ℝ) : ℂ) - (Real.pi : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_sub, Complex.exp_pi_mul_I, Complex.ofReal_exp, div_neg, div_one]
    have hgm : (1 : ℂ) + (c : ℂ) * ((x : ℂ) + (-Real.pi : ℂ) * Complex.I) ^ 2 =
        ((1 + c * (x ^ 2 - Real.pi ^ 2) : ℝ) : ℂ) - ((2 * c * Real.pi * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hgp : (1 : ℂ) + (c : ℂ) * ((x : ℂ) + (Real.pi : ℂ) * Complex.I) ^ 2 =
        ((1 + c * (x ^ 2 - Real.pi ^ 2) : ℝ) : ℂ) + ((2 * c * Real.pi * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hDpos : 0 < Dj j x := lt_of_lt_of_le (by positivity) (Dj_ge j hj x)
    have hprod : (((1 + c * (x ^ 2 - Real.pi ^ 2) : ℝ) : ℂ) - ((2 * c * Real.pi * x : ℝ) : ℂ) * Complex.I) *
        (((1 + c * (x ^ 2 - Real.pi ^ 2) : ℝ) : ℂ) + ((2 * c * Real.pi * x : ℝ) : ℂ) * Complex.I) =
        ((Dj j x : ℝ) : ℂ) := by
      have hDj : Dj j x = (1 + c * (x ^ 2 - Real.pi ^ 2)) ^ 2 + (2 * c * Real.pi * x) ^ 2 := by
        dsimp only [Dj, c]
      rw [hDj]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hne_m : (1 : ℂ) + (c : ℂ) * ((x : ℂ) + (-Real.pi : ℂ) * Complex.I) ^ 2 ≠ 0 := by
      rw [hgm]; intro h0; rw [h0, zero_mul] at hprod
      exact hDpos.ne' (Complex.ofReal_injective hprod.symm)
    have hne_p : (1 : ℂ) + (c : ℂ) * ((x : ℂ) + (Real.pi : ℂ) * Complex.I) ^ 2 ≠ 0 := by
      rw [hgp]; intro h0; rw [h0, mul_zero] at hprod
      exact hDpos.ne' (Complex.ofReal_injective hprod.symm)
    have hden_pos : 0 < 1 + Real.exp (-x) - w' := by linarith [Real.exp_pos (-x)]
    dsimp only [h, g]
    rw [hexpm, hexpp, ← sub_mul]
    have hgd : -(c : ℂ)⁻¹ * ((1 : ℂ) + (c : ℂ) * ((x : ℂ) + (-Real.pi : ℂ) * Complex.I) ^ 2)⁻¹ -
        -(c : ℂ)⁻¹ * ((1 : ℂ) + (c : ℂ) * ((x : ℂ) + (Real.pi : ℂ) * Complex.I) ^ 2)⁻¹ =
        -(4 * (Real.pi : ℂ) * Complex.I * (x : ℂ) / (Dj j x : ℂ)) := by
      rw [← mul_sub, inv_sub_inv hne_m hne_p, hgm, hgp, hprod]
      have hDc : ((Dj j x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hDpos.ne'
      have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc_pos.ne'
      push_cast; field_simp [hDc, hcc]; ring
    rw [hgd]
    have hfr : -((Real.exp (-x) : ℝ) : ℂ) / (1 - -((Real.exp (-x) : ℝ) : ℂ) - (w' : ℂ)) =
        -(((Real.exp (-x) / (1 + Real.exp (-x) - w') : ℝ) : ℂ)) := by
      push_cast; rw [sub_neg_eq_add, neg_div]
    rw [hfr]; push_cast; ring
  have hker_int := hg_int_ker_integrable j hj w' hw'
  -- Wait: vertical edges of h → 0 as R → ∞!
  have hvert_lim := hg_int_vert_lim c w' hc_pos hw' hdenom_strip
  -- Finish hg_int by passing R → ∞! (Note: fix hdom constant above when assembling!)
  have hL_lim : Filter.Tendsto (fun R : ℝ =>
      (∫ x : ℝ in -R..R, h (x + (-Real.pi) * Complex.I)) -
      (∫ x : ℝ in -R..R, h (x + Real.pi * Complex.I)) +
      Complex.I • (∫ y : ℝ in -Real.pi..Real.pi, h (R + y * Complex.I)) -
      Complex.I • (∫ y : ℝ in -Real.pi..Real.pi, h (-R + y * Complex.I)))
      Filter.atTop
      (nhds ((2 * (Real.pi : ℂ) * Complex.I) *
        ((∫ x : ℝ, (2 * x / Dj j x) * (Real.exp (-x) / (1 + Real.exp (-x) - w')) : ℝ) : ℂ))) := by
    have hbt : Filter.Tendsto (fun R : ℝ =>
        (∫ x : ℝ in -R..R, h (x + (-Real.pi) * Complex.I)) -
        (∫ x : ℝ in -R..R, h (x + Real.pi * Complex.I)))
        Filter.atTop
        (nhds ((2 * (Real.pi : ℂ) * Complex.I) *
          ((∫ x : ℝ, (2 * x / Dj j x) * (Real.exp (-x) / (1 + Real.exp (-x) - w')) : ℝ) : ℂ))) := by
      have hc_horiz : ∀ sgn : ℝ, |sgn| = Real.pi →
          Continuous (fun x : ℝ => h ((x : ℂ) + (sgn : ℂ) * Complex.I)) := by
        intro sgn hsgn
        refine continuous_iff_continuousAt.mpr fun x => ?_
        have him : |((x : ℂ) + (sgn : ℂ) * Complex.I).im| ≤ Real.pi := by simp [hsgn]
        have hDne : 1 - Complex.exp (-((x : ℂ) + (sgn : ℂ) * Complex.I)) - (w' : ℂ) ≠ 0 := fun h0 => by
          have := congrArg (fun ζ : ℂ => |ζ.im|) (hpole_eq _ him h0); simp [hsgn, hpi.ne'] at this
        have hexp : DifferentiableAt ℂ (fun ξ : ℂ => Complex.exp (-ξ)) ((x : ℂ) + (sgn : ℂ) * Complex.I) :=
          Complex.differentiableAt_exp.comp _ differentiableAt_id.neg
        have hq := hexp.div (((differentiableAt_const 1).sub hexp).sub_const _) hDne
        exact ((hg_diff _ him).mul hq).continuousAt.comp (f := fun t : ℝ => (t : ℂ) + (sgn : ℂ) * Complex.I)
          (Complex.continuous_ofReal.continuousAt.add continuousAt_const)
      have hc1 : Continuous (fun x : ℝ => h ((x : ℂ) + -(Real.pi : ℂ) * Complex.I)) := by
        simpa only [Complex.ofReal_neg] using hc_horiz (-Real.pi) (by rw [abs_neg, abs_of_pos hpi])
      have hc2 := hc_horiz Real.pi (abs_of_pos hpi)
      have hrew : ∀ R : ℝ,
          (∫ x : ℝ in -R..R, h (x + (-Real.pi) * Complex.I)) -
          (∫ x : ℝ in -R..R, h (x + Real.pi * Complex.I)) =
          (2 * (Real.pi : ℂ) * Complex.I) *
            ((∫ x : ℝ in -R..R, (2 * x / Dj j x) * (Real.exp (-x) / (1 + Real.exp (-x) - w')) : ℝ) : ℂ) := by
        intro R
        rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
        simp_rw [hhoriz_pt, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
      simp_rw [hrew]
      have hint_t := MeasureTheory.intervalIntegral_tendsto_integral hker_int Filter.tendsto_neg_atTop_atBot Filter.tendsto_id
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hint_t).const_mul _
    simpa only [Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_one_mul, smul_zero, add_zero, sub_zero]
      using (hbt.add ((hvert_lim 1 (Or.inl rfl)).const_smul Complex.I)).sub
        ((hvert_lim (-1) (Or.inr rfl)).const_smul Complex.I)
  have hR_lim := (rect_inv_tendsto z').const_mul (g (z' : ℂ))
  have heq_ev : (fun R : ℝ =>
      (∫ x : ℝ in -R..R, h (x + (-Real.pi) * Complex.I)) -
      (∫ x : ℝ in -R..R, h (x + Real.pi * Complex.I)) +
      Complex.I • (∫ y : ℝ in -Real.pi..Real.pi, h (R + y * Complex.I)) -
      Complex.I • (∫ y : ℝ in -Real.pi..Real.pi, h (-R + y * Complex.I))) =ᶠ[Filter.atTop]
      (fun R : ℝ => g (z' : ℂ) *
        ((∫ x : ℝ in -R..R, (1 : ℂ) / ((x : ℂ) + (-Real.pi : ℂ) * Complex.I - (z' : ℂ))) -
        (∫ x : ℝ in -R..R, (1 : ℂ) / ((x : ℂ) + (Real.pi : ℂ) * Complex.I - (z' : ℂ))) +
        Complex.I • (∫ y : ℝ in -Real.pi..Real.pi, (1 : ℂ) / ((R : ℂ) + (y : ℂ) * Complex.I - (z' : ℂ))) -
        Complex.I • (∫ y : ℝ in -Real.pi..Real.pi, (1 : ℂ) / ((-R : ℂ) + (y : ℂ) * Complex.I - (z' : ℂ))))) :=
    (Filter.eventually_gt_atTop (|z'| + 1)).mono hrect_zero
  have heq_c := tendsto_nhds_unique (hL_lim.congr' heq_ev) hR_lim
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [hpi.ne', Complex.I_ne_zero]
  have hgz : g (z' : ℂ) = ((-1 / (c * (1 + c * z' ^ 2)) : ℝ) : ℂ) := by
    dsimp only [g]; push_cast; field_simp [(Complex.ofReal_ne_zero.mpr hc_pos.ne')]
  have heq_c' : (2 * (Real.pi : ℂ) * Complex.I) *
      ((∫ x : ℝ, (2 * x / Dj j x) * (Real.exp (-x) / (1 + Real.exp (-x) - w')) : ℝ) : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I) * ((-1 / (c * (1 + c * z' ^ 2)) : ℝ) : ℂ) := by
    rw [← hgz]; linear_combination heq_c
  exact (Complex.ofReal_injective (mul_left_cancel₀ h2pi_ne heq_c')).symm

private lemma uj_tsum_eq (j : ℕ) (hj : 1 ≤ j) (w : ℝ) (hw : |w| < 1 / 2) :
    let z : ℝ := -Real.log (1 - w)
    ∑' n : ℕ, uj j n * w ^ n = z ^ 2 / ((j : ℝ) ^ 2 * Real.pi ^ 2 + z ^ 2 / 4) := by
  intro z
  set c : ℝ := 1 / (4 * (j : ℝ) ^ 2 * Real.pi ^ 2)
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hc_pos : 0 < c := by positivity
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hdenom_strip : ∀ ζ : ℂ, |ζ.im| ≤ Real.pi →
      3 / 4 + c * ζ.re ^ 2 ≤ ‖(1 : ℂ) + (c : ℂ) * ζ ^ 2‖ := by
    intro ζ hζ
    have hre : ((1 : ℂ) + (c : ℂ) * ζ ^ 2).re = 1 + c * (ζ.re ^ 2 - ζ.im ^ 2) := by
      simp [sq, Complex.mul_re]
    have hcpi : c * Real.pi ^ 2 ≤ 1 / 4 := by
      dsimp only [c]
      rw [show 1 / (4 * (j : ℝ) ^ 2 * Real.pi ^ 2) * Real.pi ^ 2 = 1 / (4 * (j : ℝ) ^ 2) by
        field_simp [hpi.ne']]
      exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have him2 : ζ.im ^ 2 ≤ Real.pi ^ 2 := by nlinarith [abs_le.mp hζ]
    exact le_trans (by nlinarith) (hre ▸ Complex.re_le_norm _)
  have hg_int : ∀ w' : ℝ, |w'| < 1 / 2 →
      let z' : ℝ := -Real.log (1 - w')
      (-1 / (c * (1 + c * z' ^ 2)) : ℝ) =
        ∫ x : ℝ, (2 * x / Dj j x) * (Real.exp (-x) / (1 + Real.exp (-x) - w')) := hg_int_eq j hj
  -- Subtract w' = 0 from w' = w, expand geometric series in w, fold x < 0 into x > 0!
  have hw0 := hg_int 0 (by norm_num)
  simp only [sub_zero, Real.log_one, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero, mul_one] at hw0
  have hww := hg_int w hw
  have hL_diff : (1 / ((j : ℝ) ^ 2 * Real.pi ^ 2)) * ((-1 / (c * (1 + c * z ^ 2))) - (-1 / c)) =
      z ^ 2 / ((j : ℝ) ^ 2 * Real.pi ^ 2 + z ^ 2 / 4) := by
    have hc_eq : c = 1 / (4 * (j : ℝ) ^ 2 * Real.pi ^ 2) := rfl
    have hdn1 : 1 + c * z ^ 2 ≠ 0 := by positivity
    have hdn2 : (j : ℝ) ^ 2 * Real.pi ^ 2 + z ^ 2 / 4 ≠ 0 := by positivity
    rw [hc_eq] at hdn1 ⊢; field_simp [hpi.ne', (by positivity : (j : ℝ) ≠ 0), hdn1, hdn2]; ring
  have hker_int' : ∀ w' : ℝ, |w'| < 1 / 2 →
      MeasureTheory.Integrable (fun x : ℝ => (2 * x / Dj j x) * (Real.exp (-x) / (1 + Real.exp (-x) - w'))) := by
    intro w' hw'
    have h1w'_gt : 1 / 2 < 1 - w' := by linarith [(abs_lt.mp hw').2]
    have hcont : Continuous (fun x : ℝ => (2 * x / Dj j x) * (Real.exp (-x) / (1 + Real.exp (-x) - w'))) :=
      ((continuous_const.mul continuous_id).div (by unfold Dj; fun_prop) fun x =>
        (lt_of_lt_of_le (by positivity) (Dj_ge j hj x)).ne').mul
        (by fun_prop (disch := intro x; linarith [Real.exp_pos (-x)]))
    have hdom : MeasureTheory.Integrable (fun x : ℝ => (8 / Real.sqrt c) * (1 + c * x ^ 2)⁻¹) := by
      have h1 : MeasureTheory.Integrable (fun t : ℝ => (1 + t ^ 2)⁻¹) := integrable_inv_one_add_sq
      refine ((h1.comp_mul_left' (Real.sqrt_pos.mpr hc_pos).ne').const_mul (8 / Real.sqrt c)).congr
        (Filter.Eventually.of_forall fun x => by simp [mul_pow, Real.sq_sqrt hc_pos.le])
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    have hD_ge := Dj_ge j hj x
    have hD_pos : 0 < Dj j x := lt_of_lt_of_le (by positivity) hD_ge
    rw [show x ^ 2 / (4 * (j : ℝ) ^ 2 * Real.pi ^ 2) = c * x ^ 2 by dsimp [c]; ring] at hD_ge
    have hφ_le : Real.exp (-x) / (1 + Real.exp (-x) - w') ≤ 2 :=
      (div_le_iff₀ (by linarith [Real.exp_pos (-x)])).mpr (by linarith [Real.exp_pos (-x)])
    have hφ_nn : 0 ≤ Real.exp (-x) / (1 + Real.exp (-x) - w') :=
      div_nonneg (Real.exp_pos _).le (by linarith [Real.exp_pos (-x)])
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos hD_pos, abs_of_nonneg hφ_nn]
    have hsq : Real.sqrt c * |x| ≤ 1 + c * x ^ 2 := by
      have : (Real.sqrt c * |x| - 1) ^ 2 ≥ 0 := sq_nonneg _
      have : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc_pos.le
      nlinarith [sq_abs x]
    have hD_lb : (1 / 2) * (1 + c * x ^ 2) ^ 2 ≤ Dj j x := by nlinarith [sq_nonneg (c * x ^ 2), show 0 ≤ c * x ^ 2 by positivity]
    have hfrac : 2 * |x| / Dj j x ≤ (4 / Real.sqrt c) * (1 + c * x ^ 2)⁻¹ := by
      rw [div_le_iff₀ hD_pos]
      have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
      have h1 : 2 * |x| ≤ (4 / Real.sqrt c) * ((1 / 2) * (1 + c * x ^ 2)) := by
        rw [show (4 / Real.sqrt c) * ((1 / 2) * (1 + c * x ^ 2)) = 2 * ((1 + c * x ^ 2) / Real.sqrt c) by ring]
        have : |x| ≤ (1 + c * x ^ 2) / Real.sqrt c := (le_div_iff₀ hsc).mpr (by linarith)
        linarith
      calc 2 * |x| ≤ (4 / Real.sqrt c) * ((1 / 2) * (1 + c * x ^ 2)) := h1
        _ = (4 / Real.sqrt c) * (1 + c * x ^ 2)⁻¹ * ((1 / 2) * (1 + c * x ^ 2) ^ 2) := by
            field_simp [(by positivity : 1 + c * x ^ 2 ≠ 0)]
        _ ≤ (4 / Real.sqrt c) * (1 + c * x ^ 2)⁻¹ * Dj j x :=
            mul_le_mul_of_nonneg_left hD_lb (by positivity)
    calc (2 * |x| / Dj j x) * (Real.exp (-x) / (1 + Real.exp (-x) - w'))
        ≤ ((4 / Real.sqrt c) * (1 + c * x ^ 2)⁻¹) * 2 :=
          mul_le_mul hfrac hφ_le hφ_nn (by positivity)
      _ = (8 / Real.sqrt c) * (1 + c * x ^ 2)⁻¹ := by ring
  have hsub_int : (-1 / (c * (1 + c * z ^ 2))) - (-1 / c) =
      ∫ x : ℝ, (2 * x / Dj j x) * (w * Real.exp (-x) / ((1 + Real.exp (-x)) * (1 + Real.exp (-x) - w))) := by
    rw [hww, show (-1 / c : ℝ) = ∫ x : ℝ, (2 * x / Dj j x) * (Real.exp (-x) / (1 + Real.exp (-x) - 0)) by simpa using hw0, ← MeasureTheory.integral_sub (hker_int' w hw) (hker_int' 0 (by norm_num))]
    congr 1; ext x
    have h1 : 1 + Real.exp (-x) ≠ 0 := by positivity
    have h2 : 1 + Real.exp (-x) - w ≠ 0 := by linarith [Real.exp_pos (-x), (abs_lt.mp hw).2]
    field_simp [h1, h2]; ring
  rw [← hL_diff, hsub_int]
  -- Fold (-∞, 0) into (0, ∞) and expand geometric series in w!
  let ψ : ℝ → ℝ := fun x => (2 * x / Dj j x) * (w * Real.exp (-x) / ((1 + Real.exp (-x)) * (1 + Real.exp (-x) - w)))
  have hψ_int : MeasureTheory.Integrable ψ := by
    refine ((hker_int' w hw).sub (hker_int' 0 (by norm_num))).congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [ψ]
    have h1 : 1 + Real.exp (-x) ≠ 0 := by positivity
    have h2 : 1 + Real.exp (-x) - w ≠ 0 := by linarith [Real.exp_pos (-x), (abs_lt.mp hw).2]
    change (2 * x / Dj j x) * (Real.exp (-x) / (1 + Real.exp (-x) - w)) - (2 * x / Dj j x) * (Real.exp (-x) / (1 + Real.exp (-x) - 0)) = _
    rw [sub_zero]; field_simp [h1, h2]; ring
  have hfold : ∫ x : ℝ, ψ x = ∫ x in Set.Ioi (0 : ℝ), (ψ x + ψ (-x)) := by
    have hsplit := MeasureTheory.integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hψ_int
    have hcompl : ∫ x in (Set.Ioi (0 : ℝ))ᶜ, ψ x = ∫ x in Set.Ioi (0 : ℝ), ψ (-x) := by
      have hc0 := integral_comp_neg_Ioi (0 : ℝ) ψ
      rw [neg_zero] at hc0
      rw [Set.compl_Ioi, ← hc0]
    rw [← hsplit, hcompl, ← MeasureTheory.integral_add hψ_int.integrableOn hψ_int.comp_neg.integrableOn]
  have hgeom_pt : ∀ x : ℝ, 0 < x →
      HasSum (fun k : ℕ =>
        (2 * x / Dj j x) * ((Real.exp (((k + 2 : ℕ) : ℝ) * x) - Real.exp x) /
          (1 + Real.exp x) ^ (k + 3)) * w ^ (k + 2))
        (ψ x + ψ (-x)) := by
    intro x _
    have hs_pos : ∀ t : ℝ,
        HasSum (fun m : ℕ => Real.exp (-t) / (1 + Real.exp (-t)) ^ (m + 2) * w ^ (m + 1))
          (w * Real.exp (-t) / ((1 + Real.exp (-t)) * (1 + Real.exp (-t) - w))) := by
      intro t
      have hden_gt : 1 < 1 + Real.exp (-t) := by linarith [Real.exp_pos (-t)]
      have hden_pos : 0 < 1 + Real.exp (-t) := by linarith
      have hr : |w / (1 + Real.exp (-t))| < 1 := by
        rw [abs_div, abs_of_pos hden_pos]
        exact (div_lt_one hden_pos).mpr (by linarith [(abs_lt.mp hw).1, (abs_lt.mp hw).2])
      have hg := hasSum_geometric_of_norm_lt_one (ξ := w / (1 + Real.exp (-t))) (by rw [Real.norm_eq_abs]; exact hr)
      have hm := hg.mul_left (w * Real.exp (-t) / (1 + Real.exp (-t)) ^ 2)
      have h1 : 1 + Real.exp (-t) ≠ 0 := by positivity
      have h2 : 1 + Real.exp (-t) - w ≠ 0 := by linarith [Real.exp_pos (-t), (abs_lt.mp hw).2]
      have hsum_eq : w * Real.exp (-t) / (1 + Real.exp (-t)) ^ 2 * (1 - w / (1 + Real.exp (-t)))⁻¹ =
          w * Real.exp (-t) / ((1 + Real.exp (-t)) * (1 + Real.exp (-t) - w)) := by
        field_simp [h1, h2]
      rw [hsum_eq] at hm
      exact hm.congr_fun fun m => by
        rw [div_pow, show m + 2 = 2 + m by omega, pow_add, pow_succ w m]; field_simp [h1]
    have hdiff := (hs_pos x).sub (hs_pos (-x))
    rw [← hasSum_nat_add_iff' 1] at hdiff
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one, neg_neg] at hdiff
    have h0_eq : Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 - Real.exp x / (1 + Real.exp x) ^ 2 = 0 := by
      have hmul_eq : (1 + Real.exp (-x)) * Real.exp x = 1 + Real.exp x := by
        rw [add_mul, one_mul, ← Real.exp_add]; simp [add_comm]
      have h1 : Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 = Real.exp x / (1 + Real.exp x) ^ 2 := by
        have hp : Real.exp x ^ 2 ≠ 0 := by positivity
        rw [show Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 =
            (Real.exp (-x) * Real.exp x ^ 2) / ((1 + Real.exp (-x)) * Real.exp x) ^ 2 by
              rw [mul_pow]; field_simp [hp], hmul_eq]
        congr 1; rw [sq, ← mul_assoc, ← Real.exp_add]; simp
      linarith
    rw [show Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 * w - Real.exp x / (1 + Real.exp x) ^ 2 * w = 0 by
      linear_combination w * h0_eq, sub_zero] at hdiff
    have hm := hdiff.mul_left (2 * x / Dj j x)
    have hsum_eq : (2 * x / Dj j x) *
        (w * Real.exp (-x) / ((1 + Real.exp (-x)) * (1 + Real.exp (-x) - w)) -
          w * Real.exp x / ((1 + Real.exp x) * (1 + Real.exp x - w))) = ψ x + ψ (-x) := by
      dsimp only [ψ]; rw [Dj_even, neg_neg]; ring
    rw [hsum_eq] at hm
    refine hm.congr_fun fun k => ?_
    have hmul_eq : (1 + Real.exp (-x)) * Real.exp x = 1 + Real.exp x := by
      rw [add_mul, one_mul, ← Real.exp_add]; simp [add_comm]
    have hconv : Real.exp (-x) / (1 + Real.exp (-x)) ^ (k + 3) =
        Real.exp (((k + 2 : ℕ) : ℝ) * x) / (1 + Real.exp x) ^ (k + 3) := by
      have hp : Real.exp x ^ (k + 3) ≠ 0 := by positivity
      rw [show Real.exp (-x) / (1 + Real.exp (-x)) ^ (k + 3) =
          (Real.exp (-x) * Real.exp x ^ (k + 3)) / ((1 + Real.exp (-x)) * Real.exp x) ^ (k + 3) by
            rw [mul_pow]; field_simp [hp], hmul_eq]
      congr 1; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have hrew : Real.exp (-x) / (1 + Real.exp (-x)) ^ (k + 3) * w ^ (k + 2) -
        Real.exp x / (1 + Real.exp x) ^ (k + 3) * w ^ (k + 2) =
        ((Real.exp (((k + 2 : ℕ) : ℝ) * x) - Real.exp x) / (1 + Real.exp x) ^ (k + 3)) * w ^ (k + 2) := by
      rw [hconv, ← sub_mul, sub_div]
    rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega, hrew]; ring
  have hdom_k : ∀ k : ℕ, ∀ x ∈ Set.Ioi (0 : ℝ),
      ‖(2 * x / Dj j x) * ((Real.exp (((k + 2 : ℕ) : ℝ) * x) - Real.exp x) /
        (1 + Real.exp x) ^ (k + 3)) * w ^ (k + 2)‖ ≤
      ((32 / 9 : ℝ) * (x * Real.exp (-x))) * |w| ^ (k + 2) := by
    intro k x hx; have hx0 : 0 < x := hx
    have hD : (9 / 16 : ℝ) ≤ Dj j x := by
      have := Dj_ge j hj x
      nlinarith [show (0 : ℝ) ≤ x ^ 2 / (4 * (j : ℝ) ^ 2 * Real.pi ^ 2) by positivity]
    have hDpos : 0 < Dj j x := by linarith
    have he1 : Real.exp x ≤ Real.exp (((k + 2 : ℕ) : ℝ) * x) :=
      Real.exp_le_exp.mpr (by
        have hk1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos (k + 1))
        nlinarith)
    have he2 : (Real.exp (((k + 2 : ℕ) : ℝ) * x) - Real.exp x) / (1 + Real.exp x) ^ (k + 3) ≤ Real.exp (-x) := by
      have hden : Real.exp (((k + 3 : ℕ) : ℝ) * x) ≤ (1 + Real.exp x) ^ (k + 3) := by
        rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (Real.exp_pos x).le (by linarith) (k + 3)
      calc _ ≤ Real.exp (((k + 2 : ℕ) : ℝ) * x) / Real.exp (((k + 3 : ℕ) : ℝ) * x) :=
            div_le_div₀ (Real.exp_pos _).le (by linarith [Real.exp_pos x]) (Real.exp_pos _) hden
        _ = Real.exp (-x) := by rw [← Real.exp_sub]; congr 1; push_cast; ring
    have hvd : 2 * x / Dj j x ≤ (32 / 9 : ℝ) * x := by
      have : (Dj j x)⁻¹ ≤ 16 / 9 := by rw [inv_le_comm₀ hDpos (by norm_num : (0 : ℝ) < 16 / 9)]; linarith
      calc 2 * x / Dj j x = 2 * ((Dj j x)⁻¹ * x) := by ring
        _ ≤ 2 * ((16 / 9 : ℝ) * x) := by gcongr
        _ = (32 / 9 : ℝ) * x := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (mul_nonneg (div_nonneg (by linarith) hDpos.le)
      (div_nonneg (by linarith) (by positivity)))]
    exact mul_le_mul_of_nonneg_right (by
      calc _ ≤ ((32 / 9 : ℝ) * x) * Real.exp (-x) := mul_le_mul hvd he2 (div_nonneg (by linarith) (by positivity)) (by positivity)
        _ = _ := by ring) (by positivity)
  have hsum_int : HasSum (fun k : ℕ =>
      ∫ x in Set.Ioi (0 : ℝ),
        (2 * x / Dj j x) * ((Real.exp (((k + 2 : ℕ) : ℝ) * x) - Real.exp x) /
          (1 + Real.exp x) ^ (k + 3)) * w ^ (k + 2))
      (∫ x in Set.Ioi (0 : ℝ), (ψ x + ψ (-x))) := by
    refine MeasureTheory.hasSum_integral_of_dominated_convergence
      (fun k x => ((32 / 9 : ℝ) * (x * Real.exp (-x))) * |w| ^ (k + 2))
      (fun k => (by
        have hDne : ∀ x : ℝ, Dj j x ≠ 0 := fun x => (lt_of_lt_of_le (by positivity) (Dj_ge j hj x)).ne'
        have hcd : Continuous (Dj j) := by unfold Dj; fun_prop
        exact (((continuous_const.mul continuous_id).div hcd hDne).mul
          (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub Real.continuous_exp).div
            ((continuous_const.add Real.continuous_exp).pow (k + 3)) fun x => pow_ne_zero _ (show 1 + Real.exp x ≠ 0 by linarith [Real.exp_pos x]))).mul continuous_const : Continuous _).aestronglyMeasurable)
      (fun k => MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi (hdom_k k))
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun x _ =>
        ((summable_geometric_of_lt_one (abs_nonneg w) (by linarith)).comp_injective
          (fun a b h => by omega)).mul_left _)
      (by
        have ⟨hie, _⟩ := integral_mul_exp_neg_Ioi
        have heq : (fun x : ℝ => ∑' k : ℕ, ((32 / 9 : ℝ) * (x * Real.exp (-x))) * |w| ^ (k + 2)) =
            (fun x : ℝ => ((32 / 9 : ℝ) * ∑' k : ℕ, |w| ^ (k + 2)) * (x * Real.exp (-x))) := by
          ext x; rw [tsum_mul_left]; ring
        rw [heq]; exact hie.const_mul _)
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi hgeom_pt)
  rw [hfold, ← hsum_int.tsum_eq, ← tsum_mul_left]
  have hshift_eq : ∑' n : ℕ, uj j n * w ^ n = ∑' k : ℕ, uj j (k + 2) * w ^ (k + 2) := by
    have hsu : Summable (fun n : ℕ => uj j n * w ^ n) :=
      Summable.of_norm_bounded ((summable_geometric_of_lt_one (abs_nonneg w) (by linarith)).mul_left
        (4 / ((j : ℝ) ^ 2 * Real.pi ^ 2))) fun n => by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (uj_nonneg j n)]
          exact mul_le_mul_of_nonneg_right (uj_le_bound j n hj) (by positivity)
    have h0 : uj j 0 * w ^ 0 = 0 := by simp [uj]
    have h1 : uj j 1 * w ^ 1 = 0 := by simp [uj]
    rw [hsu.tsum_eq_zero_add, h0, zero_add, ((summable_nat_add_iff 1).mpr hsu).tsum_eq_zero_add,
        show (0 : ℕ) + 1 = 1 by rfl, h1, zero_add]
  rw [hshift_eq]
  congr 1; ext k
  rw [MeasureTheory.integral_mul_const]
  simp only [uj, show ¬(k + 2 < 2 ∨ j = 0) by omega, ↓reduceIte]
  rw [show ∫ x in Set.Ioi (0 : ℝ), (2 * x / Dj j x) *
      ((Real.exp (((k + 2 : ℕ) : ℝ) * x) - Real.exp x) / (1 + Real.exp x) ^ (k + 3)) =
      2 * ∫ x in Set.Ioi (0 : ℝ), (x / Dj j x) *
      ((Real.exp (((k + 2 : ℕ) : ℝ) * x) - Real.exp x) / (1 + Real.exp x) ^ (k + 3)) by
    rw [← MeasureTheory.integral_const_mul]; congr 1; ext x; ring]
  ring

/- Part 3b: `cot_series_rep'`, `PowerSeries` Lagrange inversion, and `Gp_coeff_pos` -/

private noncomputable def psE_R (a : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun k => a ^ k / (k.factorial : ℝ)

private noncomputable def psW_R : PowerSeries ℝ :=
  PowerSeries.mk fun k => (-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)

private noncomputable def psAz_R : PowerSeries ℝ :=
  PowerSeries.mk fun k =>
    if Even k then 1 / ((2 : ℝ) ^ k * ((k + 1).factorial : ℝ)) else 0

private lemma psE_R_deriv (a : ℝ) :
    PowerSeries.derivative ℝ (psE_R a) = PowerSeries.C a * psE_R a := by
  apply PowerSeries.ext; intro k; rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul]
  simp only [psE_R, PowerSeries.coeff_mk, Nat.factorial_succ]; push_cast
  have hne : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [pow_succ]; field_simp [hne]

private lemma psE_R_add (a b : ℝ) : psE_R (a + b) = psE_R a * psE_R b := by
  apply PowerSeries.ext; intro k; rw [PowerSeries.coeff_mul]; simp only [psE_R, PowerSeries.coeff_mk]
  rw [add_pow, Finset.sum_div, sum_anti_eq_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hch : (k.choose i : ℝ) * (i.factorial : ℝ) * ((k - i).factorial : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega)
  have hfi : (i.factorial : ℝ) ≠ 0 := by positivity
  have hfk : ((k - i).factorial : ℝ) ≠ 0 := by positivity
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hfi, hfk, hf]; linear_combination -a ^ i * b ^ (k - i) * hch.symm

private lemma psE_R_zero : psE_R 0 = 1 := by
  apply PowerSeries.ext; intro k; cases k <;> simp [psE_R, PowerSeries.coeff_one]

private lemma psX_mul_psW_R : PowerSeries.X * psW_R = 1 - psE_R (-1) := by
  apply PowerSeries.ext; intro k; cases k with
  | zero => simp [psE_R, psW_R]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero k)]
    simp [psE_R, psW_R, pow_succ]; ring

private lemma psX_mul_dW_R :
    PowerSeries.X * PowerSeries.derivative ℝ psW_R = psE_R (-1) - psW_R := by
  have h := congrArg (PowerSeries.derivative ℝ) psX_mul_psW_R
  rw [Derivation.leibniz, PowerSeries.derivative_X, map_sub,
      PowerSeries.derivative_one, psE_R_deriv] at h
  simp only [one_mul, smul_eq_mul, map_neg, map_one, neg_mul, zero_sub, neg_neg] at h
  linear_combination h

private lemma psW_R_isUnit : IsUnit psW_R := by
  rw [PowerSeries.isUnit_iff_constantCoeff]; simp [psW_R, PowerSeries.constantCoeff_mk]

private lemma hasSubst_w : PowerSeries.HasSubst (1 - psE_R (-1)) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [psE_R])

private lemma ps_subst_one {a : PowerSeries ℝ} (ha : PowerSeries.HasSubst a) :
    (1 : PowerSeries ℝ).subst a = 1 := by
  simpa using PowerSeries.subst_coe (R := ℝ) ha (1 : Polynomial ℝ)

private lemma ps_subst_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℝ)
    {a : PowerSeries ℝ} (ha : PowerSeries.HasSubst a) :
    (∑ i ∈ s, f i).subst a = ∑ i ∈ s, (f i).subst a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [show (0 : PowerSeries ℝ) = PowerSeries.C (0 : ℝ) from (map_zero (PowerSeries.C : ℝ →+* PowerSeries ℝ)).symm, PowerSeries.subst_C]; simp only [map_zero]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, PowerSeries.subst_add ha, ih]

private lemma lagrange_basis (k j : ℕ) (hjk : j ≤ k) :
    let uW := psW_R_isUnit.unit
    PowerSeries.coeff k (psE_R (-1) * ((↑(uW⁻¹) : PowerSeries ℝ) ^ (k + 1)) * (1 - psE_R (-1)) ^ j) =
      if j = k then 1 else 0 := by
  intro uW
  have hW_eq : (uW : PowerSeries ℝ) = psW_R := rfl
  have hW_inv : psW_R * (↑(uW⁻¹) : PowerSeries ℝ) = 1 := by
    rw [← hW_eq]; exact Units.mul_inv uW
  have hpow : (1 - psE_R (-1)) ^ j = PowerSeries.X ^ j * psW_R ^ j := by
    rw [← psX_mul_psW_R, mul_pow]
  rw [hpow]
  have hcancel : (↑(uW⁻¹) : PowerSeries ℝ) ^ (k + 1) * psW_R ^ j = (↑(uW⁻¹) : PowerSeries ℝ) ^ (k + 1 - j) := by
    conv_lhs => rw [show k + 1 = (k + 1 - j) + j by omega, pow_add]
    rw [mul_assoc, ← mul_pow, mul_comm (↑(uW⁻¹) : PowerSeries ℝ), hW_inv, one_pow, mul_one]
  have hrew : psE_R (-1) * ((↑(uW⁻¹) : PowerSeries ℝ) ^ (k + 1)) * (PowerSeries.X ^ j * psW_R ^ j) =
      PowerSeries.X ^ j * (psE_R (-1) * ((↑(uW⁻¹) : PowerSeries ℝ) ^ (k + 1 - j))) := by
    linear_combination psE_R (-1) * PowerSeries.X ^ j * hcancel
  rw [hrew, PowerSeries.coeff_X_pow_mul']
  rw [if_pos hjk]
  set m : ℕ := k - j
  have hm_eq : k + 1 - j = m + 1 := by omega
  rw [hm_eq]
  by_cases hm0 : m = 0
  · rw [hm0]
    have hjk' : j = k := by omega
    subst hjk'
    simp only [↓reduceIte, zero_add, pow_one, PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
    have h0e : PowerSeries.constantCoeff (psE_R (-1)) = 1 := by simp [psE_R]
    have h0i : PowerSeries.constantCoeff (↑(uW⁻¹) : PowerSeries ℝ) = 1 := by
      have := congrArg PowerSeries.constantCoeff hW_inv
      rw [map_mul, show PowerSeries.constantCoeff psW_R = 1 by simp [psW_R], one_mul, map_one] at this
      exact this
    rw [h0e, h0i, one_mul]
  · have hne : j ≠ k := by omega
    rw [if_neg hne]
    -- Key 2-line identity: X * d(uW^{-m}) - m * uW^{-m} = -m * E_{-1} * uW^{-(m+1)}!
    set B : PowerSeries ℝ := (↑(uW⁻¹) : PowerSeries ℝ) ^ m
    have hB_id : PowerSeries.X * PowerSeries.derivative ℝ B - (m : ℝ) • B =
        -((m : ℝ) • (psE_R (-1) * (↑(uW⁻¹) : PowerSeries ℝ) ^ (m + 1))) := by
      have hdB : PowerSeries.derivative ℝ B =
          (m : ℝ) • ((↑(uW⁻¹) : PowerSeries ℝ) ^ (m - 1) * PowerSeries.derivative ℝ (↑(uW⁻¹) : PowerSeries ℝ)) := by
        dsimp only [B]; rw [psDeriv_pow]
      have hdi := psDeriv_inv_unit uW
      rw [hW_eq] at hdi
      rw [hdB, hdi]
      have hB1 : (↑(uW⁻¹) : PowerSeries ℝ) ^ (m - 1) * (↑(uW⁻¹) : PowerSeries ℝ) ^ 2 =
          (↑(uW⁻¹) : PowerSeries ℝ) ^ (m + 1) := by
        rw [← pow_add]; congr 1; omega
      have hBm : (↑(uW⁻¹) : PowerSeries ℝ) ^ (m + 1) * psW_R = B := by
        dsimp only [B]; rw [pow_succ, mul_assoc, mul_comm (↑(uW⁻¹) : PowerSeries ℝ), hW_inv, mul_one]
      have hX := psX_mul_dW_R
      calc PowerSeries.X * ((m : ℝ) • ((↑(uW⁻¹) : PowerSeries ℝ) ^ (m - 1) *
              (-(↑(uW⁻¹) : PowerSeries ℝ) ^ 2 * PowerSeries.derivative ℝ psW_R))) - (m : ℝ) • B
          = -((m : ℝ) • ((↑(uW⁻¹) : PowerSeries ℝ) ^ (m + 1) * (PowerSeries.X * PowerSeries.derivative ℝ psW_R))) -
              (m : ℝ) • B := by
                rw [show (↑(uW⁻¹) : PowerSeries ℝ) ^ (m - 1) * (-(↑(uW⁻¹) : PowerSeries ℝ) ^ 2 * PowerSeries.derivative ℝ psW_R) =
                    -((↑(uW⁻¹) : PowerSeries ℝ) ^ (m + 1) * PowerSeries.derivative ℝ psW_R) by
                      linear_combination -PowerSeries.derivative ℝ psW_R * hB1]
                simp [smul_eq_mul, Algebra.smul_def]; ring
        _ = -((m : ℝ) • ((↑(uW⁻¹) : PowerSeries ℝ) ^ (m + 1) * (psE_R (-1) - psW_R))) - (m : ℝ) • B := by
                rw [hX]
        _ = -((m : ℝ) • (psE_R (-1) * (↑(uW⁻¹) : PowerSeries ℝ) ^ (m + 1))) := by
                simp only [mul_sub, hBm, smul_eq_mul, Algebra.smul_def]; ring
    have hc := congrArg (PowerSeries.coeff m) hB_id
    rw [map_sub, map_neg, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
        show PowerSeries.coeff m (PowerSeries.X * PowerSeries.derivative ℝ B) =
          PowerSeries.coeff (m - 1) (PowerSeries.derivative ℝ B) by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, PowerSeries.coeff_succ_X_mul],
        PowerSeries.coeff_derivative,
        show m - 1 + 1 = m by omega,
        show (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) by exact_mod_cast (show (m - 1) + 1 = m by omega)] at hc
    have h0 : -((m : ℝ) * PowerSeries.coeff m (psE_R (-1) * (↑(uW⁻¹) : PowerSeries ℝ) ^ (m + 1))) = 0 := by
      simp only [smul_eq_mul] at hc; linarith
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
    exact (mul_eq_zero.mp (neg_eq_zero.mp h0)).resolve_left hm_ne
-- Reduce general f to trunc (k + 1) f!

/-- Five-line formal power series Lagrange inversion for `w = 1 - e^{-z} = z * W(z)`:
`coeff k f = coeff k (e^{-z} * W(z)^{-(k+1)} * f(1 - e^{-z}))`. -/
private lemma lagrange_inv (f : PowerSeries ℝ) (k : ℕ) :
    let uW := psW_R_isUnit.unit
    PowerSeries.coeff k f =
      PowerSeries.coeff k (psE_R (-1) * ((↑(uW⁻¹) : PowerSeries ℝ) ^ (k + 1)) * f.subst (1 - psE_R (-1))) := by
  intro uW
  have hsubst : PowerSeries.HasSubst (1 - psE_R (-1)) := hasSubst_w
  have hf_trunc : PowerSeries.coeff k (psE_R (-1) * ((↑(uW⁻¹) : PowerSeries ℝ) ^ (k + 1)) * f.subst (1 - psE_R (-1))) =
      PowerSeries.coeff k (psE_R (-1) * ((↑(uW⁻¹) : PowerSeries ℝ) ^ (k + 1)) *
        ((PowerSeries.trunc (k + 1) f : Polynomial ℝ) : PowerSeries ℝ).subst (1 - psE_R (-1))) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    congr 1
    rw [PowerSeries.coeff_subst' hsubst, PowerSeries.coeff_subst' hsubst]
    refine finsum_congr fun d => ?_
    by_cases hdk : d < k + 1
    · rw [PowerSeries.coeff_coe_trunc_of_lt hdk]
    · have hz : PowerSeries.coeff x.2 ((1 - psE_R (-1)) ^ d) = 0 := by
        rw [← psX_mul_psW_R, mul_pow, PowerSeries.coeff_X_pow_mul']
        rw [if_neg (by omega)]
      simp [hz]
  rw [hf_trunc, PowerSeries.subst_coe hsubst]
  rw [show (Polynomial.aeval (1 - psE_R (-1)) (PowerSeries.trunc (k + 1) f)) =
      ∑ j ∈ Finset.range (k + 1), PowerSeries.C (PowerSeries.coeff j f) * (1 - psE_R (-1)) ^ j by
    rw [Polynomial.aeval_eq_sum_range]
    have hdeg : (PowerSeries.trunc (k + 1) f).natDegree ≤ k :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
        rw [PowerSeries.coeff_trunc, if_neg (by omega)]
    have hcut : Finset.range ((PowerSeries.trunc (k + 1) f).natDegree + 1) ⊆ Finset.range (k + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hcut]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [PowerSeries.coeff_trunc, if_pos (by omega), Algebra.smul_def]; rfl
    · intro j hj hj'
      have hgt : (PowerSeries.trunc (k + 1) f).natDegree < j := by
        rw [Finset.mem_range] at hj hj'; omega
      have hcf : PowerSeries.coeff j f = 0 := by
        have ht0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
        rw [Finset.mem_range] at hj
        rw [PowerSeries.coeff_trunc, if_pos (by omega)] at ht0; exact ht0
      rw [hcf, map_zero, zero_mul]]
  rw [Finset.mul_sum, map_sum]
  rw [Finset.sum_eq_single k]
  · rw [show psE_R (-1) * (↑(uW⁻¹) : PowerSeries ℝ) ^ (k + 1) * (PowerSeries.C (PowerSeries.coeff k f) * (1 - psE_R (-1)) ^ k) =
        PowerSeries.C (PowerSeries.coeff k f) * (psE_R (-1) * (↑(uW⁻¹) : PowerSeries ℝ) ^ (k + 1) * (1 - psE_R (-1)) ^ k) by ring,
        PowerSeries.coeff_C_mul, lagrange_basis k k le_rfl, if_pos rfl, mul_one]
  · intro j hj hjk; rw [Finset.mem_range] at hj
    rw [show psE_R (-1) * (↑(uW⁻¹) : PowerSeries ℝ) ^ (k + 1) * (PowerSeries.C (PowerSeries.coeff j f) * (1 - psE_R (-1)) ^ j) =
        PowerSeries.C (PowerSeries.coeff j f) * (psE_R (-1) * (↑(uW⁻¹) : PowerSeries ℝ) ^ (k + 1) * (1 - psE_R (-1)) ^ j) by ring,
        PowerSeries.coeff_C_mul, lagrange_basis k j (by omega), if_neg hjk, mul_zero]
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hmem

/-- `sum_{j=1}^∞ z^2 / (j^2 π^2 + z^2 (1 - 4u) / 4)` equals `(2 / s^2) * ((z s / 2) * coth(z s / 2) - 1)`
by Mathlib's `cot_series_rep'`. -/
private lemma cot_to_coth_series (z : ℝ) (s : ℝ) (hz : 0 < z) (hs : 0 < s) (hzs : z * s < 2 * Real.pi) :
    ∑' j : ℕ, z ^ 2 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 + z ^ 2 * s ^ 2 / 4) =
      (2 / s ^ 2) * ((z * s / 2) * (Real.cosh (z * s / 2) / Real.sinh (z * s / 2)) - 1) := by
  set x : ℂ := Complex.I * ((z * s / (2 * Real.pi) : ℝ) : ℂ)
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hx_mem : x ∈ Complex.integerComplement := by
    rintro ⟨k, hk⟩
    have him := congrArg Complex.im hk
    simp only [x, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, add_zero, Complex.intCast_im] at him
    have : 0 < z * s / (2 * Real.pi) := by positivity
    linarith
  have hrep := cot_series_rep' hx_mem
  have hterm : ∀ j : ℕ,
      1 / (x - ((j : ℂ) + 1)) + 1 / (x + ((j : ℂ) + 1)) =
      -Complex.I * (((z * s / Real.pi) / (((j + 1 : ℕ) : ℝ) ^ 2 + (z * s / (2 * Real.pi)) ^ 2) : ℝ) : ℂ) := by
    intro j
    set a : ℝ := z * s / (2 * Real.pi)
    set b : ℝ := ((j + 1 : ℕ) : ℝ)
    have h1 : x - ((j : ℂ) + 1) = (-(b : ℂ)) + (a : ℂ) * Complex.I := by
      dsimp only [x, a, b]; push_cast; ring
    have h2 : x + ((j : ℂ) + 1) = (b : ℂ) + (a : ℂ) * Complex.I := by
      dsimp only [x, a, b]; push_cast; ring
    have hden_pos : 0 < b ^ 2 + a ^ 2 := by positivity
    have hne1 : x - ((j : ℂ) + 1) ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; rw [h1] at this; simp at this
      have : (0 : ℝ) < b := by dsimp [b]; positivity
      linarith
    have hne2 : x + ((j : ℂ) + 1) ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; rw [h2] at this; simp at this
      have : (0 : ℝ) < b := by dsimp [b]; positivity
      linarith
    rw [one_div_add_one_div hne1 hne2, h1, h2]
    have hprod : (-(b : ℂ) + (a : ℂ) * Complex.I) * ((b : ℂ) + (a : ℂ) * Complex.I) =
        -((b ^ 2 + a ^ 2 : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [hprod]
    have hnum : -((b : ℂ)) + (a : ℂ) * Complex.I + ((b : ℂ) + (a : ℂ) * Complex.I) =
        2 * (a : ℂ) * Complex.I := by ring
    rw [hnum]
    have h2a : 2 * a = z * s / Real.pi := by dsimp [a]; ring
    rw [show 2 * (a : ℂ) = ((z * s / Real.pi : ℝ) : ℂ) by rw [← h2a]; push_cast; ring]
    push_cast; field_simp [show ((b ^ 2 + a ^ 2 : ℝ) : ℂ) ≠ 0 by exact_mod_cast hden_pos.ne']
  have hpi_x : (Real.pi : ℂ) * x = ((z * s / 2 : ℝ) : ℂ) * Complex.I := by
    dsimp only [x]; push_cast; field_simp [hpi.ne']
  have hcot : (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * x) - 1 / x =
      -Complex.I * ((Real.pi * (Real.cosh (z * s / 2) / Real.sinh (z * s / 2)) - 2 * Real.pi / (z * s) : ℝ) : ℂ) := by
    rw [hpi_x, Complex.cot, Complex.cos_mul_I, Complex.sin_mul_I]
    have hsh : Real.sinh (z * s / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
    have hzs_ne : z * s ≠ 0 := by positivity
    dsimp only [x]
    rw [← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    push_cast
    field_simp [Complex.I_ne_zero, hsh, hzs_ne, hpi.ne']
    rw [Complex.I_sq]; ring
  rw [hcot] at hrep
  conv_rhs at hrep =>
    rw [show (fun n : ℕ => 1 / (x - ((n : ℂ) + 1)) + 1 / (x + ((n : ℂ) + 1))) =
        (fun n : ℕ => -Complex.I * (((z * s / Real.pi) / (((n + 1 : ℕ) : ℝ) ^ 2 + (z * s / (2 * Real.pi)) ^ 2) : ℝ) : ℂ))
        from funext hterm]
  rw [tsum_mul_left] at hrep
  have hcanc := mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) hrep
  rw [← Complex.ofReal_tsum] at hcanc
  have hreal : Real.pi * (Real.cosh (z * s / 2) / Real.sinh (z * s / 2)) - 2 * Real.pi / (z * s) =
      ∑' j : ℕ, (z * s / Real.pi) / (((j + 1 : ℕ) : ℝ) ^ 2 + (z * s / (2 * Real.pi)) ^ 2) :=
    Complex.ofReal_injective hcanc
  -- Multiply both sides by z / (s * Real.pi)!
  have hm := congrArg (fun v => (z / (s * Real.pi)) * v) hreal
  rw [← tsum_mul_left] at hm
  have hrhs_eq : ∑' j : ℕ, (z / (s * Real.pi)) *
      ((z * s / Real.pi) / (((j + 1 : ℕ) : ℝ) ^ 2 + (z * s / (2 * Real.pi)) ^ 2)) =
      ∑' j : ℕ, z ^ 2 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 + z ^ 2 * s ^ 2 / 4) := by
    congr 1; ext j
    have hden1 : (((j + 1 : ℕ) : ℝ) ^ 2 + (z * s / (2 * Real.pi)) ^ 2) ≠ 0 := by positivity
    have hden2 : (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 + z ^ 2 * s ^ 2 / 4) ≠ 0 := by positivity
    field_simp [hpi.ne', hs.ne', hden1, hden2]; ring
  rw [hrhs_eq] at hm
  rw [← hm]
  have hsh : Real.sinh (z * s / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
  field_simp [hpi.ne', hs.ne', hz.ne', hsh]

/-- Convolution power `ujPow j m` of `uj j`. -/
private noncomputable def ujPow (j : ℕ) : ℕ → ℕ → ℝ
  | 0, n => if n = 0 then 1 else 0
  | m + 1, n => ∑ i ∈ Finset.range (n + 1), ujPow j m i * uj j (n - i)

private lemma ujPow_nonneg (j m n : ℕ) : 0 ≤ ujPow j m n := by
  induction m generalizing n with
  | zero => dsimp [ujPow]; split_ifs <;> norm_num
  | succ m ih => exact Finset.sum_nonneg fun i _ => mul_nonneg (ih i) (uj_nonneg j _)

private lemma ujPow_zero_of_lt (j m n : ℕ) (hlt : n < 2 * m) : ujPow j m n = 0 := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    dsimp [ujPow]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    by_cases h1 : i < 2 * m
    · rw [ih i h1, zero_mul]
    · have h2 : n - i < 2 := by omega
      simp [uj, h2]

private lemma ujPow_bound (j m n : ℕ) (hj : 1 ≤ j) :
    ujPow j m n ≤ ((n + 1 : ℝ) * (4 / ((j : ℝ) ^ 2 * Real.pi ^ 2))) ^ m := by
  induction m generalizing n with
  | zero => dsimp [ujPow]; split_ifs <;> norm_num
  | succ m ih =>
    dsimp [ujPow]
    calc ∑ i ∈ Finset.range (n + 1), ujPow j m i * uj j (n - i)
        ≤ ∑ _ ∈ Finset.range (n + 1),
            ((n + 1 : ℝ) * (4 / ((j : ℝ) ^ 2 * Real.pi ^ 2))) ^ m *
              (4 / ((j : ℝ) ^ 2 * Real.pi ^ 2)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_range] at hi
          refine mul_le_mul ?_ (uj_le_bound j (n - i) hj) (uj_nonneg j _) (by positivity)
          exact le_trans (ih i) (pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : i + 1 ≤ n + 1)) (by positivity)) m)
      _ = ((n + 1 : ℝ) * (4 / ((j : ℝ) ^ 2 * Real.pi ^ 2))) ^ (m + 1) := by
          simp [pow_succ]; ring

private noncomputable def hm (m n : ℕ) : ℝ :=
  if m = 0 then 0 else (m : ℝ)⁻¹ * ∑' j : ℕ, ujPow (j + 1) m n

private lemma hm_nonneg (m n : ℕ) : 0 ≤ hm m n := by
  unfold hm; split_ifs with h
  · exact le_rfl
  · exact mul_nonneg (by positivity) (tsum_nonneg fun j => ujPow_nonneg (j + 1) m n)

private lemma hm_zero_of_lt (m n : ℕ) (hlt : n < 2 * m) : hm m n = 0 := by
  unfold hm; split_ifs with h
  · rfl
  · rw [show (∑' j : ℕ, ujPow (j + 1) m n) = 0 by simpa [ujPow_zero_of_lt _ m n hlt] using (tsum_zero (α := ℝ) (β := ℕ)), mul_zero]

private lemma ujPow_summable_j (m n : ℕ) (hm1 : 1 ≤ m) :
    Summable (fun j : ℕ => ujPow (j + 1) m n) := by
  have hs : Summable (fun j : ℕ => (((n + 1 : ℝ) * (4 / Real.pi ^ 2)) ^ m) * ((((j + 1 : ℕ) : ℝ) ^ 2)⁻¹)) := by
    refine Summable.mul_left _ ?_
    have := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
    simpa only [Nat.cast_add, Nat.cast_one] using this
  refine Summable.of_nonneg_of_le (fun j => ujPow_nonneg (j + 1) m n) (fun j => ?_) hs
  have h1 := ujPow_bound (j + 1) m n (Nat.succ_pos j)
  have hpow : (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ ^ m ≤ (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    refine pow_le_of_le_one (by positivity) ?_ (by omega)
    exact inv_le_one_of_one_le₀ (by
      have : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      nlinarith)
  calc ujPow (j + 1) m n
      ≤ ((n + 1 : ℝ) * (4 / Real.pi ^ 2)) ^ m * (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ ^ m := by
          convert h1 using 1; rw [← mul_pow]; congr 1; ring
    _ ≤ ((n + 1 : ℝ) * (4 / Real.pi ^ 2)) ^ m * (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hpow (by positivity)

private lemma q1_sum_eq (w : ℝ) (hw0 : 0 < w) (hw1 : w < 1 / 2) :
    ∑' m : ℕ, (if 2 ≤ m then ((m : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) + 1)) else 0) * w ^ m =
      ((2 - w) / w) * (-Real.log (1 - w)) - 2 := by
  have h1 : HasSum (fun m : ℕ => w ^ (m + 1) / ((m : ℝ) + 1)) (-Real.log (1 - w)) :=
    Real.hasSum_pow_div_log_of_abs_lt_one (x := w) (by rw [abs_of_pos hw0]; linarith)
  have h2 : HasSum (fun m : ℕ => w ^ (m + 2) / ((m : ℝ) + 2)) (-Real.log (1 - w) - w) := by
    have := (hasSum_nat_add_iff' 1 (f := fun m : ℕ => w ^ (m + 1) / ((m : ℝ) + 1))).mpr h1
    simpa [pow_succ, Nat.cast_add, add_assoc, (by norm_num : (1 : ℝ) + 1 = 2)] using this
  have hs1 : HasSum (fun m : ℕ => 2 * (w ^ (m + 2) / ((m : ℝ) + 3)))
      ((2 / w) * (-Real.log (1 - w) - w - w ^ 2 / 2)) := by
    have := (hasSum_nat_add_iff' 1 (f := fun m : ℕ => w ^ (m + 2) / ((m : ℝ) + 2))).mpr h2
    have h3 : HasSum (fun m : ℕ => w ^ (m + 3) / ((m : ℝ) + 3)) (-Real.log (1 - w) - w - w ^ 2 / 2) := by
      simpa [pow_succ, Nat.cast_add, add_assoc, (by norm_num : (1 : ℝ) + 2 = 3)] using this
    have := h3.mul_left (2 / w)
    refine this.congr_fun fun m => ?_
    rw [show m + 3 = (m + 2) + 1 by omega, pow_succ]; field_simp [hw0.ne']; ring
  have hcomb := (hs1.sub h2)
  have hfun : (fun m : ℕ => 2 * (w ^ (m + 2) / ((m : ℝ) + 3)) - w ^ (m + 2) / ((m : ℝ) + 2)) =
      (fun m : ℕ => ((m + 2 : ℕ) - 1 : ℝ) / (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) + 1)) * w ^ (m + 2)) := by
    funext m; push_cast; field_simp; ring
  rw [hfun] at hcomb
  have hsh : HasSum (fun m : ℕ => (if 2 ≤ m then ((m : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) + 1)) else 0) * w ^ m)
      ((2 / w) * (-Real.log (1 - w) - w - w ^ 2 / 2) - (-Real.log (1 - w) - w)) := by
    rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
    refine hcomb.congr_fun fun m => ?_
    simp [show 2 ≤ m + 2 by omega]
  rw [hsh.tsum_eq]; field_simp [hw0.ne']; ring
-- Show sum_n hm 1 n * w^n = sum_j z^2 / ((j+1)^2 pi^2 + z^2/4) = ((2-w)/w)(-log(1-w)) - 2!

private lemma hm_one_eq_q1 (n : ℕ) :
    hm 1 n = if 2 ≤ n then ((n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) + 1)) else 0 := by
  have hq1_sum := q1_sum_eq
  have hzero : ∀ w : ℝ, 0 < w → w < 1 / 2 →
      ∑' m : ℕ, (hm 1 m - if 2 ≤ m then ((m : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) + 1)) else 0) * w ^ m = 0 := by
    intro w hw0 hw1
    set z : ℝ := -Real.log (1 - w)
    have hz_pos : 0 < z := by dsimp [z]; linarith [Real.log_neg (by linarith : 0 < 1 - w) (by linarith : 1 - w < 1)]
    have hz_lt : z < 2 * Real.pi := by
      have : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      have : z < Real.log 2 := by
        dsimp [z]; rw [show -Real.log (1 - w) = Real.log (1 - w)⁻¹ by rw [Real.log_inv]]
        exact Real.log_lt_log (inv_pos.mpr (by linarith)) (by rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith)
      linarith [Real.pi_gt_three]
    have hprod_sum : Summable (Function.uncurry fun j m : ℕ => uj (j + 1) m * w ^ m) := by
      refine Summable.of_nonneg_of_le
        (fun p => mul_nonneg (uj_nonneg (p.1 + 1) p.2) (pow_nonneg hw0.le p.2))
        (fun p => mul_le_mul_of_nonneg_right (uj_le_bound (p.1 + 1) p.2 (Nat.succ_pos p.1)) (pow_nonneg hw0.le p.2)) ?_
      refine (Summable.mul_of_nonneg
        (show Summable (fun j : ℕ => 4 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) by
          have := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
          refine (this.mul_left (4 / Real.pi ^ 2)).congr fun j => by push_cast; field_simp)
        (summable_geometric_of_lt_one hw0.le (by linarith))
        (fun _ => by positivity) (fun _ => by positivity))
    have hhm1 : ∑' m : ℕ, hm 1 m * w ^ m =
        ∑' j : ℕ, z ^ 2 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 + z ^ 2 / 4) := by
      have h1 : ∀ m : ℕ, hm 1 m * w ^ m = ∑' j : ℕ, uj (j + 1) m * w ^ m := fun m => by
        have hup : ∀ j, ujPow (j + 1) 1 m = uj (j + 1) m := fun j => by
          dsimp [ujPow]; rw [Finset.sum_range_succ']
          simp only [↓reduceIte, one_mul, tsub_zero]
          convert zero_add _ using 2
          exact Finset.sum_eq_zero fun i _ => by simp
        simp only [hm, one_ne_zero, ↓reduceIte, Nat.cast_one, inv_one, one_mul, hup, tsum_mul_right]
      simp_rw [h1]
      rw [Summable.tsum_comm hprod_sum]
      congr 1; ext j
      exact uj_tsum_eq (j + 1) (Nat.succ_pos j) w (by rw [abs_of_pos hw0]; linarith)
    have hcoth := cot_to_coth_series z 1 hz_pos one_pos (by linarith)
    simp only [one_pow, mul_one, div_one] at hcoth
    have hcosh_sh : Real.cosh (z / 2) / Real.sinh (z / 2) = (2 - w) / w := by
      rw [Real.cosh_eq, Real.sinh_eq]
      have hez : Real.exp (-z) = 1 - w := by dsimp [z]; rw [neg_neg, Real.exp_log (by linarith)]
      have heh : Real.exp (z / 2) * Real.exp (-(z / 2)) = 1 := by rw [← Real.exp_add]; simp
      have h2 : Real.exp (-(z / 2)) ^ 2 = 1 - w := by rw [sq, ← Real.exp_add, show -(z / 2) + -(z / 2) = -z by ring, hez]
      have hsh_ne : (Real.exp (z / 2) - Real.exp (-(z / 2))) / 2 ≠ 0 := by
        rw [← Real.sinh_eq]; exact (Real.sinh_pos_iff.mpr (by positivity)).ne'
      have hnum : (Real.exp (z / 2) + Real.exp (-(z / 2))) * Real.exp (-(z / 2)) = 2 - w := by
        rw [add_mul, heh, ← sq, h2]; ring
      have hden : (Real.exp (z / 2) - Real.exp (-(z / 2))) * Real.exp (-(z / 2)) = w := by
        rw [sub_mul, heh, ← sq, h2]; ring
      rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0),
          ← mul_div_mul_right _ _ (Real.exp_pos (-(z / 2))).ne', hnum, hden]
    rw [hcosh_sh] at hcoth
    have hsm1 : Summable (fun m : ℕ => hm 1 m * w ^ m) :=
      Summable.of_nonneg_of_le (fun m => mul_nonneg (hm_nonneg 1 m) (pow_nonneg hw0.le m))
        (fun m => by
          have : hm 1 m ≤ ∑' j : ℕ, 4 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2) := by
            have hup : ∀ j, ujPow (j + 1) 1 m = uj (j + 1) m := fun j => by
              dsimp [ujPow]; rw [Finset.sum_range_succ']
              simp only [↓reduceIte, one_mul, tsub_zero]
              convert zero_add _ using 2
              exact Finset.sum_eq_zero fun i _ => by simp
            simp only [hm, one_ne_zero, ↓reduceIte, Nat.cast_one, inv_one, one_mul]
            exact (ujPow_summable_j 1 m le_rfl).tsum_le_tsum
              (fun j => by rw [hup j]; exact uj_le_bound (j + 1) m (Nat.succ_pos j))
              (by
                have := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
                refine (this.mul_left (4 / Real.pi ^ 2)).congr fun j => by push_cast; field_simp)
          exact mul_le_mul_of_nonneg_right this (pow_nonneg hw0.le m))
        ((summable_geometric_of_lt_one hw0.le (by linarith)).mul_left _)
    have hsq1 : Summable (fun m : ℕ => (if 2 ≤ m then ((m : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) + 1)) else 0) * w ^ m) :=
      Summable.of_nonneg_of_le
        (fun m => mul_nonneg (by
          split_ifs with h
          · have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast h
            exact div_nonneg (by linarith) (by positivity)
          · exact le_rfl) (pow_nonneg hw0.le m))
        (fun m => mul_le_of_le_one_left (pow_nonneg hw0.le m) (by
          split_ifs with h
          · have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast h
            exact (div_le_one (by positivity)).mpr (by nlinarith)
          · norm_num))
        (summable_geometric_of_lt_one hw0.le (by linarith))
    have hsub := hsm1.tsum_sub hsq1
    rw [hhm1, hcoth, hq1_sum w hw0 hw1] at hsub
    have heq : 2 * (z / 2 * ((2 - w) / w) - 1) = (2 - w) / w * z - 2 := by ring
    rw [heq, sub_self] at hsub
    rw [show (∑' m : ℕ, (hm 1 m - if 2 ≤ m then ((m : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) + 1)) else 0) * w ^ m) = ∑' m : ℕ, (hm 1 m * w ^ m - (if 2 ≤ m then ((m : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) + 1)) else 0) * w ^ m) by congr 1; ext m; ring]; exact hsub
  have hsum_d : ∀ w : ℝ, 0 < w → w < 1 / 2 →
      Summable (fun m : ℕ => (hm 1 m - if 2 ≤ m then ((m : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) + 1)) else 0) * w ^ m) := by
    intro w hw0 hw1
    have hA : Summable (fun m : ℕ => hm 1 m * w ^ m) := by
      refine Summable.of_nonneg_of_le (fun m => mul_nonneg (hm_nonneg 1 m) (pow_nonneg hw0.le m))
        (fun m => by
          have : hm 1 m ≤ ∑' j : ℕ, 4 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2) := by
            have hup : ∀ j, ujPow (j + 1) 1 m = uj (j + 1) m := fun j => by
              dsimp [ujPow]; rw [Finset.sum_range_succ']
              simp only [↓reduceIte, one_mul, tsub_zero]
              convert zero_add _ using 2
              exact Finset.sum_eq_zero fun i _ => by simp
            simp only [hm, one_ne_zero, ↓reduceIte, Nat.cast_one, inv_one, one_mul]
            exact (ujPow_summable_j 1 m le_rfl).tsum_le_tsum
              (fun j => by rw [hup j]; exact uj_le_bound (j + 1) m (Nat.succ_pos j))
              (by
                have := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
                refine (this.mul_left (4 / Real.pi ^ 2)).congr fun j => by push_cast; field_simp)
          exact mul_le_mul_of_nonneg_right this (pow_nonneg hw0.le m))
        ((summable_geometric_of_lt_one hw0.le (by linarith)).mul_left _)
    have hB : Summable (fun m : ℕ => (if 2 ≤ m then ((m : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) + 1)) else 0) * w ^ m) := by
      refine Summable.of_nonneg_of_le
        (fun m => mul_nonneg (by
          split_ifs with h
          · have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast h
            exact div_nonneg (by linarith) (by positivity)
          · exact le_rfl) (pow_nonneg hw0.le m))
        (fun m => mul_le_of_le_one_left (pow_nonneg hw0.le m) (by
          split_ifs with h
          · have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast h
            exact (div_le_one (by positivity)).mpr (by nlinarith)
          · norm_num))
        (summable_geometric_of_lt_one hw0.le (by linarith))
    exact (hA.sub hB).congr fun m => by ring
  linarith [real_tsum_pow_eq_zero (by norm_num : (0 : ℝ) < 1 / 2) hsum_d hzero n]

/- Part 3d: `ls` generating function, `(-1)^m * ls m > 0`, `Mc_pos`, `hm_eq_z_series`, and `Gw = Gp` -/

private lemma ls_abs_le (m : ℕ) : |ls m| ≤ (2 : ℚ) ^ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp [ls_zero]
    have hm1 : 1 ≤ m := by omega
    have hrec := ls_rec hm1
    have h1 : (m : ℚ) * |ls m| ≤
        (m : ℚ) / ((2 * m + 1).factorial : ℚ) +
        ∑ i ∈ Finset.Ico 1 m, (i : ℚ) * |ls i| / ((2 * (m - i) + 1).factorial : ℚ) := by
      calc (m : ℚ) * |ls m|
          = |(m : ℚ) * ls m| := by rw [abs_mul, abs_of_pos (by exact_mod_cast hm1 : (0 : ℚ) < (m : ℚ))]
        _ = |-(m : ℚ) / ((2 * m + 1).factorial : ℚ) -
              ∑ i ∈ Finset.Ico 1 m, (i : ℚ) * ls i / ((2 * (m - i) + 1).factorial : ℚ)| := by rw [hrec]
        _ ≤ |-(m : ℚ) / ((2 * m + 1).factorial : ℚ)| +
              |∑ i ∈ Finset.Ico 1 m, (i : ℚ) * ls i / ((2 * (m - i) + 1).factorial : ℚ)| := abs_sub _ _
        _ ≤ (m : ℚ) / ((2 * m + 1).factorial : ℚ) +
              ∑ i ∈ Finset.Ico 1 m, (i : ℚ) * |ls i| / ((2 * (m - i) + 1).factorial : ℚ) := by
            gcongr
            · rw [neg_div, abs_neg, abs_of_nonneg (by positivity)]
            · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
              rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg i), abs_of_nonneg (by positivity : (0 : ℚ) ≤ ((2 * (m - i) + 1).factorial : ℚ))]
    have h2 : ∑ i ∈ Finset.Ico 1 m, (i : ℚ) * |ls i| / ((2 * (m - i) + 1).factorial : ℚ) ≤
        (m : ℚ) * ∑ i ∈ Finset.Ico 1 m, (2 : ℚ) ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [Finset.mem_Ico] at hi
      have hfd : (1 : ℚ) ≤ ((2 * (m - i) + 1).factorial : ℚ) := by exact_mod_cast Nat.factorial_pos _
      calc (i : ℚ) * |ls i| / ((2 * (m - i) + 1).factorial : ℚ)
          ≤ (i : ℚ) * |ls i| := div_le_self (by positivity) hfd
        _ ≤ (m : ℚ) * (2 : ℚ) ^ i := mul_le_mul (by exact_mod_cast hi.2.le) (ih i hi.2) (abs_nonneg _) (by positivity)
    have hgeom : ∑ i ∈ Finset.Ico 1 m, (2 : ℚ) ^ i ≤ (2 : ℚ) ^ m - 1 := by
      have : ∀ r : ℕ, ∑ i ∈ Finset.range r, (2 : ℚ) ^ i = (2 : ℚ) ^ r - 1 := fun r => by
        induction r with
        | zero => norm_num
        | succ k ihk => rw [Finset.sum_range_succ, ihk, pow_succ]; ring
      have := this m
      have hsub : ∑ i ∈ Finset.Ico 1 m, (2 : ℚ) ^ i ≤ ∑ i ∈ Finset.range m, (2 : ℚ) ^ i :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => by
          rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; exact hi.2) (fun _ _ _ => by positivity)
      linarith
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm1
    have hf1 : (1 : ℚ) ≤ ((2 * m + 1).factorial : ℚ) := by exact_mod_cast Nat.factorial_pos _
    have : (m : ℚ) * |ls m| ≤ (m : ℚ) * (2 : ℚ) ^ m := by
      calc (m : ℚ) * |ls m|
          ≤ (m : ℚ) + (m : ℚ) * ((2 : ℚ) ^ m - 1) := by
              linarith [div_le_self hm_pos.le hf1,
                mul_le_mul_of_nonneg_left hgeom hm_pos.le]
        _ = (m : ℚ) * (2 : ℚ) ^ m := by ring
    exact le_of_mul_le_mul_left this hm_pos

private lemma ls_sum_eq_coth (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1 / 4) :
    ∑' m : ℕ, (m : ℝ) * (ls m : ℝ) * t ^ m =
      (1 - Real.sqrt t * (Real.cosh (Real.sqrt t) / Real.sinh (Real.sqrt t))) / 2 := by
  set u : ℝ := Real.sqrt t
  have hu_pos : 0 < u := Real.sqrt_pos.mpr ht0
  have hu_sq : u ^ 2 = t := Real.sq_sqrt ht0.le
  have hs_l : Summable (fun m : ℕ => ‖(m : ℝ) * (ls m : ℝ) * t ^ m‖) := by
    have hr : (2 * t : ℝ) < 1 := by linarith
    have hg := summable_pow_mul_geometric_of_norm_lt_one 1 (r := 2 * t)
      (by rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; exact hr)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hg
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (pow_pos ht0 m)]
    have hbd : |(ls m : ℝ)| ≤ (2 : ℝ) ^ m := by exact_mod_cast ls_abs_le m
    calc (m : ℝ) * |(ls m : ℝ)| * t ^ m
        ≤ (m : ℝ) * (2 : ℝ) ^ m * t ^ m := by gcongr
      _ = (m : ℝ) ^ 1 * (2 * t) ^ m := by rw [pow_one, mul_pow]; ring
  have hsinh_ser : HasSum (fun j : ℕ => t ^ j / ((2 * j + 1).factorial : ℝ)) (Real.sinh u / u) := by
    have hs := Real.hasSum_sinh u
    have h1 := hs.mul_left u⁻¹
    rw [div_eq_inv_mul]
    refine h1.congr_fun fun j => ?_
    rw [show 2 * j + 1 = 2 * j + 1 from rfl, pow_succ, show u ^ (2 * j) = t ^ j by
      rw [pow_mul, hu_sq]]
    field_simp [hu_pos.ne']
  have hcosh_ser : HasSum (fun j : ℕ => t ^ j / ((2 * j).factorial : ℝ)) (Real.cosh u) := by
    refine (Real.hasSum_cosh u).congr_fun fun j => ?_
    rw [pow_mul, hu_sq]
  have hs_sh : Summable (fun j : ℕ => ‖t ^ j / ((2 * j + 1).factorial : ℝ)‖) := by
    refine hsinh_ser.summable.congr fun j => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs_l hs_sh
  rw [hsinh_ser.tsum_eq] at hprod
  have hrhs_eq : ∑' m : ℕ, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m,
      ((x.1 : ℝ) * (ls x.1 : ℝ) * t ^ x.1) * (t ^ x.2 / ((2 * x.2 + 1).factorial : ℝ)) =
      ∑' m : ℕ, (-(m : ℝ) / ((2 * m + 1).factorial : ℝ)) * t ^ m := by
    congr 1; ext m
    by_cases hm0 : m = 0
    · subst hm0; simp [ls_zero]
    · rw [sum_anti_eq_range]
      have h1 : ∑ i ∈ Finset.range (m + 1),
          ((i : ℝ) * (ls i : ℝ) * t ^ i) * (t ^ (m - i) / ((2 * (m - i) + 1).factorial : ℝ)) =
          (∑ i ∈ Finset.range (m + 1), (i : ℝ) * (ls i : ℝ) / ((2 * (m - i) + 1).factorial : ℝ)) * t ^ m := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        have ht' : t ^ i * t ^ (m - i) = t ^ m := by rw [← pow_add]; congr 1; omega
        calc _ = ((i : ℝ) * (ls i : ℝ) / ((2 * (m - i) + 1).factorial : ℝ)) * (t ^ i * t ^ (m - i)) := by ring
          _ = _ := by rw [ht']
      rw [h1]
      congr 1
      exact_mod_cast ls_sum_eq_zero (by omega : 1 ≤ m)
  rw [hrhs_eq] at hprod
  have hrhs_val : ∑' m : ℕ, (-(m : ℝ) / ((2 * m + 1).factorial : ℝ)) * t ^ m =
      (Real.sinh u / u - Real.cosh u) / 2 := by
    have hcomb := (hsinh_ser.sub hcosh_ser).mul_left (1 / 2 : ℝ)
    rw [show (Real.sinh u / u - Real.cosh u) / 2 = (1 / 2 : ℝ) * (Real.sinh u / u - Real.cosh u) by ring]
    refine (hcomb.congr_fun fun m => ?_).tsum_eq
    have hf : ((2 * m + 1).factorial : ℝ) = ((2 * m + 1 : ℕ) : ℝ) * ((2 * m).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; rfl
    rw [hf]; push_cast; field_simp; ring
  rw [hrhs_val] at hprod
  have hsh_pos : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu_pos
  have hsh_ne : Real.sinh u / u ≠ 0 := by positivity
  have := (eq_div_iff hsh_ne).mpr hprod
  rw [this]; field_simp [hsh_pos.ne', hu_pos.ne']

/- Part 3cde: `ls_alt_pos`, `Mc_pos`, `psPsi_subst_eq`, `Gw_eq_Gp`, `Gp_coeff_pos` -/

private lemma ls_alt_pos (m : ℕ) (hm : 1 ≤ m) : 0 < (-1 : ℚ) ^ m * ls m := by
  have hz_sum : ∀ u : ℝ, 0 < u → u < 1 / 4 →
      Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else
        (∑' j : ℕ, 1 / (((j + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * n)) * u ^ n) := by
    intro u hu0 hu1
    have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hs2 : Summable (fun j : ℕ => 1 / (((j + 1 : ℕ) : ℝ) * Real.pi) ^ 2) := by
      have := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
      refine (this.mul_left (1 / Real.pi ^ 2)).congr fun j => by rw [mul_pow]; push_cast; field_simp
    set S2 : ℝ := ∑' j : ℕ, 1 / (((j + 1 : ℕ) : ℝ) * Real.pi) ^ 2
    refine Summable.of_nonneg_of_le
      (fun n => by split_ifs <;> [exact le_rfl; exact mul_nonneg (tsum_nonneg fun _ => by positivity) (by positivity)])
      (fun n => by
        split_ifs with hn0
        · positivity
        · have hn1 : 1 ≤ n := by omega
          have hbd : ∑' j : ℕ, 1 / (((j + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * n) ≤ S2 := by
            refine Summable.tsum_le_tsum (fun j => ?_) ?_ hs2
            · refine one_div_le_one_div_of_le (by positivity) ?_
              have hbase : (1 : ℝ) ≤ (((j + 1 : ℕ) : ℝ) * Real.pi) ^ 2 := by
                have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
                have hprod : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * Real.pi := by nlinarith [Real.pi_gt_three]
                nlinarith
              rw [pow_mul]
              exact le_self_pow₀ hbase (by omega)
            · have := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by omega : 1 < 2 * n))
              refine (this.mul_left (1 / Real.pi ^ (2 * n))).congr fun j => by rw [mul_pow]; push_cast; ring
          exact mul_le_mul_of_nonneg_right hbd (by positivity))
      ((summable_geometric_of_lt_one hu0.le (by linarith : u < 1)).mul_left S2)
  have hls_sum : ∀ u : ℝ, 0 < u → u < 1 / 4 →
      Summable (fun n : ℕ => ‖(n : ℝ) * ((-1 : ℝ) ^ n * (ls n : ℝ)) * u ^ n‖) := by
    intro u hu0 hu1
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_pow_mul_geometric_of_norm_lt_one 1 (r := 2 * u)
        (by rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (pow_pos hu0 n)]
    have hbd : |(ls n : ℝ)| ≤ (2 : ℝ) ^ n := by exact_mod_cast ls_abs_le n
    calc (n : ℝ) * |(ls n : ℝ)| * u ^ n ≤ (n : ℝ) * (2 : ℝ) ^ n * u ^ n := by gcongr
      _ = (n : ℝ) ^ 1 * (2 * u) ^ n := by rw [pow_one, mul_pow]; ring
  have hsum_d : ∀ u : ℝ, 0 < u → u < 1 / 4 →
      Summable (fun n : ℕ => ((n : ℝ) * ((-1 : ℝ) ^ n * (ls n : ℝ)) -
        if n = 0 then 0 else ∑' j : ℕ, 1 / (((j + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * n)) * u ^ n) := by
    intro u hu0 hu1
    exact ((hls_sum u hu0 hu1).of_norm.sub (hz_sum u hu0 hu1)).congr fun n => by
      split_ifs <;> ring
  have hzero : ∀ u : ℝ, 0 < u → u < 1 / 4 →
      ∑' n : ℕ, ((n : ℝ) * ((-1 : ℝ) ^ n * (ls n : ℝ)) -
        if n = 0 then 0 else ∑' j : ℕ, 1 / (((j + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * n)) * u ^ n = 0 := by
    intro u hu0 hu1
    set s : ℝ := Real.sqrt u
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hu0
    have hs_sq : s ^ 2 = u := Real.sq_sqrt hu0.le
    have hs_lt : s < Real.pi / 2 := by
      have : s < 1 / 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact Real.sqrt_lt_sqrt hu0.le (by norm_num; linarith)
      linarith [Real.pi_gt_three]
    set x : ℝ := s / Real.pi
    have hpi : 0 < Real.pi := Real.pi_pos
    have hx_pos : 0 < x := by positivity
    have hx_lt : x < 1 / 2 := by
      dsimp [x]; rw [div_lt_div_iff₀ hpi (by norm_num : (0 : ℝ) < 2)]; linarith
    have hx_mem : (x : ℂ) ∈ Complex.integerComplement := by
      rintro ⟨k, hk⟩
      have hr : x = (k : ℝ) := Complex.ofReal_injective (by simpa using hk.symm)
      have : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
      have : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
      omega
    have hrep := cot_series_rep' hx_mem
    have hcot_eq : (1 - s * (Real.cos s / Real.sin s)) / 2 =
        ∑' j : ℕ, u / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 - u) := by
      have hpi_x : (Real.pi : ℂ) * (x : ℂ) = (s : ℂ) := by dsimp [x]; push_cast; field_simp [hpi.ne']
      rw [hpi_x, show Complex.cot (s : ℂ) = ((Real.cos s / Real.sin s : ℝ) : ℂ) by
        rw [Complex.cot, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; rfl] at hrep
      have hreal : Real.pi * (Real.cos s / Real.sin s) - 1 / x =
          ∑' j : ℕ, (1 / (x - ((j : ℝ) + 1)) + 1 / (x + ((j : ℝ) + 1))) := by
        have h1 : (fun j : ℕ => 1 / ((x : ℂ) - ((j : ℂ) + 1)) + 1 / ((x : ℂ) + ((j : ℂ) + 1))) =
            (fun j : ℕ => ((1 / (x - ((j : ℝ) + 1)) + 1 / (x + ((j : ℝ) + 1)) : ℝ) : ℂ)) := by
          ext j; push_cast; rfl
        rw [h1, ← Complex.ofReal_tsum] at hrep
        exact Complex.ofReal_injective (by convert hrep using 1; push_cast; rfl)
      have hm' := congrArg (fun v => (-x / 2) * v) hreal
      rw [← tsum_mul_left] at hm'
      rw [show (-x / 2) * (Real.pi * (Real.cos s / Real.sin s) - 1 / x) =
          (1 - s * (Real.cos s / Real.sin s)) / 2 by
            dsimp [x]; field_simp [hpi.ne', hs_pos.ne']; ring] at hm'
      rw [hm']; congr 1; ext j
      have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
      have hn1 : x - ((j : ℝ) + 1) ≠ 0 := by linarith
      have hn2 : x + ((j : ℝ) + 1) ≠ 0 := by linarith
      have hdn : ((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 - u ≠ 0 := by
        have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
        have h3 : (3 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * Real.pi := by nlinarith [Real.pi_gt_three]
        have h9 : (9 : ℝ) ≤ (((j + 1 : ℕ) : ℝ) * Real.pi) ^ 2 := by nlinarith
        nlinarith [mul_pow ((j + 1 : ℕ) : ℝ) Real.pi 2]
      have hn1_ne : s / Real.pi - ((j : ℝ) + 1) ≠ 0 := hn1
      have hn2_ne : s / Real.pi + ((j : ℝ) + 1) ≠ 0 := hn2
      have hsq_ne : ((j : ℝ) + 1) ^ 2 * Real.pi ^ 2 - s ^ 2 ≠ 0 := by
        rw [hs_sq]; push_cast at hdn; exact hdn
      rw [← hs_sq]; dsimp only [x]
      rw [div_add_div _ _ hn1_ne hn2_ne]
      have hnum : 1 * (s / Real.pi + ((j : ℝ) + 1)) + (s / Real.pi - ((j : ℝ) + 1)) * 1 = 2 * (s / Real.pi) := by ring
      have hden : (s / Real.pi - ((j : ℝ) + 1)) * (s / Real.pi + ((j : ℝ) + 1)) =
          -((((j : ℝ) + 1) ^ 2 * Real.pi ^ 2 - s ^ 2) / Real.pi ^ 2) := by
        field_simp [hpi.ne']; ring
      rw [hnum, hden]; push_cast; field_simp [hpi.ne', hsq_ne]
    have hls_cot : ∑' n : ℕ, (n : ℝ) * ((-1 : ℝ) ^ n * (ls n : ℝ)) * u ^ n =
        (1 - s * (Real.cos s / Real.sin s)) / 2 := by
      have hsin_ser : HasSum (fun j : ℕ => (-u) ^ j / ((2 * j + 1).factorial : ℝ)) (Real.sin s / s) := by
        rw [div_eq_inv_mul]; refine ((Real.hasSum_sin s).mul_left s⁻¹).congr_fun fun j => ?_
        rw [show (-1 : ℝ) ^ j * s ^ (2 * j + 1) = (-1) ^ j * (s ^ (2 * j) * s) by rw [pow_succ],
            show s ^ (2 * j) = u ^ j by rw [pow_mul, hs_sq],
            show (-u) ^ j = (-1 : ℝ) ^ j * u ^ j by rw [show -u = (-1 : ℝ) * u by ring, mul_pow]]
        field_simp [hs_pos.ne']
      have hcos_ser : HasSum (fun j : ℕ => (-u) ^ j / ((2 * j).factorial : ℝ)) (Real.cos s) := by
        refine (Real.hasSum_cos s).congr_fun fun j => ?_
        rw [pow_mul, hs_sq, show (-u) ^ j = (-1 : ℝ) ^ j * u ^ j by rw [show -u = (-1 : ℝ) * u by ring, mul_pow]]
      have hs_sn : Summable (fun j : ℕ => ‖(-u) ^ j / ((2 * j + 1).factorial : ℝ)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => by
          rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_pos hu0, abs_of_nonneg (Nat.cast_nonneg _)]
          exact div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos _))
          (summable_geometric_of_lt_one hu0.le (by linarith : u < 1))
      have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hls_sum u hu0 hu1) hs_sn
      rw [hsin_ser.tsum_eq] at hprod
      have hrew_l : ∑' n : ℕ, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n,
          ((y.1 : ℝ) * ((-1 : ℝ) ^ y.1 * (ls y.1 : ℝ)) * u ^ y.1) *
            ((-u) ^ y.2 / ((2 * y.2 + 1).factorial : ℝ)) =
          ∑' n : ℕ, (-(n : ℝ) / ((2 * n + 1).factorial : ℝ)) * (-u) ^ n := by
        congr 1; ext n
        by_cases hn0 : n = 0
        · subst hn0; simp [ls_zero]
        · rw [sum_anti_eq_range]
          have h1 : ∑ i ∈ Finset.range (n + 1),
              ((i : ℝ) * ((-1 : ℝ) ^ i * (ls i : ℝ)) * u ^ i) *
                ((-u) ^ (n - i) / ((2 * (n - i) + 1).factorial : ℝ)) =
              (∑ i ∈ Finset.range (n + 1), (i : ℝ) * (ls i : ℝ) / ((2 * (n - i) + 1).factorial : ℝ)) * (-u) ^ n := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mem_range] at hi
            have ht' : (-u) ^ i * (-u) ^ (n - i) = (-u) ^ n := by rw [← pow_add]; congr 1; omega
            have hni : (-1 : ℝ) ^ i * u ^ i = (-u) ^ i := by rw [show -u = (-1 : ℝ) * u by ring, mul_pow]
            calc _ = ((i : ℝ) * (ls i : ℝ) / ((2 * (n - i) + 1).factorial : ℝ)) * ((-u) ^ i * (-u) ^ (n - i)) := by rw [← hni]; ring
              _ = _ := by rw [ht']
          rw [h1]; congr 1; exact_mod_cast ls_sum_eq_zero (by omega : 1 ≤ n)
      rw [hrew_l] at hprod
      have hrhs_v : ∑' n : ℕ, (-(n : ℝ) / ((2 * n + 1).factorial : ℝ)) * (-u) ^ n =
          (Real.sin s / s - Real.cos s) / 2 := by
        rw [show (Real.sin s / s - Real.cos s) / 2 = (1 / 2 : ℝ) * (Real.sin s / s - Real.cos s) by ring]; refine (((hsin_ser.sub hcos_ser).mul_left (1 / 2 : ℝ)).congr_fun fun n => ?_).tsum_eq
        have hf : ((2 * n + 1).factorial : ℝ) = ((2 * n + 1 : ℕ) : ℝ) * ((2 * n).factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; rfl
        rw [hf]; push_cast; field_simp; ring
      rw [hrhs_v] at hprod
      have hsn_pos : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs_pos (by linarith [Real.pi_pos])
      rw [(eq_div_iff (by positivity : Real.sin s / s ≠ 0)).mpr hprod]
      field_simp [hsn_pos.ne', hs_pos.ne']
    have hdbl : Summable (Function.uncurry fun j n : ℕ =>
        (1 / (((j + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * (n + 1))) * u ^ (n + 1)) := by
      have hr : u / Real.pi ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith [Real.pi_gt_three]
      refine Summable.of_nonneg_of_le (fun p => mul_nonneg (one_div_nonneg.mpr (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) _)) (pow_nonneg hu0.le _)) (fun p => ?_)
        (Summable.mul_of_nonneg
          (show Summable (fun j : ℕ => 1 / (((j + 1 : ℕ) : ℝ) * Real.pi) ^ 2) by
            have := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
            refine (this.mul_left (1 / Real.pi ^ 2)).congr fun j => by rw [mul_pow]; push_cast; field_simp)
          (summable_geometric_of_lt_one (by positivity) hr)
          (fun _ => by positivity) (fun _ => by positivity))
      have hpow : (Real.pi ^ 2) ^ p.2 ≤ ((((p.1 + 1 : ℕ) : ℝ) * Real.pi) ^ 2) ^ p.2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ p.2
        have hj1 : (1 : ℝ) ≤ ((p.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos p.1
        have hp_ge : Real.pi ≤ ((p.1 + 1 : ℕ) : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
        nlinarith [Real.pi_pos]
      dsimp only [Function.uncurry]
      rw [show 2 * (p.2 + 1) = 2 + 2 * p.2 by omega, pow_add]; rw [pow_mul ((((p.1 + 1 : ℕ) : ℝ) * Real.pi)) 2 p.2]
      rw [show u ^ (p.2 + 1) = u * u ^ p.2 by rw [pow_succ']]
      have hsq_eq : ((((p.1 + 1 : ℕ) : ℝ) * Real.pi) ^ 2) = (((p.1 + 1 : ℕ) : ℝ) * Real.pi) ^ 2 := rfl
      calc 1 / ((((p.1 + 1 : ℕ) : ℝ) * Real.pi) ^ 2 * ((((p.1 + 1 : ℕ) : ℝ) * Real.pi) ^ 2) ^ p.2) * (u * u ^ p.2)
          = (1 / (((p.1 + 1 : ℕ) : ℝ) * Real.pi) ^ 2) * (u * (u ^ p.2 / ((((p.1 + 1 : ℕ) : ℝ) * Real.pi) ^ 2) ^ p.2)) := by ring
        _ ≤ (1 / (((p.1 + 1 : ℕ) : ℝ) * Real.pi) ^ 2) * (u / Real.pi ^ 2) ^ p.2 := by
            rw [div_pow]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc u * (u ^ p.2 / ((((p.1 + 1 : ℕ) : ℝ) * Real.pi) ^ 2) ^ p.2)
                ≤ 1 * (u ^ p.2 / (Real.pi ^ 2) ^ p.2) :=
                  mul_le_mul (by linarith) (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow) (by positivity) zero_le_one
              _ = u ^ p.2 / (Real.pi ^ 2) ^ p.2 := one_mul _
    have hexp_eq : ∑' j : ℕ, u / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 - u) =
        ∑' n : ℕ, (if n = 0 then (0 : ℝ) else
          (∑' j : ℕ, 1 / (((j + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * n)) * u ^ n) := by
      have hg : ∀ j : ℕ, u / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 - u) =
          ∑' n : ℕ, (1 / (((j + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * (n + 1))) * u ^ (n + 1) := by
        intro j
        set a : ℝ := (((j + 1 : ℕ) : ℝ) * Real.pi) ^ 2
        have ha : u < a := by
          dsimp [a]
          have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
          have h3 : (3 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * Real.pi := by nlinarith [Real.pi_gt_three]
          nlinarith
        have hm' := congrArg (fun v => (u / a) * v)
          (tsum_geometric_of_lt_one (by positivity : 0 ≤ u / a) ((div_lt_one (by linarith)).mpr ha))
        rw [← tsum_mul_left, show (u / a) * (1 - u / a)⁻¹ = u / (a - u) by
          field_simp [(by linarith : a ≠ 0), (by linarith : a - u ≠ 0)]] at hm'
        rw [show ((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 = a by dsimp [a]; ring, ← hm']
        congr 1; ext n; dsimp [a]
        rw [show 2 * (n + 1) = 2 + 2 * n by omega, pow_add, pow_mul, div_pow, pow_succ']; ring
      simp_rw [hg]
      rw [(Summable.tsum_comm hdbl).symm]
      symm
      rw [Summable.tsum_eq_zero_add (hz_sum u hu0 hu1)]
      simp [tsum_mul_right]
    have hsub := (hls_sum u hu0 hu1).of_norm.tsum_sub (hz_sum u hu0 hu1)
    rw [hls_cot, hcot_eq, hexp_eq, sub_self] at hsub
    have hcongr : ∑' n : ℕ, ((n : ℝ) * ((-1 : ℝ) ^ n * (ls n : ℝ)) -
        if n = 0 then 0 else ∑' j : ℕ, 1 / (((j + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * n)) * u ^ n =
      ∑' n : ℕ, ((n : ℝ) * ((-1 : ℝ) ^ n * (ls n : ℝ)) * u ^ n -
        (if n = 0 then 0 else (∑' j : ℕ, 1 / (((j + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * n)) * u ^ n)) :=
      tsum_congr fun n => by split_ifs <;> ring
    rw [hcongr, hsub]
  have heq := real_tsum_pow_eq_zero (by norm_num : (0 : ℝ) < 1 / 4) hsum_d hzero m
  rw [if_neg (by omega : m ≠ 0)] at heq
  have hpos_sum : 0 < ∑' j : ℕ, 1 / (((j + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * m) := by
    have hs : Summable (fun j : ℕ => 1 / (((j + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * m)) := by
      have := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by omega : 1 < 2 * m))
      refine (this.mul_left (1 / Real.pi ^ (2 * m))).congr fun j => by rw [mul_pow]; push_cast; ring
    exact lt_of_lt_of_le (by positivity) (hs.le_tsum 0 fun _ _ => by positivity)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hreal : (0 : ℝ) < ((-1 : ℚ) ^ m * ls m : ℚ) := by push_cast; nlinarith
  exact_mod_cast hreal

private lemma Mc_pos {m s : ℕ} (hs1 : 1 ≤ s) (hsm : s ≤ m) : 0 < Mc m s := by
  have hcp_sgn : ∀ n r : ℕ, 0 ≤ (-1 : ℚ) ^ n * (cp n).coeff r ∧
      (1 ≤ r → r ≤ n → 0 < (-1 : ℚ) ^ n * (cp n).coeff r) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn0 : n = 0
      · subst hn0; intro r; simp only [pow_zero, one_mul, cp_zero, coeff_one]
        exact ⟨by split_ifs <;> norm_num, fun h1 h2 => by omega⟩
      have hn1 : 1 ≤ n := by omega
      intro r
      have hrec := congrArg (fun p : Polynomial ℚ => (-1 : ℚ) ^ n * p.coeff r) (cp_rec hn1)
      simp only [coeff_C_mul] at hrec
      cases r with
      | zero => simp [cp_coeff_zero hn1]
      | succ r =>
        rw [coeff_X_mul, finsetSum_coeff, Finset.mul_sum] at hrec
        have hsum_eq : ∑ i ∈ Finset.Icc 1 n,
            (-1 : ℚ) ^ n * (C ((i : ℚ) * ls i) * cp (n - i)).coeff r =
            ∑ i ∈ Finset.Icc 1 n,
              ((i : ℚ) * ((-1 : ℚ) ^ i * ls i)) * ((-1 : ℚ) ^ (n - i) * (cp (n - i)).coeff r) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_Icc] at hi; rw [coeff_C_mul]
          have hp : (-1 : ℚ) ^ n = (-1 : ℚ) ^ i * (-1 : ℚ) ^ (n - i) := by
            rw [← pow_add]; congr 1; omega
          rw [hp]; ring
        rw [hsum_eq] at hrec
        have hnn_term : ∀ i ∈ Finset.Icc 1 n,
            0 ≤ ((i : ℚ) * ((-1 : ℚ) ^ i * ls i)) * ((-1 : ℚ) ^ (n - i) * (cp (n - i)).coeff r) := by
          intro i hi; rw [Finset.mem_Icc] at hi
          exact mul_nonneg (mul_nonneg (by positivity) (ls_alt_pos i hi.1).le)
            (ih (n - i) (by omega) r).1
        have hnp : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn1
        have heq_l : (n : ℚ) * ((-1 : ℚ) ^ n * (cp n).coeff (r + 1)) =
            ∑ i ∈ Finset.Icc 1 n,
              ((i : ℚ) * ((-1 : ℚ) ^ i * ls i)) * ((-1 : ℚ) ^ (n - i) * (cp (n - i)).coeff r) := by
          linear_combination hrec
        refine ⟨by nlinarith [Finset.sum_nonneg hnn_term], fun _ hle => ?_⟩
        have hsum_pos : 0 < ∑ i ∈ Finset.Icc 1 n,
            ((i : ℚ) * ((-1 : ℚ) ^ i * ls i)) * ((-1 : ℚ) ^ (n - i) * (cp (n - i)).coeff r) := by
          by_cases hr0 : r = 0
          · subst hr0
            refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnn_term (Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩))
            simp only [Nat.sub_self, pow_zero, cp_zero, coeff_one_zero, mul_one]
            exact mul_pos hnp (ls_alt_pos n hn1)
          · refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnn_term (Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩))
            exact mul_pos (mul_pos one_pos (ls_alt_pos 1 le_rfl))
              ((ih (n - 1) (by omega) r).2 (by omega) (by omega))
        nlinarith
  dsimp only [Mc]; exact mul_pos (by positivity) ((hcp_sgn m s).2 hs1 hsm)

/- Formal exponential series `psPhi_R`, `psPsi`, `psiP`, `Gw`, and `Gw = Gp`. -/

private noncomputable def psPhi_R : PowerSeries ℝ :=
  PowerSeries.mk fun n => (phiQ n : ℝ)

private noncomputable def psPsi (q : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => hm q n

private noncomputable def psiP : ℕ → ℕ → PowerSeries ℝ
  | 0, p => if p = 0 then 1 else 0
  | j + 1, p => ∑ q ∈ Finset.Icc 1 p, psPsi q * psiP j (p - q)

private lemma psiP_coeff_nonneg (j p n : ℕ) : 0 ≤ PowerSeries.coeff n (psiP j p) := by
  induction j generalizing p n with
  | zero =>
    dsimp [psiP]; split_ifs
    · rw [PowerSeries.coeff_one]; split_ifs <;> norm_num
    · simp
  | succ j ih =>
    dsimp [psiP]; rw [map_sum]
    refine Finset.sum_nonneg fun q _ => ?_
    rw [PowerSeries.coeff_mul]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (by simp only [psPsi, PowerSeries.coeff_mk]; exact hm_nonneg q x.1) (ih (p - q) x.2)

private lemma psiP_zero_of_lt (j q : ℕ) (hq : q < j) : psiP j q = 0 := by
  induction j generalizing q with
  | zero => omega
  | succ j ih =>
    dsimp [psiP]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [Finset.mem_Icc] at hr; rw [ih (q - r) (by omega), mul_zero]

private lemma psiP_self (p : ℕ) : psiP p p = psPsi 1 ^ p := by
  induction p with
  | zero => simp [psiP]
  | succ p ih =>
    dsimp [psiP]
    rw [Finset.sum_eq_single 1]
    · rw [Nat.add_sub_cancel, ih, pow_succ']
    · intro q hq hq1; rw [Finset.mem_Icc] at hq
      rw [psiP_zero_of_lt p (p + 1 - q) (by omega), mul_zero]
    · intro h1; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos p⟩) h1

private lemma coeff_pow_pos_ge {f : PowerSeries ℝ} {a : ℕ}
    (hnn : ∀ n, 0 ≤ PowerSeries.coeff n f)
    (hpos : ∀ n, a ≤ n → 0 < PowerSeries.coeff n f)
    (r n : ℕ) (hr : 1 ≤ r) (hn : r * a ≤ n) :
    0 < PowerSeries.coeff n (f ^ r) := by
  have hpow_nn : ∀ m t : ℕ, 0 ≤ PowerSeries.coeff t (f ^ m) := by
    intro m; induction m with
    | zero => intro t; rw [pow_zero, PowerSeries.coeff_one]; split_ifs <;> norm_num
    | succ m ih =>
      intro t; rw [pow_succ, PowerSeries.coeff_mul]
      exact Finset.sum_nonneg fun x _ => mul_nonneg (ih x.1) (hnn x.2)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  induction m generalizing n with
  | zero => simp only [pow_one]; exact hpos n (by simpa using hn)
  | succ m ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    have hle_ma : (m + 1) * a ≤ n := by rw [Nat.succ_mul] at hn; omega
    have hmem : ((m + 1) * a, n - (m + 1) * a) ∈ Finset.HasAntidiagonal.antidiagonal n := by
      simp only [Finset.HasAntidiagonal.mem_antidiagonal]; omega
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun x _ =>
      mul_nonneg (hpow_nn (m + 1) x.1) (hnn x.2)) hmem)
    exact mul_pos (ih ((m + 1) * a) (by omega) le_rfl) (hpos (n - (m + 1) * a) (by
      rw [Nat.succ_mul] at hn; omega))

private lemma coeff_psiP_mul_phi_pos (p r k : ℕ) (hp : 1 ≤ p) (hrk : 2 * p + r ≤ k) :
    0 < PowerSeries.coeff k (psiP p p * psPhi_R ^ r) := by
  rw [psiP_self]
  have hpsi_nn : ∀ n, 0 ≤ PowerSeries.coeff n (psPsi 1) := fun n => by simp only [psPsi, PowerSeries.coeff_mk]; exact hm_nonneg 1 n
  have hpsi_pos : ∀ n, 2 ≤ n → 0 < PowerSeries.coeff n (psPsi 1) := fun n hn => by
    simp only [psPsi, PowerSeries.coeff_mk, hm_one_eq_q1, if_pos hn]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_pos (by linarith) (by positivity)
  have hphi_nn : ∀ n, 0 ≤ PowerSeries.coeff n psPhi_R := fun n => by
    simp only [psPhi_R, PowerSeries.coeff_mk]
    cases n with
    | zero => simp [phiQ_zero]
    | succ n => exact_mod_cast (phiQ_pos (Nat.succ_pos n)).le
  have hphi_pos : ∀ n, 1 ≤ n → 0 < PowerSeries.coeff n psPhi_R := fun n hn => by
    simp only [psPhi_R, PowerSeries.coeff_mk]; exact_mod_cast phiQ_pos hn
  have hpp_pos : 0 < PowerSeries.coeff (2 * p) (psPsi 1 ^ p) :=
    coeff_pow_pos_ge hpsi_nn hpsi_pos p (2 * p) hp (by omega)
  have hpp_nn : ∀ n, 0 ≤ PowerSeries.coeff n (psPsi 1 ^ p) := by
    intro n; rw [← psiP_self]; exact psiP_coeff_nonneg p p n
  by_cases hr0 : r = 0
  · subst hr0; simp only [pow_zero, mul_one]
    exact coeff_pow_pos_ge hpsi_nn hpsi_pos p k hp (by omega)
  · have hph_nn_all : ∀ m n, 0 ≤ PowerSeries.coeff n (psPhi_R ^ m) := by
      intro m; induction m with
      | zero => intro n; rw [pow_zero, PowerSeries.coeff_one]; split_ifs <;> norm_num
      | succ m ih => intro n; rw [pow_succ, PowerSeries.coeff_mul]; exact Finset.sum_nonneg fun x _ => mul_nonneg (ih x.1) (hphi_nn x.2)
    have hph_nn : ∀ n, 0 ≤ PowerSeries.coeff n (psPhi_R ^ r) := hph_nn_all r
    have hph_pos : 0 < PowerSeries.coeff (k - 2 * p) (psPhi_R ^ r) :=
      coeff_pow_pos_ge hphi_nn hphi_pos r (k - 2 * p) (by omega) (by omega)
    rw [PowerSeries.coeff_mul]
    have hmem : (2 * p, k - 2 * p) ∈ Finset.HasAntidiagonal.antidiagonal k := by
      simp only [Finset.HasAntidiagonal.mem_antidiagonal]; omega
    exact lt_of_lt_of_le (mul_pos hpp_pos hph_pos)
      (Finset.single_le_sum (fun x _ => mul_nonneg (hpp_nn x.1) (hph_nn x.2)) hmem)

private noncomputable def Gw (p k : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (p + 1),
    (1 / (j.factorial : ℝ)) • ((X + C ((k : ℝ) + 1)) ^ j *
      ∑ r ∈ Finset.range (k + 1),
        C ((1 / (r.factorial : ℝ)) * PowerSeries.coeff k (psiP j p * psPhi_R ^ r)) * X ^ r)

private lemma Gw_coeff_pos {p k r : ℕ} (hp : 1 ≤ p) (hpk : 2 * p ≤ k) (hr : r ≤ k - p) :
    0 < (Gw p k).coeff r := by
  have hphi_nn : ∀ m n, 0 ≤ PowerSeries.coeff n (psPhi_R ^ m) := by
    intro m; induction m with
    | zero => intro n; rw [pow_zero, PowerSeries.coeff_one]; split_ifs <;> norm_num
    | succ m ih =>
      intro n; rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_nonneg fun x _ => mul_nonneg (ih x.1) ?_
      simp only [psPhi_R, PowerSeries.coeff_mk]
      cases x.2 with
      | zero => simp [phiQ_zero]
      | succ s => exact_mod_cast (phiQ_pos (Nat.succ_pos s)).le
  have hpow_X_nn : ∀ (j : ℕ) (c : ℝ), 0 ≤ c → ∀ n : ℕ, 0 ≤ ((X + C c) ^ j).coeff n := by
    intro j c hc n; rw [add_pow, finsetSum_coeff]
    exact Finset.sum_nonneg fun i _ => by
      rw [← map_pow, mul_assoc, coeff_X_pow_mul']
      split_ifs
      · rw [← map_natCast C, ← map_mul, coeff_C]; split_ifs <;> positivity
      · exact le_rfl
  have hterm_nn : ∀ j ∈ Finset.range (p + 1),
      0 ≤ ((1 / (j.factorial : ℝ)) • ((X + C ((k : ℝ) + 1)) ^ j *
        ∑ s ∈ Finset.range (k + 1),
          C ((1 / (s.factorial : ℝ)) * PowerSeries.coeff k (psiP j p * psPhi_R ^ s)) * X ^ s)).coeff r := by
    intro j _; rw [coeff_smul, smul_eq_mul, coeff_mul]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => ?_)
    refine mul_nonneg (hpow_X_nn j _ (by positivity) x.1) ?_
    rw [finsetSum_coeff]
    refine Finset.sum_nonneg fun s _ => ?_
    rw [coeff_C_mul, coeff_X_pow]; split_ifs
    · rw [mul_one]; refine mul_nonneg (by positivity) ?_
      rw [PowerSeries.coeff_mul]
      exact Finset.sum_nonneg fun y _ => mul_nonneg (psiP_coeff_nonneg j p y.1) (hphi_nn s y.2)
    · rw [mul_zero]
  unfold Gw; rw [finsetSum_coeff]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum hterm_nn (Finset.mem_range.mpr (Nat.lt_succ_self p)))
  rw [coeff_smul, smul_eq_mul, coeff_mul]
  refine mul_pos (by positivity) ?_
  set s : ℕ := min r (k - 2 * p)
  set a : ℕ := r - s
  have ha_le : a ≤ p := by omega
  have hsr : s ≤ k := by omega
  have h2ps : 2 * p + s ≤ k := by omega
  have hmem : (a, s) ∈ Finset.HasAntidiagonal.antidiagonal r := by
    simp only [Finset.HasAntidiagonal.mem_antidiagonal]; omega
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun x _ => ?_) hmem)
  · have h1 : 0 < ((X + C ((k : ℝ) + 1)) ^ p).coeff a := by
      rw [add_pow, finsetSum_coeff, Finset.sum_eq_single a]
      · rw [mul_assoc, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, ← map_pow, ← map_natCast C, ← map_mul, coeff_C, if_pos rfl]
        have hch : 0 < (p.choose a : ℝ) := by exact_mod_cast Nat.choose_pos ha_le
        have hc : 0 < ((k : ℝ) + 1) ^ (p - a) := by positivity
        exact mul_pos hc hch
      · intro i _ hia
        rw [mul_assoc, coeff_X_pow_mul']
        split_ifs with hia'
        · rw [← map_pow, ← map_natCast C, ← map_mul, coeff_C, if_neg (by omega)]
        · rfl
      · intro hma; exact absurd (Finset.mem_range.mpr (by omega)) hma
    have h2 : 0 < (∑ t ∈ Finset.range (k + 1),
        C ((1 / (t.factorial : ℝ)) * PowerSeries.coeff k (psiP p p * psPhi_R ^ t)) * X ^ t).coeff s := by
      rw [finsetSum_coeff, Finset.sum_eq_single s]
      · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
        exact mul_pos (by positivity) (coeff_psiP_mul_phi_pos p s k hp h2ps)
      · intro t _ hts; rw [coeff_C_mul, coeff_X_pow, if_neg hts.symm, mul_zero]
      · intro hms; exact absurd (Finset.mem_range.mpr (by omega)) hms
    exact mul_pos h1 h2
  · refine mul_nonneg (hpow_X_nn p _ (by positivity) x.1) ?_
    rw [finsetSum_coeff]
    refine Finset.sum_nonneg fun t _ => ?_
    rw [coeff_C_mul, coeff_X_pow]; split_ifs
    · rw [mul_one]; refine mul_nonneg (by positivity) ?_
      rw [PowerSeries.coeff_mul]
      exact Finset.sum_nonneg fun y _ => mul_nonneg (psiP_coeff_nonneg p p y.1) (hphi_nn t y.2)
    · rw [mul_zero]

private lemma psPsi_Fp_abs (q : ℕ) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1 / 2) :
    Summable (fun m : ℕ => ‖(-4 : ℝ) ^ q * (m.choose q : ℝ) * (ls m : ℝ) * (z ^ 2 / 4) ^ m‖) := by
  have hq_bd : ∀ m : ℕ, (m.choose q : ℝ) ≤ (2 : ℝ) ^ m := fun m => by
    exact_mod_cast (by
      have := Nat.sum_range_choose m
      calc m.choose q ≤ ∑ i ∈ Finset.range (m + 1), m.choose i := by
            by_cases hqm : q ≤ m
            · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
            · simp [Nat.choose_eq_zero_of_lt (by omega : m < q)]
        _ = 2 ^ m := this)
  have hr : z ^ 2 < 1 := by nlinarith
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
    ((summable_geometric_of_lt_one (by positivity) hr).mul_left (4 ^ q))
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg (div_nonneg (sq_nonneg z) (by norm_num)) m)]
  have hl : |(ls m : ℝ)| ≤ (2 : ℝ) ^ m := by exact_mod_cast ls_abs_le m
  calc (4 : ℝ) ^ q * (m.choose q : ℝ) * |(ls m : ℝ)| * (z ^ 2 / 4) ^ m
      ≤ (4 : ℝ) ^ q * (2 : ℝ) ^ m * (2 : ℝ) ^ m * (z ^ 2 / 4) ^ m := by gcongr; exact hq_bd m
    _ = (4 : ℝ) ^ q * (z ^ 2) ^ m := by
        rw [mul_assoc ((4 : ℝ) ^ q), mul_assoc ((4 : ℝ) ^ q), ← mul_pow, ← mul_pow]; congr 2; ring

private noncomputable def psPsi_F (z : ℝ) (q : ℕ) : ℝ :=
  ∑' m : ℕ, (-4 : ℝ) ^ q * (m.choose q : ℝ) * (ls m : ℝ) * (z ^ 2 / 4) ^ m

private lemma psPsi_hR_eq (z : ℝ) (hz_pos : 0 < z) (hz_lt : z < 1 / 2)
    (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1 / 16) :
    let s : ℝ := Real.sqrt (1 - 4 * u)
    ∑' q : ℕ, (((q + 1 : ℕ) : ℝ) * psPsi_F z (q + 1) - 4 * (q : ℝ) * psPsi_F z q) * u ^ q =
      2 * ((z * s / 2) * (Real.cosh (z * s / 2) / Real.sinh (z * s / 2)) - 1) := by
  intro s
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 1 - 4 * u := Real.sq_sqrt (by linarith)
  have hs_le1 : s ≤ 1 := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hl := ls_sum_eq_coth (z ^ 2 / 4 * s ^ 2) (by positivity) (by nlinarith)
  rw [show Real.sqrt (z ^ 2 / 4 * s ^ 2) = z * s / 2 by
    rw [show z ^ 2 / 4 * s ^ 2 = (z * s / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]] at hl
  have hbin : ∑' m : ℕ, (m : ℝ) * (ls m : ℝ) * (z ^ 2 / 4 * s ^ 2) ^ m =
      ∑' q : ℕ, (∑' m : ℕ, (m : ℝ) * (m.choose q : ℝ) * (ls m : ℝ) * (z ^ 2 / 4) ^ m) * (-4 * u) ^ q := by
    have hdbl : Summable (Function.uncurry fun m q : ℕ =>
        (m : ℝ) * (m.choose q : ℝ) * (ls m : ℝ) * (z ^ 2 / 4) ^ m * (-4 * u) ^ q) := by
      have hN : Summable (Function.uncurry fun m q : ℕ =>
          (m : ℝ) * (m.choose q : ℝ) * (2 : ℝ) ^ m * (z ^ 2 / 4) ^ m * (4 * u) ^ q) := by
        have hpos_s : Summable (fun m : ℕ => (m : ℝ) * ((z ^ 2 / 2) * (1 + 4 * u)) ^ m) := by
          have hr : (z ^ 2 / 2) * (1 + 4 * u) < 1 := by nlinarith
          simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
            (r := (z ^ 2 / 2) * (1 + 4 * u))
            (by rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; exact hr)
        have hrow : ∀ m : ℕ, ∑' q : ℕ, (m : ℝ) * (m.choose q : ℝ) * (2 : ℝ) ^ m * (z ^ 2 / 4) ^ m * (4 * u) ^ q =
            (m : ℝ) * ((z ^ 2 / 2) * (1 + 4 * u)) ^ m := fun m => by
          rw [tsum_eq_sum (s := Finset.range (m + 1)) fun q hq => by
            rw [Finset.mem_range] at hq; simp [Nat.choose_eq_zero_of_lt (by omega : m < q)]]
          rw [mul_pow, show (1 + 4 * u) ^ m = ∑ q ∈ Finset.range (m + 1), (4 * u) ^ q * (m.choose q : ℝ) by
            rw [add_comm, add_pow]; simp]
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [show (z ^ 2 / 2) ^ m = (2 : ℝ) ^ m * (z ^ 2 / 4) ^ m by rw [← mul_pow]; congr 1; ring]; ring
        exact (summable_prod_of_nonneg (fun y => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg (by norm_num) _)) (pow_nonneg (div_nonneg (sq_nonneg z) (by norm_num)) _)) (pow_nonneg (by linarith) _))).mpr
          ⟨fun m => summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun q hq => by
            rw [Finset.mem_range] at hq; simp [Nat.choose_eq_zero_of_lt (by omega : m < q)],
           hpos_s.congr fun m => (hrow m).symm⟩
      refine Summable.of_norm_bounded hN fun y => ?_
      simp only [Function.uncurry, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (y.1 : ℝ)), abs_of_nonneg (by positivity : (0 : ℝ) ≤ (y.1.choose y.2 : ℝ)), abs_of_pos (by positivity : (0 : ℝ) < z ^ 2 / 4),
        abs_of_pos (by positivity : (0 : ℝ) < 4 * u)]
      have : |(ls y.1 : ℝ)| ≤ (2 : ℝ) ^ y.1 := by exact_mod_cast ls_abs_le y.1
      rw [abs_of_pos hu0]; gcongr; norm_num
    have hrow : ∀ m : ℕ, (m : ℝ) * (ls m : ℝ) * (z ^ 2 / 4 * s ^ 2) ^ m =
        ∑' q : ℕ, (m : ℝ) * (m.choose q : ℝ) * (ls m : ℝ) * (z ^ 2 / 4) ^ m * (-4 * u) ^ q := fun m => by
      rw [tsum_eq_sum (s := Finset.range (m + 1)) fun q hq => by
        rw [Finset.mem_range] at hq; simp [Nat.choose_eq_zero_of_lt (by omega : m < q)]]
      rw [hs_sq, mul_pow, show (1 - 4 * u) ^ m = ∑ q ∈ Finset.range (m + 1), (-4 * u) ^ q * (m.choose q : ℝ) by
        rw [show 1 - 4 * u = -4 * u + 1 by ring, add_pow]; simp]
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
    simp_rw [hrow]; rw [(Summable.tsum_comm hdbl).symm]; congr 1; ext q; rw [tsum_mul_right]
  have hcomb : ∀ q : ℕ,
      (-4 : ℝ) * (∑' m : ℕ, (m : ℝ) * (m.choose q : ℝ) * (ls m : ℝ) * (z ^ 2 / 4) ^ m) * (-4 * u) ^ q =
      (((q + 1 : ℕ) : ℝ) * psPsi_F z (q + 1) - 4 * (q : ℝ) * psPsi_F z q) * u ^ q := fun q => by
    have h1 := (psPsi_Fp_abs (q + 1) z hz_pos.le hz_lt).of_norm.mul_left ((q + 1 : ℕ) : ℝ)
    have h2 := (psPsi_Fp_abs q z hz_pos.le hz_lt).of_norm.mul_left (4 * (q : ℝ))
    have hsub := h1.tsum_sub h2
    dsimp only [psPsi_F]
    rw [← tsum_mul_left (a := ((q + 1 : ℕ) : ℝ)), ← tsum_mul_left (a := 4 * (q : ℝ)), ← hsub]
    rw [show (-4 : ℝ) * _ * (-4 * u) ^ q = (-4 : ℝ) ^ (q + 1) * _ * u ^ q by
      rw [show -4 * u = (-4 : ℝ) * u by ring, mul_pow, pow_succ']; ring]
    rw [← tsum_mul_left, ← tsum_mul_right, ← tsum_mul_right]; congr 1; ext m
    have hch : ((q + 1 : ℕ) : ℝ) * (m.choose (q + 1) : ℝ) + (q : ℝ) * (m.choose q : ℝ) =
        (m : ℝ) * (m.choose q : ℝ) := by
      by_cases hqm : q ≤ m
      · have hnat := Nat.choose_succ_right_eq m q
        have hq' : (m.choose (q + 1) : ℝ) * ((q : ℝ) + 1) = (m.choose q : ℝ) * ((m - q : ℕ) : ℝ) := by
          exact_mod_cast hnat
        have hmq : ((m - q : ℕ) : ℝ) = (m : ℝ) - (q : ℝ) := by exact_mod_cast Int.ofNat_sub hqm
        rw [hmq] at hq'; push_cast; linarith
      · simp [Nat.choose_eq_zero_of_lt (by omega : m < q),
          Nat.choose_eq_zero_of_lt (by omega : m < q + 1)]
    rw [show (-4 : ℝ) ^ (q + 1) = -4 * (-4 : ℝ) ^ q by rw [pow_succ']]
    linear_combination -(-4 : ℝ) ^ (q + 1) * (ls m : ℝ) * (z ^ 2 / 4) ^ m * u ^ q * hch
  rw [show 2 * ((z * s / 2) * (Real.cosh (z * s / 2) / Real.sinh (z * s / 2)) - 1) =
      (-4 : ℝ) * ∑' m : ℕ, (m : ℝ) * (ls m : ℝ) * (z ^ 2 / 4 * s ^ 2) ^ m by linarith,
      hbin, ← tsum_mul_left]
  congr 1; ext q; simpa only [mul_assoc] using (hcomb q).symm

private lemma psPsi_hF_bd (z : ℝ) (hz_pos : 0 < z) (hz_lt : z < 1 / 2)
    (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1 / 16) :
    Summable (fun q : ℕ => (((q + 1 : ℕ) : ℝ) * psPsi_F z (q + 1) - 4 * (q : ℝ) * psPsi_F z q) * u ^ q) := by
  refine Summable.of_norm_bounded
    (show Summable (fun q : ℕ => (((q + 1 : ℕ) : ℝ) * 4 ^ (q + 1) + 4 * (q : ℝ) * 4 ^ q) *
      (1 - z ^ 2)⁻¹ * u ^ q) from by
      have hr : 4 * u < 1 := by linarith
      have hg := summable_geometric_of_lt_one (by positivity : 0 ≤ 4 * u) hr
      have hm := summable_pow_mul_geometric_of_norm_lt_one 1 (r := 4 * u)
        (by rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; exact hr)
      exact ((hm.mul_left 8).add (hg.mul_left 4)).mul_left (1 - z ^ 2)⁻¹ |>.congr fun q => by
        rw [pow_one, mul_pow, pow_succ']; push_cast; ring) fun q => ?_
  have hFb : ∀ r : ℕ, |psPsi_F z r| ≤ (4 : ℝ) ^ r * (1 - z ^ 2)⁻¹ := fun r => by
    dsimp only [psPsi_F]
    calc |∑' m : ℕ, (-4 : ℝ) ^ r * (m.choose r : ℝ) * (ls m : ℝ) * (z ^ 2 / 4) ^ m|
        ≤ ∑' m : ℕ, ‖(-4 : ℝ) ^ r * (m.choose r : ℝ) * (ls m : ℝ) * (z ^ 2 / 4) ^ m‖ := by
          simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (psPsi_Fp_abs r z hz_pos.le hz_lt)
      _ ≤ ∑' m : ℕ, (4 : ℝ) ^ r * (z ^ 2) ^ m := by
          refine (psPsi_Fp_abs r z hz_pos.le hz_lt).tsum_le_tsum (fun m => ?_)
            ((summable_geometric_of_lt_one (by positivity) (by nlinarith)).mul_left _)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg,
              abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (Nat.cast_nonneg _),
              abs_of_nonneg (pow_nonneg (div_nonneg (sq_nonneg z) (by norm_num)) m)]
          have h1 : (m.choose r : ℝ) ≤ (2 : ℝ) ^ m := by
            exact_mod_cast (by
              by_cases hrm : r ≤ m
              · exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                  (Finset.mem_range.mpr (by omega))) (Nat.sum_range_choose m).le
              · simp [Nat.choose_eq_zero_of_lt (by omega : m < r)])
          have h2 : |(ls m : ℝ)| ≤ (2 : ℝ) ^ m := by exact_mod_cast ls_abs_le m
          calc (4 : ℝ) ^ r * (m.choose r : ℝ) * |(ls m : ℝ)| * (z ^ 2 / 4) ^ m
              ≤ (4 : ℝ) ^ r * (2 : ℝ) ^ m * (2 : ℝ) ^ m * (z ^ 2 / 4) ^ m := by gcongr
            _ = (4 : ℝ) ^ r * (z ^ 2) ^ m := by
                rw [mul_assoc ((4 : ℝ) ^ r), mul_assoc ((4 : ℝ) ^ r), ← mul_pow, ← mul_pow]; congr 2; ring
      _ = (4 : ℝ) ^ r * (1 - z ^ 2)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by nlinarith)]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hu0 q)]
  have htri_f : |((q + 1 : ℕ) : ℝ) * psPsi_F z (q + 1) - 4 * (q : ℝ) * psPsi_F z q| ≤
      ((q + 1 : ℕ) : ℝ) * |psPsi_F z (q + 1)| + 4 * (q : ℝ) * |psPsi_F z q| := by
    calc _ ≤ |((q + 1 : ℕ) : ℝ) * psPsi_F z (q + 1)| + |4 * (q : ℝ) * psPsi_F z q| := abs_sub _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * (q : ℝ))]
  exact mul_le_mul_of_nonneg_right (le_trans htri_f (by
    calc ((q + 1 : ℕ) : ℝ) * |psPsi_F z (q + 1)| + 4 * (q : ℝ) * |psPsi_F z q|
        ≤ ((q + 1 : ℕ) : ℝ) * ((4 : ℝ) ^ (q + 1) * (1 - z ^ 2)⁻¹) +
            4 * (q : ℝ) * ((4 : ℝ) ^ q * (1 - z ^ 2)⁻¹) := by
          gcongr
          · exact hFb (q + 1)
          · exact hFb q
      _ = (((q + 1 : ℕ) : ℝ) * 4 ^ (q + 1) + 4 * (q : ℝ) * 4 ^ q) * (1 - z ^ 2)⁻¹ := by ring)) (pow_pos hu0 q).le

private lemma psPsi_hsum_d (z : ℝ) (hz_pos : 0 < z) (hz_lt : z < 1 / 2)
    (Ψ : ℕ → ℝ) (hΨ0 : Ψ 0 = 0)
    (hΨ_nn : ∀ r : ℕ, 0 ≤ Ψ r)
    (hstep1 : ∀ q : ℕ, ((q + 1 : ℕ) : ℝ) * Ψ (q + 1) = ∑' j : ℕ, (z ^ 2 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 + z ^ 2 / 4)) ^ (q + 1))
    (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1 / 16) :
    Summable (fun q : ℕ => ((((q + 1 : ℕ) : ℝ) * Ψ (q + 1) - 4 * (q : ℝ) * Ψ q) -
      (((q + 1 : ℕ) : ℝ) * psPsi_F z (q + 1) - 4 * (q : ℝ) * psPsi_F z q)) * u ^ q) := by
  -- Bound both sequences by C * (q + 1) * 4^q
  set S2 : ℝ := ∑' j : ℕ, z ^ 2 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)
  have hr : 4 * u < 1 := by linarith
  have hg := summable_geometric_of_lt_one (by positivity : 0 ≤ 4 * u) hr
  have hm := summable_pow_mul_geometric_of_norm_lt_one 1 (r := 4 * u)
    (by rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; exact hr)
  set C0 : ℝ := S2 + (1 - z ^ 2)⁻¹
  refine Summable.of_norm_bounded (((hm.mul_left 16).add (hg.mul_left 8)).mul_left C0) fun q => ?_
  have hΨq : ∀ r : ℕ, |Ψ r| ≤ (4 : ℝ) ^ r * S2 := fun r => by
    cases r with
    | zero => simp [hΨ0]; positivity
    | succ r =>
      have hsj : Summable (fun j : ℕ => z ^ 2 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) := by
        have := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
        refine (this.mul_left (z ^ 2 / Real.pi ^ 2)).congr fun j => by push_cast; field_simp
      have hpos : 0 ≤ Ψ (r + 1) := hΨ_nn (r + 1)
      rw [abs_of_nonneg hpos]
      have hterm_le : ∀ j : ℕ, (z ^ 2 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 + z ^ 2 / 4)) ^ (r + 1) ≤
          z ^ 2 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2) := fun j => by
        set α := z ^ 2 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 + z ^ 2 / 4)
        have hα1 : α ≤ z ^ 2 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [show (0 : ℝ) ≤ z ^ 2 / 4 by positivity])
        have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
        have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
        have hj2 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        exact le_trans (pow_le_of_le_one (by positivity)
          (le_trans hα1 ((div_le_one (by positivity)).mpr (by nlinarith [hz_lt, hz_pos]))) (Nat.succ_ne_zero r)) hα1
      have hle : ∑' j : ℕ, (z ^ 2 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 + z ^ 2 / 4)) ^ (r + 1) ≤ S2 :=
        Summable.tsum_le_tsum hterm_le (Summable.of_nonneg_of_le (fun _ => by positivity) hterm_le hsj) hsj
      have hle' : ((r + 1 : ℕ) : ℝ) * Ψ (r + 1) ≤ S2 := by rw [hstep1 r]; exact hle
      have : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
      have : (1 : ℝ) ≤ (4 : ℝ) ^ (r + 1) := one_le_pow₀ (by norm_num)
      have : 0 ≤ S2 := tsum_nonneg fun _ => by positivity
      nlinarith
  have hFq : ∀ r : ℕ, |psPsi_F z r| ≤ (4 : ℝ) ^ r * (1 - z ^ 2)⁻¹ := fun r => by
    dsimp only [psPsi_F]
    calc |∑' m : ℕ, (-4 : ℝ) ^ r * (m.choose r : ℝ) * (ls m : ℝ) * (z ^ 2 / 4) ^ m|
        ≤ ∑' m : ℕ, ‖(-4 : ℝ) ^ r * (m.choose r : ℝ) * (ls m : ℝ) * (z ^ 2 / 4) ^ m‖ := by
          simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (psPsi_Fp_abs r z hz_pos.le hz_lt)
      _ ≤ ∑' m : ℕ, (4 : ℝ) ^ r * (z ^ 2) ^ m := by
          refine (psPsi_Fp_abs r z hz_pos.le hz_lt).tsum_le_tsum (fun m => ?_)
            ((summable_geometric_of_lt_one (by positivity) (by nlinarith)).mul_left _)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg,
              abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (Nat.cast_nonneg _),
              abs_of_nonneg (pow_nonneg (div_nonneg (sq_nonneg z) (by norm_num)) m)]
          have h1 : (m.choose r : ℝ) ≤ (2 : ℝ) ^ m := by
            exact_mod_cast (by
              by_cases hrm : r ≤ m
              · exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                  (Finset.mem_range.mpr (by omega))) (Nat.sum_range_choose m).le
              · simp [Nat.choose_eq_zero_of_lt (by omega : m < r)])
          have h2 : |(ls m : ℝ)| ≤ (2 : ℝ) ^ m := by exact_mod_cast ls_abs_le m
          calc _ ≤ (4 : ℝ) ^ r * (2 : ℝ) ^ m * (2 : ℝ) ^ m * (z ^ 2 / 4) ^ m := by gcongr
            _ = (4 : ℝ) ^ r * (z ^ 2) ^ m := by
                rw [mul_assoc ((4 : ℝ) ^ r), mul_assoc ((4 : ℝ) ^ r), ← mul_pow, ← mul_pow]; congr 2; ring
      _ = (4 : ℝ) ^ r * (1 - z ^ 2)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by nlinarith)]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hu0 q)]
  have hS2 : 0 ≤ S2 := tsum_nonneg fun _ => by positivity
  have hiz : 0 ≤ (1 - z ^ 2)⁻¹ := inv_nonneg.mpr (by nlinarith)
  have hdiff_bd : |(((q + 1 : ℕ) : ℝ) * Ψ (q + 1) - 4 * (q : ℝ) * Ψ q) -
      (((q + 1 : ℕ) : ℝ) * psPsi_F z (q + 1) - 4 * (q : ℝ) * psPsi_F z q)| ≤
      C0 * (16 * (q : ℝ) + 8) * (4 : ℝ) ^ q := by
    have h1 : |((q + 1 : ℕ) : ℝ) * Ψ (q + 1) - 4 * (q : ℝ) * Ψ q| ≤
        S2 * (8 * (q : ℝ) + 4) * (4 : ℝ) ^ q := by
      calc _ ≤ ((q + 1 : ℕ) : ℝ) * |Ψ (q + 1)| + 4 * (q : ℝ) * |Ψ q| := by
            calc _ ≤ |((q + 1 : ℕ) : ℝ) * Ψ (q + 1)| + |4 * (q : ℝ) * Ψ q| := abs_sub _ _
              _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * (q : ℝ))]
        _ ≤ ((q + 1 : ℕ) : ℝ) * ((4 : ℝ) ^ (q + 1) * S2) + 4 * (q : ℝ) * ((4 : ℝ) ^ q * S2) := by
            gcongr
            · exact hΨq _
            · exact hΨq _
        _ = S2 * (8 * (q : ℝ) + 4) * (4 : ℝ) ^ q := by rw [pow_succ']; push_cast; ring
    have h2 : |((q + 1 : ℕ) : ℝ) * psPsi_F z (q + 1) - 4 * (q : ℝ) * psPsi_F z q| ≤
        (1 - z ^ 2)⁻¹ * (8 * (q : ℝ) + 4) * (4 : ℝ) ^ q := by
      calc _ ≤ ((q + 1 : ℕ) : ℝ) * |psPsi_F z (q + 1)| + 4 * (q : ℝ) * |psPsi_F z q| := by
            calc _ ≤ |((q + 1 : ℕ) : ℝ) * psPsi_F z (q + 1)| + |4 * (q : ℝ) * psPsi_F z q| := abs_sub _ _
              _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * (q : ℝ))]
        _ ≤ ((q + 1 : ℕ) : ℝ) * ((4 : ℝ) ^ (q + 1) * (1 - z ^ 2)⁻¹) + 4 * (q : ℝ) * ((4 : ℝ) ^ q * (1 - z ^ 2)⁻¹) := by
            gcongr
            · exact hFq _
            · exact hFq _
        _ = (1 - z ^ 2)⁻¹ * (8 * (q : ℝ) + 4) * (4 : ℝ) ^ q := by rw [pow_succ']; push_cast; ring
    calc _ ≤ _ := abs_sub _ _
      _ ≤ S2 * (8 * (q : ℝ) + 4) * (4 : ℝ) ^ q + (1 - z ^ 2)⁻¹ * (8 * (q : ℝ) + 4) * (4 : ℝ) ^ q := by linarith
      _ ≤ C0 * (16 * (q : ℝ) + 8) * (4 : ℝ) ^ q := by
        have hS_le : S2 ≤ C0 := le_add_of_nonneg_right hiz
        have hI_le : (1 - z ^ 2)⁻¹ ≤ C0 := le_add_of_nonneg_left hS2
        have hpos_f : 0 ≤ (8 * (q : ℝ) + 4) * (4 : ℝ) ^ q := by positivity
        have ha := mul_le_mul_of_nonneg_right hS_le hpos_f
        have hb := mul_le_mul_of_nonneg_right hI_le hpos_f
        linarith
  calc _ ≤ C0 * (16 * (q : ℝ) + 8) * (4 : ℝ) ^ q * u ^ q := mul_le_mul_of_nonneg_right hdiff_bd (pow_pos hu0 q).le
    _ = C0 * (16 * ((q : ℝ) ^ 1 * (4 * u) ^ q) + 8 * (4 * u) ^ q) := by rw [pow_one, mul_pow]; ring

private lemma psPsi_coeff_w (p : ℕ) (hp : 1 ≤ p) (w : ℝ) (hw0 : 0 < w) (hw1 : w < 1 / 4) :
    let z : ℝ := -Real.log (1 - w)
    ∑' n : ℕ, hm p n * w ^ n =
      ∑' m : ℕ, (-4 : ℝ) ^ p * (m.choose p : ℝ) * (ls m : ℝ) * (z ^ 2 / 4) ^ m := by
  intro z
  have hz_pos : 0 < z := by
    dsimp [z]; linarith [Real.log_neg (by linarith : 0 < 1 - w) (by linarith : 1 - w < 1)]
  have hz_lt : z < 1 / 2 := by
    dsimp [z]
    have h1 : (1 - w)⁻¹ < 4 / 3 := by rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
    rw [show -Real.log (1 - w) = Real.log (1 - w)⁻¹ by rw [Real.log_inv]]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3),
      Real.log_lt_log (inv_pos.mpr (by linarith)) h1]
  have hjm : ∀ j q : ℕ,
      ∑' n : ℕ, ujPow (j + 1) (q + 1) n * w ^ n =
      (z ^ 2 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 + z ^ 2 / 4)) ^ (q + 1) := by
    intro j q
    have huj_s : Summable (fun n : ℕ => uj (j + 1) n * w ^ n) :=
      Summable.of_nonneg_of_le (fun n => mul_nonneg (uj_nonneg (j + 1) n) (pow_nonneg hw0.le n))
        (fun n => mul_le_mul_of_nonneg_right (uj_le_bound (j + 1) n (Nat.succ_pos j)) (pow_nonneg hw0.le n))
        ((summable_geometric_of_lt_one hw0.le (by linarith)).mul_left _)
    have hpow_s : ∀ m : ℕ, Summable (fun n : ℕ => ujPow (j + 1) m n * w ^ n) ∧
        ∑' n : ℕ, ujPow (j + 1) m n * w ^ n = (∑' n : ℕ, uj (j + 1) n * w ^ n) ^ m := by
      intro m; induction m with
      | zero =>
        refine ⟨summable_of_ne_finset_zero (s := {0}) fun n hn => by
          simp only [Finset.mem_singleton] at hn; simp [ujPow, hn], ?_⟩
        rw [tsum_eq_single 0 fun n hn => by simp [ujPow, hn]]; simp [ujPow]
      | succ m ihm =>
        have h1N : Summable (fun n : ℕ => ‖ujPow (j + 1) m n * w ^ n‖) :=
          ihm.1.congr fun n => (by rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ujPow_nonneg _ _ _) (pow_nonneg hw0.le _))])
        have h2N : Summable (fun n : ℕ => ‖uj (j + 1) n * w ^ n‖) :=
          huj_s.congr fun n => (by rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (uj_nonneg _ _) (pow_nonneg hw0.le _))])
        have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h1N h2N
        have hsm := summable_mul_of_summable_norm h1N h2N
        have hcg : ∀ n : ℕ, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n,
            (ujPow (j + 1) m y.1 * w ^ y.1) * (uj (j + 1) y.2 * w ^ y.2) =
            ujPow (j + 1) (m + 1) n * w ^ n := by
          intro n; rw [sum_anti_eq_range]
          dsimp only [ujPow]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [show w ^ n = w ^ i * w ^ (n - i) by rw [← pow_add]; congr 1; omega]; ring
        simp_rw [hcg] at hprod
        have hsm' : Summable (fun n : ℕ => ujPow (j + 1) (m + 1) n * w ^ n) := by
          have hgM := summable_pow_mul_geometric_of_norm_lt_one (m + 1) (r := w)
            (by rw [Real.norm_eq_abs, abs_of_pos hw0]; linarith)
          have hg0 := summable_geometric_of_lt_one hw0.le (by linarith : w < 1)
          refine Summable.of_nonneg_of_le (fun n => mul_nonneg (ujPow_nonneg _ _ _) (pow_nonneg hw0.le _)) (fun n => ?_)
            ((hgM.add hg0).mul_left ((2 * (4 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2))) ^ (m + 1)))
          have hpow : (n + 1 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ (m + 1) * ((n : ℝ) ^ (m + 1) + 1) := by
            by_cases hn0 : n = 0
            · subst hn0; simp; exact one_le_pow₀ (by norm_num)
            · have : (n + 1 : ℝ) ≤ 2 * (n : ℝ) := by
                have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
                linarith
              calc (n + 1 : ℝ) ^ (m + 1) ≤ (2 * (n : ℝ)) ^ (m + 1) := pow_le_pow_left₀ (by positivity) this _
                _ = (2 : ℝ) ^ (m + 1) * (n : ℝ) ^ (m + 1) := mul_pow _ _ _
                _ ≤ (2 : ℝ) ^ (m + 1) * ((n : ℝ) ^ (m + 1) + 1) := by gcongr; linarith
          have hb := ujPow_bound (j + 1) (m + 1) n (Nat.succ_pos j)
          calc ujPow (j + 1) (m + 1) n * w ^ n
              ≤ ((n + 1 : ℝ) * (4 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2))) ^ (m + 1) * w ^ n := mul_le_mul_of_nonneg_right hb (pow_nonneg hw0.le _)
            _ = (4 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) ^ (m + 1) * (n + 1 : ℝ) ^ (m + 1) * w ^ n := by rw [mul_pow]; ring
            _ ≤ (4 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) ^ (m + 1) * ((2 : ℝ) ^ (m + 1) * ((n : ℝ) ^ (m + 1) + 1)) * w ^ n := by gcongr
            _ = (2 * (4 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2))) ^ (m + 1) * ((n : ℝ) ^ (m + 1) * w ^ n + w ^ n) := by rw [mul_pow]; ring
        exact ⟨hsm', by rw [← hprod, ihm.2, pow_succ]⟩
    rw [(hpow_s (q + 1)).2, uj_tsum_eq (j + 1) (Nat.succ_pos j) w (by rw [abs_of_pos hw0]; linarith)]
  have hstep1 : ∀ q : ℕ, ((q + 1 : ℕ) : ℝ) * (∑' n : ℕ, hm (q + 1) n * w ^ n) =
      ∑' j : ℕ, (z ^ 2 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 + z ^ 2 / 4)) ^ (q + 1) := by
    intro q
    have h1 : ∀ n : ℕ, ((q + 1 : ℕ) : ℝ) * (hm (q + 1) n * w ^ n) =
        ∑' j : ℕ, ujPow (j + 1) (q + 1) n * w ^ n := fun n => by
      simp only [hm, Nat.succ_ne_zero, ↓reduceIte, tsum_mul_right]
      field_simp [(by positivity : ((q + 1 : ℕ) : ℝ) ≠ 0)]
    rw [← tsum_mul_left]; simp_rw [h1]
    have hnj : Summable (Function.uncurry fun n j : ℕ => ujPow (j + 1) (q + 1) n * w ^ n) := by
      have hns : Summable (fun n : ℕ => ((n + 1 : ℝ) * (4 / Real.pi ^ 2)) ^ (q + 1) * w ^ n) := by
        have hg0 := summable_geometric_of_lt_one hw0.le (by linarith : w < 1)
        have hgm := summable_pow_mul_geometric_of_norm_lt_one (q + 1) (r := w)
          (by rw [Real.norm_eq_abs, abs_of_pos hw0]; linarith)
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
          (((hgm.add hg0).mul_left ((2 * (4 / Real.pi ^ 2)) ^ (q + 1))))
        have hpow : (n + 1 : ℝ) ^ (q + 1) ≤ (2 : ℝ) ^ (q + 1) * ((n : ℝ) ^ (q + 1) + 1) := by
          by_cases hn0 : n = 0
          · subst hn0; simp; exact one_le_pow₀ (by norm_num)
          · have : (n + 1 : ℝ) ≤ 2 * (n : ℝ) := by
              have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
              linarith
            calc (n + 1 : ℝ) ^ (q + 1) ≤ (2 * (n : ℝ)) ^ (q + 1) := pow_le_pow_left₀ (by positivity) this _
              _ = (2 : ℝ) ^ (q + 1) * (n : ℝ) ^ (q + 1) := mul_pow _ _ _
              _ ≤ (2 : ℝ) ^ (q + 1) * ((n : ℝ) ^ (q + 1) + 1) := by gcongr; linarith
        calc ((n + 1 : ℝ) * (4 / Real.pi ^ 2)) ^ (q + 1) * w ^ n
            = (4 / Real.pi ^ 2) ^ (q + 1) * (n + 1 : ℝ) ^ (q + 1) * w ^ n := by rw [mul_pow]; ring
          _ ≤ (4 / Real.pi ^ 2) ^ (q + 1) * ((2 : ℝ) ^ (q + 1) * ((n : ℝ) ^ (q + 1) + 1)) * w ^ n := by gcongr
          _ = (2 * (4 / Real.pi ^ 2)) ^ (q + 1) * ((n : ℝ) ^ (q + 1) * w ^ n + w ^ n) := by rw [mul_pow]; ring
      refine Summable.of_nonneg_of_le
        (fun y => mul_nonneg (ujPow_nonneg _ _ _) (pow_nonneg hw0.le _))
        (fun y => ?_)
        (Summable.mul_of_nonneg hns
          (show Summable (fun j : ℕ => (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) by
            have := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
            simpa only [Nat.cast_add, Nat.cast_one] using this)
          (fun _ => by positivity) (fun _ => by positivity))
      have hbd := ujPow_bound (y.2 + 1) (q + 1) y.1 (Nat.succ_pos y.2)
      have hpow : (((y.2 + 1 : ℕ) : ℝ) ^ 2)⁻¹ ^ (q + 1) ≤ (((y.2 + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
        pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by
          have hy1 : (1 : ℝ) ≤ ((y.2 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos y.2
          nlinarith))
          (Nat.succ_ne_zero q)
      calc ujPow (y.2 + 1) (q + 1) y.1 * w ^ y.1
          ≤ ((y.1 + 1 : ℝ) * (4 / Real.pi ^ 2)) ^ (q + 1) * (((y.2 + 1 : ℕ) : ℝ) ^ 2)⁻¹ ^ (q + 1) * w ^ y.1 := by
              rw [show ((y.1 + 1 : ℝ) * (4 / Real.pi ^ 2)) ^ (q + 1) * (((y.2 + 1 : ℕ) : ℝ) ^ 2)⁻¹ ^ (q + 1) =
                  ((y.1 + 1 : ℝ) * (4 / (((y.2 + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2))) ^ (q + 1) by
                rw [← mul_pow]; congr 1; ring]
              exact mul_le_mul_of_nonneg_right hbd (pow_nonneg hw0.le _)
        _ ≤ ((y.1 + 1 : ℝ) * (4 / Real.pi ^ 2)) ^ (q + 1) * (((y.2 + 1 : ℕ) : ℝ) ^ 2)⁻¹ * w ^ y.1 := by gcongr
        _ = ((y.1 + 1 : ℝ) * (4 / Real.pi ^ 2)) ^ (q + 1) * w ^ y.1 * (((y.2 + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by ring
    rw [(Summable.tsum_comm hnj).symm]; congr 1; ext j; exact hjm j q
  let Ψ : ℕ → ℝ := fun q => if q = 0 then 0 else ∑' n : ℕ, hm q n * w ^ n
  let F : ℕ → ℝ := fun q => ∑' m : ℕ, (-4 : ℝ) ^ q * (m.choose q : ℝ) * (ls m : ℝ) * (z ^ 2 / 4) ^ m
  have hΨ_bd : ∀ q : ℕ, 0 ≤ Ψ q ∧ Ψ q ≤ (4 : ℝ) ^ q * (∑' j : ℕ, z ^ 2 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) := by
    intro q; cases q with
    | zero => simp [Ψ]; positivity
    | succ q =>
      have hpos_q : 0 ≤ ∑' n : ℕ, hm (q + 1) n * w ^ n :=
        tsum_nonneg fun n => mul_nonneg (hm_nonneg _ _) (by positivity)
      have hsj : Summable (fun j : ℕ => z ^ 2 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) := by
        have := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
        refine (this.mul_left (z ^ 2 / Real.pi ^ 2)).congr fun j => by push_cast; field_simp
      have h1 := hstep1 q
      have hle : ∑' j : ℕ, (z ^ 2 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 + z ^ 2 / 4)) ^ (q + 1) ≤
          ∑' j : ℕ, z ^ 2 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2) := by
        refine Summable.tsum_le_tsum (fun j => ?_) ?_ hsj
        · set α := z ^ 2 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 + z ^ 2 / 4)
          have hα1 : α ≤ z ^ 2 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [show (0 : ℝ) ≤ z ^ 2 / 4 by positivity])
          have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
          exact le_trans (pow_le_of_le_one (by positivity)
            (le_trans hα1 ((div_le_one (by positivity)).mpr (by
            have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
            have hj2 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
            nlinarith [hz_lt, hz_pos]))) (Nat.succ_ne_zero q)) hα1
        · refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_) hsj
          set α := z ^ 2 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 + z ^ 2 / 4)
          have hα1 : α ≤ z ^ 2 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [show (0 : ℝ) ≤ z ^ 2 / 4 by positivity])
          have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
          exact le_trans (pow_le_of_le_one (by positivity)
            (le_trans hα1 ((div_le_one (by positivity)).mpr (by
            have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
            have hj2 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
            nlinarith [hz_lt, hz_pos]))) (Nat.succ_ne_zero q)) hα1
      have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos q
      have h4q : (1 : ℝ) ≤ (4 : ℝ) ^ (q + 1) := one_le_pow₀ (by norm_num)
      have hS0 : 0 ≤ ∑' j : ℕ, z ^ 2 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2) := tsum_nonneg fun _ => by positivity
      simp only [Ψ, Nat.succ_ne_zero, ↓reduceIte]
      exact ⟨hpos_q, by nlinarith⟩
  -- Clean identity for ALL q ≥ 1 using s^2 * LHS = s^2 * RHS in u ∈ (0, 1/16)!
  have hD_eq : ∀ q : ℕ, ((q + 1 : ℕ) : ℝ) * Ψ (q + 1) - 4 * (q : ℝ) * Ψ q =
      ((q + 1 : ℕ) : ℝ) * F (q + 1) - 4 * (q : ℝ) * F q := by
    have hzero_u : ∀ u : ℝ, 0 < u → u < 1 / 16 →
        ∑' q : ℕ, ((((q + 1 : ℕ) : ℝ) * Ψ (q + 1) - 4 * (q : ℝ) * Ψ q) -
          (((q + 1 : ℕ) : ℝ) * F (q + 1) - 4 * (q : ℝ) * F q)) * u ^ q = 0 := by
      intro u hu0 hu1
      set s : ℝ := Real.sqrt (1 - 4 * u)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
      have hs_sq : s ^ 2 = 1 - 4 * u := Real.sq_sqrt (by linarith)
      have hs_le1 : s ≤ 1 := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
      have htri : Summable (Function.uncurry fun q j : ℕ =>
          (z ^ 2 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 + z ^ 2 / 4)) ^ (q + 1) * u ^ q) := by
        refine Summable.of_nonneg_of_le (fun y => mul_nonneg (pow_nonneg (div_nonneg (sq_nonneg z) (by positivity)) _) (pow_nonneg hu0.le _)) (fun y => ?_)
          (Summable.mul_of_nonneg
            (summable_geometric_of_lt_one (by positivity) (by linarith : (1 / 4 : ℝ) * u < 1))
            (show Summable (fun j : ℕ => z ^ 2 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) by
              have := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
              refine (this.mul_left (z ^ 2 / Real.pi ^ 2)).congr fun j => by push_cast; field_simp)
            (fun _ => by positivity) (fun _ => by positivity))
        set α := z ^ 2 / (((y.2 + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 + z ^ 2 / 4)
        have hα1 : α ≤ z ^ 2 / (((y.2 + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [show (0 : ℝ) ≤ z ^ 2 / 4 by positivity])
        have hαq : α ≤ 1 / 4 := le_trans hα1 (by
          have hj1 : (1 : ℝ) ≤ ((y.2 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos y.2
          have : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
          calc z ^ 2 / (((y.2 + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)
              ≤ (1 / 4) / (1 * 1) := by gcongr <;> nlinarith
            _ = 1 / 4 := by norm_num)
        dsimp only [Function.uncurry]; rw [pow_succ']
        change α * α ^ y.1 * u ^ y.1 ≤ _
        calc α * α ^ y.1 * u ^ y.1 = (α ^ y.1 * u ^ y.1) * α := by ring
          _ ≤ ((1 / 4 : ℝ) * u) ^ y.1 * (z ^ 2 / (((y.2 + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) := by
            rw [mul_pow]; gcongr
      have hsum_L1 : Summable (fun q : ℕ => ((q + 1 : ℕ) : ℝ) * Ψ (q + 1) * u ^ q) :=
        htri.prod.congr fun q => by
          dsimp only [Function.uncurry]; simp only [Ψ, Nat.succ_ne_zero, ↓reduceIte, hstep1 q, ← tsum_mul_right]
      have hL_eq : ∑' q : ℕ, (((q + 1 : ℕ) : ℝ) * Ψ (q + 1) - 4 * (q : ℝ) * Ψ q) * u ^ q =
          2 * ((z * s / 2) * (Real.cosh (z * s / 2) / Real.sinh (z * s / 2)) - 1) := by
        have h1 : ∑' q : ℕ, ((q + 1 : ℕ) : ℝ) * Ψ (q + 1) * u ^ q =
            (2 / s ^ 2) * ((z * s / 2) * (Real.cosh (z * s / 2) / Real.sinh (z * s / 2)) - 1) := by
          have : ∀ q : ℕ, ((q + 1 : ℕ) : ℝ) * Ψ (q + 1) * u ^ q =
              ∑' j : ℕ, (z ^ 2 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 + z ^ 2 / 4)) ^ (q + 1) * u ^ q :=
            fun q => by simp only [Ψ, Nat.succ_ne_zero, ↓reduceIte, hstep1 q, tsum_mul_right]
          simp_rw [this]; rw [(Summable.tsum_comm htri).symm]
          have hgj : ∀ j : ℕ,
              ∑' q : ℕ, (z ^ 2 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 + z ^ 2 / 4)) ^ (q + 1) * u ^ q =
              z ^ 2 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 + z ^ 2 * s ^ 2 / 4) := by
            intro j; set A := ((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 + z ^ 2 / 4
            have hA : 0 < A := by positivity
            have hr : z ^ 2 / A * u < 1 := by
              have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
              have hj2 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
              have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
              have : z ^ 2 / A ≤ 1 / 4 := (div_le_div_iff₀ hA (by norm_num)).mpr (by dsimp [A]; nlinarith)
              nlinarith
            have hm' := congrArg (fun v => (z ^ 2 / A) * v) (tsum_geometric_of_lt_one (by positivity) hr)
            rw [← tsum_mul_left] at hm'
            rw [show (∑' q : ℕ, (z ^ 2 / A) ^ (q + 1) * u ^ q) = ∑' q : ℕ, (z ^ 2 / A) * (z ^ 2 / A * u) ^ q by
              congr 1; ext q; rw [pow_succ', mul_pow]; ring, hm', hs_sq]
            have hdn : ((j + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 + z ^ 2 * (1 - 4 * u) / 4 ≠ 0 := by
              have h14 : 0 < 1 - 4 * u := by linarith
              positivity
            dsimp [A] at hA ⊢; field_simp [hA.ne', hdn]; ring
          simp_rw [hgj]; exact cot_to_coth_series z s hz_pos hs_pos (by nlinarith [Real.pi_gt_three])
        have hshift : ∑' q : ℕ, 4 * (q : ℝ) * Ψ q * u ^ q =
            4 * u * ∑' q : ℕ, ((q + 1 : ℕ) : ℝ) * Ψ (q + 1) * u ^ q := by
          rw [Summable.tsum_eq_zero_add (by
            have h := hsum_L1.mul_left (4 * u)
            exact (summable_nat_add_iff 1).mp (h.congr fun q => by rw [pow_succ]; ring))]
          simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_one]
          rw [← tsum_mul_left]; refine tsum_congr fun q => by rw [pow_succ']; ring
        have hs_s2 : Summable (fun q : ℕ => 4 * (q : ℝ) * Ψ q * u ^ q) :=
          (summable_nat_add_iff 1).mp ((hsum_L1.mul_left (4 * u)).congr fun q => by rw [pow_succ]; ring)
        rw [show (fun q : ℕ => (((q + 1 : ℕ) : ℝ) * Ψ (q + 1) - 4 * (q : ℝ) * Ψ q) * u ^ q) =
            (fun q : ℕ => ((q + 1 : ℕ) : ℝ) * Ψ (q + 1) * u ^ q - 4 * (q : ℝ) * Ψ q * u ^ q) by ext q; ring,
            hsum_L1.tsum_sub hs_s2, hshift,
            show _ - 4 * u * _ = s ^ 2 * _ by rw [hs_sq]; ring, h1]
        field_simp [hs_pos.ne']
      have hR_eq : ∑' q : ℕ, (((q + 1 : ℕ) : ℝ) * F (q + 1) - 4 * (q : ℝ) * F q) * u ^ q =
          2 * ((z * s / 2) * (Real.cosh (z * s / 2) / Real.sinh (z * s / 2)) - 1) :=
        psPsi_hR_eq z hz_pos hz_lt u hu0 hu1
      have hF_bd : Summable (fun q : ℕ => (((q + 1 : ℕ) : ℝ) * F (q + 1) - 4 * (q : ℝ) * F q) * u ^ q) :=
        psPsi_hF_bd z hz_pos hz_lt u hu0 hu1
      have hs_L2 : Summable (fun q : ℕ => 4 * (q : ℝ) * Ψ q * u ^ q) :=
        (summable_nat_add_iff 1).mp ((hsum_L1.mul_left (4 * u)).congr fun q => by
          change 4 * u * (((q + 1 : ℕ) : ℝ) * Ψ (q + 1) * u ^ q) = 4 * ((q + 1 : ℕ) : ℝ) * Ψ (q + 1) * u ^ (q + 1)
          rw [pow_succ]; ring)
      have hs_L_full : Summable (fun q : ℕ => (((q + 1 : ℕ) : ℝ) * Ψ (q + 1) - 4 * (q : ℝ) * Ψ q) * u ^ q) :=
        (hsum_L1.sub hs_L2).congr fun q => by ring
      have hsub := hs_L_full.tsum_sub hF_bd
      rw [hL_eq, hR_eq, sub_self] at hsub
      rw [show (∑' q : ℕ, ((((q + 1 : ℕ) : ℝ) * Ψ (q + 1) - 4 * (q : ℝ) * Ψ q) -
          (((q + 1 : ℕ) : ℝ) * F (q + 1) - 4 * (q : ℝ) * F q)) * u ^ q) =
        ∑' q : ℕ, ((((q + 1 : ℕ) : ℝ) * Ψ (q + 1) - 4 * (q : ℝ) * Ψ q) * u ^ q -
          (((q + 1 : ℕ) : ℝ) * F (q + 1) - 4 * (q : ℝ) * F q) * u ^ q)
        from tsum_congr fun q => by ring, hsub]
    have hsum_d : ∀ u : ℝ, 0 < u → u < 1 / 16 →
        Summable (fun q : ℕ => ((((q + 1 : ℕ) : ℝ) * Ψ (q + 1) - 4 * (q : ℝ) * Ψ q) -
          (((q + 1 : ℕ) : ℝ) * F (q + 1) - 4 * (q : ℝ) * F q)) * u ^ q) :=
      fun u hu0 hu1 => psPsi_hsum_d z hz_pos hz_lt Ψ (by simp [Ψ])
        (fun r => by dsimp only [Ψ]; split_ifs; exact le_rfl; exact tsum_nonneg fun n => mul_nonneg (hm_nonneg _ _) (by positivity))
        (fun q => by dsimp only [Ψ]; rw [if_neg (Nat.succ_ne_zero q)]; exact hstep1 q) u hu0 hu1
    intro q; linarith [real_tsum_pow_eq_zero (by norm_num : (0 : ℝ) < 1 / 16) hsum_d hzero_u q]
  have hind : ∀ q : ℕ, 1 ≤ q → Ψ q = F q := by
    intro q hq
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    induction r with
    | zero =>
      have hd := hD_eq 0
      simpa using hd
    | succ r ihr =>
      have hd := hD_eq (r + 1)
      rw [ihr (by omega)] at hd
      have hne : ((r + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      exact mul_left_cancel₀ hne (by linarith)
  have hp_eq := hind p hp
  have hne : p ≠ 0 := by omega
  simpa only [Ψ, hne, ↓reduceIte, F] using hp_eq

private lemma psPsi_RHS_def (p : ℕ) (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1 / 4) :
    ∑' k : ℕ, PowerSeries.coeff k (PowerSeries.mk fun k =>
      if Even k ∧ 2 * p ≤ k then (-4 : ℝ) ^ p * ((k / 2).choose p : ℝ) * (ls (k / 2) : ℝ) / (4 : ℝ) ^ (k / 2) else 0) * z ^ k =
    ∑' m : ℕ, (-4 : ℝ) ^ p * (m.choose p : ℝ) * (ls m : ℝ) * (z ^ 2 / 4) ^ m := by
  set F : ℕ → ℝ := fun k => PowerSeries.coeff k (PowerSeries.mk fun k =>
    if Even k ∧ 2 * p ≤ k then (-4 : ℝ) ^ p * ((k / 2).choose p : ℝ) * (ls (k / 2) : ℝ) / (4 : ℝ) ^ (k / 2) else 0) * z ^ k
  have hsub : Function.support F ⊆ Set.range (fun m : ℕ => 2 * m) := fun k hk => by
    rw [Function.mem_support] at hk
    by_contra hne; apply hk
    have hno : ¬ Even k := fun ⟨m, hm⟩ => hne ⟨m, by dsimp only; omega⟩
    simp [F, hno]
  rw [← tsum_subtype_eq_of_support_subset hsub]
  symm
  rw [← (Equiv.ofInjective (fun m : ℕ => 2 * m) (fun _ _ h => by dsimp only at h; omega)).tsum_eq (fun k => F k.1)]
  refine tsum_congr fun m => ?_
  change _ = F (2 * m)
  dsimp only [F]; rw [PowerSeries.coeff_mk]
  by_cases hpm : p ≤ m
  · rw [if_pos ⟨even_two_mul m, by omega⟩, show 2 * m / 2 = m by omega, div_pow, pow_mul]; ring
  · rw [if_neg (by omega), zero_mul, Nat.choose_eq_zero_of_lt (by omega : m < p)]; simp

private noncomputable def psPsi_gpos : PowerSeries ℝ :=
  PowerSeries.mk fun m : ℕ => if m = 0 then (0 : ℝ) else 1 / (m.factorial : ℝ)

private lemma psPsi_gpos_nn (d k : ℕ) : 0 ≤ PowerSeries.coeff k (psPsi_gpos ^ d) := by
  induction d generalizing k with
  | zero => rw [pow_zero, PowerSeries.coeff_one]; split_ifs <;> norm_num
  | succ d ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (ih y.1) (by
      simp only [psPsi_gpos, PowerSeries.coeff_mk]; split_ifs <;> positivity)

private lemma psPsi_e_abs (d k : ℕ) :
    |PowerSeries.coeff k ((1 - psE_R (-1)) ^ d)| ≤ PowerSeries.coeff k (psPsi_gpos ^ d) := by
  induction d generalizing k with
  | zero => simp [PowerSeries.coeff_one]; split_ifs <;> norm_num
  | succ d ih =>
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun y _ => ?_)
    rw [abs_mul]; refine mul_le_mul (ih y.1) ?_ (abs_nonneg _) (psPsi_gpos_nn d y.1)
    simp only [map_sub, PowerSeries.coeff_one, psE_R, PowerSeries.coeff_mk, psPsi_gpos]
    cases y.2 with
    | zero => simp
    | succ m => simp [abs_div, abs_pow, abs_neg]

private lemma psPsi_gpos_eval (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1 / 4) :
    (∀ d : ℕ, Summable (fun k : ℕ => PowerSeries.coeff k (psPsi_gpos ^ d) * z ^ k) ∧
      ∑' k : ℕ, PowerSeries.coeff k (psPsi_gpos ^ d) * z ^ k = (Real.exp z - 1) ^ d) ∧
    (∀ d : ℕ, ∑' k : ℕ, PowerSeries.coeff k ((1 - psE_R (-1)) ^ d) * z ^ k = (1 - Real.exp (-z)) ^ d) := by
  let gpos := psPsi_gpos
  have hnn_d := psPsi_gpos_nn
  have he_abs := psPsi_e_abs
  have hcoeff_gpos : ∀ d : ℕ,
      Summable (fun k : ℕ => PowerSeries.coeff k (gpos ^ d) * z ^ k) ∧
      ∑' k : ℕ, PowerSeries.coeff k (gpos ^ d) * z ^ k = (Real.exp z - 1) ^ d := by
    intro d; induction d with
    | zero =>
      refine ⟨summable_of_ne_finset_zero (s := {0}) fun k hk => by
        simp only [Finset.mem_singleton] at hk; simp [PowerSeries.coeff_one, hk], ?_⟩
      rw [tsum_eq_single 0 fun k hk => by simp [PowerSeries.coeff_one, hk]]; simp
    | succ d ihd =>
      have h1 : Summable (fun k : ℕ => PowerSeries.coeff k gpos * z ^ k) :=
        Summable.of_nonneg_of_le (fun k => mul_nonneg (by simp only [gpos, psPsi_gpos, PowerSeries.coeff_mk]; split_ifs <;> positivity) (pow_nonneg hz0.le k))
          (fun k => by
            simp only [gpos, psPsi_gpos, PowerSeries.coeff_mk]; split_ifs
            · simp; exact pow_nonneg hz0.le k
            · exact mul_le_of_le_one_left (pow_nonneg hz0.le k) (div_le_self zero_le_one (Nat.one_le_cast.mpr (Nat.factorial_pos k))))
          (summable_geometric_of_lt_one hz0.le (by linarith))
      have h1_val : ∑' k : ℕ, PowerSeries.coeff k gpos * z ^ k = Real.exp z - 1 := by
        have he : HasSum (fun n : ℕ => z ^ n / (n.factorial : ℝ)) (Real.exp z) := by
          have h := NormedSpace.expSeries_div_hasSum_exp z
          rwa [← congrFun Real.exp_eq_exp_ℝ z] at h
        rw [← hasSum_nat_add_iff' 1] at he
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at he
        rw [h1.tsum_eq_zero_add]; simp only [gpos, psPsi_gpos, PowerSeries.coeff_mk, ↓reduceIte, zero_mul, zero_add]
        rw [← he.tsum_eq]
        exact tsum_congr fun k => by simp only [psPsi_gpos, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte]; ring
      have h1N : Summable (fun k : ℕ => ‖PowerSeries.coeff k (gpos ^ d) * z ^ k‖) :=
        ihd.1.congr fun k => by rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnn_d d k) (pow_nonneg hz0.le k))]
      have h2N : Summable (fun k : ℕ => ‖PowerSeries.coeff k gpos * z ^ k‖) :=
        h1.congr fun k => by rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by simp only [gpos, psPsi_gpos, PowerSeries.coeff_mk]; split_ifs <;> positivity) (pow_nonneg hz0.le k))]
      have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h1N h2N
      have hsm := summable_mul_of_summable_norm h1N h2N
      have hcg : ∀ k : ℕ, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal k,
          (PowerSeries.coeff y.1 (gpos ^ d) * z ^ y.1) * (PowerSeries.coeff y.2 gpos * z ^ y.2) =
          PowerSeries.coeff k (gpos ^ (d + 1)) * z ^ k := fun k => by
        rw [pow_succ, PowerSeries.coeff_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy
        rw [show z ^ k = z ^ y.1 * z ^ y.2 by rw [← pow_add, hy]]; ring
      simp_rw [hcg] at hprod
      have hsm_k : Summable (fun k : ℕ => PowerSeries.coeff k (gpos ^ (d + 1)) * z ^ k) := by
        refine summable_of_sum_le (c := ∑' y : ℕ × ℕ, (PowerSeries.coeff y.1 (gpos ^ d) * z ^ y.1) * (PowerSeries.coeff y.2 gpos * z ^ y.2))
          (fun k => mul_nonneg (hnn_d (d + 1) k) (pow_nonneg hz0.le k)) fun s => ?_
        have hdisj : (s : Set ℕ).PairwiseDisjoint (Finset.HasAntidiagonal.antidiagonal) := fun a _ b _ hab =>
          Finset.disjoint_left.mpr fun y ha hb => hab (by
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha hb; omega)
        calc ∑ k ∈ s, PowerSeries.coeff k (gpos ^ (d + 1)) * z ^ k
            = ∑ k ∈ s, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal k,
                (PowerSeries.coeff y.1 (gpos ^ d) * z ^ y.1) * (PowerSeries.coeff y.2 gpos * z ^ y.2) :=
              Finset.sum_congr rfl fun k _ => (hcg k).symm
          _ = ∑ y ∈ s.biUnion Finset.HasAntidiagonal.antidiagonal,
                (PowerSeries.coeff y.1 (gpos ^ d) * z ^ y.1) * (PowerSeries.coeff y.2 gpos * z ^ y.2) :=
              (Finset.sum_biUnion hdisj).symm
          _ ≤ ∑' y : ℕ × ℕ, (PowerSeries.coeff y.1 (gpos ^ d) * z ^ y.1) * (PowerSeries.coeff y.2 gpos * z ^ y.2) :=
              hsm.sum_le_tsum _ fun y _ => mul_nonneg (mul_nonneg (hnn_d d y.1) (pow_nonneg hz0.le y.1))
                (mul_nonneg (by simp only [gpos, psPsi_gpos, PowerSeries.coeff_mk]; split_ifs <;> positivity) (pow_nonneg hz0.le y.2))
      exact ⟨hsm_k, by rw [← hprod, ihd.2, h1_val, pow_succ]⟩
  have hcoeff_ev : ∀ d : ℕ,
      ∑' k : ℕ, PowerSeries.coeff k ((1 - psE_R (-1)) ^ d) * z ^ k = (1 - Real.exp (-z)) ^ d := by
    intro d; induction d with
    | zero =>
      rw [tsum_eq_single 0 fun k hk => by simp [PowerSeries.coeff_one, hk]]; simp
    | succ d ihd =>
      have h1N : Summable (fun k : ℕ => ‖PowerSeries.coeff k ((1 - psE_R (-1)) ^ d) * z ^ k‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hz0 k)]
          exact mul_le_mul_of_nonneg_right (he_abs d k) (by positivity)) (hcoeff_gpos d).1
      have h2N : Summable (fun k : ℕ => ‖PowerSeries.coeff k (1 - psE_R (-1)) * z ^ k‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hz0 k)]
          exact mul_le_mul_of_nonneg_right (by simpa using he_abs 1 k) (by positivity)) (hcoeff_gpos 1).1
      have h2_val : ∑' k : ℕ, PowerSeries.coeff k (1 - psE_R (-1)) * z ^ k = 1 - Real.exp (-z) := by
        have he : HasSum (fun n : ℕ => (-z) ^ n / (n.factorial : ℝ)) (Real.exp (-z)) := by
          have h := NormedSpace.expSeries_div_hasSum_exp (-z)
          rwa [← congrFun Real.exp_eq_exp_ℝ (-z)] at h
        have hsub : HasSum (fun k : ℕ => PowerSeries.coeff k (1 - psE_R (-1)) * z ^ k) (1 - Real.exp (-z)) := by
          have := (hasSum_ite_eq 0 (1 : ℝ)).sub he
          refine this.congr_fun fun k => ?_
          simp only [map_sub, PowerSeries.coeff_one, psE_R, PowerSeries.coeff_mk]
          cases k with
          | zero => simp
          | succ k => simp [mul_pow, div_eq_mul_inv]; ring
        exact hsub.tsum_eq
      have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h1N h2N
      have hcg : ∀ k : ℕ, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal k,
          (PowerSeries.coeff y.1 ((1 - psE_R (-1)) ^ d) * z ^ y.1) *
            (PowerSeries.coeff y.2 (1 - psE_R (-1)) * z ^ y.2) =
          PowerSeries.coeff k ((1 - psE_R (-1)) ^ (d + 1)) * z ^ k := fun k => by
        rw [pow_succ, PowerSeries.coeff_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy
        rw [show z ^ k = z ^ y.1 * z ^ y.2 by rw [← pow_add, hy]]; ring
      simp_rw [hcg] at hprod
      rw [← hprod, ihd, h2_val, pow_succ]
  exact ⟨hcoeff_gpos, hcoeff_ev⟩

private lemma psPsi_LHS_eval (p : ℕ) (hp : 1 ≤ p) (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1 / 4) :
    Summable (fun k : ℕ => PowerSeries.coeff k ((psPsi p).subst (1 - psE_R (-1))) * z ^ k) ∧
    ∑' k : ℕ, PowerSeries.coeff k ((psPsi p).subst (1 - psE_R (-1))) * z ^ k =
    ∑' n : ℕ, hm p n * (1 - Real.exp (-z)) ^ n := by
  have hsubst : PowerSeries.HasSubst (1 - psE_R (-1)) := hasSubst_w
  have hw0 : 0 < 1 - Real.exp (-z) := by linarith [Real.exp_lt_one_iff.mpr (by linarith : -z < 0)]
  have hw1 : 1 - Real.exp (-z) < 1 / 4 := by
    have : 1 - z ≤ Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
    linarith
  let gpos := psPsi_gpos
  have hnn_d := psPsi_gpos_nn
  have he_abs := psPsi_e_abs
  have hgp_all := psPsi_gpos_eval z hz0 hz1
  have hcoeff_gpos := hgp_all.1
  have hcoeff_ev := hgp_all.2
  set B : ℝ := (4 / Real.pi ^ 2) ^ p * ∑' j : ℕ, (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹
  have hhm_le : ∀ n : ℕ, hm p n ≤ (n + 1 : ℝ) ^ p * B := fun n => by
    have hsj : Summable (fun j : ℕ => (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
      have := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
      simpa only [Nat.cast_add, Nat.cast_one] using this
    dsimp only [hm]; rw [if_neg (by omega : p ≠ 0)]
    have h1 : ∑' j : ℕ, ujPow (j + 1) p n ≤ (n + 1 : ℝ) ^ p * B := by
      dsimp only [B]; rw [← mul_assoc, ← tsum_mul_left]
      refine (ujPow_summable_j p n hp).tsum_le_tsum (fun j => ?_) (hsj.mul_left _)
      have hbd := ujPow_bound (j + 1) p n (Nat.succ_pos j)
      have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      have hj2 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      have hpw : (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ ^ p ≤ (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
        pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hj2) (by omega)
      calc ujPow (j + 1) p n
          ≤ ((n + 1 : ℝ) * (4 / Real.pi ^ 2)) ^ p * (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ ^ p := by
              rw [← mul_pow]; convert hbd using 2; ring
        _ ≤ ((n + 1 : ℝ) * (4 / Real.pi ^ 2)) ^ p * (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by gcongr
        _ = (n + 1 : ℝ) ^ p * (4 / Real.pi ^ 2) ^ p * (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by rw [mul_pow]
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hpinv : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
    have hnn_rhs : 0 ≤ (n + 1 : ℝ) ^ p * B := mul_nonneg (by positivity) (mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity))
    calc (p : ℝ)⁻¹ * ∑' j : ℕ, ujPow (j + 1) p n
        ≤ (p : ℝ)⁻¹ * ((n + 1 : ℝ) ^ p * B) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Nat.cast_nonneg p))
      _ ≤ 1 * ((n + 1 : ℝ) ^ p * B) := mul_le_mul_of_nonneg_right hpinv hnn_rhs
      _ = (n + 1 : ℝ) ^ p * B := one_mul _
  have hez_lt : Real.exp z - 1 < 1 / 2 := by
    have : Real.exp z < 3 / 2 := by
      calc Real.exp z < Real.exp (1 / 4) := Real.exp_lt_exp.mpr hz1
        _ ≤ 1 / (1 - 1 / 4) := by
            have h := Real.add_one_le_exp (-(1 / 4) : ℝ)
            rw [Real.exp_neg] at h
            exact (le_div_iff₀ (by norm_num)).mpr (by
              have := mul_le_mul_of_nonneg_left h (Real.exp_pos (1 / 4)).le
              rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at this; linarith)
        _ < 3 / 2 := by norm_num
    linarith
  have hdbl_norm : Summable (fun y : ℕ × ℕ =>
      ‖Function.uncurry (fun k d : ℕ =>
        hm p d * PowerSeries.coeff k ((1 - psE_R (-1)) ^ d) * z ^ k) y‖) := by
    have hN : Summable (Function.uncurry fun d k : ℕ =>
        hm p d * PowerSeries.coeff k (gpos ^ d) * z ^ k) := by
      refine (summable_prod_of_nonneg (fun y => mul_nonneg (mul_nonneg (hm_nonneg _ _) (hnn_d y.1 y.2)) (pow_nonneg hz0.le y.2))).mpr
        ⟨fun d => ((hcoeff_gpos d).1.mul_left (hm p d)).congr fun k => by ring, ?_⟩
      rw [show (fun d : ℕ => ∑' k : ℕ, hm p d * PowerSeries.coeff k (gpos ^ d) * z ^ k) =
          (fun d : ℕ => hm p d * (Real.exp z - 1) ^ d) by
        ext d; rw [← (hcoeff_gpos d).2, ← tsum_mul_left]
        exact tsum_congr fun k => by ring]
      have hez0 : 0 ≤ Real.exp z - 1 := by linarith [Real.one_le_exp hz0.le]
      have hg0 := summable_geometric_of_lt_one hez0 (by linarith)
      have hgm := summable_pow_mul_geometric_of_norm_lt_one p (r := Real.exp z - 1)
        (by rw [Real.norm_eq_abs, abs_of_nonneg hez0]; linarith)
      refine Summable.of_nonneg_of_le (fun d => mul_nonneg (hm_nonneg _ _) (pow_nonneg hez0 d))
        (fun d => ?_) (((hgm.add hg0).mul_left ((2 : ℝ) ^ p * B)))
      have hpow : (d + 1 : ℝ) ^ p ≤ (2 : ℝ) ^ p * ((d : ℝ) ^ p + 1) := by
        by_cases hd0 : d = 0
        · subst hd0; simp only [Nat.cast_zero, zero_add, one_pow]
          have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
          have h0p : (0 : ℝ) ≤ (0 : ℝ) ^ p := by positivity
          nlinarith
        · have : (d + 1 : ℝ) ≤ 2 * (d : ℝ) := by
            have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
            linarith
          calc (d + 1 : ℝ) ^ p ≤ (2 * (d : ℝ)) ^ p := pow_le_pow_left₀ (by positivity) this p
            _ = (2 : ℝ) ^ p * (d : ℝ) ^ p := mul_pow _ _ _
            _ ≤ (2 : ℝ) ^ p * ((d : ℝ) ^ p + 1) := by gcongr; linarith
      have hB_nn : 0 ≤ B := mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
      calc hm p d * (Real.exp z - 1) ^ d
          ≤ ((d + 1 : ℝ) ^ p * B) * (Real.exp z - 1) ^ d := mul_le_mul_of_nonneg_right (hhm_le d) (pow_nonneg hez0 d)
        _ ≤ ((2 : ℝ) ^ p * ((d : ℝ) ^ p + 1) * B) * (Real.exp z - 1) ^ d := by gcongr
        _ = (2 : ℝ) ^ p * B * ((d : ℝ) ^ p * (Real.exp z - 1) ^ d + (Real.exp z - 1) ^ d) := by ring
    have hN' : Summable (fun y : ℕ × ℕ => hm p y.2 * PowerSeries.coeff y.1 (gpos ^ y.2) * z ^ y.1) :=
      (Equiv.prodComm ℕ ℕ).summable_iff.mpr hN
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun y => ?_) hN'
    change |hm p y.2 * PowerSeries.coeff y.1 ((1 - psE_R (-1)) ^ y.2) * z ^ y.1| ≤
      hm p y.2 * PowerSeries.coeff y.1 (gpos ^ y.2) * z ^ y.1
    rw [abs_mul, abs_mul, abs_of_nonneg (hm_nonneg _ _), abs_of_pos (pow_pos hz0 y.1)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (he_abs y.2 y.1) (hm_nonneg _ _)) (pow_nonneg hz0.le y.1)
  have hdbl : Summable (Function.uncurry fun k d : ℕ =>
      hm p d * PowerSeries.coeff k ((1 - psE_R (-1)) ^ d) * z ^ k) := hdbl_norm.of_norm
  have hcoeff_s : ∀ k : ℕ, PowerSeries.coeff k ((psPsi p).subst (1 - psE_R (-1))) =
      ∑' d : ℕ, hm p d * PowerSeries.coeff k ((1 - psE_R (-1)) ^ d) := fun k => by
    rw [PowerSeries.coeff_subst' hsubst]
    have hsupp : ∀ d : ℕ, d ∉ Finset.range (k + 1) →
        hm p d * PowerSeries.coeff k ((1 - psE_R (-1)) ^ d) = 0 := fun d hd => by
      rw [Finset.mem_range] at hd
      rw [show (1 - psE_R (-1)) ^ d = PowerSeries.X ^ d * psW_R ^ d by rw [← psX_mul_psW_R, mul_pow],
          PowerSeries.coeff_X_pow_mul', if_neg (by omega), mul_zero]
    have hfin : (∑ᶠ d : ℕ, (PowerSeries.coeff d (psPsi p)) • PowerSeries.coeff k ((1 - psE_R (-1)) ^ d)) =
        ∑ d ∈ Finset.range (k + 1), hm p d * PowerSeries.coeff k ((1 - psE_R (-1)) ^ d) := by
      rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (k + 1)) fun d hd => by
        rw [Function.mem_support] at hd; by_contra hc
        apply hd; simp only [psPsi, PowerSeries.coeff_mk, smul_eq_mul]; exact hsupp d hc]
      exact Finset.sum_congr rfl fun d _ => by simp [psPsi, smul_eq_mul]
    rw [hfin, tsum_eq_sum hsupp]
  simp_rw [hcoeff_s, ← tsum_mul_right]
  refine ⟨Summable.of_norm_bounded hdbl_norm.prod (fun k =>
    norm_tsum_le_tsum_norm (hdbl_norm.prod_factor k)), ?_⟩
  exact (Summable.tsum_comm hdbl).symm.trans (tsum_congr fun d => by
    rw [show (fun k : ℕ => hm p d * PowerSeries.coeff k ((1 - psE_R (-1)) ^ d) * z ^ k) =
      (fun k : ℕ => hm p d * (PowerSeries.coeff k ((1 - psE_R (-1)) ^ d) * z ^ k)) by ext k; ring,
      tsum_mul_left, hcoeff_ev d])

private lemma psPsi_subst_eq (p : ℕ) (hp : 1 ≤ p) :
    (psPsi p).subst (1 - psE_R (-1)) =
      PowerSeries.mk fun k =>
        if Even k ∧ 2 * p ≤ k then
          (-4 : ℝ) ^ p * ((k / 2).choose p : ℝ) * (ls (k / 2) : ℝ) / (4 : ℝ) ^ (k / 2)
        else 0 := by
  have hsubst : PowerSeries.HasSubst (1 - psE_R (-1)) := hasSubst_w
  have hFp_abs := psPsi_Fp_abs
  have hcoeff_w : ∀ w : ℝ, 0 < w → w < 1 / 4 →
      let z : ℝ := -Real.log (1 - w)
      ∑' n : ℕ, hm p n * w ^ n =
        ∑' m : ℕ, (-4 : ℝ) ^ p * (m.choose p : ℝ) * (ls m : ℝ) * (z ^ 2 / 4) ^ m :=
    fun w hw0 hw1 => psPsi_coeff_w p hp w hw0 hw1
  have hRHS_def := psPsi_RHS_def p
  have hLHS_eval := psPsi_LHS_eval p hp
  have hR_sum : ∀ z : ℝ, 0 < z → z < 1 / 4 →
      Summable (fun k : ℕ =>
        (if Even k ∧ 2 * p ≤ k then
          (-4 : ℝ) ^ p * ((k / 2).choose p : ℝ) * (ls (k / 2) : ℝ) / (4 : ℝ) ^ (k / 2)
        else 0) * z ^ k) := by
    intro z hz0 hz1
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hz0.le (by linarith : z < 1)).mul_left ((4 : ℝ) ^ p)) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hz0 k)]
    split_ifs with hcond
    · rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (by positivity : (0 : ℝ) < (4 : ℝ) ^ (k / 2))]
      have h1 : ((k / 2).choose p : ℝ) ≤ (2 : ℝ) ^ (k / 2) := by
        exact_mod_cast (by
          by_cases hrm : p ≤ k / 2
          · exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finset.mem_range.mpr (by omega))) (Nat.sum_range_choose (k / 2)).le
          · simp [Nat.choose_eq_zero_of_lt (by omega : k / 2 < p)])
      have h2 : |(ls (k / 2) : ℝ)| ≤ (2 : ℝ) ^ (k / 2) := by exact_mod_cast ls_abs_le (k / 2)
      have h4 : (2 : ℝ) ^ (k / 2) * (2 : ℝ) ^ (k / 2) = (4 : ℝ) ^ (k / 2) := by
        rw [← mul_pow]; norm_num
      have hq : (4 : ℝ) ^ p * ((k / 2).choose p : ℝ) * |(ls (k / 2) : ℝ)| / (4 : ℝ) ^ (k / 2) ≤ (4 : ℝ) ^ p := by
        rw [div_le_iff₀ (by positivity)]
        calc _ ≤ (4 : ℝ) ^ p * (2 : ℝ) ^ (k / 2) * (2 : ℝ) ^ (k / 2) := by gcongr
          _ = (4 : ℝ) ^ p * (4 : ℝ) ^ (k / 2) := by rw [mul_assoc, h4]
      exact mul_le_mul_of_nonneg_right hq (by positivity)
    · simp; positivity
  have hsum_diff : ∀ z : ℝ, 0 < z → z < 1 / 4 →
      Summable (fun k : ℕ => (PowerSeries.coeff k ((psPsi p).subst (1 - psE_R (-1))) -
        if Even k ∧ 2 * p ≤ k then
          (-4 : ℝ) ^ p * ((k / 2).choose p : ℝ) * (ls (k / 2) : ℝ) / (4 : ℝ) ^ (k / 2)
        else 0) * z ^ k) := fun z hz0 hz1 =>
    ((hLHS_eval z hz0 hz1).1.sub (hR_sum z hz0 hz1)).congr fun _ => by ring
  exact PowerSeries.ext fun k => by
    have h0 := real_tsum_pow_eq_zero (by norm_num : (0 : ℝ) < 1 / 4) hsum_diff (fun z hz0 hz1 => by
      have hw0 : 0 < 1 - Real.exp (-z) := by linarith [Real.exp_lt_one_iff.mpr (by linarith : -z < 0)]
      have hw1 : 1 - Real.exp (-z) < 1 / 4 := by linarith [Real.add_one_le_exp (-z)]
      have hcw := hcoeff_w (1 - Real.exp (-z)) hw0 hw1
      simp only [show 1 - (1 - Real.exp (-z)) = Real.exp (-z) by ring, Real.log_exp, neg_neg] at hcw
      have hL := (hLHS_eval z hz0 hz1).2
      have hR := hRHS_def z hz0 hz1
      have hsub := (hLHS_eval z hz0 hz1).1.tsum_sub (hR_sum z hz0 hz1)
      have hR' : ∑' k : ℕ, (if Even k ∧ 2 * p ≤ k then
            (-4 : ℝ) ^ p * ((k / 2).choose p : ℝ) * (ls (k / 2) : ℝ) / (4 : ℝ) ^ (k / 2)
          else 0) * z ^ k =
          ∑' m : ℕ, (-4 : ℝ) ^ p * (m.choose p : ℝ) * (ls m : ℝ) * (z ^ 2 / 4) ^ m := by
        simpa [PowerSeries.coeff_mk] using hR
      rw [hL, hR', hcw, sub_self] at hsub
      rw [show (∑' n : ℕ, (PowerSeries.coeff n (PowerSeries.subst (1 - psE_R (-1)) (psPsi p)) -
        if Even n ∧ 2 * p ≤ n then (-4 : ℝ) ^ p * ((n / 2).choose p : ℝ) * (ls (n / 2) : ℝ) / (4 : ℝ) ^ (n / 2) else 0) * z ^ n) =
        ∑' n : ℕ, (PowerSeries.coeff n (PowerSeries.subst (1 - psE_R (-1)) (psPsi p)) * z ^ n -
          (if Even n ∧ 2 * p ≤ n then (-4 : ℝ) ^ p * ((n / 2).choose p : ℝ) * (ls (n / 2) : ℝ) / (4 : ℝ) ^ (n / 2) else 0) * z ^ n)
        from tsum_congr fun n => by ring, hsub]) k
    simp only [PowerSeries.coeff_mk]; linarith

/- Formal exponential `psExp`, `psPhi_subst_eq`, `Gw_eq_Gp`, and `Gp_coeff_pos`. -/

private noncomputable def psExp (F : PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun k => ∑ n ∈ Finset.range (k + 1),
    (1 / (n.factorial : ℝ)) * PowerSeries.coeff k (F ^ n)

private lemma coeff_pow_eq_zero_of_lt {F : PowerSeries ℝ}
    (h0 : PowerSeries.constantCoeff F = 0) {n k : ℕ} (h : k < n) :
    PowerSeries.coeff k (F ^ n) = 0 := by
  have hd : PowerSeries.X ∣ F := by
    rw [PowerSeries.X_dvd_iff]; exact h0
  obtain ⟨G, rfl⟩ := hd
  rw [mul_pow, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]

private lemma psExp_coeff_eq {F : PowerSeries ℝ} (h0 : PowerSeries.constantCoeff F = 0)
    (N k : ℕ) (hN : k < N) :
    PowerSeries.coeff k (psExp F) =
      ∑ n ∈ Finset.range N, (1 / (n.factorial : ℝ)) * PowerSeries.coeff k (F ^ n) := by
  simp only [psExp, PowerSeries.coeff_mk]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun n hn hn' => ?_
  rw [Finset.mem_range] at hn hn'
  rw [coeff_pow_eq_zero_of_lt h0 (by omega), mul_zero]

private lemma psExp_zero : psExp 0 = 1 := by
  apply PowerSeries.ext; intro k; simp only [psExp, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  cases k with
  | zero => simp
  | succ k =>
    refine Finset.sum_eq_zero fun n _ => ?_
    cases n with
    | zero => simp [PowerSeries.coeff_one]
    | succ n => simp [zero_pow (Nat.succ_ne_zero n)]

private lemma psExp_constantCoeff {F : PowerSeries ℝ} :
    PowerSeries.constantCoeff (psExp F) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [psExp]

private lemma psExp_add {F G : PowerSeries ℝ}
    (hF : PowerSeries.constantCoeff F = 0) (hG : PowerSeries.constantCoeff G = 0) :
    psExp (F + G) = psExp F * psExp G := by
  apply PowerSeries.ext; intro k
  have hFG : PowerSeries.constantCoeff (F + G) = 0 := by rw [map_add, hF, hG, add_zero]
  rw [PowerSeries.coeff_mul, sum_anti_eq_range, psExp_coeff_eq hFG (k + 1) k (Nat.lt_succ_self k)]
  have hl : ∑ n ∈ Finset.range (k + 1), (1 / (n.factorial : ℝ)) * PowerSeries.coeff k ((F + G) ^ n) =
      ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
        (1 / ((i.factorial : ℝ) * (j.factorial : ℝ))) * PowerSeries.coeff k (F ^ i * G ^ j) := by
    have h1 : ∑ n ∈ Finset.range (k + 1), (1 / (n.factorial : ℝ)) * PowerSeries.coeff k ((F + G) ^ n) =
        ∑ x ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun x => x.1 + x.2 ≤ k),
          (1 / ((x.1.factorial : ℝ) * (x.2.factorial : ℝ))) * PowerSeries.coeff k (F ^ x.1 * G ^ x.2) := by
      have hstep : ∀ n ∈ Finset.range (k + 1),
          (1 / (n.factorial : ℝ)) * PowerSeries.coeff k ((F + G) ^ n) =
          ∑ i ∈ Finset.range (n + 1),
            (1 / ((i.factorial : ℝ) * ((n - i).factorial : ℝ))) * PowerSeries.coeff k (F ^ i * G ^ (n - i)) := by
        intro n _; rw [add_pow, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [show F ^ i * G ^ (n - i) * (n.choose i : PowerSeries ℝ) =
            PowerSeries.C (n.choose i : ℝ) * (F ^ i * G ^ (n - i)) by
              simp [mul_comm, map_natCast], PowerSeries.coeff_C_mul]
        have hmul : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) = (n.factorial : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega)
        have hfi : (i.factorial : ℝ) ≠ 0 := by positivity
        have hfk : ((n - i).factorial : ℝ) ≠ 0 := by positivity
        have hfn : (n.factorial : ℝ) ≠ 0 := by positivity
        rw [← mul_assoc]; congr 1; field_simp [hfi, hfk, hfn]; linarith
      rw [Finset.sum_congr rfl hstep, Finset.sum_sigma']
      refine Finset.sum_nbij (fun x => (x.2, x.1 - x.2))
        (fun x hx => by
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx ⊢
          omega)
        (fun x hx y hy h => by
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hx hy
          have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
          cases x; cases y; dsimp at h1 h2 hx hy ⊢; subst h1; congr 1; omega)
        (fun y hy => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hy
          exact ⟨⟨y.1 + y.2, y.1⟩, by
            simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega,
            by ext <;> dsimp <;> omega⟩)
        (fun _ _ => rfl)
    rw [h1, ← Finset.sum_product']
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hx' => ?_
    simp only [Finset.mem_filter, not_and, not_le] at hx'
    have hgt : k < x.1 + x.2 := hx' hx
    have : PowerSeries.coeff k (F ^ x.1 * G ^ x.2) = 0 := by
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun y hy => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy
      by_cases h1 : y.1 < x.1
      · rw [coeff_pow_eq_zero_of_lt hF h1, zero_mul]
      · rw [coeff_pow_eq_zero_of_lt hG (by omega), mul_zero]
    rw [this, mul_zero]
  rw [hl]
  have hr : ∑ m ∈ Finset.range (k + 1),
      PowerSeries.coeff m (psExp F) * PowerSeries.coeff (k - m) (psExp G) =
      ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
        (1 / ((i.factorial : ℝ) * (j.factorial : ℝ))) * PowerSeries.coeff k (F ^ i * G ^ j) := by
    have hstep : ∀ m ∈ Finset.range (k + 1),
        PowerSeries.coeff m (psExp F) * PowerSeries.coeff (k - m) (psExp G) =
        ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
          (1 / ((i.factorial : ℝ) * (j.factorial : ℝ))) *
            (PowerSeries.coeff m (F ^ i) * PowerSeries.coeff (k - m) (G ^ j)) := by
      intro m hm; rw [Finset.mem_range] at hm
      rw [psExp_coeff_eq hF (k + 1) m (by omega), psExp_coeff_eq hG (k + 1) (k - m) (by omega),
          Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, PowerSeries.coeff_mul, sum_anti_eq_range]
  rw [hr]

private lemma psExp_deriv {F : PowerSeries ℝ} (h0 : PowerSeries.constantCoeff F = 0) :
    PowerSeries.derivative ℝ (psExp F) = PowerSeries.derivative ℝ F * psExp F := by
  apply PowerSeries.ext; intro k
  rw [PowerSeries.coeff_derivative, psExp_coeff_eq h0 (k + 2) (k + 1) (by omega),
      Finset.sum_mul, Finset.sum_range_succ']
  simp only [pow_zero, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, mul_zero, add_zero]
  have hL : ∑ n ∈ Finset.range (k + 1),
      (1 / ((n + 1).factorial : ℝ)) * PowerSeries.coeff (k + 1) (F ^ (n + 1)) * ((k : ℝ) + 1) =
      ∑ n ∈ Finset.range (k + 1),
      (1 / (n.factorial : ℝ)) * PowerSeries.coeff k (PowerSeries.derivative ℝ F * F ^ n) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    have hd := congrArg (PowerSeries.coeff k) (psDeriv_pow F (n + 1))
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_smul, smul_eq_mul,
        Nat.add_sub_cancel, mul_comm (F ^ n)] at hd
    rw [Nat.factorial_succ]; push_cast
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    have hfeq : (1 / (((n : ℝ) + 1) * (n.factorial : ℝ))) *
        (PowerSeries.coeff (k + 1) (F ^ (n + 1)) * ((k : ℝ) + 1)) =
        (1 / (((n : ℝ) + 1) * (n.factorial : ℝ))) *
        (((n : ℝ) + 1) * PowerSeries.coeff k (PowerSeries.derivative ℝ F * F ^ n)) := by
      congr 1; push_cast at hd; exact hd
    calc (1 / (((n : ℝ) + 1) * (n.factorial : ℝ))) * PowerSeries.coeff (k + 1) (F ^ (n + 1)) * ((k : ℝ) + 1)
        = (1 / (((n : ℝ) + 1) * (n.factorial : ℝ))) * (PowerSeries.coeff (k + 1) (F ^ (n + 1)) * ((k : ℝ) + 1)) := by ring
      _ = _ := by rw [hfeq]; field_simp [hne]
  have hR : PowerSeries.coeff k (PowerSeries.derivative ℝ F * psExp F) =
      ∑ n ∈ Finset.range (k + 1),
      (1 / (n.factorial : ℝ)) * PowerSeries.coeff k (PowerSeries.derivative ℝ F * F ^ n) := by
    rw [PowerSeries.coeff_mul, sum_anti_eq_range]
    have hstep : ∀ i ∈ Finset.range (k + 1),
        PowerSeries.coeff i (PowerSeries.derivative ℝ F) * PowerSeries.coeff (k - i) (psExp F) =
        ∑ n ∈ Finset.range (k + 1),
          (1 / (n.factorial : ℝ)) * (PowerSeries.coeff i (PowerSeries.derivative ℝ F) * PowerSeries.coeff (k - i) (F ^ n)) := by
      intro i hi; rw [Finset.mem_range] at hi
      rw [psExp_coeff_eq h0 (k + 1) (k - i) (by omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.mul_sum, PowerSeries.coeff_mul, sum_anti_eq_range]
  rw [hR]; push_cast; simp only [zero_mul, add_zero]; exact hL

private lemma psExp_subst {F G : PowerSeries ℝ}
    (hF : PowerSeries.constantCoeff F = 0) (hG : PowerSeries.HasSubst G) :
    (psExp F).subst G = psExp (F.subst G) := by
  have hG0 : PowerSeries.constantCoeff G = 0 := IsNilpotent.eq_zero hG
  have hFG0 : PowerSeries.constantCoeff (F.subst G) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_subst' hG]
    refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
    cases d with
    | zero => simp [show PowerSeries.coeff 0 F = 0 by simpa using hF]
    | succ d => rw [coeff_pow_eq_zero_of_lt hG0 (Nat.succ_pos d), smul_zero]
  apply PowerSeries.ext; intro k
  rw [PowerSeries.coeff_subst' hG, psExp_coeff_eq hFG0 (k + 1) k (Nat.lt_succ_self k)]
  have hfin : ∑ᶠ d : ℕ, PowerSeries.coeff d (psExp F) • PowerSeries.coeff k (G ^ d) =
      ∑ d ∈ Finset.range (k + 1), PowerSeries.coeff d (psExp F) * PowerSeries.coeff k (G ^ d) := by
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (k + 1)) fun d hd => by
      rw [Function.mem_support] at hd; rw [Finset.mem_coe, Finset.mem_range]; by_contra hc; apply hd
      simp [coeff_pow_eq_zero_of_lt hG0 (by omega : k < d)]]
    simp [smul_eq_mul]
  rw [hfin]
  have hstep : ∀ d ∈ Finset.range (k + 1),
      PowerSeries.coeff d (psExp F) * PowerSeries.coeff k (G ^ d) =
      ∑ n ∈ Finset.range (k + 1),
        (1 / (n.factorial : ℝ)) * (PowerSeries.coeff d (F ^ n) * PowerSeries.coeff k (G ^ d)) := by
    intro d hd; rw [Finset.mem_range] at hd
    rw [psExp_coeff_eq hF (k + 1) d (by omega), Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  have hpow_sub : ∀ m : ℕ, (F ^ m).subst G = (F.subst G) ^ m := by
    intro m; induction m with
    | zero => simp only [pow_zero, ps_subst_one hG]
    | succ m ih => rw [pow_succ, pow_succ, PowerSeries.subst_mul hG, ih]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.mul_sum]; congr 1
  rw [← hpow_sub n, PowerSeries.coeff_subst' hG]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (k + 1)) fun d hd => by
    rw [Function.mem_support] at hd; rw [Finset.mem_coe, Finset.mem_range]; by_contra hc; apply hd
    simp [coeff_pow_eq_zero_of_lt hG0 (by omega : k < d)]]
  simp [smul_eq_mul]

private noncomputable def psL : PowerSeries ℝ :=
  PowerSeries.mk fun k => if Even k ∧ 2 ≤ k then (ls (k / 2) : ℝ) / (4 : ℝ) ^ (k / 2) else 0

private noncomputable def psFp (q : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun k =>
    if Even k ∧ 2 * q ≤ k then
      (-4 : ℝ) ^ q * ((k / 2).choose q : ℝ) * (ls (k / 2) : ℝ) / (4 : ℝ) ^ (k / 2)
    else 0

private lemma psFp_zero : psFp 0 = psL := by
  apply PowerSeries.ext; intro k; simp only [psFp, psL, PowerSeries.coeff_mk, pow_zero, Nat.choose_zero_right,
    Nat.cast_one, one_mul, mul_zero]
  by_cases h0 : k = 0
  · subst h0; simp [ls_zero]
  · by_cases he : Even k
    · obtain ⟨m, hm⟩ := he
      simp [show Even k by exact ⟨m, hm⟩, show 2 ≤ k by omega]
    · simp [he]

private lemma psL_const : PowerSeries.constantCoeff psL = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [psL]

private lemma psFp_const (q : ℕ) : PowerSeries.constantCoeff (psFp q) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [psFp, ls_zero]

private lemma psAz_R_eq : psE_R (1 / 2) * psW_R = psAz_R := by
  have hmul : PowerSeries.X * (psE_R (1 / 2) * psW_R) = PowerSeries.X * psAz_R := by
    rw [← mul_assoc, mul_comm PowerSeries.X, mul_assoc, psX_mul_psW_R, mul_sub, mul_one, ← psE_R_add]
    apply PowerSeries.ext; intro k; cases k with
    | zero => simp [psE_R, psAz_R]
    | succ k =>
      rw [PowerSeries.coeff_succ_X_mul, map_sub]; simp only [psE_R, psAz_R, PowerSeries.coeff_mk]
      rw [show (1 / 2 : ℝ) + -1 = -1 / 2 by norm_num]
      by_cases he : Even k
      · rw [if_pos he]; obtain ⟨m, rfl⟩ := he
        have hodd : (-1 / 2 : ℝ) ^ (m + m + 1) = -((1 / 2 : ℝ) ^ (m + m + 1)) := by
          rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, show m + m + 1 = 2 * m + 1 by ring, Odd.neg_pow ⟨m, rfl⟩]
        rw [hodd, neg_div, sub_neg_eq_add, one_div_pow, show m + m + 1 = (m + m) + 1 by omega, pow_succ]
        field_simp; ring
      · rw [if_neg he]; obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp he
        have hev : (-1 / 2 : ℝ) ^ (2 * m + 1 + 1) = (1 / 2 : ℝ) ^ (2 * m + 1 + 1) := by
          rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Even.neg_pow ⟨m + 1, by ring⟩]
        rw [hev, sub_self]
  apply PowerSeries.ext; intro k
  simpa only [PowerSeries.coeff_succ_X_mul] using congrArg (PowerSeries.coeff (k + 1)) hmul

private lemma psAz_R_dL :
    psAz_R * PowerSeries.derivative ℝ psL + PowerSeries.derivative ℝ psAz_R = 0 := by
  apply PowerSeries.ext; intro k
  rw [map_add, map_zero, PowerSeries.coeff_mul, sum_anti_eq_range,
      PowerSeries.coeff_derivative]
  by_cases he : Even k
  · obtain ⟨m, rfl⟩ := he
    have h1 : ∑ i ∈ Finset.range (m + m + 1),
        PowerSeries.coeff i psAz_R * PowerSeries.coeff (m + m - i) (PowerSeries.derivative ℝ psL) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_range] at hi; rw [PowerSeries.coeff_derivative]
        simp only [psAz_R, psL, PowerSeries.coeff_mk]
        by_cases hxe : Even i
        · have hno : ¬ Even (m + m - i + 1) := by obtain ⟨a, ha⟩ := hxe; intro ⟨b, hb⟩; omega
          simp [hno]
        · simp [hxe]
    have h2 : ¬ Even (m + m + 1) := fun ⟨b, hb⟩ => by omega
    rw [h1, zero_add]; simp [psAz_R, h2]
  · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp he
    set M := m + 1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * m + 1 + 1)) Even]
    have hz : ∑ i ∈ (Finset.range (2 * m + 1 + 1)).filter (fun i => ¬ Even i),
        PowerSeries.coeff i psAz_R * PowerSeries.coeff (2 * m + 1 - i) (PowerSeries.derivative ℝ psL) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [Finset.mem_filter] at hi; simp [psAz_R, hi.2]
    rw [hz, add_zero]
    have hre : ∑ i ∈ (Finset.range (2 * m + 1 + 1)).filter Even,
        PowerSeries.coeff i psAz_R * PowerSeries.coeff (2 * m + 1 - i) (PowerSeries.derivative ℝ psL) =
        ∑ j ∈ Finset.Icc 1 M,
          (2 / (4 : ℝ) ^ M) * ((j : ℝ) * (ls j : ℝ) / ((2 * (M - j) + 1).factorial : ℝ)) := by
      symm
      refine Finset.sum_nbij (fun j => 2 * (M - j))
        (fun j hj => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hj ⊢; exact ⟨by omega, ⟨M - j, by ring⟩⟩)
        (fun a ha b hb h => by simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at h; omega)
        (fun i hi => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
          obtain ⟨a, ha⟩ := hi.2
          exact ⟨M - a, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩)
        (fun j hj => by
          simp only [Finset.mem_coe, Finset.mem_Icc] at hj
          rw [PowerSeries.coeff_derivative]; simp only [psAz_R, psL, PowerSeries.coeff_mk]
          have hsub : 2 * m + 1 - 2 * (M - j) + 1 = 2 * j := by omega
          rw [if_pos (show Even (2 * (M - j)) from ⟨M - j, by ring⟩),
              if_pos (show Even (2 * m + 1 - 2 * (M - j) + 1) ∧ 2 ≤ 2 * m + 1 - 2 * (M - j) + 1 from ⟨⟨j, by omega⟩, by omega⟩),
              hsub, show 2 * j / 2 = j by omega]
          have h4 : (2 : ℝ) ^ (2 * (M - j)) * (4 : ℝ) ^ j = (4 : ℝ) ^ M := by
            rw [show (2 : ℝ) ^ (2 * (M - j)) = (4 : ℝ) ^ (M - j) by rw [pow_mul]; norm_num, ← pow_add]
            congr 1; omega
          have hsubq : ((2 * m + 1 - 2 * (M - j) : ℕ) : ℝ) + 1 = 2 * (j : ℝ) := by exact_mod_cast hsub
          rw [← h4, hsubq]; push_cast; field_simp)
    rw [hre, ← Finset.mul_sum]
    have hsum : ∑ j ∈ Finset.Icc 1 M, (j : ℝ) * (ls j : ℝ) / ((2 * (M - j) + 1).factorial : ℝ) =
        -(M : ℝ) / ((2 * M + 1).factorial : ℝ) := by
      have h := ls_sum_eq_zero (by omega : 1 ≤ M)
      have hr : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hr, Finset.sum_insert (by simp)] at h; simp at h
      exact_mod_cast h
    rw [hsum]; simp only [psAz_R, PowerSeries.coeff_mk, show Even (2 * m + 1 + 1) from ⟨M, by omega⟩, ↓reduceIte]
    have h4 : (2 : ℝ) ^ (2 * m + 1 + 1) = (4 : ℝ) ^ M := by
      rw [show 2 * m + 1 + 1 = 2 * M by omega, pow_mul]; norm_num
    have hMq : (M : ℝ) = (m : ℝ) + 1 := by exact_mod_cast (rfl : M = m + 1)
    rw [h4, show 2 * m + 1 + 1 + 1 = 2 * M + 1 by omega, hMq]
    push_cast; field_simp; ring

private lemma psW_R_ode_unique (F G : PowerSeries ℝ)
    (h0 : PowerSeries.constantCoeff F = PowerSeries.constantCoeff G)
    (hF : psAz_R * PowerSeries.derivative ℝ F + PowerSeries.derivative ℝ psAz_R * F = 0)
    (hG : psAz_R * PowerSeries.derivative ℝ G + PowerSeries.derivative ℝ psAz_R * G = 0) :
    F = G := by
  set D := F - G
  have hD0 : PowerSeries.coeff 0 D = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_sub, h0, sub_self]
  have hDode : psAz_R * PowerSeries.derivative ℝ D + PowerSeries.derivative ℝ psAz_R * D = 0 := by
    rw [show PowerSeries.derivative ℝ D = PowerSeries.derivative ℝ F - PowerSeries.derivative ℝ G by simp [D]]
    linear_combination hF - hG
  have hzero : ∀ n : ℕ, PowerSeries.coeff n D = 0 := by
    intro n; induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact hD0
      | succ n =>
        have h := congrArg (PowerSeries.coeff n) hDode
        rw [map_add, map_zero, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
            sum_anti_eq_range,
            sum_anti_eq_range] at h
        have hs1 : ∑ i ∈ Finset.range (n + 1),
            PowerSeries.coeff i psAz_R * PowerSeries.coeff (n - i) (PowerSeries.derivative ℝ D) =
            PowerSeries.coeff (n + 1) D * ((n : ℝ) + 1) := by
          rw [Finset.sum_eq_single 0]
          · rw [Nat.sub_zero, PowerSeries.coeff_derivative]; simp [psAz_R]
          · intro i hi hi0; rw [Finset.mem_range] at hi
            rw [PowerSeries.coeff_derivative, ih (n - i + 1) (by omega), zero_mul, mul_zero]
          · intro hm; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hm
        have hs2 : ∑ i ∈ Finset.range (n + 1),
            PowerSeries.coeff i (PowerSeries.derivative ℝ psAz_R) * PowerSeries.coeff (n - i) D = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [ih (n - i) (by omega), mul_zero]
        rw [hs1, hs2, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_right (by positivity)
  exact PowerSeries.ext fun n => by have := hzero n; simp only [D, map_sub, sub_eq_zero] at this; exact this

private lemma psExp_L_eq :
    psExp psL = psE_R (-1 / 2) * (↑(psW_R_isUnit.unit⁻¹) : PowerSeries ℝ) := by
  set uW := psW_R_isUnit.unit
  have hWi : psW_R * (↑(uW⁻¹) : PowerSeries ℝ) = 1 := Units.mul_inv uW
  have hEinv : psE_R (1 / 2) * psE_R (-1 / 2) = 1 := by
    rw [← psE_R_add, show (1 / 2 : ℝ) + (-1 / 2) = 0 by norm_num, psE_R_zero]
  refine psW_R_ode_unique _ _ ?_ ?_ ?_
  · rw [psExp_constantCoeff, map_mul, show PowerSeries.constantCoeff (psE_R (-1 / 2)) = 1 by simp [psE_R]]
    have h0 := congrArg PowerSeries.constantCoeff hWi
    rw [map_mul, show PowerSeries.constantCoeff psW_R = 1 by simp [psW_R], one_mul, map_one] at h0
    rw [h0, one_mul]
  · rw [psExp_deriv psL_const, ← mul_assoc, ← add_mul, psAz_R_dL, zero_mul]
  · have hprod : psAz_R * (psE_R (-1 / 2) * (↑(uW⁻¹) : PowerSeries ℝ)) = 1 := by
      rw [← psAz_R_eq]; calc psE_R (1 / 2) * psW_R * (psE_R (-1 / 2) * (↑(uW⁻¹) : PowerSeries ℝ))
          = (psE_R (1 / 2) * psE_R (-1 / 2)) * (psW_R * (↑(uW⁻¹) : PowerSeries ℝ)) := by ring
        _ = 1 := by rw [hEinv, hWi, mul_one]
    have hd := congrArg (PowerSeries.derivative ℝ) hprod
    rwa [psDeriv_mul, PowerSeries.derivative_one, add_comm] at hd

private lemma psExp_C_mul_L_eq_cp (y : ℝ) :
    psExp (PowerSeries.C y * psL) =
      PowerSeries.mk fun k => if Even k then ((cp (k / 2)).map (Rat.castHom ℝ)).eval y / (4 : ℝ) ^ (k / 2) else 0 := by
  set Cser : PowerSeries ℝ := PowerSeries.mk fun k => if Even k then ((cp (k / 2)).map (Rat.castHom ℝ)).eval y / (4 : ℝ) ^ (k / 2) else 0
  have hdC : PowerSeries.derivative ℝ Cser = PowerSeries.C y * PowerSeries.derivative ℝ psL * Cser := by
    apply PowerSeries.ext; intro k
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul, sum_anti_eq_range]
    by_cases he : Even k
    · obtain ⟨m, rfl⟩ := he
      have hno : ¬ Even (m + m + 1) := fun ⟨b, hb⟩ => by omega
      simp only [Cser, PowerSeries.coeff_mk, if_neg hno, zero_mul]
      symm; refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi; rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative]
      simp only [psL, Cser, PowerSeries.coeff_mk]
      by_cases he2 : Even (m + m - i)
      · have hno2 : ¬ Even (i + 1) := by obtain ⟨a, ha⟩ := he2; intro ⟨b, hb⟩; omega
        simp [hno2]
      · simp [he2]
    · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp he
      set M := m + 1
      have hL : PowerSeries.coeff (2 * m + 1 + 1) Cser * (((2 * m + 1 : ℕ) : ℝ) + 1) =
          (2 / (4 : ℝ) ^ M) * ((M : ℝ) * ((cp M).map (Rat.castHom ℝ)).eval y) := by
        simp only [Cser, PowerSeries.coeff_mk, show Even (2 * m + 1 + 1) from ⟨M, by omega⟩, ↓reduceIte,
          show (2 * m + 1 + 1) / 2 = M by omega]
        have hMq : (M : ℝ) = (m : ℝ) + 1 := by exact_mod_cast rfl
        rw [hMq]; push_cast; field_simp; ring
      rw [hL, ← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * m + 1 + 1)) (fun i => Even (2 * m + 1 - i))]
      have hz : ∑ i ∈ (Finset.range (2 * m + 1 + 1)).filter (fun i => ¬ Even (2 * m + 1 - i)),
          PowerSeries.coeff i (PowerSeries.C y * PowerSeries.derivative ℝ psL) * PowerSeries.coeff (2 * m + 1 - i) Cser = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [Finset.mem_filter] at hi; simp [Cser, hi.2]
      rw [hz, add_zero]
      have hre : ∑ i ∈ (Finset.range (2 * m + 1 + 1)).filter (fun i => Even (2 * m + 1 - i)),
          PowerSeries.coeff i (PowerSeries.C y * PowerSeries.derivative ℝ psL) * PowerSeries.coeff (2 * m + 1 - i) Cser =
          (2 / (4 : ℝ) ^ M) * (y * ∑ j ∈ Finset.Icc 1 M, (j : ℝ) * (ls j : ℝ) * ((cp (M - j)).map (Rat.castHom ℝ)).eval y) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        symm
        refine Finset.sum_nbij (fun j => 2 * j - 1)
          (fun j hj => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hj ⊢; exact ⟨by omega, ⟨M - j, by omega⟩⟩)
          (fun a ha b hb h => by simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at h; omega)
          (fun i hi => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
            obtain ⟨b, hb⟩ := hi.2
            exact ⟨M - b, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩)
          (fun j hj => by
            simp only [Finset.mem_coe, Finset.mem_Icc] at hj
            rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative]
            simp only [psL, Cser, PowerSeries.coeff_mk]
            have h1 : 2 * j - 1 + 1 = 2 * j := by omega
            have h2 : 2 * m + 1 - (2 * j - 1) = 2 * (M - j) := by omega
            rw [h1, h2, if_pos (show Even (2 * j) ∧ 2 ≤ 2 * j from ⟨⟨j, by ring⟩, by omega⟩),
                if_pos (show Even (2 * (M - j)) from ⟨M - j, by ring⟩),
                show 2 * j / 2 = j by omega, show 2 * (M - j) / 2 = M - j by omega]
            have h4 : (4 : ℝ) ^ j * (4 : ℝ) ^ (M - j) = (4 : ℝ) ^ M := by rw [← pow_add]; congr 1; omega
            have h1q : ((2 * j - 1 : ℕ) : ℝ) + 1 = 2 * (j : ℝ) := by exact_mod_cast h1
            rw [← h4, h1q]; push_cast; field_simp)
      rw [hre]; congr 1
      have hcr := congrArg (fun q : Polynomial ℚ => (q.map (Rat.castHom ℝ)).eval y) (cp_rec (by omega : 1 ≤ M))
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_sum,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_finsetSum,
        eq_ratCast, Rat.cast_mul, Rat.cast_natCast] at hcr
      exact hcr
  -- Uniqueness of F' = y * L' * F with F(0) = 1
  have huniq : ∀ F G : PowerSeries ℝ, PowerSeries.constantCoeff F = PowerSeries.constantCoeff G →
      PowerSeries.derivative ℝ F = PowerSeries.C y * PowerSeries.derivative ℝ psL * F →
      PowerSeries.derivative ℝ G = PowerSeries.C y * PowerSeries.derivative ℝ psL * G →
      F = G := by
    intro F G h0 hF hG; set D := F - G
    have hD0 : PowerSeries.coeff 0 D = 0 := by rw [PowerSeries.coeff_zero_eq_constantCoeff, map_sub, h0, sub_self]
    have hDd : PowerSeries.derivative ℝ D = PowerSeries.C y * PowerSeries.derivative ℝ psL * D := by
      rw [show PowerSeries.derivative ℝ D = PowerSeries.derivative ℝ F - PowerSeries.derivative ℝ G by simp [D]]
      linear_combination hF - hG
    have hz : ∀ n : ℕ, PowerSeries.coeff n D = 0 := fun n => by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        cases n with
        | zero => exact hD0
        | succ n =>
          have h := congrArg (PowerSeries.coeff n) hDd
          rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul, sum_anti_eq_range] at h
          rw [Finset.sum_eq_zero fun i _ => by rw [ih (n - i) (by omega), mul_zero]] at h
          exact (mul_eq_zero.mp h).resolve_right (by positivity)
    exact PowerSeries.ext fun n => by have := hz n; simp only [D, map_sub, sub_eq_zero] at this; exact this
  exact huniq _ _ (by rw [psExp_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff]; simp [Cser, cp_zero, Polynomial.map_one])
    (by rw [psExp_deriv (by rw [map_mul, psL_const, mul_zero]),
      show PowerSeries.derivative ℝ (PowerSeries.C y * psL) = PowerSeries.C y * PowerSeries.derivative ℝ psL by
        rw [psDeriv_mul, PowerSeries.derivative_C, zero_mul, zero_add]]) hdC

private lemma psPhi_subst_eq :
    psPhi_R.subst (1 - psE_R (-1)) = PowerSeries.C (1 / 2) * PowerSeries.X + psL := by
  have hsubst : PowerSeries.HasSubst (1 - psE_R (-1)) := hasSubst_w
  have hphi_ode : (PowerSeries.mk fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) *
        ((PowerSeries.X : PowerSeries ℝ) * PowerSeries.derivative ℝ psPhi_R) =
      (PowerSeries.mk fun _ : ℕ => (1 : ℝ)) -
        (PowerSeries.mk fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) := by
    apply PowerSeries.ext; intro n
    rw [map_sub, PowerSeries.coeff_mul, sum_anti_eq_range]
    cases n with
    | zero => simp [PowerSeries.coeff_zero_X_mul]
    | succ n =>
      have hr : ∑ i ∈ Finset.range (n + 1 + 1),
          PowerSeries.coeff i (PowerSeries.mk fun m : ℕ => 1 / ((m + 1 : ℕ) : ℝ)) *
            PowerSeries.coeff (n + 1 - i) (PowerSeries.X * PowerSeries.derivative ℝ psPhi_R) =
          ∑ j ∈ Finset.Icc 1 (n + 1), (j : ℝ) * (phiQ j : ℝ) / ((n + 1 - j + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_range_succ]
        simp only [Nat.sub_self, PowerSeries.coeff_zero_X_mul, mul_zero, add_zero]
        symm; refine Finset.sum_nbij (fun j => n + 1 - j)
          (fun j hj => by simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega)
          (fun _ _ _ _ h => by simp only [Finset.mem_coe, Finset.mem_Icc] at *; omega)
          (fun i hi => by simp only [Finset.mem_coe, Finset.mem_range] at hi; exact ⟨n + 1 - i, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩)
          (fun j hj => by
            simp only [Finset.mem_coe, Finset.mem_Icc] at hj
            rw [show n + 1 - (n + 1 - j) = j by omega, show j = (j - 1) + 1 by omega,
                PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
            simp only [psPhi_R, PowerSeries.coeff_mk, show j - 1 + 1 = j by omega]
            have hjc : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast (show (j - 1) + 1 = j by omega)
            rw [hjc]; ring)
      rw [hr]
      have hsp : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Ico 1 (n + 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsp, Finset.sum_insert (by simp)]
      have hrecR : ((n + 1 : ℕ) : ℝ) * (phiQ (n + 1) : ℝ) =
          ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) -
            ∑ j ∈ Finset.Ico 1 (n + 1), (j : ℝ) * (phiQ j : ℝ) / ((n + 1 - j + 1 : ℕ) : ℝ) := by
        simpa [Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_sub, Rat.cast_add, Rat.cast_one] using congrArg (fun r : ℚ => (r : ℝ)) (phiQ_rec (by omega : 1 ≤ n + 1))
      simp only [PowerSeries.coeff_mk, Nat.sub_self, zero_add, Nat.cast_one, div_one]
      have hfr : (1 : ℝ) - 1 / ((n : ℝ) + 1 + 1) = ((n : ℝ) + 1) / ((n : ℝ) + 1 + 1) := by
        field_simp [(by positivity : (n : ℝ) + 1 + 1 ≠ 0)]; ring
      push_cast at hrecR ⊢; linarith
  have hlog_sub : (PowerSeries.mk fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)).subst (1 - psE_R (-1)) =
      ↑(psW_R_isUnit.unit⁻¹) := by
    have h1 : (1 - psE_R (-1)) * (PowerSeries.mk fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)).subst (1 - psE_R (-1)) =
        PowerSeries.X := by
      have hmul : (PowerSeries.X * PowerSeries.mk fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) =
          PowerSeries.mk fun n : ℕ => if n = 0 then (0 : ℝ) else 1 / (n : ℝ) := by
        apply PowerSeries.ext; intro n; cases n with
        | zero => simp [PowerSeries.coeff_zero_X_mul]
        | succ n => rw [PowerSeries.coeff_succ_X_mul]; simp
      have hdl : PowerSeries.derivative ℝ ((PowerSeries.mk fun n : ℕ => if n = 0 then (0 : ℝ) else 1 / (n : ℝ)).subst (1 - psE_R (-1))) = 1 := by
        rw [PowerSeries.derivative_subst hsubst]
        have hd : PowerSeries.derivative ℝ (PowerSeries.mk fun n : ℕ => if n = 0 then (0 : ℝ) else 1 / (n : ℝ)) =
            PowerSeries.mk fun _ : ℕ => (1 : ℝ) := by
          apply PowerSeries.ext; intro n; rw [PowerSeries.coeff_derivative]; simp [Nat.succ_ne_zero]; field_simp
        rw [hd]
        have hgeom : (PowerSeries.mk fun _ : ℕ => (1 : ℝ)).subst (1 - psE_R (-1)) * psE_R (-1) = 1 := by
          have hg1 : (PowerSeries.mk fun _ : ℕ => (1 : ℝ)) * (1 - PowerSeries.X) = 1 := by
            apply PowerSeries.ext; intro n; cases n with
            | zero => simp
            | succ n => rw [mul_sub, mul_one, map_sub, mul_comm _ PowerSeries.X, PowerSeries.coeff_succ_X_mul]; simp
          have := congrArg (PowerSeries.subst (1 - psE_R (-1))) hg1
          rw [PowerSeries.subst_mul hsubst, PowerSeries.subst_sub hsubst, ps_subst_one hsubst,
              PowerSeries.subst_X hsubst, show 1 - (1 - psE_R (-1)) = psE_R (-1) by ring] at this
          exact this
        have hdg : PowerSeries.derivative ℝ (1 - psE_R (-1)) = psE_R (-1) := by
          rw [map_sub, PowerSeries.derivative_one, psE_R_deriv]; simp
        rw [hdg, hgeom]
      have hconst0 : PowerSeries.constantCoeff ((PowerSeries.mk fun n : ℕ => if n = 0 then (0 : ℝ) else 1 / (n : ℝ)).subst (1 - psE_R (-1))) = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_subst' hsubst]
        refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
        cases d with
        | zero => simp
        | succ d => rw [coeff_pow_eq_zero_of_lt (IsNilpotent.eq_zero hsubst) (Nat.succ_pos d), smul_zero]
      have heqX : (PowerSeries.mk fun n : ℕ => if n = 0 then (0 : ℝ) else 1 / (n : ℝ)).subst (1 - psE_R (-1)) = PowerSeries.X := by
        apply PowerSeries.ext; intro n; cases n with
        | zero => simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hconst0
        | succ n =>
          have := congrArg (PowerSeries.coeff n) hdl
          rw [PowerSeries.coeff_derivative] at this
          simp only [PowerSeries.coeff_one, PowerSeries.coeff_X] at this ⊢
          by_cases hn0 : n = 0
          · subst hn0; simp at this ⊢; exact this
          · simp [hn0] at this ⊢; exact this.resolve_right (by positivity)
      rw [← hmul, PowerSeries.subst_mul hsubst, PowerSeries.subst_X hsubst] at heqX
      exact heqX
    set uW := psW_R_isUnit.unit
    conv_lhs at h1 => arg 1; rw [← psX_mul_psW_R]
    have h2 : PowerSeries.X * (psW_R * (PowerSeries.mk fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)).subst (1 - psE_R (-1))) =
        PowerSeries.X * 1 := by simpa only [mul_assoc, mul_one] using h1
    have h3 : psW_R * (PowerSeries.mk fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)).subst (1 - psE_R (-1)) = 1 :=
      PowerSeries.ext fun n => by simpa only [PowerSeries.coeff_succ_X_mul] using congrArg (PowerSeries.coeff (n + 1)) h2
    calc _ = (↑(uW⁻¹) : PowerSeries ℝ) * (psW_R * _) := by
            rw [← mul_assoc, show (↑(uW⁻¹) : PowerSeries ℝ) * psW_R = 1 from Units.inv_mul uW, one_mul]
      _ = ↑(uW⁻¹) := by rw [h3, mul_one]
  have h1_w : (1 - psE_R (-1)) * PowerSeries.derivative ℝ (psPhi_R.subst (1 - psE_R (-1))) =
      psW_R - psE_R (-1) := by
    set uW := psW_R_isUnit.unit
    have hWi : psW_R * (↑(uW⁻¹) : PowerSeries ℝ) = 1 := Units.mul_inv uW
    have hg1 : (PowerSeries.mk fun _ : ℕ => (1 : ℝ)).subst (1 - psE_R (-1)) * psE_R (-1) = 1 := by
      have hg : (PowerSeries.mk fun _ : ℕ => (1 : ℝ)) * (1 - PowerSeries.X) = 1 := by
        apply PowerSeries.ext; intro n; cases n with
        | zero => simp
        | succ n => rw [mul_sub, mul_one, map_sub, mul_comm _ PowerSeries.X, PowerSeries.coeff_succ_X_mul]; simp
      have := congrArg (PowerSeries.subst (1 - psE_R (-1))) hg
      rw [PowerSeries.subst_mul hsubst, PowerSeries.subst_sub hsubst, ps_subst_one hsubst,
          PowerSeries.subst_X hsubst, show 1 - (1 - psE_R (-1)) = psE_R (-1) by ring] at this
      exact this
    have hsub_ode := congrArg (PowerSeries.subst (1 - psE_R (-1))) hphi_ode
    rw [PowerSeries.subst_mul hsubst, PowerSeries.subst_mul hsubst, PowerSeries.subst_X hsubst,
        PowerSeries.subst_sub hsubst, hlog_sub] at hsub_ode
    have hd_sub : PowerSeries.derivative ℝ (psPhi_R.subst (1 - psE_R (-1))) =
        (PowerSeries.derivative ℝ psPhi_R).subst (1 - psE_R (-1)) * psE_R (-1) := by
      rw [PowerSeries.derivative_subst hsubst, map_sub, PowerSeries.derivative_one, psE_R_deriv]
      simp only [map_neg, map_one, neg_mul, one_mul, zero_sub, neg_neg]
    have hm := congrArg (fun S => psW_R * (psE_R (-1) * S)) hsub_ode
    rw [hd_sub]
    have hWi' : (↑(uW⁻¹) : PowerSeries ℝ) * psW_R = 1 := Units.inv_mul uW
    have hL : (1 - psE_R (-1)) * ((PowerSeries.derivative ℝ psPhi_R).subst (1 - psE_R (-1)) * psE_R (-1)) =
        psW_R * (psE_R (-1) * ((↑(uW⁻¹) : PowerSeries ℝ) * ((1 - psE_R (-1)) * (PowerSeries.derivative ℝ psPhi_R).subst (1 - psE_R (-1))))) := by
      calc _ = (psW_R * (↑(uW⁻¹) : PowerSeries ℝ)) * ((1 - psE_R (-1)) * ((PowerSeries.derivative ℝ psPhi_R).subst (1 - psE_R (-1)) * psE_R (-1))) := by rw [hWi, one_mul]
        _ = _ := by ring
    rw [hL, hm]
    calc psW_R * (psE_R (-1) * ((PowerSeries.mk fun _ : ℕ => (1 : ℝ)).subst (1 - psE_R (-1)) - ↑(uW⁻¹)))
        = psW_R * ((PowerSeries.mk fun _ : ℕ => (1 : ℝ)).subst (1 - psE_R (-1)) * psE_R (-1)) -
            psE_R (-1) * (psW_R * ↑(uW⁻¹)) := by ring
      _ = psW_R - psE_R (-1) := by rw [hg1, hWi, mul_one, mul_one]
  have hd_eq : PowerSeries.derivative ℝ (psPhi_R.subst (1 - psE_R (-1))) =
      PowerSeries.C (1 / 2) + PowerSeries.derivative ℝ psL := by
    set uW := psW_R_isUnit.unit
    have hRHS : (1 - psE_R (-1)) * (PowerSeries.C (1 / 2) + PowerSeries.derivative ℝ psL) = psW_R - psE_R (-1) := by
      rw [← psX_mul_psW_R]
      have hdW : psW_R * PowerSeries.derivative ℝ psL + PowerSeries.derivative ℝ psW_R +
          PowerSeries.C (1 / 2) * psW_R = 0 := by
        have h := psAz_R_dL
        have hdAz : PowerSeries.derivative ℝ psAz_R =
            PowerSeries.C (1 / 2) * (psE_R (1 / 2) * psW_R) + psE_R (1 / 2) * PowerSeries.derivative ℝ psW_R := by
          rw [← psAz_R_eq, psDeriv_mul, psE_R_deriv]; ring
        rw [hdAz, ← psAz_R_eq] at h
        have hEinv : psE_R (-1 / 2) * psE_R (1 / 2) = 1 := by
          rw [← psE_R_add, show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, psE_R_zero]
        have hm := congrArg (fun S => psE_R (-1 / 2) * S) h
        simp only [mul_zero] at hm
        linear_combination hm - (psW_R * PowerSeries.derivative ℝ psL +
          PowerSeries.C (1 / 2) * psW_R + PowerSeries.derivative ℝ psW_R) * hEinv
      linear_combination PowerSeries.X * hdW - psX_mul_dW_R
    have hmul : PowerSeries.X * (psW_R * PowerSeries.derivative ℝ (psPhi_R.subst (1 - psE_R (-1)))) =
        PowerSeries.X * (psW_R * (PowerSeries.C (1 / 2) + PowerSeries.derivative ℝ psL)) := by
      simp only [← mul_assoc, psX_mul_psW_R]; exact h1_w.trans hRHS.symm
    have h2 : psW_R * PowerSeries.derivative ℝ (psPhi_R.subst (1 - psE_R (-1))) =
        psW_R * (PowerSeries.C (1 / 2) + PowerSeries.derivative ℝ psL) :=
      PowerSeries.ext fun n => by simpa only [PowerSeries.coeff_succ_X_mul] using congrArg (PowerSeries.coeff (n + 1)) hmul
    have h3 := congrArg (fun S => (↑(uW⁻¹) : PowerSeries ℝ) * S) h2
    have hWi' : (↑(uW⁻¹) : PowerSeries ℝ) * psW_R = 1 := Units.inv_mul uW
    simpa only [← mul_assoc, hWi', one_mul] using h3
  exact PowerSeries.ext fun n => by
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_mul, PowerSeries.constantCoeff_X,
          mul_zero, zero_add, psL_const, ← PowerSeries.coeff_zero_eq_constantCoeff,
          PowerSeries.coeff_subst' hsubst]
      refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
      cases d with
      | zero => simp [psPhi_R, phiQ_zero]
      | succ d => rw [coeff_pow_eq_zero_of_lt (IsNilpotent.eq_zero hsubst) (Nat.succ_pos d), smul_zero]
    | succ n =>
      have h := congrArg (PowerSeries.coeff n) hd_eq
      rw [PowerSeries.coeff_derivative, map_add, PowerSeries.coeff_derivative] at h
      have h' : PowerSeries.coeff (n + 1) (PowerSeries.C (1 / 2) * PowerSeries.X + psL) * ((n : ℝ) + 1) =
          PowerSeries.coeff n (PowerSeries.C (1 / 2) + PowerSeries.derivative ℝ psL) := by
        rw [← PowerSeries.coeff_derivative,
            show PowerSeries.derivative ℝ (PowerSeries.C (1 / 2) * PowerSeries.X + psL) =
              PowerSeries.C (1 / 2) + PowerSeries.derivative ℝ psL by
                rw [map_add, psDeriv_mul, PowerSeries.derivative_C, PowerSeries.derivative_X]; simp]
      rw [map_add (PowerSeries.coeff n), PowerSeries.coeff_derivative] at h'
      exact mul_right_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0) (by linarith)

private noncomputable def gw_fpP : ℕ → ℕ → PowerSeries ℝ := Nat.rec (fun q => if q = 0 then 1 else 0)
  (fun _ prev q => ∑ r ∈ Finset.Icc 1 q, psFp r * prev (q - r))

private lemma gw_psiP_sub (j q : ℕ) : (psiP j q).subst (1 - psE_R (-1)) = gw_fpP j q := by
  have hsubst : PowerSeries.HasSubst (1 - psE_R (-1)) := hasSubst_w
  induction j generalizing q with
  | zero =>
    dsimp [psiP, gw_fpP]
    split_ifs
    · exact ps_subst_one hsubst
    · rw [show (0 : PowerSeries ℝ) = PowerSeries.C (0 : ℝ) from (map_zero (PowerSeries.C : ℝ →+* PowerSeries ℝ)).symm, PowerSeries.subst_C]
      simp only [map_zero]
  | succ j ih =>
    dsimp [psiP, gw_fpP]; rw [ps_subst_sum _ _ hsubst]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_Icc] at hr
    rw [PowerSeries.subst_mul hsubst, psPsi_subst_eq r hr.1, ih (q - r)]; rfl

private lemma gw_Cpow_eq (p : ℕ) (y : ℝ) :
    psExp (PowerSeries.C y * psL) *
      ∑ j ∈ Finset.range (p + 1), PowerSeries.C (y ^ j / (j.factorial : ℝ)) * gw_fpP j p =
      PowerSeries.mk fun m =>
        if Even m ∧ 2 * p ≤ m then
          (-1 : ℝ) ^ p * ((m / 2).choose p : ℝ) / (4 : ℝ) ^ (m / 2 - p) * ((cp (m / 2)).map (Rat.castHom ℝ)).eval y
        else 0 := by
  -- Prove by induction on m (matching [u^p] of cp_rec with L_u = sum_{q=0}^p u^q psFp q)!
  set Mser : ℕ → PowerSeries ℝ := fun q =>
    PowerSeries.mk fun m =>
      if Even m ∧ 2 * q ≤ m then
        (-1 : ℝ) ^ q * ((m / 2).choose q : ℝ) / (4 : ℝ) ^ (m / 2 - q) * ((cp (m / 2)).map (Rat.castHom ℝ)).eval y
      else 0
  have hMser_eq : ∀ q : ℕ, psExp (PowerSeries.C y * psL) *
      ∑ j ∈ Finset.range (q + 1), PowerSeries.C (y ^ j / (j.factorial : ℝ)) * gw_fpP j q = Mser q := by
    -- Prove via exact ODE in z: d/dz (Mser q) = y * sum_{r=0}^q d(psFp r) * Mser (q - r)!
    intro q; induction q using Nat.strong_induction_on with
    | h q ih =>
      have hd_LHS : PowerSeries.derivative ℝ (psExp (PowerSeries.C y * psL) *
          ∑ j ∈ Finset.range (q + 1), PowerSeries.C (y ^ j / (j.factorial : ℝ)) * gw_fpP j q) =
          PowerSeries.C y * ∑ r ∈ Finset.range (q + 1), PowerSeries.derivative ℝ (psFp r) *
            (psExp (PowerSeries.C y * psL) * ∑ j ∈ Finset.range (q - r + 1),
              PowerSeries.C (y ^ j / (j.factorial : ℝ)) * gw_fpP j (q - r)) := by
        have hd_fp : ∀ j r : ℕ, PowerSeries.derivative ℝ (gw_fpP (j + 1) r) =
            ((j + 1 : ℕ) : ℝ) • ∑ s ∈ Finset.Icc 1 r, PowerSeries.derivative ℝ (psFp s) * gw_fpP j (r - s) := by
          intro j; induction j with
          | zero =>
            intro r; dsimp [gw_fpP]
            rw [map_sum]; simp only [Nat.cast_one, one_smul]
            refine Finset.sum_congr rfl fun s hs => ?_
            rw [Finset.mem_Icc] at hs
            by_cases hsr : s = r
            · subst hsr; simp [PowerSeries.derivative_one]
            · have hrs : r - s ≠ 0 := by omega
              rw [if_neg hrs, mul_zero, map_zero, mul_zero]
          | succ j ihj =>
            intro r
            rw [show gw_fpP (j + 1 + 1) r = ∑ s ∈ Finset.Icc 1 r, psFp s * gw_fpP (j + 1) (r - s) from rfl, map_sum]
            have h1 : ∀ s ∈ Finset.Icc 1 r,
                PowerSeries.derivative ℝ (psFp s * gw_fpP (j + 1) (r - s)) =
                PowerSeries.derivative ℝ (psFp s) * gw_fpP (j + 1) (r - s) +
                  psFp s * (((j + 1 : ℕ) : ℝ) • ∑ t ∈ Finset.Icc 1 (r - s), PowerSeries.derivative ℝ (psFp t) * gw_fpP j (r - s - t)) := by
              intro s _; rw [psDeriv_mul, ihj (r - s)]
            rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
            have hswap : ∑ s ∈ Finset.Icc 1 r, psFp s *
                ∑ t ∈ Finset.Icc 1 (r - s), PowerSeries.derivative ℝ (psFp t) * gw_fpP j (r - s - t) =
                ∑ t ∈ Finset.Icc 1 r, PowerSeries.derivative ℝ (psFp t) * gw_fpP (j + 1) (r - t) := by
              simp_rw [Finset.mul_sum]
              have hL : ∑ s ∈ Finset.Icc 1 r, ∑ t ∈ Finset.Icc 1 (r - s),
                  psFp s * (PowerSeries.derivative ℝ (psFp t) * gw_fpP j (r - s - t)) =
                  ∑ x ∈ (Finset.Icc 1 r ×ˢ Finset.Icc 1 r).filter (fun x => x.1 + x.2 ≤ r),
                    psFp x.1 * (PowerSeries.derivative ℝ (psFp x.2) * gw_fpP j (r - x.1 - x.2)) := by
                rw [Finset.sum_filter, Finset.sum_product]
                refine Finset.sum_congr rfl fun s hs => ?_
                rw [Finset.mem_Icc] at hs; rw [← Finset.sum_filter]
                congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
              have hR : ∑ t ∈ Finset.Icc 1 r, PowerSeries.derivative ℝ (psFp t) * gw_fpP (j + 1) (r - t) =
                  ∑ y ∈ (Finset.Icc 1 r ×ˢ Finset.Icc 1 r).filter (fun y => y.1 + y.2 ≤ r),
                    psFp y.1 * (PowerSeries.derivative ℝ (psFp y.2) * gw_fpP j (r - y.1 - y.2)) := by
                rw [Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
                refine Finset.sum_congr rfl fun t ht => ?_
                rw [Finset.mem_Icc] at ht; dsimp [gw_fpP]; rw [Finset.mul_sum, ← Finset.sum_filter]
                have heq : (Finset.Icc 1 r).filter (fun s => s + t ≤ r) = Finset.Icc 1 (r - t) := by
                  ext s; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
                rw [heq]; refine Finset.sum_congr rfl fun s _ => ?_
                rw [show r - t - s = r - s - t by omega]; ring
              rw [hL, hR]
            have hsm : ∑ s ∈ Finset.Icc 1 r, psFp s * (((j + 1 : ℕ) : ℝ) • ∑ t ∈ Finset.Icc 1 (r - s),
                PowerSeries.derivative ℝ (psFp t) * gw_fpP j (r - s - t)) =
                ((j + 1 : ℕ) : ℝ) • ∑ s ∈ Finset.Icc 1 r, psFp s *
                  ∑ t ∈ Finset.Icc 1 (r - s), PowerSeries.derivative ℝ (psFp t) * gw_fpP j (r - s - t) := by
              rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun s _ => by rw [mul_smul_comm]
            rw [hsm, hswap, show ((j + 1 + 1 : ℕ) : ℝ) = 1 + ((j + 1 : ℕ) : ℝ) by push_cast; ring, add_smul, one_smul]
        rw [psDeriv_mul, psExp_deriv (by rw [map_mul, psL_const, mul_zero]),
            show PowerSeries.derivative ℝ (PowerSeries.C y * psL) = PowerSeries.C y * PowerSeries.derivative ℝ psL by
              rw [psDeriv_mul, PowerSeries.derivative_C, zero_mul, zero_add]]
        rw [map_sum, Finset.sum_range_succ' (f := fun j => PowerSeries.derivative ℝ (PowerSeries.C (y ^ j / (j.factorial : ℝ)) * gw_fpP j q))]
        have hz0 : PowerSeries.derivative ℝ (PowerSeries.C (y ^ 0 / ((0 : ℕ).factorial : ℝ)) * gw_fpP 0 q) = 0 := by
          dsimp [gw_fpP]; split_ifs <;> simp [PowerSeries.derivative_one]
        rw [hz0, add_zero]
        have hfp_term : ∀ j ∈ Finset.range q,
            PowerSeries.derivative ℝ (PowerSeries.C (y ^ (j + 1) / ((j + 1).factorial : ℝ)) * gw_fpP (j + 1) q) =
            PowerSeries.C y * ∑ s ∈ Finset.Icc 1 q, PowerSeries.derivative ℝ (psFp s) *
              (PowerSeries.C (y ^ j / (j.factorial : ℝ)) * gw_fpP j (q - s)) := by
          intro j _
          rw [psDeriv_mul, PowerSeries.derivative_C, zero_mul, zero_add, hd_fp j q,
              PowerSeries.smul_eq_C_mul, ← mul_assoc, ← map_mul, Nat.factorial_succ]
          have hfac : y ^ (j + 1) / (((j + 1 : ℕ) * j.factorial : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) =
              y * (y ^ j / (j.factorial : ℝ)) := by
            push_cast; rw [pow_succ']; field_simp [(by positivity : (j : ℝ) + 1 ≠ 0)]
          rw [hfac, map_mul, mul_assoc, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun s _ => by ring
        rw [Finset.sum_congr rfl hfp_term, ← Finset.mul_sum, Finset.sum_comm]
        rw [Finset.sum_range_succ' (f := fun r => PowerSeries.derivative ℝ (psFp r) * _)]
        simp only [Nat.sub_zero, psFp_zero]
        have hfp_zero : ∀ j r : ℕ, r < j → gw_fpP j r = 0 := by
          intro j; induction j with
          | zero => intro r hr; omega
          | succ j ihj =>
            intro r hr; dsimp [gw_fpP]
            exact Finset.sum_eq_zero fun s hs => by
              rw [Finset.mem_Icc] at hs; change psFp s * gw_fpP j (r - s) = 0; rw [ihj (r - s) (by omega), mul_zero]
        have hre : ∑ s ∈ Finset.range q, PowerSeries.derivative ℝ (psFp (s + 1)) *
            (psExp (PowerSeries.C y * psL) * ∑ j ∈ Finset.range (q - (s + 1) + 1),
              PowerSeries.C (y ^ j / (j.factorial : ℝ)) * gw_fpP j (q - (s + 1))) =
            psExp (PowerSeries.C y * psL) * ∑ s ∈ Finset.Icc 1 q, PowerSeries.derivative ℝ (psFp s) *
              ∑ j ∈ Finset.range q, PowerSeries.C (y ^ j / (j.factorial : ℝ)) * gw_fpP j (q - s) := by
          rw [Finset.mul_sum]
          refine Finset.sum_nbij (fun s => s + 1)
            (fun s hs => by simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Icc] at hs ⊢; omega)
            (fun _ _ _ _ h => by dsimp only at h; omega)
            (fun s hs => by simp only [Finset.mem_coe, Finset.mem_Icc] at hs; exact ⟨s - 1, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩)
            (fun s hs => by
              simp only [Finset.mem_coe, Finset.mem_range] at hs
              have hcut : ∑ j ∈ Finset.range q, PowerSeries.C (y ^ j / (j.factorial : ℝ)) * gw_fpP j (q - (s + 1)) =
                  ∑ j ∈ Finset.range (q - (s + 1) + 1), PowerSeries.C (y ^ j / (j.factorial : ℝ)) * gw_fpP j (q - (s + 1)) := by
                symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hj' => ?_
                rw [Finset.mem_range] at hj hj'; rw [hfp_zero j (q - (s + 1)) (by omega), mul_zero]
              rw [hcut]; ring)
        rw [mul_add, hre]
        have hsm : ∑ s ∈ Finset.Icc 1 q, ∑ j ∈ Finset.range q,
              PowerSeries.derivative ℝ (psFp s) * (PowerSeries.C (y ^ j / (j.factorial : ℝ)) * gw_fpP j (q - s)) =
            ∑ s ∈ Finset.Icc 1 q, PowerSeries.derivative ℝ (psFp s) *
              ∑ j ∈ Finset.range q, PowerSeries.C (y ^ j / (j.factorial : ℝ)) * gw_fpP j (q - s) :=
          Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
        rw [hsm]; ring
      have hd_RHS : PowerSeries.derivative ℝ (Mser q) =
          PowerSeries.C y * ∑ r ∈ Finset.range (q + 1), PowerSeries.derivative ℝ (psFp r) * Mser (q - r) := by
        apply PowerSeries.ext; intro m
        rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, map_sum, Finset.mul_sum]
        by_cases he : Even m
        · obtain ⟨a, rfl⟩ := he
          have hno : ¬ Even (a + a + 1) := fun ⟨b, hb⟩ => by omega
          simp only [Mser, PowerSeries.coeff_mk, if_neg (fun h : Even (a + a + 1) ∧ _ => hno h.1), zero_mul]
          symm; refine Finset.sum_eq_zero fun r _ => ?_
          rw [PowerSeries.coeff_mul, sum_anti_eq_range,
              Finset.sum_eq_zero fun i hi => by
                rw [Finset.mem_range] at hi; rw [PowerSeries.coeff_derivative]
                simp only [psFp, Mser, PowerSeries.coeff_mk]
                by_cases he2 : Even (a + a - i)
                · have hno2 : ¬ Even (i + 1) := by obtain ⟨b, hb⟩ := he2; intro ⟨c, hc⟩; omega
                  simp [hno2]
                · simp [he2], mul_zero]
        · obtain ⟨a, rfl⟩ := Nat.not_even_iff_odd.mp he
          set M := a + 1
          by_cases hqM : q ≤ M
          · have hL : PowerSeries.coeff (2 * a + 1 + 1) (Mser q) * ((2 * a + 1 : ℝ) + 1) =
                (-1 : ℝ) ^ q * (M.choose q : ℝ) / (4 : ℝ) ^ (M - q) * (2 * ((M : ℝ) * ((cp M).map (Rat.castHom ℝ)).eval y)) := by
              simp only [Mser, PowerSeries.coeff_mk,
                if_pos (⟨⟨M, by omega⟩, by omega⟩ : Even (2 * a + 1 + 1) ∧ 2 * q ≤ 2 * a + 1 + 1),
                show (2 * a + 1 + 1) / 2 = M by omega]
              dsimp only [M]; push_cast; ring
            push_cast at hL ⊢; rw [hL]
            have hcr := congrArg (fun q : Polynomial ℚ => (q.map (Rat.castHom ℝ)).eval y) (cp_rec (by omega : 1 ≤ M))
            simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_sum,
              Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_finsetSum,
              eq_ratCast, Rat.cast_mul, Rat.cast_natCast] at hcr
            have hRterm : ∀ r ∈ Finset.range (q + 1),
                y * PowerSeries.coeff (2 * a + 1) (PowerSeries.derivative ℝ (psFp r) * Mser (q - r)) =
                2 * y * (-1 : ℝ) ^ q / (4 : ℝ) ^ (M - q) *
                  ∑ j ∈ Finset.Icc 1 (M - (q - r)),
                    (j.choose r : ℝ) * ((M - j).choose (q - r) : ℝ) * (j : ℝ) * (ls j : ℝ) * ((cp (M - j)).map (Rat.castHom ℝ)).eval y := by
              intro r hr; rw [Finset.mem_range] at hr
              rw [PowerSeries.coeff_mul, sum_anti_eq_range,
                  ← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * a + 1 + 1)) (fun i => Even (2 * a + 1 - i) ∧ 2 * (q - r) ≤ 2 * a + 1 - i)]
              have hz : ∑ i ∈ (Finset.range (2 * a + 1 + 1)).filter (fun i => ¬(Even (2 * a + 1 - i) ∧ 2 * (q - r) ≤ 2 * a + 1 - i)),
                  PowerSeries.coeff i (PowerSeries.derivative ℝ (psFp r)) * PowerSeries.coeff (2 * a + 1 - i) (Mser (q - r)) = 0 :=
                Finset.sum_eq_zero fun i hi => by rw [Finset.mem_filter] at hi; simp [Mser, hi.2]
              rw [hz, add_zero, Finset.mul_sum, Finset.mul_sum]
              symm; refine Finset.sum_nbij (fun j => 2 * j - 1)
                (fun j hj => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hj ⊢; exact ⟨by omega, ⟨M - j, by omega⟩, by omega⟩)
                (fun _ _ _ _ h => by simp only [Finset.mem_coe, Finset.mem_Icc] at *; omega)
                (fun i hi => by
                  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
                  obtain ⟨b, hb⟩ := hi.2.1
                  have hge : 2 * (q - r) ≤ 2 * a + 1 - i := hi.2.2
                  exact ⟨M - b, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩)
                (fun j hj => by
                  simp only [Finset.mem_coe, Finset.mem_Icc] at hj
                  rw [PowerSeries.coeff_derivative]; simp only [psFp, Mser, PowerSeries.coeff_mk]
                  rw [show 2 * j - 1 + 1 = 2 * j by omega, show 2 * a + 1 - (2 * j - 1) = 2 * (M - j) by omega,
                      show 2 * j / 2 = j by omega, show 2 * (M - j) / 2 = M - j by omega,
                      if_pos (⟨⟨M - j, by ring⟩, by omega⟩ : Even (2 * (M - j)) ∧ _)]
                  by_cases hjr : r ≤ j
                  · rw [if_pos (⟨⟨j, by ring⟩, by omega⟩ : Even (2 * j) ∧ _)]
                    have h4 : (4 : ℝ) ^ j * (4 : ℝ) ^ (M - j - (q - r)) = (4 : ℝ) ^ r * (4 : ℝ) ^ (M - q) := by
                      rw [← pow_add, ← pow_add]; congr 1; omega
                    have h4a : (-4 : ℝ) ^ r = (-1 : ℝ) ^ r * (4 : ℝ) ^ r := by
                      rw [show (-4 : ℝ) = (-1 : ℝ) * 4 by ring, mul_pow]
                    have hsg : (-1 : ℝ) ^ r * (-1 : ℝ) ^ (q - r) = (-1 : ℝ) ^ q := by
                      rw [← pow_add]; congr 1; omega
                    rw [h4a]; push_cast
                    have hp4 : (4 : ℝ) ^ j * (4 : ℝ) ^ (M - j - (q - r)) ≠ 0 := by positivity
                    field_simp [hp4, (by positivity : (4 : ℝ) ^ (M - q) ≠ 0)]
                    have hj_eq : ((2 * j - 1 : ℕ) : ℝ) + 1 = 2 * (j : ℝ) := by
                      exact_mod_cast (show (2 * j - 1) + 1 = 2 * j by omega)
                    rw [hj_eq, ← hsg]
                    linear_combination (2 * y * ((-1 : ℝ) ^ r * (-1 : ℝ) ^ (q - r)) * (j.choose r : ℝ) * ((M - j).choose (q - r) : ℝ) * (j : ℝ) * (ls j : ℝ) * ((cp (M - j)).map (Rat.castHom ℝ)).eval y) * h4
                  · simp [Nat.choose_eq_zero_of_lt (by omega : j < r), show ¬(Even (2 * j) ∧ 2 * r ≤ 2 * j) by omega])
            -- Wait: Vandermonde! sum_{r=0}^q C(j, r) * C(M - j, q - r) = C(M, q)!
            rw [Finset.sum_congr rfl hRterm, ← Finset.mul_sum]
            have hvand : ∑ r ∈ Finset.range (q + 1), ∑ j ∈ Finset.Icc 1 (M - (q - r)),
                (j.choose r : ℝ) * ((M - j).choose (q - r) : ℝ) * (j : ℝ) * (ls j : ℝ) * ((cp (M - j)).map (Rat.castHom ℝ)).eval y =
                (M.choose q : ℝ) * ∑ j ∈ Finset.Icc 1 M, (j : ℝ) * (ls j : ℝ) * ((cp (M - j)).map (Rat.castHom ℝ)).eval y := by
              have hext : ∀ r ∈ Finset.range (q + 1),
                  ∑ j ∈ Finset.Icc 1 (M - (q - r)),
                    (j.choose r : ℝ) * ((M - j).choose (q - r) : ℝ) * (j : ℝ) * (ls j : ℝ) * ((cp (M - j)).map (Rat.castHom ℝ)).eval y =
                  ∑ j ∈ Finset.Icc 1 M,
                    (j.choose r : ℝ) * ((M - j).choose (q - r) : ℝ) * (j : ℝ) * (ls j : ℝ) * ((cp (M - j)).map (Rat.castHom ℝ)).eval y :=
                fun r _ => Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun j hj hj' => by
                  rw [Finset.mem_Icc] at hj hj'
                  simp [Nat.choose_eq_zero_of_lt (by omega : M - j < q - r)]
              rw [Finset.sum_congr rfl hext, Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [Finset.mem_Icc] at hj
              rw [show ∑ r ∈ Finset.range (q + 1), (j.choose r : ℝ) * ((M - j).choose (q - r) : ℝ) * (j : ℝ) * (ls j : ℝ) * ((cp (M - j)).map (Rat.castHom ℝ)).eval y =
                  (∑ r ∈ Finset.range (q + 1), (j.choose r : ℝ) * ((M - j).choose (q - r) : ℝ)) *
                  ((j : ℝ) * (ls j : ℝ) * ((cp (M - j)).map (Rat.castHom ℝ)).eval y) by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring]
              congr 1
              have hv := Nat.add_choose_eq j (M - j) q
              rw [show j + (M - j) = M by omega, sum_anti_eq_range] at hv
              exact_mod_cast hv.symm
            rw [hvand]
            have hcrR : (M : ℝ) * ((cp M).map (Rat.castHom ℝ)).eval y =
                y * ∑ j ∈ Finset.Icc 1 M, (j : ℝ) * (ls j : ℝ) * ((cp (M - j)).map (Rat.castHom ℝ)).eval y := by exact_mod_cast hcr
            rw [hcrR]; ring
          · have hL0 : PowerSeries.coeff (2 * a + 1 + 1) (Mser q) = 0 := by
              simp only [Mser, PowerSeries.coeff_mk]; rw [if_neg (by omega)]
            rw [hL0, zero_mul]; symm
            refine Finset.sum_eq_zero fun r hr => ?_
            rw [Finset.mem_range] at hr
            rw [PowerSeries.coeff_mul, sum_anti_eq_range,
                Finset.sum_eq_zero fun i hi => ?_, mul_zero]
            rw [Finset.mem_range] at hi; rw [PowerSeries.coeff_derivative]
            simp only [psFp, Mser, PowerSeries.coeff_mk]
            by_cases h1 : Even (i + 1) ∧ 2 * r ≤ i + 1
            · by_cases h2 : Even (2 * a + 1 - i) ∧ 2 * (q - r) ≤ 2 * a + 1 - i
              · exfalso; omega
              · rw [if_neg h2, mul_zero]
            · rw [if_neg h1, zero_mul, zero_mul]
      -- Finish induction by linear ODE D' = C y * d(psL) * D with constantCoeff D = 0!
      set Dser : PowerSeries ℝ := (psExp (PowerSeries.C y * psL) *
          ∑ j ∈ Finset.range (q + 1), PowerSeries.C (y ^ j / (j.factorial : ℝ)) * gw_fpP j q) - Mser q
      have hD_ode : PowerSeries.derivative ℝ Dser = PowerSeries.C y * PowerSeries.derivative ℝ psL * Dser := by
        dsimp only [Dser]
        rw [map_sub, hd_LHS, hd_RHS,
            Finset.sum_range_succ' (f := fun r => PowerSeries.derivative ℝ (psFp r) * (psExp (PowerSeries.C y * psL) * ∑ j ∈ Finset.range (q - r + 1), PowerSeries.C (y ^ j / (j.factorial : ℝ)) * gw_fpP j (q - r))),
            Finset.sum_range_succ' (f := fun r => PowerSeries.derivative ℝ (psFp r) * Mser (q - r))]
        have htail : ∑ r ∈ Finset.range q, PowerSeries.derivative ℝ (psFp (r + 1)) *
              (psExp (PowerSeries.C y * psL) * ∑ j ∈ Finset.range (q - (r + 1) + 1), PowerSeries.C (y ^ j / (j.factorial : ℝ)) * gw_fpP j (q - (r + 1))) =
            ∑ r ∈ Finset.range q, PowerSeries.derivative ℝ (psFp (r + 1)) * Mser (q - (r + 1)) :=
          Finset.sum_congr rfl fun r hr => by rw [Finset.mem_range] at hr; rw [ih (q - (r + 1)) (by omega)]
        rw [htail, Nat.sub_zero, psFp_zero]; ring
      have hD_zero : ∀ m : ℕ, PowerSeries.coeff m Dser = 0 := by
        intro m; induction m using Nat.strong_induction_on with
        | h m ihm =>
          cases m with
          | zero =>
            rw [PowerSeries.coeff_zero_eq_constantCoeff]
            dsimp only [Dser]
            rw [map_sub, map_mul, psExp_constantCoeff, one_mul, map_sum,
                ← PowerSeries.coeff_zero_eq_constantCoeff]
            simp only [Mser, PowerSeries.coeff_mk]
            cases q with
            | zero => simp [gw_fpP, cp_zero]
            | succ q =>
              simp only [show ¬(Even 0 ∧ 2 * (q + 1) ≤ 0) by omega, ↓reduceIte, sub_zero]
              refine Finset.sum_eq_zero fun j _ => ?_
              rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul (PowerSeries.constantCoeff : PowerSeries ℝ →+* ℝ)]; cases j with
              | zero => simp [gw_fpP]
              | succ j =>
                simp only [gw_fpP, map_sum]
                rw [Finset.sum_eq_zero fun r _ => by
                  rw [map_mul (PowerSeries.constantCoeff : PowerSeries ℝ →+* ℝ), psFp_const, zero_mul], mul_zero]
          | succ m =>
            have h := congrArg (PowerSeries.coeff m) hD_ode
            rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul, sum_anti_eq_range] at h
            have hz' : ∑ i ∈ Finset.range (m + 1),
                PowerSeries.coeff i (PowerSeries.C y * PowerSeries.derivative ℝ psL) *
                  PowerSeries.coeff (m - i) Dser = 0 :=
              Finset.sum_eq_zero fun i hi => by rw [Finset.mem_range] at hi; rw [ihm (m - i) (by omega), mul_zero]
            rw [hz'] at h
            exact (mul_eq_zero.mp h).resolve_right (by positivity : (m : ℝ) + 1 ≠ 0)
      exact sub_eq_zero.mp (PowerSeries.ext fun m => by rw [hD_zero m, map_zero])
  simpa only [Mser] using hMser_eq p

private lemma gw_eval_term (p k j : ℕ) (x y : ℝ) :
    (1 / (j.factorial : ℝ)) * (y ^ j * ∑ r ∈ Finset.range (k + 1),
      (1 / (r.factorial : ℝ)) * PowerSeries.coeff k (psiP j p * psPhi_R ^ r) * x ^ r) =
    PowerSeries.coeff k (PowerSeries.C (y ^ j / (j.factorial : ℝ)) * psiP j p * psExp (PowerSeries.C x * psPhi_R)) := by
  have hph0 : PowerSeries.constantCoeff (PowerSeries.C x * psPhi_R) = 0 := by
    rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff]; simp [psPhi_R, phiQ_zero]
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, sum_anti_eq_range]
  have hstep : ∀ i ∈ Finset.range (k + 1),
      PowerSeries.coeff i (psiP j p) * PowerSeries.coeff (k - i) (psExp (PowerSeries.C x * psPhi_R)) =
      ∑ r ∈ Finset.range (k + 1), (x ^ r / (r.factorial : ℝ)) *
        (PowerSeries.coeff i (psiP j p) * PowerSeries.coeff (k - i) (psPhi_R ^ r)) := by
    intro i hi; rw [Finset.mem_range] at hi
    rw [psExp_coeff_eq hph0 (k + 1) (k - i) (by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul]; ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm, Finset.mul_sum]
  simp_rw [PowerSeries.coeff_mul, sum_anti_eq_range]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma ps_subst_C (c : ℝ) {a : PowerSeries ℝ} :
    (PowerSeries.C c).subst a = PowerSeries.C c := PowerSeries.subst_C c

private lemma Gw_eq_Gp (p k : ℕ) (hpk : 2 * p ≤ k) :
    (Gp p k).map (Rat.castHom ℝ) = Gw p k := by
  refine Polynomial.funext fun x => ?_
  have hsubst : PowerSeries.HasSubst (1 - psE_R (-1)) := hasSubst_w
  set y : ℝ := x + ((k : ℝ) + 1)

  -- Actually eval₂ (Rat.castHom ℝ) x (Hp p k) vs (Hp p k).eval y!
  have hL_eq : ((Gp p k).map (Rat.castHom ℝ)).eval x =
      (-1 : ℝ) ^ p * ∑ n ∈ Finset.Icc p (k / 2),
        (n.choose p : ℝ) / ((4 : ℝ) ^ (n - p) * (2 : ℝ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℝ)) *
          ((cp n).map (Rat.castHom ℝ)).eval y * (y - 2) ^ (k - 2 * n) := by
    rw [Polynomial.eval_map]; unfold Gp Hp
    rw [Polynomial.taylor_apply, Polynomial.eval₂_comp]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C, map_add, map_natCast, map_one,
      Polynomial.eval₂_smul, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_sub, smul_eq_mul, map_pow, map_neg, map_div₀, map_ofNat, eq_ratCast, Rat.cast_pow,
      Rat.cast_neg, Rat.cast_one, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_ofNat]
    congr 1; refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    · congr 1
      · rw [Polynomial.eval_map]; simp [y]
    · simp [y]
  -- Express (Gw p k).eval x using lagrange_inv!
  have hGw_eval : (Gw p k).eval x =
      PowerSeries.coeff k (psE_R (-1) * (↑(psW_R_isUnit.unit⁻¹) : PowerSeries ℝ) ^ (k + 1) *
        (∑ j ∈ Finset.range (p + 1), PowerSeries.C (y ^ j / (j.factorial : ℝ)) * (psiP j p).subst (1 - psE_R (-1))) *
        psExp (PowerSeries.C x * psPhi_R.subst (1 - psE_R (-1)))) := by
    unfold Gw
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, smul_eq_mul]
    have h1 := fun j => gw_eval_term p k j x y
    simp_rw [show ∀ j : ℕ, (x + ((k : ℝ) + 1)) ^ j = y ^ j from fun _ => rfl, h1]
    rw [← map_sum, lagrange_inv _ k, ps_subst_sum _ _ hsubst, Finset.mul_sum]
    have hph0 : PowerSeries.constantCoeff (PowerSeries.C x * psPhi_R) = 0 := by
      rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff]; simp [psPhi_R, phiQ_zero]
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [PowerSeries.subst_mul hsubst, PowerSeries.subst_mul hsubst, ps_subst_C _,
        psExp_subst hph0 hsubst, PowerSeries.subst_mul hsubst, ps_subst_C _,
        mul_comm (PowerSeries.C x) _]; ring
  rw [hGw_eval, hL_eq]
  -- Simplify psE_R (-1) * uW^{-(k+1)} * psExp (x * psPhi_subst) = psE_R ((y - 2) / 2) * psExp (y * psL)!
  have hpre : psE_R (-1) * (↑(psW_R_isUnit.unit⁻¹) : PowerSeries ℝ) ^ (k + 1) *
      psExp (PowerSeries.C x * psPhi_R.subst (1 - psE_R (-1))) =
      psE_R ((y - 2) / 2) * psExp (PowerSeries.C y * psL) := by
    have hpow_exp : ∀ (F : PowerSeries ℝ) (m : ℕ), PowerSeries.constantCoeff F = 0 →
        psExp F ^ m = psExp (PowerSeries.C (m : ℝ) * F) := by
      intro F m h0; induction m with
      | zero => simp [psExp_zero]
      | succ m ihm =>
        rw [pow_succ, ihm, ← psExp_add (by rw [map_mul, h0, mul_zero]) h0,
            show PowerSeries.C (m : ℝ) * F + F = PowerSeries.C ((m + 1 : ℕ) : ℝ) * F by
              push_cast; rw [map_add, map_one]; ring]
    have hpow_e : ∀ (a : ℝ) (m : ℕ), psE_R a ^ m = psE_R ((m : ℝ) * a) := by
      intro a m; induction m with
      | zero => simp [psE_R_zero]
      | succ m ihm => rw [pow_succ, ihm, ← psE_R_add]; push_cast; ring_nf
    have h1 : (↑(psW_R_isUnit.unit⁻¹) : PowerSeries ℝ) = psE_R (1 / 2) * psExp psL := by
      have hEinv : psE_R (1 / 2) * psE_R (-1 / 2) = 1 := by
        rw [← psE_R_add, show (1 / 2 : ℝ) + (-1 / 2) = 0 by norm_num, psE_R_zero]
      rw [psExp_L_eq, ← mul_assoc, hEinv, one_mul]
    rw [h1, mul_pow, hpow_e, hpow_exp psL (k + 1) psL_const, psPhi_subst_eq, mul_add,
        psExp_add (by rw [map_mul, map_mul, PowerSeries.constantCoeff_X, mul_zero, mul_zero])
          (by rw [map_mul, psL_const, mul_zero])]
    have hElin : psExp (PowerSeries.C x * (PowerSeries.C (1 / 2) * PowerSeries.X)) = psE_R (x / 2) := by
      apply PowerSeries.ext; intro m
      rw [psExp_coeff_eq (by rw [map_mul, map_mul, PowerSeries.constantCoeff_X, mul_zero, mul_zero]) (m + 1) m (Nat.lt_succ_self m),
          Finset.sum_eq_single m]
      · simp only [psE_R, PowerSeries.coeff_mk, mul_pow, PowerSeries.coeff_C_mul, ← map_pow, PowerSeries.coeff_X_pow,
          ↓reduceIte, mul_one]; ring
      · intro n _ hnm
        simp [mul_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, hnm.symm]
      · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm
    rw [hElin]
    calc psE_R (-1) * (psE_R (((k + 1 : ℕ) : ℝ) * (1 / 2)) * psExp (PowerSeries.C ((k + 1 : ℕ) : ℝ) * psL)) *
          (psE_R (x / 2) * psExp (PowerSeries.C x * psL))
        = (psE_R (-1) * psE_R (((k + 1 : ℕ) : ℝ) * (1 / 2)) * psE_R (x / 2)) *
          (psExp (PowerSeries.C ((k + 1 : ℕ) : ℝ) * psL) * psExp (PowerSeries.C x * psL)) := by ring
      _ = psE_R ((y - 2) / 2) * psExp (PowerSeries.C y * psL) := by
          rw [← psE_R_add, ← psE_R_add,
              ← psExp_add (by rw [map_mul, psL_const, mul_zero]) (by rw [map_mul, psL_const, mul_zero])]
          congr 2
          · dsimp only [y]; push_cast; ring
          · rw [← add_mul, ← map_add]; congr 2; dsimp only [y]; push_cast; ring
  have hrew : psE_R (-1) * (↑(psW_R_isUnit.unit⁻¹) : PowerSeries ℝ) ^ (k + 1) *
      (∑ j ∈ Finset.range (p + 1), PowerSeries.C (y ^ j / (j.factorial : ℝ)) * (psiP j p).subst (1 - psE_R (-1))) *
      psExp (PowerSeries.C x * psPhi_R.subst (1 - psE_R (-1))) =
      psE_R ((y - 2) / 2) * (psExp (PowerSeries.C y * psL) *
        ∑ j ∈ Finset.range (p + 1), PowerSeries.C (y ^ j / (j.factorial : ℝ)) * (psiP j p).subst (1 - psE_R (-1))) := by
    linear_combination (∑ j ∈ Finset.range (p + 1),
      PowerSeries.C (y ^ j / (j.factorial : ℝ)) * (psiP j p).subst (1 - psE_R (-1))) * hpre
  rw [hrew]
  -- Define psiFp j q = (psiP j q).subst (1 - e^{-z}), match [u^p] of psExp (y * sum_q u^q * psFp q)!
  let fpP := gw_fpP
  have hpsiP_sub := gw_psiP_sub
  have hCpow_p := gw_Cpow_eq p y
  simp_rw [hpsiP_sub]
  rw [hCpow_p, PowerSeries.coeff_mul, sum_anti_eq_range, Finset.mul_sum]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1)) (fun i => Even (k - i) ∧ 2 * p ≤ k - i)]
  have hz : ∑ i ∈ (Finset.range (k + 1)).filter (fun i => ¬(Even (k - i) ∧ 2 * p ≤ k - i)),
      PowerSeries.coeff i (psE_R ((y - 2) / 2)) *
        PowerSeries.coeff (k - i) (PowerSeries.mk fun m =>
          if Even m ∧ 2 * p ≤ m then (-1 : ℝ) ^ p * ((m / 2).choose p : ℝ) / (4 : ℝ) ^ (m / 2 - p) * ((cp (m / 2)).map (Rat.castHom ℝ)).eval y else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [Finset.mem_filter] at hi; simp [hi.2]
  rw [hz, add_zero]
  refine Finset.sum_nbij (fun n => k - 2 * n)
    (fun n hn => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hn ⊢; exact ⟨by omega, ⟨n, by omega⟩, by omega⟩)
    (fun a ha b hb h => by simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at h; omega)
    (fun i hi => by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
      obtain ⟨n, hn⟩ := hi.2.1
      exact ⟨n, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩)
    (fun n hn => by
      simp only [Finset.mem_coe, Finset.mem_Icc] at hn
      simp only [psE_R, PowerSeries.coeff_mk,
        if_pos (⟨⟨n, by omega⟩, by omega⟩ : Even (k - (k - 2 * n)) ∧ 2 * p ≤ k - (k - 2 * n)),
        show (k - (k - 2 * n)) / 2 = n by omega, div_pow]
      ring)

private lemma Gp_coeff_pos {p k r : ℕ} (hp : 1 ≤ p) (hpk : 2 * p ≤ k) (hr : r ≤ k - p) :
    0 < (Gp p k).coeff r := by
  have hreal : (0 : ℝ) < ((Gp p k).coeff r : ℝ) := by
    have := congrArg (fun f : Polynomial ℝ => f.coeff r) (Gw_eq_Gp p k hpk)
    simp only [Polynomial.coeff_map, eq_ratCast] at this
    rw [this]; exact Gw_coeff_pos hp hpk hr
  exact_mod_cast hreal

/- Part 4: Boundary closures (`r = k - p - 1`, `r = k - p - 2`, and `p = k / 2` from `H1`) -/

/-- One-step finite-difference operator `T_h M r = M r + h * M (r + 1)` preserves
log-concavity and nonnegativity with no internal zeros (for `h ≥ 0`). -/
private lemma lc_step_add {M : ℕ → ℚ} {h : ℚ} (hh : 0 ≤ h)
    (hnn : ∀ r : ℕ, 0 ≤ M r)
    (hno0 : ∀ a b c : ℕ, a < b → b < c → 0 < M a → 0 < M c → 0 < M b)
    (hlc : ∀ r : ℕ, M r * M (r + 2) ≤ M (r + 1) ^ 2) :
    let N := fun r => M r + h * M (r + 1)
    (∀ r : ℕ, 0 ≤ N r) ∧
    (∀ a b c : ℕ, a < b → b < c → 0 < N a → 0 < N c → 0 < N b) ∧
    (∀ r : ℕ, N r * N (r + 2) ≤ N (r + 1) ^ 2) := by
  intro N
  have hN_nn : ∀ r, 0 ≤ N r := fun r => add_nonneg (hnn r) (mul_nonneg hh (hnn (r + 1)))
  have hN_no0 : ∀ a b c : ℕ, a < b → b < c → 0 < N a → 0 < N c → 0 < N b := by
    intro a b c hab hbc ha hc
    have hMa : 0 < M a ∨ (0 < h ∧ 0 < M (a + 1)) := by
      by_contra hn; push Not at hn
      have : N a ≤ 0 := by
        dsimp only [N]
        by_cases h0 : h = 0
        · rw [h0, zero_mul, add_zero]; linarith [hn.1]
        · have hhpos : 0 < h := lt_of_le_of_ne hh (Ne.symm h0)
          have := hn.2 hhpos; nlinarith [hn.1]
      linarith
    have hMc : 0 < M c ∨ (0 < h ∧ 0 < M (c + 1)) := by
      by_contra hn; push Not at hn
      have : N c ≤ 0 := by
        dsimp only [N]
        by_cases h0 : h = 0
        · rw [h0, zero_mul, add_zero]; linarith [hn.1]
        · have hhpos : 0 < h := lt_of_le_of_ne hh (Ne.symm h0)
          have := hn.2 hhpos; nlinarith [hn.1]
      linarith
    rcases hMa with ha0 | ⟨hhp, ha1⟩ <;> rcases hMc with hc0 | ⟨hhp', hc1⟩
    · have hb := hno0 a b c hab hbc ha0 hc0
      exact lt_of_lt_of_le hb (le_add_of_nonneg_right (mul_nonneg hh (hnn (b + 1))))
    · have hb := hno0 a b (c + 1) hab (by omega) ha0 hc1
      exact lt_of_lt_of_le hb (le_add_of_nonneg_right (mul_nonneg hh (hnn (b + 1))))
    · by_cases he : a + 1 = b
      · subst he
        exact lt_of_lt_of_le ha1 (le_add_of_nonneg_right (mul_nonneg hh (hnn (a + 2))))
      · have hb := hno0 (a + 1) b c (by omega) hbc ha1 hc0
        exact lt_of_lt_of_le hb (le_add_of_nonneg_right (mul_nonneg hh (hnn (b + 1))))
    · have hb := hno0 (a + 1) (b + 1) (c + 1) (by omega) (by omega) ha1 hc1
      exact lt_of_le_of_lt (hnn b) (lt_add_of_pos_right _ (mul_pos hhp hb))
  have hN_lc : ∀ r : ℕ, N r * N (r + 2) ≤ N (r + 1) ^ 2 := by
    intro r
    have h1 := hlc r
    have h2 := hlc (r + 1)
    have hmid : M r * M (r + 3) ≤ M (r + 1) * M (r + 2) := by
      by_cases hr1 : M (r + 1) = 0
      · by_cases hr0 : M r = 0
        · simp [hr0, hr1]
        · by_cases hr3 : M (r + 3) = 0
          · simp [hr3, hr1]
          · exfalso
            have := hno0 r (r + 1) (r + 3) (by omega) (by omega)
              (lt_of_le_of_ne (hnn r) (Ne.symm hr0)) (lt_of_le_of_ne (hnn (r + 3)) (Ne.symm hr3))
            linarith
      · by_cases hr2 : M (r + 2) = 0
        · by_cases hr0 : M r = 0
          · simp [hr0, hr2]
          · by_cases hr3 : M (r + 3) = 0
            · simp [hr3, hr2]
            · exfalso
              have := hno0 r (r + 2) (r + 3) (by omega) (by omega)
                (lt_of_le_of_ne (hnn r) (Ne.symm hr0)) (lt_of_le_of_ne (hnn (r + 3)) (Ne.symm hr3))
              linarith
        · have h1p : 0 < M (r + 1) := lt_of_le_of_ne (hnn _) (Ne.symm hr1)
          have h2p : 0 < M (r + 2) := lt_of_le_of_ne (hnn _) (Ne.symm hr2)
          have hmul : (M r * M (r + 2)) * (M (r + 1) * M (r + 3)) ≤ M (r + 1) ^ 2 * M (r + 2) ^ 2 :=
            mul_le_mul h1 h2 (mul_nonneg (hnn _) (hnn _)) (by positivity)
          nlinarith [mul_pos h1p h2p]
    dsimp only [N]
    have hdiff : (M (r + 1) + h * M (r + 2)) ^ 2 - (M r + h * M (r + 1)) * (M (r + 2) + h * M (r + 3)) =
        (M (r + 1) ^ 2 - M r * M (r + 2)) +
        h * (M (r + 1) * M (r + 2) - M r * M (r + 3)) +
        h ^ 2 * (M (r + 2) ^ 2 - M (r + 1) * M (r + 3)) := by ring
    linarith [mul_nonneg hh (sub_nonneg.mpr hmid), mul_nonneg (sq_nonneg h) (sub_nonneg.mpr h2)]
  exact ⟨hN_nn, hN_no0, hN_lc⟩

/-- Exponential shift `N r = sum_{s=0}^d M (r + s) * y^s / s!` preserves log-concavity
for any finite-support nonnegative log-concave sequence `M` with no internal zeros and `y ≥ 0`. -/
private lemma lc_shift_exp {M : ℕ → ℚ} {d : ℕ} {y : ℚ} (hy : 0 ≤ y)
    (hsupp : ∀ r : ℕ, d < r → M r = 0)
    (hnn : ∀ r : ℕ, 0 ≤ M r)
    (hno0 : ∀ a b c : ℕ, a < b → b < c → 0 < M a → 0 < M c → 0 < M b)
    (hlc : ∀ r : ℕ, M r * M (r + 2) ≤ M (r + 1) ^ 2) :
    let N : ℕ → ℚ := fun r => ∑ s ∈ Finset.range (d + 1), M (r + s) * y ^ s / (s.factorial : ℚ)
    ∀ r : ℕ, N r * N (r + 2) ≤ N (r + 1) ^ 2 := by
  intro N r
  -- Apply lc_step_add n times with h = y / n, then let n → ∞!
  let iterT : ℕ → ℚ → (ℕ → ℚ) → (ℕ → ℚ) := fun n h =>
    Nat.rec (motive := fun _ => (ℕ → ℚ) → (ℕ → ℚ)) id (fun _ prev M j => prev M j + h * prev M (j + 1)) n
  have hiter_eq : ∀ (n : ℕ) (h : ℚ) (j : ℕ),
      iterT n h M j = ∑ s ∈ Finset.range (n + 1), (n.choose s : ℚ) * h ^ s * M (j + s) := by
    intro n h
    induction n with
    | zero => intro j; simp [iterT]
    | succ n ih =>
      intro j
      change iterT n h M j + h * iterT n h M (j + 1) = _
      rw [ih j, ih (j + 1), Finset.mul_sum]
      have hshift : ∑ s ∈ Finset.range (n + 1), h * ((n.choose s : ℚ) * h ^ s * M (j + 1 + s)) =
          ∑ s ∈ Finset.range (n + 1), (n.choose s : ℚ) * h ^ (s + 1) * M (j + (s + 1)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [show j + 1 + s = j + (s + 1) by omega, pow_succ]; ring
      rw [hshift]
      rw [Finset.sum_range_succ', Finset.sum_range_succ' (f := fun s => ((n + 1).choose s : ℚ) * h ^ s * M (j + s))]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, add_zero]
      have h1 : ∑ s ∈ Finset.range (n + 1), ((n + 1).choose (s + 1) : ℚ) * h ^ (s + 1) * M (j + (s + 1)) =
          ∑ s ∈ Finset.range (n + 1), (n.choose (s + 1) : ℚ) * h ^ (s + 1) * M (j + (s + 1)) +
          ∑ s ∈ Finset.range (n + 1), (n.choose s : ℚ) * h ^ (s + 1) * M (j + (s + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Nat.choose_succ_succ]; push_cast; ring
      rw [h1]
      have htop : ∑ s ∈ Finset.range (n + 1), (n.choose (s + 1) : ℚ) * h ^ (s + 1) * M (j + (s + 1)) =
          ∑ s ∈ Finset.range n, (n.choose (s + 1) : ℚ) * h ^ (s + 1) * M (j + (s + 1)) := by
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]; simp
      rw [htop]; ring
  have hiter_lc : ∀ (n : ℕ) (h : ℚ), 0 ≤ h →
      (∀ j, 0 ≤ iterT n h M j) ∧
      (∀ a b c, a < b → b < c → 0 < iterT n h M a → 0 < iterT n h M c → 0 < iterT n h M b) ∧
      (∀ j, iterT n h M j * iterT n h M (j + 2) ≤ iterT n h M (j + 1) ^ 2) := by
    intro n h hh
    induction n with
    | zero => exact ⟨hnn, hno0, hlc⟩
    | succ n ih => exact lc_step_add hh ih.1 ih.2.1 ih.2.2
  have htend : ∀ j : ℕ,
      Filter.Tendsto (fun n : ℕ => (iterT (n + 1) (y / ((n + 1 : ℕ) : ℚ)) M j : ℝ))
        Filter.atTop (nhds (N j : ℝ)) := by
    intro j
    have hsum_eq : ∀ n : ℕ, d ≤ n →
        (iterT (n + 1) (y / ((n + 1 : ℕ) : ℚ)) M j : ℝ) =
        ∑ s ∈ Finset.range (d + 1),
          ((∏ i ∈ Finset.range s, (1 - (i : ℝ) / ((n + 1 : ℕ) : ℝ))) *
            ((y : ℝ) ^ s / (s.factorial : ℝ)) * (M (j + s) : ℝ)) := by
      intro n hn
      rw [hiter_eq (n + 1)]
      push_cast
      have hpow_rw : ∀ s : ℕ, ((y : ℝ) / ((n : ℝ) + 1)) ^ s = ((y : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ s := fun s => by push_cast; rfl
      simp_rw [hpow_rw]
      have hcut : ∑ s ∈ Finset.range (n + 2),
          ((n + 1).choose s : ℝ) * ((y : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ s * (M (j + s) : ℝ) =
          ∑ s ∈ Finset.range (d + 1),
          ((n + 1).choose s : ℝ) * ((y : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ s * (M (j + s) : ℝ) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun s hs hs' => ?_
        rw [Finset.mem_range] at hs hs'
        have : M (j + s) = 0 := hsupp (j + s) (by omega)
        simp [this]
      rw [hcut]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.mem_range] at hs
      have hch : ((n + 1).choose s : ℝ) / ((n + 1 : ℕ) : ℝ) ^ s =
          (∏ i ∈ Finset.range s, (1 - (i : ℝ) / ((n + 1 : ℕ) : ℝ))) / (s.factorial : ℝ) := by
        have h1 : ((n + 1).choose s : ℝ) * (s.factorial : ℝ) = ((n + 1).descFactorial s : ℝ) := by
          have hnat := Nat.descFactorial_eq_factorial_mul_choose (n + 1) s
          have hq : ((n + 1).descFactorial s : ℝ) = (s.factorial : ℝ) * ((n + 1).choose s : ℝ) := by exact_mod_cast hnat
          linarith
        have h2 : ((n + 1).descFactorial s : ℝ) = ∏ i ∈ Finset.range s, (((n + 1 : ℕ) : ℝ) - (i : ℝ)) := by
          have h2' : ∀ t : ℕ, t ≤ n + 1 → ((n + 1).descFactorial t : ℝ) = ∏ i ∈ Finset.range t, (((n + 1 : ℕ) : ℝ) - (i : ℝ)) := by
            intro t; induction t with
            | zero => intro _; simp
            | succ t iht =>
              intro ht
              rw [Nat.descFactorial_succ, Finset.prod_range_succ, ← iht (by omega)]
              push_cast
              have : ((n + 1 - t : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) - (t : ℝ) := by
                exact_mod_cast Int.ofNat_sub (by omega : t ≤ n + 1)
              rw [this]; push_cast; ring
          exact h2' s (by omega)
        have h3 : (∏ i ∈ Finset.range s, (((n + 1 : ℕ) : ℝ) - (i : ℝ))) / ((n + 1 : ℕ) : ℝ) ^ s =
            ∏ i ∈ Finset.range s, (1 - (i : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
          have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [show ((n + 1 : ℕ) : ℝ) ^ s = ∏ _ ∈ Finset.range s, ((n + 1 : ℕ) : ℝ) by simp,
              ← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          field_simp [hne]
        have hfne : (s.factorial : ℝ) ≠ 0 := by positivity
        have hpne : ((n + 1 : ℕ) : ℝ) ^ s ≠ 0 := by positivity
        rw [← h3]; field_simp [hfne, hpne]; linarith
      rw [div_pow]
      have hpne : ((n + 1 : ℕ) : ℝ) ^ s ≠ 0 := by positivity
      have hfne : (s.factorial : ℝ) ≠ 0 := by positivity
      calc ((n + 1).choose s : ℝ) * ((y : ℝ) ^ s / ((n + 1 : ℕ) : ℝ) ^ s) * (M (j + s) : ℝ)
          = (((n + 1).choose s : ℝ) / ((n + 1 : ℕ) : ℝ) ^ s) * (y : ℝ) ^ s * (M (j + s) : ℝ) := by ring
        _ = (∏ i ∈ Finset.range s, (1 - (i : ℝ) / ((n : ℝ) + 1))) *
              ((y : ℝ) ^ s / (s.factorial : ℝ)) * (M (j + s) : ℝ) := by
            have hprod_eq : (∏ i ∈ Finset.range s, (1 - (i : ℝ) / ((n + 1 : ℕ) : ℝ))) =
                ∏ x ∈ Finset.range s, (1 - (x : ℝ) / ((n : ℝ) + 1)) :=
              Finset.prod_congr rfl fun i _ => by push_cast; rfl
            rw [hch, hprod_eq]; ring
    have hlim : Filter.Tendsto
        (fun n : ℕ => ∑ s ∈ Finset.range (d + 1),
          ((∏ i ∈ Finset.range s, (1 - (i : ℝ) / ((n + 1 : ℕ) : ℝ))) *
            ((y : ℝ) ^ s / (s.factorial : ℝ)) * (M (j + s) : ℝ)))
        Filter.atTop (nhds (N j : ℝ)) := by
      have hNcast : (N j : ℝ) = ∑ s ∈ Finset.range (d + 1),
          (1 : ℝ) * ((y : ℝ) ^ s / (s.factorial : ℝ)) * (M (j + s) : ℝ) := by
        dsimp only [N]; push_cast; refine Finset.sum_congr rfl fun s _ => by ring
      rw [hNcast]
      refine tendsto_finset_sum _ fun s _ => ?_
      refine Filter.Tendsto.mul_const _ (Filter.Tendsto.mul_const _ ?_)
      have h1 : (1 : ℝ) = ∏ _ ∈ Finset.range s, (1 : ℝ) := by simp
      rw [h1]
      refine tendsto_finset_prod _ fun i _ => ?_
      have hi0 : Filter.Tendsto (fun n : ℕ => (i : ℝ) / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_div_atTop_nhds_zero_nat (i : ℝ) |>.comp (Filter.tendsto_add_atTop_nat 1)
      simpa using tendsto_const_nhds.sub hi0
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop d] with n hn
    exact (hsum_eq n hn).symm
  have hreal : (N r : ℝ) * (N (r + 2) : ℝ) ≤ (N (r + 1) : ℝ) ^ 2 := by
    refine le_of_tendsto_of_tendsto ((htend r).mul (htend (r + 2))) ((htend (r + 1)).pow 2) ?_
    refine Filter.Eventually.of_forall fun n => ?_
    dsimp only; exact_mod_cast (hiter_lc (n + 1) (y / ((n + 1 : ℕ) : ℚ)) (by positivity)).2.2 r
  exact_mod_cast hreal

/-- Multiplying a nonnegative log-concave polynomial `f` (with no internal zeros) by `(X + a)`
for `a ≥ 0` preserves log-concavity of `r! * coeff r`. -/
private lemma lc_mul_X_add {M : ℕ → ℚ} {a : ℚ} (ha : 0 ≤ a)
    (hnn : ∀ r : ℕ, 0 ≤ M r)
    (hno0 : ∀ i j l : ℕ, i < j → j < l → 0 < M i → 0 < M l → 0 < M j)
    (hlc : ∀ r : ℕ, M r * M (r + 2) ≤ M (r + 1) ^ 2) (r : ℕ) :
    let N : ℕ → ℚ := fun s => a * M s + if s = 0 then 0 else (s : ℚ) * M (s - 1)
    N r * N (r + 2) ≤ N (r + 1) ^ 2 := by
  intro N
  have h1 := hlc r
  cases r with
  | zero =>
    dsimp only [N]
    simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
      Nat.add_sub_cancel, Nat.cast_one, one_mul, Nat.cast_add, Nat.cast_ofNat]
    have h01 : ¬(True ∧ (1 : ℕ) = 0) := by decide
    rw [if_neg h01]; push_cast
    linarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr h1), sq_nonneg (M 0)]
  | succ r =>
    have h0 := hlc r
    have hmid : M r * M (r + 3) ≤ M (r + 1) * M (r + 2) := by
      by_cases h10 : M (r + 1) = 0
      · by_cases hr0 : M r = 0
        · simp [hr0, h10]
        · by_cases hr3 : M (r + 3) = 0
          · simp [hr3, h10]
          · exfalso
            have := hno0 r (r + 1) (r + 3) (by omega) (by omega)
              (lt_of_le_of_ne (hnn r) (Ne.symm hr0)) (lt_of_le_of_ne (hnn _) (Ne.symm hr3))
            linarith
      · by_cases h20 : M (r + 2) = 0
        · by_cases hr0 : M r = 0
          · simp [hr0, h20]
          · by_cases hr3 : M (r + 3) = 0
            · simp [hr3, h20]
            · exfalso
              have := hno0 r (r + 2) (r + 3) (by omega) (by omega)
                (lt_of_le_of_ne (hnn r) (Ne.symm hr0)) (lt_of_le_of_ne (hnn _) (Ne.symm hr3))
              linarith
        · have h1p : 0 < M (r + 1) := lt_of_le_of_ne (hnn _) (Ne.symm h10)
          have h2p : 0 < M (r + 2) := lt_of_le_of_ne (hnn _) (Ne.symm h20)
          have hmul : (M r * M (r + 2)) * (M (r + 1) * M (r + 3)) ≤ M (r + 1) ^ 2 * M (r + 2) ^ 2 :=
            mul_le_mul h0 h1 (mul_nonneg (hnn _) (hnn _)) (by positivity)
          nlinarith [mul_pos h1p h2p]
    dsimp only [N]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hEq : (a * M (r + 2) + ((r + 2 : ℕ) : ℚ) * M (r + 1)) ^ 2 -
        (a * M (r + 1) + ((r + 1 : ℕ) : ℚ) * M r) * (a * M (r + 3) + ((r + 3 : ℕ) : ℚ) * M (r + 2)) =
        a ^ 2 * (M (r + 2) ^ 2 - M (r + 1) * M (r + 3)) +
        a * (((r + 1 : ℕ) : ℚ) * (M (r + 1) * M (r + 2) - M r * M (r + 3))) +
        (((r + 1 : ℕ) : ℚ) * ((r + 3 : ℕ) : ℚ) * (M (r + 1) ^ 2 - M r * M (r + 2)) + M (r + 1) ^ 2) := by
      push_cast; ring
    have ht1 : 0 ≤ a ^ 2 * (M (r + 2) ^ 2 - M (r + 1) * M (r + 3)) :=
      mul_nonneg (sq_nonneg a) (sub_nonneg.mpr h1)
    have ht2 : 0 ≤ a * (((r + 1 : ℕ) : ℚ) * (M (r + 1) * M (r + 2) - M r * M (r + 3))) :=
      mul_nonneg ha (mul_nonneg (by positivity) (sub_nonneg.mpr hmid))
    have ht3 : 0 ≤ ((r + 1 : ℕ) : ℚ) * ((r + 3 : ℕ) : ℚ) * (M (r + 1) ^ 2 - M r * M (r + 2)) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr h0)
    have hnorm : (a * M (r + 1) + ((r + 1 : ℕ) : ℚ) * M r) * (a * M (r + 1 + 2) + ((r + 1 + 2 : ℕ) : ℚ) * M (r + 1 + 2 - 1)) ≤ (a * M (r + 1 + 1) + ((r + 1 + 1 : ℕ) : ℚ) * M (r + 1)) ^ 2 ↔ 0 ≤ (a * M (r + 2) + ((r + 2 : ℕ) : ℚ) * M (r + 1)) ^ 2 - (a * M (r + 1) + ((r + 1 : ℕ) : ℚ) * M r) * (a * M (r + 3) + ((r + 3 : ℕ) : ℚ) * M (r + 2)) := by
      rw [show r + 1 + 2 = r + 3 by omega, show r + 1 + 1 = r + 2 by omega, show r + 3 - 1 = r + 2 by omega]; constructor <;> intro h <;> linarith
    rw [hnorm, hEq]; linarith [sq_nonneg (M (r + 1))]

/-- Exact boundary closure for `r = k - p - 1`: `off^2 = d1 * d2` identically. -/
private lemma r_kmpm1_close (k p r : ℕ) (hpk : 2 * p ≤ k) (hr : r + p + 1 = k) :
    let M := fun q s : ℕ => if q ≤ k / 2 then (s.factorial : ℚ) * (Gp q k).coeff s else 0
    let t := ((k + 1 - k / 2 - p : ℕ) : ℚ)
    let R := if p + 2 ≤ k / 2 then 1 + 3 / (t * (2 * t - 5)) else 0
    let d1 := M p (r + 1) ^ 2 - M p r * M p (r + 2)
    let d2 := M (p + 1) r ^ 2 - R * M p r * M (p + 2) r
    let off := M (p + 1) r * M p (r + 1) - M p r * M (p + 1) (r + 1)
    0 ≤ d1 ∧ 0 ≤ d2 ∧ off ^ 2 ≤ d1 * d2 := by
  intro M t R d1 d2 off
  have hzero : ∀ q s : ℕ, k < q + s → M q s = 0 := by
    intro q s hlt; dsimp only [M]
    split_ifs with hq
    · have : (Gp q k).natDegree < s := lt_of_le_of_lt (Gp_natDegree_le q k (by omega)) (by omega)
      simp [coeff_eq_zero_of_natDegree_lt this]
    · rfl
  have hE : M p (r + 2) = 0 := hzero p (r + 2) (by omega)
  have hB1 : M (p + 1) (r + 1) = 0 := hzero (p + 1) (r + 1) (by omega)
  have hA2 : M (p + 2) r = 0 := hzero (p + 2) r (by omega)
  dsimp only [d1, d2, off]
  rw [hE, hB1, hA2]
  simp only [mul_zero, sub_zero]
  exact ⟨sq_nonneg _, sq_nonneg _, le_of_eq (by ring)⟩

/- Complete `Gp_top3_exact`, `top_p_close`, and `main`. -/

private lemma poly_taylor_top3 (d : ℕ) (f : Polynomial ℚ) (a : ℚ) (hf : f.natDegree ≤ d) :
    (taylor a f).coeff d = f.coeff d ∧
    (1 ≤ d → (taylor a f).coeff (d - 1) = f.coeff (d - 1) + (d : ℚ) * a * f.coeff d) ∧
    (2 ≤ d → (taylor a f).coeff (d - 2) =
      f.coeff (d - 2) + ((d : ℚ) - 1) * a * f.coeff (d - 1) +
      (d : ℚ) * ((d : ℚ) - 1) / 2 * a ^ 2 * f.coeff d) := by
  have hcoeff : ∀ s : ℕ, s ≤ d →
      (taylor a f).coeff s = ∑ j ∈ Finset.Icc s d, (j.choose s : ℚ) * a ^ (j - s) * f.coeff j := by
    intro s _
    have hcomp : taylor a f = ∑ i ∈ Finset.range (f.natDegree + 1), C (f.coeff i) * (X + C a) ^ i := by
      rw [taylor_apply]; conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow f]
      rw [poly_sum_comp]; refine Finset.sum_congr rfl fun i _ => by simp [mul_comp, C_comp, pow_comp, X_comp]
    rw [hcomp, finsetSum_coeff]
    have hterm : ∀ i ∈ Finset.range (f.natDegree + 1),
        (C (f.coeff i) * (X + C a) ^ i).coeff s =
          if s ≤ i then (i.choose s : ℚ) * a ^ (i - s) * f.coeff i else 0 := by
      intro i _; rw [coeff_C_mul, add_pow, finsetSum_coeff]
      split_ifs with hsi
      · rw [Finset.sum_eq_single s]
        · simp [coeff_mul_C, coeff_X_pow, ← map_pow]; ring
        · intro j _ hjs; rw [← map_pow, mul_assoc, coeff_X_pow_mul']; split_ifs with hjs'; rw [← map_natCast C, ← map_mul, coeff_C, if_neg (by omega)]; rfl
        · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
      · rw [← mul_zero (f.coeff i)]; congr 1; refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_range] at hj; rw [← map_pow, mul_assoc, coeff_X_pow_mul']; split_ifs with hjs'; rw [← map_natCast C, ← map_mul, coeff_C, if_neg (by omega)]; rfl
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    refine Finset.sum_subset (fun j hj => by
      rw [Finset.mem_filter] at hj; rw [Finset.mem_Icc]
      exact ⟨hj.2, by have := Finset.mem_range.mp hj.1; omega⟩) ?_
    intro j hj hj'; rw [Finset.mem_Icc] at hj; rw [Finset.mem_filter] at hj'
    have : f.natDegree < j := by by_contra hc; apply hj'; exact ⟨Finset.mem_range.mpr (by omega), hj.1⟩
    rw [coeff_eq_zero_of_natDegree_lt this, mul_zero]
  refine ⟨by rw [hcoeff d le_rfl]; simp, ?_, ?_⟩
  · intro hd1; rw [hcoeff (d - 1) (by omega)]
    have hpair : Finset.Icc (d - 1) d = {d - 1, d} := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hpair, Finset.sum_pair (by omega), ← Nat.choose_symm (by omega : d - 1 ≤ d),
        show d - (d - 1) = 1 by omega, Nat.choose_one_right]; simp
  · intro hd2; rw [hcoeff (d - 2) (by omega)]
    have htri : Finset.Icc (d - 2) d = {d - 2, d - 1, d} := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [htri, Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]
    have hc1 : (d - 1).choose (d - 2) = d - 1 := by
      rw [← Nat.choose_symm (by omega : d - 2 ≤ d - 1), show d - 1 - (d - 2) = 1 by omega, Nat.choose_one_right]
    have hc2 : (d.choose (d - 2) : ℚ) = (d : ℚ) * ((d : ℚ) - 1) / 2 := by
      rw [← Nat.choose_symm (by omega : d - 2 ≤ d), show d - (d - 2) = 2 by omega, Nat.choose_two_right]
      have heq : d * (d - 1) = 2 * (d * (d - 1) / 2) := (Nat.mul_div_cancel' (Nat.even_mul_pred_self d).two_dvd).symm
      have hq : (d : ℚ) * ((d - 1 : ℕ) : ℚ) = 2 * ((d * (d - 1) / 2 : ℕ) : ℚ) := by exact_mod_cast heq
      rw [show ((d - 1 : ℕ) : ℚ) = (d : ℚ) - 1 by exact_mod_cast Int.ofNat_sub (by omega : 1 ≤ d)] at hq; linarith
    rw [hc1, hc2, show ((d - 1 : ℕ) : ℚ) = (d : ℚ) - 1 by exact_mod_cast Int.ofNat_sub (by omega : 1 ≤ d),
        show d - 1 - (d - 2) = 1 by omega, show d - (d - 2) = 2 by omega]; simp; ring

private lemma Gp_top3_exact {p k : ℕ} (hpk : 2 * p ≤ k) :
    let d := k - p
    let lead : ℚ := 1 / ((2 : ℚ) ^ d * (3 : ℚ) ^ p * (p.factorial : ℚ) * ((k - 2 * p).factorial : ℚ))
    (Gp p k).coeff d = lead ∧
    (1 ≤ d → (Gp p k).coeff (d - 1) = lead *
      ((25 * (k : ℚ) ^ 2 - 10 * (k : ℚ) * (p : ℚ) - 25 * (k : ℚ) -
        14 * (p : ℚ) ^ 2 + 74 * (p : ℚ)) / 30)) ∧
    (2 ≤ d → (Gp p k).coeff (d - 2) = lead *
      ((4375 * (k : ℚ) ^ 4 - 3500 * (k : ℚ) ^ 3 * (p : ℚ) - 13650 * (k : ℚ) ^ 3 -
        4200 * (k : ℚ) ^ 2 * (p : ℚ) ^ 2 + 30660 * (k : ℚ) ^ 2 * (p : ℚ) + 10325 * (k : ℚ) ^ 2 +
        1960 * (k : ℚ) * (p : ℚ) ^ 3 - 4620 * (k : ℚ) * (p : ℚ) ^ 2 -
        37940 * (k : ℚ) * (p : ℚ) - 1050 * (k : ℚ) +
        1372 * (p : ℚ) ^ 4 - 12312 * (p : ℚ) ^ 3 + 15572 * (p : ℚ) ^ 2 - 1272 * (p : ℚ)) / 12600)) := by
  intro d lead
  set rem : ℚ := (k : ℚ) - 2 * (p : ℚ)
  have hterm_deg : ∀ n ∈ Finset.Icc p (k / 2),
      (C ((n.choose p : ℚ) /
        ((4 : ℚ) ^ (n - p) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ))) *
        cp n * (X - C (2 : ℚ)) ^ (k - 2 * n)).natDegree ≤ k - n := by
    intro n hn; rw [Finset.mem_Icc] at hn
    calc _ ≤ (C _ * cp n).natDegree + ((X - C (2 : ℚ)) ^ (k - 2 * n)).natDegree := natDegree_mul_le
      _ ≤ ((C _).natDegree + (cp n).natDegree) + (k - 2 * n) * (X - C (2 : ℚ)).natDegree := by
          gcongr; exact natDegree_mul_le; exact natDegree_pow_le
      _ ≤ (0 + n) + (k - 2 * n) * 1 := by
          gcongr
          · exact (natDegree_C ((n.choose p : ℚ) / ((4 : ℚ) ^ (n - p) * (2 : ℚ) ^ (k - 2 * n) * ((k - 2 * n).factorial : ℚ)))).le
          · exact cp_natDegree_le n
          · exact le_trans (natDegree_sub_le X (C (2 : ℚ))) (by simp)
      _ = k - n := by omega
  have hpow_deg : ∀ m : ℕ, ((X - C (2 : ℚ)) ^ m).natDegree ≤ m := fun m => by
    calc ((X - C (2 : ℚ)) ^ m).natDegree ≤ m * (X - C (2 : ℚ)).natDegree := natDegree_pow_le
      _ ≤ m * 1 := by gcongr; exact le_trans (natDegree_sub_le X (C (2 : ℚ))) (by simp)
      _ = m := mul_one m
  have hpow_top3 : ∀ m : ℕ,
      ((X - C (2 : ℚ)) ^ m).coeff m = 1 ∧
      (1 ≤ m → ((X - C (2 : ℚ)) ^ m).coeff (m - 1) = -2 * (m : ℚ)) ∧
      (2 ≤ m → ((X - C (2 : ℚ)) ^ m).coeff (m - 2) = 2 * (m : ℚ) * ((m : ℚ) - 1)) := by
    intro m
    have hc : ∀ s : ℕ, s ≤ m →
        ((X - C (2 : ℚ)) ^ m).coeff s = (m.choose s : ℚ) * (-2 : ℚ) ^ (m - s) := by
      intro s hs
      rw [sub_eq_add_neg, add_pow, finsetSum_coeff, Finset.sum_eq_single s]
      · rw [← map_neg, ← map_pow, mul_assoc, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, ← map_natCast C, ← map_mul, coeff_C, if_pos rfl, mul_comm]
      · intro j hj hjs; rw [Finset.mem_range] at hj; rw [← map_neg, ← map_pow, mul_assoc, coeff_X_pow_mul']
        split_ifs with hjs'
        · rw [← map_natCast C, ← map_mul, coeff_C, if_neg (by omega)]
        · rfl
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    refine ⟨by rw [hc m le_rfl]; simp, ?_, ?_⟩
    · intro hm; rw [hc (m - 1) (by omega), ← Nat.choose_symm (by omega : m - 1 ≤ m),
        show m - (m - 1) = 1 by omega, Nat.choose_one_right]; ring
    · intro hm; rw [hc (m - 2) (by omega), ← Nat.choose_symm (by omega : m - 2 ≤ m),
        show m - (m - 2) = 2 by omega, Nat.choose_two_right]
      have heq : m * (m - 1) = 2 * (m * (m - 1) / 2) := (Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd).symm
      have hq : (m : ℚ) * ((m - 1 : ℕ) : ℚ) = 2 * ((m * (m - 1) / 2 : ℕ) : ℚ) := by exact_mod_cast heq
      have hm1 : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by exact_mod_cast Int.ofNat_sub (by omega : 1 ≤ m)
      rw [hm1] at hq; linarith
  have hmul_top : ∀ (A B : Polynomial ℚ) (a b : ℕ), A.natDegree ≤ a → B.natDegree ≤ b →
      (A * B).coeff (a + b) = A.coeff a * B.coeff b := by
    intro A B a b hA hB; rw [coeff_mul, Finset.sum_eq_single (a, b)]
    · intro x hx hne; rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      by_cases h1 : a < x.1
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hA h1), zero_mul]
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hB (by by_contra hc; apply hne; ext <;> dsimp <;> omega)), mul_zero]
    · intro hmem; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal (n := a + b).mpr rfl) hmem
  have hmul_sub1 : ∀ (A B : Polynomial ℚ) (a b : ℕ), A.natDegree ≤ a → B.natDegree ≤ b → 1 ≤ a + b →
      (A * B).coeff (a + b - 1) =
        (if 1 ≤ a then A.coeff (a - 1) * B.coeff b else 0) +
        (if 1 ≤ b then A.coeff a * B.coeff (b - 1) else 0) := by
    intro A B a b hA hB hab; rw [coeff_mul]
    have hsub : ({(a - 1, b), (a, b - 1)} : Finset (ℕ × ℕ)).filter
        (fun x => x.1 + x.2 = a + b - 1) ⊆ Finset.HasAntidiagonal.antidiagonal (a + b - 1) := by
      intro x hx; rw [Finset.mem_filter] at hx; exact Finset.HasAntidiagonal.mem_antidiagonal.mpr hx.2
    rw [← Finset.sum_subset hsub]
    · by_cases ha : 1 ≤ a <;> by_cases hb : 1 ≤ b
      · have h1 : (a - 1, b) ≠ (a, b - 1) := fun h => by have := congrArg Prod.fst h; omega
        have hf : ({(a - 1, b), (a, b - 1)} : Finset (ℕ × ℕ)).filter
            (fun x => x.1 + x.2 = a + b - 1) = {(a - 1, b), (a, b - 1)} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨And.left, fun h => by rcases h with rfl | rfl <;> exact ⟨by simp, by omega⟩⟩
        rw [hf, Finset.sum_pair h1, if_pos ha, if_pos hb]
      · have hb0 : b = 0 := by omega
        have hf : ({(a - 1, b), (a, b - 1)} : Finset (ℕ × ℕ)).filter
            (fun x => x.1 + x.2 = a + b - 1) = {(a - 1, b)} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨by rintro ⟨rfl | rfl, hx⟩ <;> [rfl; omega], by rintro rfl; exact ⟨Or.inl rfl, by omega⟩⟩
        rw [hf, Finset.sum_singleton, if_pos ha, if_neg hb, add_zero]
      · have ha0 : a = 0 := by omega
        have hf : ({(a - 1, b), (a, b - 1)} : Finset (ℕ × ℕ)).filter
            (fun x => x.1 + x.2 = a + b - 1) = {(a, b - 1)} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨by rintro ⟨rfl | rfl, hx⟩ <;> [omega; rfl], by rintro rfl; exact ⟨Or.inr rfl, by omega⟩⟩
        rw [hf, Finset.sum_singleton, if_neg ha, if_pos hb, zero_add]
      · omega
    · intro x hx hx'; rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx; rw [Finset.mem_filter] at hx'
      by_cases h1 : a < x.1
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hA h1), zero_mul]
      · by_cases h2 : b < x.2
        · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hB h2), mul_zero]
        · exfalso; apply hx'
          by_cases h1e : x.1 = a
          · exact ⟨by simp only [Finset.mem_insert, Finset.mem_singleton]; right; ext <;> dsimp <;> omega, hx⟩
          · exact ⟨by simp only [Finset.mem_insert, Finset.mem_singleton]; left; ext <;> dsimp <;> omega, hx⟩
  have hmul_sub2 : ∀ (A B : Polynomial ℚ) (a b : ℕ), A.natDegree ≤ a → B.natDegree ≤ b → 2 ≤ a + b →
      (A * B).coeff (a + b - 2) =
        (if 2 ≤ a then A.coeff (a - 2) * B.coeff b else 0) +
        (if 1 ≤ a ∧ 1 ≤ b then A.coeff (a - 1) * B.coeff (b - 1) else 0) +
        (if 2 ≤ b then A.coeff a * B.coeff (b - 2) else 0) := by
    intro A B a b hA hB hab; rw [coeff_mul]
    have hset : ({(a - 2, b), (a - 1, b - 1), (a, b - 2)} : Finset (ℕ × ℕ)).filter
        (fun x => x.1 + x.2 = a + b - 2) ⊆ Finset.HasAntidiagonal.antidiagonal (a + b - 2) := by
      intro x hx; rw [Finset.mem_filter] at hx; exact Finset.HasAntidiagonal.mem_antidiagonal.mpr hx.2
    rw [← Finset.sum_subset hset]
    · by_cases ha2 : 2 ≤ a <;> by_cases hb2 : 2 ≤ b
      · have hf : ({(a - 2, b), (a - 1, b - 1), (a, b - 2)} : Finset (ℕ × ℕ)).filter
            (fun x => x.1 + x.2 = a + b - 2) = {(a - 2, b), (a - 1, b - 1), (a, b - 2)} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨And.left, by rintro (rfl | rfl | rfl) <;> exact ⟨by simp, by omega⟩⟩
        rw [hf, Finset.sum_insert (by simp; constructor <;> omega),
            Finset.sum_pair (by intro h; have := congrArg Prod.fst h; omega),
            if_pos ha2, if_pos ⟨by omega, by omega⟩, if_pos hb2]; ring
      · by_cases hb1 : 1 ≤ b
        · have hf : ({(a - 2, b), (a - 1, b - 1), (a, b - 2)} : Finset (ℕ × ℕ)).filter
              (fun x => x.1 + x.2 = a + b - 2) = {(a - 2, b), (a - 1, b - 1)} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨by rintro ⟨rfl | rfl | rfl, hx⟩ <;> [exact Or.inl rfl; exact Or.inr rfl; omega],
                   by rintro (rfl | rfl) <;> exact ⟨by simp, by omega⟩⟩
          rw [hf, Finset.sum_pair (by intro h; have := congrArg Prod.fst h; omega),
              if_pos ha2, if_pos ⟨by omega, hb1⟩, if_neg hb2]; ring
        · have hf : ({(a - 2, b), (a - 1, b - 1), (a, b - 2)} : Finset (ℕ × ℕ)).filter
              (fun x => x.1 + x.2 = a + b - 2) = {(a - 2, b)} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨by rintro ⟨rfl | rfl | rfl, hx⟩ <;> [rfl; omega; omega],
                   by rintro rfl; exact ⟨by simp, by omega⟩⟩
          rw [hf, Finset.sum_singleton, if_pos ha2, if_neg (by omega), if_neg hb2]; ring
      · by_cases ha1 : 1 ≤ a
        · have hf : ({(a - 2, b), (a - 1, b - 1), (a, b - 2)} : Finset (ℕ × ℕ)).filter
              (fun x => x.1 + x.2 = a + b - 2) = {(a - 1, b - 1), (a, b - 2)} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨by rintro ⟨rfl | rfl | rfl, hx⟩ <;> [omega; exact Or.inl rfl; exact Or.inr rfl],
                   by rintro (rfl | rfl) <;> exact ⟨by simp, by omega⟩⟩
          rw [hf, Finset.sum_pair (by intro h; have := congrArg Prod.fst h; omega),
              if_neg ha2, if_pos ⟨ha1, by omega⟩, if_pos hb2]; ring
        · have hf : ({(a - 2, b), (a - 1, b - 1), (a, b - 2)} : Finset (ℕ × ℕ)).filter
              (fun x => x.1 + x.2 = a + b - 2) = {(a, b - 2)} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨by rintro ⟨rfl | rfl | rfl, hx⟩ <;> [omega; omega; rfl],
                   by rintro rfl; exact ⟨by simp, by omega⟩⟩
          rw [hf, Finset.sum_singleton, if_neg ha2, if_neg (by omega), if_pos hb2]; ring
      · have hf : ({(a - 2, b), (a - 1, b - 1), (a, b - 2)} : Finset (ℕ × ℕ)).filter
            (fun x => x.1 + x.2 = a + b - 2) = {(a - 1, b - 1)} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨by rintro ⟨rfl | rfl | rfl, hx⟩ <;> [omega; rfl; omega],
                 by rintro rfl; exact ⟨by simp, by omega⟩⟩
        rw [hf, Finset.sum_singleton, if_neg ha2, if_pos ⟨by omega, by omega⟩, if_neg hb2]; ring
    · intro x hx hx'; rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx; rw [Finset.mem_filter] at hx'
      by_cases h1 : a < x.1
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hA h1), zero_mul]
      · by_cases h2 : b < x.2
        · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hB h2), mul_zero]
        · exfalso; apply hx'
          have : x = (a - 2, b) ∨ x = (a - 1, b - 1) ∨ x = (a, b - 2) := by
            have hsum : x.1 + x.2 = a + b - 2 := hx
            by_cases hx1a : x.1 = a
            · right; right; ext <;> dsimp <;> omega
            · by_cases hx1b : x.1 = a - 1
              · right; left; ext <;> dsimp <;> omega
              · left; ext <;> dsimp <;> omega
          exact ⟨by rcases this with rfl | rfl | rfl <;> simp, hx⟩
  -- Helper lemmas for ratio of cp coefficients and factorials
  have hcp_r1 : ∀ n : ℕ, 1 ≤ n → (cp n).coeff (n - 1) =
      ((cp n).coeff n) * ((n : ℚ) * ((n : ℚ) - 1) / 5) := by
    intro n hn; rw [(cp_top3 n).2.1 hn, (cp_top3 n).1]
    have hf : (n.factorial : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ) := by
      exact_mod_cast (by conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ]; rw [show n - 1 + 1 = n by omega] : n.factorial = n * (n - 1).factorial)
    have h6 : (6 : ℚ) ^ n = 6 * (6 : ℚ) ^ (n - 1) := by
      conv_lhs => arg 2; rw [show n = (n - 1) + 1 by omega]
      rw [pow_succ]; ring
    have hnm1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by exact_mod_cast Int.ofNat_sub hn
    have hne : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [hf, h6, hnm1]; field_simp [hne]; ring
  have hcp_r2 : ∀ n : ℕ, 2 ≤ n → (cp n).coeff (n - 2) =
      ((cp n).coeff n) * ((n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * (21 * ((n : ℚ) - 2) + 59) / 1050) := by
    intro n hn; rw [(cp_top3 n).2.2 hn, (cp_top3 n).1]
    have hf : (n.factorial : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n - 2).factorial : ℚ) := by
      have hnat : n.factorial = n * (n - 1) * (n - 2).factorial := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ, show n - 1 = (n - 2) + 1 by omega, Nat.factorial_succ]
        rw [show n - 2 + 1 = n - 1 by omega, show n - 1 + 1 = n by omega]; ring
      have hq : (n.factorial : ℚ) = (n : ℚ) * ((n - 1 : ℕ) : ℚ) * ((n - 2).factorial : ℚ) := by exact_mod_cast hnat
      rwa [show ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 by exact_mod_cast Int.ofNat_sub (by omega : 1 ≤ n)] at hq
    have h6 : (6 : ℚ) ^ n = 36 * (6 : ℚ) ^ (n - 2) := by
      conv_lhs => arg 2; rw [show n = (n - 2) + 2 by omega]
      rw [pow_add]; norm_num; ring
    have hnm2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by exact_mod_cast Int.ofNat_sub hn
    have hne1 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hne2 : (n : ℚ) - 1 ≠ 0 := by
      have hn2 : (2 : ℚ) ≤ n := by exact_mod_cast hn
      linarith
    rw [hf, h6, hnm2]; field_simp [hne1, hne2]; ring
  have hlead_sg : (-1 : ℚ) ^ p * (1 / ((4 : ℚ) ^ 0 * (2 : ℚ) ^ (k - 2 * p) * ((k - 2 * p).factorial : ℚ)) * (cp p).coeff p) = lead := by
    rw [(cp_top3 p).1, pow_zero, one_mul]
    have h6 : (6 : ℚ) ^ p = (2 : ℚ) ^ p * (3 : ℚ) ^ p := by rw [← mul_pow]; norm_num
    have h2 : (2 : ℚ) ^ d = (2 : ℚ) ^ (k - 2 * p) * (2 : ℚ) ^ p := by rw [← pow_add]; congr 1; omega
    have hs : (-1 : ℚ) ^ p * (-1 : ℚ) ^ p = 1 := by rw [← mul_pow]; norm_num
    dsimp only [lead]; rw [h6, h2]; rw [show (-1 : ℚ) ^ p * (1 / ((2 : ℚ) ^ (k - 2 * p) * ((k - 2 * p).factorial : ℚ)) * ((-1 : ℚ) ^ p / ((2 : ℚ) ^ p * (3 : ℚ) ^ p * (p.factorial : ℚ)))) = ((-1 : ℚ) ^ p * (-1 : ℚ) ^ p) / ((2 : ℚ) ^ (k - 2 * p) * (2 : ℚ) ^ p * (3 : ℚ) ^ p * (p.factorial : ℚ) * ((k - 2 * p).factorial : ℚ)) by ring, hs]
  have hlead_p1 : p + 1 ≤ k / 2 →
      (-1 : ℚ) ^ p * (((p + 1).choose p : ℚ) /
        ((4 : ℚ) ^ (p + 1 - p) * (2 : ℚ) ^ (k - 2 * (p + 1)) * ((k - 2 * (p + 1)).factorial : ℚ)) *
        (cp (p + 1)).coeff (p + 1)) = lead * (-(rem * (rem - 1) / 6)) := by
    intro h1; rw [(cp_top3 (p + 1)).1]
    have hch : (p + 1).choose p = p + 1 := by
      rw [← Nat.choose_symm (by omega : p ≤ p + 1), show p + 1 - p = 1 by omega, Nat.choose_one_right]
    have hf1 : ((p + 1).factorial : ℚ) = ((p : ℚ) + 1) * (p.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; rfl
    have hf2 : ((k - 2 * p).factorial : ℚ) = rem * (rem - 1) * ((k - 2 * (p + 1)).factorial : ℚ) := by
      have hnat : (k - 2 * p).factorial = (k - 2 * p) * (k - 2 * p - 1) * (k - 2 * (p + 1)).factorial := by
        conv_lhs => rw [show k - 2 * p = (k - 2 * p - 1) + 1 by omega, Nat.factorial_succ,
                        show k - 2 * p - 1 = (k - 2 * (p + 1)) + 1 by omega, Nat.factorial_succ]
        rw [show k - 2 * (p + 1) + 1 = k - 2 * p - 1 by omega,
            show k - 2 * p - 1 + 1 = k - 2 * p by omega]; ring
      have hq : ((k - 2 * p).factorial : ℚ) = ((k - 2 * p : ℕ) : ℚ) * ((k - 2 * p - 1 : ℕ) : ℚ) * ((k - 2 * (p + 1)).factorial : ℚ) := by
        exact_mod_cast hnat
      have hr1 : ((k - 2 * p : ℕ) : ℚ) = rem := by dsimp [rem]; exact_mod_cast Int.ofNat_sub hpk
      have hr2 : ((k - 2 * p - 1 : ℕ) : ℚ) = rem - 1 := by
        have : ((k - 2 * p - 1 : ℕ) : ℚ) = ((k - 2 * p : ℕ) : ℚ) - 1 := by exact_mod_cast Int.ofNat_sub (by omega : 1 ≤ k - 2 * p)
        rw [this, hr1]
      rwa [hr1, hr2] at hq
    have h2 : (2 : ℚ) ^ d = 4 * (2 : ℚ) ^ (k - 2 * (p + 1)) * (2 : ℚ) ^ p := by
      rw [show d = (k - 2 * (p + 1)) + p + 2 by omega, pow_add, pow_add]; ring
    have h6 : (6 : ℚ) ^ (p + 1) = 6 * (2 : ℚ) ^ p * (3 : ℚ) ^ p := by
      rw [pow_succ, show (6 : ℚ) ^ p = (2 : ℚ) ^ p * (3 : ℚ) ^ p by rw [← mul_pow]; norm_num]; ring
    have hs : (-1 : ℚ) ^ p * (-1 : ℚ) ^ (p + 1) = -1 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
    rw [hch, show p + 1 - p = 1 by omega, pow_one, hf1, h6]
    have hr_ge2 : (2 : ℚ) ≤ rem := by dsimp [rem]; exact_mod_cast (show (2 : ℤ) ≤ (k : ℤ) - 2 * p by omega)
    have hr0 : rem ≠ 0 := by linarith
    have hr1 : rem - 1 ≠ 0 := by linarith
    dsimp only [lead]; rw [hf2, h2]; field_simp [hr0, hr1]; rw [mul_right_comm _ _ ((-1 : ℚ) ^ (p + 1)), hs]; push_cast; ring
  have hlead_p2 : p + 2 ≤ k / 2 →
      (-1 : ℚ) ^ p * (((p + 2).choose p : ℚ) /
        ((4 : ℚ) ^ (p + 2 - p) * (2 : ℚ) ^ (k - 2 * (p + 2)) * ((k - 2 * (p + 2)).factorial : ℚ)) *
        (cp (p + 2)).coeff (p + 2)) =
      lead * (rem * (rem - 1) * (rem - 2) * (rem - 3) / 72) := by
    intro h2; rw [(cp_top3 (p + 2)).1]
    have hch : ((p + 2).choose p : ℚ) = ((p : ℚ) + 2) * ((p : ℚ) + 1) / 2 := by
      rw [← Nat.choose_symm (by omega : p ≤ p + 2), show p + 2 - p = 2 by omega, Nat.choose_two_right]
      have heq : (p + 2) * (p + 1) = 2 * ((p + 2) * (p + 1) / 2) :=
        (Nat.mul_div_cancel' (Nat.even_mul_pred_self (p + 2)).two_dvd).symm
      have hq : ((p : ℚ) + 2) * ((p : ℚ) + 1) = 2 * (((p + 2) * (p + 1) / 2 : ℕ) : ℚ) := by exact_mod_cast heq
      rw [show p + 2 - 1 = p + 1 by omega]; linarith
    have hf1 : ((p + 2).factorial : ℚ) = ((p : ℚ) + 2) * ((p : ℚ) + 1) * (p.factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hf2 : ((k - 2 * p).factorial : ℚ) =
        rem * (rem - 1) * (rem - 2) * (rem - 3) * ((k - 2 * (p + 2)).factorial : ℚ) := by
      have hnat : (k - 2 * p).factorial =
          (k - 2 * p) * (k - 2 * p - 1) * (k - 2 * p - 2) * (k - 2 * p - 3) * (k - 2 * (p + 2)).factorial := by
        conv_lhs => rw [show k - 2 * p = (k - 2 * p - 1) + 1 by omega, Nat.factorial_succ,
                        show k - 2 * p - 1 = (k - 2 * p - 2) + 1 by omega, Nat.factorial_succ,
                        show k - 2 * p - 2 = (k - 2 * p - 3) + 1 by omega, Nat.factorial_succ,
                        show k - 2 * p - 3 = (k - 2 * (p + 2)) + 1 by omega, Nat.factorial_succ]
        rw [show k - 2 * (p + 2) + 1 = k - 2 * p - 3 by omega,
            show k - 2 * p - 3 + 1 = k - 2 * p - 2 by omega,
            show k - 2 * p - 2 + 1 = k - 2 * p - 1 by omega,
            show k - 2 * p - 1 + 1 = k - 2 * p by omega]; ring
      have hq : ((k - 2 * p).factorial : ℚ) =
          ((k - 2 * p : ℕ) : ℚ) * ((k - 2 * p - 1 : ℕ) : ℚ) * ((k - 2 * p - 2 : ℕ) : ℚ) *
          ((k - 2 * p - 3 : ℕ) : ℚ) * ((k - 2 * (p + 2)).factorial : ℚ) := by exact_mod_cast hnat
      have hr : ∀ j : ℕ, j ≤ 3 → ((k - 2 * p - j : ℕ) : ℚ) = rem - (j : ℚ) := fun j hj => by
        have h1 : ((k - 2 * p - j : ℕ) : ℚ) = ((k - 2 * p : ℕ) : ℚ) - (j : ℚ) := by
          exact_mod_cast Int.ofNat_sub (by omega : j ≤ k - 2 * p)
        rw [h1, show ((k - 2 * p : ℕ) : ℚ) = rem by dsimp [rem]; exact_mod_cast Int.ofNat_sub hpk]
      rw [hr 1 (by omega), hr 2 (by omega), hr 3 (by omega), show ((k - 2 * p : ℕ) : ℚ) = rem by dsimp [rem]; exact_mod_cast Int.ofNat_sub hpk] at hq
      simpa using hq
    have hp2 : (2 : ℚ) ^ d = 16 * (2 : ℚ) ^ (k - 2 * (p + 2)) * (2 : ℚ) ^ p := by
      rw [show d = (k - 2 * (p + 2)) + p + 4 by omega, pow_add, pow_add]; norm_num; ring
    have hp6 : (6 : ℚ) ^ (p + 2) = 36 * (2 : ℚ) ^ p * (3 : ℚ) ^ p := by
      rw [pow_add, show (6 : ℚ) ^ p = (2 : ℚ) ^ p * (3 : ℚ) ^ p by rw [← mul_pow]; norm_num]; norm_num; ring
    have hs : (-1 : ℚ) ^ p * (-1 : ℚ) ^ (p + 2) = 1 := by
      rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num
    rw [hch, show p + 2 - p = 2 by omega, hf1, hp6]
    have hr_ge4 : (4 : ℚ) ≤ rem := by dsimp [rem]; exact_mod_cast (show (4 : ℤ) ≤ (k : ℤ) - 2 * p by omega)
    have hr0 : rem ≠ 0 := by linarith
    have hr1 : rem - 1 ≠ 0 := by linarith
    have hr2 : rem - 2 ≠ 0 := by linarith
    have hr3 : rem - 3 ≠ 0 := by linarith
    dsimp only [lead]; rw [hf2, hp2]
    field_simp [hr0, hr1, hr2, hr3]
    rw [hs]; ring
  have hH_top : (Hp p k).coeff d = lead := by
    unfold Hp; rw [coeff_smul, smul_eq_mul, finsetSum_coeff, Finset.sum_eq_single p]
    · rw [mul_assoc, coeff_C_mul, show d = p + (k - 2 * p) by omega,
          hmul_top _ _ p (k - 2 * p) (cp_natDegree_le p) (hpow_deg _), (hpow_top3 _).1, mul_one]
      simpa [Nat.choose_self] using hlead_sg
    · intro n hn hnp; rw [Finset.mem_Icc] at hn
      exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hterm_deg n (Finset.mem_Icc.mpr hn)) (by omega))
    · intro hmem; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hmem
  have hH_sub1 : 1 ≤ d → (Hp p k).coeff (d - 1) = lead *
      ((p : ℚ) * ((p : ℚ) - 1) / 5 - 2 * rem - rem * (rem - 1) / 6) := by
    intro hd1; unfold Hp; rw [coeff_smul, smul_eq_mul, finsetSum_coeff]
    have hsub : ({p, p + 1} : Finset ℕ).filter (fun n => n ≤ k / 2) ⊆ Finset.Icc p (k / 2) := by
      intro n hn; rw [Finset.mem_filter] at hn; rw [Finset.mem_Icc]
      rcases (by simpa using hn.1 : n = p ∨ n = p + 1) with rfl | rfl <;> omega
    rw [← Finset.sum_subset hsub]
    · have ht_p : (-1 : ℚ) ^ p * (C ((p.choose p : ℚ) /
            ((4 : ℚ) ^ (p - p) * (2 : ℚ) ^ (k - 2 * p) * ((k - 2 * p).factorial : ℚ))) *
            cp p * (X - C (2 : ℚ)) ^ (k - 2 * p)).coeff (d - 1) =
          lead * ((p : ℚ) * ((p : ℚ) - 1) / 5 - 2 * rem) := by
        rw [mul_assoc, coeff_C_mul, show d - 1 = p + (k - 2 * p) - 1 by omega,
            hmul_sub1 _ _ p (k - 2 * p) (cp_natDegree_le p) (hpow_deg _) (by omega),
            (hpow_top3 _).1, mul_one]
        have ha : (if 1 ≤ p then (cp p).coeff (p - 1) else 0) =
            (cp p).coeff p * ((p : ℚ) * ((p : ℚ) - 1) / 5) := by
          split_ifs with hp1; · exact hcp_r1 p hp1
          · have hp0 : p = 0 := by omega
            rw [hp0]; simp
        have hb : (if 1 ≤ k - 2 * p then (cp p).coeff p * ((X - C (2 : ℚ)) ^ (k - 2 * p)).coeff (k - 2 * p - 1) else 0) =
            (cp p).coeff p * (-2 * rem) := by
          split_ifs with hk1
          · rw [(hpow_top3 _).2.1 hk1, show ((k - 2 * p : ℕ) : ℚ) = rem by dsimp [rem]; exact_mod_cast Int.ofNat_sub hpk]
          · rw [show rem = 0 by dsimp [rem]; exact_mod_cast (show (k : ℤ) - 2 * p = 0 by omega)]; simp
        rw [ha, hb, Nat.choose_self, Nat.cast_one, Nat.sub_self]
        linear_combination ((p : ℚ) * ((p : ℚ) - 1) / 5 - 2 * rem) * hlead_sg
      by_cases h1 : p + 1 ≤ k / 2
      · have hf : ({p, p + 1} : Finset ℕ).filter (fun n => n ≤ k / 2) = {p, p + 1} := by
          ext n; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨And.left, by rintro (rfl | rfl) <;> exact ⟨by simp, by omega⟩⟩
        rw [hf, Finset.sum_pair (by omega), mul_add, ht_p]
        have ht_p1 : (-1 : ℚ) ^ p * (C (((p + 1).choose p : ℚ) /
              ((4 : ℚ) ^ (p + 1 - p) * (2 : ℚ) ^ (k - 2 * (p + 1)) * ((k - 2 * (p + 1)).factorial : ℚ))) *
              cp (p + 1) * (X - C (2 : ℚ)) ^ (k - 2 * (p + 1))).coeff (d - 1) =
            lead * (-(rem * (rem - 1) / 6)) := by
          rw [mul_assoc, coeff_C_mul, show d - 1 = (p + 1) + (k - 2 * (p + 1)) by omega,
              hmul_top _ _ (p + 1) (k - 2 * (p + 1)) (cp_natDegree_le _) (hpow_deg _),
              (hpow_top3 _).1, mul_one]
          exact hlead_p1 h1
        rw [ht_p1]; ring
      · have hf : ({p, p + 1} : Finset ℕ).filter (fun n => n ≤ k / 2) = {p} := by
          ext n; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨by rintro ⟨rfl | rfl, hn⟩ <;> [rfl; omega], by rintro rfl; exact ⟨Or.inl rfl, by omega⟩⟩
        rw [hf, Finset.sum_singleton, ht_p]
        have hrr : rem * (rem - 1) = 0 := by
          rcases (show k - 2 * p = 0 ∨ k - 2 * p = 1 by omega) with h | h
          · rw [show rem = 0 by dsimp [rem]; exact_mod_cast (show (k : ℤ) - 2 * p = 0 by omega)]; ring
          · rw [show rem = 1 by dsimp [rem]; exact_mod_cast (show (k : ℤ) - 2 * p = 1 by omega)]; ring
        rw [hrr]; ring
    · intro n hn hn'; rw [Finset.mem_Icc] at hn; rw [Finset.mem_filter] at hn'
      have : p + 2 ≤ n := by by_contra hc; apply hn'; exact ⟨by simp; omega, hn.2⟩
      exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hterm_deg n (Finset.mem_Icc.mpr hn)) (by omega))
  have hH_sub2 : 2 ≤ d → (Hp p k).coeff (d - 2) = lead *
      ((p : ℚ) * ((p : ℚ) - 1) * ((p : ℚ) - 2) * (21 * ((p : ℚ) - 2) + 59) / 1050 -
        2 * rem * (p : ℚ) * ((p : ℚ) - 1) / 5 + 2 * rem * (rem - 1) -
        rem * (rem - 1) / 6 * ((p : ℚ) * ((p : ℚ) + 1) / 5 - 2 * (rem - 2)) +
        rem * (rem - 1) * (rem - 2) * (rem - 3) / 72) := by
    intro hd2; unfold Hp; rw [coeff_smul, smul_eq_mul, finsetSum_coeff]
    have hsub : ({p, p + 1, p + 2} : Finset ℕ).filter (fun n => n ≤ k / 2) ⊆ Finset.Icc p (k / 2) := by
      intro n hn; rw [Finset.mem_filter] at hn; rw [Finset.mem_Icc]
      rcases (by simpa using hn.1 : n = p ∨ n = p + 1 ∨ n = p + 2) with rfl | rfl | rfl <;> omega
    rw [← Finset.sum_subset hsub]
    · have ht_p : (-1 : ℚ) ^ p * (C ((p.choose p : ℚ) /
            ((4 : ℚ) ^ (p - p) * (2 : ℚ) ^ (k - 2 * p) * ((k - 2 * p).factorial : ℚ))) *
            cp p * (X - C (2 : ℚ)) ^ (k - 2 * p)).coeff (d - 2) =
          lead * ((p : ℚ) * ((p : ℚ) - 1) * ((p : ℚ) - 2) * (21 * ((p : ℚ) - 2) + 59) / 1050 -
            2 * rem * (p : ℚ) * ((p : ℚ) - 1) / 5 + 2 * rem * (rem - 1)) := by
        rw [mul_assoc, coeff_C_mul, show d - 2 = p + (k - 2 * p) - 2 by omega,
            hmul_sub2 _ _ p (k - 2 * p) (cp_natDegree_le p) (hpow_deg _) (by omega),
            (hpow_top3 _).1, mul_one]
        have ha : (if 2 ≤ p then (cp p).coeff (p - 2) else 0) =
            (cp p).coeff p * ((p : ℚ) * ((p : ℚ) - 1) * ((p : ℚ) - 2) * (21 * ((p : ℚ) - 2) + 59) / 1050) := by
          split_ifs with hp2; · exact hcp_r2 p hp2
          · rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> simp
        have hb : (if 1 ≤ p ∧ 1 ≤ k - 2 * p then (cp p).coeff (p - 1) * ((X - C (2 : ℚ)) ^ (k - 2 * p)).coeff (k - 2 * p - 1) else 0) =
            (cp p).coeff p * (-2 * rem * (p : ℚ) * ((p : ℚ) - 1) / 5) := by
          split_ifs with h12
          · rw [hcp_r1 p h12.1, (hpow_top3 _).2.1 h12.2,
                show ((k - 2 * p : ℕ) : ℚ) = rem by dsimp [rem]; exact_mod_cast Int.ofNat_sub hpk]; ring
          · rcases (by omega : p = 0 ∨ k - 2 * p = 0) with h0 | h0
            · subst h0; simp
            · rw [show rem = 0 by dsimp [rem]; exact_mod_cast (show (k : ℤ) - 2 * p = 0 by omega)]; simp
        have hc : (if 2 ≤ k - 2 * p then (cp p).coeff p * ((X - C (2 : ℚ)) ^ (k - 2 * p)).coeff (k - 2 * p - 2) else 0) =
            (cp p).coeff p * (2 * rem * (rem - 1)) := by
          split_ifs with hk2
          · rw [(hpow_top3 _).2.2 hk2,
                show ((k - 2 * p : ℕ) : ℚ) = rem by dsimp [rem]; exact_mod_cast Int.ofNat_sub hpk]
          · rcases (show k - 2 * p = 0 ∨ k - 2 * p = 1 by omega) with h | h
            · rw [show rem = 0 by dsimp [rem]; exact_mod_cast (show (k : ℤ) - 2 * p = 0 by omega)]; simp
            · rw [show rem = 1 by dsimp [rem]; exact_mod_cast (show (k : ℤ) - 2 * p = 1 by omega)]; simp
        rw [ha, hb, hc, Nat.choose_self, Nat.cast_one, Nat.sub_self]
        linear_combination ((p : ℚ) * ((p : ℚ) - 1) * ((p : ℚ) - 2) * (21 * ((p : ℚ) - 2) + 59) / 1050 -
          2 * rem * (p : ℚ) * ((p : ℚ) - 1) / 5 + 2 * rem * (rem - 1)) * hlead_sg
      have ht_p1 : p + 1 ≤ k / 2 →
          (-1 : ℚ) ^ p * (C (((p + 1).choose p : ℚ) /
            ((4 : ℚ) ^ (p + 1 - p) * (2 : ℚ) ^ (k - 2 * (p + 1)) * ((k - 2 * (p + 1)).factorial : ℚ))) *
            cp (p + 1) * (X - C (2 : ℚ)) ^ (k - 2 * (p + 1))).coeff (d - 2) =
          lead * (-(rem * (rem - 1) / 6 * ((p : ℚ) * ((p : ℚ) + 1) / 5 - 2 * (rem - 2)))) := by
        intro h1
        rw [mul_assoc, coeff_C_mul, show d - 2 = (p + 1) + (k - 2 * (p + 1)) - 1 by omega,
            hmul_sub1 _ _ (p + 1) (k - 2 * (p + 1)) (cp_natDegree_le _) (hpow_deg _) (by omega),
            if_pos (by omega : 1 ≤ p + 1), (hpow_top3 _).1, mul_one,
            hcp_r1 (p + 1) (by omega)]
        have hb : (if 1 ≤ k - 2 * (p + 1) then (cp (p + 1)).coeff (p + 1) * ((X - C (2 : ℚ)) ^ (k - 2 * (p + 1))).coeff (k - 2 * (p + 1) - 1) else 0) =
            (cp (p + 1)).coeff (p + 1) * (-2 * (rem - 2)) := by
          split_ifs with hk1
          · rw [(hpow_top3 _).2.1 hk1,
                show ((k - 2 * (p + 1) : ℕ) : ℚ) = rem - 2 by
                  dsimp [rem]; have := Int.ofNat_sub (by omega : 2 * (p + 1) ≤ k)
                  have : ((k - 2 * (p + 1) : ℕ) : ℚ) = (k : ℚ) - 2 * ((p : ℚ) + 1) := by exact_mod_cast this
                  linarith]
          · have hr2 : rem - 2 = 0 := by
              dsimp [rem]
              have hkq : (k : ℚ) = 2 * (p : ℚ) + 2 := by exact_mod_cast (show k = 2 * p + 2 by omega)
              linarith
            rw [hr2]; simp
        rw [hb]; push_cast
        linear_combination ((p : ℚ) * ((p : ℚ) + 1) / 5 - 2 * (rem - 2)) * hlead_p1 h1
      have ht_p2 : p + 2 ≤ k / 2 →
          (-1 : ℚ) ^ p * (C (((p + 2).choose p : ℚ) /
            ((4 : ℚ) ^ (p + 2 - p) * (2 : ℚ) ^ (k - 2 * (p + 2)) * ((k - 2 * (p + 2)).factorial : ℚ))) *
            cp (p + 2) * (X - C (2 : ℚ)) ^ (k - 2 * (p + 2))).coeff (d - 2) =
          lead * (rem * (rem - 1) * (rem - 2) * (rem - 3) / 72) := by
        intro h2
        rw [mul_assoc, coeff_C_mul, show d - 2 = (p + 2) + (k - 2 * (p + 2)) by omega,
            hmul_top _ _ (p + 2) (k - 2 * (p + 2)) (cp_natDegree_le _) (hpow_deg _),
            (hpow_top3 _).1, mul_one]
        exact hlead_p2 h2
      by_cases h1 : p + 1 ≤ k / 2
      · by_cases h2 : p + 2 ≤ k / 2
        · have hf : ({p, p + 1, p + 2} : Finset ℕ).filter (fun n => n ≤ k / 2) = {p, p + 1, p + 2} := by
            ext n; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨And.left, by rintro (rfl | rfl | rfl) <;> exact ⟨by simp, by omega⟩⟩
          rw [hf, Finset.sum_insert (by simp), Finset.sum_pair (by omega),
              mul_add, mul_add, ht_p, ht_p1 h1, ht_p2 h2]; ring
        · have hf : ({p, p + 1, p + 2} : Finset ℕ).filter (fun n => n ≤ k / 2) = {p, p + 1} := by
            ext n; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨by rintro ⟨rfl | rfl | rfl, hn⟩ <;> [exact Or.inl rfl; exact Or.inr rfl; omega],
                   by rintro (rfl | rfl) <;> exact ⟨by simp, by omega⟩⟩
          rw [hf, Finset.sum_pair (by omega), mul_add, ht_p, ht_p1 h1]
          have hz : rem * (rem - 1) * (rem - 2) * (rem - 3) = 0 := by
            rcases (show k - 2 * p = 2 ∨ k - 2 * p = 3 by omega) with h | h
            · rw [show rem = 2 by dsimp [rem]; exact_mod_cast (show (k : ℤ) - 2 * p = 2 by omega)]; ring
            · rw [show rem = 3 by dsimp [rem]; exact_mod_cast (show (k : ℤ) - 2 * p = 3 by omega)]; ring
          rw [hz]; ring
      · have hf : ({p, p + 1, p + 2} : Finset ℕ).filter (fun n => n ≤ k / 2) = {p} := by
          ext n; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨by rintro ⟨rfl | rfl | rfl, hn⟩ <;> [rfl; omega; omega],
                 by rintro rfl; exact ⟨by simp, by omega⟩⟩
        rw [hf, Finset.sum_singleton, ht_p]
        have hz : rem * (rem - 1) = 0 := by
          rcases (show k - 2 * p = 0 ∨ k - 2 * p = 1 by omega) with h | h
          · rw [show rem = 0 by dsimp [rem]; exact_mod_cast (show (k : ℤ) - 2 * p = 0 by omega)]; ring
          · rw [show rem = 1 by dsimp [rem]; exact_mod_cast (show (k : ℤ) - 2 * p = 1 by omega)]; ring
        rw [hz]; ring
    · intro n hn hn'; rw [Finset.mem_Icc] at hn; rw [Finset.mem_filter] at hn'
      have : p + 3 ≤ n := by by_contra hc; apply hn'; exact ⟨by simp; omega, hn.2⟩
      exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hterm_deg n (Finset.mem_Icc.mpr hn)) (by omega))
  have htaylor_top3 := poly_taylor_top3 d
  have hHt := htaylor_top3 (Hp p k) ((k : ℚ) + 1) (Hp_natDegree_le p k hpk)
  have hdq : (d : ℚ) = (k : ℚ) - (p : ℚ) := by exact_mod_cast Int.ofNat_sub (by omega : p ≤ k)
  refine ⟨hHt.1.trans hH_top, fun hd1 => ?_, fun hd2 => ?_⟩
  · change (taylor ((k : ℚ) + 1) (Hp p k)).coeff (d - 1) = _
    rw [hHt.2.1 hd1, hH_sub1 hd1, hH_top, hdq]; dsimp only [rem]; ring
  · change (taylor ((k : ℚ) + 1) (Hp p k)).coeff (d - 2) = _
    rw [hHt.2.2 hd2, hH_sub2 hd2, hH_sub1 (by omega), hH_top, hdq]; dsimp only [rem]; ring

/-- Exact closure of `r = k - p - 2` across all `k ≥ 4, 1 ≤ p ≤ k / 2`. -/
private def r2_x1 (K P : ℚ) : ℚ :=
  (25 * K ^ 2 - 10 * K * P - 25 * K - 14 * P ^ 2 + 74 * P) / 30

private def r2_x2 (K P : ℚ) : ℚ :=
  (4375 * K ^ 4 - 3500 * K ^ 3 * P - 13650 * K ^ 3 -
    4200 * K ^ 2 * P ^ 2 + 30660 * K ^ 2 * P + 10325 * K ^ 2 +
    1960 * K * P ^ 3 - 4620 * K * P ^ 2 - 37940 * K * P - 1050 * K +
    1372 * P ^ 4 - 12312 * P ^ 3 + 15572 * P ^ 2 - 1272 * P) / 12600

private def r2_even_d2_rhs_q5 (w : ℚ) : ℚ :=
  487872 * w ^ 6 + 6098400 * w ^ 5 + 28906416 * w ^ 4 + 67753224 * w ^ 3 + 82999224 * w ^ 2 + 49762944 * w + 10977120

private def r2_even_d2_rhs_q4 (w : ℚ) : ℚ :=
  2661120 * w ^ 7 + 41909376 * w ^ 6 + 264687168 * w ^ 5 + 873916128 * w ^ 4 + 1630481856 * w ^ 3 + 1710555648 * w ^ 2 + 921201408 * w + 189789696

private def r2_even_d2_rhs_q3 (w : ℚ) : ℚ :=
  5107200 * w ^ 8 + 100356480 * w ^ 7 + 812499264 * w ^ 6 + 3559457952 * w ^ 5 + 9245806992 * w ^ 4 + 14558981184 * w ^ 3 + 13490877072 * w ^ 2 + 6634850112 * w + 1286017344

private def r2_even_d2_rhs_q2 (w : ℚ) : ℚ :=
  4032000 * w ^ 9 + 101794560 * w ^ 8 + 1049650560 * w ^ 7 + 5923125504 * w ^ 6 + 20346839712 * w ^ 5 + 44274539952 * w ^ 4 + 60974366184 * w ^ 3 + 50972879352 * w ^ 2 + 23181772032 * w + 4253403744

private def r2_even_d2_rhs_q1 (w : ℚ) : ℚ :=
  1120000 * w ^ 10 + 41731200 * w ^ 9 + 567710080 * w ^ 8 + 4107629120 * w ^ 7 + 18145791472 * w ^ 6 + 51927945992 * w ^ 5 + 98082873936 * w ^ 4 + 120798125960 * w ^ 3 + 92423681328 * w ^ 2 + 39228454368 * w + 6847066944

private def r2_even_d2_rhs_q0 (w : ℚ) : ℚ :=
  4480000 * w ^ 10 + 97574400 * w ^ 9 + 946059520 * w ^ 8 + 5367729920 * w ^ 7 + 19689156928 * w ^ 6 + 48632720864 * w ^ 5 + 81575121264 * w ^ 4 + 91222980128 * w ^ 3 + 64541436624 * w ^ 2 + 25742453184 * w + 4290850368

private def r2_even_d2_rhs (q w : ℚ) : ℚ :=
  (q ^ 5 * r2_even_d2_rhs_q5 w + q ^ 4 * r2_even_d2_rhs_q4 w + q ^ 3 * r2_even_d2_rhs_q3 w + q ^ 2 * r2_even_d2_rhs_q2 w + q * r2_even_d2_rhs_q1 w + r2_even_d2_rhs_q0 w) / 14175

private lemma r2_even_d2_rhs_nonneg (q w : ℚ) (hq : 0 ≤ q) (hw : 0 ≤ w) : 0 ≤ r2_even_d2_rhs q w := by
  dsimp only [r2_even_d2_rhs, r2_even_d2_rhs_q5, r2_even_d2_rhs_q4, r2_even_d2_rhs_q3, r2_even_d2_rhs_q2, r2_even_d2_rhs_q1, r2_even_d2_rhs_q0]; positivity

private def r2_even_det_rhs_q11 (w : ℚ) : ℚ :=
  3719048256 * w ^ 5 + 27892861920 * w ^ 4 + 80889299568 * w ^ 3 + 112036328712 * w ^ 2 + 72521440992 * w + 16735717152

private def r2_even_det_rhs_q10 (w : ℚ) : ℚ :=
  55447628544 * w ^ 6 + 565633430208 * w ^ 5 + 2329307541792 * w ^ 4 + 4927992510672 * w ^ 3 + 5593237267464 * w ^ 2 + 3170150542944 * w + 673992972576

private def r2_even_det_rhs_q9 (w : ℚ) : ℚ :=
  369394724160 * w ^ 7 + 4768286025888 * w ^ 6 + 25708497201936 * w ^ 5 + 74759247684504 * w ^ 4 + 125905415471784 * w ^ 3 + 121670283842928 * w ^ 2 + 61454380006368 * w + 12107114960832

private def r2_even_det_rhs_q8 (w : ℚ) : ℚ :=
  1450536861312 * w ^ 8 + 22660969472064 * w ^ 7 + 151684375386528 * w ^ 6 + 566672949265392 * w ^ 5 + 1287516896442288 * w ^ 4 + 1811904319664064 * w ^ 3 + 1529257883323104 * w ^ 2 + 697519938957696 * w + 127973566541952

private def r2_even_det_rhs_q7 (w : ℚ) : ℚ :=
  3728389271040 * w ^ 9 + 68395811565312 * w ^ 8 + 548077594710528 * w ^ 7 + 2513243793302784 * w ^ 6 + 7249497469964064 * w ^ 5 + 13593857316868944 * w ^ 4 + 16487384013285984 * w ^ 3 + 12376058058239904 * w ^ 2 + 5150408662430208 * w + 883796064757632

private def r2_even_det_rhs_q6 (w : ℚ) : ℚ :=
  6584331801600 * w ^ 10 + 138770393771520 * w ^ 9 + 1296841209138432 * w ^ 8 + 7067228387595264 * w ^ 7 + 24827730571733760 * w ^ 6 + 58614875380262016 * w ^ 5 + 93876590530367424 * w ^ 4 + 100250575577188200 * w ^ 3 + 67840308572233176 * w ^ 2 + 25971335776038528 * w + 4183818891130080

private def r2_even_det_rhs_q5 (w : ℚ) : ℚ :=
  8151382848000 * w ^ 11 + 194142713721600 * w ^ 10 + 2074665127261440 * w ^ 9 + 13119036890682240 * w ^ 8 + 54477539094970080 * w ^ 7 + 155734611038235216 * w ^ 6 + 312061681019728176 * w ^ 5 + 437014200938777448 * w ^ 4 + 417393012969602880 * w ^ 3 + 257313025943136864 * w ^ 2 + 91222542097478784 * w + 13840553864201472

private def r2_even_det_rhs_q4 (w : ℚ) : ℚ :=
  7075286400000 * w ^ 12 + 187984493760000 * w ^ 11 + 2262288377932800 * w ^ 10 + 16298060699961600 * w ^ 9 + 78222630359457600 * w ^ 8 + 263204839252436256 * w ^ 7 + 635718711781680192 * w ^ 6 + 1108301078225512368 * w ^ 5 + 1380403570871954928 * w ^ 4 + 1193292811119440016 * w ^ 3 + 675733841180282376 * w ^ 2 + 223057349383323744 * w + 31963340032549920

private def r2_even_det_rhs_q3 (w : ℚ) : ℚ :=
  4221212800000 * w ^ 13 + 123818296000000 * w ^ 12 + 1657699845536000 * w ^ 11 + 13410463937727360 * w ^ 10 + 73106781278399680 * w ^ 9 + 283401458379722144 * w ^ 8 + 802915294833318192 * w ^ 7 + 1680955523615071336 * w ^ 6 + 2595705751922280080 * w ^ 5 + 2912568560716210304 * w ^ 4 + 2300130676399849008 * w ^ 3 + 1204446790116181224 * w ^ 2 + 371862201340798560 * w + 50447286367703712

private def r2_even_det_rhs_q2 (w : ℚ) : ℚ :=
  1649536000000 * w ^ 14 + 52962492800000 * w ^ 13 + 781005565939200 * w ^ 12 + 7012321861932800 * w ^ 11 + 42821848345413760 * w ^ 10 + 188069231802244800 * w ^ 9 + 612201205528641056 * w ^ 8 + 1499061698303485456 * w ^ 7 + 2771059609702893336 * w ^ 6 + 3841526992400973496 * w ^ 5 + 3922264570081137488 * w ^ 4 + 2850851218439382888 * w ^ 3 + 1387941331640030280 * w ^ 2 + 402284200139275968 * w + 51770298685959072

private def r2_even_det_rhs_q1 (w : ℚ) : ℚ :=
  380240000000 * w ^ 15 + 13268808000000 * w ^ 14 + 213741404128000 * w ^ 13 + 2109521640822400 * w ^ 12 + 14268296500315200 * w ^ 11 + 70049410609804640 * w ^ 10 + 257774328637142800 * w ^ 9 + 723551635311953784 * w ^ 8 + 1560476080423755320 * w ^ 7 + 2582658875873421296 * w ^ 6 + 3248096478105935568 * w ^ 5 + 3041754714976903240 * w ^ 4 + 2047070477797618056 * w ^ 3 + 930720003210911088 * w ^ 2 + 254025797373357408 * w + 31062388803768000

private def r2_even_det_rhs_q0 (w : ℚ) : ℚ :=
  39200000000 * w ^ 16 + 1477840000000 * w ^ 15 + 25824818880000 * w ^ 14 + 277925335968000 * w ^ 13 + 2062729048643200 * w ^ 12 + 11196759995646400 * w ^ 11 + 45974861728865440 * w ^ 10 + 145608796919157040 * w ^ 9 + 359260649363780080 * w ^ 8 + 692221554764294240 * w ^ 7 + 1036895689147184160 * w ^ 6 + 1192927849706479600 * w ^ 5 + 1031244057271847440 * w ^ 4 + 645767186384221440 * w ^ 3 + 275193704749864320 * w ^ 2 + 70906296768733440 * w + 8249476883155200

private def r2_even_det_rhs (q w : ℚ) : ℚ :=
  (q ^ 11 * r2_even_det_rhs_q11 w + q ^ 10 * r2_even_det_rhs_q10 w + q ^ 9 * r2_even_det_rhs_q9 w + q ^ 8 * r2_even_det_rhs_q8 w + q ^ 7 * r2_even_det_rhs_q7 w + q ^ 6 * r2_even_det_rhs_q6 w + q ^ 5 * r2_even_det_rhs_q5 w + q ^ 4 * r2_even_det_rhs_q4 w + q ^ 3 * r2_even_det_rhs_q3 w + q ^ 2 * r2_even_det_rhs_q2 w + q * r2_even_det_rhs_q1 w + r2_even_det_rhs_q0 w) / 22325625

private lemma r2_even_det_rhs_nonneg (q w : ℚ) (hq : 0 ≤ q) (hw : 0 ≤ w) : 0 ≤ r2_even_det_rhs q w := by
  dsimp only [r2_even_det_rhs, r2_even_det_rhs_q11, r2_even_det_rhs_q10, r2_even_det_rhs_q9, r2_even_det_rhs_q8, r2_even_det_rhs_q7, r2_even_det_rhs_q6, r2_even_det_rhs_q5, r2_even_det_rhs_q4, r2_even_det_rhs_q3, r2_even_det_rhs_q2, r2_even_det_rhs_q1, r2_even_det_rhs_q0]; positivity

private def r2_odd_d2_rhs_q5 (w : ℚ) : ℚ :=
  487872 * w ^ 6 + 8049888 * w ^ 5 + 52568208 * w ^ 4 + 176304744 * w ^ 3 + 322727328 * w ^ 2 + 307054440 * w + 118918800

private def r2_odd_d2_rhs_q4 (w : ℚ) : ℚ :=
  2661120 * w ^ 7 + 53884416 * w ^ 6 + 450287232 * w ^ 5 + 2025004032 * w ^ 4 + 5314917936 * w ^ 3 + 8164842144 * w ^ 2 + 6810613920 * w + 2382350400

private def r2_odd_d2_rhs_q3 (w : ℚ) : ℚ :=
  5107200 * w ^ 8 + 125892480 * w ^ 7 + 1310068224 * w ^ 6 + 7553254848 * w ^ 5 + 26481345888 * w ^ 4 + 57957733944 * w ^ 3 + 77472441936 * w ^ 2 + 57901047480 * w + 18539247600

private def r2_odd_d2_rhs_q2 (w : ℚ) : ℚ :=
  4032000 * w ^ 9 + 123970560 * w ^ 8 + 1604991360 * w ^ 7 + 11633264064 * w ^ 6 + 52426180608 * w ^ 5 + 153082758288 * w ^ 4 + 290559081744 * w ^ 3 + 346433502096 * w ^ 2 + 235783133280 * w + 69856473600

private def r2_odd_d2_rhs_q1 (w : ℚ) : ℚ :=
  1120000 * w ^ 10 + 48451200 * w ^ 9 + 813191680 * w ^ 8 + 7452128320 * w ^ 7 + 42465155632 * w ^ 6 + 159482880040 * w ^ 5 + 403017046680 * w ^ 4 + 679953979000 * w ^ 3 + 735237515928 * w ^ 2 + 460983284640 * w + 127413280800

private def r2_odd_d2_rhs_q0 (w : ℚ) : ℚ :=
  4480000 * w ^ 10 + 124454400 * w ^ 9 + 1546558720 * w ^ 8 + 11320933120 * w ^ 7 + 54045802048 * w ^ 6 + 175749927136 * w ^ 5 + 394033305456 * w ^ 4 + 601024657408 * w ^ 3 + 596452519152 * w ^ 2 + 347472135360 * w + 90158443200

private def r2_odd_d2_rhs (q w : ℚ) : ℚ :=
  (q ^ 5 * r2_odd_d2_rhs_q5 w + q ^ 4 * r2_odd_d2_rhs_q4 w + q ^ 3 * r2_odd_d2_rhs_q3 w + q ^ 2 * r2_odd_d2_rhs_q2 w + q * r2_odd_d2_rhs_q1 w + r2_odd_d2_rhs_q0 w) / 14175

private lemma r2_odd_d2_rhs_nonneg (q w : ℚ) (hq : 0 ≤ q) (hw : 0 ≤ w) : 0 ≤ r2_odd_d2_rhs q w := by
  dsimp only [r2_odd_d2_rhs, r2_odd_d2_rhs_q5, r2_odd_d2_rhs_q4, r2_odd_d2_rhs_q3, r2_odd_d2_rhs_q2, r2_odd_d2_rhs_q1, r2_odd_d2_rhs_q0]; positivity

private def r2_odd_det_rhs_q11 (w : ℚ) : ℚ :=
  3719048256 * w ^ 5 + 40909530816 * w ^ 4 + 178514316288 * w ^ 3 + 385851256560 * w ^ 2 + 412581915900 * w + 174330387000

private def r2_odd_det_rhs_q10 (w : ℚ) : ℚ :=
  55447628544 * w ^ 6 + 787423944384 * w ^ 5 + 4613986504512 * w ^ 4 + 14272692920640 * w ^ 3 + 24566849445600 * w ^ 2 + 22290517210500 * w + 8320313925000

private def r2_odd_det_rhs_q9 (w : ℚ) : ℚ :=
  369394724160 * w ^ 7 + 6430562284608 * w ^ 6 + 47549312450496 * w ^ 5 + 193522638708432 * w ^ 4 + 467993532506364 * w ^ 3 + 672074296517160 * w ^ 2 + 530300356221600 * w + 177194103984000

private def r2_odd_det_rhs_q8 (w : ℚ) : ℚ :=
  1450536861312 * w ^ 8 + 29913653778624 * w ^ 7 + 267765465259584 * w ^ 6 + 1358492717853792 * w ^ 5 + 4271237753477832 * w ^ 4 + 8518522682630844 * w ^ 3 + 10518757565602032 * w ^ 2 + 7347798077061960 * w + 2221330738993200

private def r2_odd_det_rhs_q7 (w : ℚ) : ℚ :=
  3728389271040 * w ^ 9 + 88901952556032 * w ^ 8 + 935527178648448 * w ^ 7 + 5701459174541568 * w ^ 6 + 22171916900743776 * w ^ 5 + 57040057892382912 * w ^ 4 + 97042407482595528 * w ^ 3 + 105235234096633776 * w ^ 2 + 65969463495115980 * w + 18201792158904600

private def r2_odd_det_rhs_q6 (w : ℚ) : ℚ :=
  6584331801600 * w ^ 10 + 178276384581120 * w ^ 9 + 2158195941326592 * w ^ 8 + 15382214372363904 * w ^ 7 + 71472651704343936 * w ^ 6 + 226179469624412160 * w ^ 5 + 493574802736104576 * w ^ 4 + 733190150506989744 * w ^ 3 + 709266186560206008 * w ^ 2 + 403290836047658340 * w + 102295036859581800

private def r2_odd_det_rhs_q5 (w : ℚ) : ℚ :=
  8151382848000 * w ^ 11 + 247126702233600 * w ^ 10 + 3384947072519040 * w ^ 9 + 27651536869272960 * w ^ 8 + 149682386970642720 * w ^ 7 + 563719351856281536 * w ^ 6 + 1507003854989401512 * w ^ 5 + 2859208949358033816 * w ^ 4 + 3772066698713290500 * w ^ 3 + 3294526889654336016 * w ^ 2 + 1713817237894381080 * w + 402083441831667600

private def r2_odd_det_rhs_q4 (w : ℚ) : ℚ :=
  7075286400000 * w ^ 12 + 237511498560000 * w ^ 11 + 3632845041772800 * w ^ 10 + 33483681409718400 * w ^ 9 + 207141203271201600 * w ^ 8 + 906124626512466336 * w ^ 7 + 2873889053473164144 * w ^ 6 + 6658140655410737016 * w ^ 5 + 11181395344334286576 * w ^ 4 + 13271684262377489652 * w ^ 3 + 10565773613095549416 * w ^ 2 + 5064055647410886480 * w + 1104625874097021600

private def r2_odd_det_rhs_q3 (w : ℚ) : ℚ :=
  4221212800000 * w ^ 13 + 155477392000000 * w ^ 12 + 2627473388736000 * w ^ 11 + 26982886360111360 * w ^ 10 + 187909322284176640 * w ^ 9 + 937194621984473664 * w ^ 8 + 3444178859048185952 * w ^ 7 + 9442910056755466736 * w ^ 6 + 19313604056598261372 * w ^ 5 + 29101532408158674296 * w ^ 4 + 31395142211861837132 * w ^ 3 + 22958894043832307328 * w ^ 2 + 10198156817801237040 * w + 2077421188067524800

private def r2_odd_det_rhs_q2 (w : ℚ) : ℚ :=
  1649536000000 * w ^ 14 + 66158780800000 * w ^ 13 + 1224481045939200 * w ^ 12 + 13867849950707200 * w ^ 11 + 107403727137602560 * w ^ 10 + 601862441548287360 * w ^ 9 + 2516873224313145536 * w ^ 8 + 7979524393598425376 * w ^ 7 + 19273550703200442432 * w ^ 6 + 35292430685904574268 * w ^ 5 + 48223641046519240664 * w ^ 4 + 47673635019085132980 * w ^ 3 + 32228429802281782344 * w ^ 2 + 13332906745908156720 * w + 2546014144802738400

private def r2_odd_det_rhs_q1 (w : ℚ) : ℚ :=
  380240000000 * w ^ 15 + 16500848000000 * w ^ 14 + 332023288128000 * w ^ 13 + 4111791443782400 * w ^ 12 + 35064005790464000 * w ^ 11 + 218171056203320640 * w ^ 10 + 1023418428010615840 * w ^ 9 + 3686001076540581904 * w ^ 8 + 10277602417036541580 * w ^ 7 + 22185423920048120032 * w ^ 6 + 36771356499723659548 * w ^ 5 + 45953372513456916648 * w ^ 4 + 41910261453174405648 * w ^ 3 + 26330275723197250560 * w ^ 2 + 10187578343459462400 * w + 1829600379985392000

private def r2_odd_det_rhs_q0 (w : ℚ) : ℚ :=
  39200000000 * w ^ 16 + 1830640000000 * w ^ 15 + 39797658880000 * w ^ 14 + 535071307008000 * w ^ 13 + 4982574482323200 * w ^ 12 + 34089378883100800 * w ^ 11 + 177312143114368640 * w ^ 10 + 715366511118575680 * w ^ 9 + 2262729987821704520 * w ^ 8 + 5630178710946178620 * w ^ 7 + 10983940685226075840 * w ^ 6 + 16624120501674193340 * w ^ 5 + 19134023751325417760 * w ^ 4 + 16188939801010387600 * w ^ 3 + 9494473640206716000 * w ^ 2 + 3448002249387360000 * w + 584017363515600000

private def r2_odd_det_rhs (q w : ℚ) : ℚ :=
  (q ^ 11 * r2_odd_det_rhs_q11 w + q ^ 10 * r2_odd_det_rhs_q10 w + q ^ 9 * r2_odd_det_rhs_q9 w + q ^ 8 * r2_odd_det_rhs_q8 w + q ^ 7 * r2_odd_det_rhs_q7 w + q ^ 6 * r2_odd_det_rhs_q6 w + q ^ 5 * r2_odd_det_rhs_q5 w + q ^ 4 * r2_odd_det_rhs_q4 w + q ^ 3 * r2_odd_det_rhs_q3 w + q ^ 2 * r2_odd_det_rhs_q2 w + q * r2_odd_det_rhs_q1 w + r2_odd_det_rhs_q0 w) / 22325625

private lemma r2_odd_det_rhs_nonneg (q w : ℚ) (hq : 0 ≤ q) (hw : 0 ≤ w) : 0 ≤ r2_odd_det_rhs q w := by
  dsimp only [r2_odd_det_rhs, r2_odd_det_rhs_q11, r2_odd_det_rhs_q10, r2_odd_det_rhs_q9, r2_odd_det_rhs_q8, r2_odd_det_rhs_q7, r2_odd_det_rhs_q6, r2_odd_det_rhs_q5, r2_odd_det_rhs_q4, r2_odd_det_rhs_q3, r2_odd_det_rhs_q2, r2_odd_det_rhs_q1, r2_odd_det_rhs_q0]; positivity

private lemma r2_int_even_d1 (q w : ℚ) :
    let K := 2 * q + 2 * w + 6; let P := q + 1; let D := q + 2 * w + 5
    let A := r2_x2 K P; let B := (D - 1) * r2_x1 K P; let E := D * (D - 1)
    B ^ 2 - A * E = ((7623 * q ^ 6 + 72072 * q ^ 5 * w + 180129 * q ^ 5 + 276612 * q ^ 4 * w ^ 2 + 1378824 * q ^ 4 * w + 1714590 * q ^ 4 + 548520 * q ^ 3 * w ^ 3 + 4086312 * q ^ 3 * w ^ 2 + 10146366 * q ^ 3 * w + 8384961 * q ^ 3 + 588700 * q ^ 2 * w ^ 4 + 5819940 * q ^ 2 * w ^ 3 + 21628341 * q ^ 2 * w ^ 2 + 35760971 * q ^ 2 * w + 22163187 * q ^ 2 + 322000 * q * w ^ 5 + 3956260 * q * w ^ 4 + 19549600 * q * w ^ 3 + 48492291 * q * w ^ 2 + 60279717 * q * w + 29990910 * q + 70000 * w ^ 6 + 1026200 * w ^ 5 + 6323660 * w ^ 4 + 20911730 * w ^ 3 + 39072250 * w ^ 2 + 39049360 * w + 16283400) / 3150) := by
  dsimp only [r2_x1, r2_x2]; ring

private lemma r2_int_even_d2 (q w : ℚ) (hne1 : q + 2 ≠ 0) (hne2 : q + 3 ≠ 0)
    (hRden_ne : (w + 3) * (2 * (w + 3) - 5) ≠ 0) :
    let K := 2 * q + 2 * w + 6; let P := q + 1; let T := w + 3
    let R := 1 + 3 / (T * (2 * T - 5))
    let A := r2_x2 K P
    let A1 := 2 * (K - 2 * P) * (K - 2 * P - 1) / (3 * (P + 1)) * r2_x1 K (P + 1)
    let A2 := 4 * (K - 2 * P) * (K - 2 * P - 1) * (K - 2 * P - 2) * (K - 2 * P - 3) / (9 * (P + 1) * (P + 2))
    (q + 2) ^ 2 * (q + 3) * (T * (2 * T - 5)) * (A1 ^ 2 - R * A * A2) = r2_even_d2_rhs q w := by
  intro K P T R A A1 A2
  have hA1 : 3 * (q + 2) * A1 = 2 * ((2 * q + 2 * w + 6) - 2 * (q + 1)) * ((2 * q + 2 * w + 6) - 2 * (q + 1) - 1) * r2_x1 (2 * q + 2 * w + 6) ((q + 1) + 1) := by
    dsimp only [A1, K, P]
    rw [show (q + 1) + 1 = q + 2 by ring, ← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hne1)]
  have hA2 : 9 * (q + 2) * (q + 3) * A2 = 4 * ((2 * q + 2 * w + 6) - 2 * (q + 1)) * ((2 * q + 2 * w + 6) - 2 * (q + 1) - 1) * ((2 * q + 2 * w + 6) - 2 * (q + 1) - 2) * ((2 * q + 2 * w + 6) - 2 * (q + 1) - 3) := by
    dsimp only [A2, K, P]
    rw [show (q + 1) + 1 = q + 2 by ring, show (q + 1) + 2 = q + 3 by ring, mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) hne1) hne2)]
  have hR : ((w + 3) * (2 * (w + 3) - 5)) * R = ((w + 3) * (2 * (w + 3) - 5)) + 3 := by
    dsimp only [R, T]; rw [mul_add, mul_one, mul_div_cancel₀ _ hRden_ne]
  have hclear : 9 * (q + 2) ^ 2 * (q + 3) * ((w + 3) * (2 * (w + 3) - 5)) * (A1 ^ 2 - R * A * A2) =
      (q + 3) * ((w + 3) * (2 * (w + 3) - 5)) * (3 * (q + 2) * A1) ^ 2 -
      (q + 2) * (((w + 3) * (2 * (w + 3) - 5)) * R) * A * (9 * (q + 2) * (q + 3) * A2) := by ring
  have h9 : 9 * (q + 2) ^ 2 * (q + 3) * ((w + 3) * (2 * (w + 3) - 5)) * (A1 ^ 2 - R * A * A2) =
      9 * r2_even_d2_rhs q w := by
    rw [hclear, hA1, hA2, hR]; dsimp only [A, K, P, T, r2_x1, r2_x2, r2_even_d2_rhs, r2_even_d2_rhs_q5, r2_even_d2_rhs_q4, r2_even_d2_rhs_q3, r2_even_d2_rhs_q2, r2_even_d2_rhs_q1, r2_even_d2_rhs_q0]; ring
  linarith

private lemma r2_int_even_det (q w : ℚ) (hne1 : q + 2 ≠ 0) (hne2 : q + 3 ≠ 0)
    (hRden_ne : (w + 3) * (2 * (w + 3) - 5) ≠ 0) :
    let K := 2 * q + 2 * w + 6; let P := q + 1; let D := q + 2 * w + 5; let T := w + 3
    let R := 1 + 3 / (T * (2 * T - 5))
    let A := r2_x2 K P; let B := (D - 1) * r2_x1 K P; let E := D * (D - 1)
    let f1 := 2 * (K - 2 * P) * (K - 2 * P - 1) / (3 * (P + 1))
    let A1 := f1 * r2_x1 K (P + 1); let B1 := f1 * (D - 1)
    let A2 := 4 * (K - 2 * P) * (K - 2 * P - 1) * (K - 2 * P - 2) * (K - 2 * P - 3) / (9 * (P + 1) * (P + 2))
    (q + 2) ^ 2 * (q + 3) * (T * (2 * T - 5)) * ((B ^ 2 - A * E) * (A1 ^ 2 - R * A * A2) - (A1 * B - A * B1) ^ 2) = r2_even_det_rhs q w := by
  intro K P D T R A B E f1 A1 B1 A2
  have hf1 : 3 * (q + 2) * f1 = 2 * ((2 * q + 2 * w + 6) - 2 * (q + 1)) * ((2 * q + 2 * w + 6) - 2 * (q + 1) - 1) := by
    dsimp only [f1, K, P]; rw [show (q + 1) + 1 = q + 2 by ring, mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hne1)]
  have hA2 : 9 * (q + 2) * (q + 3) * A2 = 4 * ((2 * q + 2 * w + 6) - 2 * (q + 1)) * ((2 * q + 2 * w + 6) - 2 * (q + 1) - 1) * ((2 * q + 2 * w + 6) - 2 * (q + 1) - 2) * ((2 * q + 2 * w + 6) - 2 * (q + 1) - 3) := by
    dsimp only [A2, K, P]
    rw [show (q + 1) + 1 = q + 2 by ring, show (q + 1) + 2 = q + 3 by ring, mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) hne1) hne2)]
  have hR : ((w + 3) * (2 * (w + 3) - 5)) * R = ((w + 3) * (2 * (w + 3) - 5)) + 3 := by
    dsimp only [R, T]; rw [mul_add, mul_one, mul_div_cancel₀ _ hRden_ne]
  have hclear : 9 * (q + 2) ^ 2 * (q + 3) * ((w + 3) * (2 * (w + 3) - 5)) * ((B ^ 2 - A * E) * (A1 ^ 2 - R * A * A2) - (A1 * B - A * B1) ^ 2) =
      (q + 3) * ((w + 3) * (2 * (w + 3) - 5)) * ((B ^ 2 - A * E) * ((3 * (q + 2) * f1) * r2_x1 K (P + 1)) ^ 2 -
        ((3 * (q + 2) * f1) * r2_x1 K (P + 1) * B - A * ((3 * (q + 2) * f1) * (D - 1))) ^ 2) -
      (q + 2) * ((w + 3) * (2 * (w + 3) - 5) * R) * A * (B ^ 2 - A * E) * (9 * (q + 2) * (q + 3) * A2) := by
    dsimp only [A1, B1]; ring
  have h9 : 9 * (q + 2) ^ 2 * (q + 3) * ((w + 3) * (2 * (w + 3) - 5)) * ((B ^ 2 - A * E) * (A1 ^ 2 - R * A * A2) - (A1 * B - A * B1) ^ 2) =
      9 * r2_even_det_rhs q w := by
    rw [hclear, hf1, hA2, hR]; dsimp only [A, B, E, K, P, D, T, r2_x1, r2_x2, r2_even_det_rhs, r2_even_det_rhs_q11, r2_even_det_rhs_q10, r2_even_det_rhs_q9, r2_even_det_rhs_q8, r2_even_det_rhs_q7, r2_even_det_rhs_q6, r2_even_det_rhs_q5, r2_even_det_rhs_q4, r2_even_det_rhs_q3, r2_even_det_rhs_q2, r2_even_det_rhs_q1, r2_even_det_rhs_q0]; ring
  linarith

private lemma r2_int_odd_d1 (q w : ℚ) :
    let K := 2 * q + 2 * w + 7; let P := q + 1; let D := q + 2 * w + 6
    let A := r2_x2 K P; let B := (D - 1) * r2_x1 K P; let E := D * (D - 1)
    B ^ 2 - A * E = ((7623 * q ^ 6 + 72072 * q ^ 5 * w + 216165 * q ^ 5 + 276612 * q ^ 4 * w ^ 2 + 1655436 * q ^ 4 * w + 2473155 * q ^ 4 + 548520 * q ^ 3 * w ^ 3 + 4909092 * q ^ 3 * w ^ 2 + 14644068 * q ^ 3 * w + 14548287 * q ^ 3 + 588700 * q ^ 2 * w ^ 4 + 6997340 * q ^ 2 * w ^ 3 + 31241301 * q ^ 2 * w ^ 2 + 62048617 * q ^ 2 * w + 46215044 * q ^ 2 + 322000 * q * w ^ 5 + 4761260 * q * w ^ 4 + 28267120 * q * w ^ 3 + 84153581 * q * w ^ 2 + 125512963 * q * w + 74954870 * q + 70000 * w ^ 6 + 1236200 * w ^ 5 + 9151660 * w ^ 4 + 36299550 * w ^ 3 + 81273710 * w ^ 2 + 97301050 * w + 48618500) / 3150) := by
  dsimp only [r2_x1, r2_x2]; ring

private lemma r2_int_odd_d2 (q w : ℚ) (hne1 : q + 2 ≠ 0) (hne2 : q + 3 ≠ 0)
    (hRden_ne : (w + 4) * (2 * (w + 4) - 5) ≠ 0) :
    let K := 2 * q + 2 * w + 7; let P := q + 1; let T := w + 4
    let R := 1 + 3 / (T * (2 * T - 5))
    let A := r2_x2 K P
    let A1 := 2 * (K - 2 * P) * (K - 2 * P - 1) / (3 * (P + 1)) * r2_x1 K (P + 1)
    let A2 := 4 * (K - 2 * P) * (K - 2 * P - 1) * (K - 2 * P - 2) * (K - 2 * P - 3) / (9 * (P + 1) * (P + 2))
    (q + 2) ^ 2 * (q + 3) * (T * (2 * T - 5)) * (A1 ^ 2 - R * A * A2) = r2_odd_d2_rhs q w := by
  intro K P T R A A1 A2
  have hA1 : 3 * (q + 2) * A1 = 2 * ((2 * q + 2 * w + 7) - 2 * (q + 1)) * ((2 * q + 2 * w + 7) - 2 * (q + 1) - 1) * r2_x1 (2 * q + 2 * w + 7) ((q + 1) + 1) := by
    dsimp only [A1, K, P]
    rw [show (q + 1) + 1 = q + 2 by ring, ← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hne1)]
  have hA2 : 9 * (q + 2) * (q + 3) * A2 = 4 * ((2 * q + 2 * w + 7) - 2 * (q + 1)) * ((2 * q + 2 * w + 7) - 2 * (q + 1) - 1) * ((2 * q + 2 * w + 7) - 2 * (q + 1) - 2) * ((2 * q + 2 * w + 7) - 2 * (q + 1) - 3) := by
    dsimp only [A2, K, P]
    rw [show (q + 1) + 1 = q + 2 by ring, show (q + 1) + 2 = q + 3 by ring, mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) hne1) hne2)]
  have hR : ((w + 4) * (2 * (w + 4) - 5)) * R = ((w + 4) * (2 * (w + 4) - 5)) + 3 := by
    dsimp only [R, T]; rw [mul_add, mul_one, mul_div_cancel₀ _ hRden_ne]
  have hclear : 9 * (q + 2) ^ 2 * (q + 3) * ((w + 4) * (2 * (w + 4) - 5)) * (A1 ^ 2 - R * A * A2) =
      (q + 3) * ((w + 4) * (2 * (w + 4) - 5)) * (3 * (q + 2) * A1) ^ 2 -
      (q + 2) * (((w + 4) * (2 * (w + 4) - 5)) * R) * A * (9 * (q + 2) * (q + 3) * A2) := by ring
  have h9 : 9 * (q + 2) ^ 2 * (q + 3) * ((w + 4) * (2 * (w + 4) - 5)) * (A1 ^ 2 - R * A * A2) =
      9 * r2_odd_d2_rhs q w := by
    rw [hclear, hA1, hA2, hR]; dsimp only [A, K, P, T, r2_x1, r2_x2, r2_odd_d2_rhs, r2_odd_d2_rhs_q5, r2_odd_d2_rhs_q4, r2_odd_d2_rhs_q3, r2_odd_d2_rhs_q2, r2_odd_d2_rhs_q1, r2_odd_d2_rhs_q0]; ring
  linarith

private lemma r2_int_odd_det (q w : ℚ) (hne1 : q + 2 ≠ 0) (hne2 : q + 3 ≠ 0)
    (hRden_ne : (w + 4) * (2 * (w + 4) - 5) ≠ 0) :
    let K := 2 * q + 2 * w + 7; let P := q + 1; let D := q + 2 * w + 6; let T := w + 4
    let R := 1 + 3 / (T * (2 * T - 5))
    let A := r2_x2 K P; let B := (D - 1) * r2_x1 K P; let E := D * (D - 1)
    let f1 := 2 * (K - 2 * P) * (K - 2 * P - 1) / (3 * (P + 1))
    let A1 := f1 * r2_x1 K (P + 1); let B1 := f1 * (D - 1)
    let A2 := 4 * (K - 2 * P) * (K - 2 * P - 1) * (K - 2 * P - 2) * (K - 2 * P - 3) / (9 * (P + 1) * (P + 2))
    (q + 2) ^ 2 * (q + 3) * (T * (2 * T - 5)) * ((B ^ 2 - A * E) * (A1 ^ 2 - R * A * A2) - (A1 * B - A * B1) ^ 2) = r2_odd_det_rhs q w := by
  intro K P D T R A B E f1 A1 B1 A2
  have hf1 : 3 * (q + 2) * f1 = 2 * ((2 * q + 2 * w + 7) - 2 * (q + 1)) * ((2 * q + 2 * w + 7) - 2 * (q + 1) - 1) := by
    dsimp only [f1, K, P]; rw [show (q + 1) + 1 = q + 2 by ring, mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hne1)]
  have hA2 : 9 * (q + 2) * (q + 3) * A2 = 4 * ((2 * q + 2 * w + 7) - 2 * (q + 1)) * ((2 * q + 2 * w + 7) - 2 * (q + 1) - 1) * ((2 * q + 2 * w + 7) - 2 * (q + 1) - 2) * ((2 * q + 2 * w + 7) - 2 * (q + 1) - 3) := by
    dsimp only [A2, K, P]
    rw [show (q + 1) + 1 = q + 2 by ring, show (q + 1) + 2 = q + 3 by ring, mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) hne1) hne2)]
  have hR : ((w + 4) * (2 * (w + 4) - 5)) * R = ((w + 4) * (2 * (w + 4) - 5)) + 3 := by
    dsimp only [R, T]; rw [mul_add, mul_one, mul_div_cancel₀ _ hRden_ne]
  have hclear : 9 * (q + 2) ^ 2 * (q + 3) * ((w + 4) * (2 * (w + 4) - 5)) * ((B ^ 2 - A * E) * (A1 ^ 2 - R * A * A2) - (A1 * B - A * B1) ^ 2) =
      (q + 3) * ((w + 4) * (2 * (w + 4) - 5)) * ((B ^ 2 - A * E) * ((3 * (q + 2) * f1) * r2_x1 K (P + 1)) ^ 2 -
        ((3 * (q + 2) * f1) * r2_x1 K (P + 1) * B - A * ((3 * (q + 2) * f1) * (D - 1))) ^ 2) -
      (q + 2) * ((w + 4) * (2 * (w + 4) - 5) * R) * A * (B ^ 2 - A * E) * (9 * (q + 2) * (q + 3) * A2) := by
    dsimp only [A1, B1]; ring
  have h9 : 9 * (q + 2) ^ 2 * (q + 3) * ((w + 4) * (2 * (w + 4) - 5)) * ((B ^ 2 - A * E) * (A1 ^ 2 - R * A * A2) - (A1 * B - A * B1) ^ 2) =
      9 * r2_odd_det_rhs q w := by
    rw [hclear, hf1, hA2, hR]; dsimp only [A, B, E, K, P, D, T, r2_x1, r2_x2, r2_odd_det_rhs, r2_odd_det_rhs_q11, r2_odd_det_rhs_q10, r2_odd_det_rhs_q9, r2_odd_det_rhs_q8, r2_odd_det_rhs_q7, r2_odd_det_rhs_q6, r2_odd_det_rhs_q5, r2_odd_det_rhs_q4, r2_odd_det_rhs_q3, r2_odd_det_rhs_q2, r2_odd_det_rhs_q1, r2_odd_det_rhs_q0]; ring
  linarith

private lemma r2_hb1_even_d1 (q : ℚ) :
    let K := 2 * q + 4; let P := q + 1; let D := q + 3
    ((D - 1) * r2_x1 K P) ^ 2 - r2_x2 K P * (D * (D - 1)) =
      (7623 * q ^ 6 + 108057 * q ^ 5 + 612378 * q ^ 4 + 1776387 * q ^ 3 + 2799317 * q ^ 2 + 2288144 * q + 762020) / 3150 := by
  dsimp only [r2_x1, r2_x2]; ring

private lemma r2_hb1_even_det (q : ℚ) (hne : q + 2 ≠ 0) :
    let K := 2 * q + 4; let P := q + 1; let D := q + 3
    let f1 := 2 * (K - 2 * P) * (K - 2 * P - 1) / (3 * (P + 1))
    let A := r2_x2 K P; let B := (D - 1) * r2_x1 K P; let E := D * (D - 1)
    let A1 := f1 * r2_x1 K (P + 1); let B1 := f1 * (D - 1)
    (q + 2) ^ 2 * (2 * A1 * B * B1 - A1 ^ 2 * E - A * B1 ^ 2) =
      (20328 * q ^ 6 + 267824 * q ^ 5 + 1402816 * q ^ 4 + 3726728 * q ^ 3 + 5219632 * q ^ 2 + 3524960 * q + 809536) / 4725 := by
  intro K P D f1 A B E A1 B1
  have hf1 : 3 * (q + 2) * f1 = 2 * (K - 2 * P) * (K - 2 * P - 1) := by dsimp only [f1, K, P]; rw [show (q + 1) + 1 = q + 2 by ring, mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hne)]
  have hc : 9 * (q + 2) ^ 2 * (2 * A1 * B * B1 - A1 ^ 2 * E - A * B1 ^ 2) =
      2 * ((3 * (q + 2) * f1) * r2_x1 K (P + 1)) * B * ((3 * (q + 2) * f1) * (D - 1)) -
      ((3 * (q + 2) * f1) * r2_x1 K (P + 1)) ^ 2 * E - A * ((3 * (q + 2) * f1) * (D - 1)) ^ 2 := by dsimp only [A1, B1]; ring
  have h9 : 9 * (q + 2) ^ 2 * (2 * A1 * B * B1 - A1 ^ 2 * E - A * B1 ^ 2) =
      9 * ((20328 * q ^ 6 + 267824 * q ^ 5 + 1402816 * q ^ 4 + 3726728 * q ^ 3 + 5219632 * q ^ 2 + 3524960 * q + 809536) / 4725) := by
    rw [hc, hf1]; dsimp only [A, B, E, K, P, D, r2_x1, r2_x2]; ring
  linarith

private lemma r2_hb1_odd_d1 (q : ℚ) :
    let K := 2 * q + 5; let P := q + 1; let D := q + 4
    ((D - 1) * r2_x1 K P) ^ 2 - r2_x2 K P * (D * (D - 1)) =
      (2541 * q ^ 6 + 48031 * q ^ 5 + 364777 * q ^ 4 + 1421597 * q ^ 3 + 2999696 * q ^ 2 + 3255876 * q + 1425690) / 1050 := by
  dsimp only [r2_x1, r2_x2]; ring

private lemma r2_hb1_odd_det (q : ℚ) (hne : q + 2 ≠ 0) :
    let K := 2 * q + 5; let P := q + 1; let D := q + 4
    let f1 := 2 * (K - 2 * P) * (K - 2 * P - 1) / (3 * (P + 1))
    let A := r2_x2 K P; let B := (D - 1) * r2_x1 K P; let E := D * (D - 1)
    let A1 := f1 * r2_x1 K (P + 1); let B1 := f1 * (D - 1)
    (q + 2) ^ 2 * (2 * A1 * B * B1 - A1 ^ 2 * E - A * B1 ^ 2) =
      (20328 * q ^ 6 + 363920 * q ^ 5 + 2612256 * q ^ 4 + 9596752 * q ^ 3 + 18928536 * q ^ 2 + 18811680 * q + 7211232) / 525 := by
  intro K P D f1 A B E A1 B1
  have hf1 : 3 * (q + 2) * f1 = 2 * (K - 2 * P) * (K - 2 * P - 1) := by dsimp only [f1, K, P]; rw [show (q + 1) + 1 = q + 2 by ring, mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hne)]
  have hc : 9 * (q + 2) ^ 2 * (2 * A1 * B * B1 - A1 ^ 2 * E - A * B1 ^ 2) =
      2 * ((3 * (q + 2) * f1) * r2_x1 K (P + 1)) * B * ((3 * (q + 2) * f1) * (D - 1)) -
      ((3 * (q + 2) * f1) * r2_x1 K (P + 1)) ^ 2 * E - A * ((3 * (q + 2) * f1) * (D - 1)) ^ 2 := by dsimp only [A1, B1]; ring
  have h9 : 9 * (q + 2) ^ 2 * (2 * A1 * B * B1 - A1 ^ 2 * E - A * B1 ^ 2) =
      9 * ((20328 * q ^ 6 + 363920 * q ^ 5 + 2612256 * q ^ 4 + 9596752 * q ^ 3 + 18928536 * q ^ 2 + 18811680 * q + 7211232) / 525) := by
    rw [hc, hf1]; dsimp only [A, B, E, K, P, D, r2_x1, r2_x2]; ring
  linarith

private lemma r2_htop_even_d1 (q : ℚ) :
    (((q + 2) - 1) * r2_x1 (2 * q + 4) (q + 2)) ^ 2 - r2_x2 (2 * q + 4) (q + 2) * ((q + 2) * ((q + 2) - 1)) =
      (2541 * q ^ 6 + 27241 * q ^ 5 + 119220 * q ^ 4 + 271729 * q ^ 3 + 338925 * q ^ 2 + 218584 * q + 56868) / 1050 := by
  dsimp only [r2_x1, r2_x2]; ring

private lemma r2_htop_odd_d1 (q : ℚ) :
    (((q + 3) - 1) * r2_x1 (2 * q + 5) (q + 2)) ^ 2 - r2_x2 (2 * q + 5) (q + 2) * ((q + 3) * ((q + 3) - 1)) =
      (2541 * q ^ 6 + 39253 * q ^ 5 + 247727 * q ^ 4 + 818651 * q ^ 3 + 1498504 * q ^ 2 + 1445100 * q + 575232) / 1050 := by
  dsimp only [r2_x1, r2_x2]; ring

private lemma r2_int_even_close (q w rf Lp : ℚ) (hq_nn : 0 ≤ q) (hw_nn : 0 ≤ w)
    (hne1 : q + 2 ≠ 0) (hne2 : q + 3 ≠ 0) :
    let K := 2 * q + 2 * w + 6; let P := q + 1; let D := q + 2 * w + 5; let T := w + 3
    let R := 1 + 3 / (T * (2 * T - 5))
    let A := rf * Lp * r2_x2 K P; let B := rf * Lp * ((D - 1) * r2_x1 K P); let E := rf * Lp * (D * (D - 1))
    let f1 := 2 * (K - 2 * P) * (K - 2 * P - 1) / (3 * (P + 1))
    let A1 := rf * Lp * (f1 * r2_x1 K (P + 1)); let B1 := rf * Lp * (f1 * (D - 1))
    let A2 := rf * Lp * (4 * (K - 2 * P) * (K - 2 * P - 1) * (K - 2 * P - 2) * (K - 2 * P - 3) / (9 * (P + 1) * (P + 2)))
    0 ≤ B ^ 2 - A * E ∧ 0 ≤ A1 ^ 2 - R * A * A2 ∧
      (A1 * B - A * B1) ^ 2 ≤ (B ^ 2 - A * E) * (A1 ^ 2 - R * A * A2) := by
  intro K P D T R A B E f1 A1 B1 A2
  have hRden_pos : 0 < (w + 3) * (2 * (w + 3) - 5) := mul_pos (by linarith) (by linarith)
  have hRden_ne : (w + 3) * (2 * (w + 3) - 5) ≠ 0 := hRden_pos.ne'
  have hden_ne : (q + 2) ^ 2 * (q + 3) * ((w + 3) * (2 * (w + 3) - 5)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hne1) hne2) hRden_ne
  have h1 := r2_int_even_d1 q w; dsimp only at h1
  have h2 := r2_int_even_d2 q w hne1 hne2 hRden_ne; dsimp only at h2
  have h3 := r2_int_even_det q w hne1 hne2 hRden_ne; dsimp only at h3
  have hd1 : B ^ 2 - A * E = (rf * Lp) ^ 2 * (((D - 1) * r2_x1 K P) ^ 2 - r2_x2 K P * (D * (D - 1))) := by
    dsimp only [A, B, E]; ring
  have hd2 : A1 ^ 2 - R * A * A2 = ((rf * Lp) ^ 2 / ((q + 2) ^ 2 * (q + 3) * ((w + 3) * (2 * (w + 3) - 5)))) * r2_even_d2_rhs q w := by
    rw [← h2]
    conv_rhs => rw [← mul_assoc, div_mul_cancel₀ _ hden_ne]
    dsimp only [A, A1, A2, R, T, K, P, f1]; ring
  have hdet : (B ^ 2 - A * E) * (A1 ^ 2 - R * A * A2) - (A1 * B - A * B1) ^ 2 =
      ((rf * Lp) ^ 4 / ((q + 2) ^ 2 * (q + 3) * ((w + 3) * (2 * (w + 3) - 5)))) * r2_even_det_rhs q w := by
    rw [← h3]
    conv_rhs => rw [← mul_assoc, div_mul_cancel₀ _ hden_ne]
    dsimp only [A, B, E, A1, B1, A2, R, T, D, K, P, f1]; ring
  have h2n := r2_even_d2_rhs_nonneg q w hq_nn hw_nn
  have hdn := r2_even_det_rhs_nonneg q w hq_nn hw_nn
  have h1n : 0 ≤ (((D - 1) * r2_x1 K P) ^ 2 - r2_x2 K P * (D * (D - 1))) := by
    dsimp only [K, P, D]; rw [h1]; positivity
  refine ⟨by rw [hd1]; positivity, by rw [hd2]; positivity, by linarith [show 0 ≤ (B ^ 2 - A * E) * (A1 ^ 2 - R * A * A2) - (A1 * B - A * B1) ^ 2 by rw [hdet]; positivity]⟩

private lemma r2_int_odd_close (q w rf Lp : ℚ) (hq_nn : 0 ≤ q) (hw_nn : 0 ≤ w)
    (hne1 : q + 2 ≠ 0) (hne2 : q + 3 ≠ 0) :
    let K := 2 * q + 2 * w + 7; let P := q + 1; let D := q + 2 * w + 6; let T := w + 4
    let R := 1 + 3 / (T * (2 * T - 5))
    let A := rf * Lp * r2_x2 K P; let B := rf * Lp * ((D - 1) * r2_x1 K P); let E := rf * Lp * (D * (D - 1))
    let f1 := 2 * (K - 2 * P) * (K - 2 * P - 1) / (3 * (P + 1))
    let A1 := rf * Lp * (f1 * r2_x1 K (P + 1)); let B1 := rf * Lp * (f1 * (D - 1))
    let A2 := rf * Lp * (4 * (K - 2 * P) * (K - 2 * P - 1) * (K - 2 * P - 2) * (K - 2 * P - 3) / (9 * (P + 1) * (P + 2)))
    0 ≤ B ^ 2 - A * E ∧ 0 ≤ A1 ^ 2 - R * A * A2 ∧
      (A1 * B - A * B1) ^ 2 ≤ (B ^ 2 - A * E) * (A1 ^ 2 - R * A * A2) := by
  intro K P D T R A B E f1 A1 B1 A2
  have hRden_pos : 0 < (w + 4) * (2 * (w + 4) - 5) := mul_pos (by linarith) (by linarith)
  have hRden_ne : (w + 4) * (2 * (w + 4) - 5) ≠ 0 := hRden_pos.ne'
  have hden_ne : (q + 2) ^ 2 * (q + 3) * ((w + 4) * (2 * (w + 4) - 5)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hne1) hne2) hRden_ne
  have h1 := r2_int_odd_d1 q w; dsimp only at h1
  have h2 := r2_int_odd_d2 q w hne1 hne2 hRden_ne; dsimp only at h2
  have h3 := r2_int_odd_det q w hne1 hne2 hRden_ne; dsimp only at h3
  have hd1 : B ^ 2 - A * E = (rf * Lp) ^ 2 * (((D - 1) * r2_x1 K P) ^ 2 - r2_x2 K P * (D * (D - 1))) := by
    dsimp only [A, B, E]; ring
  have hd2 : A1 ^ 2 - R * A * A2 = ((rf * Lp) ^ 2 / ((q + 2) ^ 2 * (q + 3) * ((w + 4) * (2 * (w + 4) - 5)))) * r2_odd_d2_rhs q w := by
    rw [← h2]
    conv_rhs => rw [← mul_assoc, div_mul_cancel₀ _ hden_ne]
    dsimp only [A, A1, A2, R, T, K, P, f1]; ring
  have hdet : (B ^ 2 - A * E) * (A1 ^ 2 - R * A * A2) - (A1 * B - A * B1) ^ 2 =
      ((rf * Lp) ^ 4 / ((q + 2) ^ 2 * (q + 3) * ((w + 4) * (2 * (w + 4) - 5)))) * r2_odd_det_rhs q w := by
    rw [← h3]
    conv_rhs => rw [← mul_assoc, div_mul_cancel₀ _ hden_ne]
    dsimp only [A, B, E, A1, B1, A2, R, T, D, K, P, f1]; ring
  have h2n := r2_odd_d2_rhs_nonneg q w hq_nn hw_nn
  have hdn := r2_odd_det_rhs_nonneg q w hq_nn hw_nn
  have h1n : 0 ≤ (((D - 1) * r2_x1 K P) ^ 2 - r2_x2 K P * (D * (D - 1))) := by
    dsimp only [K, P, D]; rw [h1]; positivity
  refine ⟨by rw [hd1]; positivity, by rw [hd2]; positivity, by linarith [show 0 ≤ (B ^ 2 - A * E) * (A1 ^ 2 - R * A * A2) - (A1 * B - A * B1) ^ 2 by rw [hdet]; positivity]⟩

private lemma r2_L1_ratio (k p : ℕ) (hk : 4 ≤ k) (hpk1 : 2 * (p + 1) ≤ k) :
    let Lp := 1 / ((2 : ℚ) ^ (k - p) * (3 : ℚ) ^ p * (p.factorial : ℚ) * ((k - 2 * p).factorial : ℚ))
    1 / ((2 : ℚ) ^ (k - (p + 1)) * (3 : ℚ) ^ (p + 1) * ((p + 1).factorial : ℚ) * ((k - 2 * (p + 1)).factorial : ℚ)) =
    Lp * (2 * ((k : ℚ) - 2 * (p : ℚ)) * ((k : ℚ) - 2 * (p : ℚ) - 1) / (3 * ((p : ℚ) + 1))) := by
  intro Lp
  have hremq : ((k - 2 * p : ℕ) : ℚ) = (k : ℚ) - 2 * (p : ℚ) := by
    have : ((k - 2 * p : ℕ) : ℚ) = (k : ℚ) - ((2 * p : ℕ) : ℚ) := by exact_mod_cast Int.ofNat_sub (by omega : 2 * p ≤ k)
    rw [this]; push_cast; ring
  have hpow2 : (2 : ℚ) ^ (k - p) = 2 * (2 : ℚ) ^ (k - (p + 1)) := by
    have : k - p = (k - (p + 1)) + 1 := by omega
    rw [this, pow_succ]; ring
  have hpow3 : (3 : ℚ) ^ (p + 1) = 3 * (3 : ℚ) ^ p := by rw [pow_succ]; ring
  have hf1 : ((p + 1).factorial : ℚ) = ((p : ℚ) + 1) * (p.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; rfl
  have hf2 : ((k - 2 * p).factorial : ℚ) =
      ((k : ℚ) - 2 * (p : ℚ)) * ((k : ℚ) - 2 * (p : ℚ) - 1) * ((k - 2 * (p + 1)).factorial : ℚ) := by
    have he1 : k - 2 * p = (k - 2 * p - 1) + 1 := by omega
    have he2 : k - 2 * p - 1 = (k - 2 * (p + 1)) + 1 := by omega
    conv_lhs => rw [he1, Nat.factorial_succ, he2, Nat.factorial_succ]
    push_cast
    have hq1 : ((k - 2 * (p + 1) : ℕ) : ℚ) + 1 = (k : ℚ) - 2 * (p : ℚ) - 1 := by
      have : (k - 2 * (p + 1)) + 1 = k - 2 * p - 1 := by omega
      rw [show ((k - 2 * (p + 1) : ℕ) : ℚ) + 1 = ((k - 2 * p - 1 : ℕ) : ℚ) by exact_mod_cast this]
      have : ((k - 2 * p - 1 : ℕ) : ℚ) = ((k - 2 * p : ℕ) : ℚ) - 1 := by exact_mod_cast Int.ofNat_sub (by omega : 1 ≤ k - 2 * p)
      rw [this, hremq]
    have hq2 : ((k - 2 * p - 1 : ℕ) : ℚ) + 1 = (k : ℚ) - 2 * (p : ℚ) := by
      have : (k - 2 * p - 1) + 1 = k - 2 * p := by omega
      rw [show ((k - 2 * p - 1 : ℕ) : ℚ) + 1 = ((k - 2 * p : ℕ) : ℚ) by exact_mod_cast this, hremq]
    rw [hq1]; ring
  have hrem0 : (k : ℚ) - 2 * (p : ℚ) ≠ 0 := by rw [← hremq]; exact_mod_cast (by omega : k - 2 * p ≠ 0)
  have hrem1 : (k : ℚ) - 2 * (p : ℚ) - 1 ≠ 0 := by
    have : (k : ℚ) - 2 * (p : ℚ) - 1 = ((k - 2 * p - 1 : ℕ) : ℚ) := by
      rw [← hremq]; exact_mod_cast (Int.ofNat_sub (by omega : 1 ≤ k - 2 * p)).symm
    rw [this]; exact_mod_cast (by omega : k - 2 * p - 1 ≠ 0)
  have hne1 : (p : ℚ) + 1 ≠ 0 := by positivity
  dsimp only [Lp]; rw [hpow2, hpow3, hf1, hf2, one_div_mul_eq_div, div_div, div_eq_div_iff]
  · ring
  · repeat' (first | assumption | positivity | apply mul_ne_zero)
  · repeat' (first | assumption | positivity | apply mul_ne_zero)

private lemma r2_L2_ratio (k p : ℕ) (hk : 4 ≤ k) (hp2 : 2 * (p + 2) ≤ k) :
    let Lp := 1 / ((2 : ℚ) ^ (k - p) * (3 : ℚ) ^ p * (p.factorial : ℚ) * ((k - 2 * p).factorial : ℚ))
    1 / ((2 : ℚ) ^ (k - (p + 2)) * (3 : ℚ) ^ (p + 2) * ((p + 2).factorial : ℚ) * ((k - 2 * (p + 2)).factorial : ℚ)) =
    Lp * (4 * ((k : ℚ) - 2 * (p : ℚ)) * ((k : ℚ) - 2 * (p : ℚ) - 1) *
      ((k : ℚ) - 2 * (p : ℚ) - 2) * ((k : ℚ) - 2 * (p : ℚ) - 3) / (9 * ((p : ℚ) + 1) * ((p : ℚ) + 2))) := by
  intro Lp
  have hremq : ((k - 2 * p : ℕ) : ℚ) = (k : ℚ) - 2 * (p : ℚ) := by
    have : ((k - 2 * p : ℕ) : ℚ) = (k : ℚ) - ((2 * p : ℕ) : ℚ) := by exact_mod_cast Int.ofNat_sub (by omega : 2 * p ≤ k)
    rw [this]; push_cast; ring
  have hpow2 : (2 : ℚ) ^ (k - p) = 4 * (2 : ℚ) ^ (k - (p + 2)) := by
    have : k - p = (k - (p + 2)) + 2 := by omega
    rw [this, pow_add]; ring
  have hpow3 : (3 : ℚ) ^ (p + 2) = 9 * (3 : ℚ) ^ p := by rw [pow_add]; ring
  have hf1 : ((p + 2).factorial : ℚ) = ((p : ℚ) + 2) * ((p : ℚ) + 1) * (p.factorial : ℚ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hf2 : ((k - 2 * p).factorial : ℚ) =
      ((k : ℚ) - 2 * (p : ℚ)) * ((k : ℚ) - 2 * (p : ℚ) - 1) *
      ((k : ℚ) - 2 * (p : ℚ) - 2) * ((k : ℚ) - 2 * (p : ℚ) - 3) *
      ((k - 2 * (p + 2)).factorial : ℚ) := by
    have e1 : k - 2 * p = (k - 2 * p - 1) + 1 := by omega
    have e2 : k - 2 * p - 1 = (k - 2 * p - 2) + 1 := by omega
    have e3 : k - 2 * p - 2 = (k - 2 * p - 3) + 1 := by omega
    have e4 : k - 2 * p - 3 = (k - 2 * (p + 2)) + 1 := by omega
    conv_lhs => rw [e1, Nat.factorial_succ, e2, Nat.factorial_succ, e3, Nat.factorial_succ, e4, Nat.factorial_succ]
    push_cast
    have hq : ∀ j : ℕ, j ≤ 3 → ((k - 2 * p - j : ℕ) : ℚ) = (k : ℚ) - 2 * (p : ℚ) - (j : ℚ) := fun j hj => by
      have h1 : ((k - 2 * p - j : ℕ) : ℚ) = ((k - 2 * p : ℕ) : ℚ) - (j : ℚ) := by
        exact_mod_cast Int.ofNat_sub (by omega : j ≤ k - 2 * p)
      rw [h1, hremq]
    have hq4 : ((k - 2 * (p + 2) : ℕ) : ℚ) + 1 = (k : ℚ) - 2 * (p : ℚ) - 3 := by
      rw [show ((k - 2 * (p + 2) : ℕ) : ℚ) + 1 = ((k - 2 * p - 3 : ℕ) : ℚ) by exact_mod_cast (by omega : k - 2 * (p + 2) + 1 = k - 2 * p - 3), hq 3 le_rfl]
      norm_num
    rw [hq4]; ring
  have hne1 : (p : ℚ) + 1 ≠ 0 := by positivity
  have hne2 : (p : ℚ) + 2 ≠ 0 := by positivity
  have hrm : ∀ j : ℕ, j ≤ 3 → (k : ℚ) - 2 * (p : ℚ) - (j : ℚ) ≠ 0 := fun j hj => by
    have : (k : ℚ) - 2 * (p : ℚ) - (j : ℚ) = ((k - 2 * p - j : ℕ) : ℚ) := by
      rw [← hremq]; exact_mod_cast (Int.ofNat_sub (by omega : j ≤ k - 2 * p)).symm
    rw [this]; exact_mod_cast (by omega : k - 2 * p - j ≠ 0)
  have h0 : (k : ℚ) - 2 * (p : ℚ) ≠ 0 := by simpa using hrm 0 (by omega)
  have h1 : (k : ℚ) - 2 * (p : ℚ) - 1 ≠ 0 := by simpa using hrm 1 (by omega)
  have h2 : (k : ℚ) - 2 * (p : ℚ) - 2 ≠ 0 := by simpa using hrm 2 (by omega)
  have h3 : (k : ℚ) - 2 * (p : ℚ) - 3 ≠ 0 := by simpa using hrm 3 (by omega)
  dsimp only [Lp]; rw [hpow2, hpow3, hf1, hf2, one_div_mul_eq_div, div_div, div_eq_div_iff]
  · ring
  · repeat' (first | assumption | positivity | apply mul_ne_zero)
  · repeat' (first | assumption | positivity | apply mul_ne_zero)

private lemma r2_hb1_even_close (q rf Lp : ℚ) (hq_nn : 0 ≤ q) (hrf : 0 ≤ rf) (hLp : 0 ≤ Lp) (hne : q + 2 ≠ 0) :
    let K := 2 * q + 4; let P := q + 1; let D := q + 3
    let A := rf * Lp * r2_x2 K P; let B := rf * Lp * ((D - 1) * r2_x1 K P); let E := rf * Lp * (D * (D - 1))
    let f1 := 2 * (K - 2 * P) * (K - 2 * P - 1) / (3 * (P + 1))
    let A1 := rf * Lp * (f1 * r2_x1 K (P + 1)); let B1 := rf * Lp * (f1 * (D - 1))
    0 ≤ B ^ 2 - A * E ∧ 0 ≤ 2 * A1 * B * B1 - A1 ^ 2 * E - A * B1 ^ 2 := by
  intro K P D A B E f1 A1 B1
  have h1 := r2_hb1_even_d1 q; dsimp only at h1
  have h2 := r2_hb1_even_det q hne; dsimp only at h2
  constructor
  · have hfac : B ^ 2 - A * E = (rf * Lp) ^ 2 * (((D - 1) * r2_x1 K P) ^ 2 - r2_x2 K P * (D * (D - 1))) := by
      dsimp only [A, B, E]; ring
    rw [hfac]; dsimp only [K, P, D]; rw [h1]; positivity
  · have hrew : 2 * A1 * B * B1 - A1 ^ 2 * E - A * B1 ^ 2 = ((rf * Lp) ^ 3 / (q + 2) ^ 2) *
        ((q + 2) ^ 2 * (2 * (f1 * r2_x1 K (P + 1)) * ((D - 1) * r2_x1 K P) * (f1 * (D - 1)) -
          (f1 * r2_x1 K (P + 1)) ^ 2 * (D * (D - 1)) - r2_x2 K P * (f1 * (D - 1)) ^ 2)) := by
      conv_rhs => rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hne)]
      dsimp only [A, B, E, A1, B1]; ring
    rw [hrew]; dsimp only [K, P, D, f1]; rw [h2]; positivity

private lemma r2_hb1_odd_close (q rf Lp : ℚ) (hq_nn : 0 ≤ q) (hrf : 0 ≤ rf) (hLp : 0 ≤ Lp) (hne : q + 2 ≠ 0) :
    let K := 2 * q + 5; let P := q + 1; let D := q + 4
    let A := rf * Lp * r2_x2 K P; let B := rf * Lp * ((D - 1) * r2_x1 K P); let E := rf * Lp * (D * (D - 1))
    let f1 := 2 * (K - 2 * P) * (K - 2 * P - 1) / (3 * (P + 1))
    let A1 := rf * Lp * (f1 * r2_x1 K (P + 1)); let B1 := rf * Lp * (f1 * (D - 1))
    0 ≤ B ^ 2 - A * E ∧ 0 ≤ 2 * A1 * B * B1 - A1 ^ 2 * E - A * B1 ^ 2 := by
  intro K P D A B E f1 A1 B1
  have h1 := r2_hb1_odd_d1 q; dsimp only at h1
  have h2 := r2_hb1_odd_det q hne; dsimp only at h2
  constructor
  · have hfac : B ^ 2 - A * E = (rf * Lp) ^ 2 * (((D - 1) * r2_x1 K P) ^ 2 - r2_x2 K P * (D * (D - 1))) := by
      dsimp only [A, B, E]; ring
    rw [hfac]; dsimp only [K, P, D]; rw [h1]; positivity
  · have hrew : 2 * A1 * B * B1 - A1 ^ 2 * E - A * B1 ^ 2 = ((rf * Lp) ^ 3 / (q + 2) ^ 2) *
        ((q + 2) ^ 2 * (2 * (f1 * r2_x1 K (P + 1)) * ((D - 1) * r2_x1 K P) * (f1 * (D - 1)) -
          (f1 * r2_x1 K (P + 1)) ^ 2 * (D * (D - 1)) - r2_x2 K P * (f1 * (D - 1)) ^ 2)) := by
      conv_rhs => rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hne)]
      dsimp only [A, B, E, A1, B1]; ring
    rw [hrew]; dsimp only [K, P, D, f1]; rw [h2]; positivity

private lemma r_kmpm2_close (k p r : ℕ) (hk : 4 ≤ k) (hp1 : 1 ≤ p) (hpk : p ≤ k / 2)
    (hr : r + p + 2 = k) :
    let M := fun q s : ℕ => if q ≤ k / 2 then (s.factorial : ℚ) * (Gp q k).coeff s else 0
    let t := ((k + 1 - k / 2 - p : ℕ) : ℚ)
    let R := if p + 2 ≤ k / 2 then 1 + 3 / (t * (2 * t - 5)) else 0
    let d1 := M p (r + 1) ^ 2 - M p r * M p (r + 2)
    let d2 := M (p + 1) r ^ 2 - R * M p r * M (p + 2) r
    let off := M (p + 1) r * M p (r + 1) - M p r * M (p + 1) (r + 1)
    0 ≤ d1 ∧ 0 ≤ d2 ∧ off ^ 2 ≤ d1 * d2 := by
  intro M t R d1 d2 off
  set d := k - p
  have hd2 : 2 ≤ d := by omega
  have hr_eq : r = d - 2 := by omega
  have hL_pos : ∀ q : ℕ, 0 < 1 / ((2 : ℚ) ^ (k - q) * (3 : ℚ) ^ q * (q.factorial : ℚ) * ((k - 2 * q).factorial : ℚ)) :=
    fun _ => by positivity
  set Lp : ℚ := 1 / ((2 : ℚ) ^ (k - p) * (3 : ℚ) ^ p * (p.factorial : ℚ) * ((k - 2 * p).factorial : ℚ))
  set rf : ℚ := (r.factorial : ℚ)
  have hrf_pos : 0 < rf := by positivity
  have hLpp : 0 < Lp := hL_pos p
  have hsc_pos : 0 < (rf * Lp) ^ 2 := by positivity
  -- Helper formulas for x1, x2
  let x1 : ℚ → ℚ → ℚ := fun K P =>
    (25 * K ^ 2 - 10 * K * P - 25 * K - 14 * P ^ 2 + 74 * P) / 30
  let x2 : ℚ → ℚ → ℚ := fun K P =>
    (4375 * K ^ 4 - 3500 * K ^ 3 * P - 13650 * K ^ 3 -
      4200 * K ^ 2 * P ^ 2 + 30660 * K ^ 2 * P + 10325 * K ^ 2 +
      1960 * K * P ^ 3 - 4620 * K * P ^ 2 - 37940 * K * P - 1050 * K +
      1372 * P ^ 4 - 12312 * P ^ 3 + 15572 * P ^ 2 - 1272 * P) / 12600
  have ht0 := Gp_top3_exact (p := p) (k := k) (by omega)
  have hA_eq : M p r = rf * Lp * x2 (k : ℚ) (p : ℚ) := by
    dsimp only [M, x2]; rw [if_pos hpk, hr_eq, ht0.2.2 hd2]; dsimp only [rf, Lp, d]
    rw [hr_eq]; field_simp; ring
  have hB_eq : M p (r + 1) = rf * Lp * (((d : ℚ) - 1) * x1 (k : ℚ) (p : ℚ)) := by
    dsimp only [M]; rw [if_pos hpk, show r + 1 = d - 1 by omega, ht0.2.1 (by omega)]
    have hf : ((d - 1).factorial : ℚ) = ((d : ℚ) - 1) * rf := by
      have h1 : d - 1 = r + 1 := by omega
      rw [h1, Nat.factorial_succ]; push_cast
      have : ((r : ℚ) + 1) = (d : ℚ) - 1 := by
        exact_mod_cast (show (r + 1 : ℤ) = (d : ℤ) - 1 by omega)
      rw [this]
    rw [hf]; ring
  have hE_eq : M p (r + 2) = rf * Lp * ((d : ℚ) * ((d : ℚ) - 1)) := by
    dsimp only [M]; rw [if_pos hpk, show r + 2 = d by omega, ht0.1]
    have hf : (d.factorial : ℚ) = (d : ℚ) * ((d : ℚ) - 1) * rf := by
      have h1 : d = (r + 1) + 1 := by omega
      conv_lhs => rw [h1, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      have hd1 : ((r : ℚ) + 1) = (d : ℚ) - 1 := by
        exact_mod_cast (show (r + 1 : ℤ) = (d : ℤ) - 1 by omega)
      have hd2' : ((r : ℚ) + 1) + 1 = (d : ℚ) := by
        exact_mod_cast (show (r + 2 : ℤ) = (d : ℤ) by omega)
      rw [hd2', hd1]; ring
    rw [hf]; ring
  have hremq : ((k - 2 * p : ℕ) : ℚ) = (k : ℚ) - 2 * (p : ℚ) := by
    exact_mod_cast Int.ofNat_sub (by omega : 2 * p ≤ k)
  -- Case split: p = k/2, p = k/2 - 1, p + 2 ≤ k/2
  by_cases htop : p = k / 2
  · have hA1 : M (p + 1) r = 0 := by dsimp only [M]; rw [if_neg (by omega)]
    have hB1 : M (p + 1) (r + 1) = 0 := by dsimp only [M]; rw [if_neg (by omega)]
    have hR0 : R = 0 := by dsimp only [R]; rw [if_neg (by omega)]
    have hd1_eq : d1 = (rf * Lp) ^ 2 *
        ((((d : ℚ) - 1) * x1 (k : ℚ) (p : ℚ)) ^ 2 - x2 (k : ℚ) (p : ℚ) * ((d : ℚ) * ((d : ℚ) - 1))) := by
      dsimp only [d1]; rw [hA_eq, hB_eq, hE_eq]; ring
    refine ⟨?_, by dsimp only [d2]; rw [hA1, hR0]; norm_num,
      by dsimp only [d2, off]; rw [hA1, hB1, hR0]; norm_num⟩
    rw [hd1_eq]
    refine mul_nonneg hsc_pos.le ?_
    set q : ℚ := ((p - 2 : ℕ) : ℚ)
    have hq_nn : 0 ≤ q := by positivity
    have hp_eq : (p : ℚ) = q + 2 := by
      dsimp only [q]; exact_mod_cast (show p = (p - 2) + 2 by omega)
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hk_eq : (k : ℚ) = 2 * q + 4 := by
        have : k = 2 * p := by omega
        rw [show (k : ℚ) = 2 * (p : ℚ) by exact_mod_cast this, hp_eq]; ring
      have hd_eq : (d : ℚ) = q + 2 := by
        have : d = p := by omega
        rw [show (d : ℚ) = (p : ℚ) by exact_mod_cast this, hp_eq]
      rw [hk_eq, hp_eq, hd_eq]; dsimp only [x1, x2]
      have hpoly := r2_htop_even_d1 q
      dsimp only [r2_x1, r2_x2] at hpoly
      rw [hpoly]; positivity
    · have hk_eq : (k : ℚ) = 2 * q + 5 := by
        have : k = 2 * p + 1 := by omega
        rw [show (k : ℚ) = 2 * (p : ℚ) + 1 by exact_mod_cast this, hp_eq]; ring
      have hd_eq : (d : ℚ) = q + 3 := by
        have : d = p + 1 := by omega
        rw [show (d : ℚ) = (p : ℚ) + 1 by exact_mod_cast this, hp_eq]; ring
      rw [hk_eq, hp_eq, hd_eq]; dsimp only [x1, x2]
      have hpoly := r2_htop_odd_d1 q
      dsimp only [r2_x1, r2_x2] at hpoly
      rw [hpoly]; positivity
  -- Helper: ratio of lead(p+1) / lead(p)
  have hL1_ratio := r2_L1_ratio k p hk (by omega)
  have ht1 := Gp_top3_exact (p := p + 1) (k := k) (by omega)
  have hA1_eq : M (p + 1) r = rf * Lp *
      (2 * ((k : ℚ) - 2 * (p : ℚ)) * ((k : ℚ) - 2 * (p : ℚ) - 1) / (3 * ((p : ℚ) + 1)) *
        x1 (k : ℚ) ((p : ℚ) + 1)) := by
    have hrf' : ((k - (p + 1) - 1).factorial : ℚ) = rf := by
      dsimp only [rf]; congr 2; omega
    dsimp only [M, x1]; rw [if_pos (by omega), show r = (k - (p + 1)) - 1 by omega, ht1.2.1 (by omega), hL1_ratio, hrf']
    push_cast; ring
  have hB1_eq : M (p + 1) (r + 1) = rf * Lp *
      (2 * ((k : ℚ) - 2 * (p : ℚ)) * ((k : ℚ) - 2 * (p : ℚ) - 1) / (3 * ((p : ℚ) + 1)) *
        ((d : ℚ) - 1)) := by
    dsimp only [M]; rw [if_pos (by omega), show r + 1 = k - (p + 1) by omega, ht1.1, hL1_ratio]
    have hf : ((k - (p + 1)).factorial : ℚ) = ((d : ℚ) - 1) * rf := by
      have h1 : k - (p + 1) = r + 1 := by omega
      rw [h1, Nat.factorial_succ]; push_cast
      have : ((r : ℚ) + 1) = (d : ℚ) - 1 := by
        exact_mod_cast (show (r + 1 : ℤ) = (d : ℤ) - 1 by omega)
      rw [this]
    rw [hf]; push_cast; ring
  -- Now split p = k/2 - 1 vs p + 2 ≤ k/2
  by_cases hb1 : p + 1 = k / 2
  · have hA2 : M (p + 2) r = 0 := by dsimp only [M]; rw [if_neg (by omega)]
    have hR0 : R = 0 := by dsimp only [R]; rw [if_neg (by omega)]
    have hd2_nn : 0 ≤ d2 := by dsimp only [d2]; rw [hA2, hR0]; simp [sq_nonneg]
    have hA_pos : 0 < M p r := by
      dsimp only [M]; rw [if_pos hpk]
      exact mul_pos (by positivity) (Gp_coeff_pos hp1 (by omega) (by omega))
    set q : ℚ := ((p - 1 : ℕ) : ℚ)
    have hq_nn : 0 ≤ q := by positivity
    have hp_eq : (p : ℚ) = q + 1 := by dsimp only [q]; exact_mod_cast (show p = (p - 1) + 1 by omega)
    have hne : q + 2 ≠ 0 := by linarith
    have hd1_and_det : 0 ≤ d1 ∧ 0 ≤ 2 * M (p + 1) r * M p (r + 1) * M (p + 1) (r + 1) -
        M (p + 1) r ^ 2 * M p (r + 2) - M p r * M (p + 1) (r + 1) ^ 2 := by
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hk_eq : (k : ℚ) = 2 * q + 4 := by
          have : k = 2 * p + 2 := by omega
          rw [show (k : ℚ) = 2 * (p : ℚ) + 2 by exact_mod_cast this, hp_eq]; ring
        have hd_eq : (d : ℚ) = q + 3 := by
          have : d = p + 2 := by omega
          rw [show (d : ℚ) = (p : ℚ) + 2 by exact_mod_cast this, hp_eq]; ring
        dsimp only [d1]
        rw [hA_eq, hB_eq, hE_eq, hA1_eq, hB1_eq, hk_eq, hp_eq, hd_eq]
        have hh := r2_hb1_even_close q rf Lp hq_nn (by positivity) (by positivity) hne
        dsimp only [r2_x1, r2_x2] at hh; dsimp only [x1, x2]; exact hh
      · have hk_eq : (k : ℚ) = 2 * q + 5 := by
          have : k = 2 * p + 3 := by omega
          rw [show (k : ℚ) = 2 * (p : ℚ) + 3 by exact_mod_cast this, hp_eq]; ring
        have hd_eq : (d : ℚ) = q + 4 := by
          have : d = p + 3 := by omega
          rw [show (d : ℚ) = (p : ℚ) + 3 by exact_mod_cast this, hp_eq]; ring
        dsimp only [d1]
        rw [hA_eq, hB_eq, hE_eq, hA1_eq, hB1_eq, hk_eq, hp_eq, hd_eq]
        have hh := r2_hb1_odd_close q rf Lp hq_nn (by positivity) (by positivity) hne
        dsimp only [r2_x1, r2_x2] at hh; dsimp only [x1, x2]; exact hh
    refine ⟨hd1_and_det.1, hd2_nn, ?_⟩
    have hdet_eq : d1 * d2 - off ^ 2 = M p r *
        (2 * M (p + 1) r * M p (r + 1) * M (p + 1) (r + 1) -
          M (p + 1) r ^ 2 * M p (r + 2) - M p r * M (p + 1) (r + 1) ^ 2) := by
      dsimp only [d1, d2, off]; rw [hA2, hR0]; ring
    linarith [mul_nonneg hA_pos.le hd1_and_det.2]
  -- Interior: p + 2 ≤ k / 2
  have hp2 : p + 2 ≤ k / 2 := by omega
  have hL2_ratio := r2_L2_ratio k p hk (by omega)
  have ht2 := Gp_top3_exact (p := p + 2) (k := k) (by omega)
  have hA2_eq : M (p + 2) r = rf * Lp *
      (4 * ((k : ℚ) - 2 * (p : ℚ)) * ((k : ℚ) - 2 * (p : ℚ) - 1) *
        ((k : ℚ) - 2 * (p : ℚ) - 2) * ((k : ℚ) - 2 * (p : ℚ) - 3) / (9 * ((p : ℚ) + 1) * ((p : ℚ) + 2))) := by
    have hrf2 : ((k - (p + 2)).factorial : ℚ) = rf := by dsimp only [rf]; congr 2; omega
    dsimp only [M]; rw [if_pos hp2, show r = k - (p + 2) by omega, ht2.1, hL2_ratio, hrf2]; ring
  set q : ℚ := ((p - 1 : ℕ) : ℚ)
  set w : ℚ := ((k / 2 - p - 2 : ℕ) : ℚ)
  have hq_nn : 0 ≤ q := by positivity
  have hw_nn : 0 ≤ w := by positivity
  have hp_eq : (p : ℚ) = q + 1 := by dsimp only [q]; exact_mod_cast (show p = (p - 1) + 1 by omega)
  have hR_eq : R = 1 + 3 / (t * (2 * t - 5)) := by dsimp only [R]; rw [if_pos hp2]
  have hne1 : q + 2 ≠ 0 := by linarith
  have hne2 : q + 3 ≠ 0 := by linarith
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hk_eq : (k : ℚ) = 2 * q + 2 * w + 6 := by
      have : k = 2 * (k / 2) := by omega
      have hw' : (k / 2 : ℕ) = (p - 1) + (k / 2 - p - 2) + 3 := by omega
      rw [show (k : ℚ) = 2 * ((k / 2 : ℕ) : ℚ) by exact_mod_cast this,
          show ((k / 2 : ℕ) : ℚ) = q + w + 3 by dsimp only [q, w]; exact_mod_cast hw']; ring
    have hd_eq : (d : ℚ) = q + 2 * w + 5 := by
      have : d = k - p := rfl
      rw [show (d : ℚ) = (k : ℚ) - (p : ℚ) by exact_mod_cast Int.ofNat_sub (by omega : p ≤ k), hk_eq, hp_eq]; ring
    have ht_eq : t = w + 3 := by
      dsimp only [t]
      have : k + 1 - k / 2 - p = (k / 2 - p - 2) + 3 := by omega
      dsimp only [w]; exact_mod_cast this
    dsimp only [d1, d2, off]
    rw [hA_eq, hB_eq, hE_eq, hA1_eq, hB1_eq, hA2_eq, hR_eq, ht_eq, hk_eq, hp_eq, hd_eq]
    have hh := r2_int_even_close q w rf Lp hq_nn hw_nn hne1 hne2
    dsimp only [r2_x1, r2_x2] at hh; dsimp only [x1, x2]; exact hh
  · have hk_eq : (k : ℚ) = 2 * q + 2 * w + 7 := by
      have : k = 2 * (k / 2) + 1 := by omega
      have hw' : (k / 2 : ℕ) = (p - 1) + (k / 2 - p - 2) + 3 := by omega
      rw [show (k : ℚ) = 2 * ((k / 2 : ℕ) : ℚ) + 1 by exact_mod_cast this,
          show ((k / 2 : ℕ) : ℚ) = q + w + 3 by dsimp only [q, w]; exact_mod_cast hw']; ring
    have hd_eq : (d : ℚ) = q + 2 * w + 6 := by
      rw [show (d : ℚ) = (k : ℚ) - (p : ℚ) by exact_mod_cast Int.ofNat_sub (by omega : p ≤ k), hk_eq, hp_eq]; ring
    have ht_eq : t = w + 4 := by
      dsimp only [t]
      have : k + 1 - k / 2 - p = (k / 2 - p - 2) + 4 := by omega
      dsimp only [w]; exact_mod_cast this
    dsimp only [d1, d2, off]
    rw [hA_eq, hB_eq, hE_eq, hA1_eq, hB1_eq, hA2_eq, hR_eq, ht_eq, hk_eq, hp_eq, hd_eq]
    have hh := r2_int_odd_close q w rf Lp hq_nn hw_nn hne1 hne2
    dsimp only [r2_x1, r2_x2] at hh; dsimp only [x1, x2]; exact hh

/-- Top boundary `p = k / 2` (both even and odd `k`) follows from `H1` via `lc_shift_exp` and `lc_mul_X_add`. -/
private lemma top_p_close (h1 : H1) (k p r : ℕ) (hk : 4 ≤ k) (hp : p = k / 2)
    (hrp : r + p < k) (hr2 : r + 2 ≤ k) :
    let M := fun q s : ℕ => if q ≤ k / 2 then (s.factorial : ℚ) * (Gp q k).coeff s else 0
    0 ≤ M p (r + 1) ^ 2 - M p r * M p (r + 2) := by
  intro M
  have hmc_lc : ∀ s : ℕ, Mc p s * Mc p (s + 2) ≤ Mc p (s + 1) ^ 2 :=
    fun s => h1 p s (by omega)
  have hMc_supp : ∀ s : ℕ, p < s → Mc p s = 0 := fun s hs => by
    dsimp only [Mc]; rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (cp_natDegree_le p) hs)]; simp
  have hMc_zero : Mc p 0 = 0 := by
    dsimp only [Mc]; rw [cp_coeff_zero (by omega : 1 ≤ p)]; simp
  have hMc_nn : ∀ s : ℕ, 0 ≤ Mc p s := fun s => by
    by_cases h0 : s = 0
    · subst h0; rw [hMc_zero]
    · by_cases hle : s ≤ p
      · exact (Mc_pos (by omega) hle).le
      · rw [hMc_supp s (by omega)]
  have hMc_no0 : ∀ a b c : ℕ, a < b → b < c → 0 < Mc p a → 0 < Mc p c → 0 < Mc p b := by
    intro a b c _ _ ha hc
    have ha1 : 1 ≤ a := by
      by_contra h
      have ha0 : a = 0 := by omega
      rw [ha0] at ha; linarith [hMc_zero]
    have hcp : c ≤ p := by by_contra h; linarith [hMc_supp c (by omega)]
    exact Mc_pos (by omega) (by omega)
  have htaylor_cp : ∀ (y : ℚ) (s : ℕ),
      (s.factorial : ℚ) * (taylor y ((-1 : ℚ) ^ p • cp p)).coeff s =
      ∑ j ∈ Finset.range (p + 1), Mc p (s + j) * y ^ j / (j.factorial : ℚ) := by
    intro y s
    set P : Polynomial ℚ := (-1 : ℚ) ^ p • cp p
    have hPdeg : P.natDegree ≤ p := le_trans (natDegree_smul_le _ _) (cp_natDegree_le p)
    have hcomp : taylor y P = ∑ i ∈ Finset.range (p + 1), C (P.coeff i) * (X + C y) ^ i := by
      rw [taylor_apply]; conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
      rw [poly_sum_comp]
      simp only [mul_comp, pow_comp, X_comp, C_comp]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi hi' => ?_
      rw [Finset.mem_range] at hi hi'
      rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i), map_zero, zero_mul]
    rw [hcomp, finsetSum_coeff, Finset.mul_sum]
    have hterm : ∀ i ∈ Finset.range (p + 1),
        (s.factorial : ℚ) * (C (P.coeff i) * (X + C y) ^ i).coeff s =
        if s ≤ i then Mc p i * y ^ (i - s) / ((i - s).factorial : ℚ) else 0 := by
      intro i _; rw [coeff_C_mul, add_pow, finsetSum_coeff]
      split_ifs with hsi
      · rw [Finset.sum_eq_single s]
        · rw [← map_pow, mul_assoc, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, ← map_natCast C, ← map_mul, coeff_C, if_pos rfl]
          have hch : (s.factorial : ℚ) * (i.choose s : ℚ) * ((i - s).factorial : ℚ) = (i.factorial : ℚ) := by
            have := Nat.choose_mul_factorial_mul_factorial hsi
            have hq : (i.choose s : ℚ) * (s.factorial : ℚ) * ((i - s).factorial : ℚ) = (i.factorial : ℚ) := by
              exact_mod_cast this
            linarith
          have hPcoeff : P.coeff i = (-1 : ℚ) ^ p * (cp p).coeff i := by
            simp [P, coeff_smul, smul_eq_mul]
          have hne : ((i - s).factorial : ℚ) ≠ 0 := by positivity
          dsimp only [Mc]; rw [hPcoeff]; field_simp [hne]; rw [← hch]; ring
        · intro j _ hjs; rw [← map_pow, mul_assoc, coeff_X_pow_mul']; split_ifs with hjs'; rw [← map_natCast C, ← map_mul, coeff_C, if_neg (by omega)]; rfl
        · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
      · rw [Finset.sum_eq_zero fun j hj => by
          rw [Finset.mem_range] at hj; rw [← map_pow, mul_assoc, coeff_X_pow_mul']; split_ifs with hjs'; rw [← map_natCast C, ← map_mul, coeff_C, if_neg (by omega)]; rfl, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    symm
    have hcut : ∑ j ∈ Finset.range (p + 1 - s), Mc p (s + j) * y ^ j / (j.factorial : ℚ) =
        ∑ j ∈ Finset.range (p + 1), Mc p (s + j) * y ^ j / (j.factorial : ℚ) :=
      Finset.sum_subset (Finset.range_mono (by omega : p + 1 - s ≤ p + 1)) fun j hj hj' => by
        rw [Finset.mem_range] at hj hj'; simp [hMc_supp (s + j) (by omega)]
    rw [← hcut]
    refine Finset.sum_nbij (fun j => s + j)
      (fun j hj => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj ⊢; exact ⟨by omega, by omega⟩)
      (fun _ _ _ _ h => by dsimp only at h; omega)
      (fun i hi => by
        have h1 : i < p + 1 := (Finset.mem_filter.mp hi).1 |> Finset.mem_range.mp
        have h2 : s ≤ i := (Finset.mem_filter.mp hi).2
        exact ⟨i - s, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩)
      (fun j _ => by rw [Nat.add_sub_cancel_left])
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hkp : k = 2 * p := by omega
    have hGp_eq : Gp p k = taylor ((k : ℚ) + 1) ((-1 : ℚ) ^ p • cp p) := by
      unfold Gp Hp; rw [show Finset.Icc p (k / 2) = {p} by rw [← hp]; simp, Finset.sum_singleton]
      simp [hkp, taylor_apply]
    have hM_eq : ∀ s : ℕ, M p s =
        ∑ j ∈ Finset.range (p + 1), Mc p (s + j) * ((k : ℚ) + 1) ^ j / (j.factorial : ℚ) := fun s => by
      dsimp only [M]; rw [if_pos (by omega), hGp_eq]; exact htaylor_cp _ s
    rw [hM_eq r, hM_eq (r + 1), hM_eq (r + 2)]
    exact sub_nonneg.mpr (lc_shift_exp (by positivity) hMc_supp hMc_nn hMc_no0 hmc_lc r)
  · have hkp : k = 2 * p + 1 := by omega
    have hGp_eq : Gp p k = (1 / 2 : ℚ) • ((X + C ((k : ℚ) - 1)) * taylor ((k : ℚ) + 1) ((-1 : ℚ) ^ p • cp p)) := by
      unfold Gp Hp; rw [show Finset.Icc p (k / 2) = {p} by rw [← hp]; simp, Finset.sum_singleton]
      have hk2p : k - 2 * p = 1 := by omega
      simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, hk2p, pow_one,
        Nat.factorial_one, mul_one, taylor_apply, mul_comp, sub_comp, X_comp, C_comp, map_smul]
      rw [smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul]
      rw [show (X + C ((k : ℚ) + 1) - C 2 : Polynomial ℚ) = X + C ((k : ℚ) - 1) by
        rw [add_sub_assoc, ← map_sub]; congr 2; ring]; ring
    let N : ℕ → ℚ := fun s => ∑ j ∈ Finset.range (p + 1), Mc p (s + j) * ((k : ℚ) + 1) ^ j / (j.factorial : ℚ)
    have hN_nn : ∀ s, 0 ≤ N s := fun s => Finset.sum_nonneg fun _ _ =>
      div_nonneg (mul_nonneg (hMc_nn _) (by positivity)) (by positivity)
    have hN_lc : ∀ s, N s * N (s + 2) ≤ N (s + 1) ^ 2 :=
      lc_shift_exp (by positivity) hMc_supp hMc_nn hMc_no0 hmc_lc
    have hN_no0 : ∀ a b c : ℕ, a < b → b < c → 0 < N a → 0 < N c → 0 < N b := by
      intro a b c _ _ _ hc
      have hcp : c ≤ p := by
        by_contra h
        have : N c = 0 := Finset.sum_eq_zero fun j _ => by simp [hMc_supp (c + j) (by omega)]
        linarith
      have hterm_pos : 0 < Mc p (b + (p - b)) * ((k : ℚ) + 1) ^ (p - b) / ((p - b).factorial : ℚ) := by
        rw [show b + (p - b) = p by omega]
        exact div_pos (mul_pos (Mc_pos (by omega) le_rfl) (by positivity)) (by positivity)
      exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum (fun _ _ =>
        div_nonneg (mul_nonneg (hMc_nn _) (by positivity)) (by positivity))
        (Finset.mem_range.mpr (by omega)))
    have hM_eq : ∀ s : ℕ, M p s = (1 / 2 : ℚ) *
        (((k : ℚ) - 1) * N s + if s = 0 then 0 else (s : ℚ) * N (s - 1)) := fun s => by
      dsimp only [M]; rw [if_pos (by omega), hGp_eq, coeff_smul, smul_eq_mul]
      rw [show ∀ a : ℚ, (s.factorial : ℚ) * ((1 / 2 : ℚ) * a) = (1 / 2 : ℚ) * ((s.factorial : ℚ) * a) by intro a; ring]
      congr 1
      rw [add_mul, coeff_add, coeff_C_mul]
      cases s with
      | zero =>
        simp only [coeff_X_mul_zero, add_zero, Nat.factorial_zero, Nat.cast_one, one_mul, ↓reduceIte, N]
        have h0 := htaylor_cp ((k : ℚ) + 1) 0
        simp only [Nat.factorial_zero, Nat.cast_one, one_mul, zero_add] at h0 ⊢
        rw [h0]
      | succ s =>
        rw [coeff_X_mul, Nat.factorial_succ]; push_cast
        have h2 := htaylor_cp ((k : ℚ) + 1) s
        have h1' := htaylor_cp ((k : ℚ) + 1) (s + 1); rw [Nat.factorial_succ] at h1'; push_cast at h1'
        dsimp only [N]
        linear_combination ((k : ℚ) - 1) * h1' + ((s : ℚ) + 1) * h2
    rw [hM_eq r, hM_eq (r + 1), hM_eq (r + 2)]
    have ha_nn : 0 ≤ (k : ℚ) - 1 := by
      have hk4 : (4 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
      linarith
    have hlc_mul := lc_mul_X_add (a := (k : ℚ) - 1) ha_nn hN_nn hN_no0 hN_lc r
    nlinarith

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2611_24563_R1_H2_R3_H2_R1.H2 := by
  intro h1 h2 h3 h4 g hg00 hg0_rec hg_low k p r hk hp1 hpk hrp hr2
  have hg_eq : ∀ q : ℕ, q ≤ k / 2 → g q k = Gp q k := fun q hq =>
    g_eq_Gp g hg00 hg0_rec hg_low q k (by omega)
  let M : ℕ → ℕ → ℚ := fun q s => if q ≤ k / 2 then (s.factorial : ℚ) * (Gp q k).coeff s else 0
  have hM_congr : ∀ q s : ℕ,
      (if q ≤ k / 2 then (s.factorial : ℚ) * (g q k).coeff s else 0) = M q s := fun q s => by
    dsimp only [M]; split_ifs with hq
    · rw [hg_eq q hq]
    · rfl
  simp only [hM_congr]
  have hA_pos : 0 < M p r := by
    dsimp only [M]; rw [if_pos hpk]
    exact mul_pos (by positivity) (Gp_coeff_pos hp1 (by omega) (by omega))
  have hA2_nn : 0 ≤ M (p + 2) r := by
    dsimp only [M]; split_ifs with hq
    · by_cases hle : r ≤ k - (p + 2)
      · exact mul_nonneg (by positivity) (Gp_coeff_pos (by omega) (by omega) hle).le
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (Gp_natDegree_le (p + 2) k (by omega)) (by omega))]; simp
    · exact le_rfl
  refine ⟨hA_pos, hA2_nn, ?_⟩
  by_cases htop : p = k / 2
  · have hA1 : M (p + 1) r = 0 := by dsimp only [M]; rw [if_neg (by omega)]
    have hB1 : M (p + 1) (r + 1) = 0 := by dsimp only [M]; rw [if_neg (by omega)]
    have hR0 : (if p + 2 ≤ k / 2 then 1 + 3 / ((((k + 1 - k / 2 - p : ℕ) : ℚ)) * (2 * ((k + 1 - k / 2 - p : ℕ) : ℚ) - 5)) else (0 : ℚ)) = 0 := if_neg (by omega)
    exact ⟨top_p_close h1 k p r hk htop hrp hr2,
      by rw [hA1, hR0]; norm_num,
      by rw [hA1, hB1, hR0]; norm_num⟩
  have hp_lt : p < k / 2 := by omega
  by_cases hr1 : r + p + 1 = k
  · exact r_kmpm1_close k p r (by omega) hr1
  by_cases hr2' : r + p + 2 = k
  · exact r_kmpm2_close k p r hk hp1 hpk hr2'
  have hr3 : r + p + 3 ≤ k := by omega
  have hd1 : 0 ≤ M p (r + 1) ^ 2 - M p r * M p (r + 2) := h2 k p r hk hp1 hp_lt hr3
  have hd2 : 0 ≤ M (p + 1) r ^ 2 -
      (if p + 2 ≤ k / 2 then 1 + 3 / (((k + 1 - k / 2 - p : ℕ) : ℚ) * (2 * ((k + 1 - k / 2 - p : ℕ) : ℚ) - 5)) else 0) *
      M p r * M (p + 2) r := by
    by_cases hp2 : p + 2 ≤ k / 2
    · rw [if_pos hp2]; exact h3 k p r hk hp1 hp2 hr3
    · rw [if_neg hp2]; simp [sq_nonneg]
  have hdet := h4 k p r hk hp1 hp_lt hr3 hd1 hd2
  exact ⟨hd1, hd2, hdet⟩

end Helpers

end OMA.R_arxiv_2611_24563_R1_H2_R3_H2_R1_H2_R1
