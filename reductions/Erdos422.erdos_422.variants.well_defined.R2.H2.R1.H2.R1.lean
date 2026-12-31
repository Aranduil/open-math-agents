import OMAReductions.R_Erdos422_erdos_422_variants_well_defined_R2_H2_R1

-- Reduction Erdos422.erdos_422.variants.well_defined.R2.H2.R1.H2.R1
-- of step Erdos422.erdos_422.variants.well_defined.R2.H2.R1.H2
-- Credit: @granaria

/-
Reduction R1 of Erdos422.erdos_422.variants.well_defined.R2.H2.R1.H2
(two-thirds prefix ceiling `3 * q k ≤ 2 * k` for `100 ≤ k < n`) via certified
finite base through 1024 and least-counterexample affine trough compensation
(fully constructive: axioms `[propext, Quot.sound]`).

1. Finite base (`100 ≤ k ≤ 1024`): verified unconditionally by a 10-bit packed
   kernel certificate (`decide +kernel`), covering all three tight equalities
   `(192, 128)`, `(384, 256)`, `(768, 512)`.
2. Inductive step (`k > 1024`): at a minimal counterexample, the induction
   hypothesis on `[100, k)` forces `100 ≤ a, b < k` for `a = k - q (k - 1)` and
   `b = k - q (k - 2)`, giving `3 * q k = 3 * (q a + q b) ≤ 2 * (a + b) = 4 * k - 2 * s`
   where `s = q (k - 1) + q (k - 2)`. Hence every non-trough (`s ≥ k`) closes
   immediately, and any counterexample must sit at a trough (`s < k`).
3. On troughs (`s < k`), H1 (`5 * k ≤ 6 * s`, under the inductive upper envelope)
   and H2 (`18 * (q a + q b) ≤ 6 * (a + b) + 5 * k`) combine linearly to give
   `18 * q k ≤ 17 * k - 6 * s ≤ 12 * k`, i.e., `3 * q k ≤ 2 * k`.

Empirical verification on classical Q through `10^7` (4,990,947 troughs):
- H1: min `s / k = 0.896310` at `k = 1572` (threshold `0.833333`).
- H2: max `(18 * (q a + q b) - 6 * (a + b)) / k = 4.726214` at `k = 1545`
  (threshold `5.000000`).
-/

namespace OMA.R_Erdos422_erdos_422_variants_well_defined_R2_H2_R1_H2_R1

/-- Five-sixths pair-sum floor at `k > 1024` under strict prefix legality and
the inductive two-thirds upper envelope on `[100, k)`. -/
def H1 : Prop :=
  ∀ q : ℕ → ℕ, q 1 = 1 → q 2 = 1 →
    (∀ i : ℕ, 2 < i → q i =
      if 0 < q (i - 1) ∧ q (i - 1) < i ∧ 0 < q (i - 2) ∧ q (i - 2) < i then
        q (i - q (i - 1)) + q (i - q (i - 2)) else 0) →
    ∀ k : ℕ, 1024 < k →
      (∀ j : ℕ, 3 ≤ j → j < k → 0 < q j ∧ q j < j) →
      (∀ j : ℕ, 100 ≤ j → j < k → 3 * q j ≤ 2 * j) →
      5 * k ≤ 6 * (q (k - 1) + q (k - 2))

/-- Affine trough compensation: whenever `k > 1024` sits at a sub-median trough
`q (k - 1) + q (k - 2) < k`, the recurrence summands at `a = k - q (k - 1)` and
`b = k - q (k - 2)` satisfy `18 * (q a + q b) ≤ 6 * (a + b) + 5 * k`. -/
def H2 : Prop :=
  ∀ q : ℕ → ℕ, q 1 = 1 → q 2 = 1 →
    (∀ i : ℕ, 2 < i → q i =
      if 0 < q (i - 1) ∧ q (i - 1) < i ∧ 0 < q (i - 2) ∧ q (i - 2) < i then
        q (i - q (i - 1)) + q (i - q (i - 2)) else 0) →
    ∀ k : ℕ, 1024 < k →
      (∀ j : ℕ, 3 ≤ j → j < k → 0 < q j ∧ q j < j) →
      q (k - 1) + q (k - 2) < k →
      let a := k - q (k - 1)
      let b := k - q (k - 2)
      18 * (q a + q b) ≤ 6 * (a + b) + 5 * k

section

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem small :
    ∃ t : ℕ → ℕ, t 1 = 1 ∧ t 2 = 1 ∧
      ∀ k : ℕ, 3 ≤ k → k ≤ 1024 →
        (0 < t (k - 1) ∧ t (k - 1) < k ∧ 0 < t (k - 2) ∧ t (k - 2) < k) ∧
        t k = t (k - t (k - 1)) + t (k - t (k - 2)) ∧
        (100 ≤ k → 3 * t k ≤ 2 * k) := by
  let get := fun (w k : ℕ) => (w >>> (10 * k)) % 1024
  let w := (List.range 1022).foldl (fun w i =>
    let k := i + 3
    let x := get w (k - get w (k - 1)) + get w (k - get w (k - 2))
    w + (x <<< (10 * k))) 1049600
  let t := fun k : ℕ => get w k
  have hc : (List.range 1025).all (fun k => decide (3 ≤ k →
        (0 < t (k - 1) ∧ t (k - 1) < k ∧ 0 < t (k - 2) ∧ t (k - 2) < k) ∧
        t k = t (k - t (k - 1)) + t (k - t (k - 2)) ∧
        (100 ≤ k → 3 * t k ≤ 2 * k))) = true := by
    unfold t w get
    decide +kernel
  refine ⟨t, by unfold t w get; decide +kernel, by unfold t w get; decide +kernel, ?_⟩
  intro k hk h
  exact of_decide_eq_true (List.all_eq_true.mp hc k (List.mem_range.mpr (by omega))) hk

theorem main :
    H1 → H2 → OMA.R_Erdos422_erdos_422_variants_well_defined_R2_H2_R1.H2 := by
  intro h₁ h₂ q h1 h2 recq n _ valid
  obtain ⟨t, t1, t2, cert⟩ := small
  have eq (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 1024) : q k = t k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases a : k = 1
      · subst k; exact h1.trans t1.symm
      by_cases b : k = 2
      · subst k; exact h2.trans t2.symm
      obtain ⟨hg, hr, -⟩ := cert k (by omega) hi
      rw [recq k (by omega), ih (k - 1) (by omega) (by omega) (by omega),
          ih (k - 2) (by omega) (by omega) (by omega), if_pos hg,
          ih (k - t (k - 1)) (by omega) (by omega) (by omega),
          ih (k - t (k - 2)) (by omega) (by omega) (by omega)]
      exact hr.symm
  intro k hk kn
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases sm : k ≤ 1024
    · rw [eq k (by omega) sm]
      exact (cert k (by omega) sm).2.2 hk
    have ok : ∀ j : ℕ, 3 ≤ j → j < k → 0 < q j ∧ q j < j :=
      fun j hj jk => valid j hj (jk.trans kn)
    have p := ok (k - 1) (by omega) (by omega)
    have r := ok (k - 2) (by omega) (by omega)
    have u := ih (k - 1) (by omega) (by omega) (by omega)
    have v := ih (k - 2) (by omega) (by omega) (by omega)
    rw [recq k (by omega), if_pos ⟨by omega, by omega, by omega, by omega⟩]
    by_cases low : q (k - 1) + q (k - 2) < k
    · have h := h₁ q h1 h2 recq k (by omega) ok
        (fun j hj jk => ih j jk hj (Nat.lt_trans jk kn))
      have g := h₂ q h1 h2 recq k (by omega) ok low
      dsimp only at g
      omega
    · have a := ih (k - q (k - 1)) (by omega) (by omega) (by omega)
      have b := ih (k - q (k - 2)) (by omega) (by omega) (by omega)
      omega

end

end OMA.R_Erdos422_erdos_422_variants_well_defined_R2_H2_R1_H2_R1
