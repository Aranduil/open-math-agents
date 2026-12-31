import OMAStatements.S_oeis_a155764

/-!
# A155764: the second conjecture is a consequence of the first

The target has two parts.

1. The record bound `a(n) < 0.138 (log A155765(n))^3.6` for `n > 4`.
2. The bound together with Goldbach implies that every `m > 22` has primes
   `m ± d` with `d < 0.138 (log m)^3.6`.

Part 2 is not a new conjecture.  It follows from part 1, Goldbach and finitely
many small facts, and the glue below proves it.  Given `m ≥ 46`, take `j`, the
*first* place in `[2, m]` where `A047160` reaches its maximum on that interval.
Then:

* `j` is a strict record position;
* `j > 22`, because `A047160(46) = 15` beats every value on `[2, 22]`;
* so the four records `2, 4, 8, 22` precede `j`, and `j = A155765(n)` with
  `n = count + 1 ≥ 5`.

The record bound then gives
`d(m) ≤ A047160(j) < 0.138 (log j)^3.6 ≤ 0.138 (log m)^3.6`.  Goldbach ensures
`A047160` is never `-1` (for `p + q = 2m` with `p ≤ q`, take `d = m - p`).
For `22 < m < 46` the claim is a direct finite check.  So the target reduces to

* `H1`: the record bound (part 1), the genuinely open part;
* `H2`: the finite range `22 < m < 46`;
* `H3`: the small facts.  `2, 4, 8, 22` are record positions, with records
  `0, 1, 3, 9`, and `A047160(i) < A047160(46)` for `2 ≤ i ≤ 22`.

**Numerics.**  The first records are

| position | 2 | 4 | 8 | 22 | 46 | 121 | 128 | 136 | 146 | 238 |
|---|---|---|---|---|---|---|---|---|---|---|
| record | 0 | 1 | 3 | 9 | 15 | 18 | 21 | 27 | 33 | 39 |

The 4th record, `9` at `m = 22`, exceeds `0.138 (log 22)^3.6 ≈ 8.02`.  That is
why both conjectures start after it.  For each of the 23 values
`22 < m < 46` a direct check shows `d(m)` below `0.138 (log m)^3.6`, so `H2`
holds.  `H3` was checked the same way: `A047160(46) = 15`, and the maximum on
`[2, 22]` is `9`.
-/

namespace OMA.R_oeis_a155764_R1

open OMA.S_oeis_a155764

/-- Goldbach yields a symmetric prime pair around every `i ≥ 2`. -/
private theorem exists_pair (gb : ∀ n : ℕ, 2 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n)
    (i : ℕ) (hi : 2 ≤ i) : ∃ k : ℕ, (i - k).Prime ∧ (i + k).Prime := by
  obtain ⟨p, q, hp, hq, hpq⟩ := gb i hi
  rcases le_total p q with h | h
  · refine ⟨i - p, ?_, ?_⟩
    · have : i - (i - p) = p := by omega
      rw [this]; exact hp
    · have : i + (i - p) = q := by omega
      rw [this]; exact hq
  · refine ⟨i - q, ?_, ?_⟩
    · have : i - (i - q) = q := by omega
      rw [this]; exact hq
    · have : i + (i - q) = p := by omega
      rw [this]; exact hp

/-- The record bound (the first conjecture). -/
def H1 : Prop := ∀ n : ℕ, 5 ≤ n →
  (A155764 n : ℝ) < 0.138 * (Real.log (A155765 n : ℝ)) ^ (3.6 : ℝ)

/-- The finite range `22 < m < 46`. -/
def H2 : Prop := ∀ m : ℕ, 22 < m → m < 46 → ∃ d : ℕ, (m - d).Prime ∧ (m + d).Prime ∧
  (d : ℝ) < 0.138 * (Real.log (m : ℝ)) ^ (3.6 : ℝ)

/-- Small facts: the first four record positions, and `A047160 46` beats `[2, 22]`. -/
def H3 : Prop := IsRec 2 ∧ IsRec 4 ∧ IsRec 8 ∧ IsRec 22 ∧
  ∀ i : ℕ, 2 ≤ i → i ≤ 22 → A047160 i < A047160 46

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a155764.main := by
  classical
  intro h1 h2 h3
  refine ⟨h1, ?_⟩
  rintro ⟨hb, gb⟩ m hm
  rcases Nat.lt_or_ge m 46 with hlt | hge
  · exact h2 m hm hlt
  obtain ⟨r2, r4, r8, r22, h46⟩ := h3
  -- the maximum of A047160 on [2, m]
  obtain ⟨j0, hj0, hmax⟩ := (Finset.Icc 2 m).exists_max_image A047160 ⟨2, by simp; omega⟩
  set M := A047160 j0 with hM
  have hex : ∃ j, 2 ≤ j ∧ j ≤ m ∧ A047160 j = M := ⟨j0, (Finset.mem_Icc.mp hj0).1,
    (Finset.mem_Icc.mp hj0).2, rfl⟩
  set j := Nat.find hex with hjdef
  obtain ⟨hj2, hjm, hjM⟩ := Nat.find_spec hex
  have hle : ∀ i, 2 ≤ i → i ≤ m → A047160 i ≤ M := fun i hi1 hi2 =>
    hmax i (Finset.mem_Icc.mpr ⟨hi1, hi2⟩)
  have hrec : IsRec j := by
    refine ⟨hj2, fun i hi1 hij => ?_⟩
    have hne : A047160 i ≠ M := by
      intro heq
      exact Nat.find_min hex hij ⟨hi1, by omega, heq⟩
    rw [hjM]
    exact lt_of_le_of_ne (hle i hi1 (by omega)) hne
  have hj22 : 22 < j := by
    by_contra hcon
    have h1' := h46 j hj2 (by omega)
    have h2' := hle 46 (by norm_num) hge
    rw [hjM] at h1'
    exact absurd (lt_of_lt_of_le h1' h2') (lt_irrefl _)
  -- at least four records precede j
  have hcount : 4 ≤ Nat.count IsRec j := by
    rw [Nat.count_eq_card_filter_range]
    have hsub : ({2, 4, 8, 22} : Finset ℕ) ⊆ (Finset.range j).filter IsRec := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_range]
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨by omega, r2⟩
      · exact ⟨by omega, r4⟩
      · exact ⟨by omega, r8⟩
      · exact ⟨by omega, r22⟩
    have := Finset.card_le_card hsub
    simpa using this
  set n := Nat.count IsRec j + 1 with hn
  have hA : A155765 n = j := by
    simp only [A155765, hn, Nat.add_sub_cancel]
    exact Nat.nth_count hrec
  have hbound := hb n (by omega)
  rw [show A155764 n = A047160 j by simp [A155764, hA], hA] at hbound
  -- the value at m
  have hpair := exists_pair gb m (by omega)
  refine ⟨Nat.find hpair, (Nat.find_spec hpair).1, (Nat.find_spec hpair).2, ?_⟩
  have hAm : A047160 m = (Nat.find hpair : ℤ) := by
    simp only [A047160, dif_pos hpair]
  have hmj : A047160 m ≤ A047160 j := by rw [hjM]; exact hle m (by omega) le_rfl
  rw [hAm] at hmj
  have hmjR : ((Nat.find hpair : ℕ) : ℝ) ≤ (A047160 j : ℝ) := by exact_mod_cast hmj
  have hlog : Real.log (j : ℝ) ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < j by omega)) (by exact_mod_cast hjm)
  have hlog0 : 0 ≤ Real.log (j : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ j by omega))
  have hpow : (Real.log (j : ℝ)) ^ (3.6 : ℝ) ≤ (Real.log (m : ℝ)) ^ (3.6 : ℝ) :=
    Real.rpow_le_rpow hlog0 hlog (by norm_num)
  have : (0.138 : ℝ) * (Real.log (j : ℝ)) ^ (3.6 : ℝ) ≤ 0.138 * (Real.log (m : ℝ)) ^ (3.6 : ℝ) := by
    nlinarith
  linarith

end OMA.R_oeis_a155764_R1
