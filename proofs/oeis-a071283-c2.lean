import OMAStatements.S_oeis_a071283_c2

open OMA.S_oeis_a071283_c2
open scoped BigOperators

private def coeffs : List ℕ :=
  [0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 2, 4, 3, 1, 3, 2, 2, 1, 1, 1]

private def base (r : ℕ) : ℕ :=
  ([0, 0, 0, 0, 1, 1, 2, 1, 2, 3] : List ℕ)[r]!

private def step (r : ℕ) : ℕ :=
  ([2, 4, 3, 1, 4, 3, 4, 2, 3, 4] : List ℕ)[r]!

private theorem unroll4 (i : ℕ) :
    OMA.S_oeis_a071283_c2.peirce 4 i =
      expandStream 3 (OMA.S_oeis_a071283_c2.peirce 3) i := rfl

private theorem unroll3 (i : ℕ) :
    OMA.S_oeis_a071283_c2.peirce 3 i =
      expandStream 2 (OMA.S_oeis_a071283_c2.peirce 2) i := rfl

private theorem unroll2 (i : ℕ) :
    OMA.S_oeis_a071283_c2.peirce 2 i =
      expandStream 1 (OMA.S_oeis_a071283_c2.peirce 1) i := rfl

private theorem stream (q r : ℕ) (hr : r < 10) :
    numeratorAt 4 (10 * q + r) = base r + step r * q := by
  interval_cases r
  all_goals simp only [numeratorAt, unroll4, expandStream]
  all_goals try simp (disch := omega) only [if_pos, if_neg]
  all_goals try simp only [unroll3, expandStream]
  all_goals try simp (disch := omega) only [if_pos, if_neg]
  all_goals try simp only [unroll2, expandStream]
  all_goals try simp (disch := omega) only [if_pos, if_neg]
  all_goals
    simp (disch := omega) [OMA.S_oeis_a071283_c2.peirce, base, step,
      List.getElem?_cons_zero, Option.getD_some, if_pos, if_neg] <;>
    omega

private def term (i k : ℕ) : ℕ :=
  if k ≤ i then
    coeffs[k]! * (if (i - k) % 10 = 0 then (i - k) / 10 + 1 else 0)
  else 0

private theorem term_zero (i k : ℕ) (hk : 20 ≤ k) : term i k = 0 := by
  have h : coeffs[k]? = none := List.getElem?_eq_none (by simpa [coeffs] using hk)
  simp [term, List.getElem!_eq_getElem?_getD, h]

private theorem padded (i : ℕ) :
    gfCoeff 10 coeffs i = ∑ k ∈ Finset.range 20, term i k := by
  have he : gfCoeff 10 coeffs i = ∑ k ∈ Finset.range (i + 1), term i k := by
    apply Finset.sum_congr rfl
    intro k hk
    have : k ≤ i := by have := Finset.mem_range.mp hk; omega
    simp [term, this]
  rw [he]
  rcases le_total (i + 1) 20 with h | h
  · apply Finset.sum_subset (Finset.range_mono h)
    intro k _ hk
    have : ¬ k ≤ i := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk
    simp [term, this]
  · symm
    apply Finset.sum_subset (Finset.range_mono h)
    intro k _ hk
    exact term_zero i k (by simpa [Finset.mem_range, not_lt] using hk)

private theorem coefficient (q r : ℕ) (hr : r < 10) :
    gfCoeff 10 coeffs (10 * q + r) = base r + step r * q := by
  rw [padded]
  have hs : ({r, r + 10} : Finset ℕ) ⊆ Finset.range 20 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hsum : (∑ k ∈ ({r, r + 10} : Finset ℕ), term (10 * q + r) k) =
      ∑ k ∈ Finset.range 20, term (10 * q + r) k := by
    apply Finset.sum_subset hs
    intro k hk hn
    have hk' := Finset.mem_range.mp hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    by_cases hki : k ≤ 10 * q + r
    · have hmod : (10 * q + r - k) % 10 ≠ 0 := by omega
      simp [term, hki, hmod]
    · simp [term, hki]
  rw [← hsum, Finset.sum_pair (show r ≠ r + 10 by omega)]
  interval_cases r <;> cases q <;>
    simp (disch := omega) [term, coeffs, base, step, List.getElem?_cons_zero,
      Option.getD_some, if_pos, if_neg] <;>
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a071283_c2.main := by
  have decomp (i : ℕ) : 10 * (i / 10) + i % 10 = i := Nat.div_add_mod i 10
  have rem_lt (i : ℕ) : i % 10 < 10 := Nat.mod_lt _ (by norm_num)
  constructor
  · intro i
    have h0 := stream (i / 10) (i % 10) (rem_lt i)
    have h1 := stream (i / 10 + 1) (i % 10) (rem_lt i)
    have h2 := stream (i / 10 + 2) (i % 10) (rem_lt i)
    rw [decomp] at h0
    rw [show 10 * (i / 10 + 1) + i % 10 = i + 10 by omega] at h1
    rw [show 10 * (i / 10 + 2) + i % 10 = i + 20 by omega] at h2
    rw [h0, h1, h2]
    push_cast
    ring
  · intro i
    change numeratorAt 4 i = gfCoeff 10 coeffs i
    simpa only [decomp] using (stream (i / 10) (i % 10) (rem_lt i)).trans
      (coefficient (i / 10) (i % 10) (rem_lt i)).symm
