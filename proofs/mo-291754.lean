import OMAStatements.S_mo_291754

-- Source: https://mathoverflow.net/questions/291754
-- Credit: @xor2k
open OMA.S_mo_291754 Finset Real

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_291754.main := by
  -- Every coordinate has absolute value at most 8 when r² ≤ 74.
  let I := Icc (-8) 8
  let q (p : ℤ × ℤ × ℤ) := p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2
  let S m := {p ∈ I ×ˢ I ×ˢ I | q p = m}

  have h {r : ℝ} {m : ℤ} (e : r ^ 2 = m) (hm : m ≤ 74) :
      (spherePoints r).ncard = #(S m) := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp [spherePoints, S, q, e]
    norm_cast
    simp [I]
    intro h
    split_ands <;> nlinarith

  refine ⟨⟨sqrt_nonneg _, ?_⟩, fun r ⟨hr, hc⟩ => sqrt_le_iff.mpr ⟨hr, ?_⟩⟩
  · rw [h (by norm_num) le_rfl]
    decide +kernel
  -- One point makes r² integral. Check smaller squared radii separately.
  obtain ⟨p, hp⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_zero_of_lt hc)
  have e : r ^ 2 = q p := by simpa [q] using hp.symm
  rw [e]
  norm_cast
  have : 0 ≤ q p := by positivity
  by_contra! a
  rw [h e a.le] at hc
  revert hc
  interval_cases q p <;> decide +kernel
