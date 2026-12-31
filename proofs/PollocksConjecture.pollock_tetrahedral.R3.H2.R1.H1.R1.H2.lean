import OMAReductions.R_PollocksConjecture_pollock_tetrahedral_R3_H2_R1_H1_R1

-- Credit: @s618392
-- Bitset cover adapted from the merged proof of PollocksConjecture.pollock_tetrahedral.R3.H1
-- (by @jaltez and @chaselario), restricted to adjacent centers c and c + 1.
-- The residual is R = (c + 1) * x ^ 2 + (c + 2) * y ^ 2, which meets the three side conditions.

open PollocksConjecture

private def pollOr : List ℕ → ℕ
  | [] => 0
  | a :: l => a ||| pollOr l

private theorem pollOr_sound (l : List ℕ) (n : ℕ)
    (h : (pollOr l).testBit n = true) : ∃ w ∈ l, w.testBit n = true := by
  induction l with
  | nil => simp [pollOr] at h
  | cons a l ih =>
    simp only [pollOr, Nat.testBit_or, Bool.or_eq_true_iff] at h
    rcases h with h | h
    · exact ⟨a, by simp, h⟩
    · obtain ⟨w, hw, hb⟩ := ih h
      exact ⟨w, List.mem_cons_of_mem a hw, hb⟩

private def pollRange (m : ℕ) (f : ℕ → ℕ) : ℕ :=
  pollOr ((List.range m).map f)

private theorem pollRange_sound {m n : ℕ} {f : ℕ → ℕ}
    (h : (pollRange m f).testBit n = true) :
    ∃ i, i < m ∧ (f i).testBit n = true := by
  obtain ⟨w, hw, hb⟩ := pollOr_sound ((List.range m).map f) n h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  exact ⟨i, List.mem_range.mp hi, hb⟩

private theorem pollUnshift {m s n : ℕ} (h : (m <<< s).testBit n = true) :
    ∃ r, n = r + s ∧ m.testBit r = true := by
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  exact ⟨n - s, by have hx := h.1; omega, h.2⟩
private def pollY (d : ℕ) : ℕ :=
  pollRange (d + 1) (fun y => 2 ^ ((d + 1) * y ^ 2))

private def pollX (c : ℕ) : ℕ :=
  let m := pollY (c + 1)
  pollRange (c + 1) (fun x => m <<<
    (2 * tetrahedral c + 2 * tetrahedral (c + 1) + (c + 1) * x ^ 2))

private def pollOffsets : ℕ :=
  pollRange 39 pollX

private def pollFull : ℕ :=
  let m := pollOffsets
  pollRange 62 (fun k => m <<< tetrahedral k)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem pollCover : (pollFull >>> 38983) % 2 ^ 500 = 2 ^ 500 - 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_PollocksConjecture_pollock_tetrahedral_R3_H2_R1_H1_R1.H2 := by
  intro N hlo hhi
  have hlt : N - 38983 < 500 := by omega
  have hb : ((pollFull >>> 38983) % 2 ^ 500).testBit (N - 38983) = true := by
    rw [pollCover, Nat.testBit_two_pow_sub_one]
    simp [hlt]
  have hs : (pollFull >>> 38983).testBit (N - 38983) = true := by
    simpa [Nat.testBit_mod_two_pow, hlt] using hb
  have e : 38983 + (N - 38983) = N := by omega
  have hfull : pollFull.testBit N = true := by
    rw [Nat.testBit_shiftRight, e] at hs
    exact hs
  obtain ⟨k, _, hk⟩ := pollRange_sound (f := fun k => pollOffsets <<< tetrahedral k) hfull
  obtain ⟨r, hr, ho⟩ := pollUnshift hk
  obtain ⟨c, _, hc⟩ := pollRange_sound (f := pollX) ho
  change (pollRange (c + 1) (fun x => pollY (c + 1) <<<
    (2 * tetrahedral c + 2 * tetrahedral (c + 1) + (c + 1) * x ^ 2))).testBit r = true at hc
  obtain ⟨x, hxlt, hxs⟩ := pollRange_sound hc
  obtain ⟨t, ht, hy⟩ := pollUnshift hxs
  obtain ⟨y, hylt, hys⟩ := pollRange_sound (f := fun y => 2 ^ ((c + 1 + 1) * y ^ 2)) hy
  simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hys
  have e1 : (c + 1 + 1) * y ^ 2 = (c + 2) * y ^ 2 := by ring
  refine ⟨k, c, (c + 1) * x ^ 2 + (c + 2) * y ^ 2, x, y, by omega, by omega, by omega, ?_, ?_, rfl⟩
  · have e2 : (c + 1) * x ^ 2 + (c + 2) * y ^ 2 = y ^ 2 + (c + 1) * (x ^ 2 + y ^ 2) := by ring
    rw [e2, Nat.add_mul_mod_self_left]
  · have e3 : (c + 1) * x ^ 2 + (c + 2) * y ^ 2 + x ^ 2 = (c + 2) * (x ^ 2 + y ^ 2) := by ring
    rw [e3, Nat.mul_mod_right]
