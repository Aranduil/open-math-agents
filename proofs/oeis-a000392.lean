import OMAStatements.S_oeis_a000392

-- Statement: @Heart-galaxy. Builds on the incumbent exponent-set description
-- in proof blob 59939d2f2d9f89484443f51c89c4920ca6692319.
-- First proof: Salofe (#8267). Direct split: rdrd111 (abd2a5b).
-- Combines the three inductions of Ixionnyu's version (4060f82).
open Finset OMA.S_oeis_a000392

theorem OMA.solution : type_of% @OMA.S_oeis_a000392.main := by
  rintro (_ | n) hn
  · omega
  clear hn
  suffices S (n+2) = (S (n+1)).image (3*·) ∪ (range (n+2)).image (fun i => 2^i) ∧
      Nat.stirlingSecond (n+3) 2 = ∑ i ∈ range (n+2), 2^i ∧
      Nat.stirlingSecond (n+3) 3 = ∑ x ∈ S (n+1), x from this.2.2
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨s,t,u⟩ := ih
    refine ⟨?_,?_,?_⟩
    · have h : range (n+3) = range (n+2) ∪ (range (n+2)).image Nat.succ := by
        ext (_ | x) <;> simp; omega
      rw [S, h, image_union, image_image]
      conv_lhs => lhs; rw [s]
      simp only [S, image_union, image_image, Function.comp_def, mul_left_comm 2 3, pow_succ' (2:ℕ)]
      grind
    · rw [Nat.stirlingSecond_succ_succ, Nat.stirlingSecond_one_right, sum_range_succ', t]
      simp [pow_succ', ← mul_sum, add_comm]
    · rw [s, sum_union, sum_image (fun _ _ _ _ h => by omega),
        sum_image (Nat.pow_right_injective (by decide : 2 ≤ 2)).injOn, ← mul_sum]
      · rw [Nat.stirlingSecond_succ_succ, t, u]
      · simp only [disjoint_left, mem_image]
        rintro _ ⟨a,_,rfl⟩ ⟨i,_,e⟩
        exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow (e.symm ▸ dvd_mul_right 3 a))
