import OMAReductions.R_oeis_a359945_R1_H1_R1

-- Credit: @artnoage
-- Source: https://oeis.org/A359945
-- Transfer factors from m! to A! one at a time until Wilson's theorem applies.
theorem OMA.solution : OMA.R_oeis_a359945_R1_H1_R1.H1 := by
  intro p A m hp h
  let : Fact p.Prime := ⟨hp⟩
  induction m generalizing A with
  | zero =>
    have e : A = p-1 := by omega
    rw [e,ZMod.wilsons_lemma]
    simp
  | succ m ih =>
    have e : (A:ZMod p) + 1 + ((m:ZMod p)+1) = 0 := by
      have hh := congrArg (fun n : ℕ ↦ (n:ZMod p)) h
      push_cast at hh
      rw [ZMod.natCast_self] at hh
      linear_combination -hh
    have r := ih (A+1) (by omega)
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at r
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ (-1 : ZMod p) (m+1),
      ← r]
    linear_combination (A.factorial : ZMod p) * m.factorial * e
