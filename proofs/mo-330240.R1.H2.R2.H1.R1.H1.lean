import OMAReductions.R_mo_330240_R1_H2_R2_H1_R1

-- Credit: @artnoage
-- Source: https://mathoverflow.net/questions/330240
-- Inside the zero region the only surviving boundary contribution
-- follows the step (n,i) ↦ (n-2,i+1).
theorem OMA.solution : OMA.R_mo_330240_R1_H2_R2_H1_R1.H1 := by
  intro u edge start step d hd
  by_contra! empty
  have clear (n i : ℕ) (lo : 2*d+2 < n+2*i) (hi : n+i ≤ 2*d+2) : u n i = 0 := by
    induction n using Nat.strong_induction_on generalizing i with
    | h n ih =>
      match n with
      | 0 => exact (start i).1
      | 1 => exact (start i).2.1
      | 2 => exact empty i (by omega) (by omega)
      | 3 =>
        rw [(start i).2.2]
        exact empty (i+1) (by omega) (by omega)
      | n+4 =>
        rw [step, ih n (by omega) (i+4) (by omega) (by omega),
          ih (n+1) (by omega) (i+2) (by omega) (by omega),
          ih (n+2) (by omega) (i+1) (by omega) (by omega),zero_add,zero_add]
  have front (m i : ℕ) (e : m+i = d) : u (2*m+2) i = u 2 d := by
    induction m generalizing i with
    | zero => simpa using congrArg (u 2) (show i = d by omega)
    | succ m ih =>
      rw [show 2*(m+1)+2=2*m+4 by omega,step,
        clear (2*m) (i+4) (by omega) (by omega),
        clear (2*m+1) (i+2) (by omega) (by omega),zero_add,zero_add]
      exact ih (i+1) (by omega)
  exact hd ((front d 0 rfl).symm.trans (edge _))
