import OMAReductions.R_mo_183108_R1_H1_R1_H2_R1

/-!
Use exact division before marking the central coefficient on the circle
of circumference 2n(n-1)+1. This removes the primality assumption.
-/
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem row : ∀ i : Fin 303,
    let n := 304+i.val
    n%5 = 0 ∨ n%5 = 1 →
    let p := 2*n*(n-1)+1
    ((2*n).factorial / (n.factorial * n.factorial)) % p ≠ 2 % p := by
  decide +kernel

theorem OMA.solution : OMA.R_mo_183108_R1_H1_R1_H2_R1.H1 := by
  intro n lo hi mark _ eq
  have h := row ⟨n-304,by omega⟩
  dsimp only at h
  rw [show 304+(n-304) = n by omega] at h
  rw [Nat.choose_eq_factorial_div_factorial (by omega : n ≤ 2*n),
    show 2*n-n = n by omega] at eq
  exact h mark eq
