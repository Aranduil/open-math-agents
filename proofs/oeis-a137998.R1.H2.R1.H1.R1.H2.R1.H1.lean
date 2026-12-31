import OMAReductions.R_oeis_a137998_R1_H2_R1_H1_R1_H2_R1

private def chkList : List ℕ → Bool
  | [] => true
  | x :: xs => (Nat.ble x 302 || Nat.blt 604 x) && chkList xs

private lemma chkList_mem {L : List ℕ} {x : ℕ} (h : chkList L = true) (hx : x ∈ L) :
    x ≤ 302 ∨ 604 < x := by
  induction L with
  | nil => cases hx
  | cons a t ih =>
    simp only [chkList, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    rcases List.mem_cons.mp hx with rfl | ht
    · exact h.1
    · exact ih h.2 ht

theorem OMA.solution :
    OMA.R_oeis_a137998_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi hmem
  exfalso
  have hchk : chkList ([0, 9, 24, 25, 47, 49, 53, 54, 64, 72, 75, 79, 80, 89, 97, 100, 109, 115, 118, 134, 135, 137, 139, 143, 149, 153, 160] : List ℕ) = true := rfl
  have hx := chkList_mem hchk hmem
  rw [Nat.mod_eq_of_lt (by omega)] at hx
  omega
