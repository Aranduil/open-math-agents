import OMAStatements.S_oeis_a221464

-- The first entry is fixed. Record the first and last differences
-- and record the two central values relative to the second entry.
open OMA.S_oeis_a221464 PowerSeries Finset

theorem cond_iff {n : ℕ} (x : Fin 5 → Fin (n + 1)) :
    (x 0 = 0 ∧ ∀ i : Fin 5, ∃ j : Fin 5, (j.val + 1 = i.val ∨ i.val + 1 = j.val) ∧ x i ≠ x j) ↔
    (x 0 = 0 ∧ x 1 ≠ 0 ∧ x 3 ≠ x 4 ∧ ¬(x 2 = x 1 ∧ x 2 = x 3)) := by
  simp [Fin.forall_fin_succ,Fin.exists_fin_succ]
  grind

lemma formula (n : ℕ) : a n = n * (n * (n+2) * n) := by
  have hsq : (n+1)*(n+1)-1 = n*(n+2) := by
    rw [show (n+1)*(n+1)=n*(n+2)+1 by ring,Nat.add_sub_cancel]
  trans #((univ.erase (0 : Fin (n+1))) ×ˢ
    ((univ.erase ((0,0) : Fin (n+1) × Fin (n+1))) ×ˢ univ.erase (0 : Fin (n+1))))
  · unfold a
    refine card_nbij'
      (fun x => (x 1, (x 2-x 1,x 3-x 1), x 4-x 3))
      (fun p => ![0,p.1,p.2.1.1+p.1,p.2.1.2+p.1,p.2.2+(p.2.1.2+p.1)]) ?_ ?_ ?_ ?_
    · intro x hx
      simp [cond_iff,sub_eq_zero] at *
      grind
    · rintro ⟨b,⟨u,v⟩,w⟩ h
      simp [cond_iff] at *
      grind
    · intro x hx
      have h := (mem_filter.mp hx).2.1
      funext i
      fin_cases i <;> simp [h]
    · rintro ⟨b,⟨u,v⟩,w⟩ _
      simp
  simp [card_erase_of_mem,hsq]

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a221464.main := by
  have e := formula
  generalize a = f at *
  constructor
  · intro n h
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' h
    simp [e]
    ring
  rw [mul_comm]
  ring_nf
  ext (_|_|_|_|_|n) <;>
    simp [-eq_intCast,← map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',e] <;> ring
