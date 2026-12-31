import OMAReductions.R_oeis_a333512_R1_H2_R1_H2_R1

/-!
Five digits force the base to be at most four. In this interval even
the first two consecutive bases cannot both give palindromes.
-/
private def mirrorAt (n b : ℕ) : Prop :=
  (Nat.digits b n).reverse = Nat.digits b n

private instance (n b : ℕ) : Decidable (mirrorAt n b) := by
  unfold mirrorAt
  infer_instance

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 6000 in
private theorem pairs : ∀ j : Fin 300, ∀ i : Fin 3,
    ¬ (mirrorAt (301+j.val) (2+i.val) ∧ mirrorAt (301+j.val) (2+i.val+1)) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a333512_R1_H2_R1_H2_R1.H1 := by
  intro n b lo hi _ two many _ _ _ pal
  have cut : b^4 ≤ n :=
    (Nat.lt_digits_length_iff (by omega : 1 < b) n).mp many
  have small : b < 5 := by
    by_contra! e
    have a := Nat.pow_le_pow_left e 4
    omega
  have r := pairs ⟨n-301,by omega⟩ ⟨b-2,by omega⟩
  change ¬ (mirrorAt (301+(n-301)) (2+(b-2)) ∧
    mirrorAt (301+(n-301)) (2+(b-2)+1)) at r
  rw [show 301+(n-301) = n by omega,show 2+(b-2) = b by omega] at r
  exact r ⟨pal 0 (by decide),pal 1 (by decide)⟩
