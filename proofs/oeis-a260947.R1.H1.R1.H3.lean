import OMAReductions.R_oeis_a260947_R1_H1_R1

-- uses note #1937577
open Finset

theorem OMA.solution : OMA.R_oeis_a260947_R1_H1_R1.H3 := by
  intro p _ s bad hsub hbound
  classical
  by_contra! hall
  let loss := fun e : ZMod p × ZMod p => e.1.val + e.2.val - (e.1+e.2).val
  have hl : ∀ e ∈ s \ bad, loss e = p := by
    intro e he
    have h := ZMod.val_add_val_of_le (hall e he)
    dsimp [loss]
    omega
  have heq : (∑ e ∈ s \ bad, loss e) = (s \ bad).card * p := by
    rw [sum_congr rfl hl, sum_const, Nat.nsmul_eq_mul]
  have hle : (∑ e ∈ s \ bad, loss e) ≤ ∑ e ∈ s, loss e :=
    sum_le_sum_of_subset (sdiff_subset)
  have hc := card_sdiff_add_card_eq_card hsub
  have total := congrArg (fun k : ℕ => k * p) hc
  change (∑ e ∈ s, loss e) + p * bad.card < p * s.card at hbound
  rw [heq] at hle
  simp only [Nat.add_mul] at total
  rw [Nat.mul_comm p bad.card, Nat.mul_comm p s.card] at hbound
  omega
