import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1

open Finset in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1.H1 := by
  intro p d hp
  induction d with
  | zero => simp
  | succ d ih =>
    refine (card_le_card_of_injOn (fun c => (c / p, c % p))
      (t := ((range (p ^ d)).filter fun c => ∀ r ∈ range d, 2 * ((c / p ^ r) % p) < p) ×ˢ
        range ((p + 1) / 2)) (fun c hc => ?_) fun a _ b _ h => ?_).trans ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 hc
      have h0 := h2 0 (by simp)
      rw [pow_zero, Nat.div_one] at h0
      refine mem_product.2 ⟨mem_filter.2 ⟨mem_range.2 ((Nat.div_lt_iff_lt_mul (by omega)).2
        (by rw [← pow_succ]; exact mem_range.1 h1)), fun r hr => ?_⟩,
        mem_range.2 (show c % p < (p + 1) / 2 by omega)⟩
      have := h2 (r + 1) (by simp at hr ⊢; omega)
      rwa [pow_succ', ← Nat.div_div_eq_div_mul] at this
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      rw [← Nat.div_add_mod a p, ← Nat.div_add_mod b p, h1, h2]
    · rw [card_product, card_range, pow_succ]
      exact Nat.mul_le_mul_right _ ih
