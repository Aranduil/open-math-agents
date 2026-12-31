import OMAReductions.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3_H1_R1_H2_R1_H2_R1

-- Credit: @iKzN
theorem OMA.solution : OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hn σ y hy hend
  let f := fun r : ℕ => (r : ℤ) + (1 - 2 * ((r % 2 : ℕ) : ℤ)) * y (r / 2)
  have spec (r : ℕ) (hr : r < n) :
      0 ≤ f r ∧ f r < n ∧ (f r).toNat / 2 = r / 2 := by
    have top : r / 2 = n / 2 → y (r / 2) = 0 := fun h => h.symm ▸ hend
    unfold f
    rcases hy (r / 2) with e | e <;> rw [e] <;> simp only [mul_zero, mul_one] <;> omega
  let g : Fin n → Fin n := fun i =>
    ⟨(f (σ i).val).toNat, by have := spec _ (σ i).isLt; omega⟩
  have hg (i : Fin n) : ((g i).val : ℤ) = f (σ i).val :=
    Int.toNat_of_nonneg (spec _ (σ i).isLt).1
  have inj : Function.Injective g := by
    intro i k h
    have e := congrArg Fin.val h
    have b : (σ i).val / 2 = (σ k).val / 2 :=
      (spec _ (σ i).isLt).2.2.symm.trans (by
        change (g i).val / 2 = _
        rw [e]
        exact (spec _ (σ k).isLt).2.2)
    have a := hg i
    rw [h, hg k] at a
    apply σ.injective
    apply Fin.ext
    unfold f at a
    rw [b] at a
    rcases hy ((σ k).val / 2) with z | z <;> rw [z] at a <;>
      simp only [mul_zero, mul_one] at a <;> omega
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj), hg⟩
