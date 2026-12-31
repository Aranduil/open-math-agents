import OMAReductions.R_oeis_a155764_R1
open OMA.S_oeis_a155764
namespace PrimeOffsets

theorem beat (m d : ℕ) (pair : (m-d).Prime ∧ (m+d).Prime)
    (least : ∀ k : Fin d, ¬ ((m-k.val).Prime ∧ (m+k.val).Prime))
    (i : ℕ) (small : ∃ k : Fin d, (i-k.val).Prime ∧ (i+k.val).Prime) :
    A047160 i < A047160 m := by
  classical
  obtain ⟨k,hk⟩ := small
  have hi : ∃ j : ℕ, (i-j).Prime ∧ (i+j).Prime := ⟨k.val,hk⟩
  have hm : ∃ j : ℕ, (m-j).Prime ∧ (m+j).Prime := ⟨d,pair⟩
  have lower : d ≤ Nat.find hm := by
    by_contra! h
    exact least ⟨Nat.find hm,h⟩ (Nat.find_spec hm)
  have upper : Nat.find hi ≤ k.val := Nat.find_min' hi hk
  unfold A047160
  rw [dif_pos hi,dif_pos hm]
  exact_mod_cast lt_of_lt_of_le (lt_of_le_of_lt upper k.isLt) lower

theorem segment (m d b : ℕ) (pair : (m-d).Prime ∧ (m+d).Prime)
    (least : ∀ k : Fin d, ¬ ((m-k.val).Prime ∧ (m+k.val).Prime))
    (table : ∀ i : Fin b, 2 ≤ i.val → ∃ k : Fin d,
      (i.val-k.val).Prime ∧ (i.val+k.val).Prime) :
    ∀ i : ℕ, 2 ≤ i → i < b → A047160 i < A047160 m := by
  intro i hi hb
  exact beat m d pair least i (table ⟨i,hb⟩ hi)

end PrimeOffsets
open PrimeOffsets

theorem OMA.solution : OMA.R_oeis_a155764_R1.H3 := by
  refine ⟨⟨le_rfl,fun i hi h => (h.not_ge hi).elim⟩,⟨by decide,?_⟩,
    ⟨by decide,?_⟩,⟨by decide,?_⟩,?_⟩
  · exact segment 4 1 4 (by decide) (by decide) (by decide +kernel)
  · exact segment 8 3 8 (by decide) (by decide) (by decide +kernel)
  · exact segment 22 9 22 (by decide) (by decide) (by decide +kernel)
  · intro i hi hb
    exact segment 46 15 23 (by decide) (by decide +kernel) (by decide +kernel) i hi
      (Nat.lt_succ_of_le hb)
