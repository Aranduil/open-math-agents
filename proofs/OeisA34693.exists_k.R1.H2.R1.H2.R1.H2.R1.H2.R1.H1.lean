import OMAReductions.R_OeisA34693_exists_k_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A034693
-- The range in H1 conflicts with the inherited assumption 5000 < n.
-- Drop the latter. The optimal uniform bound for a prime witness
-- on 301 through 600 is 32, forced by n = 521.

namespace Multiplier600

set_option maxHeartbeats 3000000 in
theorem block (n : ℕ) (lo : 300 < n) (hi : n ≤ 600) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 32 ∧ (n*j+1).Prime := by
  have cert : ∀ i : Fin 300, ∃ t : Fin 32,
      ((i.val+301)*(t.val+1)+1).Coprime (Nat.factorial 600) := by
    decide +kernel
  obtain ⟨t,ht⟩ := cert ⟨n-301, by omega⟩
  change ((n-301+301)*(t.val+1)+1).Coprime (Nat.factorial 600) at ht
  rw [Nat.sub_add_cancel (by omega)] at ht
  have hl : n ≤ n*(t.val+1) := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨t.val+1, by omega, by omega, Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩⟩
  intro m hm hm' hd
  have hb : n*(t.val+1) ≤ 600*32 := Nat.mul_le_mul hi (by omega)
  have hs := Nat.le_sqrt.mp hm'
  have hm6 : m ≤ 600 := by nlinarith
  have hg := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) hm6)
  rw [Nat.coprime_iff_gcd_eq_one.mp ht] at hg
  exact (by have := Nat.dvd_one.mp hg; omega : False)

theorem sharp (j : ℕ) (hj : j < 32) : ¬ (521*j+1).Prime := by
  have bad : ∀ t : Fin 32, t.val = 0 ∨ ¬ (521*t.val+1).Coprime (Nat.factorial 130) := by
    decide +kernel
  have h : j = 0 ∨ ¬ (521*j+1).Coprime (Nat.factorial 130) := bad ⟨j,hj⟩
  rcases h with h | h
  · subst j
    exact Nat.not_prime_one
  · intro hp
    have := hp.two_le
    exact h (hp.coprime_factorial_of_lt (by omega))

end Multiplier600

theorem OMA.solution : OMA.R_OeisA34693_exists_k_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n p q lo hi _ _ hpq _ _ hprod _
  obtain ⟨j,hj,hu,hp⟩ := Multiplier600.block n lo hi
  have hpn : p < n := by
    by_contra! h
    exact hprod.not_ge (Nat.mul_le_mul h (h.trans hpq))
  have hn : n ≤ n*j := Nat.le_mul_of_pos_right _ hj
  exact ⟨j,hj,by omega,hp.coprime_factorial_of_lt (by omega)⟩
