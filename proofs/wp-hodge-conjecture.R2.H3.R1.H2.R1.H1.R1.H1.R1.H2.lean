import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1

-- Step wp-hodge-conjecture.R2.H3.R1.H2.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction wp-hodge-conjecture.R2.H3.R1.H2.R1.H1.R1.H1.R1
-- Credit: @Zihanbubu
-- Step formulated by @drdedge in #405021. Taking a common denominator over the finite face set.

set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  classical
  intro S F _ m face E u bad sol
  obtain ⟨φ,hφ⟩ := sol
  let D := ∏ x : F, (φ x).den
  have hD : 0 < D := Finset.prod_pos fun x _ => (φ x).den_pos
  have clear (x : F) : ∃ a : ℤ, (a : ℚ) = (D : ℚ) * φ x := by
    have dvd : (φ x).den ∣ D := Finset.dvd_prod_of_mem (fun y => (φ y).den) (Finset.mem_univ x)
    obtain ⟨k,hk⟩ := dvd
    have e : (φ x).num = φ x * ((φ x).den : ℚ) :=
      (div_eq_iff (by exact_mod_cast (φ x).den_ne_zero)).mp (φ x).num_div_den
    refine ⟨(φ x).num * k, ?_⟩
    rw [Int.cast_mul, Int.cast_natCast, hk, Nat.cast_mul, e]
    ring
  choose a ha using clear
  have eqn (s) (hs : s ∈ E) :
      ∑ h, (-1 : ℤ)^h.val * a (face s h) = D * u s := by
    apply (Int.cast_injective (α := ℚ))
    push_cast
    rw [← hφ s hs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by rw [ha]; ring
  obtain ⟨p,hp,hbig,hno⟩ := bad D
  let : Fact p.Prime := ⟨hp⟩
  have hd : (D : ZMod p) ≠ 0 := by
    intro hz
    exact (not_le_of_gt hbig) (Nat.le_of_dvd hD ((ZMod.natCast_eq_zero_iff D p).mp hz))
  apply hno
  refine ⟨fun x => (a x : ZMod p) / D, fun s hs => ?_⟩
  simp only [← mul_div_assoc, ← Finset.sum_div]
  apply (div_eq_iff hd).mpr
  have h := congrArg (Int.cast : ℤ → ZMod p) (eqn s hs)
  push_cast at h
  rw [h, mul_comm]
