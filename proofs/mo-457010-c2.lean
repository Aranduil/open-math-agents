import OMAStatements.S_mo_457010_c2

open OMA.S_mo_457010_c2

theorem OMA.solution : type_of% @OMA.S_mo_457010_c2.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    rw [Finset.sum_range_succ']
    simp
  · intro p hp x hx
    letI : Fact p.Prime := ⟨hp⟩
    have hd : orderOf x ∣ p - 1 :=
      orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx)
    refine ⟨hd, ?_⟩
    let a := orderOf x
    let f := fun k : ℕ => x ^ (k ^ 2)
    have hperiod : Function.Periodic f a := by
      intro k
      change x ^ ((k + a) ^ 2) = x ^ (k ^ 2)
      rw [show (k + a) ^ 2 = k ^ 2 + a * (2 * k + a) by ring,
        pow_add, pow_mul, pow_orderOf_eq_one, one_pow, mul_one]
    have hsum (n : ℕ) : ∑ k ∈ Finset.range (n * a), f k =
        (n : ZMod p) * ∑ k ∈ Finset.range a, f k := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        rw [Nat.add_comm]
        exact hperiod.nsmul n k
    have hpp := hp.pos
    have hp' : p = (p - 1) + 1 := by omega
    have ha : (p - 1) / a * a = p - 1 := Nat.div_mul_cancel hd
    change (∑ k ∈ Finset.range p, f k) =
      1 + (((p - 1) / a : ℕ) : ZMod p) * (∑ k ∈ Finset.range a, f k)
    calc
      ∑ k ∈ Finset.range p, f k =
          (∑ k ∈ Finset.range (p - 1), f k) + f (p - 1) := by
            exact (congrArg (fun n => ∑ k ∈ Finset.range n, f k) hp').trans
              (Finset.sum_range_succ f (p - 1))
      _ = (∑ k ∈ Finset.range ((p - 1) / a * a), f k) + f ((p - 1) / a * a) := by
        rw [ha]
      _ = _ := by
        rw [hsum]
        have hf : f ((p - 1) / a * a) = 1 := by
          simpa [f] using hperiod.nsmul ((p - 1) / a) 0
        rw [hf, add_comm]
  · intro m hm ζ hζ
    let d := m / 2
    have hmd : m = d + d := by dsimp [d]; omega
    have hd : d % 2 = 1 := by dsimp [d]; omega
    have hdlt : d < m := by omega
    have hsq : (ζ ^ d) ^ 2 = 1 := by
      rw [← pow_mul, show d * 2 = m by omega, hζ.pow_eq_one]
    have hn : ζ ^ d ≠ 1 := by
      intro he
      have hdiv := hζ.dvd_of_pow_eq_one d he
      have hdpos : 0 < d := by omega
      exact (not_le_of_gt hdlt) (Nat.le_of_dvd hdpos hdiv)
    have hneg : ζ ^ d = -1 := by
      have hz : (ζ ^ d - 1) * (ζ ^ d + 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp hz with hz | hz
      · exact (hn (sub_eq_zero.mp hz)).elim
      · linear_combination hz
    have hshift (k : ℕ) : ζ ^ ((d + k) ^ 2) = -(ζ ^ (k ^ 2)) := by
      rw [show (d + k) ^ 2 = k ^ 2 + d * (2 * k + d) by ring,
        pow_add, pow_mul, hneg]
      have hs : (-1 : ℂ) ^ (2 * k + d) = -1 := by
        rw [show 2 * k + d = 2 * (k + d / 2) + 1 by omega, pow_succ, pow_mul]
        norm_num
      rw [hs, mul_neg_one]
    rw [hmd, Finset.sum_range_add]
    simp_rw [hshift, Finset.sum_neg_distrib, add_neg_cancel]
  · decide
