import OMAStatements.S_mo_459853

-- Source: https://mathoverflow.net/questions/459853
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b29896391d78046159de074f5e844d0790a26131/proofs/mo-459853.lean
-- Collision screens for polynomial paths on the complex affine line.

open OMA.S_mo_459853 Polynomial Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_459853.main := by
  intro n x hx
  have mono : ∀ (a b : ℕ) (i j : Fin n), a ≤ b → Close x b i j → Close x a i j :=
    fun a b i j h c => dvd_trans (pow_dvd_pow X h) c
  have eqv : ∀ k, Equivalence (Close x k) := by
    intro k
    refine ⟨fun i => by simp [Close], fun {i j} h => ?_, fun {i j l} h h' => ?_⟩
    · unfold Close at h ⊢; rw [← dvd_neg, neg_sub]; exact h
    · unfold Close at h h' ⊢
      have := dvd_add h h'
      rwa [sub_add_sub_cancel] at this
  have sep : ∃ N, ∀ i j, Close x N i j → i = j := by
    refine ⟨(Finset.univ.sup fun p : Fin n × Fin n => (x p.1 - x p.2).natDegree) + 1, ?_⟩
    intro i j h
    apply hx
    by_contra ne
    have d := natDegree_le_of_dvd h (sub_ne_zero.2 ne)
    rw [natDegree_X_pow] at d
    have := Finset.le_sup (f := fun p : Fin n × Fin n => (x p.1 - x p.2).natDegree)
      (Finset.mem_univ (i, j))
    simp only at this
    omega
  have zero : ∀ i j, Close x 0 i j := fun i j => by simp [Close]
  refine ⟨⟨eqv, zero, fun k i j h => mono k _ i j (Nat.le_succ k) h, sep⟩, ?_, ?_, ?_, ?_⟩
  · intro k b i j hi hj
    have hij : Close x k i j := (eqv k).trans ((eqv k).symm hi) hj
    -- The two paths already agree in all degrees below k.
    rw [Close, X_pow_dvd_iff] at hij
    rw [Close, X_pow_dvd_iff, Nat.forall_lt_succ_right, and_iff_right hij]
    simp [screen, coeff_sub, sub_eq_zero, sub_left_inj]
  · intro k b c i
    unfold screen
    rw [← coeff_sub]; congr 1; ring
  · intro k b i h
    have hd : X ^ k ∣ x i - x b := (eqv k).symm h
    obtain ⟨q, hq⟩ := hd
    have val : screen x k b i = q.eval 0 := by
      unfold screen
      rw [hq, ← coeff_zero_eq_eval_zero]
      simpa using coeff_X_pow_mul q k 0
    rw [val]
    refine ((q.continuous.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have : t ^ k ≠ 0 := pow_ne_zero _ ht
    rw [hq, eval_mul, eval_pow, eval_X, mul_div_cancel_left₀ _ this]
  · intro S hS
    classical
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hS
    obtain ⟨N, hN⟩ := sep
    have ex : ∃ m, ∃ i ∈ S, ∃ j ∈ S, ¬ Close x m i j :=
      ⟨N, a, ha, b, hb, fun h => hab (hN _ _ h)⟩
    -- The first order where any pair separates is the successor of the last common order.
    have m0 : Nat.find ex ≠ 0 := by
      intro h
      obtain ⟨i, _, j, _, c⟩ := (Nat.find_eq_zero ex).mp h
      exact c (zero i j)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero m0
    have least := (Nat.find_eq_iff ex).mp hk
    refine ⟨k, ⟨?_, least.1⟩, ?_⟩
    · intro i hi j hj
      by_contra c
      exact least.2 k (Nat.lt_succ_self k) ⟨i, hi, j, hj, c⟩
    · rintro m ⟨am, split⟩
      suffices Nat.find ex = m + 1 by omega
      refine (Nat.find_eq_iff ex).mpr ⟨split, ?_⟩
      rintro r hr ⟨i, hi, j, hj, c⟩
      exact c (mono r m i j (Nat.le_of_lt_succ hr) (am i hi j hj))
