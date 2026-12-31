import OMAReductions.R_oeis_a331625_R1

-- Step oeis-a331625.R1.H1 (proverK1q).
-- Merge two equal divisor-count factors by concentrating them on one prime base. The argument follows
-- the merged parent proof proofs/oeis-a331625.lean (credit to its authors), shortened.

theorem OMA.solution : OMA.R_oeis_a331625_R1.H1 := by
  rintro n hn ⟨i, j, ne, eq, wide⟩
  let w := n.primeFactorsList.reverse
  have split (f : Fin w.length → ℕ) : f i * f j * ∏ k ∈ {i,j}ᶜ, f k = ∏ k, f k := by
    rw [← Finset.prod_pair ne, Finset.prod_mul_prod_compl]
  have pp := Nat.prime_nth_prime
  have cop (a b : Fin w.length) (h : a ≠ b) (x y : ℕ) :=
    Nat.coprime_pow_primes x y (pp a) (pp b)
      ((Nat.nth_injective Nat.infinite_setOfPred_prime).ne (Fin.val_ne_of_ne h))
  have wi k : (w.get k).Prime := Nat.prime_of_mem_primeFactorsList (List.mem_reverse.mp (w.get_mem k))
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (wi i).one_le
  have hr0 : r ≠ 0 := by have := (wi i).two_le; omega
  let Z := ∏ k ∈ {i,j}ᶜ, Nat.nth Nat.Prime k ^ (w.get k - 1)
  have zp : 0 < Z := Finset.prod_pos fun k _ => pow_pos (pp k).pos _
  refine ⟨Nat.nth Nat.Prime i ^ (r + w.get i * r) * Z, Nat.mul_pos (pow_pos (pp i).pos _) zp, ?_, ?_⟩
  · rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (Nat.Coprime.prod_right fun k hk => cop i k (by simp at hk; tauto) _ _),
      ArithmeticFunction.isMultiplicative_sigma.map_prod _ _ fun a _ b _ h => cop a b h _ _]
    simp only [ArithmeticFunction.sigma_zero_apply_prime_pow (pp _), Nat.sub_add_cancel (wi _).one_le]
    have : ∏ k, w.get k = n := (Fin.prod_univ_getElem w).trans
      ((List.prod_reverse _).trans (Nat.prod_primeFactorsList hn.ne'))
    rw [← split, ← eq] at this
    refine Eq.trans ?_ this
    rw [hr]
    ring
  · show _ < ∏ k : Fin w.length, Nat.nth Nat.Prime k ^ (w.get k - 1)
    rw [← split, ← eq, hr, Nat.add_sub_cancel, pow_add, pow_mul]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left (hr ▸ wide) hr0) (pow_pos (pp i).pos _)) zp
