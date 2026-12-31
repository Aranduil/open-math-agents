import OMAReductions.R_Erdos647_erdos_647_R5

/-
# Proof of H1 for Erdos647.erdos_647.R5

We prove `(σ 0 m) ^ 4 ≤ 9 ^ 4 * m` prime by prime, entirely in `ℕ`: each prime `p` has an
exponent `e647K p` at which `(a + 1) ^ 4 / p ^ a` is largest.
-/

def e647K (p : ℕ) : ℕ :=
  if p = 2 then 5 else if p = 3 then 3 else if p = 5 then 2
  else if p = 7 ∨ p = 11 ∨ p = 13 then 1 else 0

lemma e647_max {p k : ℕ} (h : (k + 2) ^ 4 ≤ p * (k + 1) ^ 4)
    (h0 : ∀ b < k, (b + 1) ^ 4 * p ^ k ≤ (k + 1) ^ 4 * p ^ b) (a : ℕ) :
    (a + 1) ^ 4 * p ^ k ≤ (k + 1) ^ 4 * p ^ a := by
  have up : ∀ n, (k + n + 1) ^ 4 ≤ (k + 1) ^ 4 * p ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (Nat.add_one_pos k) 4)
      calc _ = ((k + n + 2) * (k + 1)) ^ 4 := by ring
        _ ≤ ((k + n + 1) * (k + 2)) ^ 4 := Nat.pow_le_pow_left (by nlinarith) 4
        _ = (k + n + 1) ^ 4 * (k + 2) ^ 4 := mul_pow ..
        _ ≤ (k + 1) ^ 4 * p ^ n * (p * (k + 1) ^ 4) := Nat.mul_le_mul ih h
        _ = _ := by ring
  rcases lt_or_ge a k with ha | ha
  · exact h0 a ha
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ha
  exact (Nat.mul_le_mul_right _ (up n)).trans_eq (by ring)

lemma e647_bound {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a + 1) ^ 4 * p ^ e647K p ≤ (e647K p + 1) ^ 4 * p ^ a := by
  by_cases h : p < 17
  · interval_cases p <;> first | exact e647_max (by decide) (by decide) a | norm_num at hp
  · rw [show e647K p = 0 by unfold e647K; split_ifs <;> omega]
    exact e647_max (by omega) (by omega) a

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R5.H1 :=
by
  intro m
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  let S : Finset ℕ := {2, 3, 5, 7, 11, 13}
  let s := m.primeFactors ∪ S
  have hS : ∀ p ∈ S, p.Prime := by decide
  rw [ArithmeticFunction.sigma_zero_apply, Nat.card_divisors hm0,
    Finset.prod_subset (show m.primeFactors ⊆ s from Finset.subset_union_left) fun p _ hp => by
      simpa [← Nat.support_factorization] using hp]
  have hm : ∏ p ∈ s, p ^ m.factorization p = m :=
    (Finsupp.prod_of_support_subset _ (by simp [s]) _ fun _ _ => pow_zero _).symm.trans
      (Nat.prod_factorization_pow_eq_self hm0)
  have h := Finset.prod_le_prod' (s := s) fun p hp => e647_bound
    ((Finset.mem_union.1 hp).elim Nat.prime_of_mem_primeFactors (hS p)) (m.factorization p)
  have e1 : ∏ p ∈ S, p ^ e647K p = ∏ p ∈ s, p ^ e647K p :=
    Finset.prod_subset Finset.subset_union_right fun p _ h => by simp_all [e647K, S]
  have e2 : ∏ p ∈ S, (e647K p + 1) = ∏ p ∈ s, (e647K p + 1) :=
    Finset.prod_subset Finset.subset_union_right fun p _ h => by simp_all [e647K, S]
  simp only [Finset.prod_mul_distrib, Finset.prod_pow, hm, ← e1, ← e2] at h
  simp [S, e647K, Finset.prod_insert] at h
  omega
