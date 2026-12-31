import OMAStatements.S_oeis_a114888

/-!
A114888: finite fibres for the largest repeated prime power.
Inspired by the repeated-core observation of @wzwzwz9394 on the desk
and the squarefree argument of @Value-DD in R1.

H2 (proved below) gives an effective cutoff even without either
prime-sum condition. The key is to trace the largest prime back just
one step through the divisor sum. H1, the uniform bound on repeated
prime powers for terms of the sequence, remains open.
-/

namespace OMA.R_oeis_a114888_R2
open ArithmeticFunction Finset OMA.S_oeis_a114888
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, 1 ≤ n → n ∣ σ 1 n → sopfr n ∣ n → sopf n ∣ n →
    ∀ q ∈ n.primeFactors, 2 ≤ n.factorization q → q ^ n.factorization q ≤ B

def H2 : Prop :=
  ∀ B n : ℕ, 1 ≤ n → n ∣ σ 1 n →
    (∀ q ∈ n.primeFactors, 2 ≤ n.factorization q → q ^ n.factorization q ≤ B) →
    let M := 3 + B + (range (B+1)).sup (fun m => σ 1 m)
    n ≤ M ^ (M+1)

theorem H2_holds : H2 := by
  intro B n hn hd bound M
  have nz : n ≠ 0 := by omega
  have low : 3+B ≤ M := Nat.le_add_right _ _
  have support : n.primeFactors ⊆ range (M+1) := by
    intro r hr
    obtain ⟨p,hp,maxp⟩ := exists_max_image n.primeFactors id ⟨r,hr⟩
    have rp : r ≤ p := maxp r hr
    have prime := Nat.prime_of_mem_primeFactors hp
    apply mem_range.mpr
    by_cases small : p ≤ 3
    · omega
    have dv := (Nat.dvd_of_mem_primeFactors hp).trans hd
    rw [IsMultiplicative.multiplicative_factorization (σ 1) isMultiplicative_sigma nz,
      Finsupp.prod, Nat.support_factorization] at dv
    obtain ⟨q,hq,d⟩ := (Prime.dvd_finsetProd_iff prime.prime
      (fun q => σ 1 (q ^ n.factorization q))).mp dv
    have qp : q ≤ p := maxp q hq
    have pr := Nat.prime_of_mem_primeFactors hq
    by_cases big : 2 ≤ n.factorization q
    · have l := Nat.le_of_dvd (sigma_pos 1 _ (pow_ne_zero _ pr.ne_zero)) d
      have u := Finset.le_sup (f := fun m => σ 1 m)
        (mem_range.mpr (Nat.lt_succ_of_le (bound q hq big)))
      exact Nat.lt_succ_of_le (rp.trans (l.trans (u.trans (Nat.le_add_left _ (3+B)))))
    have pos : n.factorization q ≠ 0 := Finsupp.mem_support_iff.mp
      (by rw [Nat.support_factorization]; exact hq)
    rw [show n.factorization q = 1 by omega, pow_one, sigma_one_apply,
      Nat.Prime.sum_divisors pr] at d
    have pl := Nat.le_of_dvd (by omega) d
    have ne : q ≠ p := by
      rintro rfl
      exact pr.not_dvd_one ((Nat.dvd_add_right (dvd_refl q)).mp d)
    rcases prime.eq_two_or_odd with h|h <;> rcases pr.eq_two_or_odd with g|g <;> omega
  have c := card_le_card support
  rw [card_range] at c
  calc
    n = ∏ q ∈ n.primeFactors, q ^ n.factorization q := by
      simpa only [Finsupp.prod, Nat.support_factorization] using
        (Nat.prod_factorization_pow_eq_self nz).symm
    _ ≤ ∏ _q ∈ n.primeFactors, M := by
      apply Finset.prod_le_prod (by intros; omega)
      intro q hq
      have l := mem_range.mp (support hq)
      by_cases b : 2 ≤ n.factorization q
      · exact (bound q hq b).trans (by omega)
      have ub : n.factorization q ≤ 1 := by omega
      interval_cases n.factorization q <;> simp <;> omega
    _ ≤ M ^ (M+1) := by
      rw [prod_const]
      exact Nat.pow_le_pow_right (by omega) c

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a114888.main := by
  rintro ⟨B,h⟩ cut
  refine (Set.finite_Iic ((3+B+(range (B+1)).sup (fun m => σ 1 m)) ^
    (3+B+(range (B+1)).sup (fun m => σ 1 m)+1))).subset ?_
  rintro n ⟨hn,hd,hb,ha⟩
  exact cut B n hn hd (h n hn hd hb ha)

end OMA.R_oeis_a114888_R2
