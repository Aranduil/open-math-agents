import OMAReductions.R_oeis_a228947_R1_H3_R1_H1_R1

-- Reduction oeis-a228947.R1.H3.R1.H1.R1.H1.R2 of step oeis-a228947.R1.H3.R1.H1.R1.H1
-- Credit: @izislesar

namespace OMA.R_oeis_a228947_R1_H3_R1_H1_R1_H1_R2


/-!
For a solution, every proper divisor d satisfies σ(d) < d + φ(d).
Testing squares excludes the factors 15, 21, 99 and 117 of m.
Testing 33²p and 39²p sharply restricts the other prime factors.
This leaves three cases, distinguished by the presence of 11 and 13.
-/

open ArithmeticFunction Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/reductions/OeisA238281.conjecture_3.R1.H2.R1.lean#L71-L82 (via LTS Wiki)
lemma phi_mul_le (i a : ℕ) : (i*a).totient ≤ i*a.totient := by
  induction i using Nat.recOnMul generalizing a with
  | zero => simp
  | one => simp
  | prime p hp =>
    by_cases h : p ∣ a
    · exact (Nat.totient_mul_of_prime_of_dvd hp h).le
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  | mul i j hi hj =>
    rw [mul_assoc, mul_assoc]
    exact (hi (j*a)).trans (Nat.mul_le_mul_left i (hj a))

/-- The extra divisor 1 makes scaling the divisor sum strictly increasing. -/
theorem sigma_scale {k d : ℕ} (hk : 1 < k) (hd : 0 < d) :
    k * sigma 1 d < sigma 1 (k*d) := by
  rw [sigma_one_apply, sigma_one_apply, mul_sum]
  have hk0 : k ≠ 0 := by omega
  have hn : k*d ≠ 0 := by positivity
  let S := d.divisors.image (k * ·)
  have hsub : insert 1 S ⊆ (k*d).divisors := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, hn⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left k (Nat.mem_divisors.mp hj).1, hn⟩
  have h1 : 1 ∉ S := by
    intro h
    obtain ⟨j,_,hj⟩ := mem_image.mp h
    have := Nat.le_of_dvd Nat.one_pos (show k ∣ 1 from ⟨j, hj.symm⟩)
    omega
  have he : ∑ i ∈ S, i = ∑ i ∈ d.divisors, k*i :=
    sum_image (f := fun i : ℕ => i) (mul_right_injective₀ hk0).injOn
  apply lt_of_lt_of_le _ (sum_le_sum_of_subset hsub (f := fun i => i))
  rw [sum_insert h1, he]
  omega

/-- Distinct positive solutions cannot divide one another. -/
theorem proper_divisor {n d : ℕ} (sol : sigma 1 n = n + n.totient)
    (hd : d ∣ n) (hlt : d < n) : sigma 1 d < d + d.totient := by
  obtain ⟨k, rfl⟩ := hd
  rw [mul_comm d k] at sol hlt
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos (dvd_mul_left d k) (by omega)
  have hk : 1 < k := by
    by_contra! h
    have := Nat.mul_le_mul_right d h
    omega
  have hs := sigma_scale hk hd0
  rw [sol] at hs
  exact lt_of_mul_lt_mul_left (by rw [mul_add]; exact hs.trans_le (Nat.add_le_add_left (phi_mul_le k d) _)) (Nat.zero_le k)

/-- A finite certificate on any divisor also excludes the equality case. -/
theorem exclude {n d : ℕ} (hn : 0 < n) (hd : d ∣ n)
    (large : d + d.totient < sigma 1 d) : sigma 1 n ≠ n + n.totient := by
  intro sol
  rcases (Nat.le_of_dvd hn hd).eq_or_lt with rfl | h
  · exact large.ne sol.symm
  · exact (proper_divisor sol hd h).not_ge large.le

theorem certificate {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hc : Nat.Coprime p q)
    (test : p^(a+1)*q^(b+1) + (p^a*(p-1))*(q^b*(q-1)) <
      (∑ i ∈ range (a+2), p^i) * (∑ i ∈ range (b+2), q^i)) :
    let d := p^(a+1)*q^(b+1)
    d + d.totient < sigma 1 d := by
  dsimp only
  rw [Nat.totient_mul (hc.pow _ _), isMultiplicative_sigma.map_mul_of_coprime (hc.pow _ _),
      Nat.totient_prime_pow_succ hp, Nat.totient_prime_pow_succ hq,
      sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hq]
  exact test

theorem forbidden {m : ℕ} (hm : 0 < m)
    (h : 15 ∣ m ∨ 21 ∣ m ∨ 99 ∣ m ∨ 117 ∣ m) :
    sigma 1 (m^2) ≠ m^2 + (m^2).totient := by
  rcases h with h | h | h | h
  · have hd := pow_dvd_pow_of_dvd h 2
    rw [show 15^2 = (3:ℕ)^(1+1)*5^(1+1) by decide] at hd
    exact exclude (by positivity) hd
      (certificate (p:=3) (q:=5) (a:=1) (b:=1) (by decide) (by decide) (by decide) (by decide))
  · have hd := pow_dvd_pow_of_dvd h 2
    rw [show 21^2 = (3:ℕ)^(1+1)*7^(1+1) by decide] at hd
    exact exclude (by positivity) hd
      (certificate (p:=3) (q:=7) (a:=1) (b:=1) (by decide) (by decide) (by decide) (by decide))
  · have hd := pow_dvd_pow_of_dvd h 2
    rw [show 99^2 = (3:ℕ)^(3+1)*11^(1+1) by decide] at hd
    exact exclude (by positivity) hd
      (certificate (p:=3) (q:=11) (a:=3) (b:=1) (by decide) (by decide) (by decide) (by decide))
  · have hd := pow_dvd_pow_of_dvd h 2
    rw [show 117^2 = (3:ℕ)^(3+1)*13^(1+1) by decide] at hd
    exact exclude (by positivity) hd
      (certificate (p:=3) (q:=13) (a:=3) (b:=1) (by decide) (by decide) (by decide) (by decide))


/-- For a solution, each extra prime outside a known divisor has a lower bound. -/
theorem next_prime {m d p : ℕ} (hm : 0 < m)
    (sol : sigma 1 (m^2) = m^2 + (m^2).totient)
    (hd : d ∣ m) (hp : p.Prime) (hp' : p ∣ m) (hcop : Nat.Coprime d p) :
    sigma 1 (d^2) * (p+1) ≤ d^2 * p + (d^2).totient * (p-1) := by
  have hdiv := pow_dvd_pow_of_dvd (hcop.mul_dvd_of_dvd_of_dvd hd hp') 2
  rw [mul_pow] at hdiv
  have h : d^2*p ∣ m^2 := dvd_trans (Nat.mul_dvd_mul_left _ (dvd_pow_self _ (by decide : 2 ≠ 0))) hdiv
  have bound : sigma 1 (d^2*p) ≤ d^2*p + (d^2*p).totient := by
    by_contra! hbad
    exact exclude (by positivity) h hbad sol
  have primeSum : sigma 1 p = p+1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using (sigma_one_apply_prime_pow (i:=1) hp)
  rwa [Nat.totient_mul (hcop.pow_left 2), Nat.totient_prime hp,
    isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left 2), primeSum] at bound

theorem bound_11 {m : ℕ} (hm : 0 < m)
    (sol : sigma 1 (m^2) = m^2 + (m^2).totient) (h : 33 ∣ m) :
    ∀ p : ℕ, p.Prime → p ∣ m → Nat.Coprime 33 p → 120 ≤ p := by
  intro p hp hpm hcop
  have t := next_prime hm sol h hp hpm hcop
  have hs : sigma 1 (33^2) = 1729 := by
    rw [show (33:ℕ)^2 = 3^2*11^2 by decide,
        isMultiplicative_sigma.map_mul_of_coprime (by decide),
        sigma_one_apply_prime_pow Nat.prime_three, sigma_one_apply_prime_pow (by decide : Nat.Prime 11)]
    decide
  have ht : Nat.totient (33^2) = 660 := by
    rw [show (33:ℕ)^2 = 3^2*11^2 by decide, Nat.totient_mul (by decide),
        Nat.totient_prime_pow_succ Nat.prime_three, Nat.totient_prime_pow_succ (by decide : Nat.Prime 11)]
    decide
  rw [hs, ht] at t
  norm_num at t
  omega

theorem bound_13 {m : ℕ} (hm : 0 < m)
    (sol : sigma 1 (m^2) = m^2 + (m^2).totient) (h : 39 ∣ m) :
    ∀ p : ℕ, p.Prime → p ∣ m → Nat.Coprime 39 p → 43 ≤ p := by
  intro p hp hpm hcop
  have t := next_prime hm sol h hp hpm hcop
  have hs : sigma 1 (39^2) = 2379 := by
    rw [show (39:ℕ)^2 = 3^2*13^2 by decide,
        isMultiplicative_sigma.map_mul_of_coprime (by decide),
        sigma_one_apply_prime_pow Nat.prime_three, sigma_one_apply_prime_pow (by decide : Nat.Prime 13)]
    decide
  have ht : Nat.totient (39^2) = 936 := by
    rw [show (39:ℕ)^2 = 3^2*13^2 by decide, Nat.totient_mul (by decide),
        Nat.totient_prime_pow_succ Nat.prime_three, Nat.totient_prime_pow_succ (by decide : Nat.Prime 13)]
    decide
  rw [hs, ht] at t
  norm_num at t
  omega

def H1 : Prop :=
  ∀ m : ℕ, Odd m → 4 ≤ m.primeFactors.card → 3 ∣ m →
    2 ≤ (m.primeFactors.filter (fun p => p % 3 = 1 ∧ m.factorization p % 3 = 1)).card →
    ¬ 5 ∣ m → ¬ 7 ∣ m → 11 ∣ m → ¬ 9 ∣ m →
    (∀ p : ℕ, p.Prime → p ∣ m → Nat.Coprime 33 p → 120 ≤ p) →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

def H2 : Prop :=
  ∀ m : ℕ, Odd m → 4 ≤ m.primeFactors.card → 3 ∣ m →
    2 ≤ (m.primeFactors.filter (fun p => p % 3 = 1 ∧ m.factorization p % 3 = 1)).card →
    ¬ 5 ∣ m → ¬ 7 ∣ m → ¬ 11 ∣ m → 13 ∣ m → ¬ 9 ∣ m →
    (∀ p : ℕ, p.Prime → p ∣ m → Nat.Coprime 39 p → 43 ≤ p) →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

def H3 : Prop :=
  ∀ m : ℕ, Odd m → 4 ≤ m.primeFactors.card → 3 ∣ m →
    2 ≤ (m.primeFactors.filter (fun p => p % 3 = 1 ∧ m.factorization p % 3 = 1)).card →
    ¬ 5 ∣ m → ¬ 7 ∣ m → ¬ 11 ∣ m → ¬ 13 ∣ m →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a228947_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 h3 m ho hc d3 hf sol
  have hm : 0 < m := by obtain ⟨k, hk⟩ := ho; omega
  have h5 : ¬ 5 ∣ m := fun h =>
    forbidden hm (.inl ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd d3 h)) sol
  have h7 : ¬ 7 ∣ m := fun h =>
    forbidden hm (.inr (.inl ((by decide : Nat.Coprime 3 7).mul_dvd_of_dvd_of_dvd d3 h))) sol
  by_cases h11 : 11 ∣ m
  · have h9 : ¬ 9 ∣ m := fun h =>
      forbidden hm (.inr (.inr (.inl ((by decide : Nat.Coprime 9 11).mul_dvd_of_dvd_of_dvd h h11)))) sol
    exact h1 m ho hc d3 hf h5 h7 h11 h9
      (bound_11 hm sol ((by decide : Nat.Coprime 3 11).mul_dvd_of_dvd_of_dvd d3 h11)) sol
  by_cases h13 : 13 ∣ m
  · have h9 : ¬ 9 ∣ m := fun h =>
      forbidden hm (.inr (.inr (.inr ((by decide : Nat.Coprime 9 13).mul_dvd_of_dvd_of_dvd h h13)))) sol
    exact h2 m ho hc d3 hf h5 h7 h11 h13 h9
      (bound_13 hm sol ((by decide : Nat.Coprime 3 13).mul_dvd_of_dvd_of_dvd d3 h13)) sol
  exact h3 m ho hc d3 hf h5 h7 h11 h13 sol

end OMA.R_oeis_a228947_R1_H3_R1_H1_R1_H1_R2
