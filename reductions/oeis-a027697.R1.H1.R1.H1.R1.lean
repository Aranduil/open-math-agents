import OMAReductions.R_oeis_a027697_R1_H1_R1

/-! A one-sided von Mangoldt estimate suffices for infinitely many odious primes.
The fourth-power cutoffs make the error from higher prime powers elementary. -/
-- Credit: @artnoage
-- Source: https://oeis.org/A027697

namespace OMA.R_oeis_a027697_R1_H1_R1_H1_R1
open OMA.S_oeis_a027697 Finset Chebyshev ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, 1000 ≤ n →
    (n:ℝ)^4 / 3 ≤ 2 * theta (↑(n^4 : ℕ)) - psi (↑(n^4 : ℕ))

def H2 : Prop :=
  ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧
    (∑ j ∈ Ioc 0 (n^4), (-1:ℝ)^(s2 j) * vonMangoldt j) ≤ (n:ℝ)^4 / 4

theorem main : H1 → H2 → OMA.R_oeis_a027697_R1_H1_R1.H1 := by
  intro mass cancel finite
  classical
  let T := finite.toFinset
  let Z := ∑ j ∈ T, vonMangoldt j
  obtain ⟨b,hb⟩ := exists_nat_gt (24*Z)
  obtain ⟨n,hn,upper⟩ := cancel (max b 1000)
  have lower := mass n (by omega)
  let S := Ioc 0 (n^4)
  have err : (∑ j ∈ S, if j ∈ T then vonMangoldt j else 0) ≤ Z := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun _ hx ↦ (mem_filter.mp hx).2)
      (fun _ _ _ ↦ vonMangoldt_nonneg)
  have point (j : ℕ) :
      2 * (if j.Prime then vonMangoldt j else 0) - vonMangoldt j ≤
        (-1:ℝ)^s2 j * vonMangoldt j + 2 * (if j ∈ T then vonMangoldt j else 0) := by
    have pos := vonMangoldt_nonneg (n := j)
    by_cases hp : j.Prime
    · rw [if_pos hp]
      rcases Nat.even_or_odd (s2 j) with he|ho
      · rw [he.neg_one_pow]
        split <;> linarith
      · have ht : j ∈ T := finite.mem_toFinset.mpr ⟨hp,ho⟩
        rw [ho.neg_one_pow,if_pos ht]
        linarith
    · rw [if_neg hp]
      rcases Nat.even_or_odd (s2 j) with he|ho
      · rw [he.neg_one_pow]; split <;> linarith
      · rw [ho.neg_one_pow]; split <;> linarith
  have th : (∑ j ∈ S, if j.Prime then vonMangoldt j else 0) =
      theta (↑(n^4 : ℕ)) := by
    rw [← sum_filter,theta,Nat.floor_natCast]
    exact sum_congr rfl fun j hj ↦ vonMangoldt_apply_prime (mem_filter.mp hj).2
  have ps : (∑ j ∈ S, vonMangoldt j) = psi (↑(n^4 : ℕ)) := by
    rw [psi,Nat.floor_natCast]
  have estimate := sum_le_sum (s := S) (fun j _ ↦ point j)
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,th,ps] at estimate
  have bn : (b:ℝ) ≤ n := by exact_mod_cast (show b ≤ n by omega)
  have nn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have pow := le_self_pow₀ nn (by decide : (4:ℕ) ≠ 0)
  change (∑ j ∈ S, (-1:ℝ)^s2 j * vonMangoldt j) ≤ _ at upper
  linarith only [hb,bn,pow,lower,upper,estimate,err]

end OMA.R_oeis_a027697_R1_H1_R1_H1_R1
