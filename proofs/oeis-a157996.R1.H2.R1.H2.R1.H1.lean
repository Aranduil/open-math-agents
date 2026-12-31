import OMAReductions.R_oeis_a157996_R1_H2_R1_H2_R1

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A157996
-- This proof and its paired A157996/A185101 proof share our separated-prime certificate.

-- A fixed list of small summands suffices. For each complement below
-- 40², testing the primes up to 37 rules out every possible least divisor.
private def trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37]

private def summands : List ℕ := [47,31,3,29,19,7,71,23,61,73,59,43]

private lemma noSmallDivisor {b : ℕ} (lo : 101 < b) (hi : b ≤ 1548)
    (test : trialPrimes.all (fun d => decide (b % d ≠ 0)) = true) : b.Prime := by
  by_contra h
  have sqb := Nat.minFac_sq_le_self (show 0 < b by omega) h
  have small : b.minFac < 40 := by
    by_contra! h40
    have := Nat.mul_le_mul h40 h40
    rw [sq] at sqb
    omega
  have complete : ∀ i : Fin 40, i.val.Prime → i.val ∈ trialPrimes := by decide +kernel
  have mem := complete ⟨b.minFac, small⟩ (Nat.minFac_prime (show b ≠ 1 by omega))
  exact of_decide_eq_true (List.all_eq_true.mp test b.minFac mem)
    (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd b))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
private lemma separatedPair (m : ℕ) (lo : 150 ≤ m) (hi : m ≤ 1548) (ev : m % 2 = 0) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ 3 ≤ a ∧ a ≤ 73 ∧ 101 < b ∧ m = a + b := by
  let ok := fun m : ℕ => summands.any fun a =>
    decide (101 < m - a) && trialPrimes.all (fun d => decide ((m - a) % d ≠ 0))
  have table : (List.range 700).all (fun i => ok (150 + 2*i)) = true := by
    unfold ok
    decide +kernel
  have small : summands.all (fun a => decide (a.Prime ∧ 3 ≤ a ∧ a ≤ 73)) = true := by
    decide +kernel
  have found : ok m = true := by
    have h := List.all_eq_true.mp table ((m-150)/2) (List.mem_range.mpr (by omega))
    change ok (150 + 2 * ((m-150)/2)) = true at h
    rwa [show 150 + 2 * ((m-150)/2) = m by omega] at h
  unfold ok at found
  obtain ⟨a,ma,ha⟩ := List.any_eq_true.mp found
  have info : a.Prime ∧ 3 ≤ a ∧ a ≤ 73 :=
    of_decide_eq_true (List.all_eq_true.mp small a ma)
  obtain ⟨pa,l,u⟩ := info
  rw [Bool.and_eq_true] at ha
  obtain ⟨big,test⟩ := ha
  have hbig : 101 < m - a := of_decide_eq_true big
  exact ⟨a, m-a, pa, noSmallDivisor hbig (by omega) test, l, u, hbig, by omega⟩

theorem OMA.solution : OMA.R_oeis_a157996_R1_H2_R1_H2_R1.H1 := by
  intro q lo hi h
  by_cases ev : (q-1) % 2 = 0
  · obtain ⟨a,b,pa,pb,l,u,v,e⟩ := separatedPair (q-1) (by omega) (by omega) ev
    exact ⟨a,b,pa,pb,by omega,⟨101,by decide,by omega,v⟩,by omega⟩
  · -- An odd sum of two primes forces the smaller one to be 2.
    obtain ⟨a,b,pa,pb,gap,eq⟩ := h
    have two : a = 2 := by
      have := pa.eq_two_or_odd
      have := pb.eq_two_or_odd
      omega
    exact ⟨a,b,pa,pb,gap,⟨3,by decide,by omega,by omega⟩,eq⟩
