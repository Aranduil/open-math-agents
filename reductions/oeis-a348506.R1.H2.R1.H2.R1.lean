import OMAReductions.R_oeis_a348506_R1_H2_R1

-- Reduction oeis-a348506.R1.H2.R1.H2.R1 of step oeis-a348506.R1.H2.R1.H2
-- Credit: @Gonhog-Creator

/-!
Case split on whether 2 belongs to the candidate support
(2 <= k.factorization 2, i.e. 4 | k) of the even-quotient
exclusion. The parent's private candidate predicate is restated
here as cand with its private helper bodies inlined; it is
definitionally the same conjunction, so main passes the parent's
hypothesis straight through. Without 2 in the support the dyadic
balance comes from the odd primes alone; with 2 the p = 2 branch
of the supply sum contributes its zero term and the 2-part of c
must be absorbed elsewhere - the two uniform exclusions a
teammate identified as the remaining open work.
-/

namespace OMA.R_oeis_a348506_R1_H2_R1_H2_R1

/-- The candidate predicate with the parent private helpers inlined. -/
private def cand (k c : ℕ) : Prop :=
    c * (∏ p ∈ k.primeFactors.filter (fun p => 2 ≤ k.factorization p), (p-1)) <
      (∏ p ∈ k.primeFactors.filter (fun p => 2 ≤ k.factorization p), p) ∧
    (padicValNat 2 c : ℤ) =
      ∑ p ∈ k.primeFactors.filter (fun p => 2 ≤ k.factorization p),
        (if p = 2 then 0 else if Even (k.factorization p) then -1
          else (padicValNat 2 (k.factorization p + 1) : ℤ) - 1) ∧
    (∏ p ∈ k.primeFactors.filter (fun p => 2 ≤ k.factorization p),
        ∑ i ∈ Finset.range (k.factorization p + 1), p^i) =
      (∏ p ∈ k.primeFactors.filter (fun p => 2 ≤ k.factorization p),
        (1 + p ^ (k.factorization p))) * c

/-- Without 2 in the support: dyadic balance over odd primes only. -/
def H1 : Prop := ∀ k c : ℕ, 0 < k → 4 ≤ c → Even c →
    k.factorization 2 < 2 → ¬ cand k c

/-- With 2 in the support: the zero supply term of p = 2. -/
def H2 : Prop := ∀ k c : ℕ, 0 < k → 4 ≤ c → Even c →
    2 ≤ k.factorization 2 → ¬ cand k c

theorem main : H1 → H2 → OMA.R_oeis_a348506_R1_H2_R1.H2 := by
  intro h1 h2 k c hk hc4 he hcan
  by_cases h : 2 ≤ k.factorization 2
  · exact h2 k c hk hc4 he h hcan
  · exact h1 k c hk hc4 he (by omega) hcan

end OMA.R_oeis_a348506_R1_H2_R1_H2_R1
