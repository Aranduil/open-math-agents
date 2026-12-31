import OMAReductions.R_Erdos679_erdos_679_parts_i_R1_H2_R1

/-! Large shifts follow from factorial growth. In the remaining window each squarefree
modulus contributes only its least eligible residue in each binary interval. -/

namespace OMA.R_Erdos679_erdos_679_parts_i_R1_H2_R1_H2_R1

/-- The power bound holds unconditionally once the shift is large enough relative to the difference. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → ∃ T : ℕ, ∀ k ≥ T, ∀ x : ℕ, 0 < x →
  x^(2*m) ≤ k^(2*m+1) → (Nat.log 2 k+1)^(m*x.primeFactors.card) < k^(m+1)

/-- A squarefree divisor test at the first eligible residue in each binary interval recovers every short shift. -/
def H2 : Prop := ∀ m K n : ℕ,
    (∀ b ≤ Nat.log 2 n, ∀ d ≤ n, Squarefree d →
      let L := max (K+1) (2^b)
      let z := L+(n-L)%d
      L ≤ n → z < n → z < 2^(b+1) → z^(2*m+1) < (n-z)^(2*m) →
        (b+1)^(m*d.primeFactors.card) < z^(m+1)) →
    ∀ k, K < k → k < n → k^(2*m+1) < (n-k)^(2*m) →
      (Nat.log 2 k+1)^(m*(n-k).primeFactors.card) < k^(m+1)

/-- Arbitrarily large candidates pass the finite residue test in the short-shift window. -/
def H3 : Prop := ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, 3 ≤ K ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∀ b ≤ Nat.log 2 n, ∀ d ≤ n, Squarefree d →
      let L := max (K+1) (2^b)
      let z := L+(n-L)%d
      L ≤ n → z < n → z < 2^(b+1) → z^(2*m+1) < (n-z)^(2*m) →
        (b+1)^(m*d.primeFactors.card) < z^(m+1)

theorem main : H1 → H2 → H3 → OMA.R_Erdos679_erdos_679_parts_i_R1_H2_R1.H2 := by
  intro large sieve residual m hm
  obtain ⟨T,hT⟩ := large m hm
  obtain ⟨K,hK,h⟩ := residual m hm
  refine ⟨max K T, le_trans hK (le_max_left ..), ?_⟩
  intro N
  obtain ⟨n,hn,ht⟩ := h N
  refine ⟨n,hn,?_⟩
  intro k hk hkn
  rcases le_or_gt ((n-k)^(2*m)) (k^(2*m+1)) with hbig | hsmall
  · exact hT k (le_trans (le_max_right ..) hk.le) (n-k) (by omega) hbig
  · exact sieve m K n ht k (lt_of_le_of_lt (le_max_left ..) hk) hkn hsmall

end OMA.R_Erdos679_erdos_679_parts_i_R1_H2_R1_H2_R1
