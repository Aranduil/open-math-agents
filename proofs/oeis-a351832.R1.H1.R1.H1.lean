import OMAReductions.R_oeis_a351832_R1_H1_R1

/-
For x = n + 1, the integer x⁶ − n lies strictly between
(x² − 1)³ and (x²)³. The norm from the quadratic extension
then rules out a cubic factor in the composition.
For each odd prime, at least one of 0 and 1 avoids the forbidden
residue. The Chinese remainder theorem combines these choices
with a separate choice modulo 32.
-/

namespace OMA.P_oeis_a351832_R1_H1_R1_H1

open Polynomial IntermediateField

lemma betweenCubes (b c : ℕ) (hlo : b ^ 3 < c) (hhi : c < (b + 1) ^ 3) :
    ∀ q : ℚ, q ^ 3 ≠ (c : ℚ) := by
  intro q hq
  have hd : q.den ^ 3 = 1 := by rw [← Rat.den_pow, hq, Rat.den_natCast]
  have hden : q.den = 1 := by
    by_contra h
    have h2 : 2 ≤ q.den := by
      have := q.den_pos
      omega
    have := Nat.pow_le_pow_left h2 3
    omega
  rw [← (Rat.den_eq_one_iff q).mp hden] at hq
  have hz : q.num ^ 3 = (c : ℤ) := by exact_mod_cast hq
  have hnonneg : 0 ≤ q.num := by
    by_contra! hn
    have := (show Odd 3 by decide).pow_neg hn
    omega
  by_cases hb : q.num ≤ (b : ℤ)
  · have he := pow_le_pow_left₀ hnonneg hb 3
    rw [hz] at he
    exact hlo.not_ge (by exact_mod_cast he)
  · have he := pow_le_pow_left₀ (by positivity : (0 : ℤ) ≤ b + 1)
      (by omega : (b : ℤ) + 1 ≤ q.num) 3
    rw [hz] at he
    exact hhi.not_ge (by exact_mod_cast he)

lemma sexticIrreducible {K : Type} [Field K] {c : K}
    (hsq : ∀ q : K, q ^ 2 ≠ -c) (h : ∀ q : K, q ^ 3 ≠ c) :
    Irreducible (X ^ 6 + C c) := by
  rw [← sub_neg_eq_add, ← map_neg, show 6 = 3 * 2 from rfl]
  apply X_pow_mul_sub_C_irreducible (X_pow_sub_C_irreducible_of_prime Nat.prime_two hsq)
  intro E _ _ x hx
  have hint : IsIntegral K x := by
    apply minpoly.ne_zero_iff.mp
    rw [hx]
    exact X_pow_sub_C_ne_zero (by decide) _
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_three
  intro u hu
  apply h (Algebra.norm K u)
  rw [← map_pow, hu, ← adjoin.powerBasis_gen hint,
    Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
  simp [minpoly_gen, hx]

lemma oddResidue {c : ℕ} (hc : c % 8 = 7) : ∃ r : ℕ, (r ^ 6 + c) % 32 = 8 := by
  have h : c % 32 = 7 ∨ c % 32 = 15 ∨ c % 32 = 23 ∨ c % 32 = 31 := by omega
  rcases h with h | h | h | h
  · exact ⟨1, by norm_num; omega⟩
  · exact ⟨3, by norm_num; omega⟩
  · exact ⟨7, by norm_num; omega⟩
  · exact ⟨5, by norm_num; omega⟩

lemma avoidFinite {c : ℕ} (hc : c % 8 = 7) (B : ℕ) :
    ∃ y : ℕ, (y ^ 6 + c) % 32 = 8 ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ B → ¬ p ∣ y ^ 6 + c := by
  obtain ⟨r, hr⟩ := oddResidue hc
  let primes := (Finset.range (B + 3)).filter Nat.Prime
  let moduli := fun p : ℕ => if p = 2 then 32 else p
  let residues := fun p : ℕ => if p = 2 then r else if p ∣ c then 1 else 0
  have prime : ∀ p ∈ primes, Nat.Prime p := fun _ hp => (Finset.mem_filter.mp hp).2
  obtain ⟨y, hy⟩ := Nat.chineseRemainderOfFinset residues moduli primes
    (by
      intro p hp
      dsimp [moduli]
      split
      · decide
      · exact (prime p hp).ne_zero)
    (by
      intro p hp q hq hne
      have hcop := (Nat.coprime_primes (prime p hp) (prime q hq)).mpr hne
      change (moduli p).Coprime (moduli q)
      by_cases h : p = 2
      · subst p
        simpa [moduli, Ne.symm hne] using hcop.pow_left 5
      by_cases k : q = 2
      · subst q
        simpa [moduli, h] using hcop.pow_right 5
      simpa [moduli, h, k] using hcop)
  have htwo : 2 ∈ primes :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  have hy2 : y ≡ r [MOD 32] := by simpa [moduli, residues] using hy 2 htwo
  refine ⟨y, ?_, ?_⟩
  · exact ((hy2.pow 6).add_right c).trans (show r ^ 6 + c ≡ 8 [MOD 32] from hr)
  intro p hp hne hB hd
  have hmem : p ∈ primes := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
  have hres : y ≡ (if p ∣ c then 1 else 0) [MOD p] := by
    simpa [moduli, residues, hne] using hy p hmem
  have hdiv := (((hres.pow 6).add_right c).dvd_iff (dvd_refl p)).mp hd
  by_cases hpc : p ∣ c
  · simp only [if_pos hpc, one_pow] at hdiv
    exact hp.not_dvd_one ((Nat.dvd_add_left hpc).mp hdiv)
  · simp [hpc] at hdiv

end OMA.P_oeis_a351832_R1_H1_R1_H1

open OMA.P_oeis_a351832_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a351832_R1_H1_R1.H1 := by
  intro n hn
  let b := n ^ 2 + 2 * n
  have hx : (n + 1) ^ 6 = (b + 1) ^ 3 := by dsimp [b]; ring
  have hlo : b ^ 3 + n < (b + 1) ^ 3 := by
    have hb : n ≤ b := by dsimp [b]; omega
    nlinarith
  let c := (n + 1) ^ 6 - n
  have hc : (n + 1) ^ 6 = n + c := by dsimp [c]; omega
  have hmod : c % 8 = 7 := by
    have h : (n + 1) ≡ 3 [MOD 8] := by change (n + 1) % 8 = 3 % 8; omega
    have h' := h.pow 6
    change (n + 1) ^ 6 % 8 = 3 ^ 6 % 8 at h'
    omega
  have hsq : ∀ q : ℚ, q ^ 2 ≠ -(c : ℚ) := by
    intro q
    have hc' : 0 < (c : ℚ) := by exact_mod_cast (show 0 < c by omega)
    linarith [sq_nonneg q]
  exact ⟨n + 1, c, hc, hmod, sexticIrreducible hsq
    (betweenCubes b c (by omega) (by omega)), avoidFinite hmod⟩
