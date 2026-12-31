import OMAReductions.R_oeis_a232109_R1

/-! Reduction of Sun's bounded prime-shift problem to a signed count of primes
in explicit congruence classes. -/
namespace OMA.R_oeis_a232109_R1_H2_R2

/-- Exact inclusion-exclusion over the primes up to the largest possible
square root of the shifted value. -/
def H1 : Prop := ∀ n : ℕ, 1000 < n →
  let P := (Finset.Ico 3 (n+5)).filter Nat.Prime
  let D := primorial (Nat.sqrt (n+(n+3)*(n+1)/8))
  ((P.filter (fun p => (n+(p-1)*(p-3)/8).Prime)).card : ℤ) =
    ∑ d ∈ D.divisors, ArithmeticFunction.moebius d *
      ((P.filter (fun p => 1 ≡ (p-2)^2+8*n [MOD 8*d])).card : ℤ)

/-- The finite prefix has a uniformly bounded witness. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → n ≤ 10000 →
  ∃ p : ℕ, 3 ≤ p ∧ p ≤ 839 ∧ p.Prime ∧ (n+(p-1)*(p-3)/8).Prime

/-- Only prime counts in congruence classes occur in this tail inequality. -/
def H3 : Prop := ∀ n : ℕ, 10000 < n →
  let P := (Finset.Ico 3 (n+5)).filter Nat.Prime
  let D := primorial (Nat.sqrt (n+(n+3)*(n+1)/8))
  0 < ∑ d ∈ D.divisors, ArithmeticFunction.moebius d *
    ((P.filter (fun p => 1 ≡ (p-2)^2+8*n [MOD 8*d])).card : ℤ)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a232109_R1.H2 := by
  intro hc hf ht n _ hn
  by_cases hN : n ≤ 10000
  · obtain ⟨p,h3,hB,hp,hq⟩ := hf n hn hN
    exact ⟨p,hp,by omega,by omega,hq⟩
  have he := hc n hn
  have hp := ht n (by omega)
  dsimp only at he hp
  rw [← he] at hp
  obtain ⟨p,hm⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hp)
  obtain ⟨hmem,hq⟩ := Finset.mem_filter.mp hm
  obtain ⟨hi,hpr⟩ := Finset.mem_filter.mp hmem
  obtain ⟨h3,hu⟩ := Finset.mem_Ico.mp hi
  exact ⟨p,hpr,by omega,hu,hq⟩

end OMA.R_oeis_a232109_R1_H2_R2
