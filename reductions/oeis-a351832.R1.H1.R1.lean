import OMAReductions.R_oeis_a351832_R1

/-
On the class 2 modulo 8, fix x = n + 1. The constant c = x⁶ − n
lies strictly between consecutive cubes, making X⁶ + c irreducible.
One can avoid every prescribed finite set of odd primes dividing
y⁶ + c while keeping the quotient by eight congruent to 1 modulo 4.
The first hypothesis records these algebraic and local facts.

The second hypothesis asks to exclude primes congruent to 3 modulo 4
up to the square root of that quotient. A prime above that threshold
would have a smaller cofactor congruent to 3 modulo 4. Such a cofactor
cannot be a sum of two squares.
-/

namespace OMA.R_oeis_a351832_R1_H1_R1

open Polynomial IntermediateField

def H1 : Prop :=
  ∀ n : ℕ, n % 8 = 2 → ∃ x c : ℕ, x ^ 6 = n + c ∧ c % 8 = 7 ∧
    Irreducible (X ^ 6 + C (c : ℚ)) ∧
    ∀ B : ℕ, ∃ y : ℕ, (y ^ 6 + c) % 32 = 8 ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ B → ¬ p ∣ y ^ 6 + c

def H2 : Prop :=
  ∀ c : ℕ, c % 8 = 7 → Irreducible (X ^ 6 + C (c : ℚ)) →
    (∀ B : ℕ, ∃ y : ℕ, (y ^ 6 + c) % 32 = 8 ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ B → ¬ p ∣ y ^ 6 + c) →
    ∃ y : ℕ, (y ^ 6 + c) % 32 = 8 ∧
      ∀ p : ℕ, p.Prime → p % 4 = 3 → p ^ 2 ≤ (y ^ 6 + c) / 8 → ¬ p ∣ y ^ 6 + c

lemma noThree {a b : ℕ} : (a ^ 2 + b ^ 2) % 4 ≠ 3 := by
  rw [Nat.add_mod, Nat.pow_mod a, Nat.pow_mod b]
  exact (show ∀ x < 4, ∀ y < 4, (x ^ 2 % 4 + y ^ 2 % 4) % 4 ≠ 3 by decide)
    (a % 4) (Nat.mod_lt _ (by decide)) (b % 4) (Nat.mod_lt _ (by decide))

lemma siftedNorm {N : ℕ} (hN : N % 4 = 1)
    (h : ∀ p : ℕ, p.Prime → p % 4 = 3 → p ^ 2 ≤ N → ¬ p ∣ N) :
    ∃ a b : ℕ, N = a ^ 2 + b ^ 2 := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp hp4
  exfalso
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hp2 : N < p ^ 2 := lt_of_not_ge fun hl =>
    h p (Nat.prime_of_mem_primeFactors hp) hp4 hl hpd
  obtain ⟨s, hs⟩ := hpd
  have hslt : s < p := by
    by_contra! he
    have := Nat.mul_le_mul_left p he
    rw [← hs, ← pow_two] at this
    omega
  have hs4 : s % 4 = 3 := by
    rw [hs, Nat.mul_mod, hp4] at hN
    omega
  have hn : ∃ a b : ℕ, s = a ^ 2 + b ^ 2 := by
    apply Nat.eq_sq_add_sq_iff.mpr
    intro q hq hq4
    exfalso
    have hqs := Nat.le_of_mem_primeFactors hq
    have hq2 : q ^ 2 ≤ N := by
      rw [hs, pow_two]
      exact Nat.mul_le_mul (hqs.trans hslt.le) hqs
    exact h q (Nat.prime_of_mem_primeFactors hq) hq4 hq2
      ((Nat.dvd_of_mem_primeFactors hq).trans (by rw [hs]; exact dvd_mul_left _ _))
  obtain ⟨a, b, rfl⟩ := hn
  exact noThree hs4

theorem main : H1 → H2 → OMA.R_oeis_a351832_R1.H1 := by
  intro hlocal hsieve n hn
  obtain ⟨x, c, hx, hc, hirr, hcrt⟩ := hlocal n hn
  obtain ⟨y, hy, hs⟩ := hsieve c hc hirr hcrt
  let N := (y ^ 6 + c) / 8
  have heq : y ^ 6 + c = 8 * N := by dsimp [N]; omega
  have hN : N % 4 = 1 := by omega
  obtain ⟨a, b, hab⟩ := siftedNorm hN (by
    intro p hp hp4 hp2 hpd
    apply hs p hp hp4 hp2
    rw [heq]
    exact dvd_mul_of_dvd_right hpd _)
  obtain ⟨z, m, hzm⟩ := Nat.sq_add_sq_mul (by decide : 8 = 2 ^ 2 + 2 ^ 2) hab
  rcases le_total z m with hle | hle
  · exact ⟨m, x, y, z, hle, by omega⟩
  · exact ⟨z, x, y, m, hle, by omega⟩

end OMA.R_oeis_a351832_R1_H1_R1
