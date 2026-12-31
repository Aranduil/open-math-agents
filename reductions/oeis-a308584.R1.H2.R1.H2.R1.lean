import OMAReductions.R_oeis_a308584_R1_H2_R1

import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.IntervalCases

namespace OMA.A308584

private theorem square_mod_four (u : ℕ) : u^2 % 4 = u % 2 := by
  calc
    u^2 % 4 = (u % 4)^2 % 4 := Nat.pow_mod u 2 4
    _ = (u % 4) % 2 := by
      have hsmall : u % 4 < 4 := Nat.mod_lt _ (by decide)
      generalize u % 4 = r at hsmall ⊢
      interval_cases r <;> decide
    _ = u % 2 := Nat.mod_mod_of_dvd u (by decide)

private theorem eight_triangle_plus_one (a : ℕ) :
    8 * (a*(a+1)/2) + 1 = (2*a+1)^2 := by
  have hd : 2 ∣ a*(a+1) := by
    by_cases h : a % 2 = 0
    · exact dvd_mul_of_dvd_left (Nat.dvd_iff_mod_eq_zero.mpr h) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_iff_mod_eq_zero.mpr (by omega : (a+1) % 2 = 0)) _
  have he : 2 * (a*(a+1)/2) = a*(a+1) := Nat.mul_div_cancel' hd
  calc
    _ = 4 * (2 * (a*(a+1)/2)) + 1 := by ring
    _ = _ := by rw [he]; ring

/-- A sum of two squares congruent to two modulo eight yields two triangular numbers. -/
theorem twoSquares_to_triangular {s u v : ℕ} (h : u^2+v^2 = 8*s+2) :
    ∃ a b : ℕ, s = a*(a+1)/2 + b*(b+1)/2 := by
  have hmod := congrArg (fun n : ℕ => n % 4) h
  change (u^2+v^2) % 4 = (8*s+2) % 4 at hmod
  rw [Nat.add_mod (u^2) (v^2) 4, square_mod_four, square_mod_four] at hmod
  obtain ⟨a, ha⟩ : ∃ a : ℕ, u = 2*a+1 := ⟨u/2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, v = 2*b+1 := ⟨v/2, by omega⟩
  rw [ha, hb, ← eight_triangle_plus_one a, ← eight_triangle_plus_one b] at h
  exact ⟨a, b, by omega⟩

/-- The two-triangular criterion in terms of valuations of primes congruent to 3 modulo 4. -/
theorem triangular_iff_even_valuations (s : ℕ) :
    (∃ a b : ℕ, s = a*(a+1)/2 + b*(b+1)/2) ↔
      ∀ p ∈ (4*s+1).primeFactors, p % 4 = 3 → Even (padicValNat p (4*s+1)) := by
  rw [← Nat.eq_sq_add_sq_iff]
  constructor
  · have ordered (a b : ℕ) (hab : a ≤ b) (hs : s = a*(a+1)/2 + b*(b+1)/2) :
        ∃ x y : ℕ, 4*s+1 = x^2 + y^2 := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      refine ⟨a+(a+d)+1, d, ?_⟩
      have h₁ : 8*s+2 = (2*a+1)^2 + (2*(a+d)+1)^2 := by
        rw [← eight_triangle_plus_one a, ← eight_triangle_plus_one (a+d), hs]
        ring
      have h₂ : (2*a+1)^2 + (2*(a+d)+1)^2 = 2*((a+(a+d)+1)^2 + d^2) := by ring
      omega
    rintro ⟨a, b, hs⟩
    rcases le_total a b with hab | hba
    · exact ordered a b hab hs
    · exact ordered b a hba (by rw [hs, add_comm])
  · rintro ⟨x, y, hxy⟩
    obtain ⟨u, v, huv⟩ := Nat.sq_add_sq_mul hxy (show (2 : ℕ) = 1^2+1^2 by decide)
    exact twoSquares_to_triangular (show u^2+v^2 = 8*s+2 from huv.symm.trans (by ring))

end OMA.A308584



namespace OMA.R_oeis_a308584_R1_H2_R1_H2_R1

/-- The next finite interval of representations by two triangular numbers and a power product. -/
def H1 : Prop :=
  ∀ n : ℕ, 350 < n → n ≤ 5000 →
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 5 ^ c * 8 ^ d

/-- Find a residual with even valuations at the primes congruent to 3 modulo 4,
when none of the admissible residuals is already prime or a square. -/
def H2 : Prop :=
  ∀ n : ℕ, 5000 < n →
    (∀ c d : ℕ, 5 ^ c * 8 ^ d ≤ n →
      let m := 4 * (n - 5 ^ c * 8 ^ d) + 1
      ¬ (m.Prime ∨ IsSquare m)) →
    ∃ c d : ℕ, 5 ^ c * 8 ^ d ≤ n ∧
      let m := 4 * (n - 5 ^ c * 8 ^ d) + 1
      ∀ p ∈ m.primeFactors, p % 4 = 3 → Even (padicValNat p m)

private theorem valuations_of_prime_or_square (s : ℕ) (h : (4*s+1).Prime ∨ IsSquare (4*s+1)) :
    ∀ p ∈ (4*s+1).primeFactors, p % 4 = 3 → Even (padicValNat p (4*s+1)) := by
  apply Nat.eq_sq_add_sq_iff.mp
  rcases h with hp | ⟨x, hx⟩
  · let : Fact (4*s+1).Prime := ⟨hp⟩
    obtain ⟨x, y, hxy⟩ := Nat.Prime.sq_add_sq (p := 4*s+1) (by omega)
    exact ⟨x, y, hxy.symm⟩
  · exact ⟨x, 0, by simpa [pow_two] using hx⟩

theorem main : H1 → H2 → OMA.R_oeis_a308584_R1_H2_R1.H2 := by
  intro finite tail n hn _
  by_cases hsmall : n ≤ 5000
  · obtain ⟨a, b, c, d, h⟩ := finite n hn hsmall
    exact ⟨a, b, c, d, h.symm⟩
  · have shifts : ∃ c d : ℕ, 5 ^ c * 8 ^ d ≤ n ∧
        let m := 4 * (n - 5 ^ c * 8 ^ d) + 1
        ∀ p ∈ m.primeFactors, p % 4 = 3 → Even (padicValNat p m) := by
      by_cases h : ∃ c d : ℕ, 5 ^ c * 8 ^ d ≤ n ∧
          let m := 4 * (n - 5 ^ c * 8 ^ d) + 1
          m.Prime ∨ IsSquare m
      · obtain ⟨c, d, hle, hm⟩ := h
        exact ⟨c, d, hle, valuations_of_prime_or_square _ hm⟩
      · exact tail n (by omega) (fun c d hle hm => h ⟨c, d, hle, hm⟩)
    obtain ⟨c, d, hle, hval⟩ := shifts
    obtain ⟨a, b, hab⟩ := (OMA.A308584.triangular_iff_even_valuations _).mpr hval
    exact ⟨a, b, c, d, by omega⟩

end OMA.R_oeis_a308584_R1_H2_R1_H2_R1

