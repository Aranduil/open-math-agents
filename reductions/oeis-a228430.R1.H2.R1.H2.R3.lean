import OMAReductions.R_oeis_a228430_R1_H2_R1

-- Reduction oeis-a228430.R1.H2.R1.H2.R3 of step oeis-a228430.R1.H2.R1.H2
-- Credit: @GTXFerrari

namespace OMA.R_oeis_a228430_R1_H2_R1_H2_R3

/-!
# Recovering the two representation counts from a sifted set

For each power d let F(x) = x^d + T(n-x) on 1 ≤ x < n. Discard values
having a prime divisor at most the cube root of n^d. All prime values
survive. Since F(x) ≤ n^d, a composite survivor has precisely two prime
factors counted with multiplicity. Its Liouville sign is therefore +1.

We prove the exact identity 2 P + L = U for the full representation count
P, the signed sum L on the survivors, and their number U. The two open
estimates below would imply 4 P ≥ U > 0, independently for d = 3 and d = 4.
No common witness is required.
-/

open Finset ArithmeticFunction

/-- Existence of a value avoiding all primes up to the common cutoff. -/
def H1 : Prop :=
  ∀ d : ℕ, 3 ≤ d → d ≤ 4 → ∀ n : ℕ, 1500 < n →
    let F (x : ℕ) := x ^ d + (n - x) * (n - x + 1) / 2
    ((Ico 1 n).filter fun x => n ^ d < (F x).minFac ^ 3).Nonempty

/-- One-sided parity bound, which also holds when the sieve is empty. -/
def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d → d ≤ 4 → ∀ n : ℕ, 1500 < n →
    let F (x : ℕ) := x ^ d + (n - x) * (n - x + 1) / 2
    let U := (Ico 1 n).filter fun x => n ^ d < (F x).minFac ^ 3
    2 * (∑ x ∈ U, liouville (F x)) ≤ (U.card : ℤ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9c8631bb2ee67dd88fda8d492e703a863c008633/reductions/PrimesAndPerfectSquares.infinite_prime_sq_add_one.R1.H2.R1.lean#L30-L31 (via LTS Wiki)
lemma sign_prime {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
  rw [liouville_apply hp.ne_zero, cardFactors_apply_prime hp, pow_one]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c66dda15aaac01304eac9cbc5deb786194120885/reductions/PrimesAndPerfectSquares.infinite_prime_sq_add_one.R1.H2.R1.lean#L33-L53 (via LTS Wiki)
lemma composite_cost {n : ℕ} (hn : 2 ≤ n) (hc : ¬ n.Prime)
    (hs : liouville n ≠ 1) : n.minFac ^ 3 ≤ n := by
  let p := n.minFac
  let m := n / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpm : p * m = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hm : 2 ≤ m := hp.two_le.trans (Nat.minFac_le_div (by omega) hc)
  have hmc : ¬ m.Prime := by
    intro h
    apply hs
    calc
      liouville n = liouville (p * m) := congrArg _ hpm.symm
      _ = 1 := by rw [liouville_apply_mul, sign_prime hp, sign_prime h]; norm_num
  have hleast : p ≤ m.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : m ≠ 1)).two_le
      (dvd_trans (Nat.minFac_dvd m) (Nat.div_dvd_of_dvd (Nat.minFac_dvd n)))
  calc
    p ^ 3 = p * p ^ 2 := by ring
    _ ≤ p * m := Nat.mul_le_mul_left p
      ((Nat.pow_le_pow_left hleast 2).trans (Nat.minFac_sq_le_self (by omega) hmc))
    _ = n := hpm

/-- The value is between a quadratic lower bound and the sieve parameter. -/
lemma poly_bounds (x y d : ℕ) (hx : 0 < x) (hy : 0 < y) (hd : 3 ≤ d) :
    let m := x ^ d + y * (y + 1) / 2
    2 ≤ m ∧ m ≤ (x + y) ^ d ∧ (x + y) ^ 2 ≤ 4 * m := by
  dsimp
  have hx' := Nat.pow_le_pow_right hx (show 2 ≤ d by omega)
  have hy' := Nat.pow_le_pow_right hy (show 2 ≤ d by omega)
  have ht : y ^ 2 ≤ 2 * (y * (y + 1) / 2) := by
    rw [Nat.mul_add, Nat.mul_one, pow_two]
    omega
  have hu : y * (y + 1) / 2 ≤ y ^ 2 := by
    have : y * (y + 1) ≤ 2 * y ^ 2 := by nlinarith
    omega
  refine ⟨?_, ?_, ?_⟩
  · have h1 := Nat.one_le_pow d x hx
    have h2 := Nat.one_le_pow 2 y hy
    omega
  · exact (Nat.add_le_add_left (hu.trans hy') _).trans
      (pow_add_pow_le (Nat.zero_le x) (Nat.zero_le y) (by omega))
  · nlinarith [show 2 * x * y ≤ x ^ 2 + y ^ 2 by exact_mod_cast two_mul_le_add_sq (x : ℤ) (y : ℤ)]

/-- The sieve does not remove prime values. -/
lemma survives (m n d : ℕ) (hd : d ≤ 4) (hn : 8 < n) (hl : n ^ 2 ≤ 4 * m)
    (hp : m.Prime) : n ^ d < m.minFac ^ 3 := by
  rw [hp.minFac_eq]
  have hn' : 64 < n ^ 2 := by nlinarith
  have h : 64 * n ^ d < 64 * m ^ 3 := by
    calc
      64 * n ^ d ≤ 64 * n ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hd)
      _ < n ^ 2 * n ^ 4 := Nat.mul_lt_mul_of_pos_right hn' (by positivity)
      _ = (n ^ 2) ^ 3 := by ring
      _ ≤ (4 * m) ^ 3 := Nat.pow_le_pow_left hl _
      _ = 64 * m ^ 3 := by ring
  omega

/-- The count identity applies to any family satisfying the same bounds. -/
lemma parity_identity (s : Finset ℕ) (F : ℕ → ℕ) (n d : ℕ) (hd : d ≤ 4) (hn : 8 < n)
    (hb : ∀ x ∈ s, 2 ≤ F x ∧ F x ≤ n ^ d ∧ n ^ 2 ≤ 4 * F x) :
    let U := s.filter fun x => n ^ d < (F x).minFac ^ 3
    2 * ((s.filter fun x => (F x).Prime).card : ℤ) +
      (∑ x ∈ U, liouville (F x)) = (U.card : ℤ) := by
  dsimp
  rw [← sum_boole, ← sum_boole, sum_filter, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  obtain ⟨hlo, hhi, hquad⟩ := hb x hx
  by_cases hp : (F x).Prime
  · have hsurv := survives _ _ _ hd hn hquad hp
    rw [if_pos hp, if_pos hsurv, if_pos hsurv, sign_prime hp]
    norm_num
  · by_cases hs : n ^ d < (F x).minFac ^ 3
    · have hc : liouville (F x) = 1 := by
        by_contra hne
        exact (not_le_of_gt hs) ((composite_cost hlo hp hne).trans hhi)
      simp [hp, hs, hc]
    · simp [hp, hs]

lemma representation (h₁ : H1) (h₂ : H2) (d : ℕ) (hlo : 3 ≤ d) (hhi : d ≤ 4)
    (n : ℕ) (hn : 1500 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (x ^ d + y * (y + 1) / 2).Prime := by
  let F (x : ℕ) := x ^ d + (n - x) * (n - x + 1) / 2
  let U := (Ico 1 n).filter fun x => n ^ d < (F x).minFac ^ 3
  let S := (Ico 1 n).filter fun x => (F x).Prime
  have hb (x : ℕ) (hx : x ∈ Ico 1 n) :
      2 ≤ F x ∧ F x ≤ n ^ d ∧ n ^ 2 ≤ 4 * F x := by
    obtain ⟨hx₁, hx₂⟩ := mem_Ico.mp hx
    have h := poly_bounds x (n - x) d hx₁ (by omega) hlo
    rwa [Nat.add_sub_of_le hx₂.le] at h
  have he : 2 * (S.card : ℤ) + (∑ x ∈ U, liouville (F x)) = U.card :=
    parity_identity _ _ _ _ hhi (by omega) hb
  have hpar : 2 * (∑ x ∈ U, liouville (F x)) ≤ (U.card : ℤ) := h₂ d hlo hhi n hn
  have hcount : U.card ≤ 4 * S.card := by omega
  have hpos : 0 < U.card := card_pos.mpr (h₁ d hlo hhi n hn)
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨hmem, hp⟩ := mem_filter.mp hx
  obtain ⟨hx₁, hx₂⟩ := mem_Ico.mp hmem
  exact ⟨x, n - x, hx₁, Nat.sub_pos_of_lt hx₂, Nat.add_sub_of_le hx₂.le, hp⟩

theorem main : H1 → H2 → OMA.R_oeis_a228430_R1_H2_R1.H2 := by
  intro h₁ h₂
  exact ⟨representation h₁ h₂ 4 (by decide) (by decide),
    representation h₁ h₂ 3 (by decide) (by decide)⟩

end OMA.R_oeis_a228430_R1_H2_R1_H2_R3
