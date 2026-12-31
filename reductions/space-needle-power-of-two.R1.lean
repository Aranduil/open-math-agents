import OMAStatements.S_space_needle_power_of_two

-- Reduction space-needle-power-of-two.R1 of Space Needle: does this one-line sequence ever hit a power of two?
-- Credit: @thatoneguy006
-- https://wiki.bbchallenge.org/wiki/Space_Needle, higher-level rules by Katelyn Doucette.
-- Thanks to @Loungeless for the predecessor equation and congruence filters and
-- @pankovpv for the fuel analysis. LTS Wiki lookup on powers mod seven returned
-- OMA.R_Erdos64_erdos_64_R1_H1_R7_H3_R1.residues (signature only).
-- Below we retain the exponent class as well as the residue.

namespace OMA.R_space_needle_power_of_two_R1

open OMA.S_space_needle_power_of_two

/-- Odd predecessors of powers can occur only at 5x = 2·16^q + 3.
Exclude these values at the ends of finite arithmetic prefixes from six. -/
def H1 : Prop :=
  ∀ (X : ℕ → ℕ) (n : ℕ), X 0 = 6 →
    (∀ i, i < n → ∃ a k : ℕ, 0 < a ∧ X i = (2 * a + 1) * 2^k ∧
      X (i + 1) = X i + k + 3 * a) →
    ∀ q : ℕ, 5 * X n ≠ 2 * 2^(4 * q) + 3

/-- Higher valuations. For each candidate exponent m and valuation k the
linear equation fixes at most one possible predecessor. Require avoidance
only after the residue and divisibility tests pass. -/
def H2 : Prop :=
  ∀ (X : ℕ → ℕ) (n : ℕ), X 0 = 6 →
    (∀ i, i < n → ∃ a k : ℕ, 0 < a ∧ X i = (2 * a + 1) * 2^k ∧
      X (i + 1) = X i + k + 3 * a) →
    ∀ k m : ℕ, 2 ≤ k → 2^k + k < 2^m →
      (k % 4 = 0 → 2^m % 5 = (1 + k) % 5) →
      (k % 3 = 1 → 2^m % 7 = (2 + k) % 7) →
      2^m % (2 * 2^k + 3) = (2^k + k) % (2 * 2^k + 3) →
      X n ≠ (2 * ((2^m - (2^k + k)) / (2 * 2^k + 3)) + 1) * 2^k

/-- Factorization together with termination of the actual fuelled loop. -/
lemma split_exists (f x b : ℕ) (pos : 0 < x) (bound : x ≤ f) :
    ∃ a k : ℕ, x = (2 * a + 1) * 2^k ∧ splitOdd f x b = some (b + k) := by
  induction f generalizing x b with
  | zero => omega
  | succ f ih =>
    by_cases even : x % 2 = 0
    · obtain ⟨a, k, eq, answer⟩ := ih (x / 2) (b + 1) (by omega) (by omega)
      refine ⟨a, k + 1, ?_, ?_⟩
      · rw [Nat.pow_succ, ← Nat.mul_assoc, ← eq]
        omega
      · rw [splitOdd, if_pos even, show b + (k + 1) = b + 1 + k by omega]
        exact answer
    · refine ⟨x / 2, 0, ?_, ?_⟩
      · rw [Nat.pow_zero, Nat.mul_one]
        omega
      · simp [splitOdd, even]

lemma factor_step (x a k : ℕ) (eq : x = (2 * a + 1) * 2^k)
    (result : splitOdd x x 0 = some k) (pos : 0 < a) :
    step x = some (x + k + 3 * a) := by
  have hp : 0 < 2^k := Nat.pow_pos_iff.mpr (Or.inl (by decide))
  have half : x / 2^k / 2 = a := by
    rw [eq, Nat.mul_div_cancel _ hp]
    omega
  simp [step, result, half, Nat.ne_of_gt pos]

lemma powers_five (k : ℕ) :
    (k % 4 = 0 ∧ 2^k % 5 = 1) ∨ (k % 4 = 1 ∧ 2^k % 5 = 2) ∨
    (k % 4 = 2 ∧ 2^k % 5 = 4) ∨ (k % 4 = 3 ∧ 2^k % 5 = 3) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    rcases ih with h | h | h | h
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (by omega)))
    · exact Or.inl (by omega)

lemma powers_seven (k : ℕ) :
    (k % 3 = 0 ∧ 2^k % 7 = 1) ∨ (k % 3 = 1 ∧ 2^k % 7 = 2) ∨
    (k % 3 = 2 ∧ 2^k % 7 = 4) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    rcases ih with h | h | h
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
    · exact Or.inl (by omega)

lemma project_eq (a k m d : ℕ)
    (eq : (2 * 2^k + 3) * a + (2^k + k) = 2^m)
    (div : (2 * 2^k + 3) % d = 0) : 2^m % d = (2^k + k) % d := by
  rw [← eq, Nat.add_mod, Nat.mul_mod, div, Nat.zero_mul, Nat.zero_mod,
    Nat.zero_add, Nat.mod_mod]

lemma exclude_hit (h₁ : H1) (h₂ : H2) (X : ℕ → ℕ) (n : ℕ) (base : X 0 = 6)
    (prefixes : ∀ i, i < n → ∃ a k : ℕ, 0 < a ∧ X i = (2 * a + 1) * 2^k ∧
      X (i + 1) = X i + k + 3 * a)
    (a k : ℕ) (pos : 0 < a) (shape : X n = (2 * a + 1) * 2^k) (m : ℕ) :
    X n + k + 3 * a ≠ 2^m := by
  intro hit
  by_cases odd : k = 0
  · subst k
    rw [Nat.pow_zero, Nat.mul_one] at shape
    have hm : m = 4 * (m / 4) := by
      have := powers_five m
      omega
    apply h₁ X n base prefixes (m / 4)
    rw [← hm]
    omega
  have eq : (2 * 2^k + 3) * a + (2^k + k) = 2^m := by
    rw [shape, Nat.add_mul (2 * a) 1, Nat.one_mul, Nat.mul_assoc 2 a] at hit
    rw [Nat.add_mul (2 * 2^k) 3, Nat.mul_assoc 2 (2^k), Nat.mul_comm (2^k) a]
    omega
  have mod5 (h : k % 4 = 0) : 2^m % 5 = (1 + k) % 5 := by
    have val : 2^k % 5 = 1 := by
      have := powers_five k
      omega
    have := project_eq a k m 5 eq (by omega)
    omega
  have mod7 (h : k % 3 = 1) : 2^m % 7 = (2 + k) % 7 := by
    have val : 2^k % 7 = 2 := by
      have := powers_seven k
      omega
    have := project_eq a k m 7 eq (by omega)
    omega
  have high : 2 ≤ k := by
    by_cases one : k = 1
    · have r := mod7 (by omega)
      have := powers_seven m
      omega
    · omega
  have hp : 0 < 2 * 2^k + 3 := by omega
  have hpos := Nat.mul_pos hp pos
  have div := project_eq a k m (2 * 2^k + 3) eq (Nat.mod_self _)
  apply h₂ X n base prefixes k m high (by omega) mod5 mod7 div
  have quotient : (2^m - (2^k + k)) / (2 * 2^k + 3) = a := by
    rw [← eq, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hp]
  rw [quotient]
  exact shape

theorem main : H1 → H2 → type_of% @OMA.S_space_needle_power_of_two.main := by
  intro h₁ h₂
  have trace (n : ℕ) : ∃ X : ℕ → ℕ, X 0 = 6 ∧
      (∀ i, i < n → ∃ a k : ℕ, 0 < a ∧ X i = (2 * a + 1) * 2^k ∧
        X (i + 1) = X i + k + 3 * a) ∧
      run n = some (X n) ∧ 0 < X n ∧ ∀ m : ℕ, X n ≠ 2^m := by
    induction n with
    | zero =>
      refine ⟨fun _ => 6, rfl, fun i hi => by omega, rfl, by decide, ?_⟩
      intro m
      change 6 ≠ 2^m
      have := powers_seven m
      omega
    | succ n ih =>
      obtain ⟨X, base, prefixes, state, pos, safe⟩ := ih
      obtain ⟨a, k, shape, loop⟩ := split_exists (X n) (X n) 0 pos (Nat.le_refl _)
      rw [Nat.zero_add] at loop
      have ha : 0 < a := by
        by_cases e : a = 0
        · rw [e, Nat.mul_zero, Nat.zero_add, Nat.one_mul] at shape
          exact False.elim (safe k shape)
        · omega
      let Y := fun i : ℕ => if i ≤ n then X i else X n + k + 3 * a
      have old (i : ℕ) (hi : i ≤ n) : Y i = X i := if_pos hi
      have last : Y (n + 1) = X n + k + 3 * a := if_neg (by omega)
      refine ⟨Y, (old 0 (by omega)).trans base, ?_, ?_, ?_, ?_⟩
      · intro i hi
        by_cases e : i = n
        · subst i
          rw [old n (Nat.le_refl _), last]
          exact ⟨a, k, ha, shape, rfl⟩
        · rw [old i (by omega), old (i + 1) (by omega)]
          exact prefixes i (by omega)
      · rw [last, run, state]
        exact factor_step (X n) a k shape loop ha
      · rw [last]
        omega
      · rw [last]
        exact exclude_hit h₁ h₂ X n base prefixes a k ha shape
  intro n
  obtain ⟨X, _, _, state, _⟩ := trace n
  rw [state]
  exact Option.some_ne_none _

end OMA.R_space_needle_power_of_two_R1
