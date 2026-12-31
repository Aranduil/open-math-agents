import OMAReductions.R_oeis_a276711_R1_H2_R1_H2_R2_H1_R1

-- Step oeis-a276711.R1.H2.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a276711.R1.H2.R1.H2.R2.H1.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ n : ℕ, 5200 < n → n ≤ 10400 → n ≠ 11 ^ 6 → (∀ b : ℕ, n ≠ (b+1)^2) →     (∀ y : ℕ, ¬ Nat.Prime (n - y^2)) →     ∃ x r : ℕ, 2 ≤ x ∧ r.Prime ∧ 3 ≤ r ∧ x^3 ≤ n-2 ∧ 2^r ≤ n-2 ∧       Nat.Prime (n - x^r)


/-
Finite verification on the band 5200 < n ≤ 10400.  A kernel-evaluated Boolean test `chk n`
finds, for each n in the band, one of three things:
  * some y ≤ 90 with n - y^2 prime (trial division), which contradicts the last hypothesis;
  * some b with n = (b+1)^2, which contradicts the square hypothesis;
  * n = 9634, the only value where the conclusion is really needed: 9634 - 17^3 = 4721 is prime.
-/

namespace OMAa276711band

def tdiv (q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, d => decide (q < d*d) || (decide (q % d ≠ 0) && tdiv q f (d+1))

def isP (q : ℕ) := decide (2 ≤ q) && tdiv q q 2

lemma sound (q : ℕ) (h : isP q) : q.Prime := by
  simp [isP] at h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h.1, ?_⟩
  have aux (f d m : ℕ) (a : tdiv q f d) (b : d ≤ m) (c : m*m ≤ q) (e : m ∣ q) : False := by
    induction f generalizing d with
    | zero => simp [tdiv] at a
    | succ f ih =>
      simp [tdiv] at a
      rcases a with a | ⟨a, g⟩
      · exact (Nat.not_lt_of_le (Nat.le_trans (Nat.mul_le_mul b b) c)) a
      · rcases Nat.eq_or_lt_of_le b with rfl | lt
        · exact a (Nat.mod_eq_zero_of_dvd e)
        · exact ih _ g lt
  exact fun m b c ↦ aux q 2 m h.2 b (Nat.le_sqrt.mp c)

def chk (n : ℕ) := (List.range 91).any (fun y => isP (n - y^2)) ||
  ((List.range 102).any (fun b => decide (n = (b+1)^2)) || decide (n = 9634))

def block (j : ℕ) := (List.range 400).all (fun i => chk (5201 + j*400 + i))

set_option maxHeartbeats 40000000 in
lemma blocks (j : ℕ) (hj : j < 13) : block j := by
  interval_cases j <;> decide +kernel

end OMAa276711band

open OMAa276711band
theorem OMA.solution : OMA.R_oeis_a276711_R1_H2_R1_H2_R2_H1_R1.H1 := by
  intro n lo hi _ sq hy
  let j := (n-5201)/400
  have h := List.all_eq_true.mp (blocks j (by unfold j; omega))
    ((n-5201)%400) (List.mem_range.mpr (by omega))
  rw [show 5201 + j*400 + (n-5201)%400 = n by unfold j; omega] at h
  simp only [chk, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨y, _, p⟩ | ⟨b, _, e⟩ | rfl
  · exact (hy y (sound _ p)).elim
  · exact (sq b e).elim
  · exact ⟨17, 3, by decide, Nat.prime_three, by decide, by decide, by decide,
      sound _ (by decide +kernel)⟩
