import OMAReductions.R_mse_1402023_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
# A uniform exclusion in the exponent for MSE 1402023

Source: https://math.stackexchange.com/questions/1402023
The use of primeFactorsList.count for executable multiplicities follows
@PythonProgrammer77 in proofs/mse-1402023.R1.H1.R1.H2.R1.H2.R1.H1.lean.

For a fixed base m, multiply the divisor sum of m^k by the product of
p - 1 over distinct primes p dividing m. This clears all denominators.
The resulting product V(m,k) grows by at least a factor m at each step.
Its upper bound U(m,k), obtained by dropping each subtraction of one,
grows by exactly that factor. The two sides have respective growth
bounds x and 2n, where x is the divisor sum of n. Once the upper bound
on the slower side falls below the actual value on the faster side,
the strict inequality persists forever. Only the initial segment up to
that separation needs termwise comparisons.
-/

namespace OMA.SigmaSeparation

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def scale (m : ℕ) := ∏ p ∈ m.primeFactors, (p - 1)

def value (m k : ℕ) :=
  ∏ p ∈ m.primeFactors, (p ^ (k * m.primeFactorsList.count p + 1) - 1)

def upper (m k : ℕ) := m ^ k * ∏ p ∈ m.primeFactors, p

def divisorSum (m : ℕ) :=
  ∏ p ∈ m.primeFactors, ∑ i ∈ Finset.range (m.primeFactorsList.count p + 1), p ^ i

def left (x n k : ℕ) := value x k * scale n
def right (x n k : ℕ) := (2 ^ (k + 1) - 1) * value n k * scale x
def leftCap (x n k : ℕ) := upper x k * scale n
def rightCap (x n k : ℕ) := 2 ^ (k + 1) * upper n k * scale x

def separated (x n k : ℕ) : Bool :=
  decide ((x ≤ 2*n ∧ leftCap x n k < right x n k) ∨
    (2*n ≤ x ∧ rightCap x n k < left x n k))

def check (x n : ℕ) : ℕ → ℕ → Bool
  | 0, k => separated x n k
  | f+1, k => separated x n k ||
      (decide (left x n k ≠ right x n k) && check x n f (k+1))

def row (n : ℕ) := check (divisorSum n) n 265 2

theorem divisorSum_eq {m : ℕ} (hm : m ≠ 0) : divisorSum m = σ 1 m := by
  rw [sigma_one_apply, Nat.sum_divisors hm]
  simp only [divisorSum, Nat.primeFactorsList_count_eq]

theorem value_eq {m k : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) :
    value m k = σ 1 (m ^ k) * scale m := by
  rw [sigma_one_apply, Nat.sum_divisors (pow_ne_zero k hm), Nat.primeFactors_pow m hk]
  unfold value scale
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp1 := (Nat.prime_of_mem_primeFactors hp).one_le
  simp only [Nat.primeFactorsList_count_eq, Nat.factorization_pow, Finsupp.smul_apply,
    smul_eq_mul, geom_sum_mul_of_one_le hp1]

theorem value_le {m : ℕ} (hm : m ≠ 0) (k : ℕ) : value m k ≤ upper m k := by
  have he : m ^ k = ∏ p ∈ m.primeFactors, p ^ (k * m.factorization p) := by
    calc
      _ = (∏ p ∈ m.primeFactors, p ^ m.factorization p) ^ k :=
        congrArg (fun a : ℕ => a ^ k) (Nat.prod_primeFactors_pow_factorization hm)
      _ = _ := by
        rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl fun p _ => by rw [mul_comm k, pow_mul]
  unfold upper value
  rw [he, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p _ => ?_
  rw [Nat.primeFactorsList_count_eq, pow_succ]
  exact Nat.sub_le _ _

theorem value_step {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    m * value m k ≤ value m (k+1) := by
  unfold value
  nth_rw 1 [Nat.prod_primeFactors_pow_factorization hm]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
  have hpos : 0 < p ^ m.factorization p :=
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  rw [Nat.primeFactorsList_count_eq, add_mul, one_mul,
    show k * m.factorization p + m.factorization p + 1 =
      m.factorization p + (k * m.factorization p + 1) by omega, pow_add p (m.factorization p),
    Nat.mul_sub, mul_one]
  exact Nat.sub_le_sub_left hpos _

theorem upper_step (m k : ℕ) : upper m (k+1) = m * upper m k := by
  unfold upper
  rw [pow_succ']
  ac_rfl

theorem forever {u v : ℕ → ℕ} {a b t : ℕ}
    (hb : 0 < b) (hab : a ≤ b) (h : u t < v t)
    (hu : ∀ k, u (k+1) = a * u k) (hv : ∀ k, b * v k ≤ v (k+1)) :
    ∀ k, t ≤ k → u k < v k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    rw [hu]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hab)
      (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ih hb) (hv k))

theorem separated_sound {x n t : ℕ} (hx : 0 < x) (hn : 0 < n)
    (hs : separated x n t = true) (k : ℕ) (hk : t ≤ k) :
    left x n k ≠ right x n k := by
  unfold separated at hs
  rcases of_decide_eq_true hs with ⟨hle, h⟩ | ⟨hle, h⟩
  · have hc : leftCap x n k < right x n k := by
      refine forever (a := x) (b := 2*n) (by omega) hle h ?_ ?_ k hk
      · intro i
        unfold leftCap
        rw [upper_step, mul_assoc]
      · intro i
        unfold right
        have h2 : 2 * (2 ^ (i+1) - 1) ≤ 2 ^ (i+1+1) - 1 := by
          rw [pow_succ _ (i+1)]
          omega
        calc
          _ = (2 * (2 ^ (i+1) - 1)) * (n * value n i) * scale x := by ac_rfl
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul h2 (value_step hn.ne' i))
    exact ne_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_right _ (value_le hx.ne' k)) hc)
  · have hc : rightCap x n k < left x n k := by
      refine forever (a := 2*n) (b := x) hx hle h ?_ ?_ k hk
      · intro i
        unfold rightCap
        rw [upper_step, pow_succ' _ (i+1)]
        ac_rfl
      · intro i
        unfold left
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (value_step hx.ne' i)
    have hr : right x n k ≤ rightCap x n k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.sub_le _ _) (value_le hn.ne' k))
    exact ne_of_gt (lt_of_le_of_lt hr hc)

theorem check_sound {x n : ℕ} (hx : 0 < x) (hn : 0 < n) (f t : ℕ)
    (hc : check x n f t = true) (k : ℕ) (hk : t ≤ k) :
    left x n k ≠ right x n k := by
  induction f generalizing t with
  | zero => exact separated_sound hx hn hc k hk
  | succ f ih =>
    rw [check, Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with h | ⟨hne, h⟩
    · exact separated_sound hx hn h k hk
    · rcases eq_or_lt_of_le hk with he | he
      · subst t
        exact of_decide_eq_true hne
      · exact ih (t+1) h he

set_option maxRecDepth 2000 in
set_option maxHeartbeats 6000000 in
theorem table : (List.range 600).all (fun i => row (601+i)) = true := by
  decide +kernel

/-- The exponent can be chosen independently of the number of divisors. -/
theorem all_exponents {n k : ℕ} (lo : 600 < n) (hi : n ≤ 1200) (hk : 2 ≤ k) :
    σ 1 ((σ 1 n) ^ k) ≠ (2 ^ (k + 1) - 1) * σ 1 (n ^ k) := by
  have hn : 0 < n := by omega
  have hx := sigma_pos 1 n hn.ne'
  have hk0 : k ≠ 0 := by omega
  have hr := List.all_eq_true.mp table (n-601) (List.mem_range.mpr (by omega))
  change row (601 + (n - 601)) = true at hr
  rw [show 601 + (n - 601) = n by omega, row, divisorSum_eq hn.ne'] at hr
  have hne := check_sound hx hn 265 2 hr k hk
  intro h
  apply hne
  unfold left right
  rw [value_eq hx.ne' hk0, value_eq hn.ne' hk0, h]
  ac_rfl

end OMA.SigmaSeparation

theorem OMA.solution : OMA.R_mse_1402023_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n p lo hi hn _ _ _ h
  have hk : 2 ≤ ArithmeticFunction.sigma 0 n := by
    rw [ArithmeticFunction.sigma_zero_apply]
    exact Finset.one_lt_card.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne', n,
      Nat.mem_divisors_self n hn.ne', by omega⟩
  exact (OMA.SigmaSeparation.all_exponents lo hi hk h).elim
