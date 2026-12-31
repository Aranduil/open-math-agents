import FormalConjectures.Books.UniformDistributionOfSequences.Equidistribution
import Mathlib

/-!
# A geometric series from integer carries

The coefficients depend only on the integer sequence z(n) = floor(3^n / 2^n).
For each successive carry, test the four symbols in the fixed order 1, 0, 2, -1.
A length k block passes if at arbitrarily large cutoffs N it occurs among
the first N starting positions at least N / 4^k times. These are arithmetic
predicates, not an effective claim about deciding the tests.

The series has terms c(k) (2/3)^k / 3. The exact error identity for an
occurrence of a prefix gives the approximation and the frequency bound
supplies arbitrarily late distinct witnesses.
-/

open Filter Finset
open scoped Topology Classical

namespace CarrySeries

noncomputable def z (n : ℕ) : ℤ := ⌊(3 / 2 : ℝ) ^ n⌋

noncomputable def digit (n : ℕ) : ℤ := 2 * z (n+1) - 3 * z n

noncomputable def f (n : ℕ) : ℝ := Int.fract ((3 / 2 : ℝ) ^ n)

theorem step (n : ℕ) : (digit n : ℝ) = 3 * f n - 2 * f (n+1) := by
  unfold f Int.fract digit z
  push_cast
  rw [pow_succ]
  ring

theorem bounds (n : ℕ) : -1 ≤ digit n ∧ digit n ≤ 2 := by
  have h₁ : 0 ≤ f n := Int.fract_nonneg _
  have h₂ : f n < 1 := Int.fract_lt_one _
  have h₃ : 0 ≤ f (n+1) := Int.fract_nonneg _
  have h₄ : f (n+1) < 1 := Int.fract_lt_one _
  have lo : (-2:ℝ) < digit n := by linarith [step n]
  have hi : (digit n : ℝ) < 3 := by linarith [step n]
  have h : -2 < digit n := by exact_mod_cast lo
  have h' : digit n < 3 := by exact_mod_cast hi
  omega

/- Count occurrences at the first N positions. A block qualifies at level k
if it occurs at least N / 4^k times for arbitrarily large cutoffs N. -/
noncomputable def count (P : ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | n+1 => count P n + if P n then 1 else 0

def frequent (k : ℕ) (P : ℕ → Prop) : Prop :=
  ∃ᶠ N : ℕ in atTop, N ≤ 4^k * count P N

def extend (k : ℕ) (P : ℕ → Prop) (d : ℤ) (n : ℕ) : Prop :=
  P n ∧ digit (n+k) = d

noncomputable def nextDigit (k : ℕ) (P : ℕ → Prop) : ℤ := by
  classical
  exact if frequent (k+1) (extend k P 1) then 1
    else if frequent (k+1) (extend k P 0) then 0
    else if frequent (k+1) (extend k P 2) then 2 else -1

noncomputable def rows : ℕ → ℕ → Prop
  | 0 => fun _ => True
  | k+1 => extend k (rows k) (nextDigit k (rows k))

noncomputable def coeff (k : ℕ) : ℤ := nextDigit k (rows k)

theorem split_count (P : ℕ → Prop) (k N : ℕ) :
    count P N = count (extend k P 1) N + count (extend k P 0) N +
      count (extend k P 2) N + count (extend k P (-1)) N := by
  classical
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [count, count, count, count, count, ih]
    have h := bounds (n+k)
    by_cases hp : P n
    · have hd : digit (n+k) = -1 ∨ digit (n+k) = 0 ∨ digit (n+k) = 1 ∨
          digit (n+k) = 2 := by omega
      rcases hd with d | d | d | d <;> simp [extend, hp, d] <;> omega
    · simp [extend, hp]

theorem frequent_next {k : ℕ} {P : ℕ → Prop} (h : frequent k P) :
    frequent (k+1) (extend k P (nextDigit k P)) := by
  classical
  unfold nextDigit
  split
  · assumption
  split
  · assumption
  split
  · assumption
  rename_i h1 h0 h2
  by_contra hm
  unfold frequent at h h1 h0 h2 hm
  simp only [Filter.not_frequently, not_le] at h1 h0 h2 hm
  obtain ⟨N, hN, ha, hb, hc, hd⟩ :=
    (h.and_eventually (h1.and (h0.and (h2.and hm)))).exists
  rw [split_count P k N] at hN
  rw [pow_succ] at ha hb hc hd
  linarith

theorem frequent_rows (k : ℕ) : frequent k (rows k) := by
  induction k with
  | zero =>
    have c : ∀ n, count (rows 0) n = n := by
      classical
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [count, ih, if_pos (show rows 0 n from trivial)]
    unfold frequent
    apply Eventually.frequently
    filter_upwards with n
    simp [c]
  | succ k ih =>
    rw [rows]
    exact frequent_next ih

theorem unbounded (k M : ℕ) : ∃ n ≥ M, rows k n := by
  classical
  by_contra! h
  have c : ∀ n, count (rows k) n ≤ min n M := by
    intro n
    induction n with
    | zero => simp [count]
    | succ n ih =>
      rw [count]
      split
      · rename_i hx
        have hlt : n < M := lt_of_not_ge fun he => h n he hx
        omega
      · omega
  obtain ⟨N,hN,hM⟩ := ((frequent_rows k : ∃ᶠ N : ℕ in atTop, N ≤ 4^k * count (rows k) N).and_eventually
    (eventually_gt_atTop (4^k*M))).exists
  exact (not_le.mpr hM) (hN.trans (Nat.mul_le_mul_left _ ((c N).trans (min_le_right _ _))))

noncomputable def term (k : ℕ) : ℝ := (2 / 3 : ℝ)^k * (coeff k : ℝ) / 3

theorem approx (n k : ℕ) (h : rows k n) :
    f n = (∑ j ∈ range k, term j) + (2 / 3 : ℝ)^k * f (n+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    change rows k n ∧ digit (n+k) = coeff k at h
    rw [sum_range_succ, term, ← h.2, step, pow_succ, ih h.1, ← Nat.add_assoc]
    ring

theorem converges : Summable term := by
  apply Summable.of_norm_bounded
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num))
  intro k
  obtain ⟨n, -, hn⟩ := unbounded (k+1) 0
  change rows k n ∧ digit (n+k) = coeff k at hn
  obtain ⟨h₁,h₂⟩ := bounds (n+k)
  have h₃ : (-1:ℝ) ≤ digit (n+k) := by exact_mod_cast h₁
  have h₄ : (digit (n+k) : ℝ) ≤ 2 := by exact_mod_cast h₂
  rw [Real.norm_eq_abs, term, ← hn.2, abs_le]
  have hp : 0 ≤ (2/3:ℝ)^k := by positivity
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h₃ hp, mul_le_mul_of_nonneg_left h₄ hp]

end CarrySeries

open CarrySeries

noncomputable def OMA.answer : ℝ := ∑' k : ℕ, term k

theorem OMA.solution : Equidistribution.isAccumulationPoint_three_halves_pow.answer =
    OMA.answer → type_of% @Equidistribution.isAccumulationPoint_three_halves_pow := by
  intro hv
  rw [hv]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have ht : Tendsto (fun k => ∑ i ∈ range k, term i) atTop (𝓝 OMA.answer) :=
    converges.hasSum.tendsto_sum_nat
  have hg := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)
  obtain ⟨k, hk, hgk⟩ := ((ht.eventually (Metric.ball_mem_nhds _ (half_pos hε))).and
    (hg.eventually (gt_mem_nhds (half_pos hε)))).exists
  have hvary : ∃ n, rows k n ∧ f n ≠ OMA.answer := by
    obtain ⟨n, -, hn⟩ := unbounded k 0
    obtain ⟨m, hm, hm'⟩ := unbounded k (n+1)
    by_cases he : f n = OMA.answer
    · refine ⟨m, hm', fun e => ?_⟩
      have inj : Function.Injective f := Equidistribution.fract_three_halves_pow_injective
      have := inj (e.trans he.symm)
      omega
    · exact ⟨n, hn, he⟩
  obtain ⟨n, hn, hne⟩ := hvary
  refine ⟨f n, ⟨⟨n, rfl⟩, hne⟩, ?_⟩
  have he : dist (f n) (∑ i ∈ range k, term i) < ε/2 := by
    rw [Real.dist_eq, approx n k hn, add_sub_cancel_left,
        abs_of_nonneg (mul_nonneg (by positivity) (show 0 ≤ f (n+k) from Int.fract_nonneg _))]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity)
      (show f (n+k) ≤ 1 from (Int.fract_lt_one _).le)) hgk
  change dist (∑ i ∈ range k, term i) OMA.answer < ε/2 at hk
  rw [dist_comm]
  exact (dist_triangle (f n) (∑ i ∈ range k, term i) OMA.answer).trans_lt
    ((add_lt_add he hk).trans_eq (add_halves ε))
