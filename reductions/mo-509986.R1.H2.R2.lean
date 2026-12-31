import OMAReductions.R_mo_509986_R1
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp

-- Reduction mo-509986.R1.H2.R2 of step mo-509986.R1.H2
-- Credit: @GTXFerrari

namespace OMA.R_mo_509986_R1_H2_R2

/-!
# A logarithmic moment criterion for Wieferich sparsity

Separate the two possible signs at the half-exponent. Both convergence
hypotheses are open. They allow large isolated jumps in the counting function.

On the scales k = 2^n, each prime q contributes to the normalized counts
starting with the first n for which q ≤ 2^k. The entire geometric tail costs
at most 2 / log₂ q. If every large scale were bad, the resulting summable
sequence would dominate half the harmonic series.
-/

/-- Logarithmic moment of the primes lifting the positive sign. -/
def H1 : Prop :=
  Summable fun q : ℕ =>
    if q.Prime ∧ q ^ 2 ∣ 2 ^ ((q - 1) / 2) - 1 then 1 / (Nat.log 2 q : ℝ) else 0

/-- Logarithmic moment of the primes lifting the negative sign. -/
def H2 : Prop :=
  Summable fun q : ℕ =>
    if q.Prime ∧ q ^ 2 ∣ 2 ^ ((q - 1) / 2) + 1 then 1 / (Nat.log 2 q : ℝ) else 0

lemma split_lift (q : ℕ) (hp : q.Prime) (h : q ^ 2 ∣ 2 ^ (q - 1) - 1) :
    q ^ 2 ∣ 2 ^ ((q - 1) / 2) - 1 ∨ q ^ 2 ∣ 2 ^ ((q - 1) / 2) + 1 := by
  have h2 : q ≠ 2 := by
    rintro rfl
    exact absurd h (by decide)
  let a := 2 ^ ((q - 1) / 2)
  have he : q - 1 = (q - 1) / 2 * 2 := by
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two h2
    omega
  have hprod : q ^ 2 ∣ (a + 1) * (a - 1) := by
    rw [← Nat.sq_sub_sq, one_pow]
    rwa [he, pow_mul] at h
  by_cases hplus : q ∣ a + 1
  · have hminus : ¬q ∣ a - 1 := by
      intro hd
      have ha : 1 ≤ a := Nat.one_le_pow _ _ (by decide)
      have hdiff := Nat.dvd_sub hplus hd
      rw [show a + 1 - (a - 1) = 2 by omega] at hdiff
      exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdiff)
    exact Or.inr (((hp.coprime_iff_not_dvd.mpr hminus).pow_left 2).dvd_of_dvd_mul_right hprod)
  exact Or.inl (((hp.coprime_iff_not_dvd.mpr hplus).pow_left 2).dvd_of_dvd_mul_left hprod)

open Finset

/-- Geometric cost of one prime, with the remainder included. -/
lemma geometric_cost (q : ℕ) (hq : 2 ≤ q) (N : ℕ) (hN : q ≤ 2 ^ (2 ^ N)) :
    (∑ n ∈ range N, if q ≤ 2 ^ (2 ^ n) then 1 / (2 : ℝ) ^ n else 0)
      + 2 / (2 : ℝ) ^ N ≤ 2 / (Nat.log 2 q : ℝ) := by
  have charge (j : ℕ) (hj : q ≤ 2 ^ (2 ^ j)) :
      2 / (2 : ℝ) ^ j ≤ 2 / (Nat.log 2 q : ℝ) := by
    have hl := Nat.log_mono_right (b := 2) hj
    rw [Nat.log_pow (by decide : 1 < 2)] at hl
    exact div_le_div_of_nonneg_left (by norm_num)
      (by exact_mod_cast Nat.log_pos (by decide : 1 < 2) hq) (by exact_mod_cast hl)
  induction N with
  | zero => simpa using charge 0 hN
  | succ N ih =>
    by_cases ht : q ≤ 2 ^ (2 ^ N)
    · rw [sum_range_succ, if_pos ht, add_assoc,
        show 1 / (2 : ℝ) ^ N + 2 / (2 : ℝ) ^ (N + 1) = 2 / 2 ^ N by
          rw [pow_succ]
          field_simp
          ring]
      exact ih ht
    · rw [sum_eq_zero, zero_add]
      · exact charge _ hN
      · intro j hj
        have hle : 2 ^ (2 ^ j) ≤ (2 : ℕ) ^ (2 ^ N) :=
          Nat.pow_le_pow_right (by decide)
            (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (mem_range.mp hj)))
        exact if_neg (fun hj' => ht (hj'.trans hle))

/-- Divergence of the harmonic tail rules out a permanent lower bound. -/
lemma small_indices (b : ℕ → ℝ) (hb : Summable b) (M : ℕ) :
    ∃ n ≥ M, b n ≤ 1 / (2 * ((n : ℝ) + 1)) := by
  by_contra! h
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff (M + 1)).mp
  apply (((summable_nat_add_iff M).mpr hb).mul_left 2).of_nonneg_of_le
  · intro i
    positivity
  · intro i
    have hi := h (i + M) (by omega)
    rw [← Nat.add_assoc, Nat.cast_add, Nat.cast_one]
    linarith [show 1 / ((↑(i + M) : ℝ) + 1) =
        2 * (1 / (2 * ((↑(i + M) : ℝ) + 1))) by field_simp]

/-- A finite double count, uniform in the cutoff. -/
lemma summable_counts (P : ℕ → Prop) [DecidablePred P] (hP : ∀ q, P q → 2 ≤ q)
    (hs : Summable fun q => if P q then 1 / (Nat.log 2 q : ℝ) else 0) :
    Summable fun n : ℕ => ({q : ℕ | q ≤ 2 ^ (2 ^ n) ∧ P q}.ncard : ℝ) / 2 ^ n := by
  let F (n : ℕ) := (range (2 ^ (2 ^ n) + 1)).filter P
  have mem (n q : ℕ) : q ∈ F n ↔ q ≤ 2 ^ (2 ^ n) ∧ P q := by
    simp [F]
  let w (q : ℕ) : ℝ := if P q then 1 / (Nat.log 2 q : ℝ) else 0
  apply summable_of_sum_range_le (c := 2 * ∑' q, w q) (by intro n; positivity)
  intro N
  have row (n : ℕ) (hn : n ∈ range N) :
      ({q : ℕ | q ≤ 2 ^ (2 ^ n) ∧ P q}.ncard : ℝ) / 2 ^ n =
        ∑ q ∈ F N, if q ≤ 2 ^ (2 ^ n) then 1 / (2 : ℝ) ^ n else 0 := by
    have hle : 2 ^ (2 ^ n) ≤ (2 : ℕ) ^ (2 ^ N) :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (mem_range.mp hn).le)
    have hfil : (F N).filter (fun q => q ≤ 2 ^ (2 ^ n)) = F n := by
      ext q
      rw [mem_filter, mem, mem]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hle, h.2⟩, h.1⟩⟩
    have he : {q : ℕ | q ≤ 2 ^ (2 ^ n) ∧ P q} = ↑(F n) :=
      Set.ext fun q => (mem n q).symm
    rw [he, Set.ncard_coe_finset, ← sum_filter, hfil, sum_const, nsmul_eq_mul]
    ring
  rw [sum_congr rfl row, sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show ∑ q ∈ F N, w q ≤ ∑' q, w q from
      hs.sum_le_tsum _ (by intro q _; unfold w; split <;> positivity)) (by norm_num : (0 : ℝ) ≤ 2))
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  obtain ⟨hN, hp⟩ := (mem N q).mp hq
  have ht := geometric_cost q (hP q hp) N hN
  dsimp [w]
  rw [if_pos hp, ← mul_div_assoc, mul_one]
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ 2 / (2 : ℝ) ^ N)).trans ht

theorem main : H1 → H2 → OMA.R_mo_509986_R1.H2 := by
  intro h₁ h₂ M
  let P (q : ℕ) := q.Prime ∧ q ^ 2 ∣ 2 ^ (q - 1) - 1
  let : DecidablePred P := fun q => by unfold P; infer_instance
  have hs : Summable fun q => if P q then 1 / (Nat.log 2 q : ℝ) else 0 := by
    unfold H1 at h₁
    unfold H2 at h₂
    apply (h₁.add h₂).of_nonneg_of_le
    · intro q
      split <;> positivity
    · intro q
      by_cases hp : P q
      · rw [if_pos hp]
        rcases split_lift q hp.1 hp.2 with h | h
        · rw [if_pos (And.intro hp.1 h)]
          exact le_add_of_nonneg_right (by split <;> positivity)
        · rw [if_pos (And.intro hp.1 h)]
          exact le_add_of_nonneg_left (by split <;> positivity)
      · rw [if_neg hp]
        exact add_nonneg (by split <;> positivity) (by split <;> positivity)
  obtain ⟨n, hn, h⟩ := small_indices _ (summable_counts P (fun _ hp => hp.1.two_le) hs) M
  refine ⟨2 ^ n, hn.trans Nat.lt_two_pow_self.le, ?_⟩
  rw [Nat.log_pow (by decide : 1 < 2)]
  have hn' := (div_le_div_iff₀ (by positivity) (by positivity)).mp h
  rw [one_mul, mul_comm] at hn'
  unfold P at hn'
  exact_mod_cast hn'

end OMA.R_mo_509986_R1_H2_R2
