import OMAReductions.R_oeis_a273286_R1_H1_R1
import Mathlib.NumberTheory.Chebyshev

namespace A273286GrowingPrime

open OMA.S_oeis_a273286
open Filter

private theorem eventual_q_bound :
    ∃ Q : ℕ, ∀ n p q : ℕ, Q ≤ q → D n p q →
      Real.log (q : ℝ) ≤ (Real.log 4 + 1) * (Nat.primeCounting p : ℝ) := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))
  refine ⟨⌈X⌉₊, ?_⟩
  intro n p q hqX h
  obtain ⟨hp,hq,_,rfl,heq⟩ := h
  have realX : X ≤ (q : ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast hqX)
  have hpi : (Nat.primeCounting q : ℝ) ≤
      (Real.log 4 + 1) * (q : ℝ) / Real.log (q : ℝ) := by
    simpa using hX q realX
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hq0 : (0 : ℝ) < q := by linarith
  have hlog := Real.log_pos hq1
  have hsum : q ≤ Nat.primeCounting p * Nat.primeCounting q := by
    rw [heq]
    have hmem : p+q ∈ (p+q).divisors :=
      Nat.mem_divisors_self _ (Nat.add_pos_right p hq.pos).ne'
    have hlarge : p+q ≤ ∑ d ∈ (p+q).divisors, d :=
      Finset.single_le_sum (f:=fun d : ℕ => d) (fun d _ => Nat.zero_le d) hmem
    exact (Nat.le_add_left q p).trans hlarge
  have hreal : (q : ℝ) ≤ (Nat.primeCounting p : ℝ) * (Nat.primeCounting q : ℝ) := by
    exact_mod_cast hsum
  apply le_of_mul_le_mul_left _ hq0
  calc
    (q : ℝ) * Real.log (q : ℝ) ≤
        ((Nat.primeCounting p : ℝ) * (Nat.primeCounting q : ℝ)) * Real.log (q : ℝ) :=
      mul_le_mul_of_nonneg_right hreal hlog.le
    _ = (Nat.primeCounting p : ℝ) * ((Nat.primeCounting q : ℝ) * Real.log (q : ℝ)) := by ring
    _ ≤ (Nat.primeCounting p : ℝ) * ((Real.log 4 + 1) * (q : ℝ)) :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ hlog).mp hpi) (by positivity)
    _ = (q : ℝ) * ((Real.log 4 + 1) * (Nat.primeCounting p : ℝ)) := by ring

theorem result : OMA.R_oeis_a273286_R1_H1_R1.H1 := by
  refine ⟨eventual_q_bound, ?_⟩
  constructor
  · intro hn B
    obtain ⟨Q,hQ⟩ := eventual_q_bound
    let b : ℝ := Real.exp ((Real.log 4 + 1) * (Nat.primeCounting B : ℝ))
    let T := max Q ⌈b⌉₊
    obtain ⟨n,p,q,hnT,h⟩ := hn (2*T)
    have hpair := h.2.2.2.1
    have hpq := h.2.2.1
    have hlarge : T < q := by omega
    have hQq : Q ≤ q := (le_max_left _ _).trans hlarge.le
    refine ⟨n,p,q,?_,h⟩
    by_contra! hsmall
    have hpi : (Nat.primeCounting p : ℝ) ≤ (Nat.primeCounting B : ℝ) := by
      exact_mod_cast Nat.monotone_primeCounting hsmall
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hlog := (hQ n p q hQq h).trans (mul_le_mul_of_nonneg_left hpi (by linarith))
    have hq0 : (0 : ℝ) < q := by exact_mod_cast h.2.1.pos
    have hreal := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hq0] at hreal
    change (q : ℝ) ≤ b at hreal
    have hceil : ⌈b⌉₊ < q := (le_max_right _ _).trans_lt hlarge
    exact (not_lt_of_ge hreal) ((Nat.le_ceil b).trans_lt (by exact_mod_cast hceil))
  · intro hp B
    obtain ⟨n,p,q,hbp,h⟩ := hp B
    have hsum := h.2.2.2.1
    exact ⟨n,p,q,by omega,h⟩

end A273286GrowingPrime

theorem OMA.solution : OMA.R_oeis_a273286_R1_H1_R1.H1 :=
  A273286GrowingPrime.result
