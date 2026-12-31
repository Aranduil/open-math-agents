import OMAReductions.R_oeis_a223088_R1_H2_R2_H1_R1
import Mathlib

-- Reduction oeis-a223088.R1.H2.R2.H1.R1.H2.R1 of step oeis-a223088.R1.H2.R2.H1.R1.H2
-- Credit: @neurofoo
-- Source: https://oeis.org/A223088
-- Parent parity criterion by @Zihanbubu.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402963

/-!
The first six steps include three downward roundings. Their combined
factor is 512 * 116 / (729 * 82), strictly less than 159/160.
The remaining upward roundings can therefore be charged to a fixed
reciprocal budget, with no estimate of the length or the parity count.
Only the first hit matters. The argument uses rational arithmetic.
-/

namespace OMA.R_oeis_a223088_R1_H2_R2_H1_R1_H2_R1

open Finset OMA.S_oeis_a223088

/-- The uniform finite-segment bound, proved below. -/
def H1 : Prop :=
  ∀ x n : ℕ,
    (∑ i ∈ range n, if f^[i] x % 4 = 1 then (1:ℚ) / (3 * (f^[i] x : ℚ) + 1) else 0) ≤ 1/160 →
    (159:ℚ)/160 * (2^(n + ∑ i ∈ range n, f^[i] x % 2) * (f^[n] x : ℚ)) ≤
      3^n * (x : ℚ)

/-- Only the 1 mod 4 terms before the first hit, starting at 116. -/
def H2 : Prop :=
  ∀ n : ℕ, f^[n] 116 = 82 → (∀ j < n, f^[j] 116 ≠ 82) →
    (∑ i ∈ range n, if f^[i] 116 % 4 = 1 then (1:ℚ) / (3 * (f^[i] 116 : ℚ) + 1)
      else 0) ≤ 1/160

lemma charge (x : ℕ) :
    (1 - (if x % 4 = 1 then (1:ℚ)/(3*(x:ℚ)+1) else 0)) *
      (2^(1+x%2) * (f x : ℚ)) ≤ 3*(x:ℚ) := by
  split
  next h =>
    have e : 2^(1+x%2) * f x = 3*x + 1 := by
      rw [show x%2 = 1 by omega]
      change 4 * f x = 3*x + 1
      unfold f
      split_ifs <;> omega
    have eq : (2:ℚ)^(1+x%2) * (f x : ℚ) = 3*(x:ℚ)+1 := by exact_mod_cast e
    rw [eq, sub_mul, one_mul, div_mul_cancel₀ _ (by positivity)]
    exact le_of_eq (by ring)
  next h =>
    have e : 2^(1+x%2) * f x ≤ 3*x := by
      rcases Nat.mod_two_eq_zero_or_one x with he | he <;> rw [he] <;>
        norm_num <;> unfold f <;> split_ifs <;> omega
    rw [sub_zero, one_mul]
    exact_mod_cast e

/-- The accumulated relative loss is at most the sum of the local losses. -/
private lemma segment (z : ℕ → ℕ) (c : ℕ → ℚ) (hc : ∀ i, 0 ≤ c i)
    (step : ∀ i, (1-c i) * ((2:ℚ)^(1+z i%2) * (z (i+1) : ℚ)) ≤ 3*(z i : ℚ))
    (n : ℕ) (small : (∑ i ∈ range n, c i) ≤ 1) :
    (1-∑ i ∈ range n, c i) *
      ((2:ℚ)^(n + ∑ i ∈ range n, z i%2) * (z n : ℚ)) ≤ 3^n * (z 0 : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ] at small
    have hs : 0 ≤ ∑ i ∈ range n, c i := sum_nonneg (fun i _ => hc i)
    have ht : (∑ i ∈ range n, c i) ≤ 1 := (le_add_of_nonneg_right (hc n)).trans small
    have h : 1-((∑ i ∈ range n, c i)+c n) ≤
        (1-∑ i ∈ range n, c i)*(1-c n) := by
      linarith only [mul_nonneg hs (hc n)]
    rw [sum_range_succ, sum_range_succ,
      show n+1+((∑ i ∈ range n, z i%2)+z n%2) =
        (n+∑ i ∈ range n, z i%2)+(1+z n%2) by omega,
      pow_add, pow_succ (3:ℚ)]
    calc
      _ ≤ (1-(∑ i ∈ range n, c i))*(1-c n) *
           ((2:ℚ)^(n+∑ i ∈ range n, z i%2) * 2^(1+z n%2) * (z (n+1):ℚ)) :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ = ((1-∑ i ∈ range n, c i) * (2:ℚ)^(n+∑ i ∈ range n, z i%2)) *
            ((1-c n) * (2^(1+z n%2) * (z (n+1) : ℚ))) := by ring
      _ ≤ ((1-∑ i ∈ range n, c i) * (2:ℚ)^(n+∑ i ∈ range n, z i%2)) *
            (3*(z n : ℚ)) :=
        mul_le_mul_of_nonneg_left (step n) (mul_nonneg (sub_nonneg.mpr ht) (by positivity))
      _ = 3 * ((1-∑ i ∈ range n, c i) *
            ((2:ℚ)^(n+∑ i ∈ range n, z i%2) * (z n : ℚ))) := by ring
      _ ≤ 3 * (3^n * (z 0 : ℚ)) := mul_le_mul_of_nonneg_left (ih ht) (by norm_num)
      _ = _ := by ring

theorem uniformBound : H1 := by
  intro x n h
  let z := fun i : ℕ => f^[i] x
  let c := fun i : ℕ => if z i % 4 = 1 then (1:ℚ)/(3*(z i:ℚ)+1) else 0
  change (∑ i ∈ range n, c i) ≤ 1/160 at h
  have hc (i : ℕ) : 0 ≤ c i := by unfold c; split <;> positivity
  have step (i : ℕ) : (1-c i) * ((2:ℚ)^(1+z i%2) * (z (i+1) : ℚ)) ≤ 3*(z i : ℚ) := by
    rw [show z (i+1) = f (z i) from Function.iterate_succ_apply' f i x]
    exact charge (z i)
  have le : (159:ℚ)/160 ≤ 1-∑ i ∈ range n, c i := by linarith only [h]
  exact (mul_le_mul_of_nonneg_right le
    (show 0 ≤ (2:ℚ)^(n + ∑ i ∈ range n, z i%2) * (z n:ℚ) by positivity)).trans
      (segment z c hc step n (h.trans (by norm_num)))


private lemma joinSteps (x m n : ℕ) :
    (2:ℕ)^(m+n + ∑ i ∈ range (m+n), f^[i] x % 2) =
      2^(m + ∑ i ∈ range m, f^[i] x % 2) *
      2^(n + ∑ i ∈ range n, f^[i] (f^[m] x) % 2) := by
  rw [sum_range_add, ← pow_add]
  have shift (i : ℕ) : f^[m+i] x = f^[i] (f^[m] x) := by
    rw [Nat.add_comm m i, Function.iterate_add_apply]
  simp only [shift]
  exact congrArg (fun e : ℕ => (2:ℕ)^e) (by omega)

private lemma firstHit (hs : H1) (budget : H2) (p : ℕ) (hp : 0 < p)
    (r : f^[p] 82 = 82) (first : ∀ j < p, 0 < j → f^[j] 82 ≠ 82) :
    2^(p + ∑ i ∈ range p, f^[i] 82 % 2) ≤ 3^p := by
  have six : 6 ≤ p := by
    by_contra! h
    have hp1 : 1 ≤ p := hp
    interval_cases p <;> revert r <;> decide
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le six
  have start : f^[6] 82 = 116 := by decide
  have tail (j : ℕ) : f^[6+j] 82 = f^[j] 116 := by
    rw [Nat.add_comm 6 j, Function.iterate_add_apply, start]
  rw [tail] at r
  have no (j : ℕ) (hj : j < n) : f^[j] 116 ≠ 82 := by
    rw [← tail]
    exact first (6+j) (by omega) (by omega)
  have h := hs 116 n (budget n r no)
  rw [r] at h
  rw [joinSteps, start, pow_add (3:ℕ) 6 n,
    show (2:ℕ)^(6 + ∑ i ∈ range 6, f^[i] 82 % 2) = 512 by decide]
  have q : (512:ℚ) * 2^(n + ∑ i ∈ range n, f^[i] 116 % 2) ≤ 3^6 * 3^n := by
    norm_num at h ⊢
    linarith only [h, show 0 ≤ (3:ℚ)^n by positivity]
  exact_mod_cast q

theorem main : H1 → H2 → OMA.R_oeis_a223088_R1_H2_R2_H1_R1.H2 := by
  intro hs budget p hp r
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases first : ∀ j < p, 0 < j → f^[j] 82 ≠ 82
    · exact firstHit hs budget p hp r first
    push Not at first
    obtain ⟨j,hj,hpos,back⟩ := first
    have rr : f^[p-j] 82 = 82 := by
      calc
        f^[p-j] 82 = f^[p-j] (f^[j] 82) := by rw [back]
        _ = f^[p-j+j] 82 := (Function.iterate_add_apply f _ _ _).symm
        _ = 82 := by rw [Nat.sub_add_cancel hj.le, r]
    have a := ih j hj hpos back
    have b := ih (p-j) (by omega) (by omega) rr
    have e := joinSteps 82 j (p-j)
    rw [Nat.add_sub_of_le hj.le, back] at e
    rw [e]
    exact (Nat.mul_le_mul a b).trans_eq (by rw [← pow_add, Nat.add_sub_of_le hj.le])

end OMA.R_oeis_a223088_R1_H2_R2_H1_R1_H2_R1
