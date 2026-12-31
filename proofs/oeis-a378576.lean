import OMAStatements.S_oeis_a378576
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
open OMA.S_oeis_a378576 Finset

variable {g a : ℕ → ℤ}

lemma high (z : g 0 = 0) (k n : ℕ) (h : n < k) : powSeq g k n = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [powSeq]
    refine sum_eq_zero fun i hi => ?_
    rw [mem_range] at hi
    by_cases e : i=0
    · simp [e,z]
    rw [ih _ (by omega),mul_zero]

-- For a geometric inner series, multiplying a power by 1-rx
-- leaves the preceding power times x.
lemma nextP (z : g 0 = 0) (r : ℤ) (m k : ℕ)
    (h : ∀ i ≤ m, g (i+1) ≡ r*g i + (if i=0 then 1 else 0) [ZMOD 5]) :
    powSeq g (k+1) (m+1) ≡ r*powSeq g (k+1) m + powSeq g k m [ZMOD 5] := by
  have e := Int.ModEq.sum (s:=range (m+1)) fun i hi =>
    (h i (Nat.le_of_lt_succ (mem_range.mp hi))).mul_right (powSeq g k (m-i))
  rw [powSeq,powSeq,sum_range_succ',z,zero_mul,add_zero]
  simpa [add_mul,ite_mul,sum_add_distrib,mul_assoc,← mul_sum] using e

lemma geo (z : a 0 = 0) (n) (h : ∀ i, 1 ≤ i → i ≤ n → a i ≡ 1 [ZMOD 5]) (k) :
    iterComp a k 0 = 0 ∧ ∀ m < n, iterComp a k (m+1) ≡
      (k:ℤ)*iterComp a k m + (if m=0 then 1 else 0) [ZMOD 5] := by
  induction k with
  | zero => simp [iterComp]
  | succ k ih =>
    let u := iterComp a k
    have c (m) (l : m ≤ n) :
        comp a u m ≡ ∑ i ∈ range m, powSeq u (i+1) m [ZMOD 5] := by
      rw [comp,sum_range_succ',z,zero_mul,add_zero]
      refine Int.ModEq.sum fun i hi => ?_
      rw [mem_range] at hi
      simpa using (h (i+1) (by omega) (by omega)).mul_right (powSeq u (i+1) m)
    refine ⟨by simp [iterComp,comp,z],fun m hm => ?_⟩
    have e := Int.ModEq.sum (s:=range (m+1)) fun i _ =>
      nextP (g:=u) ih.1 k m i (fun j l => ih.2 j (by omega))
    rw [sum_add_distrib,← mul_sum,sum_range_succ (fun i => powSeq u (i+1) m) m,high (g:=u) ih.1 (m+1) m (by omega),add_zero,
      sum_range_succ' (fun i => powSeq u i m),powSeq] at e
    rw [iterComp,iterComp]
    refine ((c _ hm).trans e).trans ?_
    simpa [add_mul,add_assoc] using
      (((c m hm.le).symm.mul_left ((k:ℤ)+1)).add_right (if m=0 then 1 else 0))

theorem OMA.solution : type_of% @OMA.S_oeis_a378576.main := by
  intro a z h n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro l
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨b,f⟩ := geo z n (fun i p q => ih i (by omega) p) 6
      rw [h]
      cases n with
      | zero => simp [b]
      | succ m =>
        have u := f m (Nat.lt_succ_self _)
        have v := ih (m+1) (by omega) (by omega)
        rw [h] at v
        simp only [Nat.succ_ne_zero,if_false,zero_add]
        unfold Int.ModEq at *
        split at u <;> simp_all <;> omega
