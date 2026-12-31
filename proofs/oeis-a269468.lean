import OMAStatements.S_oeis_a269468

/-!
# A269468 by inclusion–exclusion

A four-letter word fails the repeated-values condition exactly when its first
three or last three letters agree. For an alphabet of size m, each bad event
has m^2 words and their intersection has m words. The count is therefore
m^4 - 2*m^2 + m. Taking m = n+1 and comparing coefficients proves the full
generating-function identity.

The finite-product cardinality bridge is retained from the incumbent proof;
the general finite-state recurrence is replaced by the two-event count.
-/

namespace A269468InclusionExclusion

open Finset OMA.S_oeis_a269468

def cnt (N : ℕ) : ℕ → (List ℕ → Bool) → ℕ
  | 0, P => if P [] then 1 else 0
  | L + 1, P => ∑ a ∈ range N, cnt N L (fun t => P (a :: t))

lemma card_cnt (N : ℕ) : ∀ (L : ℕ) (P : List ℕ → Bool),
    ((Fintype.piFinset fun _ : Fin L => range N).filter
      (fun v => P (List.ofFn v) = true)).card = cnt N L P
  | 0, P => by
    rw [cnt]
    by_cases h : P [] = true
    · rw [if_pos h]
      rw [Finset.filter_true_of_mem (fun v _ => by simpa [List.ofFn_zero] using h)]
      simp
    · rw [if_neg h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _; simpa [List.ofFn_zero] using h
  | L + 1, P => by
    rw [cnt, Finset.card_filter]
    have e := Finset.filter_piFinset_eq_map_consEquiv
      (fun _ : Fin (L + 1) => range N) (fun _ => True)
    rw [Finset.filter_true_of_mem (fun _ _ => trivial),
      Finset.filter_true_of_mem (fun _ _ => trivial)] at e
    rw [e, Finset.sum_map, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a _
    rw [← card_cnt N L (fun t => P (a :: t)), Finset.card_filter]
    apply Finset.sum_congr rfl
    intro t _
    simp [List.ofFn_succ, Fin.consEquiv]

lemma good_indicator (a b c d : ℕ) :
    (if (repVals [a,b,c,d]).IsChain (· ≠ ·) then (1 : ℚ) else 0) =
      1 - (if b = a ∧ c = a then 1 else 0)
        - (if c = b ∧ d = b then 1 else 0)
        + (if b = a ∧ c = a ∧ d = a then 1 else 0) := by
  by_cases hab : b = a <;> by_cases hbc : c = b <;> by_cases hcd : d = c <;>
    simp_all [repVals] <;> omega

lemma total (N : ℕ) :
    (∑ a ∈ range N, ∑ b ∈ range N, ∑ c ∈ range N, ∑ d ∈ range N,
      if (repVals [a,b,c,d]).IsChain (· ≠ ·) then (1 : ℚ) else 0) =
      (N : ℚ)^4 - 2*N^2 + N := by
  simp only [good_indicator, sum_sub_distrib, sum_add_distrib]
  simp [ite_and, Finset.sum_ite_irrel, -Finset.mem_range]
  ring

lemma count_eq (n : ℕ) :
    (a n : ℚ) = ((n : ℚ) + 1)^4 - 2*(n+1)^2 + (n+1) := by
  have h : a n = cnt (n + 1) 4
      (fun l => decide ((repVals l).IsChain (· ≠ ·))) := by
    simpa only [a, decide_eq_true_eq] using
      card_cnt (n + 1) 4 (fun l => decide ((repVals l).IsChain (· ≠ ·)))
  rw [h]
  simp only [cnt, Bool.decide_iff]
  push_cast
  simpa using total (n + 1)

end A269468InclusionExclusion

open PowerSeries OMA.S_oeis_a269468 A269468InclusionExclusion in
theorem OMA.solution : type_of% @OMA.S_oeis_a269468.main := by
  ring_nf
  ext (_|_|_|_|_|m) <;>
    simp [←map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',count_eq] <;> norm_num <;> ring
