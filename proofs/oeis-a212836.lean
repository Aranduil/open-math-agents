import OMAStatements.S_oeis_a212836

open Fin Finset OMA.S_oeis_a212836

-- With middle letter fixed, the endpoint choices are independent.
private theorem count (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℤ) = (n : ℤ)^3 + 3*(n : ℤ)^2 - n - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let allowed (b : Fin (k+2)) := univ.filter (fun x : Fin (k+2) => ¬ adj (k+1) b x)
  have fiber (b : Fin (k+2)) :
      ((univ.filter (good (k+1))).filter (fun f => f 1 = b)).card = (allowed b).card ^ 2 := by
    rw [sq, ← card_product]
    refine card_nbij' (fun f => (f 0, f 2)) (fun p => ![p.1,b,p.2]) ?_ ?_ ?_ ?_
    · simp [Set.MapsTo, allowed, good, adj]
      grind
    · simp [Set.MapsTo, allowed, good, adj]
      grind
    · intro f hf
      have hb := (mem_filter.mp hf).2
      funext i
      fin_cases i
      · rfl
      · exact hb.symm
      · rfl
    · intro p _
      rfl
  have h : a (k+1) = ∑ b : Fin (k+2), (allowed b).card ^ 2 := by
    simp_rw [← fiber]
    simpa [a] using (sum_card_fiberwise_eq_card_filter
      (univ.filter (good (k+1))) univ (fun f => f 1)).symm
  have left : allowed 0 = univ.erase (last (k+1)) := by
    ext x
    simp only [allowed, adj, mem_filter, mem_univ, mem_erase, Fin.ext_iff, val_last, val_zero, ne_eq, true_and, and_true]
    omega
  have right : allowed (last (k+1)) = univ.erase 0 := by
    ext x
    simp only [allowed, adj, mem_filter, mem_univ, mem_erase, Fin.ext_iff, val_last, val_zero, ne_eq, true_and, and_true]
    omega
  have middle (b : Fin k) : allowed b.castSucc.succ = univ := by
    ext
    simp [allowed, adj, show b.val ≠ k by omega]
  rw [h, sum_univ_succ, sum_univ_castSucc]
  simp [middle, left, right]
  ring

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a212836.main := by
  refine ⟨count, ?_, ?_⟩
  · have c (n : ℕ) : (a (n+1) : ℚ) = (n+1 : ℚ)^3+3*(n+1 : ℚ)^2-(n+1)-1 := by
      exact_mod_cast count (n+1) (by omega)
    rw [show (1-X : ℚ⟦X⟧)^4 = 1-X*4+X^2*6-X^3*4+X^4 by ring]
    ext n
    rcases n with _|_|_|_|_|n <;>
      simp [mul_add, mul_sub, ← mul_assoc, ← map_ofNat C, pow_succ, coeff_succ_mul_X, c, coeff_X] <;> ring
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp (disch := omega) [count]
    ring