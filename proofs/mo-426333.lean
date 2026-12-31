import OMAStatements.S_mo_426333
import Mathlib

-- Source: https://mathoverflow.net/questions/426333
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/767afb02de7714a93b1f35be8d0a614004646331/proofs/mo-426333.lean
-- Airy equation and initial values: https://dlmf.nist.gov/9.2

open OMA.S_mo_426333
theorem OMA.solution : type_of% @OMA.S_mo_426333.main := by
  intro f c hc hs ode h0 h1
  -- Differentiate the Airy equation successively, retaining just two lower orders.
  let D := fun n => iteratedDeriv n f
  have hd (n : ℕ) (x : ℝ) : HasDerivAt (D n) (D (n+1) x) x := by
    simpa only [D, iteratedDeriv_succ] using ((hs.differentiable_iteratedDeriv n (by exact_mod_cast ENat.natCast_lt_top n)) x).hasDerivAt
  have recu (n : ℕ) : D (n+3) = fun x => x * D (n+1) x + (n+1 : ℕ) * D n x := by
    induction n with
    | zero =>
      funext x
      have eq2 : D 2 = fun x => x * D 0 x := by simpa [D] using funext ode
      have h := (hd 2 x)
      rw [eq2] at h
      have e := h.unique ((hasDerivAt_id x).mul (hd 0 x))
      simpa [id, add_comm] using e
    | succ n ih =>
      funext x
      have h := hd (n+3) x
      rw [ih] at h
      have e := h.unique (((hasDerivAt_id x).mul (hd (n+1) x)).add ((hd n x).const_mul ((n+1 : ℕ) : ℝ)))
      convert e using 1 <;> push_cast <;> simp [id] <;> ring
  have env (x : ℝ) : 0 ≤ envelope c x := by unfold envelope decay; positivity
  let P := fun (k : ℕ) => ∃ C : ℝ, 0 < C ∧ ∀ x, |D k x| ≤ C * (1 + |x|) ^ ((k : ℝ)/2) * envelope c x
  have allk (k : ℕ) : P k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 => exact ⟨1, by norm_num, by simpa [D] using h0⟩
      | 1 =>
        refine ⟨1, by norm_num, ?_⟩
        intro x
        have ha : 0 < 1 + max (-x) 0 := by positivity
        have hb : 1 + max (-x) 0 ≤ 1 + |x| := by simp [neg_le_abs, abs_nonneg]
        have hh := Real.rpow_le_rpow ha.le hb (show (0:ℝ) ≤ 1/2 by norm_num)
        have eq := Real.rpow_add ha (1/4) (1/4)
        norm_num at eq
        simp only [D, iteratedDeriv_one, Nat.cast_one, one_mul, envelope]
        refine (h1 x).trans ?_
        rw [← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos ha _), mul_right_comm, ← eq]
        exact mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
      | 2 =>
        refine ⟨1, by norm_num, ?_⟩
        intro x
        simp only [D, ode, abs_mul, Nat.cast_ofNat, div_self (by norm_num : (2:ℝ) ≠ 0), Real.rpow_one, one_mul]
        exact mul_le_mul (by linarith : |x| ≤ 1 + |x|) (h0 x) (abs_nonneg _) (by positivity)
      | n+3 =>
        obtain ⟨A,hA,bA⟩ := ih (n+1) (by omega)
        obtain ⟨B,hB,bB⟩ := ih n (by omega)
        refine ⟨A + (n+1 : ℕ)*B, by positivity, ?_⟩
        intro x
        let t := 1 + |x|
        have ht : 1 ≤ t := by dsimp [t]; linarith [abs_nonneg x]
        have e : t ^ (((n:ℝ)+3)/2) = t * t ^ (((n:ℝ)+1)/2) := by
          rw [show ((n:ℝ)+3)/2 = 1 + ((n:ℝ)+1)/2 by ring, Real.rpow_add (by linarith) , Real.rpow_one]
        have m := Real.rpow_le_rpow_of_exponent_le ht (show (n:ℝ)/2 ≤ (n+3)/2 by linarith)
        -- Raise the two lower-order estimates to the same weight before adding.
        have ha := mul_le_mul (show |x| ≤ t by dsimp [t]; linarith) (bA x)
          (abs_nonneg _) (by linarith)
        have hb := (bB x).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m hB.le) (env x))
        rw [recu]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, Nat.abs_cast]
        refine (add_le_add ha (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))).trans_eq ?_
        change _ = (A + _ * B) * t ^ _ * _
        push_cast
        rw [e]
        ring
  exact fun k _ => allk k
