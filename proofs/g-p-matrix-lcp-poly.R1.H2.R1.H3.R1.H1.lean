import OMAReductions.R_g_p_matrix_lcp_poly_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @GusEllerm

section

open Finset Matrix OMA.S_g_p_matrix_lcp_poly

private lemma one_add_sum_le {α : Type*} (s : Finset α) (f : α → ℚ) (hf : ∀ a, 0 ≤ f a) :
    1 + ∑ a ∈ s, f a ≤ ∏ a ∈ s, (1 + f a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih =>
    rw [sum_cons, prod_cons]
    nlinarith [hf x, sum_nonneg (s := s) fun a _ => hf a]

private lemma abs_det_le {n : ℕ} (X : Matrix (Fin n) (Fin n) ℚ) :
    |X.det| ≤ ∏ i, ∑ j, |X i j| := by
  rw [← X.det_transpose, det_apply', Fintype.prod_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h := sum_le_univ_sum_of_nonneg (s := univ.image fun σ : Equiv.Perm (Fin n) => ⇑σ)
    (f := fun f => ∏ i, |X i (f i)|) fun f => prod_nonneg fun _ _ => abs_nonneg _
  rw [sum_image DFunLike.coe_injective.injOn] at h
  simpa [abs_mul, abs_prod, abs_unit_intCast] using h

private lemma encodeNat_bound (k : ℕ) : k + 1 ≤ 2 ^ (encodeNat k).length := by
  refine (Nat.lt_size_self k).trans_le (Nat.pow_le_pow_right two_pos ?_)
  simp [encodeNat, List.length_flatMap, Nat.size_eq_bits_len]
  omega

private lemma encodeRat_bound (x : ℚ) : (x.den : ℚ) * (1 + |x|) ≤ 2 ^ (encodeRat x).length := by
  have h : x.den + x.num.natAbs ≤ 2 ^ (encodeRat x).length := by
    have e : (encodeNat x.num.natAbs).length + (encodeNat x.den).length ≤ (encodeRat x).length := by
      simp [encodeRat, encodeInt]
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos e)
    rw [pow_add]
    exact le_trans (by rw [add_one_mul, mul_add_one]; omega)
      (Nat.mul_le_mul (encodeNat_bound _) (encodeNat_bound _))
  have e : x.den * |x| = x.num.natAbs := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← x.mul_den_eq_num, abs_mul, Nat.abs_cast, mul_comm]
  rw [mul_add, mul_one, e]
  exact_mod_cast h

theorem OMA.solution :
    OMA.R_g_p_matrix_lcp_poly_R1_H2_R1_H3_R1.H1 := by
  intro n M q hP d hd J v
  let D : ℕ := ∏ i, ∏ j, (M i j).den
  have hD : (0 : ℚ) < D := by positivity
  have low : ∀ S : Finset (Fin n),
      1 ≤ D * det (of (S.piecewise M.row (1 : Matrix (Fin n) (Fin n) ℚ).row)) := by
    intro S
    set E := of (S.piecewise M.row (1 : Matrix (Fin n) (Fin n) ℚ).row) with hE
    have pos : 0 < E.det := by
      rw [hE, det_piecewise_one_eq_submatrix_det]
      convert hP S
    have int : ∀ i j, ∃ k : ℤ, (k : ℚ) = (∏ l, (M i l).den : ℕ) * E i j := by
      intro i j
      by_cases hi : i ∈ S
      · obtain ⟨c, hc⟩ := dvd_prod_of_mem (fun l => (M i l).den) (mem_univ j)
        refine ⟨c * (M i j).num, ?_⟩
        simp [E, hi, hc, row, Finset.piecewise, ← Rat.mul_den_eq_num]
        ring
      · refine ⟨(∏ l, (M i l).den : ℕ) * (1 : Matrix (Fin n) (Fin n) ℤ) i j, ?_⟩
        simp [E, hi, row, Finset.piecewise, one_apply]
    choose C hC using int
    have e : ((of C).det : ℚ) = D * E.det := by
      rw [Int.cast_det, Nat.cast_prod, ← det_diagonal, ← det_mul]
      congr 1
      ext i j
      simp [hC]
    have : 0 < (of C).det := by exact_mod_cast e ▸ mul_pos hD pos
    rw [← e]
    exact_mod_cast this
  have hexp : J.det = ∑ S : Finset (Fin n), (∏ i, S.piecewise (1 - d) d i) *
      det (of (Sᶜ.piecewise M.row (1 : Matrix (Fin n) (Fin n) ℚ).row)) := by
    refine (detRowAlternating.map_add_univ (fun i => (1 - d i) • (1 : Matrix (Fin n) (Fin n) ℚ) i)
      (fun i => d i • M i)).trans (sum_congr rfl fun S _ => ?_)
    refine Eq.trans ?_ (detRowAlternating.map_smul_univ _ _)
    congr 1
    ext i j
    by_cases i ∈ S <;> simp [*, Finset.piecewise, row]
  have hw : ∑ S : Finset (Fin n), ∏ i, S.piecewise (1 - d) d i = 1 := by
    simp [prod_piecewise, ← compl_eq_univ_sdiff, ← Fintype.prod_add]
  have hdet : 1 ≤ D * J.det := by
    rw [hexp, mul_sum, ← hw]
    refine sum_le_sum fun S _ => ?_
    rw [mul_left_comm]
    refine le_mul_of_one_le_right (prod_nonneg fun i _ => ?_) (low _)
    by_cases i ∈ S <;> simp [*, (hd i).1, (hd i).2]
  have hpos : 0 < J.det := pos_of_mul_pos_right (one_pos.trans_le hdet) hD.le
  let B : ℚ := ∏ r, ∏ c, (1 + |M r c|)
  have hadj : ∀ j i, |J.adjugate j i| ≤ B := by
    intro j i
    rw [adjugate_apply]
    refine (abs_det_le _).trans (prod_le_prod (fun r _ => by positivity) fun r _ =>
      le_trans ?_ (one_add_sum_le univ (fun c => |M r c|) fun c => abs_nonneg _))
    obtain rfl | hr := eq_or_ne r i
    · simp [Pi.single_apply, apply_ite, sum_nonneg]
    · refine (sum_le_sum (g := fun c => (1 : Matrix (Fin n) (Fin n) ℚ) r c + |M r c|)
        fun c _ => ?_).trans_eq (by simp [sum_add_distrib, one_apply])
      obtain ⟨h0, h1⟩ := hd r
      simp only [updateRow_ne hr, J, of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_apply]
      rw [abs_le]
      split_ifs <;> constructor <;> nlinarith [le_abs_self (M r c), neg_abs_le (M r c)]
  have key : ∀ i, J.det * |v i| ≤ B * ∑ j, |(Jᵀ *ᵥ v) j| := by
    intro i
    have e : J.det * v i = (Jᵀ.adjugate *ᵥ (Jᵀ *ᵥ v)) i := by
      rw [mulVec_mulVec, adjugate_mul, det_transpose, smul_mulVec, one_mulVec]
      rfl
    rw [← abs_of_pos hpos, ← abs_mul, e, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, ← adjugate_transpose]
    exact mul_le_mul_of_nonneg_right (hadj j i) (abs_nonneg _)
  have hsum : J.det * ∑ i, |v i| ≤ n * (B * ∑ j, |(Jᵀ *ᵥ v) j|) := by
    rw [mul_sum]
    exact (sum_le_sum fun i _ => key i).trans_eq (by simp)
  have hbudget : (D : ℚ) * (n * B) ≤ 2 ^ (encodeInstance n M q).length := by
    have hlen : (encodeNat n).length + ∑ r, ∑ c, (encodeRat (M r c)).length ≤
        (encodeInstance n M q).length := by
      simp [encodeInstance, encodeVec, List.length_flatMap, Fin.sum_univ_def]
    refine le_trans ?_ (pow_le_pow_right₀ one_le_two hlen)
    rw [mul_left_comm, pow_add]
    refine mul_le_mul (mod_cast (Nat.le_succ n).trans (encodeNat_bound n)) ?_
      (by positivity) (by positivity)
    simp only [D, B, Nat.cast_prod, ← prod_mul_distrib, ← prod_pow_eq_pow_sum]
    exact prod_le_prod (fun r _ => by positivity) fun r _ =>
      prod_le_prod (fun c _ => by positivity) fun c _ => encodeRat_bound _
  refine (le_mul_of_one_le_left (by positivity) hdet).trans ?_
  linear_combination (D : ℚ) * hsum + (∑ j, |(Jᵀ *ᵥ v) j|) * hbudget

end
