import OMAStatements.S_mo_359023_c2

open Finset Matrix Complex
open scoped BigOperators

private theorem entry_bound {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    ∑ i, ∑ j, ‖B i j‖ ≤ (n : ℝ) * Real.sqrt (∑ i, ∑ j, ‖B i j‖ ^ 2) := by
  let f : Fin n × Fin n → ℝ := fun p => ‖B p.1 p.2‖
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
    f (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] at h
  rw [← Finset.sum_product', ← Finset.sum_product']
  change ∑ p, f p ≤ (n : ℝ) * Real.sqrt (∑ p, f p ^ 2)
  have hs : 0 ≤ ∑ p, f p ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr := Real.sq_sqrt hs
  have hp : 0 ≤ (n : ℝ) * Real.sqrt (∑ p, f p ^ 2) := by positivity
  nlinarith [h, congrArg (fun x : ℝ => (n : ℝ) * n * x) hr,
    sq_nonneg ((n : ℝ) * Real.sqrt (∑ p, f p ^ 2) - ∑ p, f p)]

private theorem energy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∑ i, ∑ j, ‖A i j‖ ^ 2 = ∑ j, ((star A * A) j j).re := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.mul_apply, Matrix.star_apply, Complex.re_sum, Complex.star_def,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

private theorem bound {n : ℕ} (A U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ∑ i, ∑ j, ‖(U * A) i j‖ ≤ (n : ℝ) * Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) := by
  have hu : star U * U = 1 := (Unitary.mem_iff.mp hU).1
  have he : star (U * A) * (U * A) = star A * A := by
    rw [star_mul, mul_assoc, ← mul_assoc (star U), hu, one_mul]
  simpa only [energy, he] using entry_bound (U * A)

private theorem attain (n : ℕ) (hn : 1 ≤ n) :
    ∃ W ∈ Matrix.unitaryGroup (Fin n) ℂ, (n : ℝ) * Real.sqrt n = ∑ i, ∑ j, ‖W i j‖ := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnR
  let s : ℂ := (Real.sqrt (n : ℝ) : ℂ)
  have hsC : s ≠ 0 := by
    change (↑(Real.sqrt (n : ℝ)) : ℂ) ≠ 0
    exact_mod_cast hs.ne'
  have hss : s * s = (n : ℂ) := by
    dsimp [s]
    exact_mod_cast (show Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = n by
      rw [← pow_two, Real.sq_sqrt hnR.le])
  let t : ℕ → ℂ := fun k => (k : ℂ) * (2 * Real.pi * I / n)
  let W : Matrix (Fin n) (Fin n) ℂ := fun i j => exp (t i.val * j.val) / s
  have hc (i j : Fin n) : star (exp (t i.val * j.val)) = exp (-(t i.val * j.val)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    norm_num [t, map_div₀, Complex.conj_ofNat]
    <;> ring
  have hsum (i j : Fin n) (hij : i ≠ j) :
      ∑ k : Fin n, exp (t k.val * j.val - t k.val * i.val) = 0 := by
    let a : ℂ := 2 * Real.pi * I / n * ((j.val : ℂ) - i.val)
    let z : ℂ := exp a
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hzpow : z ^ n = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (n : ℂ) * a = ((j.val : ℂ) - i.val) * (2 * Real.pi * I) := by
        dsimp [a]
        field_simp
        <;> ring
      rw [harg, sub_mul, Complex.exp_sub, Complex.exp_nat_mul_two_pi_mul_I,
        Complex.exp_nat_mul_two_pi_mul_I, div_one]
    have hz : z ≠ 1 := by
      intro hz
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hz
      have hratio : ((j.val : ℝ) - i.val) / n = m := by
        have hh := congrArg Complex.im hm
        simp [a, Complex.div_im] at hh
        field_simp at hh ⊢
        nlinarith [Real.pi_pos]
      have hl : -1 < ((j.val : ℝ) - i.val) / n := by
        rw [lt_div_iff₀ hnR]
        have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
        linarith [Nat.cast_nonneg (α := ℝ) j.val]
      have hu : ((j.val : ℝ) - i.val) / n < 1 := by
        rw [div_lt_iff₀ hnR]
        have hj : (j.val : ℝ) < n := by exact_mod_cast j.isLt
        linarith [Nat.cast_nonneg (α := ℝ) i.val]
      rw [hratio] at hl hu
      have hm0 : m = 0 := by
        have hl' : (-1 : ℤ) < m := by exact_mod_cast hl
        have hu' : m < (1 : ℤ) := by exact_mod_cast hu
        omega
      simp [hm0, div_eq_zero_iff, hnR.ne'] at hratio
      have heq : (j.val : ℝ) = i.val := sub_eq_zero.mp hratio
      exact hij (Fin.ext (by exact_mod_cast heq.symm))
    calc
      _ = ∑ k : Fin n, z ^ k.val := by
        apply Finset.sum_congr rfl
        intro k _
        rw [← Complex.exp_nat_mul]
        congr 1
        dsimp [t, a]
        ring
      _ = ∑ k ∈ Finset.range n, z ^ k := Fin.sum_univ_eq_sum_range _ _
      _ = 0 := by rw [geom_sum_eq hz, hzpow, sub_self, zero_div]
  have hw : star W * W = 1 := by
    ext i j
    have hstar : star s = s := by simp [s, Complex.star_def]
    simp only [Matrix.mul_apply, Matrix.star_apply]
    change (∑ k : Fin n, star (exp (t k.val * i.val) / s) *
      (exp (t k.val * j.val) / s)) = (1 : Matrix (Fin n) (Fin n) ℂ) i j
    simp only [star_div₀, hstar, hc]
    simp only [div_mul_div_comm, ← Complex.exp_add, hss, ← Finset.sum_div]
    simp only [neg_add_eq_sub]
    by_cases hij : i = j
    · subst j
      simp [Matrix.one_apply, show n ≠ 0 by omega]
    · rw [hsum i j hij, zero_div, Matrix.one_apply_ne hij]
  refine ⟨W, Matrix.mem_unitaryGroup_iff'.mpr hw, ?_⟩
  have hnrm (i j : Fin n) : ‖W i j‖ = 1 / Real.sqrt (n : ℝ) := by
    simp [W, norm_div, Complex.norm_exp, t, Complex.div_re, hs.le, s]
  simp only [hnrm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  nlinarith [Real.sq_sqrt hnR.le]

theorem OMA.solution : type_of% @OMA.S_mo_359023_c2.main := by
  have h (n : ℕ) (hn : 1 ≤ n) :
      IsGreatest
        {x : ℝ | ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ, x = ∑ i, ∑ j, ‖U i j‖}
        ((n : ℝ) * Real.sqrt n) := by
    refine ⟨attain n hn, ?_⟩
    rintro _ ⟨U, hU, rfl⟩
    have hb := bound (1 : Matrix (Fin n) (Fin n) ℂ) U hU
    simpa [energy (1 : Matrix (Fin n) (Fin n) ℂ)] using hb
  exact ⟨h, fun _ _ => bound, h 2 (by decide)⟩
