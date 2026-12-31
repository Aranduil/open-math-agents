import OMAStatements.S_mo_149073_c2

/-!
# Proof of the full `SL(2, ℝ)` exponential-center characterization (`mo-149073-c2`)

For any traceless `M ∈ M_2(ℝ)`, `M^2 = (-det M) • 1`.
- When `det M = 0`, `M^2 = 0`, so `exp M = 1 + M`, which lies in `Z(SL_2(ℝ)) = {1, -1}` iff `M = 0`.
- When `det M < 0`, writing `r = √(-det M) > 0` and `J = r⁻¹ • M` (`J^2 = 1`), the continuous
  ring hom `(u, v) ↦ ((u + v) / 2) • 1 + ((u - v) / 2) • J` gives
  `exp M = cosh r • 1 + sinh r • J`, whose trace is `2 cosh r > 2`, so `exp M ≠ ±1`.
- When `det M > 0`, writing `θ = √(det M) > 0` and `J = θ⁻¹ • M` (`J^2 = -1`), the continuous
  ring hom `z ↦ z.re • 1 + z.im • J` gives `exp M = cos θ • 1 + sin θ • J`, which lies in
  `{1, -1}` iff `sin θ = 0`, i.e., `θ = k π` for some `k ≥ 1`.
-/

namespace OMA.P_mo_149073_c2

open Matrix OMA.S_mo_149073_c2

lemma inCenterSL2_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    InCenterSL2 A ↔ A = 1 ∨ A = -1 := by
  constructor
  · rintro ⟨hdet, hcomm⟩
    have h1 := hcomm !![1, 1; 0, 1] (by simp [Matrix.det_fin_two])
    have h2 := hcomm !![1, 0; 1, 1] (by simp [Matrix.det_fin_two])
    have h00 := congrFun (congrFun h1 0) 1
    have h10 := congrFun (congrFun h1 1) 1
    have h01 := congrFun (congrFun h2 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one] at h00 h10 h01
    have ha_eq : A 0 0 = A 1 1 := by linarith
    have hc0 : A 1 0 = 0 := by linarith
    have hb0 : A 0 1 = 0 := by linarith
    rw [Matrix.det_fin_two, hc0, hb0, ha_eq] at hdet
    have hsq : A 1 1 ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hsq with hpos | hneg
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [ha_eq, hc0, hb0, hpos]
    · right; ext i j; fin_cases i <;> fin_cases j <;> simp [ha_eq, hc0, hb0, hneg]
  · rintro (rfl | rfl)
    · exact ⟨by simp, fun g _ => by simp⟩
    · exact ⟨by simp [Matrix.det_fin_two], fun g _ => by simp⟩

lemma trace_zero_sq {M : Matrix (Fin 2) (Fin 2) ℝ} (htr : M.trace = 0) :
    M ^ 2 = (-M.det) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have htr' : M 0 0 + M 1 1 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using htr
  have h11 : M 1 1 = -M 0 0 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, h11] <;> ring

lemma exp_of_sq_zero {M : Matrix (Fin 2) (Fin 2) ℝ} (hsq : M ^ 2 = 0) :
    NormedSpace.exp M = 1 + M := by
  have hpow : ∀ n : ℕ, 2 ≤ n → M ^ n = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, hsq, zero_mul]
  rw [show NormedSpace.exp M = ∑' n : ℕ, (n.factorial : ℝ)⁻¹ • M ^ n from
    congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) M]
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) fun n hn => by
    have h2 : 2 ≤ n := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn; omega
    simp [hpow n h2]]
  simp [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]

noncomputable def splitHom (J : Matrix (Fin 2) (Fin 2) ℝ) (hJ : J ^ 2 = 1) :
    ℝ × ℝ →+* Matrix (Fin 2) (Fin 2) ℝ where
  toFun p := ((p.1 + p.2) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + ((p.1 - p.2) / 2) • J
  map_one' := by simp
  map_zero' := by simp
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add]
    have h1 : (p.1 + q.1 + (p.2 + q.2)) / 2 = (p.1 + p.2) / 2 + (q.1 + q.2) / 2 := by ring
    have h2 : (p.1 + q.1 - (p.2 + q.2)) / 2 = (p.1 - p.2) / 2 + (q.1 - q.2) / 2 := by ring
    rw [h1, h2, add_smul, add_smul]
    abel
  map_mul' p q := by
    have h1 : ((p.1 + p.2) / 2) * ((q.1 + q.2) / 2) + ((p.1 - p.2) / 2) * ((q.1 - q.2) / 2) =
        (p.1 * q.1 + p.2 * q.2) / 2 := by ring
    have h2 : ((p.1 + p.2) / 2) * ((q.1 - q.2) / 2) + ((p.1 - p.2) / 2) * ((q.1 + q.2) / 2) =
        (p.1 * q.1 - p.2 * q.2) / 2 := by ring
    simp only [Prod.fst_mul, Prod.snd_mul, add_mul, mul_add, smul_mul_smul_comm,
      one_mul, mul_one, ← sq J, hJ]
    rw [← h1, ← h2, add_smul, add_smul]
    abel

lemma exp_of_sq_pos {M : Matrix (Fin 2) (Fin 2) ℝ} {r : ℝ} (hr : 0 < r)
    (hsq : M ^ 2 = r ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    NormedSpace.exp M = Real.cosh r • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      Real.sinh r • (r⁻¹ • M) := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := r⁻¹ • M
  have hJ : J ^ 2 = 1 := by
    dsimp [J]; rw [sq, smul_mul_smul_comm, ← sq M, hsq, smul_smul]
    have : r⁻¹ * r⁻¹ * r ^ 2 = 1 := by field_simp [hr.ne']
    rw [this, one_smul]
  have hM : splitHom J hJ (r, -r) = M := by
    dsimp [splitHom, J]
    simp only [add_neg_cancel, zero_div, zero_smul, zero_add, sub_neg_eq_add]
    rw [smul_smul]
    have : (r + r) / 2 * r⁻¹ = 1 := by field_simp [hr.ne']; ring
    rw [this, one_smul]
  have hcont : Continuous (splitHom J hJ) := by
    dsimp [splitHom]
    exact (((continuous_fst.add continuous_snd).div_const 2).smul continuous_const).add
      (((continuous_fst.sub continuous_snd).div_const 2).smul continuous_const)
  have hmap : splitHom J hJ (NormedSpace.exp ((r, -r) : ℝ × ℝ)) =
      NormedSpace.exp (splitHom J hJ (r, -r)) := by
    let _ : NormedRing (Matrix (Fin 2) (Fin 2) ℝ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℝ) := Matrix.linftyOpNormedAlgebra
    exact NormedSpace.map_exp (splitHom J hJ) (by exact hcont) (r, -r)
  have hexp_prod : NormedSpace.exp ((r, -r) : ℝ × ℝ) = (Real.exp r, Real.exp (-r)) := by
    ext
    · have := NormedSpace.map_exp (RingHom.fst ℝ ℝ) continuous_fst (r, -r)
      simp [Real.exp_eq_exp_ℝ] at this ⊢
    · have := NormedSpace.map_exp (RingHom.snd ℝ ℝ) continuous_snd (r, -r)
      simp [Real.exp_eq_exp_ℝ] at this ⊢
  calc NormedSpace.exp M
      = NormedSpace.exp (splitHom J hJ (r, -r)) := by rw [hM]
    _ = splitHom J hJ (NormedSpace.exp ((r, -r) : ℝ × ℝ)) := hmap.symm
    _ = splitHom J hJ (Real.exp r, Real.exp (-r)) := by rw [hexp_prod]
    _ = Real.cosh r • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sinh r • J := by
        change ((Real.exp r + Real.exp (-r)) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
            ((Real.exp r - Real.exp (-r)) / 2) • J = _
        rw [Real.cosh_eq, Real.sinh_eq]

noncomputable def complexHom (J : Matrix (Fin 2) (Fin 2) ℝ) (hJ : J ^ 2 = -1) :
    ℂ →+* Matrix (Fin 2) (Fin 2) ℝ where
  toFun z := z.re • (1 : Matrix (Fin 2) (Fin 2) ℝ) + z.im • J
  map_one' := by simp
  map_zero' := by simp
  map_add' z w := by
    simp only [Complex.add_re, Complex.add_im, add_smul]
    abel
  map_mul' z w := by
    simp only [Complex.mul_re, Complex.mul_im, add_mul, mul_add, smul_mul_smul_comm,
      one_mul, mul_one, ← sq J, hJ, smul_neg]
    rw [sub_smul, add_smul]
    abel

lemma exp_of_sq_neg {M : Matrix (Fin 2) (Fin 2) ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hsq : M ^ 2 = -(θ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    NormedSpace.exp M = Real.cos θ • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      Real.sin θ • (θ⁻¹ • M) := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := θ⁻¹ • M
  have hJ : J ^ 2 = -1 := by
    dsimp [J]; rw [sq, smul_mul_smul_comm, ← sq M, hsq, smul_smul]
    have : θ⁻¹ * θ⁻¹ * -(θ ^ 2) = -1 := by field_simp [hθ.ne']
    rw [this, neg_one_smul]
  have hM : complexHom J hJ ((θ : ℂ) * Complex.I) = M := by
    dsimp [complexHom, J]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, sub_self, zero_smul, zero_add,
      Complex.mul_im, mul_one, add_zero, smul_smul]
    rw [mul_inv_cancel₀ hθ.ne', one_smul]
  have hcont : Continuous (complexHom J hJ) := by
    dsimp [complexHom]
    exact (Complex.continuous_re.smul continuous_const).add
      (Complex.continuous_im.smul continuous_const)
  have hmap : complexHom J hJ (NormedSpace.exp ((θ : ℂ) * Complex.I)) =
      NormedSpace.exp (complexHom J hJ ((θ : ℂ) * Complex.I)) := by
    let _ : NormedRing (Matrix (Fin 2) (Fin 2) ℝ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℝ) := Matrix.linftyOpNormedAlgebra
    exact NormedSpace.map_exp (complexHom J hJ) (by exact hcont) ((θ : ℂ) * Complex.I)
  have hre : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I).re = Real.cos θ := by
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have him : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I).im = Real.sin θ := by
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  calc NormedSpace.exp M
      = NormedSpace.exp (complexHom J hJ ((θ : ℂ) * Complex.I)) := by rw [hM]
    _ = complexHom J hJ (NormedSpace.exp ((θ : ℂ) * Complex.I)) := hmap.symm
    _ = complexHom J hJ (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_eq_exp_ℂ, Complex.exp_mul_I]
    _ = Real.cos θ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin θ • J := by
        change (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I).re •
            (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I).im • J = _
        rw [hre, him]

lemma exp_param_eq (a b : ℝ) (k : ℕ) (hb : b ≠ 0) (hk : 1 ≤ k) :
    NormedSpace.exp (!![a, b; -((k : ℝ) ^ 2 * Real.pi ^ 2 + a ^ 2) / b, -a] :
        Matrix (Fin 2) (Fin 2) ℝ) =
      ((-1 : ℝ) ^ k) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; -((k : ℝ) ^ 2 * Real.pi ^ 2 + a ^ 2) / b, -a]
  have htr : M.trace = 0 := by
    simp [M, Matrix.trace, Fin.sum_univ_two]
  have hdet : M.det = ((k : ℝ) * Real.pi) ^ 2 := by
    simp only [M, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    field_simp [hb]
    ring
  have hsq : M ^ 2 = -(((k : ℝ) * Real.pi) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [trace_zero_sq htr, hdet]
  have hθ : 0 < (k : ℝ) * Real.pi := mul_pos (Nat.cast_pos.mpr (by omega)) Real.pi_pos
  change NormedSpace.exp M = _
  rw [exp_of_sq_neg hθ hsq, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, zero_smul, add_zero]

lemma main_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (htr : M.trace = 0) :
    InCenterSL2 (NormedSpace.exp M) ↔
      M = 0 ∨ ∃ (a b : ℝ) (k : ℕ), b ≠ 0 ∧ 1 ≤ k ∧
        M = !![a, b; -((k : ℝ) ^ 2 * Real.pi ^ 2 + a ^ 2) / b, -a] := by
  constructor
  · intro hc
    have hpm := (inCenterSL2_iff _).mp hc
    rcases lt_trichotomy M.det 0 with hneg | hzero | hpos
    · exfalso
      let r : ℝ := Real.sqrt (-M.det)
      have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
      have hsq : M ^ 2 = r ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [trace_zero_sq htr]; congr 1; exact (Real.sq_sqrt (by linarith)).symm
      rw [exp_of_sq_pos hr hsq] at hpm
      have htr_eq : (Real.cosh r • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          Real.sinh r • (r⁻¹ • M)).trace = 2 * Real.cosh r := by
        simp [Matrix.trace_add, Matrix.trace_smul, htr]; ring
      have hcosh : 1 < Real.cosh r := Real.one_lt_cosh.mpr hr.ne'
      rcases hpm with h1 | hm1
      · rw [h1] at htr_eq
        simp [Matrix.trace] at htr_eq
        linarith
      · rw [hm1] at htr_eq
        simp [Matrix.trace] at htr_eq
        linarith
    · left
      have hsq : M ^ 2 = 0 := by rw [trace_zero_sq htr, hzero]; simp
      rw [exp_of_sq_zero hsq] at hpm
      rcases hpm with h1 | hm1
      · simpa using h1
      · exfalso
        have htr' : M 0 0 + M 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
        have htr_eq := congrArg Matrix.trace hm1
        simp [Matrix.trace, Fin.sum_univ_two] at htr_eq
        linarith
    · right
      let θ : ℝ := Real.sqrt M.det
      have hθ : 0 < θ := Real.sqrt_pos.mpr hpos
      have hθ_sq : θ ^ 2 = M.det := Real.sq_sqrt hpos.le
      have hsq : M ^ 2 = -(θ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [trace_zero_sq htr, hθ_sq]
      rw [exp_of_sq_neg hθ hsq] at hpm
      have hsin_zero : Real.sin θ = 0 := by
        have htr_eq : (Real.cos θ • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
            Real.sin θ • (θ⁻¹ • M)).trace = 2 * Real.cos θ := by
          simp [Matrix.trace_add, Matrix.trace_smul, htr]; ring
        have hcos_pm : Real.cos θ = 1 ∨ Real.cos θ = -1 := by
          rcases hpm with h1 | hm1
          · left; rw [h1] at htr_eq; simp [Matrix.trace] at htr_eq; linarith
          · right; rw [hm1] at htr_eq; simp [Matrix.trace] at htr_eq; linarith
        exact Real.sin_eq_zero_iff_cos_eq.mpr hcos_pm
      obtain ⟨z, hz⟩ := Real.sin_eq_zero_iff.mp hsin_zero
      have hz_pos : (0 : ℤ) < z := by
        have : (0 : ℝ) < (z : ℝ) := by
          by_contra hle; push Not at hle
          nlinarith [Real.pi_pos]
        exact_mod_cast this
      let k : ℕ := z.toNat
      have hk1 : 1 ≤ k := by omega
      have hk_eq : (k : ℝ) * Real.pi = θ := by
        have : (k : ℤ) = z := Int.toNat_of_nonneg hz_pos.le
        have hr : (k : ℝ) = (z : ℝ) := by exact_mod_cast this
        rw [hr, hz]
      have htr' : M 0 0 + M 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
      have h11 : M 1 1 = -M 0 0 := by linarith
      have hdet_eq : M 0 0 * (-M 0 0) - M 0 1 * M 1 0 = (k : ℝ) ^ 2 * Real.pi ^ 2 := by
        have h1 : M.det = (k : ℝ) ^ 2 * Real.pi ^ 2 := by
          rw [← hθ_sq, ← hk_eq]; ring
        rw [Matrix.det_fin_two, h11] at h1
        exact h1
      have hb : M 0 1 ≠ 0 := by
        intro hb0
        rw [hb0, zero_mul, sub_zero] at hdet_eq
        nlinarith [sq_nonneg (M 0 0),
          mul_pos (Nat.cast_pos.mpr (show 0 < k by omega)) Real.pi_pos]
      refine ⟨M 0 0, M 0 1, k, hb, hk1, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h11]
      field_simp [hb]
      linarith
  · rintro (rfl | ⟨a, b, k, hb, hk, rfl⟩)
    · exact (inCenterSL2_iff _).mpr (Or.inl NormedSpace.exp_zero)
    · rw [exp_param_eq a b k hb hk]
      refine (inCenterSL2_iff _).mpr ?_
      rcases neg_one_pow_eq_or ℝ k with h1 | hm1
      · left; simp [h1]
      · right; simp [hm1]

end OMA.P_mo_149073_c2

theorem OMA.solution : type_of% @OMA.S_mo_149073_c2.main := by
  refine ⟨OMA.P_mo_149073_c2.main_iff, OMA.P_mo_149073_c2.exp_param_eq, ?_, ?_, ?_⟩
  · intro a b hb hc
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; -a ^ 2 / b, -a]
    have htr : M.trace = 0 := by simp [M, Matrix.trace, Fin.sum_univ_two]
    have htr' : M 0 0 + M 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
    have hdet : M.det = 0 := by
      simp only [M, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
      field_simp [hb]; ring
    have hsq : M ^ 2 = 0 := by rw [OMA.P_mo_149073_c2.trace_zero_sq htr, hdet]; simp
    have hpm := (OMA.P_mo_149073_c2.inCenterSL2_iff _).mp hc
    change NormedSpace.exp M = 1 ∨ NormedSpace.exp M = -1 at hpm
    rw [OMA.P_mo_149073_c2.exp_of_sq_zero hsq] at hpm
    rcases hpm with h1 | hm1
    · have hz : M 0 1 = 0 := by
        have := congrFun (congrFun h1 0) 1
        simpa [M] using this
      exact hb (by simpa [M] using hz)
    · have htr_eq := congrArg Matrix.trace hm1
      simp [Matrix.trace, Fin.sum_univ_two] at htr_eq
      linarith
  · intro M htr hnil hc
    have htr' : M 0 0 + M 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
    have hdet : M.det = 0 := by
      obtain ⟨m, hm⟩ := hnil
      have := congrArg Matrix.det hm
      rw [Matrix.det_pow, Matrix.det_zero] at this
      exact eq_zero_of_pow_eq_zero this
    have hsq : M ^ 2 = 0 := by rw [OMA.P_mo_149073_c2.trace_zero_sq htr, hdet]; simp
    have hpm := (OMA.P_mo_149073_c2.inCenterSL2_iff _).mp hc
    rw [OMA.P_mo_149073_c2.exp_of_sq_zero hsq] at hpm
    rcases hpm with h1 | hm1
    · simpa using h1
    · exfalso
      have htr_eq := congrArg Matrix.trace hm1
      simp [Matrix.trace, Fin.sum_univ_two] at htr_eq
      linarith
  · intro M U hc
    rw [OMA.P_mo_149073_c2.inCenterSL2_iff] at hc ⊢
    rw [Matrix.exp_units_conj]
    rcases hc with h1 | hm1
    · left; simp [h1]
    · right; simp [hm1]
