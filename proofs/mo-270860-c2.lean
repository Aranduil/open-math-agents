import OMAStatements.S_mo_270860_c2

open OMA.S_mo_270860_c2

namespace OMA.P_mo_270860_c2

/-- Leading `m × m` principal submatrix of `μ I - matM_∞`. -/
private def B (a b c : ℝ) (μ : ℂ) (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j =>
    if i.val = j.val then μ
    else if i.val % 2 = 0 ∧ j.val = i.val + 1 then -Complex.I * a
    else if i.val % 2 = 1 ∧ j.val + 1 = i.val then -Complex.I * b
    else if i.val % 2 = 1 ∧ j.val = i.val + 1 then -Complex.I * c
    else if i.val % 2 = 0 ∧ j.val + 1 = i.val then Complex.I * c
    else 0

private lemma scalar_sub_matM_eq_B (n : ℕ) (a b c : ℝ) (μ : ℂ) :
    Matrix.scalar (Fin (2 * n)) μ - matM n a b c = B a b c μ (2 * n) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, matM, B]
  by_cases hij : i = j
  · subst hij
    have : ¬ (i.val % 2 = 0 ∧ i.val = i.val + 1) := by omega
    have : ¬ (i.val % 2 = 1 ∧ i.val + 1 = i.val) := by omega
    simp
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp only [hij, hne, ↓reduceIte, zero_sub]
    split_ifs <;> ring

private lemma submatrix_B_succAbove_last (a b c : ℝ) (μ : ℂ) (m : ℕ) :
    (B a b c μ (m + 1)).submatrix (Fin.last m).succAbove (Fin.last m).succAbove =
      B a b c μ m := by
  ext i j
  simp [B, Fin.succAbove_last]

private lemma det_B_succ_succ (a b c : ℝ) (μ : ℂ) (m : ℕ) :
    (B a b c μ (m + 2)).det =
      μ * (B a b c μ (m + 1)).det -
        (if m % 2 = 0 then -(a : ℂ) * b else (c : ℂ) ^ 2) * (B a b c μ m).det := by
  rw [Matrix.det_succ_row (B a b c μ (m + 2)) (Fin.last (m + 1))]
  have hsum :
      ∑ j : Fin (m + 2),
        (-1 : ℂ) ^ ((Fin.last (m + 1)).val + j.val) * B a b c μ (m + 2) (Fin.last (m + 1)) j *
          ((B a b c μ (m + 2)).submatrix (Fin.last (m + 1)).succAbove j.succAbove).det =
      (-1 : ℂ) ^ ((m + 1) + (m + 1)) * B a b c μ (m + 2) (Fin.last (m + 1)) (Fin.last (m + 1)) *
          ((B a b c μ (m + 2)).submatrix (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove).det +
      (-1 : ℂ) ^ ((m + 1) + m) * B a b c μ (m + 2) (Fin.last (m + 1)) ⟨m, by omega⟩ *
          ((B a b c μ (m + 2)).submatrix (Fin.last (m + 1)).succAbove (⟨m, by omega⟩ : Fin (m + 2)).succAbove).det := by
    let j1 : Fin (m + 2) := Fin.last (m + 1)
    let j2 : Fin (m + 2) := ⟨m, by omega⟩
    have hj12 : j1 ≠ j2 := by intro h; have := congrArg Fin.val h; dsimp [j1, j2] at this; omega
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j1),
        ← Finset.add_sum_erase (Finset.univ.erase j1) _ (Finset.mem_erase.mpr ⟨hj12.symm, Finset.mem_univ j2⟩)]
    have hzero : ∑ j ∈ (Finset.univ.erase j1).erase j2,
        (-1 : ℂ) ^ ((Fin.last (m + 1)).val + j.val) * B a b c μ (m + 2) (Fin.last (m + 1)) j *
          ((B a b c μ (m + 2)).submatrix (Fin.last (m + 1)).succAbove j.succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj2 : j.val ≠ m := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have hj1 : j.val ≠ m + 1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
      have hB0 : B a b c μ (m + 2) (Fin.last (m + 1)) j = 0 := by
        simp only [B, Fin.val_last]
        have hjlt : j.val < m + 2 := j.isLt
        split_ifs <;> first | rfl | omega
      simp [hB0]
    rw [hzero, add_zero]
    rfl
  rw [hsum, submatrix_B_succAbove_last]
  -- Evaluate the (m+1, m) minor by expanding along its last column
  let C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    (B a b c μ (m + 2)).submatrix (Fin.last (m + 1)).succAbove (⟨m, by omega⟩ : Fin (m + 2)).succAbove
  have hC_det : C.det = B a b c μ (m + 2) ⟨m, by omega⟩ (Fin.last (m + 1)) * (B a b c μ m).det := by
    rw [Matrix.det_succ_column C (Fin.last m)]
    rw [Finset.sum_eq_single (Fin.last m)]
    · have hsign : (-1 : ℂ) ^ ((Fin.last m).val + (Fin.last m).val) = 1 := by
        simp [← two_mul, pow_mul]
      have hval : C (Fin.last m) (Fin.last m) = B a b c μ (m + 2) ⟨m, by omega⟩ (Fin.last (m + 1)) := by
        simp only [C, Matrix.submatrix_apply, Fin.succAbove_last]
        congr 1
        apply Fin.ext
        change ((⟨m, by omega⟩ : Fin (m + 2)).succAbove (Fin.last m)).val = m + 1
        simp [Fin.succAbove, Fin.lt_def]
      have hsub : C.submatrix (Fin.last m).succAbove (Fin.last m).succAbove = B a b c μ m := by
        ext i j
        simp only [C, Matrix.submatrix_apply, Fin.succAbove_last]
        have hi : ((⟨m, by omega⟩ : Fin (m + 2)).succAbove j.castSucc).val = j.val := by
          simp [Fin.succAbove, Fin.lt_def, j.isLt]
        simp only [B, Fin.val_castSucc, hi]
      rw [hsign, one_mul, hval, hsub]
    · intro i _ hi
      have hC0 : C i (Fin.last m) = 0 := by
        simp only [C, Matrix.submatrix_apply, Fin.succAbove_last]
        have hcol : ((⟨m, by omega⟩ : Fin (m + 2)).succAbove (Fin.last m)).val = m + 1 := by
          simp [Fin.succAbove, Fin.lt_def]
        have hi_lt : i.val < m + 1 := i.isLt
        have hi_ne : i.val ≠ m := fun h => hi (Fin.ext h)
        have hrow : i.val < m := by omega
        simp only [B, Fin.val_castSucc, hcol]
        split_ifs <;> first | rfl | omega
      simp [hC0]
    · simp
  change _ + _ * C.det = _
  rw [hC_det]
  have hdiag : B a b c μ (m + 2) (Fin.last (m + 1)) (Fin.last (m + 1)) = μ := by simp [B]
  have hs1 : (-1 : ℂ) ^ ((m + 1) + (m + 1)) = 1 := by simp [← two_mul, pow_mul]
  have hs2 : (-1 : ℂ) ^ ((m + 1) + m) = -1 := by
    rw [show (m + 1) + m = 2 * m + 1 by omega, pow_succ, pow_mul]; norm_num
  rw [hdiag, hs1, hs2, one_mul]
  have hprod :
      B a b c μ (m + 2) (Fin.last (m + 1)) ⟨m, by omega⟩ *
        B a b c μ (m + 2) ⟨m, by omega⟩ (Fin.last (m + 1)) =
      if m % 2 = 0 then -(a : ℂ) * b else (c : ℂ) ^ 2 := by
    simp only [B, Fin.val_last]
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 = 1 := by omega
      have hne3 : m ≠ m + 1 + 1 := by omega
      simp [hm, hm1, hne3]
      linear_combination (a : ℂ) * b * Complex.I_sq
    · have hm1 : m % 2 = 1 := by omega
      have hm2 : (m + 1) % 2 = 0 := by omega
      have hne3 : m ≠ m + 1 + 1 := by omega
      have hne4 : m + 1 + 1 ≠ m := by omega
      simp [hm1, hm2, hne3, hne4]
      linear_combination -(c : ℂ) ^ 2 * Complex.I_sq
  have hassoc :
      μ * (B a b c μ (m + 1)).det +
        -1 * B a b c μ (m + 2) (Fin.last (m + 1)) ⟨m, by omega⟩ *
          (B a b c μ (m + 2) ⟨m, by omega⟩ (Fin.last (m + 1)) * (B a b c μ m).det) =
      μ * (B a b c μ (m + 1)).det -
        (B a b c μ (m + 2) (Fin.last (m + 1)) ⟨m, by omega⟩ *
          B a b c μ (m + 2) ⟨m, by omega⟩ (Fin.last (m + 1))) * (B a b c μ m).det := by ring
  rw [hassoc, hprod]

private lemma det_B_even_and_odd (a b c : ℝ) (μ : ℂ) (k : ℕ) :
    (B a b c μ (2 * k)).det = (-1 : ℂ) ^ k * pPoly a b c (-μ ^ 2) k ∧
    μ * (B a b c μ (2 * k + 1)).det =
      (-1 : ℂ) ^ k * (-pPoly a b c (-μ ^ 2) (k + 1) - (a : ℂ) * b * pPoly a b c (-μ ^ 2) k) := by
  induction k with
  | zero =>
    constructor
    · simp [pPoly]
    · have h1 : (B a b c μ 1).det = μ := by
        rw [Matrix.det_fin_one]; simp [B]
      rw [h1]; simp [pPoly]; ring
  | succ k ih =>
    rcases ih with ⟨he, ho⟩
    have hstep_e : (B a b c μ (2 * (k + 1))).det =
        μ * (B a b c μ (2 * k + 1)).det + (a : ℂ) * b * (B a b c μ (2 * k)).det := by
      have h := det_B_succ_succ a b c μ (2 * k)
      have hm : (2 * k) % 2 = 0 := by omega
      simp only [hm, ↓reduceIte] at h
      have h2k : 2 * k + 2 = 2 * (k + 1) := by omega
      rw [h2k] at h
      linear_combination h
    have hstep_o : μ * (B a b c μ (2 * (k + 1) + 1)).det =
        μ ^ 2 * (B a b c μ (2 * (k + 1))).det - (c : ℂ) ^ 2 * (μ * (B a b c μ (2 * k + 1)).det) := by
      have h := det_B_succ_succ a b c μ (2 * k + 1)
      have hm : (2 * k + 1) % 2 ≠ 0 := by omega
      simp only [hm, ↓reduceIte] at h
      have h1 : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
      have h2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [h1, h2] at h
      linear_combination μ * h
    have he' : (B a b c μ (2 * (k + 1))).det = (-1 : ℂ) ^ (k + 1) * pPoly a b c (-μ ^ 2) (k + 1) := by
      rw [hstep_e, ho, he, pow_succ]
      ring
    refine ⟨he', ?_⟩
    rw [hstep_o, he', ho]
    cases k with
    | zero => simp [pPoly]; ring
    | succ k' =>
      change _ = (-1 : ℂ) ^ (k' + 2) *
        (-pPoly a b c (-μ ^ 2) (k' + 3) - (a : ℂ) * b * pPoly a b c (-μ ^ 2) (k' + 2))
      have hrec : pPoly a b c (-μ ^ 2) (k' + 3) =
          (-μ ^ 2 - (a : ℂ) * b + (c : ℂ) ^ 2) * pPoly a b c (-μ ^ 2) (k' + 2) +
            (a : ℂ) * b * (c : ℂ) ^ 2 * pPoly a b c (-μ ^ 2) (k' + 1) := rfl
      rw [hrec]
      simp only [pow_succ]
      ring

private lemma sin_mul_pPoly (a b c : ℝ) (μ r θ : ℂ)
    (hr : r ^ 2 = -(a : ℂ) * b * (c : ℂ) ^ 2)
    (hz : -μ ^ 2 - (a : ℂ) * b + (c : ℂ) ^ 2 = 2 * r * Complex.cos θ) (k : ℕ) :
    Complex.sin θ * pPoly a b c (-μ ^ 2) (k + 1) =
      r ^ k * (r * Complex.sin ((k + 2 : ℕ) * θ) - (c : ℂ) ^ 2 * Complex.sin ((k + 1 : ℕ) * θ)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      have hq : -μ ^ 2 - (a : ℂ) * b = 2 * r * Complex.cos θ - (c : ℂ) ^ 2 := by
        linear_combination hz
      have hsin2 : Complex.sin ((2 : ℕ) * θ) = 2 * Complex.sin θ * Complex.cos θ := by
        push_cast; exact Complex.sin_two_mul θ
      simp only [pPoly, hq, pow_zero, one_mul, hsin2]
      ring
    | 1 =>
      have hq : -μ ^ 2 - (a : ℂ) * b = 2 * r * Complex.cos θ - (c : ℂ) ^ 2 := by
        linear_combination hz
      have hp2 : pPoly a b c (-μ ^ 2) 2 =
          (2 * r * Complex.cos θ) * (2 * r * Complex.cos θ - (c : ℂ) ^ 2) - r ^ 2 := by
        simp only [pPoly, hq]
        linear_combination hr
      have hsin2 : Complex.sin (2 * θ) = 2 * Complex.sin θ * Complex.cos θ := Complex.sin_two_mul θ
      have hsin3' : Complex.sin ((3 : ℕ) * θ) = 2 * Complex.cos θ * Complex.sin (2 * θ) - Complex.sin θ := by
        have h1 : Complex.sin ((3 : ℕ) * θ) = Complex.sin (2 * θ + θ) := by congr 1; push_cast; ring
        have h2 : Complex.sin θ = Complex.sin (2 * θ - θ) := by congr 1; ring
        rw [h1, h2, Complex.sin_add, Complex.sin_sub]
        ring
      rw [hp2, pow_one, hsin3']
      push_cast
      rw [hsin2]
      ring
    | k' + 2 =>
      have h1 := ih (k' + 1) (by omega)
      have h2 := ih k' (by omega)
      have hrec : pPoly a b c (-μ ^ 2) (k' + 3) =
          (2 * r * Complex.cos θ) * pPoly a b c (-μ ^ 2) (k' + 2) - r ^ 2 * pPoly a b c (-μ ^ 2) (k' + 1) := by
        change (-μ ^ 2 - (a : ℂ) * b + (c : ℂ) ^ 2) * pPoly a b c (-μ ^ 2) (k' + 2) +
          (a : ℂ) * b * (c : ℂ) ^ 2 * pPoly a b c (-μ ^ 2) (k' + 1) = _
        rw [hz]
        linear_combination hr * pPoly a b c (-μ ^ 2) (k' + 1)
      have htrig : ∀ m : ℕ, 2 * Complex.cos θ * Complex.sin ((m + 1 : ℕ) * θ) -
          Complex.sin ((m : ℕ) * θ) = Complex.sin ((m + 2 : ℕ) * θ) := fun m => by
        have ha : ((m + 2 : ℕ) : ℂ) * θ = ((m + 1 : ℕ) : ℂ) * θ + θ := by push_cast; ring
        have hs : ((m : ℕ) : ℂ) * θ = ((m + 1 : ℕ) : ℂ) * θ - θ := by push_cast; ring
        rw [ha, hs, Complex.sin_add, Complex.sin_sub]; ring
      rw [hrec]
      calc Complex.sin θ * ((2 * r * Complex.cos θ) * pPoly a b c (-μ ^ 2) (k' + 2) -
            r ^ 2 * pPoly a b c (-μ ^ 2) (k' + 1))
          = (2 * r * Complex.cos θ) * (Complex.sin θ * pPoly a b c (-μ ^ 2) (k' + 2)) -
            r ^ 2 * (Complex.sin θ * pPoly a b c (-μ ^ 2) (k' + 1)) := by ring
        _ = (2 * r * Complex.cos θ) * (r ^ (k' + 1) * (r * Complex.sin ((k' + 3 : ℕ) * θ) -
              (c : ℂ) ^ 2 * Complex.sin ((k' + 2 : ℕ) * θ))) -
            r ^ 2 * (r ^ k' * (r * Complex.sin ((k' + 2 : ℕ) * θ) -
              (c : ℂ) ^ 2 * Complex.sin ((k' + 1 : ℕ) * θ))) := by rw [h1, h2]
        _ = r ^ (k' + 2) * (r * (2 * Complex.cos θ * Complex.sin ((k' + 3 : ℕ) * θ) -
              Complex.sin ((k' + 2 : ℕ) * θ)) -
              (c : ℂ) ^ 2 * (2 * Complex.cos θ * Complex.sin ((k' + 2 : ℕ) * θ) -
              Complex.sin ((k' + 1 : ℕ) * θ))) := by ring
        _ = r ^ (k' + 2) * (r * Complex.sin ((k' + 4 : ℕ) * θ) -
              (c : ℂ) ^ 2 * Complex.sin ((k' + 3 : ℕ) * θ)) := by
              rw [htrig (k' + 2), htrig (k' + 1)]

private lemma eigVec_spec (n : ℕ) (a b c : ℝ) (μ : ℂ) (hn : 1 ≤ n)
    (ha : a ≠ 0) (hc : c ≠ 0) (hμ : μ ≠ 0) (hroot : pPoly a b c (-μ ^ 2) n = 0) :
    eigVec n a b c μ ≠ 0 ∧ (matM n a b c).mulVec (eigVec n a b c μ) = μ • eigVec n a b c μ := by
  set ac : ℂ := (a : ℂ) * c
  set q : ℂ := -μ ^ 2
  have hac : ac ≠ 0 := mul_ne_zero (by exact_mod_cast ha) (by exact_mod_cast hc)
  have hne : eigVec n a b c μ ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, by omega⟩
    simp only [eigVec, Nat.zero_div, Nat.zero_mod, ↓reduceIte, pPoly, mul_one,
      Pi.zero_apply] at this
    exact mul_ne_zero hμ (pow_ne_zero _ hac) this
  refine ⟨hne, ?_⟩
  ext i
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  let k := i.val / 2
  have hk_lt : k < n := by omega
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  by_cases hpar : i.val % 2 = 0
  · -- Even row i = 2k: only j = 2k + 1 (entry I*a) and (if k > 0) j = 2k - 1 (entry -I*c)
    let jR : Fin (2 * n) := ⟨i.val + 1, by omega⟩
    have hsum : ∑ j : Fin (2 * n), matM n a b c i j * eigVec n a b c μ j =
        Complex.I * a * eigVec n a b c μ jR +
          (if hk0 : 0 < k then -Complex.I * c * eigVec n a b c μ ⟨i.val - 1, by omega⟩ else 0) := by
      by_cases hk0 : 0 < k
      · let jL : Fin (2 * n) := ⟨i.val - 1, by omega⟩
        have hRL : jR ≠ jL := by intro h; have := congrArg Fin.val h; dsimp [jR, jL] at this; omega
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jR),
            ← Finset.add_sum_erase (Finset.univ.erase jR) _ (Finset.mem_erase.mpr ⟨hRL.symm, Finset.mem_univ jL⟩)]
        have hz : ∑ j ∈ (Finset.univ.erase jR).erase jL, matM n a b c i j * eigVec n a b c μ j = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have h1 : j.val ≠ i.val - 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          have h2 : j.val ≠ i.val + 1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
          have hm : matM n a b c i j = 0 := by simp only [matM, hpar]; split_ifs <;> first | rfl | omega
          simp [hm]
        rw [hz, add_zero, dif_pos hk0]
        have hmR : matM n a b c i jR = Complex.I * a := by simp [matM, hpar, jR]
        have hjLv : jL.val = i.val - 1 := rfl
        have hmL : matM n a b c i jL = -Complex.I * c := by
          unfold matM
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨hpar, by omega⟩]
        rw [hmR, hmL]
      · rw [dif_neg hk0, add_zero, Finset.sum_eq_single jR]
        · have hmR : matM n a b c i jR = Complex.I * a := by simp [matM, hpar, jR]
          rw [hmR]
        · intro j _ hj
          have h2 : j.val ≠ i.val + 1 := fun h => hj (Fin.ext h)
          have hm : matM n a b c i j = 0 := by simp only [matM, hpar]; split_ifs <;> first | rfl | omega
          simp [hm]
        · simp
    rw [hsum]
    have hi_val : i.val = 2 * k := by omega
    have hjR_mod : jR.val % 2 = 1 := by dsimp [jR]; omega
    have hjR_div : jR.val / 2 = k := by dsimp [jR]; omega
    have hev_i : eigVec n a b c μ i = μ * ac ^ (n - k) * pPoly a b c q k := by
      simp [eigVec, hpar, k, ac, q]
    have hev_R : eigVec n a b c μ jR =
        Complex.I * ((b : ℂ) * ac ^ (n - k) * pPoly a b c q k +
          (c : ℂ) * ac ^ (n - 1 - k) * pPoly a b c q (k + 1)) := by
      simp [eigVec, hjR_mod, hjR_div, ac, q]
    rw [hev_i, hev_R]
    by_cases hk0 : 0 < k
    · rw [dif_pos hk0]
      have hjL_mod : (i.val - 1) % 2 = 1 := by omega
      have hjL_div : (i.val - 1) / 2 = k - 1 := by omega
      have hev_L : eigVec n a b c μ ⟨i.val - 1, by omega⟩ =
          Complex.I * ((b : ℂ) * ac ^ (n - (k - 1)) * pPoly a b c q (k - 1) +
            (c : ℂ) * ac ^ (n - 1 - (k - 1)) * pPoly a b c q k) := by
        simp only [eigVec, hjL_mod, hjL_div, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, ac, q]
        rw [show k - 1 + 1 = k by omega]
      rw [hev_L]
      have hk_eq : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rcases hk_eq with ⟨k', hk'⟩
      rw [hk']
      have hrec : pPoly a b c q (k' + 2) =
          (q - (a : ℂ) * b + (c : ℂ) ^ 2) * pPoly a b c q (k' + 1) +
            (a : ℂ) * b * (c : ℂ) ^ 2 * pPoly a b c q k' := rfl
      have hexp1 : n - k' = (n - 1 - (k' + 1)) + 2 := by omega
      have hexp2 : n - (k' + 1) = (n - 1 - (k' + 1)) + 1 := by omega
      have hexp3 : n - 1 - k' = (n - 1 - (k' + 1)) + 1 := by omega
      simp only [Nat.add_sub_cancel, hrec, hexp1, hexp2, hexp3, pow_succ]
      set E : ℕ := n - 1 - (k' + 1)
      have hrew : ∀ X Y : ℂ, Complex.I * X * (Complex.I * Y) = -(X * Y) := fun X Y => by
        linear_combination X * Y * hI2
      have hrew2 : ∀ X Y : ℂ, -Complex.I * X * (Complex.I * Y) = X * Y := fun X Y => by
        linear_combination -(X * Y) * hI2
      rw [hrew, hrew2]
      simp only [ac, q]
      ring
    · rw [dif_neg hk0, add_zero]
      have hk_zero : k = 0 := by omega
      rw [hk_zero]
      have hexp : n - 0 = (n - 1 - 0) + 1 := by omega
      simp only [pPoly, hexp, pow_succ, mul_one]
      have hrew : ∀ X Y : ℂ, Complex.I * X * (Complex.I * Y) = -(X * Y) := fun X Y => by
        linear_combination X * Y * hI2
      rw [hrew]
      dsimp only [ac, q]
      ring
  · -- Odd row i = 2k + 1: only j = 2k (entry I*b) and (if k + 1 < n) j = 2k + 2 (entry I*c)
    have hpar1 : i.val % 2 = 1 := by omega
    let jL : Fin (2 * n) := ⟨i.val - 1, by omega⟩
    have hsum : ∑ j : Fin (2 * n), matM n a b c i j * eigVec n a b c μ j =
        Complex.I * b * eigVec n a b c μ jL +
          (if hk1 : k + 1 < n then Complex.I * c * eigVec n a b c μ ⟨i.val + 1, by omega⟩ else 0) := by
      by_cases hk1 : k + 1 < n
      · let jR : Fin (2 * n) := ⟨i.val + 1, by omega⟩
        have hLR : jL ≠ jR := by intro h; have := congrArg Fin.val h; dsimp [jL, jR] at this; omega
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jL),
            ← Finset.add_sum_erase (Finset.univ.erase jL) _ (Finset.mem_erase.mpr ⟨hLR.symm, Finset.mem_univ jR⟩)]
        have hz : ∑ j ∈ (Finset.univ.erase jL).erase jR, matM n a b c i j * eigVec n a b c μ j = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have h1 : j.val ≠ i.val + 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          have h2 : j.val ≠ i.val - 1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
          have hm : matM n a b c i j = 0 := by simp only [matM, hpar1]; split_ifs <;> first | rfl | omega
          simp [hm]
        rw [hz, add_zero, dif_pos hk1]
        have hjLv : jL.val = i.val - 1 := rfl
        have hjRv : jR.val = i.val + 1 := rfl
        have hmL : matM n a b c i jL = Complex.I * b := by
          unfold matM
          rw [if_neg (by omega), if_pos ⟨hpar1, by omega⟩]
        have hmR : matM n a b c i jR = Complex.I * c := by
          unfold matM
          rw [if_neg (by omega), if_neg (by omega), if_pos ⟨hpar1, by omega⟩]
        rw [hmL, hmR]
      · rw [dif_neg hk1, add_zero, Finset.sum_eq_single jL]
        · have hjLv : jL.val = i.val - 1 := rfl
          have hmL : matM n a b c i jL = Complex.I * b := by
            unfold matM
            rw [if_neg (by omega), if_pos ⟨hpar1, by omega⟩]
          rw [hmL]
        · intro j _ hj
          have h2 : j.val ≠ i.val - 1 := fun h => hj (Fin.ext h)
          have hm : matM n a b c i j = 0 := by simp only [matM, hpar1]; split_ifs <;> first | rfl | omega
          simp [hm]
        · simp
    rw [hsum]
    have hjL_mod : jL.val % 2 = 0 := by dsimp [jL]; omega
    have hjL_div : jL.val / 2 = k := by dsimp [jL]; omega
    have hev_i : eigVec n a b c μ i =
        Complex.I * ((b : ℂ) * ac ^ (n - k) * pPoly a b c q k +
          (c : ℂ) * ac ^ (n - 1 - k) * pPoly a b c q (k + 1)) := by
      simp [eigVec, hpar1, k, ac, q]
    have hev_L : eigVec n a b c μ jL = μ * ac ^ (n - k) * pPoly a b c q k := by
      simp [eigVec, hjL_mod, hjL_div, ac, q]
    rw [hev_i, hev_L]
    by_cases hk1 : k + 1 < n
    · rw [dif_pos hk1]
      have hjR_mod : (i.val + 1) % 2 = 0 := by omega
      have hjR_div : (i.val + 1) / 2 = k + 1 := by omega
      have hev_R : eigVec n a b c μ ⟨i.val + 1, by omega⟩ =
          μ * ac ^ (n - (k + 1)) * pPoly a b c q (k + 1) := by
        simp [eigVec, hjR_mod, hjR_div, ac, q]
      rw [hev_R, show n - (k + 1) = n - 1 - k by omega]
      ring
    · rw [dif_neg hk1, add_zero]
      have hkn : k + 1 = n := by omega
      rw [hkn, hroot]
      ring

private lemma pPoly_c_zero (a b : ℝ) (q : ℂ) (n : ℕ) :
    pPoly a b 0 q n = (q - (a : ℂ) * b) ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [pPoly]
    | 1 => simp [pPoly]
    | k + 2 =>
      change (q - (a : ℂ) * b + ((0 : ℝ) : ℂ) ^ 2) * pPoly a b 0 q (k + 1) +
        (a : ℂ) * b * ((0 : ℝ) : ℂ) ^ 2 * pPoly a b 0 q k = _
      rw [ih (k + 1) (by omega)]
      push_cast; ring

private lemma pPoly_ab_zero (a b c : ℝ) (q : ℂ) (h : a = 0 ∨ b = 0) (n : ℕ) (hn : 1 ≤ n) :
    pPoly a b c q n = q * (q + (c : ℂ) ^ 2) ^ (n - 1) := by
  have hab : (a : ℂ) * b = 0 := by rcases h with rfl | rfl <;> simp
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => omega
    | 1 => simp [pPoly, hab]
    | 2 =>
      change (q - (a : ℂ) * b + (c : ℂ) ^ 2) * pPoly a b c q 1 +
        (a : ℂ) * b * (c : ℂ) ^ 2 * pPoly a b c q 0 = _
      simp [pPoly, hab]; ring
    | k + 3 =>
      change (q - (a : ℂ) * b + (c : ℂ) ^ 2) * pPoly a b c q (k + 2) +
        (a : ℂ) * b * (c : ℂ) ^ 2 * pPoly a b c q (k + 1) = _
      rw [ih (k + 2) (by omega) (by omega)]
      simp only [hab, sub_zero, zero_mul, add_zero]
      rw [show k + 2 - 1 = k + 1 by omega, show k + 3 - 1 = (k + 1) + 1 by omega, pow_succ]
      ring

end OMA.P_mo_270860_c2

theorem OMA.solution : type_of% @OMA.S_mo_270860_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: parent n = 1 statement verbatim
    intro a b ha lam hlam
    dsimp only
    constructor
    · intro h0
      have := congrFun h0 0
      simp only [Matrix.cons_val_zero, Pi.zero_apply] at this
      exact mul_ne_zero Complex.I_ne_zero (by exact_mod_cast ha) this
    · ext i
      fin_cases i
      · simp [M, Matrix.mulVec, dotProduct]; ring
      · simp [M, Matrix.mulVec, dotProduct]
        rw [show Complex.I * (b : ℂ) * (Complex.I * (a : ℂ)) = Complex.I ^ 2 * ((a : ℂ) * b) by ring,
            Complex.I_sq]
        linear_combination -hlam
  · -- Part 2: general characteristic polynomial
    intro n a b c μ _hn
    rw [OMA.P_mo_270860_c2.scalar_sub_matM_eq_B]
    exact (OMA.P_mo_270860_c2.det_B_even_and_odd a b c μ n).1
  · -- Part 3: trigonometric / Chebyshev form
    intro n a b c μ r θ hn hr hz
    have h := OMA.P_mo_270860_c2.sin_mul_pPoly a b c μ r θ hr hz (n - 1)
    rw [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega] at h
    exact h
  · -- Part 4: closed-form polynomial eigenvectors
    intro n a b c μ hn ha hc hμ hroot
    exact OMA.P_mo_270860_c2.eigVec_spec n a b c μ hn ha hc hμ hroot
  · -- Part 5: c = 0 degenerate case
    intro n a b μ _hn
    constructor
    · rw [OMA.P_mo_270860_c2.scalar_sub_matM_eq_B,
          (OMA.P_mo_270860_c2.det_B_even_and_odd a b 0 μ n).1,
          OMA.P_mo_270860_c2.pPoly_c_zero, ← mul_pow]
      congr 1; ring
    · intro ha hμ2
      constructor
      · rw [Fintype.linearIndependent_iff]
        intro f hf k
        have hk := congrFun hf ⟨2 * k.val, by omega⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
        rw [Finset.sum_eq_single k] at hk
        · simp only [blockVec, ↓reduceIte] at hk
          exact (mul_eq_zero.mp hk).resolve_right (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast ha))
        · intro k' _ hk'
          have hne1 : 2 * k.val ≠ 2 * k'.val := fun h => hk' (Fin.ext (by omega))
          have hne2 : 2 * k.val ≠ 2 * k'.val + 1 := by omega
          simp [blockVec, hne1, hne2]
        · simp
      · intro k
        ext i
        rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
        by_cases hi0 : i.val = 2 * k.val
        · rw [Finset.sum_eq_single ⟨2 * k.val + 1, by omega⟩]
          · simp [matM, blockVec, hi0]; ring
          · intro j _ hj
            have hne1 : j.val ≠ 2 * k.val + 1 := fun h => hj (Fin.ext h)
            by_cases hj0 : j.val = 2 * k.val
            · simp [matM, hi0, hj0]
            · simp [blockVec, hj0, hne1]
          · simp
        · by_cases hi1 : i.val = 2 * k.val + 1
          · rw [Finset.sum_eq_single ⟨2 * k.val, by omega⟩]
            · simp [matM, blockVec, hi1, show (2 * k.val + 1) % 2 = 1 by omega]
              rw [show Complex.I * (b : ℂ) * (Complex.I * (a : ℂ)) = Complex.I ^ 2 * ((a : ℂ) * b) by ring,
                  Complex.I_sq]
              linear_combination -hμ2
            · intro j _ hj
              have hne0 : j.val ≠ 2 * k.val := fun h => hj (Fin.ext h)
              by_cases hj1 : j.val = 2 * k.val + 1
              · simp [matM, hi1, hj1]
              · simp [blockVec, hne0, hj1]
            · simp
          · simp only [blockVec, hi0, hi1, ↓reduceIte, mul_zero]
            refine Finset.sum_eq_zero fun j _ => ?_
            by_cases hj0 : j.val = 2 * k.val
            · have hm : matM n a b 0 i j = 0 := by simp only [matM, hj0]; split_ifs <;> (simp_all; try omega)
              simp [hm]
            · by_cases hj1 : j.val = 2 * k.val + 1
              · have hm : matM n a b 0 i j = 0 := by simp only [matM, hj1]; split_ifs <;> (simp_all; try omega)
                simp [hm]
              · simp [hj0, hj1]
  · -- Part 6: a = 0 ∨ b = 0 degenerate case
    intro n a b c μ hn hab
    rw [OMA.P_mo_270860_c2.scalar_sub_matM_eq_B,
        (OMA.P_mo_270860_c2.det_B_even_and_odd a b c μ n).1,
        OMA.P_mo_270860_c2.pPoly_ab_zero a b c (-μ ^ 2) hab n hn]
    have hpow : (-1 : ℂ) ^ n = -((-1 : ℂ) ^ (n - 1)) := by
      cases n with
      | zero => omega
      | succ k => simp [pow_succ]
    rw [hpow]
    calc -(-1 : ℂ) ^ (n - 1) * (-μ ^ 2 * (-μ ^ 2 + (c : ℂ) ^ 2) ^ (n - 1))
        = μ ^ 2 * ((-1 : ℂ) ^ (n - 1) * (-μ ^ 2 + (c : ℂ) ^ 2) ^ (n - 1)) := by ring
      _ = μ ^ 2 * ((-1 : ℂ) * (-μ ^ 2 + (c : ℂ) ^ 2)) ^ (n - 1) := by rw [← mul_pow]
      _ = μ ^ 2 * (μ ^ 2 - (c : ℂ) ^ 2) ^ (n - 1) := by congr 2; ring
