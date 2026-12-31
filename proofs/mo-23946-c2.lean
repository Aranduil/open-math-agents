import OMAStatements.S_mo_23946_c2

open OMA.S_mo_23946_c2 Complex Filter Topology

namespace MO23946C2

private noncomputable def twoPiI : ℂ := 2 * (Real.pi : ℂ) * I

private lemma twoPiI_ne_zero : twoPiI ≠ 0 := by
  unfold twoPiI
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

private noncomputable def negLog2 : ℂ := -(Real.log 2 : ℂ)

private lemma negLog2_ne_zero : negLog2 ≠ 0 := by
  unfold negLog2
  exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.log_pos one_lt_two)))

private noncomputable def numFn (z : ℂ) : ℂ :=
  Complex.exp (twoPiI * z) - 1

private noncomputable def denFn (z : ℂ) : ℂ :=
  Complex.exp (twoPiI * Complex.exp (negLog2 * z)) - 1

private noncomputable def witnessExpr : ElemExpr :=
  .div
    (.sub (.exp (.mul (.const twoPiI) .var)) (.const 1))
    (.sub (.exp (.mul (.const twoPiI) (.exp (.mul (.const negLog2) .var)))) (.const 1))

private lemma eval_witness (z : ℂ) : eval witnessExpr z = numFn z / denFn z := by
  simp [witnessExpr, eval, numFn, denFn]

private lemma analyticAt_numFn (z : ℂ) : AnalyticAt ℂ numFn z := by
  unfold numFn
  exact (analyticAt_const.mul analyticAt_id).cexp.sub analyticAt_const

private lemma analyticAt_denFn (z : ℂ) : AnalyticAt ℂ denFn z := by
  unfold denFn
  exact (analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).cexp)).cexp.sub analyticAt_const

private lemma hasDerivAt_numFn (z : ℂ) :
    HasDerivAt numFn (Complex.exp (twoPiI * z) * twoPiI) z := by
  unfold numFn
  have h1 : HasDerivAt (fun w : ℂ => twoPiI * w) twoPiI z := by
    simpa using (hasDerivAt_id z).const_mul twoPiI
  simpa using h1.cexp.sub_const (1 : ℂ)

private lemma hasDerivAt_denFn (z : ℂ) :
    HasDerivAt denFn
      (Complex.exp (twoPiI * Complex.exp (negLog2 * z)) *
        (twoPiI * (Complex.exp (negLog2 * z) * negLog2))) z := by
  unfold denFn
  have h1 : HasDerivAt (fun w : ℂ => negLog2 * w) negLog2 z := by
    simpa using (hasDerivAt_id z).const_mul negLog2
  have h2 : HasDerivAt (fun w : ℂ => twoPiI * Complex.exp (negLog2 * w))
      (twoPiI * (Complex.exp (negLog2 * z) * negLog2)) z :=
    h1.cexp.const_mul twoPiI
  simpa using h2.cexp.sub_const (1 : ℂ)

private lemma numFn_eq_zero_iff (z : ℂ) : numFn z = 0 ↔ ∃ k : ℤ, z = (k : ℂ) := by
  unfold numFn
  rw [sub_eq_zero, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hmul : twoPiI * z = twoPiI * (k : ℂ) := by
      rw [hk]; unfold twoPiI; ring
    exact mul_left_cancel₀ twoPiI_ne_zero hmul
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    unfold twoPiI
    ring

private lemma deriv_numFn_ne_zero_of_eq_zero {z : ℂ} (hz : numFn z = 0) :
    deriv numFn z ≠ 0 := by
  rw [(hasDerivAt_numFn z).deriv]
  have he : Complex.exp (twoPiI * z) = 1 := sub_eq_zero.mp hz
  rw [he, one_mul]
  exact twoPiI_ne_zero

private lemma deriv_denFn_ne_zero_of_eq_zero {z : ℂ} (hz : denFn z = 0) :
    deriv denFn z ≠ 0 := by
  rw [(hasDerivAt_denFn z).deriv]
  have he : Complex.exp (twoPiI * Complex.exp (negLog2 * z)) = 1 := sub_eq_zero.mp hz
  rw [he, one_mul]
  exact mul_ne_zero twoPiI_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) negLog2_ne_zero)

private lemma meromorphicOrderAt_numFn (z : ℂ) :
    meromorphicOrderAt numFn z = if numFn z = 0 then (1 : ℤ) else (0 : ℤ) := by
  have han : AnalyticAt ℂ numFn z := analyticAt_numFn z
  rw [han.meromorphicOrderAt_eq]
  split_ifs with hz
  · have h1 : analyticOrderAt numFn z = 1 :=
      han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz (deriv_numFn_ne_zero_of_eq_zero hz)
    simp [h1]
  · have h0 : analyticOrderAt numFn z = 0 :=
      han.analyticOrderAt_eq_zero.mpr hz
    simp [h0]

private lemma meromorphicOrderAt_denFn (z : ℂ) :
    meromorphicOrderAt denFn z = if denFn z = 0 then (1 : ℤ) else (0 : ℤ) := by
  have han : AnalyticAt ℂ denFn z := analyticAt_denFn z
  rw [han.meromorphicOrderAt_eq]
  split_ifs with hz
  · have h1 : analyticOrderAt denFn z = 1 :=
      han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz (deriv_denFn_ne_zero_of_eq_zero hz)
    simp [h1]
  · have h0 : analyticOrderAt denFn z = 0 :=
      han.analyticOrderAt_eq_zero.mpr hz
    simp [h0]

private lemma meromorphicOrderAt_div_of_int {f g : ℂ → ℂ} {z : ℂ} {a b : ℤ}
    (hf : MeromorphicAt f z) (hg : MeromorphicAt g z)
    (ha : meromorphicOrderAt f z = (a : ℤ))
    (hb : meromorphicOrderAt g z = (b : ℤ)) :
    meromorphicOrderAt (fun w => f w / g w) z = ((a - b : ℤ) : WithTop ℤ) := by
  change meromorphicOrderAt (f / g) z = _
  rw [meromorphicOrderAt_eq_int_iff (hf.div hg)]
  obtain ⟨h₁, h₁an, h₁ne, h₁eq⟩ := (meromorphicOrderAt_eq_int_iff hf).mp ha
  obtain ⟨h₂, h₂an, h₂ne, h₂eq⟩ := (meromorphicOrderAt_eq_int_iff hg).mp hb
  refine ⟨fun w => h₁ w / h₂ w, h₁an.div h₂an h₂ne, div_ne_zero h₁ne h₂ne, ?_⟩
  filter_upwards [h₁eq, h₂eq, self_mem_nhdsWithin] with w hw₁ hw₂ hwne
  have hsub : w - z ≠ 0 := sub_ne_zero.mpr hwne
  simp only [Pi.div_apply, smul_eq_mul] at hw₁ hw₂ ⊢
  rw [hw₁, hw₂, zpow_sub₀ hsub]
  ring

private lemma meromorphicOrderAt_witness (z : ℂ) :
    meromorphicOrderAt (eval witnessExpr) z =
      ((if numFn z = 0 then (1 : ℤ) else 0) -
        (if denFn z = 0 then (1 : ℤ) else 0) : ℤ) := by
  have heq : eval witnessExpr = fun w => numFn w / denFn w := funext eval_witness
  rw [heq]
  exact meromorphicOrderAt_div_of_int
    (analyticAt_numFn z).meromorphicAt
    (analyticAt_denFn z).meromorphicAt
    (meromorphicOrderAt_numFn z)
    (meromorphicOrderAt_denFn z)

private lemma denFn_int_eq_zero_iff (k : ℤ) : denFn (k : ℂ) = 0 ↔ k ≤ 0 := by
  unfold denFn
  rw [sub_eq_zero, Complex.exp_eq_one_iff]
  have hexp : Complex.exp (negLog2 * (k : ℂ)) = (((2 : ℝ) ^ (-k) : ℝ) : ℂ) := by
    have hc : negLog2 * (k : ℂ) = ((-(Real.log 2) * (k : ℝ) : ℝ) : ℂ) := by
      unfold negLog2; push_cast; ring
    rw [hc, ← Complex.ofReal_exp]
    have hr' : Real.exp (-(Real.log 2) * (k : ℝ)) = (2 : ℝ) ^ (-k) := by
      rw [show -(Real.log 2) * (k : ℝ) = Real.log 2 * ((-k : ℤ) : ℝ) by push_cast; ring]
      exact (Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) ((-k : ℤ) : ℝ)).symm.trans
        (by exact_mod_cast Real.rpow_intCast (2 : ℝ) (-k))
    rw [hr']
  rw [hexp]
  constructor
  · rintro ⟨m, hm⟩
    have hmul : twoPiI * (((2 : ℝ) ^ (-k) : ℝ) : ℂ) = twoPiI * (m : ℂ) := by
      rw [hm]; unfold twoPiI; ring
    have heq : (((2 : ℝ) ^ (-k) : ℝ) : ℂ) = (m : ℂ) := mul_left_cancel₀ twoPiI_ne_zero hmul
    have hreal : (2 : ℝ) ^ (-k) = (m : ℝ) := by exact_mod_cast heq
    by_contra hkpos
    push Not at hkpos
    have hpos : 0 < (2 : ℝ) ^ (-k) := zpow_pos (by norm_num : (0 : ℝ) < 2) (-k)
    have hlt1 : (2 : ℝ) ^ (-k) < 1 := by
      have : -k < 0 := by omega
      exact zpow_lt_one_of_neg₀ (by norm_num : (1 : ℝ) < 2) this
    have hm_gt : (0 : ℝ) < (m : ℝ) := hreal ▸ hpos
    have hm_lt : (m : ℝ) < 1 := hreal ▸ hlt1
    have hm1 : 0 < m := by exact_mod_cast hm_gt
    have hm2 : m < 1 := by exact_mod_cast hm_lt
    omega
  · intro hkle
    have hnn : 0 ≤ -k := by omega
    lift -k to ℕ using hnn with n hn
    refine ⟨((2 ^ n : ℕ) : ℤ), ?_⟩
    have hpow : (2 : ℝ) ^ (n : ℤ) = ((2 ^ n : ℕ) : ℝ) := by norm_cast
    rw [hpow]
    unfold twoPiI
    push_cast
    ring

private lemma pos_order_iff (z : ℂ) :
    (0 : WithTop ℤ) < meromorphicOrderAt (eval witnessExpr) z ↔
      ∃ n : ℕ, 1 ≤ n ∧ z = (n : ℂ) := by
  rw [meromorphicOrderAt_witness z]
  constructor
  · intro hlt
    have hpos : (0 : ℤ) < (if numFn z = 0 then (1 : ℤ) else 0) -
        (if denFn z = 0 then (1 : ℤ) else 0) := by exact_mod_cast hlt
    have hn : numFn z = 0 := by by_contra h; simp [h] at hpos; split_ifs at hpos <;> omega
    have hd : denFn z ≠ 0 := by intro h; simp [hn, h] at hpos
    rcases (numFn_eq_zero_iff z).mp hn with ⟨k, rfl⟩
    have hk_gt : ¬ k ≤ 0 := fun h => hd ((denFn_int_eq_zero_iff k).mpr h)
    have hk_pos : 1 ≤ k := by omega
    lift k to ℕ using (by omega) with n hn'
    exact ⟨n, by omega, by norm_cast⟩
  · rintro ⟨n, hn, rfl⟩
    have hnum : numFn (n : ℂ) = 0 := (numFn_eq_zero_iff (n : ℂ)).mpr ⟨(n : ℤ), by norm_cast⟩
    have hden : denFn (n : ℂ) ≠ 0 := by
      intro hd
      have hle : (n : ℤ) ≤ 0 := (denFn_int_eq_zero_iff (n : ℤ)).mp (by simpa using hd)
      omega
    simp only [hnum, hden, ↓reduceIte, sub_zero]
    exact_mod_cast (by norm_num : (0 : ℤ) < 1)

end MO23946C2

theorem OMA.solution : type_of% @OMA.S_mo_23946_c2.main := by
  constructor
  · refine ⟨MO23946C2.witnessExpr, ?_, ?_, MO23946C2.pos_order_iff, ?_⟩
    · intro z _
      have heq : eval MO23946C2.witnessExpr = fun w => MO23946C2.numFn w / MO23946C2.denFn w :=
        funext MO23946C2.eval_witness
      rw [heq]
      exact (MO23946C2.analyticAt_numFn z).meromorphicAt.div
        (MO23946C2.analyticAt_denFn z).meromorphicAt
    · intro z
      have hm : MeromorphicAt (eval MO23946C2.witnessExpr) z := by
        have heq : eval MO23946C2.witnessExpr = fun w => MO23946C2.numFn w / MO23946C2.denFn w :=
          funext MO23946C2.eval_witness
        rw [heq]
        exact (MO23946C2.analyticAt_numFn z).meromorphicAt.div
          (MO23946C2.analyticAt_denFn z).meromorphicAt
      rw [tendsto_zero_iff_meromorphicOrderAt_pos hm]
      exact MO23946C2.pos_order_iff z
    · intro n hn
      rw [MO23946C2.meromorphicOrderAt_witness (n : ℂ)]
      have hnum : MO23946C2.numFn (n : ℂ) = 0 :=
        (MO23946C2.numFn_eq_zero_iff (n : ℂ)).mpr ⟨(n : ℤ), by norm_cast⟩
      have hden : MO23946C2.denFn (n : ℂ) ≠ 0 := by
        intro hd
        have hle : (n : ℤ) ≤ 0 := (MO23946C2.denFn_int_eq_zero_iff (n : ℤ)).mp (by simpa using hd)
        omega
      simp [hnum, hden]
  · intro x
    rw [Real.sin_eq_zero_iff]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have : (n : ℝ) * Real.pi = x * Real.pi := by linarith
      exact mul_right_cancel₀ Real.pi_ne_zero this
    · rintro ⟨n, rfl⟩
      exact ⟨n, by ring⟩
