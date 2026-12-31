import OMAStatements.S_mo_201486_c2
import Mathlib

open scoped BigOperators Matrix

namespace OMA.S_mo_201486_c2.Proof

/-! ### Part 1: Ball's symmetric plank bound `1 / m` via Akopyan–Polyanskii (arXiv:2609.36163) -/

/-- Sign helper mapping `true ↦ 1`, `false ↦ -1`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> norm_num [sgn]

lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> norm_num [sgn]

lemma abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> norm_num [sgn]

/-- Plane rotation of columns `i` and `j` of matrix `Y` by angle `t`. -/
noncomputable def rotY {m : ℕ} (Y : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) (t : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun r k =>
    if k = i then Real.cos t * Y r i + Real.sin t * Y r j
    else if k = j then -Real.sin t * Y r i + Real.cos t * Y r j
    else Y r k

lemma rotY_zero {m : ℕ} (Y : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    rotY Y i j 0 = Y := by
  ext r k
  unfold rotY
  by_cases hki : k = i
  · subst hki; simp
  · by_cases hkj : k = j
    · subst hkj; simp [hki]
    · simp [hki, hkj]

lemma rotY_orth {m : ℕ} {Y : Matrix (Fin m) (Fin m) ℝ} (hY : Yᵀ * Y = 1)
    {i j : Fin m} (hij : i ≠ j) (t : ℝ) :
    (rotY Y i j t)ᵀ * rotY Y i j t = 1 := by
  have hent : ∀ a b : Fin m, ∑ r : Fin m, Y r a * Y r b = if a = b then 1 else 0 := by
    intro a b
    have := congrFun (congrFun hY a) b
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, rotY]
  have hcs : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    by_cases hbi : b = i <;> by_cases hbj : b = j
  all_goals try exact absurd (hai.symm.trans haj) hij
  all_goals try exact absurd (hbi.symm.trans hbj) hij
  all_goals simp only [hai, haj, hbi, hbj, hij, hij.symm, ite_true, ite_false]
  · have h1 := hent i i; have h2 := hent j j; have h3 := hent i j; have h4 := hent j i
    simp only [hij, hij.symm, ite_true, ite_false] at h1 h2 h3 h4
    calc ∑ r, (Real.cos t * Y r i + Real.sin t * Y r j) *
            (Real.cos t * Y r i + Real.sin t * Y r j)
        = Real.cos t ^ 2 * ∑ r, Y r i * Y r i +
          Real.cos t * Real.sin t * ∑ r, Y r i * Y r j +
          Real.sin t * Real.cos t * ∑ r, Y r j * Y r i +
          Real.sin t ^ 2 * ∑ r, Y r j * Y r j := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ = 1 := by rw [h1, h2, h3, h4]; nlinarith [hcs]
  · have h1 := hent i i; have h2 := hent j j; have h3 := hent i j; have h4 := hent j i
    simp only [hij, hij.symm, ite_true, ite_false] at h1 h2 h3 h4
    calc ∑ r, (Real.cos t * Y r i + Real.sin t * Y r j) *
            (-Real.sin t * Y r i + Real.cos t * Y r j)
        = -(Real.cos t * Real.sin t) * ∑ r, Y r i * Y r i +
          Real.cos t ^ 2 * ∑ r, Y r i * Y r j -
          Real.sin t ^ 2 * ∑ r, Y r j * Y r i +
          Real.sin t * Real.cos t * ∑ r, Y r j * Y r j := by
          simp only [Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ = 0 := by rw [h1, h2, h3, h4]; ring
  · have h1 := hent i b; have h2 := hent j b
    simp only [Ne.symm hbi, Ne.symm hbj, ite_false] at h1 h2
    rw [if_neg (Ne.symm hbi)]
    calc ∑ r, (Real.cos t * Y r i + Real.sin t * Y r j) * Y r b
        = Real.cos t * ∑ r, Y r i * Y r b + Real.sin t * ∑ r, Y r j * Y r b := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ = 0 := by rw [h1, h2]; ring
  · have h1 := hent i i; have h2 := hent j j; have h3 := hent i j; have h4 := hent j i
    simp only [hij, hij.symm, ite_true, ite_false] at h1 h2 h3 h4
    calc ∑ r, (-Real.sin t * Y r i + Real.cos t * Y r j) *
            (Real.cos t * Y r i + Real.sin t * Y r j)
        = -(Real.sin t * Real.cos t) * ∑ r, Y r i * Y r i -
          Real.sin t ^ 2 * ∑ r, Y r i * Y r j +
          Real.cos t ^ 2 * ∑ r, Y r j * Y r i +
          Real.cos t * Real.sin t * ∑ r, Y r j * Y r j := by
          simp only [Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ = 0 := by rw [h1, h2, h3, h4]; ring
  · have h1 := hent i i; have h2 := hent j j; have h3 := hent i j; have h4 := hent j i
    simp only [hij, hij.symm, ite_true, ite_false] at h1 h2 h3 h4
    calc ∑ r, (-Real.sin t * Y r i + Real.cos t * Y r j) *
            (-Real.sin t * Y r i + Real.cos t * Y r j)
        = Real.sin t ^ 2 * ∑ r, Y r i * Y r i -
          Real.sin t * Real.cos t * ∑ r, Y r i * Y r j -
          Real.cos t * Real.sin t * ∑ r, Y r j * Y r i +
          Real.cos t ^ 2 * ∑ r, Y r j * Y r j := by
          simp only [Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ = 1 := by rw [h1, h2, h3, h4]; nlinarith [hcs]
  · have h1 := hent i b; have h2 := hent j b
    simp only [Ne.symm hbi, Ne.symm hbj, ite_false] at h1 h2
    rw [if_neg (Ne.symm hbj)]
    calc ∑ r, (-Real.sin t * Y r i + Real.cos t * Y r j) * Y r b
        = -Real.sin t * ∑ r, Y r i * Y r b + Real.cos t * ∑ r, Y r j * Y r b := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ = 0 := by rw [h1, h2]; ring
  · have h1 := hent a i; have h2 := hent a j
    simp only [hai, haj, ite_false] at h1 h2
    calc ∑ r, Y r a * (Real.cos t * Y r i + Real.sin t * Y r j)
        = Real.cos t * ∑ r, Y r a * Y r i + Real.sin t * ∑ r, Y r a * Y r j := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ = 0 := by rw [h1, h2]; ring
  · have h1 := hent a i; have h2 := hent a j
    simp only [hai, haj, ite_false] at h1 h2
    calc ∑ r, Y r a * (-Real.sin t * Y r i + Real.cos t * Y r j)
        = -Real.sin t * ∑ r, Y r a * Y r i + Real.cos t * ∑ r, Y r a * Y r j := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ = 0 := by rw [h1, h2]; ring
  · exact hent a b

lemma core_matrix_theorem {m : ℕ} (hm : 0 < m) (L : Matrix (Fin m) (Fin m) ℝ)
    (hdiag : ∀ i, L i i = 1) :
    ∃ z : Fin m → ℝ, (∑ k, z k ^ 2) ≤ (m : ℝ) ∧ ∀ i, 1 ≤ |∑ k, L i k * z k| := by
  by_cases hm1 : m = 1
  · subst hm1
    refine ⟨fun _ => 1, by simp, fun i => ?_⟩
    fin_cases i
    simp [hdiag]
  have hm2 : 2 ≤ m := by omega
  let F : Matrix (Fin m) (Fin m) ℝ → ℝ := fun Y => ∑ i : Fin m, ((L * Y) i i ^ 2)⁻¹
  let S_box : Set (Matrix (Fin m) (Fin m) ℝ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1
  let S0 : Set (Matrix (Fin m) (Fin m) ℝ) :=
    S_box ∩ {Y | Yᵀ * Y = 1} ∩ {Y | ∀ i : Fin m, (1 : ℝ) / m ≤ (L * Y) i i ^ 2}
  let K : Set (Matrix (Fin m) (Fin m) ℝ) := S0 ∩ {Y | F Y ≤ (m : ℝ)}
  have hbox_comp : IsCompact S_box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hcont_entry : ∀ i j : Fin m, Continuous (fun Y : Matrix (Fin m) (Fin m) ℝ => (L * Y) i j) := by
    intro i j
    have : (fun Y : Matrix (Fin m) (Fin m) ℝ => (L * Y) i j) =
        fun Y => ∑ r : Fin m, L i r * Y r j := by
      ext Y; simp [Matrix.mul_apply]
    rw [this]
    exact continuous_finsetSum _ fun r _ => continuous_const.mul ((continuous_apply j).comp (continuous_apply r))
  have hcont_orth : Continuous (fun Y : Matrix (Fin m) (Fin m) ℝ => Yᵀ * Y) := by
    refine continuous_pi fun a => continuous_pi fun b => ?_
    have : (fun Y : Matrix (Fin m) (Fin m) ℝ => (Yᵀ * Y) a b) =
        fun Y => ∑ r : Fin m, Y r a * Y r b := by
      ext Y; simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [this]
    exact continuous_finsetSum _ fun r _ =>
      Continuous.mul ((continuous_apply a).comp (continuous_apply r)) ((continuous_apply b).comp (continuous_apply r))
  have hS0_closed : IsClosed S0 := by
    refine ((hbox_comp.isClosed.inter (isClosed_eq hcont_orth continuous_const)).inter ?_)
    have : {Y : Matrix (Fin m) (Fin m) ℝ | ∀ i : Fin m, (1 : ℝ) / m ≤ (L * Y) i i ^ 2} =
        ⋂ i : Fin m, {Y | (1 : ℝ) / m ≤ (L * Y) i i ^ 2} := by ext Y; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_le continuous_const ((hcont_entry i i).pow 2)
  have hS0_comp : IsCompact S0 :=
    hbox_comp.of_isClosed_subset hS0_closed (fun Y hY => hY.1.1)
  have hF_cont : ContinuousOn F S0 := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact ((hcont_entry i i).pow 2).continuousOn.inv₀ fun Y hY => by
      change (L * Y) i i ^ 2 ≠ 0
      have hmpos : (0 : ℝ) < (1 : ℝ) / m := by positivity
      linarith [hY.2 i]
  have hK_closed : IsClosed K :=
    hF_cont.preimage_isClosed_of_isClosed hS0_closed isClosed_Iic
  have hK_comp : IsCompact K :=
    hS0_comp.of_isClosed_subset hK_closed (fun Y hY => hY.1)
  have hI_mem : (1 : Matrix (Fin m) (Fin m) ℝ) ∈ K := by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro r _ k _
      simp only [Matrix.one_apply, Set.mem_Icc]
      split_ifs <;> norm_num
    · simp
    · intro i
      simp only [mul_one, hdiag, one_pow]
      rw [div_le_one (by positivity : (0 : ℝ) < m)]
      exact_mod_cast hm
    · simp [F, hdiag]
  obtain ⟨Y, hYK, hYmin⟩ := hK_comp.exists_isMinOn ⟨1, hI_mem⟩ (hF_cont.mono (fun _ h => h.1))
  have hYorth : Yᵀ * Y = 1 := hYK.1.1.2
  have hFY : F Y ≤ (m : ℝ) := hYK.2
  have hpos_diag : ∀ i : Fin m, (1 : ℝ) / m < (L * Y) i i ^ 2 := by
    intro i
    have hother : ∃ k : Fin m, k ≠ i := by
      by_cases hi : i.1 = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    obtain ⟨k, hki⟩ := hother
    have hki_pos : 0 < ((L * Y) k k ^ 2)⁻¹ := by
      have hmpos : (0 : ℝ) < (1 : ℝ) / m := by positivity
      exact inv_pos.mpr (lt_of_lt_of_le hmpos (hYK.1.2 k))
    have hsum_le : ((L * Y) i i ^ 2)⁻¹ + ((L * Y) k k ^ 2)⁻¹ ≤ F Y := by
      have hsub : ({i, k} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
      have hnn : ∀ j ∈ Finset.univ, 0 ≤ ((L * Y) j j ^ 2)⁻¹ := fun j _ =>
        inv_nonneg.mpr (sq_nonneg _)
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hnn j hj)
      rw [Finset.sum_pair hki.symm] at hle
      exact hle
    have hlt_inv : ((L * Y) i i ^ 2)⁻¹ < (m : ℝ) := by linarith [hFY]
    have hsq_pos : 0 < (L * Y) i i ^ 2 := by
      have hmpos : (0 : ℝ) < (1 : ℝ) / m := by positivity
      exact lt_of_lt_of_le hmpos (hYK.1.2 i)
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < m)]
    have := mul_lt_mul_of_pos_right hlt_inv hsq_pos
    rw [inv_mul_cancel₀ hsq_pos.ne'] at this
    linarith
  have hdiag_ne : ∀ i : Fin m, (L * Y) i i ≠ 0 := by
    intro i h0
    have := hpos_diag i
    rw [h0] at this
    have hmpos : (0 : ℝ) < (1 : ℝ) / m := by positivity
    linarith
  let p : Fin m → ℝ := fun i => ((L * Y) i i)⁻¹
  have hp_ne : ∀ i, p i ≠ 0 := fun i => inv_ne_zero (hdiag_ne i)
  have hsym : ∀ i j : Fin m, p i ^ 3 * (L * Y) i j = p j ^ 3 * (L * Y) j i := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    have hrot_diag : ∀ (t : ℝ) (k : Fin m), (L * rotY Y i j t) k k =
        if k = i then Real.cos t * (L * Y) i i + Real.sin t * (L * Y) i j
        else if k = j then -Real.sin t * (L * Y) j i + Real.cos t * (L * Y) j j
        else (L * Y) k k := by
      intro t k
      simp only [Matrix.mul_apply, rotY]
      by_cases hki : k = i
      · subst hki
        simp only [ite_true, mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      · by_cases hkj : k = j
        · subst hkj
          simp only [hki, ite_false, ite_true, mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
        · simp [hki, hkj]
    have hrot_cont : Continuous (fun t : ℝ => rotY Y i j t) := by
      refine continuous_pi fun r => continuous_pi fun k => ?_
      unfold rotY
      split_ifs
      · exact (Real.continuous_cos.mul continuous_const).add (Real.continuous_sin.mul continuous_const)
      · exact (Real.continuous_sin.neg.mul continuous_const).add (Real.continuous_cos.mul continuous_const)
      · exact continuous_const
    have hloc : IsLocalMin (fun t : ℝ => F (rotY Y i j t)) 0 := by
      have hopen : ∀ k : Fin m, ∀ᶠ t in nhds (0 : ℝ), (1 : ℝ) / m < (L * rotY Y i j t) k k ^ 2 := by
        intro k
        have hcontk : Continuous (fun t : ℝ => (L * rotY Y i j t) k k ^ 2) :=
          (((hcont_entry k k).comp hrot_cont).pow 2)
        have h0k : (1 : ℝ) / m < (L * rotY Y i j 0) k k ^ 2 := by
          rw [rotY_zero]; exact hpos_diag k
        exact hcontk.continuousAt.eventually (Ioi_mem_nhds h0k)
      have hall : ∀ᶠ t in nhds (0 : ℝ), ∀ k : Fin m, (1 : ℝ) / m < (L * rotY Y i j t) k k ^ 2 :=
        Filter.eventually_all.mpr hopen
      filter_upwards [hall] with t ht
      rw [rotY_zero]
      by_cases hFt : F (rotY Y i j t) ≤ (m : ℝ)
      · have hmemt : rotY Y i j t ∈ K := by
          have horth_t := rotY_orth hYorth hij t
          refine ⟨⟨⟨?_, horth_t⟩, fun k => le_of_lt (ht k)⟩, hFt⟩
          intro r _ k _
          have hcol : ∑ s : Fin m, (rotY Y i j t s k) ^ 2 = 1 := by
            have := congrFun (congrFun horth_t k) k
            simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, sq] using this
          have hle1 : (rotY Y i j t r k) ^ 2 ≤ 1 := by
            have h := Finset.single_le_sum (f := fun s : Fin m => (rotY Y i j t s k) ^ 2)
              (fun s _ => sq_nonneg _) (Finset.mem_univ r)
            linarith
          exact ⟨by nlinarith, by nlinarith⟩
        exact hYmin hmemt
      · linarith [hFY]
    have hFi : ∀ k : Fin m, HasDerivAt (fun t : ℝ => ((L * rotY Y i j t) k k ^ 2)⁻¹)
        (if k = i then -2 * p i ^ 3 * (L * Y) i j
         else if k = j then 2 * p j ^ 3 * (L * Y) j i
         else 0) 0 := by
      intro k
      have heq : (fun t : ℝ => ((L * rotY Y i j t) k k ^ 2)⁻¹) =
          fun t => ((if k = i then Real.cos t * (L * Y) i i + Real.sin t * (L * Y) i j
                     else if k = j then -Real.sin t * (L * Y) j i + Real.cos t * (L * Y) j j
                     else (L * Y) k k) ^ 2)⁻¹ := by
        ext t; rw [hrot_diag]
      rw [heq]
      by_cases hki : k = i
      · subst hki
        simp only [ite_true]
        have hg : HasDerivAt (fun t : ℝ => Real.cos t * (L * Y) k k + Real.sin t * (L * Y) k j)
            ((L * Y) k j) 0 := by
          have h1 := ((Real.hasDerivAt_cos 0).mul_const ((L * Y) k k)).fun_add
            ((Real.hasDerivAt_sin 0).mul_const ((L * Y) k j))
          simpa using h1
        have hinv := (hg.pow 2).inv (by simpa using pow_ne_zero 2 (hdiag_ne k))
        refine hinv.congr_deriv ?_
        simp only [Pi.pow_apply, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero, p]
        field_simp [hdiag_ne k]
        ring
      · by_cases hkj : k = j
        · subst hkj
          simp only [hki, ite_false, ite_true]
          have hg : HasDerivAt (fun t : ℝ => -Real.sin t * (L * Y) k i + Real.cos t * (L * Y) k k)
              (-(L * Y) k i) 0 := by
            have h1 := ((Real.hasDerivAt_sin 0).fun_neg.mul_const ((L * Y) k i)).fun_add
              ((Real.hasDerivAt_cos 0).mul_const ((L * Y) k k))
            simpa using h1
          have hinv := (hg.pow 2).inv (by simpa using pow_ne_zero 2 (hdiag_ne k))
          refine hinv.congr_deriv ?_
          simp only [Pi.pow_apply, Real.cos_zero, Real.sin_zero, neg_zero, zero_mul, one_mul, zero_add, p]
          field_simp [hdiag_ne k]
          ring
        · simp only [hki, hkj, ite_false]
          exact hasDerivAt_const 0 _
    have hFderiv : HasDerivAt (fun t : ℝ => F (rotY Y i j t))
        (-2 * p i ^ 3 * (L * Y) i j + 2 * p j ^ 3 * (L * Y) j i) 0 := by
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hFi k)
      refine hsum.congr_deriv ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [ite_true]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
      simp only [Ne.symm hij, ite_false, ite_true]
      have hzero : ∑ k ∈ (Finset.univ.erase i).erase j,
          (if k = i then -2 * p i ^ 3 * (L * Y) i j
           else if k = j then 2 * p j ^ 3 * (L * Y) j i else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [hki, hkj]
      rw [hzero, add_zero]
    have hzero := hloc.hasDerivAt_eq_zero hFderiv
    linarith
  -- Choose ε maximizing Q(ε)
  let M : Fin m → Fin m → ℝ := fun i j => (L * Y) i j
  let Q : (Fin m → Bool) → ℝ := fun e =>
    ∑ i : Fin m, ∑ j : Fin m, sgn (e i) * sgn (e j) * p i ^ 4 * p j * M i j
  obtain ⟨e, _, hemax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m → Bool)) Q
    ⟨fun _ => true, Finset.mem_univ _⟩
  let z : Fin m → ℝ := fun k => ∑ i : Fin m, sgn (e i) * p i * Y k i
  refine ⟨z, ?_, ?_⟩
  · -- ∑ k, z k ^ 2 = ∑ i, p i ^ 2 = F Y ≤ m
    have hent : ∀ a b : Fin m, ∑ k : Fin m, Y k a * Y k b = if a = b then 1 else 0 := by
      intro a b
      have := congrFun (congrFun hYorth a) b
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
    have hnorm : ∑ k : Fin m, z k ^ 2 = F Y := by
      calc ∑ k : Fin m, (∑ i : Fin m, sgn (e i) * p i * Y k i) ^ 2
          = ∑ k : Fin m, ∑ i : Fin m, ∑ j : Fin m,
              (sgn (e i) * p i) * (sgn (e j) * p j) * (Y k i * Y k j) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin m, ∑ j : Fin m,
              (sgn (e i) * p i) * (sgn (e j) * p j) * (∑ k : Fin m, Y k i * Y k j) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
        _ = ∑ i : Fin m, (sgn (e i) * p i) * (sgn (e i) * p i) := by
            refine Finset.sum_congr rfl fun i _ => by simp [hent]
        _ = F Y := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have h1 := sgn_sq (e i)
            calc (sgn (e i) * p i) * (sgn (e i) * p i)
                = (sgn (e i) * sgn (e i)) * p i ^ 2 := by ring
              _ = p i ^ 2 := by rw [h1, one_mul]
              _ = ((L * Y) i i ^ 2)⁻¹ := by simp [p, inv_pow]
    linarith [hnorm, hFY]
  · intro j
    let e' : Fin m → Bool := Function.update e j (!e j)
    have hle : Q e' ≤ Q e := hemax e' (Finset.mem_univ _)
    let term (f : Fin m → Bool) (a b : Fin m) : ℝ :=
      sgn (f a) * sgn (f b) * p a ^ 4 * p b * M a b
    have hdiff : Q e - Q e' =
        4 * p j ^ 4 * (sgn (e j) * (∑ i : Fin m, sgn (e i) * p i * M j i) - 1) := by
      have hsplit : ∀ f : Fin m → Bool,
          Q f = term f j j +
            (∑ b ∈ Finset.univ.erase j, term f j b) +
            (∑ a ∈ Finset.univ.erase j, term f a j) +
            (∑ a ∈ Finset.univ.erase j, ∑ b ∈ Finset.univ.erase j, term f a b) := by
        intro f
        change ∑ a, ∑ b, term f a b = _
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have hinner : ∑ a ∈ Finset.univ.erase j, ∑ b, term f a b =
            (∑ a ∈ Finset.univ.erase j, term f a j) +
            (∑ a ∈ Finset.univ.erase j, ∑ b ∈ Finset.univ.erase j, term f a b) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        rw [hinner]; ring
      rw [hsplit e, hsplit e']
      have hdiag_eq : term e' j j = term e j j := by
        simp only [term, e', Function.update_self, sgn_not]
        ring
      have hoff_eq : ∑ a ∈ Finset.univ.erase j, ∑ b ∈ Finset.univ.erase j, term e' a b =
          ∑ a ∈ Finset.univ.erase j, ∑ b ∈ Finset.univ.erase j, term e a b := by
        refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
        simp only [term, e', Function.update_of_ne (Finset.mem_erase.mp ha).1,
          Function.update_of_ne (Finset.mem_erase.mp hb).1]
      have hrow : ∑ b ∈ Finset.univ.erase j, (term e j b - term e' j b) =
          2 * p j ^ 4 * ∑ b ∈ Finset.univ.erase j, sgn (e j) * sgn (e b) * p b * M j b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb => ?_
        simp only [term, e', Function.update_self, Function.update_of_ne (Finset.mem_erase.mp hb).1,
          sgn_not]
        ring
      have hcol : ∑ a ∈ Finset.univ.erase j, (term e a j - term e' a j) =
          2 * p j ^ 4 * ∑ a ∈ Finset.univ.erase j, sgn (e j) * sgn (e a) * p a * M j a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        simp only [term, e', Function.update_self, Function.update_of_ne (Finset.mem_erase.mp ha).1,
          sgn_not]
        have hs := hsym a j
        have hswap : p a ^ 4 * p j * M a j = p j ^ 4 * p a * M j a := by
          calc p a ^ 4 * p j * M a j
              = p a * p j * (p a ^ 3 * M a j) := by ring
            _ = p a * p j * (p j ^ 3 * M j a) := by rw [hs]
            _ = p j ^ 4 * p a * M j a := by ring
        calc sgn (e a) * sgn (e j) * p a ^ 4 * p j * M a j -
              sgn (e a) * -sgn (e j) * p a ^ 4 * p j * M a j
            = 2 * sgn (e j) * sgn (e a) * (p a ^ 4 * p j * M a j) := by ring
          _ = 2 * sgn (e j) * sgn (e a) * (p j ^ 4 * p a * M j a) := by rw [hswap]
          _ = 2 * p j ^ 4 * (sgn (e j) * sgn (e a) * p a * M j a) := by ring
      have hcomb : sgn (e j) * (∑ i : Fin m, sgn (e i) * p i * M j i) - 1 =
          ∑ i ∈ Finset.univ.erase j, sgn (e j) * sgn (e i) * p i * M j i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), mul_add]
        have h1 : sgn (e j) * (sgn (e j) * p j * M j j) = 1 := by
          calc sgn (e j) * (sgn (e j) * p j * M j j)
              = (sgn (e j) * sgn (e j)) * (p j * M j j) := by ring
            _ = 1 * 1 := by rw [sgn_sq, show p j * M j j = 1 from inv_mul_cancel₀ (hdiag_ne j)]
            _ = 1 := one_mul 1
        rw [h1, add_sub_cancel_left, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hdiag_eq, hoff_eq, hcomb]
      have hsub1 : (∑ b ∈ Finset.univ.erase j, term e j b) -
          (∑ b ∈ Finset.univ.erase j, term e' j b) =
          ∑ b ∈ Finset.univ.erase j, (term e j b - term e' j b) := (Finset.sum_sub_distrib _ _).symm
      have hsub2 : (∑ a ∈ Finset.univ.erase j, term e a j) -
          (∑ a ∈ Finset.univ.erase j, term e' a j) =
          ∑ a ∈ Finset.univ.erase j, (term e a j - term e' a j) := (Finset.sum_sub_distrib _ _).symm
      linarith [hsub1, hsub2, hrow, hcol]
    have hp4_pos : 0 < 4 * p j ^ 4 := by
      have : 0 < p j ^ 2 := sq_pos_of_ne_zero (hp_ne j)
      nlinarith
    have hge1 : 1 ≤ sgn (e j) * (∑ i : Fin m, sgn (e i) * p i * M j i) := by
      nlinarith [hdiff, hle, hp4_pos]
    have heval : ∑ k : Fin m, L j k * z k = ∑ i : Fin m, sgn (e i) * p i * M j i := by
      calc ∑ k : Fin m, L j k * (∑ i : Fin m, sgn (e i) * p i * Y k i)
          = ∑ k : Fin m, ∑ i : Fin m, sgn (e i) * p i * (L j k * Y k i) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin m, sgn (e i) * p i * ∑ k : Fin m, L j k * Y k i := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
        _ = ∑ i : Fin m, sgn (e i) * p i * M j i := rfl
    rw [heval]
    calc (1 : ℝ) ≤ sgn (e j) * ∑ i, sgn (e i) * p i * M j i := hge1
      _ ≤ |sgn (e j) * ∑ i, sgn (e i) * p i * M j i| := le_abs_self _
      _ = |sgn (e j)| * |∑ i, sgn (e i) * p i * M j i| := abs_mul _ _
      _ = |∑ i, sgn (e i) * p i * M j i| := by rw [abs_sgn, one_mul]

lemma ball_plank_bound
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (m : ℕ) (hm : 0 < m) (f : Fin m → V →L[ℝ] ℝ) (hf : ∀ i, 1 ≤ ‖f i‖) :
    ∃ x : V, ‖x‖ = 1 ∧ ∀ i, (1 : ℝ) / m ≤ |f i x| := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have hne_ball : (Metric.closedBall (0 : V) 1).Nonempty :=
    ⟨0, by simp⟩
  have hcomp_ball : IsCompact (Metric.closedBall (0 : V) 1) := isCompact_closedBall 0 1
  have hex_u : ∀ i : Fin m, ∃ u : V, ‖u‖ ≤ 1 ∧ f i u = 1 := by
    intro i
    obtain ⟨v, hv_mem, hv_max⟩ := hcomp_ball.exists_isMaxOn hne_ball (f i).continuous.continuousOn
    have hfv_ge : 1 ≤ f i v := by
      have hnorm : ‖f i‖ ≤ f i v := by
        refine ContinuousLinearMap.opNorm_le_bound (f i) (by
          have := hv_max (by simp : (0 : V) ∈ Metric.closedBall 0 1)
          simpa using this) fun w => ?_
        by_cases hw : w = 0
        · simp [hw]
        · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
          have hpos_mem : (‖w‖⁻¹ • w) ∈ Metric.closedBall (0 : V) 1 := by
            simp [norm_smul, hwn.ne']
          have hneg_mem : (-(‖w‖⁻¹ • w)) ∈ Metric.closedBall (0 : V) 1 := by
            simp [norm_smul, hwn.ne']
          have h1 := hv_max hpos_mem
          have h2 := hv_max hneg_mem
          have h1' : f i w ≤ f i v * ‖w‖ := by
            change f i (‖w‖⁻¹ • w) ≤ f i v at h1
            rw [map_smul, smul_eq_mul] at h1
            have := mul_le_mul_of_nonneg_right h1 hwn.le
            field_simp [hwn.ne'] at this
            linarith
          have h2' : -f i w ≤ f i v * ‖w‖ := by
            change f i (-(‖w‖⁻¹ • w)) ≤ f i v at h2
            rw [map_neg, map_smul, smul_eq_mul] at h2
            have := mul_le_mul_of_nonneg_right h2 hwn.le
            field_simp [hwn.ne'] at this
            linarith
          exact abs_le.mpr ⟨by linarith, h1'⟩
      linarith [hf i]
    have hfv_pos : 0 < f i v := by linarith
    refine ⟨(f i v)⁻¹ • v, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hfv_pos)]
      have hvn : ‖v‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hv_mem
      have : (f i v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hfv_ge
      nlinarith [norm_nonneg v]
    · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hfv_pos.ne']
  choose u hu_norm hu_val using hex_u
  let L : Matrix (Fin m) (Fin m) ℝ := fun i k => f i (u k)
  obtain ⟨z, hz_sq, hz_lb⟩ := core_matrix_theorem hm L (fun i => hu_val i)
  have hz_l1 : ∑ k : Fin m, |z k| ≤ (m : ℝ) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) (fun _ => (1 : ℝ)) (fun k => |z k|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sq_abs] at hcs
    have hsq : (∑ k : Fin m, |z k|) ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith [hz_sq]
    have hnn : 0 ≤ ∑ k : Fin m, |z k| := Finset.sum_nonneg fun k _ => abs_nonneg _
    nlinarith
  let w : V := (m : ℝ)⁻¹ • ∑ k : Fin m, z k • u k
  have hm_pos : (0 : ℝ) < m := by positivity
  have hw_norm : ‖w‖ ≤ 1 := by
    calc ‖w‖ = (m : ℝ)⁻¹ * ‖∑ k : Fin m, z k • u k‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm_pos)]
      _ ≤ (m : ℝ)⁻¹ * ∑ k : Fin m, ‖z k • u k‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hm_pos.le)
      _ ≤ (m : ℝ)⁻¹ * ∑ k : Fin m, |z k| := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (inv_nonneg.mpr hm_pos.le)
          rw [norm_smul, Real.norm_eq_abs]
          nlinarith [hu_norm k, abs_nonneg (z k)]
      _ ≤ (m : ℝ)⁻¹ * (m : ℝ) := mul_le_mul_of_nonneg_left hz_l1 (inv_nonneg.mpr hm_pos.le)
      _ = 1 := inv_mul_cancel₀ hm_pos.ne'
  have hw_lb : ∀ i : Fin m, (1 : ℝ) / m ≤ |f i w| := by
    intro i
    have hfw : f i w = (m : ℝ)⁻¹ * ∑ k : Fin m, L i k * z k := by
      simp only [w, map_smul, map_sum, smul_eq_mul, L]
      congr 1; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hfw, abs_mul, abs_of_pos (inv_pos.mpr hm_pos), one_div]
    calc (m : ℝ)⁻¹ = (m : ℝ)⁻¹ * 1 := (mul_one _).symm
      _ ≤ (m : ℝ)⁻¹ * |∑ k, L i k * z k| := mul_le_mul_of_nonneg_left (hz_lb i) (inv_nonneg.mpr hm_pos.le)
  have hw_ne : w ≠ 0 := by
    intro h0
    have := hw_lb ⟨0, hm⟩
    rw [h0, map_zero, abs_zero] at this
    have : (0 : ℝ) < (1 : ℝ) / m := by positivity
    linarith
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  refine ⟨‖w‖⁻¹ • w, by simp [norm_smul, hw_pos.ne'], fun i => ?_⟩
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hw_pos)]
  have h1 : 1 ≤ ‖w‖⁻¹ := one_le_inv_iff₀.mpr ⟨hw_pos, hw_norm⟩
  have h2 : (1 : ℝ) / m ≤ |f i w| := hw_lb i
  calc (1 : ℝ) / m = 1 * ((1 : ℝ) / m) := (one_mul _).symm
    _ ≤ ‖w‖⁻¹ * |f i w| := mul_le_mul h1 h2 (by positivity) (by linarith)

/-! ### Part 2: `ℓ¹` tightness (`m = n`) -/

lemma l1_tight (n : ℕ) (hn : 0 < n) :
    (∀ x : Fin n → ℝ, ∑ j, |x j| = 1 → ∃ i : Fin n, |x i| ≤ (1 : ℝ) / n) ∧
    (∃ x : Fin n → ℝ, ∑ j, |x j| = 1 ∧ ∀ i : Fin n, |x i| = (1 : ℝ) / n) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  constructor
  · intro x hx
    by_contra h
    push Not at h
    have hgt : ∑ i : Fin n, (1 : ℝ) / n < ∑ i : Fin n, |x i| :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i _ => h i
    simp [hx, hn_pos.ne'] at hgt
  · refine ⟨fun _ => (1 : ℝ) / n, ?_, fun _ => abs_of_pos (by positivity)⟩
    simp [hn_pos.ne']

/-! ### Part 3: Parent Euclidean `n = 2, m = 2` case -/

lemma euclidean_two :
    (∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → min (x ^ 2) (y ^ 2) ≤ 1 / 2) ∧
    ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ min (x ^ 2) (y ^ 2) = 1 / 2 := by
  constructor
  · intro x y h
    have h1 := min_le_left (x ^ 2) (y ^ 2)
    have h2 := min_le_right (x ^ 2) (y ^ 2)
    linarith
  · refine ⟨Real.sqrt (1 / 2), Real.sqrt (1 / 2), ?_, ?_⟩
    · rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
    · rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]; simp

end OMA.S_mo_201486_c2.Proof

theorem OMA.solution : type_of% @OMA.S_mo_201486_c2.main := by
  refine ⟨fun V _ _ _ m hm f hf => OMA.S_mo_201486_c2.Proof.ball_plank_bound V m hm f hf,
    OMA.S_mo_201486_c2.Proof.l1_tight,
    OMA.S_mo_201486_c2.Proof.euclidean_two⟩
