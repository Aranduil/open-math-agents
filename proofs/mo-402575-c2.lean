import OMAStatements.S_mo_402575_c2

open Matrix OMA.S_mo_402575_c2
open scoped BigOperators

private theorem two (r : ℝ) (hr : 0 ≤ r) (h : r < 1) :
    let K : Matrix (Fin 2) (Fin 2) ℝ := !![1, r; r, 1]
    let J : Matrix (Fin 2) (Fin 2) ℝ :=
      !![1 / (1 - r ^ 2), -r / (1 - r ^ 2); -r / (1 - r ^ 2), 1 / (1 - r ^ 2)]
    K * J = 1 ∧ (∑ i, ∑ j, J i j) = 2 / (1 + r) ∧ (∑ i, ∑ j, J i j) ≤ 2 := by
  have ha : 1 - r ^ 2 ≠ 0 := by nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1+r by linarith)]
  have hb : 1 + r ≠ 0 := by linarith
  dsimp only
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
      field_simp <;> ring
  · have he : (∑ i : Fin 2, ∑ j : Fin 2,
        (!![1 / (1 - r ^ 2), -r / (1 - r ^ 2); -r / (1 - r ^ 2), 1 / (1 - r ^ 2)] :
          Matrix (Fin 2) (Fin 2) ℝ) i j) = 2 / (1+r) := by
      simp [Fin.sum_univ_two]
      field_simp
      <;> ring
    refine ⟨he, ?_⟩
    rw [he, div_le_iff₀ (show 0 < 1+r by linarith)]
    linarith

private theorem bounds (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ)
    (hn : 1 ≤ n) (hp : K.PosDef) :
    (n : ℝ)^2 / entrySum K ≤ entrySum K⁻¹ ∧
    ∀ l : ℝ, 0 < l →
      (∀ v : Fin n → ℝ, l * ∑ i, (v i)^2 ≤ dotProduct v (K *ᵥ v)) →
      entrySum K⁻¹ ≤ (n : ℝ) / l := by
  let u : Fin n → ℝ := fun _ => 1
  let w := K⁻¹ *ᵥ u
  have hw : K *ᵥ w = u := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv K (K.isUnit_iff_isUnit_det.mp hp.isUnit), Matrix.one_mulVec]
  have hu : dotProduct u u = (n : ℝ) := by simp [u, dotProduct]
  have hk : dotProduct u (K *ᵥ u) = entrySum K := by
    simp [u, dotProduct, Matrix.mulVec, entrySum]
  have hi : dotProduct w u = entrySum K⁻¹ := by
    simp [w, u, dotProduct, Matrix.mulVec, entrySum]
  have hs (i j : Fin n) : K i j = K j i := by
    have hh := congrFun (congrFun hp.1 i) j
    simpa using hh.symm
  have hc : dotProduct w (K *ᵥ u) = dotProduct u (K *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hs j i]
      ring
  have hpos (v : Fin n → ℝ) : 0 ≤ dotProduct v (K *ᵥ v) := by
    simpa using hp.posSemidef.dotProduct_mulVec_nonneg v
  have hstrict : 0 < entrySum K := by
    rw [← hk]
    have hnz : u ≠ 0 := by
      intro h
      have hh := congrFun h (⟨0, by omega⟩ : Fin n)
      simpa [u] using hh
    simpa using hp.dotProduct_mulVec_pos hnz
  constructor
  · let t : ℝ := (n : ℝ) / entrySum K
    have hh := hpos (w - t • u)
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      dotProduct_sub, smul_dotProduct, smul_dotProduct, dotProduct_smul,
      dotProduct_smul, hc, hw, hu, hi, hk] at hh
    apply (div_le_iff₀ hstrict).2
    have ht : t * entrySum K = (n : ℝ) := div_mul_cancel₀ _ hstrict.ne'
    simp only [smul_eq_mul] at hh
    rw [ht] at hh
    have hle : t * (n : ℝ) ≤ entrySum K⁻¹ := by linarith
    have hmul := mul_le_mul_of_nonneg_right hle hstrict.le
    nlinarith [congrArg (fun y : ℝ => (n : ℝ) * y) ht]
  · intro l hl h
    have hh := h w
    rw [hw, hi] at hh
    have hsum : (∑ i : Fin n, (l * w i - 1)^2) =
        l^2 * (∑ i, (w i)^2) - 2*l*entrySum K⁻¹ + (n : ℝ) := by
      rw [← hi]
      simp only [dotProduct, u, mul_one]
      simp_rw [show ∀ a : ℝ, (l*a-1)^2 = l^2*a^2 - (2*l)*a + 1 by intro; ring]
      simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    have hnn : 0 ≤ (∑ i : Fin n, (l * w i - 1)^2) :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [hsum] at hnn
    apply (le_div_iff₀ hl).2
    have hm := mul_le_mul_of_nonneg_left hh hl.le
    nlinarith

private theorem separated (d n : ℕ) (s z : ℝ) (x : Fin n → Fin d → ℝ)
    (hn : 1 ≤ n) (hz : z < 1)
    (hr : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, rbfMatrix d n s x i j ≤ z) :
    (rbfMatrix d n s x).PosDef ∧ entrySum (rbfMatrix d n s x)⁻¹ ≤ (n : ℝ)/(1-z) := by
  let K := rbfMatrix d n s x
  let B := fun i j : Fin n => if i = j then 0 else K i j
  have hsym (i j : Fin n) : K i j = K j i := by
    unfold K rbfMatrix
    congr 3
    exact Finset.sum_congr rfl fun k _ => by ring
  have hdiag (i : Fin n) : K i i = 1 := by simp [K, rbfMatrix]
  have hb (i j : Fin n) : B i j = B j i := by
    simp [B, eq_comm, hsym]
  have hnon (i j : Fin n) : 0 ≤ B i j := by
    by_cases h : i = j <;> simp [B, h, K, rbfMatrix, Real.exp_nonneg]
  have hrow (i : Fin n) : ∑ j, B i j ≤ z := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [B, if_pos rfl, add_zero]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)) (hr i)
    rw [if_neg (Ne.symm (Finset.mem_erase.mp hj).1)]
  have hquad (v : Fin n → ℝ) : (1-z) * ∑ i, (v i)^2 ≤ dotProduct v (K *ᵥ v) := by
    have hsplit : dotProduct v (K *ᵥ v) =
        (∑ i, (v i)^2) + ∑ i, ∑ j, v i * (B i j * v j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
        ← Finset.sum_erase_add _ (fun j => v i * (B i j * v j)) (Finset.mem_univ i)]
      simp only [hdiag, B, if_pos rfl, one_mul, zero_mul, mul_zero, add_zero]
      rw [add_comm, sq]
      congr 1
      exact Finset.sum_congr rfl fun j hj => by
        rw [if_neg (Ne.symm (Finset.mem_erase.mp hj).1)]
    have hh (i j : Fin n) :
        -((v i)^2 * B i j) - (v j)^2 * B i j ≤ 2 * (v i * (B i j * v j)) := by
      nlinarith [mul_nonneg (sq_nonneg (v i + v j)) (hnon i j)]
    have hh' := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
      Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => hh i j
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hh'
    have hswap : (∑ i, ∑ j, (v j)^2 * B i j) = ∑ i, ∑ j, (v i)^2 * B i j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hb j i]
    rw [hswap] at hh'
    simp only [Finset.sum_neg_distrib, ← Finset.mul_sum] at hh'
    have hh'' : (∑ i, (v i)^2 * ∑ j, B i j) ≤ z * ∑ i, (v i)^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        rw [mul_comm z]
        exact mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg _)
    rw [hsplit]
    simp only [← Finset.mul_sum]
    nlinarith
  have hp : K.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · ext i j
      simpa using hsym j i
    · intro v hv
      have hh : 0 < ∑ i, (v i)^2 := by
        by_contra! hn
        apply hv
        funext i
        have hi := Finset.single_le_sum (f := fun j => (v j)^2)
          (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
        simp only [Pi.zero_apply]
        nlinarith [sq_nonneg (v i)]
      simpa using (mul_pos (sub_pos.mpr hz) hh).trans_le (hquad v)
  exact ⟨hp, (bounds n K hn hp).2 _ (sub_pos.mpr hz) hquad⟩

theorem OMA.solution : type_of% @OMA.S_mo_402575_c2.main := by
  refine ⟨two, bounds, ?_, ?_⟩
  · intro d n s z x _ _ hn hz hr
    exact separated d n s z x hn hz hr
  · intro d s M hd hs
    obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (2*M))
    have h1 : 1 ≤ n := by exact_mod_cast (le_max_left 1 (2*M)).trans hn.le
    let k : Fin d := ⟨0, by omega⟩
    let x : Fin n → Fin d → ℝ := fun i j => if j = k then 2*s*((n:ℝ)+1)*(i.val:ℝ) else 0
    let K := rbfMatrix d n s x
    have hsmall (i j : Fin n) (hij : i ≠ j) : K i j ≤ 1 / (2*(n:ℝ)+1) := by
      have hdist : 1 ≤ ((i.val:ℝ) - (j.val:ℝ))^2 := by
        have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
        rcases lt_or_gt_of_ne hv with h | h
        · have h' : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val by omega)
          nlinarith [mul_nonneg (show 0 ≤ (j.val:ℝ)-i.val-1 by linarith)
            (show 0 ≤ (j.val:ℝ)-i.val+1 by linarith)]
        · have h' : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val by omega)
          nlinarith [mul_nonneg (show 0 ≤ (i.val:ℝ)-j.val-1 by linarith)
            (show 0 ≤ (i.val:ℝ)-j.val+1 by linarith)]
      have hsum := Finset.single_le_sum (f := fun a : Fin d => (x i a - x j a)^2)
        (fun a _ => sq_nonneg _) (Finset.mem_univ k)
      have hex : 2*(n:ℝ) ≤ (∑ a, (x i a - x j a)^2) / (2*s^2) := by
        apply (le_div_iff₀ (by positivity)).2
        simp [x] at hsum
        have hm := mul_le_mul_of_nonneg_left hdist (sq_nonneg (2*s*((n:ℝ)+1)))
        have hn0 : 0 ≤ (n:ℝ) := by positivity
        nlinarith [mul_nonneg (sq_nonneg s) (show 0 ≤ (n:ℝ)^2+(n:ℝ)+1 by positivity)]
      change Real.exp _ ≤ _
      rw [neg_div, Real.exp_neg, one_div]
      apply inv_anti₀ (by positivity)
      linarith [Real.add_one_le_exp ((∑ a, (x i a - x j a)^2) / (2*s^2))]
    have hr (i : Fin n) : ∑ j ∈ Finset.univ.erase i, K i j ≤ 1/2 := by
      calc
        _ ≤ ∑ _j ∈ Finset.univ.erase i, (1:ℝ)/(2*(n:ℝ)+1) :=
          Finset.sum_le_sum fun j hj => hsmall i j (Ne.symm (Finset.mem_erase.mp hj).1)
        _ ≤ (n:ℝ) * (1/(2*(n:ℝ)+1)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast (Finset.card_le_card (Finset.erase_subset i Finset.univ)).trans_eq (by simp)
        _ ≤ _ := by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    have hp := (separated d n s (1/2) x h1 (by norm_num) hr).1
    refine ⟨n, x, h1, ?_, hp, ?_⟩
    · intro i j h
      apply Fin.ext
      have hh := congrFun h k
      simp only [x, if_pos rfl] at hh
      exact_mod_cast (mul_left_cancel₀ (show 2*s*((n:ℝ)+1) ≠ 0 by positivity) hh)
    · have hsum : entrySum K ≤ (n:ℝ)*2 := by
        unfold entrySum
        calc
          _ ≤ ∑ _i : Fin n, (2:ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
            have hi : K i i = 1 := by simp [K, rbfMatrix]
            rw [hi]
            linarith [hr i]
          _ = _ := by simp [mul_comm]
      have hn0 : (0:ℝ) < n := by linarith [ (le_max_left 1 (2*M)).trans_lt hn]
      have hk0 : 0 < entrySum K := by
        unfold entrySum
        apply Finset.sum_pos
        · intro i _
          apply Finset.sum_pos
          · intro j _
            exact Real.exp_pos _
          · exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        · exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hh : (n:ℝ)/2 ≤ (n:ℝ)^2 / entrySum K := by
        apply (le_div_iff₀ hk0).2
        nlinarith [mul_le_mul_of_nonneg_left hsum (show 0 ≤ (n:ℝ)/2 by positivity)]
      exact (show M < (n:ℝ)/2 by linarith [(le_max_right 1 (2*M)).trans_lt hn]).trans_le
        (hh.trans (bounds n K h1 hp).1)
