import OMAReductions.R_ltf_degree1_weight_bks_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_ltf_degree1_weight_bks_R1_H1

open OMA.S_ltf_degree1_weight_bks

noncomputable def lin {n : ℕ} (w : Fin n → ℝ) (b : ℝ) (x : Bits n) : ℝ :=
  b + ∑ i : Fin n, w i * sign (x i)

noncomputable def W1 {n : ℕ} (w : Fin n → ℝ) (b : ℝ) : ℝ :=
  (∑ x : Bits n, out w b x) ^ 2 +
    ∑ i : Fin n, (∑ x : Bits n, out w b x * sign (x i)) ^ 2

lemma out_eq_ite_lin {n : ℕ} (w : Fin n → ℝ) (b : ℝ) (x : Bits n) :
    out w b x = if 0 ≤ lin w b x then 1 else -1 := rfl

lemma abs_sign (u : Bool) : |sign u| = 1 := by
  cases u <;> simp [sign]

lemma sign_not (u : Bool) : sign (!u) = -sign u := by
  cases u <;> simp [sign]

lemma W1_congr_out {n : ℕ} {w1 w2 : Fin n → ℝ} {b1 b2 : ℝ}
    (h : ∀ x : Bits n, out w1 b1 x = out w2 b2 x) :
    W1 w1 b1 = W1 w2 b2 := by
  unfold W1
  have h0 : (∑ x : Bits n, out w1 b1 x) = ∑ x : Bits n, out w2 b2 x := by
    refine Finset.sum_congr rfl ?_
    intro x _
    exact h x
  have h1 : ∀ i : Fin n,
      (∑ x : Bits n, out w1 b1 x * sign (x i)) ^ 2 =
      (∑ x : Bits n, out w2 b2 x * sign (x i)) ^ 2 := by
    intro i
    congr 1
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [h x]
  rw [h0]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  exact h1 i

lemma step_margin (n : ℕ) (w : Fin n → ℝ) (b : ℝ) :
    ∃ (b1 δ : ℝ), 0 < δ ∧
      (∀ x : Bits n, δ ≤ |lin w b1 x|) ∧
      (∀ x : Bits n, out w b1 x = out w b x) := by
  classical
  by_cases hneg : ∃ x : Bits n, lin w b x < 0
  · let N : Finset (Bits n) := Finset.univ.filter (fun x => lin w b x < 0)
    rcases hneg with ⟨x0, hx0⟩
    have hx0N : x0 ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ x0, hx0⟩
    have hImg : (N.image (lin w b)).Nonempty := ⟨lin w b x0, Finset.mem_image_of_mem _ hx0N⟩
    let m : ℝ := (N.image (lin w b)).max' hImg
    have hm_mem : m ∈ N.image (lin w b) := Finset.max'_mem _ hImg
    rcases Finset.mem_image.mp hm_mem with ⟨xm, hxmN, hxm_eq⟩
    have hm_neg : m < 0 := by
      rw [← hxm_eq]
      exact (Finset.mem_filter.mp hxmN).2
    have hle_m : ∀ x : Bits n, lin w b x < 0 → lin w b x ≤ m := by
      intro x hx
      have hxN : x ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hxN)
    refine ⟨b + (-m / 2), -m / 2, by linarith, ?_, ?_⟩
    · intro x
      have hlin : lin w (b + (-m / 2)) x = lin w b x + (-m / 2) := by
        unfold lin
        ring
      rw [hlin]
      by_cases hx : 0 ≤ lin w b x
      · exact le_trans (by linarith) (le_abs_self _)
      · have hxlt : lin w b x < 0 := lt_of_not_ge hx
        have hxm : lin w b x ≤ m := hle_m x hxlt
        exact le_trans (by linarith) (neg_le_abs _)
    · intro x
      rw [out_eq_ite_lin, out_eq_ite_lin]
      have hlin : lin w (b + (-m / 2)) x = lin w b x + (-m / 2) := by
        unfold lin
        ring
      rw [hlin]
      by_cases hx : 0 ≤ lin w b x
      · rw [if_pos (by linarith), if_pos hx]
      · have hxlt : lin w b x < 0 := lt_of_not_ge hx
        have hxm : lin w b x ≤ m := hle_m x hxlt
        have hnot : ¬ (0 ≤ lin w b x + (-m / 2)) := not_le.mpr (by linarith)
        rw [if_neg hnot, if_neg hx]
  · refine ⟨b + 1, 1, zero_lt_one, ?_, ?_⟩
    · intro x
      have hx : 0 ≤ lin w b x := not_lt.mp (fun h => hneg ⟨x, h⟩)
      have hlin : lin w (b + 1) x = lin w b x + 1 := by
        unfold lin
        ring
      rw [hlin]
      exact le_trans (by linarith) (le_abs_self _)
    · intro x
      have hx : 0 ≤ lin w b x := not_lt.mp (fun h => hneg ⟨x, h⟩)
      rw [out_eq_ite_lin, out_eq_ite_lin]
      have hlin : lin w (b + 1) x = lin w b x + 1 := by
        unfold lin
        ring
      rw [hlin, if_pos (by linarith), if_pos hx]

lemma step_nonzero_weights (n : ℕ) (w : Fin n → ℝ) (b1 δ : ℝ)
    (hδ : 0 < δ) (hmargin : ∀ x : Bits n, δ ≤ |lin w b1 x|) :
    ∃ (w2 : Fin n → ℝ),
      (∀ i : Fin n, w2 i ≠ 0) ∧
      (∀ x : Bits n, lin w2 b1 x ≠ 0) ∧
      (∀ x : Bits n, out w2 b1 x = out w b1 x) := by
  classical
  let η : ℝ := δ / (2 * ((n : ℝ) + 1))
  have hdenom : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  have hη : 0 < η := div_pos hδ hdenom
  let w2 : Fin n → ℝ := fun i => if w i = 0 then η else w i
  have hw2_ne : ∀ i : Fin n, w2 i ≠ 0 := by
    intro i
    dsimp [w2]
    split_ifs with h
    · exact ne_of_gt hη
    · exact h
  have hdiff : ∀ x : Bits n, |lin w2 b1 x - lin w b1 x| < δ / 2 := by
    intro x
    have hsub : lin w2 b1 x - lin w b1 x = ∑ i : Fin n, (w2 i - w i) * sign (x i) := by
      unfold lin
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    rw [hsub]
    have hterm : ∀ i : Fin n, |(w2 i - w i) * sign (x i)| ≤ η := by
      intro i
      rw [abs_mul, abs_sign, mul_one]
      dsimp [w2]
      split_ifs with h
      · rw [h, sub_zero, abs_of_pos hη]
      · rw [sub_self, abs_zero]
        exact le_of_lt hη
    have hsum_le : |∑ i : Fin n, (w2 i - w i) * sign (x i)| ≤ (n : ℝ) * η := by
      calc |∑ i : Fin n, (w2 i - w i) * sign (x i)|
          ≤ ∑ i : Fin n, |(w2 i - w i) * sign (x i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, η := Finset.sum_le_sum (fun i _ => hterm i)
        _ = (n : ℝ) * η := by simp [Finset.sum_const, nsmul_eq_mul]
    have hη_id : δ / 2 - (n : ℝ) * η = η := by
      dsimp [η]
      have hne : (2 : ℝ) * ((n : ℝ) + 1) ≠ 0 := ne_of_gt hdenom
      field_simp [hne]
      ring
    linarith
  refine ⟨w2, hw2_ne, ?_, ?_⟩
  · intro x
    have hd := abs_lt.mp (hdiff x)
    rcases le_abs.mp (hmargin x) with hpos | hneg
    · linarith
    · linarith
  · intro x
    rw [out_eq_ite_lin, out_eq_ite_lin]
    have hd := abs_lt.mp (hdiff x)
    rcases le_abs.mp (hmargin x) with hpos | hneg
    · rw [if_pos (by linarith), if_pos (by linarith)]
    · have hn1 : ¬ (0 ≤ lin w2 b1 x) := not_le.mpr (by linarith)
      have hn2 : ¬ (0 ≤ lin w b1 x) := not_le.mpr (by linarith)
      rw [if_neg hn1, if_neg hn2]

lemma step_nonneg_bias (n : ℕ) (w2 : Fin n → ℝ) (b1 : ℝ)
    (hw2 : ∀ i : Fin n, w2 i ≠ 0)
    (hsep : ∀ x : Bits n, lin w2 b1 x ≠ 0) :
    ∃ (w3 : Fin n → ℝ) (b3 : ℝ),
      0 ≤ b3 ∧
      (∀ i : Fin n, w3 i ≠ 0) ∧
      (∀ x : Bits n, lin w3 b3 x ≠ 0) ∧
      W1 w3 b3 = W1 w2 b1 := by
  by_cases hb1 : 0 ≤ b1
  · exact ⟨w2, b1, hb1, hw2, hsep, rfl⟩
  · let w3 : Fin n → ℝ := fun i => -w2 i
    let b3 : ℝ := -b1
    have hlin_neg : ∀ x : Bits n, lin w3 b3 x = -lin w2 b1 x := by
      intro x
      unfold lin
      dsimp [w3, b3]
      simp only [neg_mul, Finset.sum_neg_distrib]
      ring
    have hout_neg : ∀ x : Bits n, out w3 b3 x = -out w2 b1 x := by
      intro x
      rw [out_eq_ite_lin, out_eq_ite_lin, hlin_neg x]
      have hne := hsep x
      by_cases hs : 0 ≤ lin w2 b1 x
      · have hs_pos : 0 < lin w2 b1 x := lt_of_le_of_ne hs (Ne.symm hne)
        have hnot : ¬ (0 ≤ -lin w2 b1 x) := not_le.mpr (by linarith)
        rw [if_neg hnot, if_pos hs]
      · have hs_neg : lin w2 b1 x < 0 := lt_of_not_ge hs
        rw [if_pos (by linarith), if_neg hs]
        ring
    refine ⟨w3, b3, by dsimp [b3]; linarith, ?_, ?_, ?_⟩
    · intro i
      exact neg_ne_zero.mpr (hw2 i)
    · intro x
      rw [hlin_neg x]
      exact neg_ne_zero.mpr (hsep x)
    · unfold W1
      have h0 : (∑ x : Bits n, out w3 b3 x) ^ 2 = (∑ x : Bits n, out w2 b1 x) ^ 2 := by
        have hsum : (∑ x : Bits n, out w3 b3 x) = -∑ x : Bits n, out w2 b1 x := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl ?_
          intro x _
          exact hout_neg x
        rw [hsum, neg_sq]
      have h1 : ∀ i : Fin n,
          (∑ x : Bits n, out w3 b3 x * sign (x i)) ^ 2 =
          (∑ x : Bits n, out w2 b1 x * sign (x i)) ^ 2 := by
        intro i
        have hsum : (∑ x : Bits n, out w3 b3 x * sign (x i)) =
            -∑ x : Bits n, out w2 b1 x * sign (x i) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl ?_
          intro x _
          rw [hout_neg x, neg_mul]
        rw [hsum, neg_sq]
      rw [h0]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro i _
      exact h1 i

noncomputable def flipBit {n : ℕ} (w3 : Fin n → ℝ) (i : Fin n) (u : Bool) : Bool :=
  if 0 < w3 i then u else !u

noncomputable def phi {n : ℕ} (w3 : Fin n → ℝ) (x : Bits n) : Bits n :=
  fun i => flipBit w3 i (x i)

lemma phi_invol {n : ℕ} (w3 : Fin n → ℝ) (x : Bits n) : phi w3 (phi w3 x) = x := by
  ext i
  dsimp [phi, flipBit]
  split_ifs <;> cases x i <;> rfl

noncomputable def phiEquiv {n : ℕ} (w3 : Fin n → ℝ) : Bits n ≃ Bits n where
  toFun := phi w3
  invFun := phi w3
  left_inv := phi_invol w3
  right_inv := phi_invol w3

noncomputable def eps {n : ℕ} (w3 : Fin n → ℝ) (i : Fin n) : ℝ :=
  if 0 < w3 i then 1 else -1

lemma eps_sq {n : ℕ} (w3 : Fin n → ℝ) (i : Fin n) : (eps w3 i) ^ 2 = 1 := by
  dsimp [eps]
  split_ifs <;> norm_num

lemma sign_eq_eps_mul_phi {n : ℕ} (w3 : Fin n → ℝ) (x : Bits n) (i : Fin n) :
    sign (x i) = eps w3 i * sign (phi w3 x i) := by
  dsimp [eps, phi, flipBit]
  split_ifs <;> cases x i <;> simp [sign]

lemma step_pos_weights (n : ℕ) (w3 : Fin n → ℝ) (b3 : ℝ)
    (hb3 : 0 ≤ b3)
    (hw3 : ∀ i : Fin n, w3 i ≠ 0)
    (hsep : ∀ x : Bits n, lin w3 b3 x ≠ 0) :
    ∃ (w' : Fin n → ℝ) (b' : ℝ),
      0 ≤ b' ∧
      (∀ i : Fin n, 0 < w' i) ∧
      (∀ x : Bits n, lin w' b' x ≠ 0) ∧
      W1 w' b' = W1 w3 b3 := by
  let w' : Fin n → ℝ := fun i => |w3 i|
  let b' : ℝ := b3
  have hterm : ∀ (x : Bits n) (i : Fin n), w' i * sign (x i) = w3 i * sign (phi w3 x i) := by
    intro x i
    dsimp [w', phi, flipBit]
    split_ifs with hpos
    · rw [abs_of_pos hpos]
    · have hneg : w3 i < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hw3 i)
      rw [abs_of_neg hneg, sign_not]
      ring
  have hlin : ∀ x : Bits n, lin w' b' x = lin w3 b3 (phi w3 x) := by
    intro x
    unfold lin
    dsimp [b']
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i _
    exact hterm x i
  have hout : ∀ x : Bits n, out w' b' x = out w3 b3 (phi w3 x) := by
    intro x
    rw [out_eq_ite_lin, out_eq_ite_lin, hlin x]
  refine ⟨w', b', hb3, fun i => abs_pos.mpr (hw3 i), ?_, ?_⟩
  · intro x
    rw [hlin x]
    exact hsep (phi w3 x)
  · unfold W1
    have h0 : (∑ x : Bits n, out w' b' x) = ∑ y : Bits n, out w3 b3 y := by
      calc (∑ x : Bits n, out w' b' x)
          = ∑ x : Bits n, out w3 b3 (phiEquiv w3 x) := by
              refine Finset.sum_congr rfl ?_
              intro x _
              exact hout x
        _ = ∑ y : Bits n, out w3 b3 y := Equiv.sum_comp (phiEquiv w3) (fun y => out w3 b3 y)
    have h1 : ∀ i : Fin n,
        (∑ x : Bits n, out w' b' x * sign (x i)) ^ 2 =
        (∑ y : Bits n, out w3 b3 y * sign (y i)) ^ 2 := by
      intro i
      have hsum : (∑ x : Bits n, out w' b' x * sign (x i)) =
          eps w3 i * ∑ y : Bits n, out w3 b3 y * sign (y i) := by
        calc (∑ x : Bits n, out w' b' x * sign (x i))
            = ∑ x : Bits n, eps w3 i * (out w3 b3 (phiEquiv w3 x) * sign ((phiEquiv w3 x) i)) := by
                refine Finset.sum_congr rfl ?_
                intro x _
                rw [hout x, sign_eq_eps_mul_phi w3 x i]
                change out w3 b3 (phi w3 x) * (eps w3 i * sign (phi w3 x i)) =
                  eps w3 i * (out w3 b3 (phi w3 x) * sign (phi w3 x i))
                ring
          _ = eps w3 i * ∑ x : Bits n, out w3 b3 (phiEquiv w3 x) * sign ((phiEquiv w3 x) i) := by
                rw [← Finset.mul_sum]
          _ = eps w3 i * ∑ y : Bits n, out w3 b3 y * sign (y i) := by
                rw [Equiv.sum_comp (phiEquiv w3) (fun y => out w3 b3 y * sign (y i))]
      rw [hsum, mul_pow, eps_sq w3 i, one_mul]
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i _
    exact h1 i

end OMA.P_ltf_degree1_weight_bks_R1_H1

theorem OMA.solution : OMA.R_ltf_degree1_weight_bks_R1.H1 := by
  intro n w b
  rcases OMA.P_ltf_degree1_weight_bks_R1_H1.step_margin n w b with ⟨b1, δ, hδ, hmargin, hout1⟩
  rcases OMA.P_ltf_degree1_weight_bks_R1_H1.step_nonzero_weights n w b1 δ hδ hmargin with ⟨w2, hw2, hsep2, hout2⟩
  rcases OMA.P_ltf_degree1_weight_bks_R1_H1.step_nonneg_bias n w2 b1 hw2 hsep2 with ⟨w3, b3, hb3, hw3, hsep3, hw1_3⟩
  rcases OMA.P_ltf_degree1_weight_bks_R1_H1.step_pos_weights n w3 b3 hb3 hw3 hsep3 with ⟨w', b', hb', hw', hsep', hw1_4⟩
  have hw1_1 : OMA.P_ltf_degree1_weight_bks_R1_H1.W1 w b1 = OMA.P_ltf_degree1_weight_bks_R1_H1.W1 w b :=
    OMA.P_ltf_degree1_weight_bks_R1_H1.W1_congr_out hout1
  have hw1_2 : OMA.P_ltf_degree1_weight_bks_R1_H1.W1 w2 b1 = OMA.P_ltf_degree1_weight_bks_R1_H1.W1 w b1 :=
    OMA.P_ltf_degree1_weight_bks_R1_H1.W1_congr_out hout2
  have hw1_all : OMA.P_ltf_degree1_weight_bks_R1_H1.W1 w' b' = OMA.P_ltf_degree1_weight_bks_R1_H1.W1 w b := by
    rw [hw1_4, hw1_3, hw1_2, hw1_1]
  exact ⟨w', b', hb', hw', hsep', hw1_all⟩
