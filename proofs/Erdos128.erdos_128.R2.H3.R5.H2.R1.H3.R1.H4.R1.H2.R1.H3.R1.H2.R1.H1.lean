import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1

-- Step Erdos128.erdos_128.R2.H3.R5.H2.R1.H3.R1.H4.R1.H2.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos128.erdos_128.R2.H3.R5.H2.R1.H3.R1.H4.R1.H2.R1.H3.R1.H2.R1
-- Credit: @huurou

namespace Erdos128NearPentagonH1
open Finset

private def A (i j : Fin 13) : Bool :=
  ((#[7680,7424,6784,5696,6528,5440,2216,1108,562,269,171,87,63]:Array ℕ)[i.val]?.getD 0).testBit j.val

private lemma A_symm : ∀ i j : Fin 13, A i j = A j i := by decide +kernel
private lemma A_irrefl : ∀ i : Fin 13, A i i = false := by decide +kernel
private lemma A_tri_free : ∀ i j k : Fin 13, A i j = true → A j k = true → A i k = false := by
  decide +kernel

private abbrev adj5 (a b : Fin 5) : Prop := a + 1 = b ∨ b + 1 = a

private lemma adj5_symm (a b : Fin 5) : adj5 a b ↔ adj5 b a := by
  unfold adj5; tauto

private lemma adj5_iff_add (a b : Fin 5) : adj5 a b ↔ b = a + 1 ∨ b = a + 4 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma not_adj5_iff (a b : Fin 5) :
    ¬ adj5 a b ↔ a = b ∨ b = a + 2 ∨ a = b + 2 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma bad_edge_of_pair (c a b : Fin 5)
    (ha : a = c ∨ a = c + 2) (hb : b = c ∨ b = c + 2) : ¬ adj5 a b := by
  revert ha hb
  fin_cases c <;> fin_cases a <;> fin_cases b <;> decide

private def badSum (w : Fin 13 → ℝ) (l : Fin 13 → Fin 5) : ℝ :=
  ∑ i : Fin 13, ∑ j : Fin 13, if A i j = true ∧ ¬ adj5 (l i) (l j) then w i * w j else 0

private def deg (w : Fin 13 → ℝ) (l : Fin 13 → Fin 5) (i : Fin 13) (k : Fin 5) : ℝ :=
  ∑ j : Fin 13, if A i j = true ∧ l j = k then w j else 0

private def missDeg (w : Fin 13 → ℝ) (l : Fin 13 → Fin 5) (i : Fin 13) (k : Fin 5) : ℝ :=
  ∑ j : Fin 13, if A i j = false ∧ l j = k then w j else 0

private def colorW (w : Fin 13 → ℝ) (l : Fin 13 → Fin 5) (k : Fin 5) : ℝ :=
  ∑ j : Fin 13, if l j = k then w j else 0

private def missEdge (w : Fin 13 → ℝ) (l : Fin 13 → Fin 5) (a : Fin 5) : ℝ :=
  ∑ i : Fin 13, ∑ j : Fin 13, if A i j = false ∧ l i = a ∧ l j = a + 1 then w i * w j else 0

private lemma deg_nonneg {w : Fin 13 → ℝ} (hw : ∀ i, 0 ≤ w i) (l : Fin 13 → Fin 5)
    (i : Fin 13) (k : Fin 5) : 0 ≤ deg w l i k := by
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact hw j
  · exact le_rfl

private lemma missDeg_nonneg {w : Fin 13 → ℝ} (hw : ∀ i, 0 ≤ w i) (l : Fin 13 → Fin 5)
    (i : Fin 13) (k : Fin 5) : 0 ≤ missDeg w l i k := by
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact hw j
  · exact le_rfl

private lemma colorW_nonneg {w : Fin 13 → ℝ} (hw : ∀ i, 0 ≤ w i) (l : Fin 13 → Fin 5)
    (k : Fin 5) : 0 ≤ colorW w l k := by
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact hw j
  · exact le_rfl

private lemma missEdge_nonneg {w : Fin 13 → ℝ} (hw : ∀ i, 0 ≤ w i) (l : Fin 13 → Fin 5)
    (a : Fin 5) : 0 ≤ missEdge w l a := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact mul_nonneg (hw i) (hw j)
  · exact le_rfl

private lemma deg_add_missDeg (w : Fin 13 → ℝ) (l : Fin 13 → Fin 5) (i : Fin 13) (k : Fin 5) :
    deg w l i k + missDeg w l i k = colorW w l k := by
  unfold deg missDeg colorW
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases h : A i j <;> simp

private lemma sum_colorW (w : Fin 13 → ℝ) (l : Fin 13 → Fin 5) :
    ∑ c : Fin 5, colorW w l c = ∑ i : Fin 13, w i := by
  unfold colorW
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp

private lemma deg_add_deg_le_colorW {w : Fin 13 → ℝ} (hw : ∀ i, 0 ≤ w i) (l : Fin 13 → Fin 5)
    {i j : Fin 13} (hij : A i j = true) (k : Fin 5) :
    deg w l i k + deg w l j k ≤ colorW w l k := by
  unfold deg colorW
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u _
  by_cases hiu : A i u = true
  · have hju : A j u = false := by
      have hji : A j i = true := by rw [A_symm]; exact hij
      exact A_tri_free j i u hji hiu
    simp [hiu, hju]
  · by_cases hlu : l u = k
    · by_cases hju : A j u = true <;> simp [hiu, hlu, hju, hw u]
    · simp [hiu, hlu]

private lemma missDeg_add_missDeg_ge_colorW {w : Fin 13 → ℝ} (hw : ∀ i, 0 ≤ w i)
    (l : Fin 13 → Fin 5) {i j : Fin 13} (hij : A i j = true) (k : Fin 5) :
    colorW w l k ≤ missDeg w l i k + missDeg w l j k := by
  have h1 := deg_add_missDeg w l i k
  have h2 := deg_add_missDeg w l j k
  have h3 := deg_add_deg_le_colorW hw l hij k
  linarith

private lemma missEdge_eq_left (w : Fin 13 → ℝ) (l : Fin 13 → Fin 5) (a : Fin 5) :
    missEdge w l a = ∑ i : Fin 13, if l i = a then w i * missDeg w l i (a + 1) else 0 := by
  unfold missEdge missDeg
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : l i = a
  · simp [hi, Finset.mul_sum]
  · simp [hi]

private lemma missEdge_eq_right (w : Fin 13 → ℝ) (l : Fin 13 → Fin 5) (a : Fin 5) :
    missEdge w l a = ∑ j : Fin 13, if l j = a + 1 then w j * missDeg w l j a else 0 := by
  unfold missEdge missDeg
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : l j = a + 1
  · simp only [hj, ↓reduceIte, and_true, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [A_symm i j]
    split_ifs <;> ring
  · simp [hj]

private lemma sum_adj5_eq_deg (w : Fin 13 → ℝ) (l : Fin 13 → Fin 5) (i : Fin 13) (c : Fin 5) :
    (∑ j : Fin 13, if A i j = true ∧ adj5 c (l j) then w i * w j else 0) =
      w i * (deg w l i (c + 1) + deg w l i (c + 4)) := by
  unfold deg
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hne : c + 1 ≠ c + 4 := by fin_cases c <;> decide
  by_cases hA : A i j = true
  · by_cases h1 : l j = c + 1
    · have h4 : l j ≠ c + 4 := by rw [h1]; exact hne
      have hadj : adj5 c (l j) := (adj5_iff_add c (l j)).mpr (Or.inl h1)
      rw [if_pos ⟨hA, hadj⟩, if_pos ⟨hA, h1⟩, if_neg (fun h => h4 h.2), add_zero]
    · by_cases h4 : l j = c + 4
      · have hadj : adj5 c (l j) := (adj5_iff_add c (l j)).mpr (Or.inr h4)
        rw [if_pos ⟨hA, hadj⟩, if_neg (fun h => h1 h.2), if_pos ⟨hA, h4⟩, zero_add]
      · have hnadj : ¬ adj5 c (l j) := by
          rw [adj5_iff_add]; exact fun h => h.elim h1 h4
        rw [if_neg (fun h => hnadj h.2), if_neg (fun h => h1 h.2), if_neg (fun h => h4 h.2), add_zero, mul_zero]
  · simp [hA]

-- 局所最適性: l が badSum w を最小化するとき、各頂点の色変更で良い次数は増えない
private lemma local_opt {w : Fin 13 → ℝ} {l : Fin 13 → Fin 5}
    (hmin : ∀ l' : Fin 13 → Fin 5, badSum w l ≤ badSum w l')
    (i : Fin 13) (c : Fin 5) :
    w i * (deg w l i (c + 1) + deg w l i (c + 4)) ≤
      w i * (deg w l i (l i + 1) + deg w l i (l i + 4)) := by
  classical
  let l' : Fin 13 → Fin 5 := Function.update l i c
  have hle : badSum w l ≤ badSum w l' := hmin l'
  have hdiff :
      badSum w l' - badSum w l =
        2 * ∑ j : Fin 13,
          ((if A i j = true ∧ ¬ adj5 c (l j) then w i * w j else 0) -
           (if A i j = true ∧ ¬ adj5 (l i) (l j) then w i * w j else 0)) := by
    unfold badSum
    rw [← Finset.sum_sub_distrib]
    have hsplit : ∀ f : Fin 13 → Fin 13 → ℝ,
        (∑ u : Fin 13, ∑ v : Fin 13, f u v) =
          f i i + (∑ v ∈ univ.erase i, f i v) + (∑ u ∈ univ.erase i, f u i) +
            ∑ u ∈ univ.erase i, ∑ v ∈ univ.erase i, f u v := by
      intro f
      rw [← Finset.add_sum_erase _ _ (mem_univ i)]
      rw [← Finset.add_sum_erase _ (f i) (mem_univ i)]
      have hsub : ∀ u ∈ univ.erase i,
          (∑ v : Fin 13, f u v) = f u i + ∑ v ∈ univ.erase i, f u v := by
        intro u _
        rw [← Finset.add_sum_erase _ (f u) (mem_univ i)]
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib]
      ring
    have hbody :
        (∑ u : Fin 13, ((∑ v : Fin 13, if A u v = true ∧ ¬ adj5 (l' u) (l' v) then w u * w v else 0) -
          ∑ v : Fin 13, if A u v = true ∧ ¬ adj5 (l u) (l v) then w u * w v else 0)) =
        ∑ u : Fin 13, ∑ v : Fin 13,
          ((if A u v = true ∧ ¬ adj5 (l' u) (l' v) then w u * w v else 0) -
           (if A u v = true ∧ ¬ adj5 (l u) (l v) then w u * w v else 0)) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [← Finset.sum_sub_distrib]
    rw [hbody, hsplit]
    have hii :
        ((if A i i = true ∧ ¬ adj5 (l' i) (l' i) then w i * w i else 0) -
         (if A i i = true ∧ ¬ adj5 (l i) (l i) then w i * w i else 0)) = 0 := by
      simp [A_irrefl]
    have hrest :
        (∑ u ∈ univ.erase i, ∑ v ∈ univ.erase i,
          ((if A u v = true ∧ ¬ adj5 (l' u) (l' v) then w u * w v else 0) -
           (if A u v = true ∧ ¬ adj5 (l u) (l v) then w u * w v else 0))) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      apply Finset.sum_eq_zero
      intro v hv
      have hu' : u ≠ i := (Finset.mem_erase.mp hu).1
      have hv' : v ≠ i := (Finset.mem_erase.mp hv).1
      simp [l', Function.update_of_ne hu', Function.update_of_ne hv']
    have hrow :
        (∑ v ∈ univ.erase i,
          ((if A i v = true ∧ ¬ adj5 (l' i) (l' v) then w i * w v else 0) -
           (if A i v = true ∧ ¬ adj5 (l i) (l v) then w i * w v else 0))) =
        ∑ j : Fin 13,
          ((if A i j = true ∧ ¬ adj5 c (l j) then w i * w j else 0) -
           (if A i j = true ∧ ¬ adj5 (l i) (l j) then w i * w j else 0)) := by
      rw [← Finset.add_sum_erase _ _ (mem_univ i)]
      have h0 :
          ((if A i i = true ∧ ¬ adj5 c (l i) then w i * w i else 0) -
           (if A i i = true ∧ ¬ adj5 (l i) (l i) then w i * w i else 0)) = 0 := by
        simp [A_irrefl]
      rw [h0, zero_add]
      apply Finset.sum_congr rfl
      intro v hv
      have hv' : v ≠ i := (Finset.mem_erase.mp hv).1
      simp [l', Function.update_self, Function.update_of_ne hv']
    have hcol :
        (∑ u ∈ univ.erase i,
          ((if A u i = true ∧ ¬ adj5 (l' u) (l' i) then w u * w i else 0) -
           (if A u i = true ∧ ¬ adj5 (l u) (l i) then w u * w i else 0))) =
        ∑ j : Fin 13,
          ((if A i j = true ∧ ¬ adj5 c (l j) then w i * w j else 0) -
           (if A i j = true ∧ ¬ adj5 (l i) (l j) then w i * w j else 0)) := by
      rw [← Finset.add_sum_erase _ _ (mem_univ i)]
      have h0 :
          ((if A i i = true ∧ ¬ adj5 c (l i) then w i * w i else 0) -
           (if A i i = true ∧ ¬ adj5 (l i) (l i) then w i * w i else 0)) = 0 := by
        simp [A_irrefl]
      rw [h0, zero_add]
      apply Finset.sum_congr rfl
      intro u hu
      have hu' : u ≠ i := (Finset.mem_erase.mp hu).1
      simp only [l', Function.update_self, Function.update_of_ne hu', A_symm u i,
        adj5_symm (l u) c, adj5_symm (l u) (l i), mul_comm (w u) (w i)]
    rw [hii, hrest, hrow, hcol]
    ring
  have hsum_nonneg :
      0 ≤ ∑ j : Fin 13,
        ((if A i j = true ∧ ¬ adj5 c (l j) then w i * w j else 0) -
         (if A i j = true ∧ ¬ adj5 (l i) (l j) then w i * w j else 0)) := by
    linarith
  have hconv :
      (∑ j : Fin 13,
        ((if A i j = true ∧ ¬ adj5 c (l j) then w i * w j else 0) -
         (if A i j = true ∧ ¬ adj5 (l i) (l j) then w i * w j else 0))) =
      (∑ j : Fin 13, if A i j = true ∧ adj5 (l i) (l j) then w i * w j else 0) -
      (∑ j : Fin 13, if A i j = true ∧ adj5 c (l j) then w i * w j else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hA : A i j = true
    · by_cases h1 : adj5 c (l j) <;> by_cases h2 : adj5 (l i) (l j) <;> simp [hA, h1, h2]
    · simp [hA]
  rw [hconv, sum_adj5_eq_deg, sum_adj5_eq_deg] at hsum_nonneg
  linarith

private lemma local_opt_plus2 {w : Fin 13 → ℝ} {l : Fin 13 → Fin 5}
    (hmin : ∀ l' : Fin 13 → Fin 5, badSum w l ≤ badSum w l') (i : Fin 13) :
    w i * deg w l i (l i + 2) ≤ w i * deg w l i (l i + 1) := by
  have h := local_opt hmin i (l i + 3)
  have h1 : (l i + 3) + 1 = l i + 4 := by
    have : (3 : Fin 5) + 1 = 4 := by decide
    rw [add_assoc, this]
  have h2 : (l i + 3) + 4 = l i + 2 := by
    have : (3 : Fin 5) + 4 = 2 := by decide
    rw [add_assoc, this]
  rw [h1, h2] at h
  linarith

private lemma local_opt_plus3 {w : Fin 13 → ℝ} {l : Fin 13 → Fin 5}
    (hmin : ∀ l' : Fin 13 → Fin 5, badSum w l ≤ badSum w l') (i : Fin 13) :
    w i * deg w l i (l i + 3) ≤ w i * deg w l i (l i + 4) := by
  have h := local_opt hmin i (l i + 2)
  have h1 : (l i + 2) + 1 = l i + 3 := by
    have : (2 : Fin 5) + 1 = 3 := by decide
    rw [add_assoc, this]
  have h2 : (l i + 2) + 4 = l i + 1 := by
    have : (2 : Fin 5) + 4 = 1 := by decide
    rw [add_assoc, this]
  rw [h1, h2] at h
  linarith

private lemma local_opt_same {w : Fin 13 → ℝ} (hw : ∀ i, 0 ≤ w i) {l : Fin 13 → Fin 5}
    (hmin : ∀ l' : Fin 13 → Fin 5, badSum w l ≤ badSum w l') (i : Fin 13) :
    w i * deg w l i (l i) ≤ w i * (deg w l i (l i + 1) + deg w l i (l i + 4)) := by
  have h := local_opt hmin i (l i + 1)
  have h1 : (l i + 1) + 1 = l i + 2 := by
    have : (1 : Fin 5) + 1 = 2 := by decide
    rw [add_assoc, this]
  have h2 : (l i + 1) + 4 = l i := by
    have : (1 : Fin 5) + 4 = 0 := by decide
    rw [add_assoc, this, add_zero]
  rw [h1, h2] at h
  have hd : 0 ≤ w i * deg w l i (l i + 2) := mul_nonneg (hw i) (deg_nonneg hw l i (l i + 2))
  linarith

-- 10候補の係数関数とその総和評価
private def coeffP (αp : Fin 5 → ℝ) (c a : Fin 5) : ℝ :=
  if a = c ∨ a = c + 2 then 1 else if a = c + 3 then αp c else 0

private def coeffM (αm : Fin 5 → ℝ) (c a : Fin 5) : ℝ :=
  if a = c ∨ a = c + 2 then 1 else if a = c + 4 then αm c else 0

private lemma sum_coeff_same {αp αm : Fin 5 → ℝ}
    (hp0 : ∀ c, 0 ≤ αp c) (hp1 : ∀ c, αp c ≤ 51 / 100)
    (hm0 : ∀ c, 0 ≤ αm c) (hm1 : ∀ c, αm c ≤ 51 / 100) (a : Fin 5) :
    (∑ c : Fin 5, (coeffP αp c a * coeffP αp c a + coeffM αm c a * coeffM αm c a)) ≤ 46 / 10 := by
  rw [Fin.sum_univ_five]
  fin_cases a <;> simp [coeffP, coeffM] <;>
    nlinarith [hp0 0, hp0 1, hp0 2, hp0 3, hp0 4,
               hp1 0, hp1 1, hp1 2, hp1 3, hp1 4,
               hm0 0, hm0 1, hm0 2, hm0 3, hm0 4,
               hm1 0, hm1 1, hm1 2, hm1 3, hm1 4]

private lemma sum_coeff_dist2 {αp αm : Fin 5 → ℝ}
    (_hp0 : ∀ c, 0 ≤ αp c) (hp1 : ∀ c, αp c ≤ 51 / 100)
    (_hm0 : ∀ c, 0 ≤ αm c) (hm1 : ∀ c, αm c ≤ 51 / 100)
    {a b : Fin 5} (hab : b = a + 2 ∨ a = b + 2) :
    (∑ c : Fin 5, (coeffP αp c a * coeffP αp c b + coeffM αm c a * coeffM αm c b)) ≤ 31 / 10 := by
  rw [Fin.sum_univ_five]
  fin_cases a <;> fin_cases b <;> simp [coeffP, coeffM] at hab ⊢ <;>
    linarith [hp1 0, hp1 1, hp1 2, hp1 3, hp1 4,
              hm1 0, hm1 1, hm1 2, hm1 3, hm1 4]

private lemma fin5_sum_shift (f : Fin 5 → ℝ) (c : Fin 5) :
    f c + f (c + 1) + f (c + 2) + f (c + 3) + f (c + 4) = ∑ k : Fin 5, f k := by
  have h := Equiv.sum_comp (Equiv.addLeft c) f
  rw [Fin.sum_univ_five] at h
  change f (c + 0) + f (c + 1) + f (c + 2) + f (c + 3) + f (c + 4) = ∑ k : Fin 5, f k at h
  rwa [add_zero] at h

private lemma fin5_sum_add (f : Fin 5 → ℝ) (k : Fin 5) :
    (∑ a : Fin 5, f (a + k)) = ∑ a : Fin 5, f a :=
  Equiv.sum_comp (Equiv.addRight k) f

private lemma fin13_sum_mul_sum (f g : Fin 13 → ℝ) :
    (∑ i : Fin 13, f i) * (∑ j : Fin 13, g j) = ∑ i : Fin 13, ∑ j : Fin 13, f i * g j := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]

private lemma coeffP_adj5 (αp : Fin 5 → ℝ) (c a b : Fin 5) :
    (if adj5 a b then coeffP αp c a * coeffP αp c b else 0) =
    (if a = c + 2 ∧ b = c + 3 then αp c else 0) +
    (if a = c + 3 ∧ b = c + 2 then αp c else 0) := by
  fin_cases c <;> fin_cases a <;> fin_cases b <;> simp [coeffP, adj5]

private lemma coeffM_adj5 (αm : Fin 5 → ℝ) (c a b : Fin 5) :
    (if adj5 a b then coeffM αm c a * coeffM αm c b else 0) =
    (if a = c + 4 ∧ b = c then αm c else 0) +
    (if a = c ∧ b = c + 4 then αm c else 0) := by
  fin_cases c <;> fin_cases a <;> fin_cases b <;> simp [coeffM, adj5]

-- 距離2のbad edge総和の上界
private lemma E_dist2_bound {w : Fin 13 → ℝ} (hw : ∀ i, 0 ≤ w i) {l : Fin 13 → Fin 5}
    (hmin : ∀ l' : Fin 13 → Fin 5, badSum w l ≤ badSum w l')
    (hWlo : ∀ c : Fin 5, (199 : ℝ) / 1000 ≤ colorW w l c) :
    (∑ i : Fin 13, ∑ j : Fin 13,
      if A i j = true ∧ (l j = l i + 2 ∨ l i = l j + 2) then w i * w j else 0) ≤
    4 * ((1 : ℝ) / 39) * (∑ a : Fin 5, missEdge w l a) +
      (1 / (((1 : ℝ) / 40) * (39 / 40) * (199 / 1000) ^ 2)) * (∑ a : Fin 5, missEdge w l a) ^ 2 := by
  classical
  let τ : ℝ := 1 / 40
  let Wlo : ℝ := 199 / 1000
  let M : Fin 5 → ℝ := fun a => missEdge w l a
  let Mtot : ℝ := ∑ a : Fin 5, M a
  have hMnn : ∀ a : Fin 5, 0 ≤ M a := fun a => missEdge_nonneg hw l a
  -- まず対称性より距離2の順序対和 = 2 * ∑ a, S a
  have hsymm_split :
      (∑ i : Fin 13, ∑ j : Fin 13,
        if A i j = true ∧ (l j = l i + 2 ∨ l i = l j + 2) then w i * w j else 0) =
      2 * ∑ a : Fin 5, ∑ i : Fin 13, ∑ j : Fin 13,
        if A i j = true ∧ l i = a ∧ l j = a + 2 then w i * w j else 0 := by
    have hdisj : ∀ a b : Fin 5, ¬ (b = a + 2 ∧ a = b + 2) := by
      intro a b; fin_cases a <;> fin_cases b <;> decide
    have h1 :
        (∑ i : Fin 13, ∑ j : Fin 13,
          if A i j = true ∧ (l j = l i + 2 ∨ l i = l j + 2) then w i * w j else 0) =
        (∑ i : Fin 13, ∑ j : Fin 13, if A i j = true ∧ l j = l i + 2 then w i * w j else 0) +
        (∑ i : Fin 13, ∑ j : Fin 13, if A i j = true ∧ l i = l j + 2 then w i * w j else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hA : A i j = true
      · by_cases h12 : l j = l i + 2
        · have h21 : ¬ (l i = l j + 2) := fun h => hdisj (l i) (l j) ⟨h12, h⟩
          rw [if_pos ⟨hA, Or.inl h12⟩, if_pos ⟨hA, h12⟩, if_neg (fun h => h21 h.2), add_zero]
        · by_cases h21 : l i = l j + 2
          · rw [if_pos ⟨hA, Or.inr h21⟩, if_neg (fun h => h12 h.2), if_pos ⟨hA, h21⟩, zero_add]
          · rw [if_neg (fun h => h.2.elim h12 h21), if_neg (fun h => h12 h.2),
                if_neg (fun h => h21 h.2), add_zero]
      · simp [hA]
    have h2 :
        (∑ i : Fin 13, ∑ j : Fin 13, if A i j = true ∧ l i = l j + 2 then w i * w j else 0) =
        (∑ i : Fin 13, ∑ j : Fin 13, if A i j = true ∧ l j = l i + 2 then w i * w j else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [A_symm j i, mul_comm (w j) (w i)]
    have h3 :
        (∑ i : Fin 13, ∑ j : Fin 13, if A i j = true ∧ l j = l i + 2 then w i * w j else 0) =
        ∑ a : Fin 5, ∑ i : Fin 13, ∑ j : Fin 13,
          if A i j = true ∧ l i = a ∧ l j = a + 2 then w i * w j else 0 := by
      symm
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single (l i)]
      · simp
      · intro a _ ha
        simp [Ne.symm ha]
      · intro h; exact (h (mem_univ _)).elim
    rw [h1, h2, h3]
    ring
  rw [hsymm_split]
  -- 各色 a に対する S a の評価
  have hSa : ∀ a : Fin 5,
      (∑ i : Fin 13, ∑ j : Fin 13,
        if A i j = true ∧ l i = a ∧ l j = a + 2 then w i * w j else 0) ≤
      (1 / 39) * (M (a + 1) + M a) +
        (M a * M (a + 1)) / (τ * (1 - τ) * Wlo ^ 2) := by
    intro a
    set Wa1 := colorW w l (a + 1)
    have hWa1 : Wlo ≤ Wa1 := hWlo (a + 1)
    have hWlo_pos : 0 < Wlo := by norm_num [Wlo]
    have hWa1_pos : 0 < Wa1 := by linarith
    -- 3領域の和で上界を取る
    have h3split :
        (∑ i : Fin 13, ∑ j : Fin 13,
          if A i j = true ∧ l i = a ∧ l j = a + 2 then w i * w j else 0) ≤
        (∑ i : Fin 13, ∑ j : Fin 13,
          if A i j = true ∧ l i = a ∧ l j = a + 2 ∧ missDeg w l i (a + 1) < τ * Wa1 then w i * w j else 0) +
        (∑ i : Fin 13, ∑ j : Fin 13,
          if A i j = true ∧ l i = a ∧ l j = a + 2 ∧ missDeg w l j (a + 1) < τ * Wa1 then w i * w j else 0) +
        (∑ i : Fin 13, ∑ j : Fin 13,
          if A i j = true ∧ l i = a ∧ l j = a + 2 ∧ τ * Wa1 ≤ missDeg w l i (a + 1) ∧ τ * Wa1 ≤ missDeg w l j (a + 1)
          then w i * w j else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      have hwij : 0 ≤ w i * w j := mul_nonneg (hw i) (hw j)
      by_cases hcond : A i j = true ∧ l i = a ∧ l j = a + 2
      · by_cases hi : missDeg w l i (a + 1) < τ * Wa1
        · by_cases hj : missDeg w l j (a + 1) < τ * Wa1
          · simp [hcond, hi, hj, not_le.mpr hi]; linarith
          · simp [hcond, hi, hj, not_le.mpr hi]
        · by_cases hj : missDeg w l j (a + 1) < τ * Wa1
          · simp [hcond, hi, hj, not_le.mpr hj]
          · simp [hcond, hi, hj, le_of_not_gt hi, le_of_not_gt hj]
      · rw [if_neg hcond,
            if_neg (fun h => hcond ⟨h.1, h.2.1, h.2.2.1⟩),
            if_neg (fun h => hcond ⟨h.1, h.2.1, h.2.2.1⟩),
            if_neg (fun h => hcond ⟨h.1, h.2.1, h.2.2.1⟩)]
        norm_num
    -- 項 (1a): j を外側にして局所最適性
    have h1a :
        (∑ i : Fin 13, ∑ j : Fin 13,
          if A i j = true ∧ l i = a ∧ l j = a + 2 ∧ missDeg w l i (a + 1) < τ * Wa1 then w i * w j else 0) ≤
        (1 / 39) * M (a + 1) := by
      rw [Finset.sum_comm]
      have hM1 : M (a + 1) = ∑ j : Fin 13, if l j = a + 2 then w j * missDeg w l j (a + 1) else 0 := by
        have hr := missEdge_eq_right w l (a + 1)
        have ha2 : (a + 1) + 1 = a + 2 := by fin_cases a <;> decide
        rw [ha2] at hr
        exact hr
      rw [hM1, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : l j = a + 2
      · simp only [hj, ↓reduceIte, true_and]
        by_cases hex : ∃ i : Fin 13, A i j = true ∧ l i = a ∧ missDeg w l i (a + 1) < τ * Wa1
        · rcases hex with ⟨i0, hi0A, _, hi0m⟩
          have htri := missDeg_add_missDeg_ge_colorW hw l hi0A (a + 1)
          have hd_add := deg_add_missDeg w l j (a + 1)
          have hdj_lt : deg w l j (a + 1) < τ * Wa1 := by linarith
          have hmj_gt : (1 - τ) * Wa1 < missDeg w l j (a + 1) := by linarith
          have hopt := local_opt_plus3 hmin j
          have hj3 : l j + 3 = a := by
            rw [hj]
            have : (2 : Fin 5) + 3 = 0 := by decide
            rw [add_assoc, this, add_zero]
          have hj4 : l j + 4 = a + 1 := by
            rw [hj]
            have : (2 : Fin 5) + 4 = 1 := by decide
            rw [add_assoc, this]
          rw [hj3, hj4] at hopt
          have hstep1 : w j * deg w l j (a + 1) ≤ w j * (τ * Wa1) :=
            mul_le_mul_of_nonneg_left (le_of_lt hdj_lt) (hw j)
          have hstep2 : w j * (τ * Wa1) ≤ (1 / 39) * (w j * missDeg w l j (a + 1)) := by
            have hτeq : τ = (1 / 39) * (1 - τ) := by norm_num [τ]
            have h1 : τ * Wa1 ≤ (1 / 39) * missDeg w l j (a + 1) := by
              rw [hτeq, mul_assoc]
              exact mul_le_mul_of_nonneg_left (le_of_lt hmj_gt) (by norm_num)
            have h2 := mul_le_mul_of_nonneg_left h1 (hw j)
            exact h2.trans_eq (mul_left_comm _ _ _)
          refine le_trans ?_ (le_trans hopt (le_trans hstep1 hstep2))
          unfold deg
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro i _
          rw [A_symm j i]
          by_cases hAi : A i j = true ∧ l i = a
          · by_cases hm : missDeg w l i (a + 1) < τ * Wa1
            · rw [if_pos ⟨hAi.1, hAi.2, hm⟩, if_pos hAi, mul_comm]
            · rw [if_neg (fun h => hm h.2.2), if_pos hAi]
              exact mul_nonneg (hw j) (hw i)
          · rw [if_neg (fun h => hAi ⟨h.1, h.2.1⟩), if_neg hAi, mul_zero]
        · rw [Finset.sum_eq_zero]
          · have : 0 ≤ w j * missDeg w l j (a + 1) := mul_nonneg (hw j) (missDeg_nonneg hw l j (a + 1))
            linarith
          · intro i _
            exact if_neg (fun h => hex ⟨i, h.1, h.2.1, h.2.2⟩)
      · simp [hj]
    -- 項 (1b): i を外側にして局所最適性
    have h1b :
        (∑ i : Fin 13, ∑ j : Fin 13,
          if A i j = true ∧ l i = a ∧ l j = a + 2 ∧ missDeg w l j (a + 1) < τ * Wa1 then w i * w j else 0) ≤
        (1 / 39) * M a := by
      have hM0 : M a = ∑ i : Fin 13, if l i = a then w i * missDeg w l i (a + 1) else 0 :=
        missEdge_eq_left w l a
      rw [hM0, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : l i = a
      · simp only [hi, ↓reduceIte, true_and]
        by_cases hex : ∃ j : Fin 13, A i j = true ∧ l j = a + 2 ∧ missDeg w l j (a + 1) < τ * Wa1
        · rcases hex with ⟨j0, hj0A, _, hj0m⟩
          have htri := missDeg_add_missDeg_ge_colorW hw l hj0A (a + 1)
          have hd_add := deg_add_missDeg w l i (a + 1)
          have hdi_lt : deg w l i (a + 1) < τ * Wa1 := by linarith
          have hmi_gt : (1 - τ) * Wa1 < missDeg w l i (a + 1) := by linarith
          have hopt := local_opt_plus2 hmin i
          rw [hi] at hopt
          have hstep1 : w i * deg w l i (a + 1) ≤ w i * (τ * Wa1) :=
            mul_le_mul_of_nonneg_left (le_of_lt hdi_lt) (hw i)
          have hstep2 : w i * (τ * Wa1) ≤ (1 / 39) * (w i * missDeg w l i (a + 1)) := by
            have hτeq : τ = (1 / 39) * (1 - τ) := by norm_num [τ]
            have h1 : τ * Wa1 ≤ (1 / 39) * missDeg w l i (a + 1) := by
              rw [hτeq, mul_assoc]
              exact mul_le_mul_of_nonneg_left (le_of_lt hmi_gt) (by norm_num)
            have h2 := mul_le_mul_of_nonneg_left h1 (hw i)
            exact h2.trans_eq (mul_left_comm _ _ _)
          refine le_trans ?_ (le_trans hopt (le_trans hstep1 hstep2))
          unfold deg
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro j _
          by_cases hAj : A i j = true ∧ l j = a + 2
          · by_cases hm : missDeg w l j (a + 1) < τ * Wa1
            · rw [if_pos ⟨hAj.1, hAj.2, hm⟩, if_pos hAj]
            · rw [if_neg (fun h => hm h.2.2), if_pos hAj]
              exact mul_nonneg (hw i) (hw j)
          · rw [if_neg (fun h => hAj ⟨h.1, h.2.1⟩), if_neg hAj, mul_zero]
        · rw [Finset.sum_eq_zero]
          · have : 0 ≤ w i * missDeg w l i (a + 1) := mul_nonneg (hw i) (missDeg_nonneg hw l i (a + 1))
            linarith
          · intro j _
            exact if_neg (fun h => hex ⟨j, h.1, h.2.1, h.2.2⟩)
      · simp [hi]
    -- 項 (1c): 積の評価
    have h1c :
        (∑ i : Fin 13, ∑ j : Fin 13,
          if A i j = true ∧ l i = a ∧ l j = a + 2 ∧ τ * Wa1 ≤ missDeg w l i (a + 1) ∧ τ * Wa1 ≤ missDeg w l j (a + 1)
          then w i * w j else 0) ≤
        (M a * M (a + 1)) / (τ * (1 - τ) * Wlo ^ 2) := by
      have hdenom_pos : 0 < τ * (1 - τ) * Wlo ^ 2 := by norm_num [τ, Wlo]
      rw [le_div_iff₀ hdenom_pos]
      have hM0 : M a = ∑ i : Fin 13, if l i = a then w i * missDeg w l i (a + 1) else 0 :=
        missEdge_eq_left w l a
      have hM1 : M (a + 1) = ∑ j : Fin 13, if l j = a + 2 then w j * missDeg w l j (a + 1) else 0 := by
        have hr := missEdge_eq_right w l (a + 1)
        have ha2 : (a + 1) + 1 = a + 2 := by fin_cases a <;> decide
        rw [ha2] at hr
        exact hr
      rw [hM0, hM1, fin13_sum_mul_sum, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      by_cases hcond : A i j = true ∧ l i = a ∧ l j = a + 2 ∧
          τ * Wa1 ≤ missDeg w l i (a + 1) ∧ τ * Wa1 ≤ missDeg w l j (a + 1)
      · rcases hcond with ⟨hA, hi, hj, hui, huj⟩
        rw [if_pos ⟨hA, hi, hj, hui, huj⟩, if_pos hi, if_pos hj]
        have htri := missDeg_add_missDeg_ge_colorW hw l hA (a + 1)
        have hprod_Wa : τ * (1 - τ) * Wa1 ^ 2 ≤ missDeg w l i (a + 1) * missDeg w l j (a + 1) := by
          have hτ_pos : 0 < τ := by norm_num [τ]
          have hmul : 0 ≤ (missDeg w l i (a + 1) - τ * Wa1) * (missDeg w l j (a + 1) - τ * Wa1) :=
            mul_nonneg (sub_nonneg.mpr hui) (sub_nonneg.mpr huj)
          have hlin_u : τ * Wa1 * Wa1 ≤ τ * Wa1 * (missDeg w l i (a + 1) + missDeg w l j (a + 1)) :=
            mul_le_mul_of_nonneg_left htri (mul_nonneg (le_of_lt hτ_pos) (le_of_lt hWa1_pos))
          have hdiff : missDeg w l i (a + 1) * missDeg w l j (a + 1) - τ * (1 - τ) * Wa1 ^ 2 =
              (missDeg w l i (a + 1) - τ * Wa1) * (missDeg w l j (a + 1) - τ * Wa1) +
              (τ * Wa1 * (missDeg w l i (a + 1) + missDeg w l j (a + 1)) - τ * Wa1 * Wa1) := by
            ring
          linarith
        have hprod_Wlo : τ * (1 - τ) * Wlo ^ 2 ≤ τ * (1 - τ) * Wa1 ^ 2 := by
          have : 0 < τ * (1 - τ) := by norm_num [τ]
          have hWlo_pos : 0 < Wlo := by norm_num [Wlo]
          have hsq : Wlo ^ 2 ≤ Wa1 ^ 2 := by nlinarith [hWa1, hWlo_pos]
          nlinarith
        have hwij : 0 ≤ w i * w j := mul_nonneg (hw i) (hw j)
        nlinarith
      · rw [if_neg hcond, zero_mul]
        by_cases hi : l i = a <;> by_cases hj : l j = a + 2 <;> simp [hi, hj]
        exact mul_nonneg (mul_nonneg (hw i) (missDeg_nonneg hw l i (a + 1)))
          (mul_nonneg (hw j) (missDeg_nonneg hw l j (a + 1)))
    linarith
  -- 5色で合計して2倍
  have hsum_Sa :
      (∑ a : Fin 5, ∑ i : Fin 13, ∑ j : Fin 13,
        if A i j = true ∧ l i = a ∧ l j = a + 2 then w i * w j else 0) ≤
      ∑ a : Fin 5, ((1 / 39) * (M (a + 1) + M a) + (M a * M (a + 1)) / (τ * (1 - τ) * Wlo ^ 2)) :=
    Finset.sum_le_sum (fun a _ => hSa a)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hsum_Sa
  have hlin : (∑ a : Fin 5, (M (a + 1) + M a)) = 2 * Mtot := by
    dsimp [Mtot]
    rw [Finset.sum_add_distrib, fin5_sum_add M 1]
    ring
  have hquad : (∑ a : Fin 5, M a * M (a + 1)) ≤ Mtot ^ 2 / 2 := by
    dsimp [Mtot]
    rw [Fin.sum_univ_five, Fin.sum_univ_five]
    have h0 : (0 : Fin 5) + 1 = 1 := by decide
    have h1 : (1 : Fin 5) + 1 = 2 := by decide
    have h2 : (2 : Fin 5) + 1 = 3 := by decide
    have h3 : (3 : Fin 5) + 1 = 4 := by decide
    have h4 : (4 : Fin 5) + 1 = 0 := by decide
    rw [h0, h1, h2, h3, h4]
    nlinarith [hMnn 0, hMnn 1, hMnn 2, hMnn 3, hMnn 4]
  have hdenom_pos : 0 < τ * (1 - τ) * Wlo ^ 2 := by norm_num [τ, Wlo]
  have hq_div : (∑ a : Fin 5, M a * M (a + 1)) / (τ * (1 - τ) * Wlo ^ 2) ≤
      (Mtot ^ 2 / 2) / (τ * (1 - τ) * Wlo ^ 2) :=
    div_le_div_of_nonneg_right hquad (le_of_lt hdenom_pos)
  have hfinal :
      2 * ((1 / 39) * (2 * Mtot) + (Mtot ^ 2 / 2) / (τ * (1 - τ) * Wlo ^ 2)) =
      4 * ((1 : ℝ) / 39) * Mtot + (1 / (((1 : ℝ) / 40) * (39 / 40) * (199 / 1000) ^ 2)) * Mtot ^ 2 := by
    dsimp [τ, Wlo]
    ring
  nlinarith

-- 同じ色内のbad edge総和の上界
private lemma E_same_bound {w : Fin 13 → ℝ} (hw : ∀ i, 0 ≤ w i) {l : Fin 13 → Fin 5}
    (hmin : ∀ l' : Fin 13 → Fin 5, badSum w l ≤ badSum w l')
    (hWlo : ∀ c : Fin 5, (199 : ℝ) / 1000 ≤ colorW w l c) :
    (∑ i : Fin 13, ∑ j : Fin 13, if A i j = true ∧ l i = l j then w i * w j else 0) ≤
    4 * ((1 : ℝ) / 39) * (∑ a : Fin 5, missEdge w l a) +
      (2 / (((1 : ℝ) / 40) * (79 / 40) * (199 / 1000) ^ 2)) * (∑ a : Fin 5, missEdge w l a) ^ 2 := by
  classical
  let τ : ℝ := 1 / 40
  let Wlo : ℝ := 199 / 1000
  let M : Fin 5 → ℝ := fun a => missEdge w l a
  let Mtot : ℝ := ∑ a : Fin 5, M a
  have hMnn : ∀ a : Fin 5, 0 ≤ M a := fun a => missEdge_nonneg hw l a
  -- 色ごとに分解
  have hcolor_split :
      (∑ i : Fin 13, ∑ j : Fin 13, if A i j = true ∧ l i = l j then w i * w j else 0) =
      ∑ a : Fin 5, ∑ i : Fin 13, ∑ j : Fin 13,
        if A i j = true ∧ l i = a ∧ l j = a then w i * w j else 0 := by
    symm
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single (l i)]
    · by_cases h : l i = l j
      · simp [h]
      · simp [h, Ne.symm h]
    · intro a _ ha
      simp [Ne.symm ha]
    · intro h; exact (h (mem_univ _)).elim
  rw [hcolor_split]
  -- 各色 a に対する評価
  have hSa : ∀ a : Fin 5,
      (∑ i : Fin 13, ∑ j : Fin 13,
        if A i j = true ∧ l i = a ∧ l j = a then w i * w j else 0) ≤
      2 * (1 / 39) * (M a + M (a + 4)) +
        (M a + M (a + 4)) ^ 2 / (τ * (2 - τ) * Wlo ^ 2) := by
    intro a
    set Wa1 := colorW w l (a + 1)
    set Wa4 := colorW w l (a + 4)
    have hWa1 : Wlo ≤ Wa1 := hWlo (a + 1)
    have hWa4 : Wlo ≤ Wa4 := hWlo (a + 4)
    let clean : Fin 13 → Prop := fun u => missDeg w l u (a + 1) < τ * Wa1 ∧ missDeg w l u (a + 4) < τ * Wa4
    have h3split :
        (∑ i : Fin 13, ∑ j : Fin 13,
          if A i j = true ∧ l i = a ∧ l j = a then w i * w j else 0) ≤
        (∑ i : Fin 13, ∑ j : Fin 13,
          if A i j = true ∧ l i = a ∧ l j = a ∧ clean i then w i * w j else 0) +
        (∑ i : Fin 13, ∑ j : Fin 13,
          if A i j = true ∧ l i = a ∧ l j = a ∧ clean j then w i * w j else 0) +
        (∑ i : Fin 13, ∑ j : Fin 13,
          if A i j = true ∧ l i = a ∧ l j = a ∧ ¬ clean i ∧ ¬ clean j then w i * w j else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      have hwij : 0 ≤ w i * w j := mul_nonneg (hw i) (hw j)
      by_cases hcond : A i j = true ∧ l i = a ∧ l j = a
      · by_cases hi : clean i <;> by_cases hj : clean j <;> (simp [hcond, hi, hj]; try linarith)
      · rw [if_neg hcond,
            if_neg (fun h => hcond ⟨h.1, h.2.1, h.2.2.1⟩),
            if_neg (fun h => hcond ⟨h.1, h.2.1, h.2.2.1⟩),
            if_neg (fun h => hcond ⟨h.1, h.2.1, h.2.2.1⟩)]
        norm_num
    have hMsum :
        M a + M (a + 4) =
          ∑ u : Fin 13, if l u = a then w u * (missDeg w l u (a + 1) + missDeg w l u (a + 4)) else 0 := by
      have hL := missEdge_eq_left w l a
      have hR := missEdge_eq_right w l (a + 4)
      have ha0 : (a + 4) + 1 = a := by
        have : (4 : Fin 5) + 1 = 0 := by decide
        rw [add_assoc, this, add_zero]
      rw [ha0] at hR
      dsimp [M]
      rw [hL, hR, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : l u = a
      · simp [hu]; ring
      · simp [hu]
    -- 項 (2a): i が clean -> j を外側にして局所最適性
    have h2a :
        (∑ i : Fin 13, ∑ j : Fin 13,
          if A i j = true ∧ l i = a ∧ l j = a ∧ clean i then w i * w j else 0) ≤
        (1 / 39) * (M a + M (a + 4)) := by
      rw [Finset.sum_comm, hMsum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : l j = a
      · simp only [hj, ↓reduceIte, true_and]
        by_cases hex : ∃ i : Fin 13, A i j = true ∧ l i = a ∧ clean i
        · rcases hex with ⟨i0, hi0A, _, hi0c⟩
          have htri1 := missDeg_add_missDeg_ge_colorW hw l hi0A (a + 1)
          have htri4 := missDeg_add_missDeg_ge_colorW hw l hi0A (a + 4)
          have hd1 := deg_add_missDeg w l j (a + 1)
          have hd4 := deg_add_missDeg w l j (a + 4)
          have hdj1 : deg w l j (a + 1) < τ * Wa1 := by linarith [hi0c.1]
          have hdj4 : deg w l j (a + 4) < τ * Wa4 := by linarith [hi0c.2]
          have hmj1 : (1 - τ) * Wa1 < missDeg w l j (a + 1) := by linarith [hi0c.1]
          have hmj4 : (1 - τ) * Wa4 < missDeg w l j (a + 4) := by linarith [hi0c.2]
          have hopt := local_opt_same hw hmin j
          rw [hj] at hopt
          have hstep1 : w j * (deg w l j (a + 1) + deg w l j (a + 4)) ≤ w j * (τ * (Wa1 + Wa4)) := by
            apply mul_le_mul_of_nonneg_left _ (hw j)
            linarith
          have hstep2 : w j * (τ * (Wa1 + Wa4)) ≤
              (1 / 39) * (w j * (missDeg w l j (a + 1) + missDeg w l j (a + 4))) := by
            have hτeq : τ = (1 / 39) * (1 - τ) := by norm_num [τ]
            have h1 : τ * (Wa1 + Wa4) ≤ (1 / 39) * (missDeg w l j (a + 1) + missDeg w l j (a + 4)) := by
              rw [hτeq, mul_assoc]
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              rw [mul_add]
              linarith [hmj1, hmj4]
            have h2 := mul_le_mul_of_nonneg_left h1 (hw j)
            exact h2.trans_eq (mul_left_comm _ _ _)
          refine le_trans ?_ (le_trans hopt (le_trans hstep1 hstep2))
          unfold deg
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro i _
          rw [A_symm j i]
          by_cases hAi : A i j = true ∧ l i = a
          · by_cases hc : clean i
            · rw [if_pos ⟨hAi.1, hAi.2, hc⟩, if_pos hAi, mul_comm]
            · rw [if_neg (fun h => hc h.2.2), if_pos hAi]
              exact mul_nonneg (hw j) (hw i)
          · rw [if_neg (fun h => hAi ⟨h.1, h.2.1⟩), if_neg hAi, mul_zero]
        · rw [Finset.sum_eq_zero]
          · have : 0 ≤ w j * (missDeg w l j (a + 1) + missDeg w l j (a + 4)) :=
              mul_nonneg (hw j) (add_nonneg (missDeg_nonneg hw l j (a + 1)) (missDeg_nonneg hw l j (a + 4)))
            linarith
          · intro i _
            exact if_neg (fun h => hex ⟨i, h.1, h.2.1, h.2.2⟩)
      · simp [hj]
    -- 項 (2b): 対称性より (2a) と同じ値
    have h2b :
        (∑ i : Fin 13, ∑ j : Fin 13,
          if A i j = true ∧ l i = a ∧ l j = a ∧ clean j then w i * w j else 0) =
        (∑ i : Fin 13, ∑ j : Fin 13,
          if A i j = true ∧ l i = a ∧ l j = a ∧ clean i then w i * w j else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [A_symm j i, mul_comm (w j) (w i)]
      by_cases hA : A i j = true <;> by_cases hi : l i = a <;> by_cases hj : l j = a <;>
        by_cases hc : clean i <;> simp [hA, hi, hj, hc]
    -- 項 (2c): ¬clean i ∧ ¬clean j
    have h2c :
        (∑ i : Fin 13, ∑ j : Fin 13,
          if A i j = true ∧ l i = a ∧ l j = a ∧ ¬ clean i ∧ ¬ clean j then w i * w j else 0) ≤
        (M a + M (a + 4)) ^ 2 / (τ * (2 - τ) * Wlo ^ 2) := by
      have hdenom_pos : 0 < τ * (2 - τ) * Wlo ^ 2 := by norm_num [τ, Wlo]
      rw [le_div_iff₀ hdenom_pos]
      rw [hMsum]
      conv_rhs => rw [sq, fin13_sum_mul_sum]
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      by_cases hcond : A i j = true ∧ l i = a ∧ l j = a ∧ ¬ clean i ∧ ¬ clean j
      · rcases hcond with ⟨hA, hi, hj, hni, hnj⟩
        rw [if_pos ⟨hA, hi, hj, hni, hnj⟩, if_pos hi, if_pos hj]
        set ui := missDeg w l i (a + 1) + missDeg w l i (a + 4)
        set uj := missDeg w l j (a + 1) + missDeg w l j (a + 4)
        have hτ_pos : 0 < τ := by norm_num [τ]
        have hWlo_pos : 0 < Wlo := by norm_num [Wlo]
        have hui : τ * Wlo ≤ ui := by
          by_cases h1 : τ * Wa1 ≤ missDeg w l i (a + 1)
          · have : 0 ≤ missDeg w l i (a + 4) := missDeg_nonneg hw l i (a + 4)
            have : τ * Wlo ≤ τ * Wa1 := mul_le_mul_of_nonneg_left hWa1 (le_of_lt hτ_pos)
            linarith
          · have h4 : τ * Wa4 ≤ missDeg w l i (a + 4) := by
              by_contra hlt
              exact hni ⟨lt_of_not_ge h1, lt_of_not_ge hlt⟩
            have : 0 ≤ missDeg w l i (a + 1) := missDeg_nonneg hw l i (a + 1)
            have : τ * Wlo ≤ τ * Wa4 := mul_le_mul_of_nonneg_left hWa4 (le_of_lt hτ_pos)
            linarith
        have huj : τ * Wlo ≤ uj := by
          by_cases h1 : τ * Wa1 ≤ missDeg w l j (a + 1)
          · have : 0 ≤ missDeg w l j (a + 4) := missDeg_nonneg hw l j (a + 4)
            have : τ * Wlo ≤ τ * Wa1 := mul_le_mul_of_nonneg_left hWa1 (le_of_lt hτ_pos)
            linarith
          · have h4 : τ * Wa4 ≤ missDeg w l j (a + 4) := by
              by_contra hlt
              exact hnj ⟨lt_of_not_ge h1, lt_of_not_ge hlt⟩
            have : 0 ≤ missDeg w l j (a + 1) := missDeg_nonneg hw l j (a + 1)
            have : τ * Wlo ≤ τ * Wa4 := mul_le_mul_of_nonneg_left hWa4 (le_of_lt hτ_pos)
            linarith
        have htri1 := missDeg_add_missDeg_ge_colorW hw l hA (a + 1)
        have htri4 := missDeg_add_missDeg_ge_colorW hw l hA (a + 4)
        have hsum_u : 2 * Wlo ≤ ui + uj := by linarith
        have hprod : τ * (2 - τ) * Wlo ^ 2 ≤ ui * uj := by
          have hmul : 0 ≤ (ui - τ * Wlo) * (uj - τ * Wlo) :=
            mul_nonneg (sub_nonneg.mpr hui) (sub_nonneg.mpr huj)
          have hlin_u : τ * Wlo * (2 * Wlo) ≤ τ * Wlo * (ui + uj) :=
            mul_le_mul_of_nonneg_left hsum_u (mul_nonneg (le_of_lt hτ_pos) (le_of_lt hWlo_pos))
          have hdiff : ui * uj - τ * (2 - τ) * Wlo ^ 2 =
              (ui - τ * Wlo) * (uj - τ * Wlo) + (τ * Wlo * (ui + uj) - τ * Wlo * (2 * Wlo)) := by
            ring
          linarith
        have hwij : 0 ≤ w i * w j := mul_nonneg (hw i) (hw j)
        nlinarith
      · rw [if_neg hcond, zero_mul]
        by_cases hi : l i = a <;> by_cases hj : l j = a <;> simp [hi, hj]
        exact mul_nonneg
          (mul_nonneg (hw i) (add_nonneg (missDeg_nonneg hw l i (a + 1)) (missDeg_nonneg hw l i (a + 4))))
          (mul_nonneg (hw j) (add_nonneg (missDeg_nonneg hw l j (a + 1)) (missDeg_nonneg hw l j (a + 4))))
    linarith
  have hsum_Sa :
      (∑ a : Fin 5, ∑ i : Fin 13, ∑ j : Fin 13,
        if A i j = true ∧ l i = a ∧ l j = a then w i * w j else 0) ≤
      ∑ a : Fin 5, (2 * (1 / 39) * (M a + M (a + 4)) + (M a + M (a + 4)) ^ 2 / (τ * (2 - τ) * Wlo ^ 2)) :=
    Finset.sum_le_sum (fun a _ => hSa a)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hsum_Sa
  have hlin : (∑ a : Fin 5, (M a + M (a + 4))) = 2 * Mtot := by
    dsimp [Mtot]
    rw [Finset.sum_add_distrib, fin5_sum_add M 4]
    ring
  have hquad : (∑ a : Fin 5, (M a + M (a + 4)) ^ 2) ≤ 2 * Mtot ^ 2 := by
    dsimp [Mtot]
    rw [Fin.sum_univ_five, Fin.sum_univ_five]
    have h0 : (0 : Fin 5) + 4 = 4 := by decide
    have h1 : (1 : Fin 5) + 4 = 0 := by decide
    have h2 : (2 : Fin 5) + 4 = 1 := by decide
    have h3 : (3 : Fin 5) + 4 = 2 := by decide
    have h4 : (4 : Fin 5) + 4 = 3 := by decide
    rw [h0, h1, h2, h3, h4]
    nlinarith [hMnn 0, hMnn 1, hMnn 2, hMnn 3, hMnn 4]
  have hdenom_pos : 0 < τ * (2 - τ) * Wlo ^ 2 := by norm_num [τ, Wlo]
  have hq_div : (∑ a : Fin 5, (M a + M (a + 4)) ^ 2) / (τ * (2 - τ) * Wlo ^ 2) ≤
      (2 * Mtot ^ 2) / (τ * (2 - τ) * Wlo ^ 2) :=
    div_le_div_of_nonneg_right hquad (le_of_lt hdenom_pos)
  have hfinal :
      2 * (1 / 39) * (2 * Mtot) + (2 * Mtot ^ 2) / (τ * (2 - τ) * Wlo ^ 2) =
      4 * ((1 : ℝ) / 39) * Mtot + (2 / (((1 : ℝ) / 40) * (79 / 40) * (199 / 1000) ^ 2)) * Mtot ^ 2 := by
    dsimp [τ, Wlo]
    ring
  nlinarith

-- 正規化された重み (∑ w = 1) に対する主補題
set_option maxHeartbeats 800000 in
private lemma normalized_main (l0 : Fin 13 → Fin 5) (w : Fin 13 → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : (∑ i : Fin 13, w i) = 1)
    (hbad0 : 20000 * badSum w l0 ≤ 1) :
    ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧ (∑ i : Fin 13, s i) = 1 / 2 ∧
      25 * (∑ i : Fin 13, ∑ j : Fin 13, if A i j = true then s i * s j else 0) ≤ 1 := by
  classical
  -- 最適彩色 l を取得
  obtain ⟨l, _, hmin_all⟩ := Finset.univ.exists_min_image (badSum w) Finset.univ_nonempty
  have hmin : ∀ l' : Fin 13 → Fin 5, badSum w l ≤ badSum w l' := fun l' => hmin_all l' (mem_univ l')
  have hbad : badSum w l ≤ 1 / 20000 := by
    have : badSum w l ≤ badSum w l0 := hmin l0
    linarith
  let W : Fin 5 → ℝ := colorW w l
  have hWnn : ∀ c : Fin 5, 0 ≤ W c := fun c => colorW_nonneg hw l c
  have hWsum : (∑ c : Fin 5, W c) = 1 := by rw [sum_colorW, hsum]
  let X : Fin 5 → ℝ := fun c => W c + W (c + 2)
  have hXsum : (∑ c : Fin 5, X c) = 2 := by
    dsimp [X]
    rw [Finset.sum_add_distrib, fin5_sum_add W 2, hWsum]
    norm_num
  -- 分岐 1: ある c で X c ≥ 1/2
  by_cases hbig : ∃ c : Fin 5, (1 : ℝ) / 2 ≤ X c
  · rcases hbig with ⟨c, hXc⟩
    have hXc_pos : 0 < X c := by linarith
    let s : Fin 13 → ℝ := fun i => if l i = c ∨ l i = c + 2 then w i / (2 * X c) else 0
    refine ⟨s, ?_, ?_, ?_⟩
    · intro i
      dsimp [s]
      split_ifs
      · constructor
        · exact div_nonneg (hw i) (by linarith)
        · rw [div_le_iff₀ (by linarith)]
          nlinarith [hw i]
      · exact ⟨le_rfl, hw i⟩
    · dsimp [s]
      have hne : c ≠ c + 2 := by fin_cases c <;> decide
      have hsum_s :
          (∑ i : Fin 13, if l i = c ∨ l i = c + 2 then w i / (2 * X c) else 0) =
          (W c + W (c + 2)) / (2 * X c) := by
        dsimp [W, colorW]
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h1 : l i = c
        · simp [h1, hne]
        · by_cases h2 : l i = c + 2 <;> simp [h1, h2]
      rw [hsum_s]
      change X c / (2 * X c) = 1 / 2
      field_simp
    · have hle : (∑ i : Fin 13, ∑ j : Fin 13, if A i j = true then s i * s j else 0) ≤ badSum w l := by
        unfold badSum
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        have hsi_le : s i ≤ w i := by
          dsimp [s]
          split_ifs
          · rw [div_le_iff₀ (by linarith)]; nlinarith [hw i]
          · exact hw i
        have hsj_le : s j ≤ w j := by
          dsimp [s]
          split_ifs
          · rw [div_le_iff₀ (by linarith)]; nlinarith [hw j]
          · exact hw j
        have hsi_nn : 0 ≤ s i := by
          dsimp [s]; split_ifs; exact div_nonneg (hw i) (by linarith); exact le_rfl
        have hsj_nn : 0 ≤ s j := by
          dsimp [s]; split_ifs; exact div_nonneg (hw j) (by linarith); exact le_rfl
        by_cases hA : A i j = true
        · by_cases hi : l i = c ∨ l i = c + 2
          · by_cases hj : l j = c ∨ l j = c + 2
            · have hnotadj := bad_edge_of_pair c (l i) (l j) hi hj
              simp only [hA, hnotadj, not_false_eq_true, and_self, ↓reduceIte]
              exact mul_le_mul hsi_le hsj_le hsj_nn (hw i)
            · have : s j = 0 := by dsimp [s]; simp [hj]
              simp only [hA, this, mul_zero, ↓reduceIte]
              split_ifs
              · exact mul_nonneg (hw i) (hw j)
              · exact le_rfl
          · have : s i = 0 := by dsimp [s]; simp [hi]
            simp only [hA, this, zero_mul, ↓reduceIte]
            split_ifs
            · exact mul_nonneg (hw i) (hw j)
            · exact le_rfl
        · simp [hA]
      linarith
  -- 分岐 2: すべての c で X c < 1/2
  · push Not at hbig
    let r : Fin 5 → ℝ := fun c => 1 / 2 - X c
    have hr_pos : ∀ c : Fin 5, 0 < r c := fun c => by dsimp [r]; linarith [hbig c]
    have hW3_gt : ∀ c : Fin 5, r c < W (c + 3) := by
      intro c
      have hsum5 : W c + W (c + 1) + W (c + 2) + W (c + 3) + W (c + 4) = 1 :=
        (fin5_sum_shift W c).trans hWsum
      have hXc4 : X (c + 4) = W (c + 4) + W (c + 1) := by
        dsimp [X]
        have : (c + 4) + 2 = c + 1 := by
          have : (4 : Fin 5) + 2 = 1 := by decide
          rw [add_assoc, this]
        rw [this]
      have hb4 := hbig (c + 4)
      dsimp [r, X] at *
      linarith
    have hW4_gt : ∀ c : Fin 5, r c < W (c + 4) := by
      intro c
      have hsum5 : W c + W (c + 1) + W (c + 2) + W (c + 3) + W (c + 4) = 1 :=
        (fin5_sum_shift W c).trans hWsum
      have hXc1 : X (c + 1) = W (c + 1) + W (c + 3) := by
        dsimp [X]
        have : (c + 1) + 2 = c + 3 := by fin_cases c <;> decide
        rw [this]
      have hb1 := hbig (c + 1)
      dsimp [r, X] at *
      linarith
    let αp : Fin 5 → ℝ := fun c => r c / W (c + 3)
    let αm : Fin 5 → ℝ := fun c => r c / W (c + 4)
    have hαp0 : ∀ c, 0 ≤ αp c := fun c => div_nonneg (le_of_lt (hr_pos c)) (hWnn (c + 3))
    have hαp1 : ∀ c, αp c ≤ 1 := fun c => by
      dsimp [αp]
      rw [div_le_one (by linarith [hr_pos c, hW3_gt c])]
      exact le_of_lt (hW3_gt c)
    have hαm0 : ∀ c, 0 ≤ αm c := fun c => div_nonneg (le_of_lt (hr_pos c)) (hWnn (c + 4))
    have hαm1 : ∀ c, αm c ≤ 1 := fun c => by
      dsimp [αm]
      rw [div_le_one (by linarith [hr_pos c, hW4_gt c])]
      exact le_of_lt (hW4_gt c)
    let sp : Fin 5 → Fin 13 → ℝ := fun c i => coeffP αp c (l i) * w i
    let sm : Fin 5 → Fin 13 → ℝ := fun c i => coeffM αm c (l i) * w i
    have hsp_bd : ∀ c i, 0 ≤ sp c i ∧ sp c i ≤ w i := by
      intro c i
      dsimp [sp, coeffP]
      split_ifs
      · exact ⟨by linarith [hw i], by linarith⟩
      · exact ⟨mul_nonneg (hαp0 c) (hw i), by nlinarith [hαp1 c, hw i]⟩
      · exact ⟨by linarith, by linarith [hw i]⟩
    have hsm_bd : ∀ c i, 0 ≤ sm c i ∧ sm c i ≤ w i := by
      intro c i
      dsimp [sm, coeffM]
      split_ifs
      · exact ⟨by linarith [hw i], by linarith⟩
      · exact ⟨mul_nonneg (hαm0 c) (hw i), by nlinarith [hαm1 c, hw i]⟩
      · exact ⟨by linarith, by linarith [hw i]⟩
    have hsp_sum : ∀ c : Fin 5, (∑ i : Fin 13, sp c i) = 1 / 2 := by
      intro c
      have h1 : (∑ i : Fin 13, sp c i) = W c + W (c + 2) + αp c * W (c + 3) := by
        dsimp [sp, coeffP, W, colorW]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        have h02 : c ≠ c + 2 := by fin_cases c <;> decide
        have h03 : c ≠ c + 3 := by fin_cases c <;> decide
        have h23 : c + 2 ≠ c + 3 := by fin_cases c <;> decide
        by_cases hc0 : l i = c
        · simp [hc0, h02, h03]
        · by_cases hc2 : l i = c + 2
          · simp [hc2, h23]
          · by_cases hc3 : l i = c + 3 <;> simp [hc0, hc2, hc3]
      rw [h1]
      have hW3pos : W (c + 3) ≠ 0 := ne_of_gt (by linarith [hr_pos c, hW3_gt c])
      dsimp [αp, r, X]
      field_simp [hW3pos]
      ring
    have hsm_sum : ∀ c : Fin 5, (∑ i : Fin 13, sm c i) = 1 / 2 := by
      intro c
      have h1 : (∑ i : Fin 13, sm c i) = W c + W (c + 2) + αm c * W (c + 4) := by
        dsimp [sm, coeffM, W, colorW]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        have h02 : c ≠ c + 2 := by fin_cases c <;> decide
        have h04 : c ≠ c + 4 := by fin_cases c <;> decide
        have h24 : c + 2 ≠ c + 4 := by fin_cases c <;> decide
        by_cases hc0 : l i = c
        · simp [hc0, h02, h04]
        · by_cases hc2 : l i = c + 2
          · simp [hc2, h24]
          · by_cases hc4 : l i = c + 4 <;> simp [hc0, hc2, hc4]
      rw [h1]
      have hW4pos : W (c + 4) ≠ 0 := ne_of_gt (by linarith [hr_pos c, hW4_gt c])
      dsimp [αm, r, X]
      field_simp [hW4pos]
      ring
    let Qp : Fin 5 → ℝ := fun c => ∑ i : Fin 13, ∑ j : Fin 13, if A i j = true then sp c i * sp c j else 0
    let Qm : Fin 5 → ℝ := fun c => ∑ i : Fin 13, ∑ j : Fin 13, if A i j = true then sm c i * sm c j else 0
    -- Qp と Qm の C5辺＋bad辺への分解
    have hQp_decomp : ∀ c : Fin 5,
        Qp c = 2 * W (c + 2) * r c - 2 * αp c * missEdge w l (c + 2) +
          ∑ i : Fin 13, ∑ j : Fin 13,
            if A i j = true ∧ ¬ adj5 (l i) (l j) then sp c i * sp c j else 0 := by
      intro c
      have hsplit :
          Qp c =
            (∑ i : Fin 13, ∑ j : Fin 13, if A i j = true ∧ adj5 (l i) (l j) then sp c i * sp c j else 0) +
            (∑ i : Fin 13, ∑ j : Fin 13, if A i j = true ∧ ¬ adj5 (l i) (l j) then sp c i * sp c j else 0) := by
        dsimp [Qp]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hA : A i j = true <;> by_cases hadj : adj5 (l i) (l j) <;> simp [hA, hadj]
      rw [hsplit]
      congr 1
      have hgood :
          (∑ i : Fin 13, ∑ j : Fin 13, if A i j = true ∧ adj5 (l i) (l j) then sp c i * sp c j else 0) =
          2 * αp c * (∑ i : Fin 13, ∑ j : Fin 13, if A i j = true ∧ l i = c + 2 ∧ l j = c + 3 then w i * w j else 0) := by
        have hpair : ∀ i j : Fin 13,
            (if A i j = true ∧ adj5 (l i) (l j) then sp c i * sp c j else 0) =
            (if A i j = true ∧ l i = c + 2 ∧ l j = c + 3 then αp c * (w i * w j) else 0) +
            (if A i j = true ∧ l i = c + 3 ∧ l j = c + 2 then αp c * (w i * w j) else 0) := by
          intro i j
          by_cases hA : A i j = true
          · simp only [hA, true_and]
            have hc := coeffP_adj5 αp c (l i) (l j)
            have hmul := congrArg (· * (w i * w j)) hc
            dsimp [sp] at hmul ⊢
            split_ifs at hmul ⊢ <;> nlinarith
          · simp [hA]
        simp_rw [hpair, Finset.sum_add_distrib]
        have hrev :
            (∑ i : Fin 13, ∑ j : Fin 13, if A i j = true ∧ l i = c + 3 ∧ l j = c + 2 then αp c * (w i * w j) else 0) =
            (∑ i : Fin 13, ∑ j : Fin 13, if A i j = true ∧ l i = c + 2 ∧ l j = c + 3 then αp c * (w i * w j) else 0) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          rw [A_symm j i, mul_comm (w j) (w i)]
          by_cases hA : A i j = true <;> by_cases hi : l i = c + 2 <;> by_cases hj : l j = c + 3 <;>
            simp [hA, hi, hj]
        rw [hrev]
        have hpull :
            (∑ i : Fin 13, ∑ j : Fin 13, if A i j = true ∧ l i = c + 2 ∧ l j = c + 3 then αp c * (w i * w j) else 0) =
            αp c * (∑ i : Fin 13, ∑ j : Fin 13, if A i j = true ∧ l i = c + 2 ∧ l j = c + 3 then w i * w j else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          split_ifs <;> ring
        rw [hpull]
        ring
      rw [hgood]
      have hedge_miss :
          (∑ i : Fin 13, ∑ j : Fin 13, if A i j = true ∧ l i = c + 2 ∧ l j = c + 3 then w i * w j else 0) +
          missEdge w l (c + 2) = W (c + 2) * W (c + 3) := by
        unfold missEdge
        have hc23 : (c + 2) + 1 = c + 3 := by fin_cases c <;> decide
        rw [hc23]
        dsimp [W, colorW]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        cases hA : A i j <;> by_cases hi : l i = c + 2 <;> by_cases hj : l j = c + 3 <;> simp [hi, hj]
      have hW3pos : W (c + 3) ≠ 0 := ne_of_gt (by linarith [hr_pos c, hW3_gt c])
      have hαW : αp c * W (c + 3) = r c := by dsimp [αp]; field_simp [hW3pos]
      linear_combination 2 * αp c * hedge_miss + 2 * W (c + 2) * hαW
    have hQm_decomp : ∀ c : Fin 5,
        Qm c = 2 * W c * r c - 2 * αm c * missEdge w l (c + 4) +
          ∑ i : Fin 13, ∑ j : Fin 13,
            if A i j = true ∧ ¬ adj5 (l i) (l j) then sm c i * sm c j else 0 := by
      intro c
      have hsplit :
          Qm c =
            (∑ i : Fin 13, ∑ j : Fin 13, if A i j = true ∧ adj5 (l i) (l j) then sm c i * sm c j else 0) +
            (∑ i : Fin 13, ∑ j : Fin 13, if A i j = true ∧ ¬ adj5 (l i) (l j) then sm c i * sm c j else 0) := by
        dsimp [Qm]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hA : A i j = true <;> by_cases hadj : adj5 (l i) (l j) <;> simp [hA, hadj]
      rw [hsplit]
      congr 1
      have hgood :
          (∑ i : Fin 13, ∑ j : Fin 13, if A i j = true ∧ adj5 (l i) (l j) then sm c i * sm c j else 0) =
          2 * αm c * (∑ i : Fin 13, ∑ j : Fin 13, if A i j = true ∧ l i = c + 4 ∧ l j = c then w i * w j else 0) := by
        have hpair : ∀ i j : Fin 13,
            (if A i j = true ∧ adj5 (l i) (l j) then sm c i * sm c j else 0) =
            (if A i j = true ∧ l i = c + 4 ∧ l j = c then αm c * (w i * w j) else 0) +
            (if A i j = true ∧ l i = c ∧ l j = c + 4 then αm c * (w i * w j) else 0) := by
          intro i j
          by_cases hA : A i j = true
          · simp only [hA, true_and]
            have hc := coeffM_adj5 αm c (l i) (l j)
            have hmul := congrArg (· * (w i * w j)) hc
            dsimp [sm] at hmul ⊢
            split_ifs at hmul ⊢ <;> nlinarith
          · simp [hA]
        simp_rw [hpair, Finset.sum_add_distrib]
        have hrev :
            (∑ i : Fin 13, ∑ j : Fin 13, if A i j = true ∧ l i = c ∧ l j = c + 4 then αm c * (w i * w j) else 0) =
            (∑ i : Fin 13, ∑ j : Fin 13, if A i j = true ∧ l i = c + 4 ∧ l j = c then αm c * (w i * w j) else 0) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          rw [A_symm j i, mul_comm (w j) (w i)]
          by_cases hA : A i j = true <;> by_cases hi : l i = c + 4 <;> by_cases hj : l j = c <;>
            simp [hA, hi, hj]
        rw [hrev]
        have hpull :
            (∑ i : Fin 13, ∑ j : Fin 13, if A i j = true ∧ l i = c + 4 ∧ l j = c then αm c * (w i * w j) else 0) =
            αm c * (∑ i : Fin 13, ∑ j : Fin 13, if A i j = true ∧ l i = c + 4 ∧ l j = c then w i * w j else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          split_ifs <;> ring
        rw [hpull]
        ring
      rw [hgood]
      have hedge_miss :
          (∑ i : Fin 13, ∑ j : Fin 13, if A i j = true ∧ l i = c + 4 ∧ l j = c then w i * w j else 0) +
          missEdge w l (c + 4) = W (c + 4) * W c := by
        unfold missEdge
        have hc40 : (c + 4) + 1 = c := by
          have : (4 : Fin 5) + 1 = 0 := by decide
          rw [add_assoc, this, add_zero]
        rw [hc40]
        dsimp [W, colorW]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        cases hA : A i j <;> by_cases hi : l i = c + 4 <;> by_cases hj : l j = c <;> simp [hi, hj]
      have hW4pos : W (c + 4) ≠ 0 := ne_of_gt (by linarith [hr_pos c, hW4_gt c])
      have hαW : αm c * W (c + 4) = r c := by dsimp [αm]; field_simp [hW4pos]
      linear_combination 2 * αm c * hedge_miss + 2 * W c * hαW
    -- サブ分岐 2a: ある c で X c ≥ 2/5 + 1/3000
    by_cases hunbal : ∃ c : Fin 5, (2 : ℝ) / 5 + 1 / 3000 ≤ X c
    · rcases hunbal with ⟨c, hXc⟩
      have hQp_le : Qp c ≤ 2 * W (c + 2) * r c + badSum w l := by
        rw [hQp_decomp c]
        have hm : 0 ≤ 2 * αp c * missEdge w l (c + 2) :=
          mul_nonneg (mul_nonneg (by norm_num) (hαp0 c)) (missEdge_nonneg hw l (c + 2))
        have hble :
            (∑ i : Fin 13, ∑ j : Fin 13, if A i j = true ∧ ¬ adj5 (l i) (l j) then sp c i * sp c j else 0) ≤
            badSum w l := by
          unfold badSum
          apply Finset.sum_le_sum; intro i _
          apply Finset.sum_le_sum; intro j _
          split_ifs
          · exact mul_le_mul (hsp_bd c i).2 (hsp_bd c j).2 (hsp_bd c j).1 (hw i)
          · exact le_rfl
        linarith
      have hQm_le : Qm c ≤ 2 * W c * r c + badSum w l := by
        rw [hQm_decomp c]
        have hm : 0 ≤ 2 * αm c * missEdge w l (c + 4) :=
          mul_nonneg (mul_nonneg (by norm_num) (hαm0 c)) (missEdge_nonneg hw l (c + 4))
        have hble :
            (∑ i : Fin 13, ∑ j : Fin 13, if A i j = true ∧ ¬ adj5 (l i) (l j) then sm c i * sm c j else 0) ≤
            badSum w l := by
          unfold badSum
          apply Finset.sum_le_sum; intro i _
          apply Finset.sum_le_sum; intro j _
          split_ifs
          · exact mul_le_mul (hsm_bd c i).2 (hsm_bd c j).2 (hsm_bd c j).1 (hw i)
          · exact le_rfl
        linarith
      have hsum_pair : Qp c + Qm c ≤ 2 / 25 := by
        have hquad : 2 * X c * r c ≤ 2 / 25 - 1 / 5000 := by
          dsimp [r]
          nlinarith [sq_nonneg (X c - 2 / 5)]
        dsimp [X] at hquad
        linarith
      by_cases h1 : Qp c ≤ 1 / 25
      · exact ⟨sp c, hsp_bd c, hsp_sum c, by linarith⟩
      · exact ⟨sm c, hsm_bd c, hsm_sum c, by linarith⟩
    -- サブ分岐 2b: すべての c で X c < 2/5 + 1/3000
    · push Not at hunbal
      have hXlo : ∀ c : Fin 5, (2 : ℝ) / 5 - 4 / 3000 < X c := by
        intro c
        have hsum5 : X c + X (c + 1) + X (c + 2) + X (c + 3) + X (c + 4) = 2 :=
          (fin5_sum_shift X c).trans hXsum
        linarith [hunbal (c + 1), hunbal (c + 2), hunbal (c + 3), hunbal (c + 4)]
      have hW_rel : ∀ c : Fin 5, W c = 1 - X (c + 1) - X (c + 2) := by
        intro c
        have hsum5 : W c + W (c + 1) + W (c + 2) + W (c + 3) + W (c + 4) = 1 :=
          (fin5_sum_shift W c).trans hWsum
        have hX1 : X (c + 1) = W (c + 1) + W (c + 3) := by
          dsimp [X]
          have : (c + 1) + 2 = c + 3 := by fin_cases c <;> decide
          rw [this]
        have hX2 : X (c + 2) = W (c + 2) + W (c + 4) := by
          dsimp [X]
          have : (c + 2) + 2 = c + 4 := by fin_cases c <;> decide
          rw [this]
        linarith
      have hWlo : ∀ c : Fin 5, (199 : ℝ) / 1000 ≤ W c := by
        intro c
        linarith [hW_rel c, hunbal (c + 1), hunbal (c + 2)]
      have hWhi : ∀ c : Fin 5, W c ≤ 201 / 1000 := by
        intro c
        have hsum3 : X c + X (c + 1) + X (c + 2) + X (c + 3) + X (c + 4) = 2 :=
          (fin5_sum_shift X c).trans hXsum
        linarith [hW_rel c, hunbal c, hunbal (c + 3), hunbal (c + 4)]
      have hαp_lo : ∀ c : Fin 5, (49 : ℝ) / 100 ≤ αp c := by
        intro c
        dsimp [αp, r]
        rw [le_div_iff₀ (by linarith [hWlo (c + 3)])]
        linarith [hunbal c, hWhi (c + 3)]
      have hαp_hi : ∀ c : Fin 5, αp c ≤ 51 / 100 := by
        intro c
        dsimp [αp, r]
        rw [div_le_iff₀ (by linarith [hWlo (c + 3)])]
        linarith [hXlo c, hWlo (c + 3)]
      have hαm_lo : ∀ c : Fin 5, (49 : ℝ) / 100 ≤ αm c := by
        intro c
        dsimp [αm, r]
        rw [le_div_iff₀ (by linarith [hWlo (c + 4)])]
        linarith [hunbal c, hWhi (c + 4)]
      have hαm_hi : ∀ c : Fin 5, αm c ≤ 51 / 100 := by
        intro c
        dsimp [αm, r]
        rw [div_le_iff₀ (by linarith [hWlo (c + 4)])]
        linarith [hXlo c, hWlo (c + 4)]
      -- 10候補の総和評価
      let Mtot : ℝ := ∑ a : Fin 5, missEdge w l a
      let Esame : ℝ := ∑ i : Fin 13, ∑ j : Fin 13, if A i j = true ∧ l i = l j then w i * w j else 0
      let Edist2 : ℝ := ∑ i : Fin 13, ∑ j : Fin 13,
        if A i j = true ∧ (l j = l i + 2 ∨ l i = l j + 2) then w i * w j else 0
      have hbad_decomp : badSum w l = Esame + Edist2 := by
        unfold badSum
        dsimp [Esame, Edist2]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        have hdisj : ∀ a b : Fin 5, ¬ (a = b ∧ (b = a + 2 ∨ a = b + 2)) := by
          intro a b; fin_cases a <;> fin_cases b <;> decide
        by_cases hA : A i j = true
        · by_cases hna : ¬ adj5 (l i) (l j)
          · rcases (not_adj5_iff (l i) (l j)).mp hna with heq | hdist
            · have hnd : ¬ (l j = l i + 2 ∨ l i = l j + 2) := fun h => hdisj (l i) (l j) ⟨heq, h⟩
              rw [if_pos ⟨hA, hna⟩, if_pos ⟨hA, heq⟩, if_neg (fun h => hnd h.2), add_zero]
            · have hne : l i ≠ l j := fun h => hdisj (l i) (l j) ⟨h, hdist⟩
              rw [if_pos ⟨hA, hna⟩, if_neg (fun h => hne h.2), if_pos ⟨hA, hdist⟩, zero_add]
          · have hne : l i ≠ l j := by
              intro h; apply hna; rw [not_adj5_iff]; exact Or.inl h
            have hnd : ¬ (l j = l i + 2 ∨ l i = l j + 2) := by
              intro h; apply hna; rw [not_adj5_iff]; exact Or.inr h
            rw [if_neg (fun h => hna h.2), if_neg (fun h => hne h.2), if_neg (fun h => hnd h.2), add_zero]
        · rw [if_neg (fun h => hA h.1), if_neg (fun h => hA h.1), if_neg (fun h => hA h.1), add_zero]
      have hsum_Q :
          (∑ c : Fin 5, (Qp c + Qm c)) ≤
            10 / 25 - (49 / 25) * Mtot + (46 / 10) * Esame + (31 / 10) * Edist2 := by
        have hexp :
            (∑ c : Fin 5, (Qp c + Qm c)) =
              (∑ c : Fin 5, 2 * X c * r c) -
              (∑ c : Fin 5, (2 * αp c * missEdge w l (c + 2) + 2 * αm c * missEdge w l (c + 4))) +
              ∑ i : Fin 13, ∑ j : Fin 13,
                if A i j = true ∧ ¬ adj5 (l i) (l j) then
                  (∑ c : Fin 5, (coeffP αp c (l i) * coeffP αp c (l j) +
                                  coeffM αm c (l i) * coeffM αm c (l j))) * (w i * w j)
                else 0 := by
          have h1 :
              (∑ c : Fin 5, (Qp c + Qm c)) =
              (∑ c : Fin 5, (2 * X c * r c - (2 * αp c * missEdge w l (c + 2) + 2 * αm c * missEdge w l (c + 4)))) +
              (∑ c : Fin 5, ∑ i : Fin 13, ∑ j : Fin 13,
                if A i j = true ∧ ¬ adj5 (l i) (l j) then sp c i * sp c j + sm c i * sm c j else 0) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro c _
            rw [hQp_decomp c, hQm_decomp c]
            have hadd :
                (∑ i : Fin 13, ∑ j : Fin 13, if A i j = true ∧ ¬ adj5 (l i) (l j) then sp c i * sp c j else 0) +
                (∑ i : Fin 13, ∑ j : Fin 13, if A i j = true ∧ ¬ adj5 (l i) (l j) then sm c i * sm c j else 0) =
                ∑ i : Fin 13, ∑ j : Fin 13,
                  if A i j = true ∧ ¬ adj5 (l i) (l j) then sp c i * sp c j + sm c i * sm c j else 0 := by
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro i _
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro j _
              split_ifs <;> ring
            dsimp [X]
            linarith
          rw [h1, Finset.sum_sub_distrib]
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          by_cases hcond : A i j = true ∧ ¬ adj5 (l i) (l j)
          · simp_rw [if_pos hcond]
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro c _
            dsimp [sp, sm]
            ring
          · simp_rw [if_neg hcond]
            simp
        rw [hexp]
        have hpos_part : (∑ c : Fin 5, 2 * X c * r c) ≤ 10 / 25 := by
          have hpt : ∀ c : Fin 5, 2 * X c * r c ≤ 2 / 25 - (3 / 5) * (X c - 2 / 5) := by
            intro c; dsimp [r]; nlinarith [sq_nonneg (X c - 2 / 5)]
          have hle := Finset.sum_le_sum (s := Finset.univ) (fun c _ => hpt c)
          have hrhs : (∑ c : Fin 5, (2 / 25 - (3 / 5) * (X c - 2 / 5))) = 10 / 25 := by
            rw [Fin.sum_univ_five]
            rw [Fin.sum_univ_five] at hXsum
            linarith
          linarith
        have hmiss_part :
            (49 / 25) * Mtot ≤
              ∑ c : Fin 5, (2 * αp c * missEdge w l (c + 2) + 2 * αm c * missEdge w l (c + 4)) := by
          have hpt : ∀ c : Fin 5,
              2 * (49 / 100) * missEdge w l (c + 2) + 2 * (49 / 100) * missEdge w l (c + 4) ≤
              2 * αp c * missEdge w l (c + 2) + 2 * αm c * missEdge w l (c + 4) := by
            intro c
            nlinarith [hαp_lo c, hαm_lo c, missEdge_nonneg hw l (c + 2), missEdge_nonneg hw l (c + 4)]
          have hle := Finset.sum_le_sum (s := Finset.univ) (fun c _ => hpt c)
          have heq :
              (∑ c : Fin 5, (2 * (49 / 100) * missEdge w l (c + 2) + 2 * (49 / 100) * missEdge w l (c + 4))) =
              (49 / 25) * Mtot := by
            dsimp [Mtot]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                fin5_sum_add (missEdge w l) 2, fin5_sum_add (missEdge w l) 4]
            ring
          linarith
        have hbad_part :
            (∑ i : Fin 13, ∑ j : Fin 13,
              if A i j = true ∧ ¬ adj5 (l i) (l j) then
                (∑ c : Fin 5, (coeffP αp c (l i) * coeffP αp c (l j) +
                                coeffM αm c (l i) * coeffM αm c (l j))) * (w i * w j)
              else 0) ≤
            (46 / 10) * Esame + (31 / 10) * Edist2 := by
          dsimp [Esame, Edist2]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_le_sum; intro i _
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_le_sum; intro j _
          have hwij : 0 ≤ w i * w j := mul_nonneg (hw i) (hw j)
          have hdisj : ∀ a b : Fin 5, ¬ (a = b ∧ (b = a + 2 ∨ a = b + 2)) := by
            intro a b; fin_cases a <;> fin_cases b <;> decide
          by_cases hA : A i j = true
          · by_cases hna : ¬ adj5 (l i) (l j)
            · rcases (not_adj5_iff (l i) (l j)).mp hna with heq | hdist
              · have hnd : ¬ (l j = l i + 2 ∨ l i = l j + 2) := fun h => hdisj (l i) (l j) ⟨heq, h⟩
                rw [if_pos ⟨hA, hna⟩, if_pos ⟨hA, heq⟩, if_neg (fun h => hnd h.2), heq]
                have hc := sum_coeff_same hαp0 hαp_hi hαm0 hαm_hi (l j)
                nlinarith
              · have hne : l i ≠ l j := fun h => hdisj (l i) (l j) ⟨h, hdist⟩
                rw [if_pos ⟨hA, hna⟩, if_neg (fun h => hne h.2), if_pos ⟨hA, hdist⟩]
                have hc := sum_coeff_dist2 hαp0 hαp_hi hαm0 hαm_hi hdist
                nlinarith
            · have hne : l i ≠ l j := by
                intro h; apply hna; rw [not_adj5_iff]; exact Or.inl h
              have hnd : ¬ (l j = l i + 2 ∨ l i = l j + 2) := by
                intro h; apply hna; rw [not_adj5_iff]; exact Or.inr h
              simp [hA, hna, hne, hnd]
          · simp [hA]
        linarith
      -- 核心不等式: (46/10) * Esame + (31/10) * Edist2 ≤ (49/25) * Mtot
      have hcore : (46 / 10) * Esame + (31 / 10) * Edist2 ≤ (49 / 25) * Mtot := by
        by_cases hMbig : (23 : ℝ) / 196000 ≤ Mtot
        · have hEd_nn : 0 ≤ Edist2 := by
            dsimp [Edist2]
            apply Finset.sum_nonneg; intro i _
            apply Finset.sum_nonneg; intro j _
            split_ifs; exact mul_nonneg (hw i) (hw j); exact le_rfl
          linarith
        · push Not at hMbig
          have hMnn : 0 ≤ Mtot := Finset.sum_nonneg (fun a _ => missEdge_nonneg hw l a)
          have hEd := E_dist2_bound hw hmin hWlo
          have hEs := E_same_bound hw hmin hWlo
          have hMsq : Mtot ^ 2 ≤ (23 / 196000) * Mtot := by nlinarith
          dsimp [Esame, Edist2, Mtot] at *
          nlinarith
      have hsum_le : (∑ c : Fin 5, (Qp c + Qm c)) ≤ 10 / 25 := by linarith
      -- 10個の候補の和 ≤ 10/25 なので最小のものが ≤ 1/25
      have hex : ∃ c : Fin 5, Qp c ≤ 1 / 25 ∨ Qm c ≤ 1 / 25 := by
        by_contra hall
        push Not at hall
        have hgt : 10 / 25 < ∑ c : Fin 5, (Qp c + Qm c) := by
          rw [Fin.sum_univ_five]
          linarith [(hall 0).1, (hall 0).2, (hall 1).1, (hall 1).2, (hall 2).1, (hall 2).2,
                    (hall 3).1, (hall 3).2, (hall 4).1, (hall 4).2]
        linarith
      rcases hex with ⟨c, hp | hm⟩
      · exact ⟨sp c, hsp_bd c, hsp_sum c, by linarith⟩
      · exact ⟨sm c, hsm_bd c, hsm_sum c, by linarith⟩

end Erdos128NearPentagonH1

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1
  dsimp only
  intro l w hw hbad
  change 20000 * (∑ i : Fin 13, ∑ j : Fin 13,
    if Erdos128NearPentagonH1.A i j = true ∧ ¬(l i + 1 = l j ∨ l j + 1 = l i) then w i * w j else 0) ≤
    (∑ i : Fin 13, w i) ^ 2 at hbad
  set W : ℝ := ∑ i : Fin 13, w i
  have hWnn : 0 ≤ W := Finset.sum_nonneg (fun i _ => hw i)
  rcases eq_or_lt_of_le hWnn with hW0 | hWpos
  · refine ⟨fun _ => 0, ?_, ?_, ?_⟩
    · intro i; exact ⟨le_rfl, hw i⟩
    · simp [← hW0]
    · simp [← hW0]
  · let w' : Fin 13 → ℝ := fun i => w i / W
    have hw' : ∀ i, 0 ≤ w' i := fun i => div_nonneg (hw i) (le_of_lt hWpos)
    have hsum' : (∑ i : Fin 13, w' i) = 1 := by
      dsimp [w']
      rw [← Finset.sum_div]
      exact div_self (ne_of_gt hWpos)
    have hbad' : 20000 * Erdos128NearPentagonH1.badSum w' l ≤ 1 := by
      unfold Erdos128NearPentagonH1.badSum Erdos128NearPentagonH1.adj5
      have hscale :
          (∑ i : Fin 13, ∑ j : Fin 13,
            if Erdos128NearPentagonH1.A i j = true ∧ ¬(l i + 1 = l j ∨ l j + 1 = l i) then w' i * w' j else 0) =
          (∑ i : Fin 13, ∑ j : Fin 13,
            if Erdos128NearPentagonH1.A i j = true ∧ ¬(l i + 1 = l j ∨ l j + 1 = l i) then w i * w j else 0) / W ^ 2 := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro j _
        dsimp [w']
        split_ifs <;> ring
      rw [hscale]
      have hWsq : 0 < W ^ 2 := sq_pos_of_pos hWpos
      rw [mul_div_assoc', div_le_one hWsq]
      exact hbad
    obtain ⟨s', hs'bd, hs'sum, hs'quad⟩ := Erdos128NearPentagonH1.normalized_main l w' hw' hsum' hbad'
    let s : Fin 13 → ℝ := fun i => W * s' i
    refine ⟨s, ?_, ?_, ?_⟩
    · intro i
      dsimp [s]
      constructor
      · exact mul_nonneg (le_of_lt hWpos) (hs'bd i).1
      · have h1 := mul_le_mul_of_nonneg_left (hs'bd i).2 (le_of_lt hWpos)
        dsimp [w'] at h1
        rwa [mul_div_cancel₀ _ (ne_of_gt hWpos)] at h1
    · dsimp [s]
      rw [← Finset.mul_sum, hs'sum]
      ring
    · have hquad_scale :
          (∑ i : Fin 13, ∑ j : Fin 13,
            if Erdos128NearPentagonH1.A i j = true then s i * s j else 0) =
          W ^ 2 * (∑ i : Fin 13, ∑ j : Fin 13,
            if Erdos128NearPentagonH1.A i j = true then s' i * s' j else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        dsimp [s]
        split_ifs <;> ring
      change 25 * (∑ i : Fin 13, ∑ j : Fin 13,
        if Erdos128NearPentagonH1.A i j = true then s i * s j else 0) ≤ W ^ 2
      rw [hquad_scale]
      nlinarith [sq_pos_of_pos hWpos]
