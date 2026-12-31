import OMAReductions.R_can_bounded_continued_fraction_digits_realize_every_sufficie_p_0091_R1_H1_R1

open OMA.S_can_bounded_continued_fraction_digits_realize_every_sufficie_p_0091 (M)

namespace DigitRecovery

-- Evaluate the word on (1,2), whose coordinates are positive and strictly increasing.
private def value (l : List ℤ) : ℤ × ℤ :=
  let P := (l.map M).prod
  (P 0 0 + 2 * P 0 1, P 1 0 + 2 * P 1 1)

private lemma value_nil : value [] = (1, 2) := by
  simp [value]

private lemma value_cons (a : ℤ) (l : List ℤ) :
    value (a :: l) = ((value l).2, (value l).1 + a * (value l).2) := by
  simp [value, Matrix.mul_apply, Fin.sum_univ_two, M]
  ring

private lemma increasing (l : List ℤ) (hl : ∀ a ∈ l, 1 ≤ a) :
    0 < (value l).1 ∧ (value l).1 < (value l).2 := by
  induction l with
  | nil => norm_num [value_nil]
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    obtain ⟨hx, hxy⟩ := ih (fun b hb => hl b (List.mem_cons_of_mem a hb))
    rw [value_cons]
    exact ⟨hx.trans hxy, by
      dsimp only
      have h := mul_le_mul_of_nonneg_right ha (hx.trans hxy).le
      omega⟩

-- For a nonempty word the ratio of the coordinates lies strictly between
-- the leading digit and its successor. The empty word has first coordinate 1.
private lemma recover (l r : List ℤ) (hl : ∀ a ∈ l, 1 ≤ a) (hr : ∀ b ∈ r, 1 ≤ b)
    (h : value l = value r) : l = r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons b r =>
      obtain ⟨hx, hxy⟩ := increasing r (fun c hc => hr c (List.mem_cons_of_mem b hc))
      rw [value_nil, value_cons, Prod.mk.injEq] at h
      omega
  | cons a l ih =>
    have hl' := fun c hc => hl c (List.mem_cons_of_mem a hc)
    obtain ⟨hx, hxy⟩ := increasing l hl'
    cases r with
    | nil =>
      rw [value_nil, value_cons, Prod.mk.injEq] at h
      omega
    | cons b r =>
      have hr' := fun c hc => hr c (List.mem_cons_of_mem b hc)
      obtain ⟨hu, huv⟩ := increasing r hr'
      rw [value_cons, value_cons, Prod.mk.injEq] at h
      rw [← h.1] at huv
      have he := h.2
      rw [← h.1] at he
      have hab : a = b := by
        rcases lt_trichotomy a b with hab | hab | hab
        · have hm := mul_le_mul_of_nonneg_right (show a + 1 ≤ b by omega) (hx.trans hxy).le
          rw [add_mul, one_mul] at hm
          omega
        · exact hab
        · have hm := mul_le_mul_of_nonneg_right (show b + 1 ≤ a by omega) (hx.trans hxy).le
          rw [add_mul, one_mul] at hm
          omega
      subst b
      have ht : value l = value r := Prod.ext (add_right_cancel he) h.1
      rw [ih r hl' hr' ht]

private lemma odd_det (l : List ℤ) (hl : l.length % 2 = 1) :
    (l.map M).prod 0 0 * (l.map M).prod 1 1 -
      (l.map M).prod 0 1 * (l.map M).prod 1 0 = -1 := by
  have hd : ((l.map M).prod).det = (-1 : ℤ) ^ l.length := by
    clear hl
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, Matrix.det_mul, ih, List.length_cons, pow_succ]
      simp [M, Matrix.det_fin_two, mul_comm]
  rw [← Matrix.det_fin_two, hd]
  exact (show Odd l.length from ⟨l.length / 2, by omega⟩).neg_one_pow

private lemma positive (l : List ℤ) (hl : ∀ a ∈ l, 1 ≤ a) :
    0 ≤ (l.map M).prod 0 1 ∧ 0 < (l.map M).prod 1 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    obtain ⟨hx, hy⟩ := ih (fun c hc => hl c (List.mem_cons_of_mem a hc))
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, Fin.sum_univ_two]
    simp [M]
    exact ⟨hy.le, add_pos_of_nonneg_of_pos hx (mul_pos ha hy)⟩

end DigitRecovery

open DigitRecovery

theorem OMA.solution :
    OMA.R_can_bounded_continued_fraction_digits_realize_every_sufficie_p_0091_R1_H1_R1.H2 := by
  intro l r lo ro hl hr h
  have pl := fun a ha => (hl a ha).1
  have pr := fun a ha => (hr a ha).1
  simp only [Prod.mk.injEq] at h
  obtain ⟨h11, h01, h10⟩ := h
  have hd := odd_det l lo
  rw [h11, h01, h10] at hd
  have h00 := mul_right_cancel₀ (positive r pr).2.ne'
    (sub_left_inj.mp (hd.trans (odd_det r ro).symm))
  apply recover l r pl pr
  simp only [value, h00, h11, h01, h10]
