import OMAReductions.R_can_bounded_continued_fraction_digits_realize_every_sufficie_p_0091_R1
import Mathlib

-- Reduction can-bounded-continued-fraction-digits-realize-every-sufficie-p-0091.R1.H1.R1
-- Credit: @Qwert-ly
-- Credit: @MonMothma1ABY
-- Credit: @cenyejinxi

namespace OMA.R_can_bounded_continued_fraction_digits_realize_every_sufficie_p_0091_R1_H1_R1

open OMA.S_can_bounded_continued_fraction_digits_realize_every_sufficie_p_0091 (M)

def H1 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    let m := Nat.log 2 t / 32
    let R := (2:ℕ)^m
    let w := t / (R*R)
    let S := t * (w+1) / (24 * R)
    ∃ W : Finset (List ℤ), 3*S ≤ W.card ∧
      ∀ l ∈ W,
        l.length % 2 = 1 ∧
        (∀ a ∈ l, 1 ≤ a ∧ a ≤ 1000) ∧
        (t : ℤ) ≤ Matrix.trace (M 1 * (l.map M).prod) ∧
        Matrix.trace (M 1 * (l.map M).prod) ≤ (t : ℤ) + w

def H2 : Prop :=
  ∀ l₁ l₂ : List ℤ,
    l₁.length % 2 = 1 → l₂.length % 2 = 1 →
    (∀ a ∈ l₁, 1 ≤ a ∧ a ≤ 1000) → (∀ a ∈ l₂, 1 ≤ a ∧ a ≤ 1000) →
    ((l₁.map M).prod 1 1, (l₁.map M).prod 0 1, (l₁.map M).prod 1 0) =
    ((l₂.map M).prod 1 1, (l₂.map M).prod 0 1, (l₂.map M).prod 1 0) →
    l₁ = l₂

section Helpers

private lemma M_00 (a : ℤ) : M a 0 0 = 0 := by simp [M]
private lemma M_01 (a : ℤ) : M a 0 1 = 1 := by simp [M]
private lemma M_10 (a : ℤ) : M a 1 0 = 1 := by simp [M]
private lemma M_11 (a : ℤ) : M a 1 1 = a := by simp [M]

private lemma det_M (a : ℤ) :
    M a 0 0 * M a 1 1 - M a 0 1 * M a 1 0 = -1 := by
  rw [M_00, M_01, M_10, M_11]
  ring

private lemma det_mul_mat (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    (A * B) 0 0 * (A * B) 1 1 - (A * B) 0 1 * (A * B) 1 0 =
      (A 0 0 * A 1 1 - A 0 1 * A 1 0) *
        (B 0 0 * B 1 1 - B 0 1 * B 1 0) := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma det_prod (l : List ℤ) :
    (l.map M).prod 0 0 * (l.map M).prod 1 1 -
      (l.map M).prod 0 1 * (l.map M).prod 1 0 = (-1 : ℤ) ^ l.length := by
  induction l with
  | nil =>
    simp
  | cons a s ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    rw [det_mul_mat, det_M, ih]
    ring

private lemma word_bounds_ne (l : List ℤ) :
    (∀ a ∈ l, 1 ≤ a) → l ≠ [] →
    let P := (l.map M).prod
    0 ≤ P 0 0 ∧ 1 ≤ P 0 1 ∧ 1 ≤ P 1 0 ∧ 1 ≤ P 1 1 ∧
      P 0 0 ≤ P 0 1 ∧ P 0 0 ≤ P 1 0 ∧ P 0 1 ≤ P 1 1 ∧ P 1 0 ≤ P 1 1 := by
  induction l with
  | nil => intro _ hne; exact absurd rfl hne
  | cons a s ih =>
    intro hl _
    have ha : 1 ≤ a := hl a (by simp)
    cases s with
    | nil =>
      dsimp only
      rw [show (List.map M [a]).prod = M a by simp]
      rw [M_00, M_01, M_10, M_11]
      refine ⟨by omega, by omega, by omega, ha, by omega, by omega, ha, ha⟩
    | cons b t =>
      have hst : ∀ d ∈ b :: t, 1 ≤ d := fun d hd => hl d (by simp [hd])
      obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := ih hst (by simp)
      let S := ((b :: t).map M).prod
      have e00 : (M a * S) 0 0 = S 1 0 := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        rw [M_00, M_01]
        ring
      have e01 : (M a * S) 0 1 = S 1 1 := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        rw [M_00, M_01]
        ring
      have e10 : (M a * S) 1 0 = S 0 0 + a * S 1 0 := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        rw [M_10, M_11]
        ring
      have e11 : (M a * S) 1 1 = S 0 1 + a * S 1 1 := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        rw [M_10, M_11]
        ring
      have hP : (List.map M (a :: b :: t)).prod = M a * S := by
        simp [S, List.map_cons, List.prod_cons]
      dsimp only
      rw [hP, e00, e01, e10, e11]
      have hS0 : 0 ≤ S 0 0 := h1
      have hS01 : 1 ≤ S 0 1 := h2
      have hS10 : 1 ≤ S 1 0 := h3
      have hS11 : 1 ≤ S 1 1 := h4
      have hS50 : S 0 0 ≤ S 0 1 := h5
      have hS80 : S 1 0 ≤ S 1 1 := h8
      have hm10 : S 1 0 ≤ a * S 1 0 := by
        calc S 1 0 = 1 * S 1 0 := (one_mul _).symm
          _ ≤ a * S 1 0 := mul_le_mul_of_nonneg_right ha (by omega)
      have hm11 : S 1 1 ≤ a * S 1 1 := by
        calc S 1 1 = 1 * S 1 1 := (one_mul _).symm
          _ ≤ a * S 1 1 := mul_le_mul_of_nonneg_right ha (by omega)
      refine ⟨by omega, hS11, ?_, ?_, hS80, ?_, ?_, ?_⟩
      · nlinarith [hS0, hS10, hm10]
      · nlinarith [hS01, hS11, hm11]
      · nlinarith [hS0, hS10, hm10]
      · nlinarith [hS01, hS11, hm11]
      · have hmul : a * S 1 0 ≤ a * S 1 1 :=
          mul_le_mul_of_nonneg_left hS80 (by omega : 0 ≤ a)
        linarith [hS50, hmul]

private lemma word_bounds (l : List ℤ) (hl : ∀ a ∈ l, 1 ≤ a) :
    let P := (l.map M).prod
    0 ≤ P 0 1 ∧ 0 ≤ P 1 0 ∧ 1 ≤ P 1 1 ∧ P 0 1 ≤ P 1 1 ∧ P 1 0 ≤ P 1 1 := by
  cases l with
  | nil =>
    dsimp only
    rw [show (List.map M []).prod = 1 by simp]
    simp
  | cons a s =>
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := word_bounds_ne (a :: s) hl (by simp)
    exact ⟨by linarith only [h2], by linarith only [h3], h4, h7, h8⟩
private def pref (l : List ℤ) (k : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  ((l.take k).map M).prod

private lemma pref_zero (l : List ℤ) : pref l 0 = 1 := by
  simp [pref]

private lemma pref_full (l : List ℤ) : pref l l.length = (l.map M).prod := by
  unfold pref
  rw [List.take_length]

private lemma pref_succ (l : List ℤ) {k : ℕ} (hk : k < l.length) :
    pref l (k + 1) = pref l k * M (l[k]) := by
  unfold pref
  have ht : l.take (k + 1) = l.take k ++ [l[k]] := (List.take_concat_get' l k hk).symm
  rw [ht, List.map_append, List.prod_append]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

private lemma prod_reverse_transpose (l : List ℤ) :
    ((l.reverse).map M).prod = ((l.map M).prod).transpose := by
  induction l with
  | nil =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply]
  | cons a s ih =>
    calc ((List.map M (a :: s).reverse)).prod
        = ((s.reverse ++ [a]).map M).prod := by rw [List.reverse_cons]
      _ = ((s.reverse.map M) ++ [M a]).prod := by
          rw [List.map_append, List.map_singleton]
      _ = (s.reverse.map M).prod * M a := by
          rw [List.prod_append]
          simp
      _ = ((s.map M).prod).transpose * M a := by rw [ih]
      _ = ((List.map M (a :: s)).prod).transpose := by
          rw [List.map_cons, List.prod_cons, Matrix.transpose_mul]
          have hM : (M a).transpose = M a := by
            ext i j
            fin_cases i <;> fin_cases j <;> simp [M]
          rw [hM]

private lemma trace_word (l : List ℤ) :
    Matrix.trace (M 1 * (l.map M).prod) =
      (l.map M).prod 1 1 + (l.map M).prod 0 1 + (l.map M).prod 1 0 := by
  rw [Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  rw [M_00, M_01, M_10, M_11]
  ring

private lemma word_x_strict (l : List ℤ) (hl : ∀ a ∈ l, 1 ≤ a)
    (hne : l ≠ []) (hnot1 : l ≠ [1]) :
    let P := (l.map M).prod
    P 0 1 < P 1 1 := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a s =>
    have ha : 1 ≤ a := hl a (by simp)
    cases s with
    | nil =>
      have ha2 : 2 ≤ a := by
        have : a ≠ 1 := by intro h; apply hnot1; rw [h]
        omega
      dsimp only
      rw [show (List.map M [a]).prod = M a by simp]
      rw [M_01, M_11]
      omega
    | cons b t =>
      have hst : ∀ d ∈ b :: t, 1 ≤ d := fun d hd => hl d (by simp [hd])
      obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := word_bounds_ne (b :: t) hst (by simp)
      let S := ((b :: t).map M).prod
      have e01 : (M a * S) 0 1 = S 1 1 := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        rw [M_00, M_01]
        ring
      have e11 : (M a * S) 1 1 = S 0 1 + a * S 1 1 := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        rw [M_10, M_11]
        ring
      have hP : (List.map M (a :: b :: t)).prod = M a * S := by
        simp [S, List.map_cons, List.prod_cons]
      dsimp only
      rw [hP, e01, e11]
      have hS01 : 1 ≤ S 0 1 := h2
      have hS11 : 1 ≤ S 1 1 := h4
      have hmul : S 1 1 ≤ a * S 1 1 := by
        calc S 1 1 = 1 * S 1 1 := (one_mul _).symm
          _ ≤ a * S 1 1 := mul_le_mul_of_nonneg_right ha (by omega)
      linarith [hS01, hS11, hmul]
private lemma det_mul_entry (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    A 1 1 * (A * B) 0 1 - A 0 1 * (A * B) 1 1 =
      (A 0 0 * A 1 1 - A 0 1 * A 1 0) * B 0 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma neg_one_pow_sq (k : ℕ) : ((-1:ℤ)^k) * ((-1:ℤ)^k) = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    calc ((-1:ℤ)^k * -1) * ((-1:ℤ)^k * -1)
        = (((-1:ℤ)^k) * ((-1:ℤ)^k)) * 1 := by ring
      _ = 1 := by rw [ih, one_mul]

private lemma sign_cases (A B qj qj1 u : ℤ)
    (hqj : 0 < qj) (hqj1 : 0 < qj1) (hu : 1 ≤ u) (hult : u < qj1)
    (hAqBq : A * qj + B * qj1 = u) :
    (B = 0 ∧ 1 ≤ A) ∨ (1 ≤ A ∧ B ≤ -1) ∨ (A ≤ -1 ∧ 1 ≤ B) := by
  rcases lt_trichotomy A 0 with hAn | hA0 | hAp
  · have hAle : A ≤ -1 := by omega
    rcases lt_trichotomy B 0 with hBn | hB0 | hBp
    · exfalso
      have h1 : A * qj ≤ -qj := by
        calc A * qj ≤ (-1) * qj := mul_le_mul_of_nonneg_right hAle hqj.le
          _ = -qj := by ring
      have h2 : B * qj1 ≤ -qj1 := by
        calc B * qj1 ≤ (-1) * qj1 :=
              mul_le_mul_of_nonneg_right (by omega : B ≤ -1) hqj1.le
          _ = -qj1 := by ring
      linarith only [hAqBq, hu, hqj, hqj1, h1, h2]
    · exfalso
      have h1 : A * qj ≤ -qj := by
        calc A * qj ≤ (-1) * qj := mul_le_mul_of_nonneg_right hAle hqj.le
          _ = -qj := by ring
      have h2 : B * qj1 = 0 := by rw [hB0]; ring
      linarith only [hAqBq, hu, hqj, h1, h2]
    · right; right
      exact ⟨hAle, by omega⟩
  · exfalso
    rcases lt_trichotomy B 0 with hBn | hB0 | hBp
    · have hBle : B ≤ -1 := by omega
      have h1 : B * qj1 ≤ -qj1 := by
        calc B * qj1 ≤ (-1) * qj1 := mul_le_mul_of_nonneg_right hBle hqj1.le
          _ = -qj1 := by ring
      have h2 : A * qj = 0 := by rw [hA0]; ring
      linarith only [hAqBq, hu, hqj1, h1, h2]
    · rw [hA0, hB0] at hAqBq
      simp at hAqBq
      linarith only [hAqBq, hu]
    · have hBge : 1 ≤ B := by omega
      have h1 : qj1 ≤ B * qj1 := by
        calc qj1 = 1 * qj1 := (one_mul _).symm
          _ ≤ B * qj1 := mul_le_mul_of_nonneg_right hBge hqj1.le
      have h2 : A * qj = 0 := by rw [hA0]; ring
      linarith only [hAqBq, hult, h1, h2]
  · have hAge : 1 ≤ A := by omega
    rcases lt_trichotomy B 0 with hBn | hB0 | hBp
    · right; left
      exact ⟨hAge, by omega⟩
    · left
      exact ⟨hB0, hAge⟩
    · exfalso
      have hBge : 1 ≤ B := by omega
      have h1 : qj ≤ A * qj := by
        calc qj = 1 * qj := (one_mul _).symm
          _ ≤ A * qj := mul_le_mul_of_nonneg_right hAge hqj.le
      have h2 : qj1 ≤ B * qj1 := by
        calc qj1 = 1 * qj1 := (one_mul _).symm
          _ ≤ B * qj1 := mul_le_mul_of_nonneg_right hBge hqj1.le
      linarith only [hAqBq, hult, hqj, h1, h2]

private lemma abs_bound_coeffs (A B E E1 : ℤ)
    (hEne : E ≠ 0) (hEE1 : E * E1 ≤ 0)
    (hcase : (B = 0 ∧ 1 ≤ A) ∨ (1 ≤ A ∧ B ≤ -1) ∨ (A ≤ -1 ∧ 1 ≤ B)) :
    |E| ≤ |A * E + B * E1| := by
  rcases hcase with ⟨hB0, hAge⟩ | ⟨hAge, hBle⟩ | ⟨hAle, hBge⟩
  · rw [hB0, zero_mul, add_zero, abs_mul]
    rw [abs_of_pos (by linarith only [hAge] : (0:ℤ) < A)]
    exact le_mul_of_one_le_left (abs_nonneg E) hAge
  · rcases lt_or_gt_of_ne hEne with hEneg | hEpos
    · have hE1nn : 0 ≤ E1 := by
        by_contra h
        have hlt : E1 < 0 := not_le.mp h
        have hpos : 0 < E * E1 := mul_pos_of_neg_of_neg hEneg hlt
        linarith only [hEE1, hpos]
      have h1 : A * E ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith only [hAge]) hEneg.le
      have h2 : B * E1 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith only [hBle]) hE1nn
      rw [abs_of_nonpos (add_nonpos h1 h2), abs_of_neg hEneg]
      have hAE : A * E ≤ E := by
        calc A * E ≤ 1 * E := mul_le_mul_of_nonpos_right hAge hEneg.le
          _ = E := one_mul E
      linarith only [h1, h2, hAE]
    · have hE1np : E1 ≤ 0 := by
        by_contra h
        have hlt : 0 < E1 := not_le.mp h
        have hpos : 0 < E * E1 := mul_pos hEpos hlt
        linarith only [hEE1, hpos]
      have h1 : 0 ≤ A * E := mul_nonneg (by linarith only [hAge]) hEpos.le
      have h2 : 0 ≤ B * E1 :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith only [hBle]) hE1np
      rw [abs_of_nonneg (add_nonneg h1 h2), abs_of_pos hEpos]
      have hAE : E ≤ A * E := by
        calc E = 1 * E := (one_mul E).symm
          _ ≤ A * E := mul_le_mul_of_nonneg_right hAge hEpos.le
      linarith only [h1, h2, hAE]
  · rcases lt_or_gt_of_ne hEne with hEneg | hEpos
    · have hE1nn : 0 ≤ E1 := by
        by_contra h
        have hlt : E1 < 0 := not_le.mp h
        have hpos : 0 < E * E1 := mul_pos_of_neg_of_neg hEneg hlt
        linarith only [hEE1, hpos]
      have h1 : 0 ≤ A * E :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith only [hAle]) hEneg.le
      have h2 : 0 ≤ B * E1 := mul_nonneg (by linarith only [hBge]) hE1nn
      rw [abs_of_nonneg (add_nonneg h1 h2), abs_of_neg hEneg]
      have hAE : -E ≤ A * E := by
        calc -E = (-1) * E := by ring
          _ ≤ A * E := mul_le_mul_of_nonpos_right hAle hEneg.le
      linarith only [h1, h2, hAE]
    · have hE1np : E1 ≤ 0 := by
        by_contra h
        have hlt : 0 < E1 := not_le.mp h
        have hpos : 0 < E * E1 := mul_pos hEpos hlt
        linarith only [hEE1, hpos]
      have h1 : A * E ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith only [hAle]) hEpos.le
      have h2 : B * E1 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith only [hBge]) hE1np
      rw [abs_of_nonpos (add_nonpos h1 h2), abs_of_pos hEpos]
      have hAE : A * E ≤ -E := by
        calc A * E ≤ (-1) * E := mul_le_mul_of_nonneg_right hAle hEpos.le
          _ = -E := by ring
      linarith only [h1, h2, hAE]

private lemma forward_avoid (l : List ℤ)
    (hl : ∀ a ∈ l, 1 ≤ a) (hbnd : ∀ a ∈ l, a ≤ 1000) (hne : l ≠ []) :
    let P := (l.map M).prod
    ∀ u p : ℤ, 1 ≤ u → 1024 * u * u < P 1 1 →
      P 1 1 ≤ 1024 * u * |u * (P 0 1) - p * (P 1 1)| := by
  intro P u p hu hlt
  let n := l.length
  let qq := fun k : ℕ => (pref l k) 1 1
  have hfull : pref l n = P := by
    dsimp [pref, n, P]
    rw [List.take_length]
  have hqn : qq n = P 1 1 := by
    dsimp [qq]
    rw [hfull]
  have hq0 : qq 0 = 1 := by
    dsimp [qq, pref]
    simp
  have hqpos : ∀ k, 1 ≤ qq k := by
    intro k
    have h := word_bounds (l.take k) (fun a ha => hl a (List.mem_of_mem_take ha))
    dsimp [qq, pref]
    exact h.2.2.1
  have hqstep : ∀ k, k < n → qq k ≤ qq (k + 1) ∧ qq (k + 1) ≤ 1001 * qq k := by
    intro k hk
    have hkn : k < l.length := by simpa [n] using hk
    have hsucc := pref_succ l hkn
    have hb := word_bounds (l.take k) (fun a ha => hl a (List.mem_of_mem_take ha))
    have ha1 : 1 ≤ l[k] := hl _ (List.getElem_mem hkn)
    have ha2 : l[k] ≤ 1000 := hbnd _ (List.getElem_mem hkn)
    have hcomp : qq (k + 1) = (pref l k) 1 0 + l[k] * qq k := by
      dsimp [qq]
      rw [hsucc]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      rw [M_01, M_11]
      ring
    have hqk : 1 ≤ qq k := hqpos k
    have h10 : 0 ≤ (pref l k) 1 0 := hb.2.1
    have hle' : (pref l k) 1 0 ≤ qq k := by
      dsimp [qq]
      exact hb.2.2.2.2
    constructor
    · rw [hcomp]
      have hmul : qq k ≤ l[k] * qq k := by
        calc qq k = 1 * qq k := (one_mul _).symm
          _ ≤ l[k] * qq k := mul_le_mul_of_nonneg_right ha1 (by linarith only [hqk])
      linarith only [h10, hmul]
    · rw [hcomp]
      have hmul : l[k] * qq k ≤ 1000 * qq k :=
        mul_le_mul_of_nonneg_right ha2 (by linarith only [hqk])
      linarith only [hqk, h10, hle', hmul]
  have huP : u < P 1 1 := by
    have hquad : u ≤ 1024 * u * u := by
      have hpos : 0 ≤ u * (1024 * u - 1) :=
        mul_nonneg (by linarith only [hu]) (by linarith only [hu])
      nlinarith [hpos, hu]
    linarith only [hlt, hquad]
  have hex : ∃ k, u < qq k := ⟨n, by rw [hqn]; exact huP⟩
  let k0 := Nat.find hex
  have hk0_spec : u < qq k0 := Nat.find_spec hex
  have hk0_le_n : k0 ≤ n := Nat.find_min' hex (by rw [hqn]; exact huP)
  have hk0_pos : 0 < k0 := by
    rcases Nat.eq_zero_or_pos k0 with h | h
    · exfalso
      rw [h, hq0] at hk0_spec
      omega
    · exact h
  let j := k0 - 1
  have hj1 : j + 1 = k0 := by dsimp [j]; omega
  have hj_lt_n : j < n := by omega
  have hjn : j < l.length := by simpa [n] using hj_lt_n
  have hqj_le : qq j ≤ u := by
    by_contra h
    have hlt' : u < qq j := by omega
    have := Nat.find_min' hex hlt'
    omega
  have hu_lt_qj1 : u < qq (j + 1) := by
    rw [hj1]
    exact hk0_spec
  have hstepj := hqstep j hj_lt_n
  let a := l[j]
  have ha1 : 1 ≤ a := hl a (List.getElem_mem hjn)
  have ha2 : a ≤ 1000 := hbnd a (List.getElem_mem hjn)
  let Q := pref l j
  let Q1 := pref l (j + 1)
  let R := ((l.drop j).map M).prod
  let R' := ((l.drop (j + 1)).map M).prod
  have hQ1 : Q1 = Q * M a := pref_succ l hjn
  have hPQR : Q * R = P := by
    dsimp [Q, R, P, pref]
    rw [← List.prod_append, ← List.map_append, List.take_append_drop]
  have hdrop : l.drop j = a :: l.drop (j + 1) := by
    dsimp [a]
    exact List.drop_eq_getElem_cons hjn
  have hR : R = M a * R' := by
    dsimp [R, R']
    rw [hdrop]
    simp [List.map_cons, List.prod_cons]
  have hPQR1 : Q1 * R' = P := by
    dsimp [Q1, R', P, pref]
    rw [← List.prod_append, ← List.map_append, List.take_append_drop]
  have hdetQ : Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0 = (-1:ℤ)^j := by
    have h := det_prod (l.take j)
    have hlen : (l.take j).length = j := by
      rw [List.length_take, min_eq_left (le_of_lt hjn)]
    dsimp [Q, pref]
    rw [hlen] at h
    exact h
  have hdetQ1 : Q1 0 0 * Q1 1 1 - Q1 0 1 * Q1 1 0 = (-1:ℤ)^(j+1) := by
    have h := det_prod (l.take (j+1))
    have hlen : (l.take (j+1)).length = j + 1 := by
      rw [List.length_take, min_eq_left (by omega : j + 1 ≤ l.length)]
    dsimp [Q1, pref]
    rw [hlen] at h
    exact h
  let pj := Q 0 1
  let qj := Q 1 1
  let pj1 := Q1 0 1
  let qj1 := Q1 1 1
  have hQ1_00 : Q1 0 0 = pj := by
    rw [hQ1]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    rw [M_00, M_10]
    ring
  have hQ1_10 : Q1 1 0 = qj := by
    rw [hQ1]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    rw [M_00, M_10]
    ring
  have hdetconv : pj * qj1 - pj1 * qj = (-1:ℤ)^(j+1) := by
    have h := hdetQ1
    rw [hQ1_00, hQ1_10] at h
    exact h
  have hqj_pos : 0 < qj := by
    dsimp [qj, Q]
    have h := hqpos j
    dsimp [qq] at h
    exact lt_of_lt_of_le (by norm_num) h
  have hqj1_pos : 0 < qj1 := by
    dsimp [qj1, Q1]
    have h := hqpos (j+1)
    dsimp [qq] at h
    exact lt_of_lt_of_le (by norm_num) h
  have hqj_le_u : qj ≤ u := by
    dsimp [qj, Q]
    have h := hqj_le
    dsimp [qq] at h
    exact h
  have hu_lt_qj1' : u < qj1 := by
    dsimp [qj1, Q1]
    have h := hu_lt_qj1
    dsimp [qq] at h
    exact h
  let E := qj * P 0 1 - pj * P 1 1
  let E1 := qj1 * P 0 1 - pj1 * P 1 1
  have hE : E = (-1:ℤ)^j * R 0 1 := by
    dsimp [E, pj, qj]
    rw [← hPQR, det_mul_entry, hdetQ]
  have hE1 : E1 = (-1:ℤ)^(j+1) * R' 0 1 := by
    dsimp [E1, pj1, qj1]
    rw [← hPQR1, det_mul_entry, hdetQ1]
  have hR01 : R 0 1 = R' 1 1 := by
    rw [hR]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    rw [M_00, M_01]
    ring
  obtain ⟨hR01nn, hR10nn, hR11ge, hR01le, hR10le⟩ :=
    word_bounds (l.drop (j + 1)) (fun d hd => hl d (List.mem_of_mem_drop hd))
  have hR'11_pos : 0 < R' 1 1 := by
    dsimp [R']
    exact lt_of_lt_of_le (by norm_num) hR11ge
  have hEabs : |E| = R' 1 1 := by
    rw [hE, hR01, abs_mul]
    have h1 : |(-1:ℤ)^j| = 1 := by
      rw [abs_pow]
      norm_num
    rw [h1, one_mul, abs_of_pos hR'11_pos]
  have hE1abs : |E1| = R' 0 1 := by
    rw [hE1, abs_mul]
    have h1 : |(-1:ℤ)^(j+1)| = 1 := by
      rw [abs_pow]
      norm_num
    rw [h1, one_mul, abs_of_nonneg hR01nn]
  have hE1_le : |E1| ≤ |E| := by
    rw [hE1abs, hEabs]
    exact hR01le
  have hEE1 : E * E1 ≤ 0 := by
    rw [hE, hE1, hR01]
    have hpow : ((-1:ℤ)^j) * ((-1:ℤ)^(j+1)) = -1 := by
      rw [pow_succ, ← mul_assoc, neg_one_pow_sq j]
      norm_num
    calc ((-1:ℤ)^j * R' 1 1) * ((-1:ℤ)^(j+1) * R' 0 1)
        = (((-1:ℤ)^j) * ((-1:ℤ)^(j+1))) * (R' 1 1 * R' 0 1) := by ring
      _ = -1 * (R' 1 1 * R' 0 1) := by rw [hpow]
      _ ≤ 0 := by
          have hnn : 0 ≤ R' 1 1 * R' 0 1 := mul_nonneg hR'11_pos.le hR01nn
          linarith only [hnn]
  have hEne : E ≠ 0 := by
    intro h
    have h0 : |E| = 0 := by simp [h]
    rw [hEabs] at h0
    omega
  have hdetrel : |qj1 * E - qj * E1| = P 1 1 := by
    have hbpos : 0 < P 1 1 := by
      obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := word_bounds_ne l hl hne
      exact lt_of_lt_of_le (by norm_num) h4
    have hq : qj1 * E - qj * E1 = -(P 1 1) * (pj * qj1 - pj1 * qj) := by
      dsimp [E, E1]
      ring
    rw [hq, abs_mul, hdetconv]
    have h1 : |(-1:ℤ)^(j+1)| = 1 := by
      rw [abs_pow]
      norm_num
    rw [h1, mul_one, abs_neg, abs_of_pos hbpos]
  have hb_le : P 1 1 ≤ (qj + qj1) * |E| := by
    rw [← hdetrel]
    calc |qj1 * E - qj * E1|
        = |qj1 * E + -(qj * E1)| := by rw [sub_eq_add_neg]
      _ ≤ |qj1 * E| + |-(qj * E1)| := abs_add_le _ _
      _ = qj1 * |E| + qj * |E1| := by
          simp [abs_mul, abs_neg, abs_of_pos hqj1_pos, abs_of_pos hqj_pos]
      _ ≤ qj1 * |E| + qj * |E| := by
          have h := mul_le_mul_of_nonneg_left hE1_le hqj_pos.le
          linarith only [h]
      _ = (qj + qj1) * |E| := by ring
  let d := pj * qj1 - pj1 * qj
  have hd_unit : d * d = 1 := by
    dsimp [d]
    rw [hdetconv]
    exact neg_one_pow_sq (j+1)
  let A := d * (p * qj1 - u * pj1)
  let B := d * (pj * u - qj * p)
  have hAqBq : A * qj + B * qj1 = u := by
    have hcalc : A * qj + B * qj1 = d * d * u := by
      dsimp [A, B, d]
      ring
    rw [hcalc, hd_unit, one_mul]
  have hApBp : A * pj + B * pj1 = p := by
    have hcalc : A * pj + B * pj1 = d * d * p := by
      dsimp [A, B, d]
      ring
    rw [hcalc, hd_unit, one_mul]
  have hcases := sign_cases A B qj qj1 u hqj_pos hqj1_pos hu hu_lt_qj1' hAqBq
  have hE_bound : |E| ≤ |u * P 0 1 - p * P 1 1| := by
    have huE : u * P 0 1 - p * P 1 1 = A * E + B * E1 := by
      dsimp [E, E1]
      rw [← hAqBq, ← hApBp]
      ring
    rw [huE]
    exact abs_bound_coeffs A B E E1 hEne hEE1 hcases
  have hqj1_le : qj1 ≤ 1001 * qj := by
    have h := hstepj.2
    dsimp [qq] at h
    exact h
  have hsum_le : qj + qj1 ≤ 1024 * u := by
    have h1 : qj1 ≤ 1001 * u :=
      hqj1_le.trans (mul_le_mul_of_nonneg_left hqj_le_u (by norm_num))
    have h2 : qj + qj1 ≤ u + 1001 * u := add_le_add hqj_le_u h1
    have h3 : u + 1001 * u = 1002 * u := by ring
    have h4 : 1002 * u ≤ 1024 * u := by linarith only [hu]
    linarith only [h2, h3, h4]
  calc P 1 1 ≤ (qj + qj1) * |E| := hb_le
    _ ≤ (1024 * u) * |E| :=
        mul_le_mul_of_nonneg_right hsum_le (abs_nonneg E)
    _ ≤ (1024 * u) * |u * P 0 1 - p * P 1 1| :=
        mul_le_mul_of_nonneg_left hE_bound (by linarith only [hu])
private lemma avoidance (l : List ℤ) (hl : ∀ a ∈ l, 1 ≤ a) (hbnd : ∀ a ∈ l, a ≤ 1000)
    (hodd : l.length % 2 = 1) :
    let P := (l.map M).prod
    ∀ u p : ℤ, 1 ≤ u → 1024 * u * u < P 1 1 →
      P 1 1 ≤ 1024 * u * |u * (P 0 1) - p * (P 1 1)| ∧
      P 1 1 ≤ 1024 * u * |u * (P 1 0) - p * (P 1 1)| := by
  intro P u p hu hlt
  have hne : l ≠ [] := by
    intro h
    rw [h] at hodd
    simp at hodd
  constructor
  · exact forward_avoid l hl hbnd hne u p hu hlt
  · have hlrev : ∀ a ∈ l.reverse, 1 ≤ a := by
      intro a ha
      exact hl a (by simpa using ha)
    have hbrev : ∀ a ∈ l.reverse, a ≤ 1000 := by
      intro a ha
      exact hbnd a (by simpa using ha)
    have hnerev : l.reverse ≠ [] := by simp [hne]
    have h := forward_avoid l.reverse hlrev hbrev hnerev u p hu ?_
    · have ht := prod_reverse_transpose l
      rw [ht] at h
      simpa [Matrix.transpose_apply] using h
    · rw [prod_reverse_transpose l]
      simpa [Matrix.transpose_apply] using hlt

private lemma triple_bounds (l : List ℤ) (hl : ∀ a ∈ l, 1 ≤ a)
    (hodd : l.length % 2 = 1) (htr : 4 ≤ Matrix.trace (M 1 * (l.map M).prod)) :
    let P := (l.map M).prod
    0 < P 0 1 ∧ P 0 1 < P 1 1 ∧ 0 < P 1 0 ∧ P 1 0 < P 1 1 ∧
      P 1 1 ∣ P 0 1 * P 1 0 - 1 := by
  dsimp only
  have hne : l ≠ [] := by
    intro h
    rw [h] at hodd
    simp at hodd
  have hnot1 : l ≠ [1] := by
    intro h
    rw [h] at htr
    have h3 : Matrix.trace (M 1 * ([1].map M).prod) = 3 := by
      norm_num [Matrix.trace_fin_two, M, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h3] at htr
    omega
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := word_bounds_ne l hl hne
  refine ⟨lt_of_lt_of_le (by norm_num : (0:ℤ) < 1) h2, ?_,
    lt_of_lt_of_le (by norm_num : (0:ℤ) < 1) h3, ?_, ?_⟩
  · have hx := word_x_strict l hl hne hnot1
    dsimp only at hx
    exact hx
  · have hlrev : ∀ a ∈ l.reverse, 1 ≤ a := by
      intro a ha
      exact hl a (by simpa using ha)
    have hnerev : l.reverse ≠ [] := by simp [hne]
    have hnotrev : l.reverse ≠ [1] := by
      intro h
      apply hnot1
      have := congrArg List.reverse h
      simpa using this
    have hstrict := word_x_strict l.reverse hlrev hnerev hnotrev
    dsimp only at hstrict
    have ht := prod_reverse_transpose l
    rw [ht] at hstrict
    simpa [Matrix.transpose_apply] using hstrict
  · have hdet := det_prod l
    have hpow : (-1:ℤ)^l.length = -1 := by
      have hlen : l.length = 2 * (l.length / 2) + 1 := by omega
      rw [hlen, pow_add]
      have h2 : 2 * (l.length / 2) = (l.length / 2) * 2 := by omega
      rw [h2, pow_mul]
      rw [sq, neg_one_pow_sq]
      norm_num
    rw [hpow] at hdet
    refine ⟨(l.map M).prod 0 0, ?_⟩
    nlinarith [hdet]

end Helpers

theorem main : H1 → H2 →
    OMA.R_can_bounded_continued_fraction_digits_realize_every_sufficie_p_0091_R1.H1 := by
  rintro ⟨T1, hT1⟩ hinj
  refine ⟨max T1 4, ?_⟩
  intro t ht
  have ht1 : T1 ≤ t := le_trans (le_max_left _ _) ht
  have ht4 : 4 ≤ t := le_trans (le_max_right _ _) ht
  obtain ⟨W, hWcard, hW⟩ := hT1 t ht1
  let m := Nat.log 2 t / 32
  let R := (2:ℕ)^m
  let w := t / (R*R)
  let S := t * (w+1) / (24 * R)
  let f := fun l : List ℤ =>
    ((l.map M).prod 1 1, (l.map M).prod 0 1, (l.map M).prod 1 0)
  let Pset := W.image f
  have hinjOn : Set.InjOn f (W : Set (List ℤ)) := by
    intro l1 hl1 l2 hl2 hf
    have h1 := hW l1 hl1
    have h2 := hW l2 hl2
    exact hinj l1 l2 h1.1 h2.1 h1.2.1 h2.2.1 hf
  have hcard : Pset.card = W.card := Finset.card_image_of_injOn hinjOn
  refine ⟨Pset, ?_, ?_⟩
  · rw [hcard]
    exact hWcard
  · intro bxy hmem
    obtain ⟨l, hlW, rfl⟩ := Finset.mem_image.mp hmem
    obtain ⟨hodd, hdig, htrlo, htrhi⟩ := hW l hlW
    have hl : ∀ a ∈ l, 1 ≤ a := fun a ha => (hdig a ha).1
    have hlb : ∀ a ∈ l, a ≤ 1000 := fun a ha => (hdig a ha).2
    let Pl := (l.map M).prod
    have htr : 4 ≤ Matrix.trace (M 1 * Pl) := by
      have h4 : (4:ℤ) ≤ (t:ℤ) := by exact_mod_cast ht4
      exact h4.trans htrlo
    have htb := triple_bounds l hl hodd htr
    have hteq : Matrix.trace (M 1 * Pl) = Pl 1 1 + Pl 0 1 + Pl 1 0 := by
      dsimp [Pl]
      exact trace_word l
    have ht_lo : (t:ℤ) ≤ Pl 1 1 + Pl 0 1 + Pl 1 0 := by
      rw [← hteq]
      exact htrlo
    have ht_hi : Pl 1 1 + Pl 0 1 + Pl 1 0 ≤ (t:ℤ) + w := by
      rw [← hteq]
      exact htrhi
    dsimp only [f, Pl]
    refine ⟨htb.1, htb.2.1, htb.2.2.1, htb.2.2.2.1, htb.2.2.2.2, ht_lo, ht_hi, ?_⟩
    intro u p hu hlt
    exact avoidance l hl hlb hodd u p hu hlt

end OMA.R_can_bounded_continued_fraction_digits_realize_every_sufficie_p_0091_R1_H1_R1
