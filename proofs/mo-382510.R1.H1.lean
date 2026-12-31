import OMAReductions.R_mo_382510_R1

-- Step mo-382510.R1.H1: hypothesis H1 of reduction mo-382510.R1
-- Credit: @MatEE404
-- H1 := the differential squares to zero, and the nonalternating sector P is contracted:
-- D * S + S * D = P and D * P = D for some S.
-- Proof: R i b moves the degree of letter i to b, with the sign (-1)^(prefix degree).
-- Two such moves anticommute (distinct positions, or equal direction); at one position
-- raising and lowering sum to the identity on words with an equal-color adjacency there.
-- D is the sum of the raising moves; S lowers at a chosen adjacency depending on colors only.

namespace OMA_mo382510_H1

open OMA.S_mo_382510 (Word degree firstColor prefixDegree differential)
open scoped Classical

variable {n : ℕ}

def st (u : Word n) (k : Fin n) (b : Bool) : Word n := Function.update u k ((u k).1, b)

def E (u : Word n) (i : Fin n) : Prop :=
  ∃ hi : i.val + 1 < n, (firstColor (u i) ↔ firstColor (u ⟨i.val + 1, hi⟩))

def sg (u : Word n) (i : Fin n) : ℚ := (-1) ^ prefixDegree u i

noncomputable def R (i : Fin n) (b : Bool) : Matrix (Word n) (Word n) ℚ :=
  Matrix.of fun v u => if E u i ∧ (u i).2 = (!b) ∧ v = st u i b then sg u i else 0

lemma E_st (u : Word n) (k : Fin n) (b : Bool) : E (st u k b) = E u := by
  have h : ∀ m, (st u k b m).1 = (u m).1 := fun m => by
    by_cases h : m = k <;> simp [st, h]
  funext i
  simp only [E, firstColor, h]

lemma st_snd (u : Word n) (k : Fin n) (b) : (st u k b k).2 = b := by simp [st]

lemma st_st (u : Word n) (k : Fin n) (b c : Bool) (h : (u k).2 = c) : st (st u k b) k c = u := by
  simp [st, ← h]

lemma sg_st (u : Word n) (k i : Fin n) (b : Bool) (h : (u k).2 = !b) :
    sg (st u k b) i = if k < i then -sg u i else sg u i := by
  have e : prefixDegree (st u k b) i + (if k < i then degree (u k) else 0) =
      prefixDegree u i + (if k < i then degree ((u k).1, b) else 0) := by
    unfold prefixDegree st
    rw [Finset.sum_congr rfl fun j _ => Function.apply_update
        (fun j l => if j < i then degree l else 0) u k _ j,
      Finset.sum_update_of_mem (Finset.mem_univ k), Finset.sum_eq_add_sum_sdiff_singleton_of_mem
        (Finset.mem_univ k) fun j => if j < i then degree (u j) else 0]
    ring
  unfold sg
  split_ifs at e ⊢
  · have := congrArg ((-1 : ℚ) ^ ·) e
    cases b <;> simp [pow_add, degree, h] at this <;> linarith
  · exact congrArg _ e

lemma R_mul (i j : Fin n) (a b : Bool) (w u : Word n) :
    (R i a * R j b) w u = R i a w (st u j b) * R j b (st u j b) u :=
  Finset.sum_eq_single _ (fun v _ hv => by simp [R, hv]) (by simp)

lemma anti {i j : Fin n} {a b : Bool} (h : i ≠ j ∨ a = b) :
    R i a * R j b + R j b * R i a = 0 := by
  ext w u
  rw [Matrix.add_apply, R_mul, R_mul]
  by_cases hij : i = j
  · subst hij
    obtain rfl := h.resolve_left (· rfl)
    simp [R, st_snd]
  · have hc : st (st u j b) i a = st (st u i a) j b := by
      unfold st
      rw [Function.update_of_ne hij, Function.update_of_ne (Ne.symm hij),
        Function.update_comm (Ne.symm hij)]
    have h1 : st u j b i = u i := Function.update_of_ne hij _ _
    have h2 : st u i a j = u j := Function.update_of_ne (Ne.symm hij) _ _
    simp only [R, Matrix.of_apply, E_st, h1, h2, hc, and_true, ite_zero_mul_ite_zero]
    split_ifs with p q q
    · rw [sg_st u j i b p.2.2, sg_st u i j a q.2.2]
      rcases lt_or_gt_of_ne hij with h | h <;> simp [h, h.not_gt, mul_comm]
    · exact absurd ⟨⟨p.2.1, p.2.2, p.1.2.2⟩, p.1.1, p.1.2.1⟩ q
    · exact absurd ⟨⟨q.2.1, q.2.2, q.1.2.2⟩, q.1.1, q.1.2.1⟩ p
    · exact add_zero 0

lemma D_eq : differential n = ∑ i : Fin n, R i true := by
  ext v u
  simp only [differential, Matrix.sum_apply, R, E, sg, st, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp_all

noncomputable def S (n : ℕ) : Matrix (Word n) (Word n) ℚ :=
  Matrix.of fun v u => if h : ∃ i, E u i then R h.choose false v u else 0

lemma DSSD : differential n * S n + S n * differential n =
    Matrix.diagonal fun u => if ∃ i, E u i then 1 else 0 := by
  ext w u
  rw [Matrix.diagonal_apply]
  by_cases h : ∃ i, E u i
  · have hA : (differential n * S n) w u = (differential n * R h.choose false) w u := by
      simp only [Matrix.mul_apply, S, Matrix.of_apply, dif_pos h]
    have hB : (S n * differential n) w u = (R h.choose false * differential n) w u := by
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [D_eq, Matrix.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hv : v = st u j true
      · simp only [hv, S, Matrix.of_apply, E_st, dif_pos h]
      · simp [R, hv]
    have hP : (R h.choose true * R h.choose false + R h.choose false * R h.choose true) w u =
        if w = u then 1 else 0 := by
      have hE := h.choose_spec
      rw [Matrix.add_apply, R_mul, R_mul]
      cases hb : (u h.choose).2 <;>
        simp [R, E_st, st_snd, st_st, sg_st, hb, hE] <;>
        simp [sg, ← mul_pow]
    rw [Matrix.add_apply, hA, hB, ← Matrix.add_apply, D_eq, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.sum_eq_single h.choose (fun j _ hj => anti (Or.inl hj))
        (by simp), hP]
    simp +contextual [h]
  · have h0 : ∀ i v, R i true v u = 0 := fun i v => by simp [R, not_exists.1 h i]
    simp +contextual [D_eq, Matrix.mul_apply, Matrix.sum_apply, S, h, h0]

end OMA_mo382510_H1

open OMA_mo382510_H1 in
theorem OMA.solution : OMA.R_mo_382510_R1.H1 := by
  intro n bad P
  classical
  refine ⟨?_, S n, DSSD.trans (congrArg _ (funext fun _ => if_congr Iff.rfl rfl rfl)), ?_⟩
  · have h : ∑ i : Fin n, ∑ j : Fin n, (R i true * R j true + R j true * R i true) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => anti (Or.inr rfl)
    simp only [Finset.sum_add_distrib] at h
    nth_rw 2 [Finset.sum_comm] at h
    rw [D_eq, Finset.sum_mul_sum]
    ext w u
    exact add_self_eq_zero.1 (congrFun₂ h w u)
  · ext v u
    rw [D_eq, Matrix.mul_diagonal]
    split_ifs with h
    · exact mul_one _
    · have h' : ∀ i, ¬ E u i := not_exists.1 h
      simp [Matrix.sum_apply, R, h']
