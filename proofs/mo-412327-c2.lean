import OMAStatements.S_mo_412327_c2
import Mathlib

namespace MK412
open Matrix OMA.S_mo_412327_c2
open scoped ComplexOrder

variable {n : ℕ}

theorem proj_psd {H : M n} (hH : Hᴴ = H) (hHH : H * H = H) : H.PosSemidef := by
  simpa only [hH, hHH] using posSemidef_conjTranspose_mul_self H

theorem proj_trace_nonneg {H S : M n} (hH : Hᴴ = H) (hHH : H * H = H) (hS : S.PosSemidef) :
    0 ≤ (H * S).trace := by
  have := (hS.conjTranspose_mul_mul_same H).trace_nonneg
  rwa [hH, trace_mul_cycle, hHH] at this

theorem proj_trace_pos {H : M n} (hH0 : H ≠ 0) (hH : Hᴴ = H) (hHH : H * H = H) : 0 < H.trace :=
  have h := proj_psd hH hHH
  h.trace_nonneg.lt_of_ne' (mt h.trace_eq_zero_iff.mp hH0)

theorem sandwiched {m k : ℕ} {P : Fin m → M n} {Q : Fin k → M n} (hP : spectral P)
    (hQ : spectral Q) {S : M n} {i : Fin m} (hS : state S) (hi : prob (P i) S ≠ 0) :
    (∀ j, 0 ≤ condProb (P i) (Q j) S ∧ condProb (P i) (Q j) S ≤ 1) ∧
      ∑ j, condProb (P i) (Q j) S = 1 := by
  have hnn : ∀ j, 0 ≤ (P i * Q j * P i * S).trace := fun j => by
    have := proj_trace_nonneg (hQ.1 j).2.1 (hQ.1 j).2.2 (hS.1.conjTranspose_mul_mul_same (P i))
    rw [(hP.1 i).2.1, ← mul_assoc, trace_mul_comm] at this
    simpa only [mul_assoc] using this
  have hsum : ∑ j, (P i * Q j * P i * S).trace = prob (P i) S := by
    simp [prob, ← trace_sum, ← Finset.sum_mul, ← Finset.mul_sum, hQ.2.2, (hP.1 i).2.2]
  refine ⟨fun j => ?_, by simp [condProb, ← Finset.sum_div, hsum, hi]⟩
  have h := (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ j)).trans_eq hsum
  exact ⟨div_nonneg (hnn j) ((hnn j).trans h), div_le_one_of_le₀ h ((hnn j).trans h)⟩

/-- Commuting families: the data determine the `Y` marginal and the reverse conditionals. -/
theorem commuting {m k : ℕ} {P : Fin m → M n} {Q : Fin k → M n} (hP : spectral P)
    (hQ : spectral Q) (hc : ∀ i j, P i * Q j = Q j * P i) {S T : M n}
    (hT : admissible P T) (hST : agrees P Q S T) :
    (∀ j, prob (Q j) S = prob (Q j) T) ∧
      ∀ i j, condProb (Q j) (P i) S = condProb (Q j) (P i) T := by
  have hJ : ∀ i j, (P i * Q j * S).trace = (P i * Q j * T).trace := fun i j => by
    have hPQP : P i * Q j * P i = P i * Q j := by
      rw [mul_assoc, ← hc, ← mul_assoc, (hP.1 i).2.2]
    have h := hST.2 i j
    simp only [condProb, hPQP, hST.1] at h
    exact (div_left_inj' (hT.2 i)).mp h
  have hY : ∀ j, prob (Q j) S = prob (Q j) T := fun j => by
    have e : ∀ U : M n, prob (Q j) U = ∑ i, (P i * Q j * U).trace := fun U => by
      simp [prob, ← trace_sum, ← Finset.sum_mul, hP.2.2]
    simp only [e, hJ]
  refine ⟨hY, fun i j => ?_⟩
  have hQPQ : Q j * P i * Q j = P i * Q j := by
    rw [← hc, mul_assoc, (hQ.1 j).2.2]
  simp only [condProb, hQPQ, hJ, hY]

/-- A noncommuting pair gives two states with the same data and different `Y` marginal. -/
theorem noncommuting {m k : ℕ} {P : Fin m → M n} {Q : Fin k → M n} (hP : spectral P)
    (hQ : spectral Q) {r : Fin m} {s : Fin k} (hrs : P r * Q s ≠ Q s * P r) :
    ∃ S T : M n, admissible P S ∧ admissible P T ∧ admissible Q S ∧ admissible Q T ∧
      agrees P Q S T ∧ prob (Q s) S ≠ prob (Q s) T := by
  obtain ⟨hB0, hB, hBB⟩ := hQ.1 s
  set B := Q s
  set W : M n := P r + P r - 1
  have hWW : W * W = 1 := by
    simp [W, add_mul, mul_add, sub_mul, mul_sub, (hP.1 r).2.2]
  have hWh : Wᴴ = W := by simp [W, (hP.1 r).2.1]
  let C := W * B * W
  have hC : Cᴴ = C := by simp [C, hWh, hB, mul_assoc]
  have hCC : C * C = C := by
    simp only [C, mul_assoc]
    rw [← mul_assoc W W, hWW, one_mul, ← mul_assoc B B, hBB]
  have htrC : C.trace = B.trace := (trace_mul_cycle W B W).trans (by rw [hWW, one_mul])
  have htr : 0 < n + B.trace :=
    add_pos_of_nonneg_of_pos n.cast_nonneg (proj_trace_pos hB0 hB hBB)
  let c : ℂ := (n + B.trace)⁻¹
  have hc : 0 < c := inv_pos.mpr htr
  have e : ∀ H X : M n, prob H (c • (1 + X)) = c * (H.trace + (H * X).trace) := fun H X => by
    simp [prob, mul_add]
  have key : ∀ X : M n, Xᴴ = X → X * X = X → X.trace = B.trace →
      ∀ {l} (F : Fin l → M n), spectral F → admissible F (c • (1 + X)) := by
    intro X hX hXX htX l F hF
    have hXp := proj_psd hX hXX
    refine ⟨⟨(PosSemidef.one.add hXp).smul hc.le, by simp [c, htX, ← mul_add, htr.ne']⟩, fun i => ?_⟩
    obtain ⟨h0, h1, h2⟩ := hF.1 i
    rw [e]
    exact (mul_pos hc (add_pos_of_pos_of_nonneg (proj_trace_pos h0 h1 h2)
      (proj_trace_nonneg h1 h2 hXp))).ne'
  let S := c • (1 + B)
  let T := c • (1 + C)
  have hTW : T = W * S * W := by simp [S, T, C, mul_add, add_mul, hWW]
  have hconj : ∀ i X, (P i * X * P i * T).trace = (P i * X * P i * S).trace := fun i X => by
    have h : W * P i = P i ∧ P i * W = P i ∨ W * P i = -P i ∧ P i * W = -P i := by
      by_cases h : i = r
      · subst h; simp [W, add_mul, mul_add, sub_mul, mul_sub, (hP.1 i).2.2]
      · simp [W, add_mul, mul_add, sub_mul, mul_sub, hP.2.1 _ _ h, hP.2.1 _ _ (Ne.symm h)]
    have hD : W * (P i * X * P i) * W = P i * X * P i := by
      rw [show W * (P i * X * P i) * W = W * P i * X * (P i * W) by simp only [mul_assoc]]
      rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]
    conv_rhs => rw [← hD]
    rw [hTW, ← mul_assoc, trace_mul_comm]
    simp only [mul_assoc]
  have hp : ∀ i, prob (P i) S = prob (P i) T := fun i => by
    simpa [prob, (hP.1 i).2.2] using (hconj i 1).symm
  have hS := @key B hB hBB rfl
  have hT := @key C hC hCC htrC
  refine ⟨S, T, hS P hP, hT P hP, hS Q hQ, hT Q hQ,
    ⟨hp, fun i j => by simp only [condProb, hp, hconj]⟩, fun heq => hrs ?_⟩
  simp only [S, T, e, hBB] at heq
  have h3 : B.trace = (B * C).trace := add_left_cancel (mul_left_cancel₀ hc.ne' heq)
  have h4 : B = C := by
    refine sub_eq_zero.mp (trace_conjTranspose_mul_self_eq_zero_iff.mp ?_)
    simp [hB, hC, mul_sub, sub_mul, hBB, hCC, trace_mul_comm C B, htrC, ← h3]
  have h6 : W * B = B * W := by
    nth_rw 1 [h4]
    simp [C, ← mul_assoc, hWW]
  refine smul_right_injective (M n) (two_ne_zero' ℂ) ?_
  simpa [W, two_smul, add_mul, mul_add, sub_mul, mul_sub] using h6

theorem pair {A : M 2} (ht : A.trace = 1) (hh : Aᴴ = A) (hAA : A * A = A) :
    spectral ![A, 1 - A] := by
  have h0 : A ≠ 0 := fun h => by simp [h] at ht
  have h1 : 1 - A ≠ 0 := fun h => by simp [← sub_eq_zero.mp h] at ht
  exact ⟨Fin.forall_fin_two.2 ⟨⟨h0, hh, hAA⟩, h1, by simp [hh], by simp [mul_sub, sub_mul, hAA]⟩,
    by simp [Fin.forall_fin_two, mul_sub, sub_mul, hAA], by simp [Fin.sum_univ_two]⟩

theorem final_thm : type_of% @main := by
  refine ⟨fun n m k P Q hP hQ => ?_, ?_⟩
  · have hiff : determines P Q ↔ ∀ i j, P i * Q j = Q j * P i := by
      refine ⟨fun hdet i j => ?_, fun hc S T _ hT hag => (commuting hP hQ hc hT hag).1⟩
      by_contra h
      obtain ⟨S, T, hS, hT, _, _, hag, hne⟩ := noncommuting hP hQ h
      exact hne (hdet S T hS hT hag j)
    exact ⟨hiff, fun hdet S T _ hT hag i j _ => (commuting hP hQ (hiff.mp hdet) hT hag).2 i j,
      fun S hS => ⟨fun i => proj_trace_nonneg (hP.1 i).2.1 (hP.1 i).2.2 hS.1, by
        simp [prob, ← trace_sum, ← Finset.sum_mul, hP.2.2, hS.2]⟩,
      fun S i hS hi => sandwiched hP hQ hS hi⟩
  · have hP := pair (A := !![1, 0; 0, 0]) (by simp [trace_fin_two])
      (by ext i j; fin_cases i <;> fin_cases j <;> simp) (by rw [mul_fin_two]; simp)
    have hQ := pair (A := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]) (by norm_num [trace_fin_two])
      (by ext i j; fin_cases i <;> fin_cases j <;> simp) (by norm_num [mul_fin_two])
    refine ⟨_, _, hP, hQ, noncommuting hP hQ (r := 0) (s := 0)
      fun h => by simpa [mul_fin_two] using congrFun (congrFun h 0) 1, ?_⟩
    let R : M 2 := !![1 / 2, -Complex.I / 2; Complex.I / 2, 1 / 2]
    have hRh : Rᴴ = R := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [R]
    have hRR : R * R = R := by
      simp [R]; ring_nf; simp; ring_nf
    have hp : ∀ i, prob (![!![1, 0; 0, 0], 1 - !![1, 0; 0, 0]] i) R = 1 / 2 :=
      Fin.forall_fin_two.2 (by norm_num [prob, sub_mul, R, trace_fin_two])
    refine ⟨R, ⟨⟨proj_psd hRh hRR, by norm_num [R, trace_fin_two]⟩, fun i => by norm_num [hp]⟩, ?_⟩
    rw [naiveCond, hp]
    norm_num [R, trace_fin_two, Complex.div_im]

end MK412

theorem OMA.solution : type_of% @OMA.S_mo_412327_c2.main := MK412.final_thm
