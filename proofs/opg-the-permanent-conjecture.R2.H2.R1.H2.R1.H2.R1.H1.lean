import OMAReductions.R_opg_the_permanent_conjecture_R2_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.Proof_opg_the_permanent_conjecture_R2_H2_R1_H2_R1_H2_R1_H1

open Finset MvPolynomial

private def vecDeg {s : ℕ} (u : Fin s → Fin 3) : ℕ :=
  ∑ i : Fin s, (u i).val

private def opL {F : Type*} [CommRing F] {s : ℕ} (w : (Fin s → Fin 3) → F) :
    (Fin s → Fin 3) → F :=
  fun u => ∑ i : Fin s,
    if h : 0 < (u i).val then w (Function.update u i ⟨(u i).val - 1, by omega⟩) else 0

private def opX {F : Type*} [CommRing F] {s : ℕ} (w : (Fin s → Fin 3) → F) :
    (Fin s → Fin 3) → F :=
  fun u => ∑ i : Fin s,
    if h : (u i).val < 2 then (2 : F) * w (Function.update u i ⟨(u i).val + 1, by omega⟩) else 0

private def oneVec {F : Type*} [CommRing F] {s : ℕ} : (Fin s → Fin 3) → F :=
  fun u => if u = 0 then 1 else 0

private lemma opL_zero {F : Type*} [CommRing F] {s : ℕ} : opL (0 : (Fin s → Fin 3) → F) = 0 := by
  funext u; simp [opL]

private lemma opL_smul {F : Type*} [CommRing F] {s : ℕ} (c : F) (w : (Fin s → Fin 3) → F) :
    opL (c • w) = c • opL w := by
  funext u
  simp only [opL, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

private lemma opL_iter_smul {F : Type*} [CommRing F] {s : ℕ} (k : ℕ) (c : F)
    (w : (Fin s → Fin 3) → F) :
    opL^[k] (c • w) = c • opL^[k] w := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply, opL_smul, ih]

private lemma opX_smul {F : Type*} [CommRing F] {s : ℕ} (c : F) (w : (Fin s → Fin 3) → F) :
    opX (c • w) = c • opX w := by
  funext u
  simp only [opX, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

private lemma vecDeg_update_sub {s : ℕ} (u : Fin s → Fin 3) (i : Fin s) (hi : 0 < (u i).val) :
    vecDeg (Function.update u i ⟨(u i).val - 1, by omega⟩) + 1 = vecDeg u := by
  unfold vecDeg
  rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ (fun j => (u j).val) (mem_univ i)]
  have hrem : (∑ j ∈ univ.erase i, (Function.update u i ⟨(u i).val - 1, by omega⟩ j).val) =
      ∑ j ∈ univ.erase i, (u j).val := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [Function.update_of_ne (mem_erase.mp hj).1]
  rw [hrem, Function.update_self]
  dsimp only
  omega

private lemma vecDeg_update_add {s : ℕ} (u : Fin s → Fin 3) (i : Fin s) (hi : (u i).val < 2) :
    vecDeg (Function.update u i ⟨(u i).val + 1, by omega⟩) = vecDeg u + 1 := by
  unfold vecDeg
  rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ (fun j => (u j).val) (mem_univ i)]
  have hrem : (∑ j ∈ univ.erase i, (Function.update u i ⟨(u i).val + 1, by omega⟩ j).val) =
      ∑ j ∈ univ.erase i, (u j).val := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [Function.update_of_ne (mem_erase.mp hj).1]
  rw [hrem, Function.update_self]
  dsimp only
  omega

private lemma opX_homog {F : Type*} [CommRing F] {s d : ℕ} {w : (Fin s → Fin 3) → F}
    (hw : ∀ u, vecDeg u ≠ d + 1 → w u = 0) :
    ∀ u, vecDeg u ≠ d → opX w u = 0 := by
  intro u hu
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs with hi
  · have hdeg : vecDeg (Function.update u i ⟨(u i).val + 1, by omega⟩) ≠ d + 1 := by
      rw [vecDeg_update_add u i hi]; omega
    rw [hw _ hdeg, mul_zero]
  · rfl

private lemma opX_iter_homog {F : Type*} [CommRing F] {s m : ℕ} {w : (Fin s → Fin 3) → F}
    (hw : ∀ u, vecDeg u ≠ m → w u = 0) :
    ∀ r ≤ m, ∀ u, vecDeg u ≠ m - r → opX^[r] w u = 0 := by
  intro r
  induction r with
  | zero =>
    intro _ u hu
    simpa using hw u hu
  | succ r ih =>
    intro hr u hu
    rw [Function.iterate_succ_apply']
    have hprev : ∀ u', vecDeg u' ≠ (m - (r + 1)) + 1 → opX^[r] w u' = 0 := by
      intro u' hu'
      exact ih (by omega) u' (by omega)
    exact opX_homog hprev u hu

private lemma sl2_comm {F : Type*} [CommRing F] {s d : ℕ} {w : (Fin s → Fin 3) → F}
    (hw : ∀ u, vecDeg u ≠ d → w u = 0) :
    ∀ u, opX (opL w) u - opL (opX w) u = ((2 * (s : ℤ) - 2 * (d : ℤ) : ℤ) : F) * w u := by
  intro u
  unfold opX opL
  have hXL : (∑ i : Fin s,
      if hi : (u i).val < 2 then
        (2 : F) * ∑ j : Fin s,
          if hj : 0 < (Function.update u i ⟨(u i).val + 1, by omega⟩ j).val then
            w (Function.update (Function.update u i ⟨(u i).val + 1, by omega⟩) j
              ⟨(Function.update u i ⟨(u i).val + 1, by omega⟩ j).val - 1, by omega⟩)
          else 0
      else 0) =
      ∑ i : Fin s, ∑ j : Fin s,
        if hi : (u i).val < 2 then
          if hj : 0 < (Function.update u i ⟨(u i).val + 1, by omega⟩ j).val then
            (2 : F) * w (Function.update (Function.update u i ⟨(u i).val + 1, by omega⟩) j
              ⟨(Function.update u i ⟨(u i).val + 1, by omega⟩ j).val - 1, by omega⟩)
          else 0
        else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    · simp
  have hLX : (∑ j : Fin s,
      if hj : 0 < (u j).val then
        ∑ i : Fin s,
          if hi : (Function.update u j ⟨(u j).val - 1, by omega⟩ i).val < 2 then
            (2 : F) * w (Function.update (Function.update u j ⟨(u j).val - 1, by omega⟩) i
              ⟨(Function.update u j ⟨(u j).val - 1, by omega⟩ i).val + 1, by omega⟩)
          else 0
      else 0) =
      ∑ i : Fin s, ∑ j : Fin s,
        if hj : 0 < (u j).val then
          if hi : (Function.update u j ⟨(u j).val - 1, by omega⟩ i).val < 2 then
            (2 : F) * w (Function.update (Function.update u j ⟨(u j).val - 1, by omega⟩) i
              ⟨(Function.update u j ⟨(u j).val - 1, by omega⟩ i).val + 1, by omega⟩)
          else 0
        else 0 := by
    have hstep1 : (∑ j : Fin s,
        if hj : 0 < (u j).val then
          ∑ i : Fin s,
            if hi : (Function.update u j ⟨(u j).val - 1, by omega⟩ i).val < 2 then
              (2 : F) * w (Function.update (Function.update u j ⟨(u j).val - 1, by omega⟩) i
                ⟨(Function.update u j ⟨(u j).val - 1, by omega⟩ i).val + 1, by omega⟩)
            else 0
        else 0) =
        ∑ j : Fin s, ∑ i : Fin s,
          if hj : 0 < (u j).val then
            if hi : (Function.update u j ⟨(u j).val - 1, by omega⟩ i).val < 2 then
              (2 : F) * w (Function.update (Function.update u j ⟨(u j).val - 1, by omega⟩) i
                ⟨(Function.update u j ⟨(u j).val - 1, by omega⟩ i).val + 1, by omega⟩)
            else 0
          else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hj
      · rfl
      · simp
    rw [hstep1, Finset.sum_comm]
  rw [hXL, hLX, ← Finset.sum_sub_distrib]
  have hinner : ∀ i : Fin s,
      (∑ j : Fin s,
        ((if hi : (u i).val < 2 then
            if hj : 0 < (Function.update u i ⟨(u i).val + 1, by omega⟩ j).val then
              (2 : F) * w (Function.update (Function.update u i ⟨(u i).val + 1, by omega⟩) j
                ⟨(Function.update u i ⟨(u i).val + 1, by omega⟩ j).val - 1, by omega⟩)
            else 0
          else 0) -
         (if hj : 0 < (u j).val then
            if hi : (Function.update u j ⟨(u j).val - 1, by omega⟩ i).val < 2 then
              (2 : F) * w (Function.update (Function.update u j ⟨(u j).val - 1, by omega⟩) i
                ⟨(Function.update u j ⟨(u j).val - 1, by omega⟩ i).val + 1, by omega⟩)
            else 0
          else 0))) =
      ((2 - 2 * ((u i).val : ℤ) : ℤ) : F) * w u := by
    intro i
    rw [← Finset.add_sum_erase _ _ (mem_univ i)]
    have hoff : (∑ j ∈ univ.erase i,
        ((if hi : (u i).val < 2 then
            if hj : 0 < (Function.update u i ⟨(u i).val + 1, by omega⟩ j).val then
              (2 : F) * w (Function.update (Function.update u i ⟨(u i).val + 1, by omega⟩) j
                ⟨(Function.update u i ⟨(u i).val + 1, by omega⟩ j).val - 1, by omega⟩)
            else 0
          else 0) -
         (if hj : 0 < (u j).val then
            if hi : (Function.update u j ⟨(u j).val - 1, by omega⟩ i).val < 2 then
              (2 : F) * w (Function.update (Function.update u j ⟨(u j).val - 1, by omega⟩) i
                ⟨(Function.update u j ⟨(u j).val - 1, by omega⟩ i).val + 1, by omega⟩)
            else 0
          else 0))) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hji : j ≠ i := (mem_erase.mp hj).1
      have hij : i ≠ j := hji.symm
      by_cases hi : (u i).val < 2 <;> by_cases hj0 : 0 < (u j).val
      · have hupd1 : Function.update u i ⟨(u i).val + 1, by omega⟩ j = u j :=
          Function.update_of_ne hji _ _
        have hupd2 : Function.update u j ⟨(u j).val - 1, by omega⟩ i = u i :=
          Function.update_of_ne hij _ _
        have hcomm :
            Function.update (Function.update u i ⟨(u i).val + 1, by omega⟩) j
              ⟨(Function.update u i ⟨(u i).val + 1, by omega⟩ j).val - 1, by omega⟩ =
            Function.update (Function.update u j ⟨(u j).val - 1, by omega⟩) i
              ⟨(Function.update u j ⟨(u j).val - 1, by omega⟩ i).val + 1, by
                rw [hupd2]; omega⟩ := by
          funext k
          by_cases hkj : k = j
          · subst hkj
            simp [Function.update_self, Function.update_of_ne hji]
          · by_cases hki : k = i
            · subst hki
              simp [Function.update_self, Function.update_of_ne hij]
            · simp [Function.update_of_ne hkj, Function.update_of_ne hki]
        rw [dif_pos hi, dif_pos hj0, dif_pos (by rwa [hupd1]), dif_pos (by rwa [hupd2]),
          hcomm, sub_self]
      · have hupd1 : Function.update u i ⟨(u i).val + 1, by omega⟩ j = u j :=
          Function.update_of_ne hji _ _
        rw [dif_pos hi, dif_neg hj0, dif_neg (by rwa [hupd1]), sub_self]
      · have hupd2 : Function.update u j ⟨(u j).val - 1, by omega⟩ i = u i :=
          Function.update_of_ne hij _ _
        rw [dif_neg hi, dif_pos hj0, dif_neg (by rwa [hupd2]), sub_self]
      · rw [dif_neg hi, dif_neg hj0, sub_self]
    rw [hoff, add_zero]
    have hself1 : ∀ hi : (u i).val < 2,
        Function.update (Function.update u i ⟨(u i).val + 1, by omega⟩) i
          ⟨(Function.update u i ⟨(u i).val + 1, by omega⟩ i).val - 1, by omega⟩ = u := by
      intro hi
      funext k
      by_cases hki : k = i
      · subst hki
        apply Fin.ext
        simp [Function.update_self]
      · simp [Function.update_of_ne hki]
    have hself2 : ∀ hj : 0 < (u i).val,
        Function.update (Function.update u i ⟨(u i).val - 1, by omega⟩) i
          ⟨(Function.update u i ⟨(u i).val - 1, by omega⟩ i).val + 1, by
            rw [Function.update_self]; dsimp; omega⟩ = u := by
      intro hj
      funext k
      by_cases hki : k = i
      · subst hki
        apply Fin.ext
        simp [Function.update_self]
        omega
      · simp [Function.update_of_ne hki]
    have hui : (u i).val = 0 ∨ (u i).val = 1 ∨ (u i).val = 2 := by omega
    rcases hui with h0 | h1 | h2
    · have hi : (u i).val < 2 := by omega
      have hj : ¬ 0 < (u i).val := by omega
      have hpos : 0 < (Function.update u i ⟨(u i).val + 1, by omega⟩ i).val := by
        simp [Function.update_self]
      simp only [hi, hj, hpos, ↓reduceDIte, hself1 hi]
      rw [h0]
      norm_num
    · have hi : (u i).val < 2 := by omega
      have hj : 0 < (u i).val := by omega
      have hpos : 0 < (Function.update u i ⟨(u i).val + 1, by omega⟩ i).val := by
        simp [Function.update_self]
      have hlt2 : (Function.update u i ⟨(u i).val - 1, by omega⟩ i).val < 2 := by
        simp [Function.update_self]; omega
      simp only [hi, hj, hpos, hlt2, ↓reduceDIte, hself1 hi, hself2 hj]
      rw [h1]
      norm_num
    · have hi : ¬ (u i).val < 2 := by omega
      have hj : 0 < (u i).val := by omega
      have hlt2 : (Function.update u i ⟨(u i).val - 1, by omega⟩ i).val < 2 := by
        simp [Function.update_self]; omega
      simp only [hi, hj, hlt2, ↓reduceDIte, hself2 hj]
      rw [h2]
      push_cast; ring
  have hsum : (∑ i : Fin s,
      ((∑ j : Fin s,
        if hi : (u i).val < 2 then
          if hj : 0 < (Function.update u i ⟨(u i).val + 1, by omega⟩ j).val then
            (2 : F) * w (Function.update (Function.update u i ⟨(u i).val + 1, by omega⟩) j
              ⟨(Function.update u i ⟨(u i).val + 1, by omega⟩ j).val - 1, by omega⟩)
          else 0
        else 0) -
       (∑ j : Fin s,
        if hj : 0 < (u j).val then
          if hi : (Function.update u j ⟨(u j).val - 1, by omega⟩ i).val < 2 then
            (2 : F) * w (Function.update (Function.update u j ⟨(u j).val - 1, by omega⟩) i
              ⟨(Function.update u j ⟨(u j).val - 1, by omega⟩ i).val + 1, by omega⟩)
          else 0
        else 0))) =
      ∑ i : Fin s, ((2 - 2 * ((u i).val : ℤ) : ℤ) : F) * w u := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact hinner i
  rw [hsum, ← Finset.sum_mul]
  by_cases hdeg : vecDeg u = d
  · congr 1
    have hZ : (∑ i : Fin s, (2 - 2 * ((u i).val : ℤ))) = 2 * (s : ℤ) - 2 * (d : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Finset.mul_sum]
      have hdu : (∑ i : Fin s, ((u i).val : ℤ)) = (d : ℤ) := by
        rw [← hdeg]; unfold vecDeg; push_cast; rfl
      rw [hdu]
      simp [mul_comm]
    rw [← Int.cast_sum, hZ]
  · rw [hw u hdeg, mul_zero, mul_zero]

private lemma opL_opX_iter {F : Type*} [CommRing F] {m : ℕ}
    {v : (Fin (m + 1) → Fin 3) → F}
    (hv_hom : ∀ u, vecDeg u ≠ m → v u = 0) (hv_L : opL v = 0) :
    ∀ r ≤ m, r ≥ 1 →
      opL (opX^[r] v) = (-(r * (r + 1) : ℤ) : F) • opX^[r - 1] v := by
  intro r
  induction r with
  | zero => intro _ hr; omega
  | succ r ih =>
    intro hr _
    cases r with
    | zero =>
      funext u
      have hcomm := sl2_comm (s := m + 1) (d := m) hv_hom u
      have hX0 : opX (0 : (Fin (m + 1) → Fin 3) → F) = 0 := by
        funext x; simp [opX]
      rw [hv_L, hX0] at hcomm
      simp only [Nat.zero_add, Nat.sub_self, Function.iterate_one, Function.iterate_zero, id_eq,
        Pi.zero_apply, Pi.smul_apply, smul_eq_mul, zero_sub] at hcomm ⊢
      have hneg : opL (opX v) u = -(((2 * ((m + 1 : ℕ) : ℤ) - 2 * (m : ℤ) : ℤ) : F) * v u) := by
        linear_combination -hcomm
      rw [hneg]
      push_cast
      ring
    | succ r' =>
      have hprev := ih (by omega) (by omega)
      have hhom_r : ∀ u, vecDeg u ≠ m - (r' + 1) → opX^[r' + 1] v u = 0 :=
        opX_iter_homog hv_hom (r' + 1) (by omega)
      funext u
      have hcomm := sl2_comm (s := m + 1) (d := m - (r' + 1)) hhom_r u
      rw [hprev, opX_smul] at hcomm
      rw [Function.iterate_succ_apply' opX (r' + 1)]
      simp only [Nat.add_sub_cancel, Pi.smul_apply, smul_eq_mul] at hcomm ⊢
      have hstep : opL (opX (opX^[r' + 1] v)) u =
          ((-(((r' + 1 : ℕ) * ((r' + 1 : ℕ) + 1) : ℤ) : F)) -
            ((2 * ((m + 1 : ℕ) : ℤ) - 2 * ((m - (r' + 1) : ℕ) : ℤ) : ℤ) : F)) *
            (opX^[r' + 1] v) u := by
        have h1 : opX (opX^[r'] v) = opX^[r' + 1] v :=
          (Function.iterate_succ_apply' opX r' v).symm
        rw [h1] at hcomm
        linear_combination -hcomm
      rw [hstep]
      have hcast : ((m - (r' + 1) : ℕ) : ℤ) = (m : ℤ) - ((r' + 1 : ℕ) : ℤ) := by
        omega
      rw [hcast]
      push_cast
      ring

private lemma opL_iter_oneVec_binary {F : Type*} [CommRing F] {s : ℕ} :
    ∀ k : ℕ, ∀ u : Fin s → Fin 3,
      (∀ i, (u i).val ≤ 1) → vecDeg u = k →
      (opL^[k] (oneVec : (Fin s → Fin 3) → F)) u = (k.factorial : F) := by
  intro k
  induction k with
  | zero =>
    intro u _ hdeg
    have hu0 : u = 0 := by
      funext i
      apply Fin.ext
      have h0 : (u i).val = 0 := (Finset.sum_eq_zero_iff.mp hdeg) i (mem_univ i)
      exact h0
    simp [oneVec, hu0]
  | succ k ih =>
    intro u hbin hdeg
    rw [Function.iterate_succ_apply']
    change (∑ i : Fin s,
        if h : 0 < (u i).val then
          (opL^[k] (oneVec : (Fin s → Fin 3) → F)) (Function.update u i ⟨(u i).val - 1, by omega⟩)
        else 0) = _
    have hpt : ∀ i : Fin s,
        (if h : 0 < (u i).val then
          (opL^[k] (oneVec : (Fin s → Fin 3) → F)) (Function.update u i ⟨(u i).val - 1, by omega⟩)
        else 0) = if (u i).val = 1 then (k.factorial : F) else 0 := by
      intro i
      have hi1 : (u i).val = 0 ∨ (u i).val = 1 := by have := hbin i; omega
      rcases hi1 with h0 | h1
      · simp [h0]
      · have hpos : 0 < (u i).val := by omega
        rw [dif_pos hpos, if_pos h1]
        refine ih _ (fun j => ?_) ?_
        · by_cases hji : j = i
          · subst hji; simp [Function.update_self]; omega
          · rw [Function.update_of_ne hji]; exact hbin j
        · have hd := vecDeg_update_sub u i hpos
          omega
    rw [Finset.sum_congr rfl fun i _ => hpt i]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard : (univ.filter fun i : Fin s => (u i).val = 1).card = k + 1 := by
      have hsum : (∑ i : Fin s, (u i).val) = (univ.filter fun i : Fin s => (u i).val = 1).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi := hbin i
        by_cases h1 : (u i).val = 1 <;> simp [h1] <;> omega
      rw [← hsum]
      exact hdeg
    rw [hcard, Nat.factorial_succ, Nat.cast_mul]

private lemma sl2_kernel_zero {F : Type*} [Field F] {m : ℕ}
    (hchar : m + 1 < ringChar F)
    {v : (Fin (m + 1) → Fin 3) → F}
    (hv_hom : ∀ u, vecDeg u ≠ m → v u = 0) (hv_L : opL v = 0) :
    v = 0 := by
  have hp_pos : 0 < ringChar F := by omega
  have hp_prime : (ringChar F).Prime :=
    (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right (by omega)
  have hcast_ne : ∀ k : ℕ, 1 ≤ k → k < ringChar F → (k : F) ≠ 0 := by
    intro k hk1 hklt h0
    have hdvd : ringChar F ∣ k := (CharP.cast_eq_zero_iff F (ringChar F) k).mp h0
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hfact_ne : ((m + 1).factorial : F) ≠ 0 := by
    have hndvd : ¬ ringChar F ∣ (m + 1).factorial := by
      rw [hp_prime.dvd_factorial]
      omega
    intro h0
    exact hndvd ((CharP.cast_eq_zero_iff F (ringChar F) _).mp h0)
  -- Step 1: X^[m] v is supported only on 0, hence = c • oneVec
  let c : F := (opX^[m] v) 0
  have hXm_eq : opX^[m] v = c • (oneVec : (Fin (m + 1) → Fin 3) → F) := by
    funext u
    by_cases hu : u = 0
    · subst hu; simp [c, oneVec]
    · simp only [Pi.smul_apply, smul_eq_mul, oneVec, if_neg hu, mul_zero]
      have hdeg_pos : vecDeg u ≠ m - m := by
        rw [Nat.sub_self]
        intro h0
        apply hu
        funext i
        apply Fin.ext
        exact (Finset.sum_eq_zero_iff.mp h0) i (mem_univ i)
      exact opX_iter_homog hv_hom m (le_refl m) u hdeg_pos
  -- Step 2: opL^[m + 1] (opX^[m] v) = 0
  have hLm1_zero : ∀ r ≤ m, opL^[r + 1] (opX^[r] v) = 0 := by
    intro r
    induction r with
    | zero =>
      intro _
      simpa using hv_L
    | succ r ih =>
      intro hr
      rw [Function.iterate_succ_apply (f := opL) (r + 1)]
      rw [opL_opX_iter hv_hom hv_L (r + 1) hr (by omega)]
      rw [Nat.add_sub_cancel, opL_iter_smul, ih (by omega), smul_zero]
  have hLm_zero : opL^[m + 1] (opX^[m] v) = 0 := hLm1_zero m (le_refl m)
  rw [hXm_eq, opL_iter_smul] at hLm_zero
  -- Evaluate at u = fun _ => 1
  let u1 : Fin (m + 1) → Fin 3 := fun _ => ⟨1, by decide⟩
  have hval := congrFun hLm_zero u1
  have hu1_bin : ∀ i, (u1 i).val ≤ 1 := fun _ => le_refl 1
  have hu1_deg : vecDeg u1 = m + 1 := by simp [vecDeg, u1]
  rw [Pi.smul_apply, smul_eq_mul, opL_iter_oneVec_binary (m + 1) u1 hu1_bin hu1_deg] at hval
  have hc0 : c = 0 := (mul_eq_zero.mp hval).resolve_right hfact_ne
  have hXm_zero : opX^[m] v = 0 := by rw [hXm_eq, hc0, zero_smul]
  -- Step 3: Walk backwards from r = m down to r = 0
  have hdown : ∀ k ≤ m, opX^[m - k] v = 0 := by
    intro k
    induction k with
    | zero => intro _; simpa using hXm_zero
    | succ k ih =>
      intro hk
      let r := m - k
      have hr1 : 1 ≤ r := by omega
      have hrm : r ≤ m := by omega
      have hstep := opL_opX_iter hv_hom hv_L r hrm hr1
      have hzr : opX^[r] v = 0 := ih (by omega)
      rw [hzr, opL_zero] at hstep
      have hcoeff_ne : (-(r * (r + 1) : ℤ) : F) ≠ 0 := by
        rw [neg_ne_zero]
        push_cast
        have hr1_ne : (r : F) + 1 ≠ 0 := by
          exact_mod_cast hcast_ne (r + 1) (by omega) (by omega)
        exact mul_ne_zero (hcast_ne r hr1 (by omega)) hr1_ne
      have hprev0 : opX^[r - 1] v = 0 := by
        funext u
        have hu := congrFun hstep.symm u
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hu
        exact (mul_eq_zero.mp hu).resolve_left hcoeff_ne
      have hidx : r - 1 = m - (k + 1) := by omega
      rwa [hidx] at hprev0
  simpa using hdown m (le_refl m)

private lemma mem_cubes_coeff_zero {F J : Type} [Field F] [Fintype J] [DecidableEq J]
    {q : MvPolynomial J F}
    (hq : q ∈ Ideal.span (Set.range fun j : J => (X j : MvPolynomial J F) ^ 3)) :
    ∀ e : J →₀ ℕ, (∀ j, e j ≤ 2) → coeff e q = 0 := by
  refine Submodule.span_induction (p := fun q _ => ∀ e : J →₀ ℕ, (∀ j, e j ≤ 2) → coeff e q = 0)
    ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨j, rfl⟩ e he
    dsimp only
    rw [show (X j : MvPolynomial J F) ^ 3 = monomial (Finsupp.single j 3) 1 by
      rw [X_pow_eq_monomial]]
    rw [coeff_monomial]
    refine if_neg fun h => ?_
    have hj := congrArg (fun f : J →₀ ℕ => f j) h
    simp only [Finsupp.single_eq_same] at hj
    have := he j
    omega
  · intro e _; simp
  · intro a b _ _ ha hb e he
    rw [coeff_add, ha e he, hb e he, add_zero]
  · intro r a _ ha e he
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun uv huv => ?_
    have huv_eq : uv.1 + uv.2 = e := mem_antidiagonal.mp huv
    have hv : ∀ j, uv.2 j ≤ 2 := fun j => by
      have h1 : uv.1 j + uv.2 j = e j := congrArg (fun f : J →₀ ℕ => f j) huv_eq
      have := he j
      omega
    rw [ha uv.2 hv, mul_zero]

open scoped Classical in
lemma h1_core (F J : Type) [Field F] [Fintype J] (a : J → F) (p : MvPolynomial J F)
    (hchar2 : 2 < ringChar F) (hdeg : p.totalDegree + 1 < ringChar F)
    (hmem : (∑ j, a j • (X j : MvPolynomial J F)) * p ∈
      Ideal.span (Set.range fun j => (X j : MvPolynomial J F) ^ 3))
    (e₀ : J →₀ ℕ) (he₀_le : ∀ j, e₀ j ≤ 2) (he₀_nz : coeff e₀ p ≠ 0) :
    Nat.card {j // a j ≠ 0} ≤ ∑ j, if a j ≠ 0 then e₀ j else 0 := by
  classical
  by_contra hlt
  have hlt' : (∑ j : J, if a j ≠ 0 then e₀ j else 0) < Nat.card {j // a j ≠ 0} := lt_of_not_ge hlt
  let m : ℕ := ∑ j : J, if a j ≠ 0 then e₀ j else 0
  let Sall : Finset J := univ.filter fun j => a j ≠ 0
  let Sused : Finset J := Sall.filter fun j => 0 < e₀ j
  have hSall_card : Sall.card = Nat.card {j // a j ≠ 0} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hm_lt : m < Sall.card := by rw [hSall_card]; exact hlt'
  have hSused_sub : Sused ⊆ Sall := Finset.filter_subset _ _
  have hSused_le : Sused.card ≤ m := by
    have h1 : Sused.card = ∑ _j ∈ Sused, 1 := by simp
    have h2 : (∑ _j ∈ Sused, 1) ≤ ∑ j ∈ Sused, e₀ j :=
      Finset.sum_le_sum fun j hj => (mem_filter.mp hj).2
    have h3 : (∑ j ∈ Sused, e₀ j) ≤ ∑ j ∈ Sall, e₀ j :=
      Finset.sum_le_sum_of_subset hSused_sub
    have h4 : (∑ j ∈ Sall, e₀ j) = m := by
      dsimp [m, Sall]
      rw [Finset.sum_filter]
    omega
  have hcompl_card : m + 1 - Sused.card ≤ (Sall \ Sused).card := by
    rw [Finset.card_sdiff_of_subset hSused_sub]
    omega
  obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq hcompl_card
  let T : Finset J := Sused ∪ E
  have hdisj : Disjoint Sused E :=
    Disjoint.mono_right hE_sub disjoint_sdiff_self_right
  have hT_sub : T ⊆ Sall := Finset.union_subset hSused_sub (hE_sub.trans Finset.sdiff_subset)
  have hT_card : T.card = m + 1 := by
    rw [Finset.card_union_of_disjoint hdisj, hE_card]
    omega
  have hSused_T : Sused ⊆ T := Finset.subset_union_left
  let φ : Fin (m + 1) ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT_card])).symm
  have ha_T : ∀ i : Fin (m + 1), a (φ i).1 ≠ 0 := fun i =>
    (mem_filter.mp (hT_sub (φ i).2)).2
  -- Map u : Fin (m+1) → Fin 3 to exponent J →₀ ℕ agreeing with e₀ outside T
  let exp : (Fin (m + 1) → Fin 3) → (J →₀ ℕ) := fun u =>
    Finsupp.equivFunOnFinite.symm fun j =>
      if hj : j ∈ T then (u (φ.symm ⟨j, hj⟩)).val else e₀ j
  have hexp_apply : ∀ u j, exp u j = if hj : j ∈ T then (u (φ.symm ⟨j, hj⟩)).val else e₀ j := by
    intro u j; simp [exp]
  have hexp_le2 : ∀ u j, exp u j ≤ 2 := by
    intro u j
    rw [hexp_apply]
    split_ifs
    · omega
    · exact he₀_le j
  let v : (Fin (m + 1) → Fin 3) → F := fun u =>
    if vecDeg u = m then
      (∏ i : Fin (m + 1), (a (φ i).1)⁻¹ ^ (u i).val) * coeff (exp u) p
    else 0
  have hv_hom : ∀ u, vecDeg u ≠ m → v u = 0 := fun u hu => if_neg hu
  -- Show opL v = 0
  have hv_L : opL v = 0 := by
    funext u
    by_cases hdu : vecDeg u = m + 1
    · have hcoeff0 : coeff (exp u) ((∑ j : J, a j • (X j : MvPolynomial J F)) * p) = 0 :=
        mem_cubes_coeff_zero hmem (exp u) (hexp_le2 u)
      rw [Finset.sum_mul, coeff_sum] at hcoeff0
      have hterm_eq : ∀ j : J,
          coeff (exp u) ((a j • (X j : MvPolynomial J F)) * p) =
            if hj : j ∈ T then
              if hpos : 0 < (u (φ.symm ⟨j, hj⟩)).val then
                a j * coeff (exp (Function.update u (φ.symm ⟨j, hj⟩)
                  ⟨(u (φ.symm ⟨j, hj⟩)).val - 1, by omega⟩)) p
              else 0
            else 0 := by
        intro j
        rw [smul_mul_assoc, coeff_smul, smul_eq_mul]
        by_cases hjT : j ∈ T
        · rw [dif_pos hjT]
          set i := φ.symm ⟨j, hjT⟩ with hi_def
          have hφi : (φ i).1 = j := congrArg Subtype.val (φ.apply_symm_apply ⟨j, hjT⟩)
          by_cases hpos : 0 < (u i).val
          · rw [dif_pos hpos]
            congr 1
            have hexp_j : exp u = Finsupp.single j 1 +
                exp (Function.update u i ⟨(u i).val - 1, by omega⟩) := by
              ext k
              simp only [Finsupp.add_apply, Finsupp.single_apply, hexp_apply]
              by_cases hkj : k = j
              · subst hkj
                simp only [hjT, ↓reduceDIte, ↓reduceIte]
                have hφ_eq : φ.symm ⟨k, hjT⟩ = i := rfl
                rw [hφ_eq, Function.update_self]
                dsimp only
                omega
              · rw [if_neg (Ne.symm hkj), zero_add]
                by_cases hkT : k ∈ T
                · simp only [hkT, ↓reduceDIte]
                  have hne : φ.symm ⟨k, hkT⟩ ≠ i := by
                    intro h
                    have := congrArg (fun x => (φ x).1) h
                    simp only [Equiv.apply_symm_apply, hφi] at this
                    exact hkj this
                  rw [Function.update_of_ne hne]
                · simp [hkT]
            rw [hexp_j, coeff_X_mul', if_pos (by simp), add_tsub_cancel_left]
          · rw [dif_neg hpos]
            have hzero_j : exp u j = 0 := by
              rw [hexp_apply, dif_pos hjT, ← hi_def]; omega
            have hc0 : coeff (exp u) (X j * p) = 0 := by
              rw [coeff_X_mul', if_neg (Finsupp.notMem_support_iff.mpr hzero_j)]
            rw [hc0, mul_zero]
        · rw [dif_neg hjT]
          by_cases haj : a j = 0
          · rw [haj, zero_mul]
          · have hjSall : j ∈ Sall := mem_filter.mpr ⟨mem_univ j, haj⟩
            have hjnotU : j ∉ Sused := fun h => hjT (hSused_T h)
            have he0_j : e₀ j = 0 := by
              have : ¬ 0 < e₀ j := fun h => hjnotU (mem_filter.mpr ⟨hjSall, h⟩)
              omega
            have hzero_j : exp u j = 0 := by
              rw [hexp_apply, dif_neg hjT, he0_j]
            have hc0 : coeff (exp u) (X j * p) = 0 := by
              rw [coeff_X_mul', if_neg (Finsupp.notMem_support_iff.mpr hzero_j)]
            rw [hc0, mul_zero]
      simp_rw [hterm_eq] at hcoeff0
      have hsumT : (∑ j : J, if hj : j ∈ T then
            if hpos : 0 < (u (φ.symm ⟨j, hj⟩)).val then
              a j * coeff (exp (Function.update u (φ.symm ⟨j, hj⟩)
                ⟨(u (φ.symm ⟨j, hj⟩)).val - 1, by omega⟩)) p
            else 0
          else 0) =
          ∑ i : Fin (m + 1), if hpos : 0 < (u i).val then
            a (φ i).1 * coeff (exp (Function.update u i ⟨(u i).val - 1, by omega⟩)) p
          else 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ T) (fun j _ hj => dif_neg hj)]
        rw [← Finset.sum_coe_sort T]
        refine Fintype.sum_equiv φ.symm _ _ fun j => ?_
        simp only [j.2, ↓reduceDIte, Equiv.apply_symm_apply]
      rw [hsumT] at hcoeff0
      have hscale : opL v u =
          (∏ k : Fin (m + 1), (a (φ k).1)⁻¹ ^ (u k).val) *
            ∑ i : Fin (m + 1), if hpos : 0 < (u i).val then
              a (φ i).1 * coeff (exp (Function.update u i ⟨(u i).val - 1, by omega⟩)) p
            else 0 := by
        unfold opL
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hpos : 0 < (u i).val
        · rw [dif_pos hpos, dif_pos hpos]
          have hdu' : vecDeg (Function.update u i ⟨(u i).val - 1, by omega⟩) = m := by
            have := vecDeg_update_sub u i hpos; omega
          simp only [v, if_pos hdu']
          have hprod_rel :
              (∏ k : Fin (m + 1), (a (φ k).1)⁻¹ ^ (u k).val) * a (φ i).1 =
              ∏ k : Fin (m + 1), (a (φ k).1)⁻¹ ^
                (Function.update u i ⟨(u i).val - 1, by omega⟩ k).val := by
            rw [← Finset.mul_prod_erase _ _ (mem_univ i),
              ← Finset.mul_prod_erase _ _ (mem_univ i)]
            have hrem : (∏ k ∈ univ.erase i, (a (φ k).1)⁻¹ ^ (u k).val) =
                ∏ k ∈ univ.erase i, (a (φ k).1)⁻¹ ^
                  (Function.update u i ⟨(u i).val - 1, by omega⟩ k).val := by
              refine Finset.prod_congr rfl fun k hk => ?_
              rw [Function.update_of_ne (mem_erase.mp hk).1]
            rw [hrem, Function.update_self]
            have hpow : (a (φ i).1)⁻¹ ^ (u i).val * a (φ i).1 =
                (a (φ i).1)⁻¹ ^ ((u i).val - 1) := by
              have hu_eq : (u i).val = ((u i).val - 1) + 1 := by omega
              conv_lhs => rw [hu_eq]
              rw [pow_succ, mul_assoc, inv_mul_cancel₀ (ha_T i), mul_one]
            calc (a (φ i).1)⁻¹ ^ (u i).val *
                    (∏ k ∈ univ.erase i, (a (φ k).1)⁻¹ ^
                      (Function.update u i ⟨(u i).val - 1, by omega⟩ k).val) * a (φ i).1
                = ((a (φ i).1)⁻¹ ^ (u i).val * a (φ i).1) *
                    (∏ k ∈ univ.erase i, (a (φ k).1)⁻¹ ^
                      (Function.update u i ⟨(u i).val - 1, by omega⟩ k).val) := by ring
              _ = _ := by rw [hpow]
          calc (∏ k : Fin (m + 1), (a (φ k).1)⁻¹ ^
                  (Function.update u i ⟨(u i).val - 1, by omega⟩ k).val) *
                coeff (exp (Function.update u i ⟨(u i).val - 1, by omega⟩)) p
              = ((∏ k : Fin (m + 1), (a (φ k).1)⁻¹ ^ (u k).val) * a (φ i).1) *
                  coeff (exp (Function.update u i ⟨(u i).val - 1, by omega⟩)) p := by
                    rw [hprod_rel]
            _ = _ := by ring
        · simp [hpos]
      rw [hscale, hcoeff0, mul_zero]
      rfl
    · refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with hpos
      · have hne : vecDeg (Function.update u i ⟨(u i).val - 1, by omega⟩) ≠ m := by
          have := vecDeg_update_sub u i hpos; omega
        exact hv_hom _ hne
      · rfl
  -- Show m + 1 < ringChar F
  have hm_le_deg : m ≤ p.totalDegree := by
    have he₀_mem : e₀ ∈ p.support := Finsupp.mem_support_iff.mpr he₀_nz
    have hle1 : e₀.sum (fun _ k => k) ≤ p.totalDegree :=
      Finset.le_sup (f := fun s : J →₀ ℕ => s.sum fun _ k => k) he₀_mem
    have hle2 : m ≤ e₀.sum (fun _ k => k) := by
      have he₀_sum : e₀.sum (fun _ k => k) = ∑ j : J, e₀ j := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      rw [he₀_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs <;> omega
    omega
  have hv_zero : v = 0 := sl2_kernel_zero (by omega) hv_hom hv_L
  -- Contradict with u₀ := restriction of e₀ to T
  let u₀ : Fin (m + 1) → Fin 3 := fun i => ⟨e₀ (φ i).1, by have := he₀_le (φ i).1; omega⟩
  have hu₀_exp : exp u₀ = e₀ := by
    ext j
    rw [hexp_apply]
    by_cases hj : j ∈ T
    · simp only [hj, ↓reduceDIte, u₀]
      have hφj : (φ (φ.symm ⟨j, hj⟩)).1 = j := congrArg Subtype.val (φ.apply_symm_apply ⟨j, hj⟩)
      rw [hφj]
    · simp [hj]
  have hu₀_deg : vecDeg u₀ = m := by
    unfold vecDeg
    have h1 : (∑ i : Fin (m + 1), (u₀ i).val) = ∑ j ∈ T, e₀ j := by
      rw [← Finset.sum_coe_sort T]
      exact Fintype.sum_equiv φ _ _ fun i => rfl
    rw [h1]
    have h2 : (∑ j ∈ T, e₀ j) = ∑ j ∈ Sall, e₀ j := by
      refine Finset.sum_subset hT_sub fun j hjS hjT => ?_
      have hjnotU : j ∉ Sused := fun h => hjT (hSused_T h)
      have : ¬ 0 < e₀ j := fun h => hjnotU (mem_filter.mpr ⟨hjS, h⟩)
      omega
    rw [h2]
    dsimp [m, Sall]
    rw [Finset.sum_filter]
  have hv_u₀ : v u₀ = 0 := congrFun hv_zero u₀
  simp only [v, if_pos hu₀_deg, hu₀_exp] at hv_u₀
  have hprod_ne : (∏ i : Fin (m + 1), (a (φ i).1)⁻¹ ^ (u₀ i).val) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (inv_ne_zero (ha_T i))
  exact (mul_eq_zero.mp hv_u₀).elim hprod_ne he₀_nz

end OMA.Proof_opg_the_permanent_conjecture_R2_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_opg_the_permanent_conjecture_R2_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.Proof_opg_the_permanent_conjecture_R2_H2_R1_H2_R1_H2_R1_H1.h1_core
