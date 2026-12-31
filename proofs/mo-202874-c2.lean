import OMAStatements.S_mo_202874_c2
import Mathlib

-- Problem: Unitary matrices with identical entry moduli: N <= 2, N = 3, and N = 4
-- Upstream: open-math-agents statements/mo-202874-c2.lean (declaration OMA.S_mo_202874_c2.main)
-- Credit: @derek1403

namespace OMA.P_mo_202874_c2

open OMA.S_mo_202874_c2 Matrix

private lemma mem_unitary_diag_iff {N : ℕ} (a : Fin N → ℂ) :
    Matrix.diagonal a ∈ Matrix.unitaryGroup (Fin N) ℂ ↔ ∀ i, ‖a i‖ = 1 := by
  rw [Matrix.mem_unitaryGroup_iff]
  constructor
  · intro h i
    have hi := congr_fun (congr_fun h i) i
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply, Matrix.one_apply,
      ↓reduceIte] at hi
    have hsum : (∑ j : Fin N, (if i = j then a i else 0) * star (if i = j then a i else 0)) =
        a i * star (a i) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro hni; exact absurd (Finset.mem_univ i) hni
    rw [hsum, Complex.star_def, Complex.mul_conj] at hi
    have hre : Complex.normSq (a i) = 1 := by exact_mod_cast hi
    rw [Complex.normSq_eq_norm_sq] at hre
    nlinarith [norm_nonneg (a i)]
  · intro h
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, Finset.sum_eq_single i]
      · simp only [↓reduceIte, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h i]
        norm_num
      · intro x _ hx; simp [Ne.symm hx]
      · intro hni; exact absurd (Finset.mem_univ i) hni
    · rw [if_neg hij]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hix : i = x
      · subst hix; simp [Ne.symm hij]
      · simp [hix]

private lemma diag_mul_entry {N : ℕ} (a b : Fin N → ℂ) (U : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    (Matrix.diagonal a * U * Matrix.diagonal b) i j = a i * U i j * b j := by
  simp only [Matrix.mul_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
    · intro hni; exact absurd (Finset.mem_univ i) hni
  · intro x _ hx; simp [hx]
  · intro hni; exact absurd (Finset.mem_univ j) hni

-- Part 1: parent statement
private lemma part1 {N : ℕ} (a b : Fin N → ℂ) (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (ha : Matrix.diagonal a ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hb : Matrix.diagonal b ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    (Matrix.diagonal a * U * Matrix.diagonal b ∈ Matrix.unitaryGroup (Fin N) ℂ) ∧
    ∀ i j, ‖(Matrix.diagonal a * U * Matrix.diagonal b) i j‖ = ‖U i j‖ := by
  refine ⟨mul_mem (mul_mem ha hU) hb, fun i j => ?_⟩
  rw [diag_mul_entry, norm_mul, norm_mul, (mem_unitary_diag_iff a).mp ha i,
    (mem_unitary_diag_iff b).mp hb j, one_mul, mul_one]

-- Helpers on DiagEquiv and matConj
private lemma diagEquiv_refl {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) : DiagEquiv U U :=
  ⟨fun _ => 1, fun _ => 1,
    (mem_unitary_diag_iff _).mpr fun _ => by norm_num,
    (mem_unitary_diag_iff _).mpr fun _ => by norm_num,
    by simp⟩

private lemma diagEquiv_trans {N : ℕ} {U V W : Matrix (Fin N) (Fin N) ℂ}
    (h1 : DiagEquiv U V) (h2 : DiagEquiv V W) : DiagEquiv U W := by
  obtain ⟨a1, b1, ha1, hb1, hV⟩ := h1
  obtain ⟨a2, b2, ha2, hb2, hW⟩ := h2
  have ha1' := (mem_unitary_diag_iff a1).mp ha1
  have hb1' := (mem_unitary_diag_iff b1).mp hb1
  have ha2' := (mem_unitary_diag_iff a2).mp ha2
  have hb2' := (mem_unitary_diag_iff b2).mp hb2
  refine ⟨fun i => a2 i * a1 i, fun j => b1 j * b2 j,
    (mem_unitary_diag_iff _).mpr fun i => by simp [ha1' i, ha2' i],
    (mem_unitary_diag_iff _).mpr fun j => by simp [hb1' j, hb2' j], ?_⟩
  ext i j
  rw [hW, hV, diag_mul_entry, diag_mul_entry, diag_mul_entry]
  ring

private lemma diagEquiv_symm {N : ℕ} {U V : Matrix (Fin N) (Fin N) ℂ}
    (h : DiagEquiv U V) : DiagEquiv V U := by
  obtain ⟨a, b, ha, hb, hV⟩ := h
  have ha' := (mem_unitary_diag_iff a).mp ha
  have hb' := (mem_unitary_diag_iff b).mp hb
  refine ⟨fun i => star (a i), fun j => star (b j),
    (mem_unitary_diag_iff _).mpr fun i => by simp [ha' i],
    (mem_unitary_diag_iff _).mpr fun j => by simp [hb' j], ?_⟩
  ext i j
  rw [hV, diag_mul_entry, diag_mul_entry]
  have hca : star (a i) * a i = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ha' i]; norm_num
  have hcb : b j * star (b j) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hb' j]; norm_num
  calc U i j = (star (a i) * a i) * U i j * (b j * star (b j)) := by rw [hca, hcb]; ring
    _ = star (a i) * (a i * U i j * b j) * star (b j) := by ring

private lemma diagEquiv_matConj {N : ℕ} {U V : Matrix (Fin N) (Fin N) ℂ}
    (h : DiagEquiv U V) : DiagEquiv (matConj U) (matConj V) := by
  obtain ⟨a, b, ha, hb, hV⟩ := h
  have ha' := (mem_unitary_diag_iff a).mp ha
  have hb' := (mem_unitary_diag_iff b).mp hb
  refine ⟨fun i => starRingEnd ℂ (a i), fun j => starRingEnd ℂ (b j),
    (mem_unitary_diag_iff _).mpr fun i => by simp [ha' i],
    (mem_unitary_diag_iff _).mpr fun j => by simp [hb' j], ?_⟩
  ext i j
  simp only [matConj, Matrix.map_apply, hV, diag_mul_entry, map_mul]

private lemma unitary_row_normSq {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (i : Fin N) :
    ∑ k : Fin N, Complex.normSq (U i k) = 1 := by
  have h := congr_fun (congr_fun ((Matrix.mem_unitaryGroup_iff.mp hU)) i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, ↓reduceIte,
    Complex.star_def, Complex.mul_conj] at h
  have : ((∑ k : Fin N, Complex.normSq (U i k) : ℝ) : ℂ) = 1 := by push_cast; exact h
  exact_mod_cast this

private lemma unitary_col_normSq {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (j : Fin N) :
    ∑ k : Fin N, Complex.normSq (U k j) = 1 := by
  have h := congr_fun (congr_fun ((Matrix.mem_unitaryGroup_iff'.mp hU)) j) j
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, ↓reduceIte,
    Complex.star_def] at h
  have h' : (∑ k : Fin N, (Complex.normSq (U k j) : ℂ)) = 1 := by
    convert h using 1; refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, Complex.mul_conj]
  have : ((∑ k : Fin N, Complex.normSq (U k j) : ℝ) : ℂ) = 1 := by push_cast; exact h'
  exact_mod_cast this

private lemma unitary_row_orth {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) {i j : Fin N} (hij : i ≠ j) :
    ∑ k : Fin N, U i k * starRingEnd ℂ (U j k) = 0 := by
  have h := congr_fun (congr_fun ((Matrix.mem_unitaryGroup_iff.mp hU)) i) j
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, if_neg hij,
    Complex.star_def] at h
  exact h

private lemma unitary_col_orth {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) {i j : Fin N} (hij : i ≠ j) :
    ∑ k : Fin N, starRingEnd ℂ (U k i) * U k j = 0 := by
  have h := congr_fun (congr_fun ((Matrix.mem_unitaryGroup_iff'.mp hU)) i) j
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, if_neg hij,
    Complex.star_def] at h
  exact h

private lemma unit_phase (z : ℂ) (hz : z ≠ 0) :
    ‖(‖z‖ : ℂ) / z‖ = 1 ∧ ((‖z‖ : ℂ) / z) * z = (‖z‖ : ℂ) := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  refine ⟨?_, div_mul_cancel₀ _ hz⟩
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z), div_self hn]

private lemma unit_ratio {z w : ℂ} (hz : z ≠ 0) (heq : ‖z‖ = ‖w‖) :
    ‖w / z‖ = 1 ∧ (w / z) * z = w := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  exact ⟨by rw [norm_div, ← heq, div_self hn], div_mul_cancel₀ _ hz⟩

-- Part 2: N ≤ 2 converse
private lemma part2 {N : ℕ} (hN : N ≤ 2) (U V : Matrix (Fin N) (Fin N) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hmod : ∀ i j, ‖U i j‖ = ‖V i j‖) : DiagEquiv U V := by
  interval_cases N
  · exact ⟨Fin.elim0, Fin.elim0,
      (mem_unitary_diag_iff _).mpr (fun i => Fin.elim0 i),
      (mem_unitary_diag_iff _).mpr (fun i => Fin.elim0 i),
      by ext i; exact Fin.elim0 i⟩
  · have hU0 : ‖U 0 0‖ = 1 := by
      have := unitary_row_normSq hU 0
      simp only [Fin.sum_univ_one, Complex.normSq_eq_norm_sq] at this
      nlinarith [norm_nonneg (U 0 0)]
    have hU0_ne : U 0 0 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hr := unit_ratio hU0_ne (hmod 0 0)
    refine ⟨fun _ => V 0 0 / U 0 0, fun _ => 1,
      (mem_unitary_diag_iff _).mpr fun _ => hr.1,
      (mem_unitary_diag_iff _).mpr fun _ => by norm_num, ?_⟩
    ext i j; fin_cases i; fin_cases j
    rw [diag_mul_entry]; simp only [Fin.zero_eta, Fin.isValue, hr.2, mul_one]
  · have hUr0 := unitary_row_normSq hU 0
    have hUr1 := unitary_row_normSq hU 1
    have hUc0 := unitary_col_normSq hU 0
    have hUc1 := unitary_col_normSq hU 1
    simp only [Fin.sum_univ_two, Complex.normSq_eq_norm_sq] at hUr0 hUr1 hUc0 hUc1
    have hUorth := unitary_row_orth hU (by decide : (0 : Fin 2) ≠ 1)
    have hVorth := unitary_row_orth hV (by decide : (0 : Fin 2) ≠ 1)
    simp only [Fin.sum_univ_two] at hUorth hVorth
    by_cases h00 : U 0 0 = 0
    · have hV00 : V 0 0 = 0 := norm_eq_zero.mp (by rw [← hmod 0 0, h00, norm_zero])
      have hn01 : ‖U 0 1‖ = 1 := by rw [h00, norm_zero] at hUr0; nlinarith [norm_nonneg (U 0 1)]
      have hn10 : ‖U 1 0‖ = 1 := by rw [h00, norm_zero] at hUc0; nlinarith [norm_nonneg (U 1 0)]
      have hU11 : U 1 1 = 0 := by
        have : ‖U 1 1‖ = 0 := by nlinarith [norm_nonneg (U 1 1)]
        exact norm_eq_zero.mp this
      have hV11 : V 1 1 = 0 := norm_eq_zero.mp (by rw [← hmod 1 1, hU11, norm_zero])
      have hr01 := unit_ratio (norm_ne_zero_iff.mp (by linarith : ‖U 0 1‖ ≠ 0)) (hmod 0 1)
      have hr10 := unit_ratio (norm_ne_zero_iff.mp (by linarith : ‖U 1 0‖ ≠ 0)) (hmod 1 0)
      refine ⟨![1, V 1 0 / U 1 0], ![1, V 0 1 / U 0 1],
        (mem_unitary_diag_iff _).mpr fun i => by
          fin_cases i
          · simp
          · simpa using hr10.1,
        (mem_unitary_diag_iff _).mpr fun j => by
          fin_cases j
          · simp
          · simpa using hr01.1, ?_⟩
      ext i j; fin_cases i <;> fin_cases j
      · simp [h00, hV00]
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, diag_mul_entry,
          Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
        rw [mul_comm]; exact hr01.2.symm
      · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, diag_mul_entry,
          Matrix.cons_val_one, Matrix.cons_val_zero, mul_one]
        exact hr10.2.symm
      · simp [hU11, hV11]
    · by_cases h01 : U 0 1 = 0
      · have hV01 : V 0 1 = 0 := norm_eq_zero.mp (by rw [← hmod 0 1, h01, norm_zero])
        have hn00 : ‖U 0 0‖ = 1 := by rw [h01, norm_zero] at hUr0; nlinarith [norm_nonneg (U 0 0)]
        have hn11 : ‖U 1 1‖ = 1 := by rw [h01, norm_zero] at hUc1; nlinarith [norm_nonneg (U 1 1)]
        have hU10 : U 1 0 = 0 := by
          have : ‖U 1 0‖ = 0 := by nlinarith [norm_nonneg (U 1 0)]
          exact norm_eq_zero.mp this
        have hV10 : V 1 0 = 0 := norm_eq_zero.mp (by rw [← hmod 1 0, hU10, norm_zero])
        have hr00 := unit_ratio h00 (hmod 0 0)
        have hr11 := unit_ratio (norm_ne_zero_iff.mp (by linarith : ‖U 1 1‖ ≠ 0)) (hmod 1 1)
        refine ⟨![V 0 0 / U 0 0, V 1 1 / U 1 1], ![1, 1],
          (mem_unitary_diag_iff _).mpr fun i => by
            fin_cases i
            · simpa using hr00.1
            · simpa using hr11.1,
          (mem_unitary_diag_iff _).mpr fun j => by fin_cases j <;> norm_num, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [diag_mul_entry, h01, hV01, hU10, hV10, hr00.2, hr11.2]
      · -- All 4 entries nonzero!
        have hn10_sq : ‖U 1 0‖ = ‖U 0 1‖ := by nlinarith [norm_nonneg (U 1 0), norm_nonneg (U 0 1)]
        have h10 : U 1 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hn10_sq]; exact norm_ne_zero_iff.mpr h01)
        have hr00 := unit_ratio h00 (hmod 0 0)
        have hr01 := unit_ratio h01 (hmod 0 1)
        have hr10 := unit_ratio h10 (hmod 1 0)
        let b0 := V 0 0 / U 0 0
        let b1 := V 0 1 / U 0 1
        let a1 := (V 1 0 / U 1 0) * starRingEnd ℂ b0
        have hb0_n : ‖b0‖ = 1 := hr00.1
        have hb1_n : ‖b1‖ = 1 := hr01.1
        have ha1_n : ‖a1‖ = 1 := by dsimp only [a1]; rw [norm_mul, hr10.1, Complex.norm_conj, hb0_n, mul_one]
        have hb0_mul : starRingEnd ℂ b0 * b0 = 1 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hb0_n]; norm_num
        have hb1_mul : starRingEnd ℂ b1 * b1 = 1 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hb1_n]; norm_num
        refine ⟨![1, a1], ![b0, b1],
          (mem_unitary_diag_iff _).mpr fun i => by
            fin_cases i
            · simp
            · simpa using ha1_n,
          (mem_unitary_diag_iff _).mpr fun j => by
            fin_cases j
            · simpa using hb0_n
            · simpa using hb1_n, ?_⟩
        ext i j; fin_cases i <;> fin_cases j
        · simp only [Fin.zero_eta, Fin.isValue, diag_mul_entry, Matrix.cons_val_zero,
            one_mul, b0]; rw [mul_comm]; exact hr00.2.symm
        · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, diag_mul_entry,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_mul, b1]
          rw [mul_comm]; exact hr01.2.symm
        · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons,
            diag_mul_entry, a1]
          calc V 1 0 = (V 1 0 / U 1 0) * U 1 0 * (starRingEnd ℂ b0 * b0) := by
                rw [hr10.2, hb0_mul, mul_one]
            _ = (V 1 0 / U 1 0) * starRingEnd ℂ b0 * U 1 0 * b0 := by ring
        · -- Entry (1, 1) from orthogonality of rows 0 and 1
          simp only [Matrix.cons_val_one, Matrix.head_cons, diag_mul_entry]
          have h00' : V 0 0 = U 0 0 * b0 := by rw [mul_comm]; exact hr00.2.symm
          have h01' : V 0 1 = U 0 1 * b1 := by rw [mul_comm]; exact hr01.2.symm
          have h10' : V 1 0 = a1 * U 1 0 * b0 := by
            calc V 1 0 = (V 1 0 / U 1 0) * U 1 0 * (starRingEnd ℂ b0 * b0) := by
                  rw [hr10.2, hb0_mul, mul_one]
              _ = a1 * U 1 0 * b0 := by dsimp only [a1]; ring
          have hconj_eq : starRingEnd ℂ (V 1 1) = starRingEnd ℂ (a1 * U 1 1 * b1) := by
            have hV1 : U 0 1 * b1 * starRingEnd ℂ (V 1 1) = -(U 0 0 * b0 * starRingEnd ℂ (a1 * U 1 0 * b0)) := by
              rw [h00', h01', h10'] at hVorth; linear_combination hVorth
            have hRHS : -(U 0 0 * b0 * starRingEnd ℂ (a1 * U 1 0 * b0)) =
                starRingEnd ℂ a1 * (-(U 0 0 * starRingEnd ℂ (U 1 0))) := by
              simp only [map_mul]
              calc -(U 0 0 * b0 * (starRingEnd ℂ a1 * starRingEnd ℂ (U 1 0) * starRingEnd ℂ b0))
                  = starRingEnd ℂ a1 * (-(U 0 0 * starRingEnd ℂ (U 1 0))) * (starRingEnd ℂ b0 * b0) := by ring
                _ = starRingEnd ℂ a1 * (-(U 0 0 * starRingEnd ℂ (U 1 0))) := by rw [hb0_mul, mul_one]
            have hU1 : -(U 0 0 * starRingEnd ℂ (U 1 0)) = U 0 1 * starRingEnd ℂ (U 1 1) := by
              linear_combination -hUorth
            rw [hRHS, hU1] at hV1
            have hb1_ne : b1 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
            have hV2 : U 0 1 * b1 * starRingEnd ℂ (V 1 1) =
                U 0 1 * b1 * (starRingEnd ℂ a1 * starRingEnd ℂ (U 1 1) * starRingEnd ℂ b1) := by
              calc U 0 1 * b1 * starRingEnd ℂ (V 1 1)
                  = starRingEnd ℂ a1 * (U 0 1 * starRingEnd ℂ (U 1 1)) * 1 := by rw [hV1, mul_one]
                _ = starRingEnd ℂ a1 * (U 0 1 * starRingEnd ℂ (U 1 1)) * (starRingEnd ℂ b1 * b1) := by rw [hb1_mul]
                _ = U 0 1 * b1 * (starRingEnd ℂ a1 * starRingEnd ℂ (U 1 1) * starRingEnd ℂ b1) := by ring
            have := mul_left_cancel₀ (mul_ne_zero h01 hb1_ne) hV2
            simp only [map_mul]; exact this
          have := congr_arg (starRingEnd ℂ) hconj_eq
          simpa using this

-- Triangle rigidity in ℂ: if r1*z1 + r2*z2 = c (r1, r2, c ∈ ℝ, r1 ≠ 0) and |z_i| = |w_i|, then w1 = z1 or w1 = conj z1, with matching w2
private lemma triangle_rigidity {r1 r2 c : ℝ} (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0) (hc0 : c ≠ 0)
    {z1 z2 w1 w2 : ℂ}
    (hz : (r1 : ℂ) * z1 + (r2 : ℂ) * z2 = (c : ℂ))
    (hw : (r1 : ℂ) * w1 + (r2 : ℂ) * w2 = (c : ℂ))
    (hn1 : ‖z1‖ = ‖w1‖) (hn2 : ‖z2‖ = ‖w2‖) :
    (w1 = z1 ∧ w2 = z2) ∨ (w1 = starRingEnd ℂ z1 ∧ w2 = starRingEnd ℂ z2) := by
  have hre_z : r1 * z1.re + r2 * z2.re = c := by
    have := congr_arg Complex.re hz; simpa using this
  have hre_w : r1 * w1.re + r2 * w2.re = c := by
    have := congr_arg Complex.re hw; simpa using this
  have him_z : r1 * z1.im + r2 * z2.im = 0 := by
    have := congr_arg Complex.im hz; simpa using this
  have him_w : r1 * w1.im + r2 * w2.im = 0 := by
    have := congr_arg Complex.im hw; simpa using this
  have hs1 : z1.re ^ 2 + z1.im ^ 2 = w1.re ^ 2 + w1.im ^ 2 := by
    have := congr_arg (· ^ 2) hn1
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this; nlinarith
  have hs2 : z2.re ^ 2 + z2.im ^ 2 = w2.re ^ 2 + w2.im ^ 2 := by
    have := congr_arg (· ^ 2) hn2
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this; nlinarith
  have hre1 : w1.re = z1.re := by
    have e1 : (r2 * z2.re) ^ 2 + (r2 * z2.im) ^ 2 = (r2 * w2.re) ^ 2 + (r2 * w2.im) ^ 2 := by
      calc _ = r2 ^ 2 * (z2.re ^ 2 + z2.im ^ 2) := by ring
        _ = r2 ^ 2 * (w2.re ^ 2 + w2.im ^ 2) := by rw [hs2]
        _ = _ := by ring
    have hz2 : (r2 * z2.re) ^ 2 = (c - r1 * z1.re) ^ 2 := by congr 1; linarith
    have hw2 : (r2 * w2.re) ^ 2 = (c - r1 * w1.re) ^ 2 := by congr 1; linarith
    have hz2i : (r2 * z2.im) ^ 2 = (r1 * z1.im) ^ 2 := by
      have : r2 * z2.im = -(r1 * z1.im) := by linarith
      rw [this]; ring
    have hw2i : (r2 * w2.im) ^ 2 = (r1 * w1.im) ^ 2 := by
      have : r2 * w2.im = -(r1 * w1.im) := by linarith
      rw [this]; ring
    have hsub : 2 * c * r1 * (w1.re - z1.re) = 0 := by
      linear_combination e1 - hz2 + hw2 - hz2i + hw2i - r1 ^ 2 * hs1
    have hne : 2 * c * r1 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hc0) hr1
    have h0 : w1.re - z1.re = 0 := (mul_eq_zero.mp hsub).resolve_left hne
    linarith
  have hre2 : w2.re = z2.re := by
    have h0 : r2 * (w2.re - z2.re) = 0 := by
      linear_combination hre_w - hre_z - r1 * hre1
    linarith [(mul_eq_zero.mp h0).resolve_left hr2]
  have him1_sq : w1.im ^ 2 = z1.im ^ 2 := by
    linear_combination -hs1 - (w1.re + z1.re) * hre1
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him1_sq with him1 | him1
  · left
    have him2 : w2.im = z2.im := by
      have h0 : r2 * (w2.im - z2.im) = 0 := by
        linear_combination him_w - him_z - r1 * him1
      linarith [(mul_eq_zero.mp h0).resolve_left hr2]
    exact ⟨Complex.ext hre1 him1, Complex.ext hre2 him2⟩
  · right
    have him2 : w2.im = -z2.im := by
      have h0 : r2 * (w2.im + z2.im) = 0 := by
        linear_combination him_w + him_z - r1 * him1
      linarith [(mul_eq_zero.mp h0).resolve_left hr2]
    exact ⟨Complex.ext hre1 (by simp [him1]), Complex.ext hre2 (by simp [him2])⟩

-- Dephase a 3x3 matrix with all entries nonzero so row 0 and col 0 are positive reals
private lemma dephase3 {U : Matrix (Fin 3) (Fin 3) ℂ} (hU_nz : ∀ i j, U i j ≠ 0) :
    ∃ u : Matrix (Fin 3) (Fin 3) ℂ, DiagEquiv U u ∧
      (∀ j, u 0 j = (‖U 0 j‖ : ℂ)) ∧
      (∀ i, u i 0 = (‖U i 0‖ : ℂ)) ∧
      (∀ i j, ‖u i j‖ = ‖U i j‖) := by
  let b : Fin 3 → ℂ := fun j => (‖U 0 j‖ : ℂ) / U 0 j
  let a : Fin 3 → ℂ := fun i =>
    if i = 0 then 1 else ((‖U i 0‖ : ℂ) / U i 0) * starRingEnd ℂ (b 0)
  have hb_n : ∀ j, ‖b j‖ = 1 := fun j => (unit_phase (U 0 j) (hU_nz 0 j)).1
  have ha_n : ∀ i, ‖a i‖ = 1 := fun i => by
    dsimp only [a]; split_ifs
    · norm_num
    · rw [norm_mul, (unit_phase (U i 0) (hU_nz i 0)).1, Complex.norm_conj, hb_n 0, mul_one]
  have hb0_m : starRingEnd ℂ (b 0) * b 0 = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hb_n 0]; norm_num
  let u := Matrix.diagonal a * U * Matrix.diagonal b
  refine ⟨u, ⟨a, b, (mem_unitary_diag_iff a).mpr ha_n, (mem_unitary_diag_iff b).mpr hb_n, rfl⟩,
    ?_, ?_, ?_⟩
  · intro j; dsimp only [u]; rw [diag_mul_entry]
    simp only [a, ↓reduceIte, one_mul, b]
    rw [mul_comm]; exact (unit_phase (U 0 j) (hU_nz 0 j)).2
  · intro i; dsimp only [u]; rw [diag_mul_entry]
    by_cases hi : i = 0
    · subst hi; simp only [a, ↓reduceIte, one_mul, b]
      rw [mul_comm]; exact (unit_phase (U 0 0) (hU_nz 0 0)).2
    · simp only [a, if_neg hi]
      calc (((‖U i 0‖ : ℂ) / U i 0) * starRingEnd ℂ (b 0)) * U i 0 * b 0
          = (((‖U i 0‖ : ℂ) / U i 0) * U i 0) * (starRingEnd ℂ (b 0) * b 0) := by ring
        _ = (‖U i 0‖ : ℂ) := by rw [(unit_phase (U i 0) (hU_nz i 0)).2, hb0_m, mul_one]
  · intro i j; dsimp only [u]; rw [diag_mul_entry, norm_mul, norm_mul, ha_n i, hb_n j, one_mul, mul_one]

-- Part 3: exact N = 3 classification (all entries nonzero)
private lemma part3 (U V : Matrix (Fin 3) (Fin 3) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (hmod : ∀ i j, ‖U i j‖ = ‖V i j‖) (hU_nz : ∀ i j, U i j ≠ 0) :
    DiagEquiv U V ∨ DiagEquiv (matConj U) V := by
  have hV_nz : ∀ i j, V i j ≠ 0 := fun i j h =>
    hU_nz i j (norm_eq_zero.mp (by rw [hmod i j, h, norm_zero]))
  obtain ⟨u, hUu, hu_r0, hu_c0, hu_mod⟩ := dephase3 hU_nz
  obtain ⟨v, hVv, hv_r0, hv_c0, hv_mod⟩ := dephase3 hV_nz
  have hu_unit : u ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    obtain ⟨a, b, ha, hb, rfl⟩ := hUu; exact (part1 a b U hU ha hb).1
  have hv_unit : v ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    obtain ⟨a, b, ha, hb, rfl⟩ := hVv; exact (part1 a b V hV ha hb).1
  have hr0_eq : ∀ j, v 0 j = u 0 j := fun j => by rw [hv_r0 j, hu_r0 j, hmod 0 j]
  have hc0_eq : ∀ i, v i 0 = u i 0 := fun i => by rw [hv_c0 i, hu_c0 i, hmod i 0]
  have hn_eq : ∀ i j, ‖u i j‖ = ‖v i j‖ := fun i j => by rw [hu_mod i j, hv_mod i j, hmod i j]
  have hpos : ∀ i j, 0 < ‖U i j‖ := fun i j => norm_pos_iff.mpr (hU_nz i j)
  -- Orthogonality of row 0 with rows 1 and 2, and col 0 with col 1
  have horth_r1_u := unitary_row_orth hu_unit (by decide : (1 : Fin 3) ≠ 0)
  have horth_r1_v := unitary_row_orth hv_unit (by decide : (1 : Fin 3) ≠ 0)
  have horth_r2_u := unitary_row_orth hu_unit (by decide : (2 : Fin 3) ≠ 0)
  have horth_r2_v := unitary_row_orth hv_unit (by decide : (2 : Fin 3) ≠ 0)
  have horth_c1_u := unitary_col_orth hu_unit (by decide : (0 : Fin 3) ≠ 1)
  have horth_c1_v := unitary_col_orth hv_unit (by decide : (0 : Fin 3) ≠ 1)
  simp only [Fin.sum_univ_three, hu_r0, hv_r0, hu_c0, hv_c0, ← hmod, Complex.conj_ofReal] at horth_r1_u horth_r1_v horth_r2_u horth_r2_v horth_c1_u horth_c1_v
  have hrow1_u : (‖U 0 1‖ : ℂ) * u 1 1 + (‖U 0 2‖ : ℂ) * u 1 2 = (-(‖U 1 0‖ * ‖U 0 0‖) : ℝ) := by
    push_cast; linear_combination horth_r1_u
  have hrow1_v : (‖U 0 1‖ : ℂ) * v 1 1 + (‖U 0 2‖ : ℂ) * v 1 2 = (-(‖U 1 0‖ * ‖U 0 0‖) : ℝ) := by
    push_cast; linear_combination horth_r1_v
  have hrow2_u : (‖U 0 1‖ : ℂ) * u 2 1 + (‖U 0 2‖ : ℂ) * u 2 2 = (-(‖U 2 0‖ * ‖U 0 0‖) : ℝ) := by
    push_cast; linear_combination horth_r2_u
  have hrow2_v : (‖U 0 1‖ : ℂ) * v 2 1 + (‖U 0 2‖ : ℂ) * v 2 2 = (-(‖U 2 0‖ * ‖U 0 0‖) : ℝ) := by
    push_cast; linear_combination horth_r2_v
  have ht1 := triangle_rigidity (hpos 0 1).ne' (hpos 0 2).ne'
    (neg_ne_zero.mpr (mul_pos (hpos 1 0) (hpos 0 0)).ne')
    (by exact_mod_cast hrow1_u) (by exact_mod_cast hrow1_v) (hn_eq 1 1) (hn_eq 1 2)
  have ht2 := triangle_rigidity (hpos 0 1).ne' (hpos 0 2).ne'
    (neg_ne_zero.mpr (mul_pos (hpos 2 0) (hpos 0 0)).ne')
    (by exact_mod_cast hrow2_u) (by exact_mod_cast hrow2_v) (hn_eq 2 1) (hn_eq 2 2)
  have him_u : ‖U 1 0‖ * (u 1 1).im + ‖U 2 0‖ * (u 2 1).im = 0 := by
    have := congr_arg Complex.im horth_c1_u; simpa using this
  have him_v : ‖U 1 0‖ * (v 1 1).im + ‖U 2 0‖ * (v 2 1).im = 0 := by
    have := congr_arg Complex.im horth_c1_v; simpa using this
  by_cases him0 : (u 1 1).im = 0
  · left
    have him21 : (u 2 1).im = 0 := by
      have h0 : ‖U 2 0‖ * (u 2 1).im = 0 := by rw [him0, mul_zero, zero_add] at him_u; exact him_u
      exact (mul_eq_zero.mp h0).resolve_left (hpos 2 0).ne'
    have hconj11 : starRingEnd ℂ (u 1 1) = u 1 1 := Complex.ext rfl (by simp [him0])
    have hconj21 : starRingEnd ℂ (u 2 1) = u 2 1 := Complex.ext rfl (by simp [him21])
    have him12 : (u 1 2).im = 0 := by
      have h := congr_arg Complex.im hrow1_u
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, zero_add, him0, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (hpos 0 2).ne'
    have him22 : (u 2 2).im = 0 := by
      have h := congr_arg Complex.im hrow2_u
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, zero_add, him21, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (hpos 0 2).ne'
    have hconj12 : starRingEnd ℂ (u 1 2) = u 1 2 := Complex.ext rfl (by simp [him12])
    have hconj22 : starRingEnd ℂ (u 2 2) = u 2 2 := Complex.ext rfl (by simp [him22])
    have hv_eq_u : v = u := by
      ext i j; fin_cases i <;> fin_cases j
      · exact hr0_eq 0
      · exact hr0_eq 1
      · exact hr0_eq 2
      · exact hc0_eq 1
      · rcases ht1 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact h; exact h.trans hconj11]
      · rcases ht1 with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact h; exact h.trans hconj12]
      · exact hc0_eq 2
      · rcases ht2 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact h; exact h.trans hconj21]
      · rcases ht2 with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact h; exact h.trans hconj22]
    exact diagEquiv_trans hUu (hv_eq_u ▸ diagEquiv_symm hVv)
  · rcases ht1 with ⟨hv11, hv12⟩ | ⟨hv11, hv12⟩
    · left
      have hv21_im : (v 2 1).im = (u 2 1).im := by
        have h1 : (v 1 1).im = (u 1 1).im := congr_arg Complex.im hv11
        have h0 : ‖U 2 0‖ * ((v 2 1).im - (u 2 1).im) = 0 := by
          linear_combination him_v - him_u - ‖U 1 0‖ * h1
        linarith [(mul_eq_zero.mp h0).resolve_left (hpos 2 0).ne']
      have hu21_im_ne : (u 2 1).im ≠ 0 := by
        intro h0; have h1 : ‖U 1 0‖ * (u 1 1).im = 0 := by rw [h0, mul_zero, add_zero] at him_u; exact him_u
        exact him0 ((mul_eq_zero.mp h1).resolve_left (hpos 1 0).ne')
      rcases ht2 with ⟨hv21, hv22⟩ | ⟨hv21, hv22⟩
      · have hv_eq_u : v = u := by
          ext i j; fin_cases i <;> fin_cases j
          · exact hr0_eq 0
          · exact hr0_eq 1
          · exact hr0_eq 2
          · exact hc0_eq 1
          · exact hv11
          · exact hv12
          · exact hc0_eq 2
          · exact hv21
          · exact hv22
        exact diagEquiv_trans hUu (hv_eq_u ▸ diagEquiv_symm hVv)
      · exfalso
        have h := congr_arg Complex.im hv21; simp only [Complex.conj_im] at h; exact hu21_im_ne (by linarith)
    · right
      have hv21_im : (v 2 1).im = -(u 2 1).im := by
        have h1 : (v 1 1).im = -(u 1 1).im := by
          have := congr_arg Complex.im hv11; simpa only [Complex.conj_im] using this
        have h0 : ‖U 2 0‖ * ((v 2 1).im + (u 2 1).im) = 0 := by
          linear_combination him_v + him_u - ‖U 1 0‖ * h1
        linarith [(mul_eq_zero.mp h0).resolve_left (hpos 2 0).ne']
      have hu21_im_ne : (u 2 1).im ≠ 0 := by
        intro h0; have h1 : ‖U 1 0‖ * (u 1 1).im = 0 := by rw [h0, mul_zero, add_zero] at him_u; exact him_u
        exact him0 ((mul_eq_zero.mp h1).resolve_left (hpos 1 0).ne')
      rcases ht2 with ⟨hv21, hv22⟩ | ⟨hv21, hv22⟩
      · exfalso
        have h := congr_arg Complex.im hv21; exact hu21_im_ne (by linarith)
      · have hv_eq_cu : v = matConj u := by
          ext i j; fin_cases i <;> fin_cases j
          · simp [matConj, hv_r0 0, hu_r0 0, hmod 0 0]
          · simp [matConj, hv_r0 1, hu_r0 1, hmod 0 1]
          · simp [matConj, hv_r0 2, hu_r0 2, hmod 0 2]
          · simp [matConj, hv_c0 1, hu_c0 1, hmod 1 0]
          · exact hv11
          · exact hv12
          · simp [matConj, hv_c0 2, hu_c0 2, hmod 2 0]
          · exact hv21
          · exact hv22
        exact diagEquiv_trans (diagEquiv_matConj hUu) (hv_eq_cu ▸ diagEquiv_symm hVv)

-- Gauge-invariant Bargmann 4-cycle product
private def bargmann {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (i0 i1 j0 j1 : Fin N) : ℂ :=
  M i0 j0 * starRingEnd ℂ (M i0 j1) * M i1 j1 * starRingEnd ℂ (M i1 j0)

private lemma bargmann_diagEquiv {N : ℕ} {U V : Matrix (Fin N) (Fin N) ℂ}
    (h : DiagEquiv U V) (i0 i1 j0 j1 : Fin N) :
    bargmann V i0 i1 j0 j1 = bargmann U i0 i1 j0 j1 := by
  obtain ⟨a, b, ha, hb, hV⟩ := h
  have ha' := (mem_unitary_diag_iff a).mp ha
  have hb' := (mem_unitary_diag_iff b).mp hb
  have hca : ∀ i, a i * starRingEnd ℂ (a i) = 1 := fun i => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha' i]; norm_num
  have hcb : ∀ j, b j * starRingEnd ℂ (b j) = 1 := fun j => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hb' j]; norm_num
  dsimp only [bargmann]
  rw [hV, diag_mul_entry, diag_mul_entry, diag_mul_entry, diag_mul_entry]
  simp only [map_mul]
  calc a i0 * U i0 j0 * b j0 *
        (starRingEnd ℂ (a i0) * starRingEnd ℂ (U i0 j1) * starRingEnd ℂ (b j1)) *
        (a i1 * U i1 j1 * b j1) *
        (starRingEnd ℂ (a i1) * starRingEnd ℂ (U i1 j0) * starRingEnd ℂ (b j0))
      = (a i0 * starRingEnd ℂ (a i0)) * (a i1 * starRingEnd ℂ (a i1)) *
        (b j0 * starRingEnd ℂ (b j0)) * (b j1 * starRingEnd ℂ (b j1)) *
        (U i0 j0 * starRingEnd ℂ (U i0 j1) * U i1 j1 * starRingEnd ℂ (U i1 j0)) := by ring
    _ = U i0 j0 * starRingEnd ℂ (U i0 j1) * U i1 j1 * starRingEnd ℂ (U i1 j0) := by
        rw [hca i0, hca i1, hcb j0, hcb j1]; ring

private lemma bargmann_matConj {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (i0 i1 j0 j1 : Fin N) :
    bargmann (matConj U) i0 i1 j0 j1 = starRingEnd ℂ (bargmann U i0 i1 j0 j1) := by
  simp [bargmann, matConj, map_mul]

-- Part 4: 3x3 Fourier matrix F3 and its conjugate are not DiagEquiv
private lemma part4 :
    ∃ U V : Matrix (Fin 3) (Fin 3) ℂ,
      U ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
      V ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
      (∀ i j, ‖U i j‖ = ‖V i j‖) ∧
      ¬ DiagEquiv U V := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hω_norm : ‖ω‖ = 1 := by
    dsimp only [ω]
    rw [show 2 * (Real.pi : ℂ) * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hω_conj : starRingEnd ℂ ω = ω ^ 2 := by
    have hmul : ω * ω ^ 2 = 1 := by
      dsimp only [ω]
      rw [← pow_succ', ← Complex.exp_nat_mul]
      rw [show (3 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 3) = 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_two_pi_mul_I]
    have hmc : ω * starRingEnd ℂ ω = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm]; norm_num
    have hne : ω ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    exact mul_left_cancel₀ hne (hmc.trans hmul.symm)
  have hω_sum : 1 + ω + ω ^ 2 = 0 := by
    have h3 : ω ^ 3 = 1 := by
      dsimp only [ω]; rw [← Complex.exp_nat_mul]
      rw [show (3 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 3) = 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_two_pi_mul_I]
    have hne1 : ω ≠ 1 := by
      intro h
      have him := congr_arg Complex.im h
      dsimp only [ω] at him
      rw [show 2 * (Real.pi : ℂ) * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
      have hpos : 0 < Real.sin (2 * Real.pi / 3) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
      linarith
    exact (mul_eq_zero.mp (by linear_combination h3 : (ω - 1) * (1 + ω + ω ^ 2) = 0)).resolve_left (sub_ne_zero.mpr hne1)
  have hω_im_pos : 0 < ω.im := by
    dsimp only [ω]
    rw [show 2 * (Real.pi : ℂ) * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  let s : ℂ := (1 / Real.sqrt 3 : ℝ)
  have hs_sq : s * s = (1 / 3 : ℂ) := by
    dsimp only [s]; push_cast
    rw [div_mul_div_comm, one_mul, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  let U : Matrix (Fin 3) (Fin 3) ℂ :=
    s • ![![1, 1, 1], ![1, ω, ω ^ 2], ![1, ω ^ 2, ω]]
  let V : Matrix (Fin 3) (Fin 3) ℂ := matConj U
  have hω_mc : ω * starRingEnd ℂ ω = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm]; norm_num
  have hω3 : ω ^ 3 = 1 := by
    have h1 : ω * ω ^ 2 = 1 := by rw [← hω_conj]; exact hω_mc
    simpa [pow_succ'] using h1
  have hω4 : ω ^ 4 = ω := by rw [pow_succ, hω3, one_mul]
  have hω5 : ω ^ 5 = ω ^ 2 := by rw [show 5 = 3 + 2 by decide, pow_add, hω3, one_mul]
  have hω6 : ω ^ 6 = 1 := by rw [show 6 = 3 + 3 by decide, pow_add, hω3, one_mul]
  have hω2_eq : ω ^ 2 = -1 - ω := by linear_combination hω_sum
  have hU_ent : ∀ r c : Fin 3, U r c =
      s * (![![1, 1, 1], ![1, ω, ω ^ 2], ![1, ω ^ 2, ω]] : Matrix (Fin 3) (Fin 3) ℂ) r c :=
    fun _ _ => rfl
  have hcs : starRingEnd ℂ s = s := Complex.conj_ofReal _
  have hs2 : s ^ 2 = 1 / 3 := by rw [sq, hs_sq]
  have hU_unit : U ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, Complex.star_def,
      Fin.sum_univ_three, hU_ent, map_mul, hcs, map_one, map_pow, hω_conj]
    have hωa : (1 / 3 : ℂ) + 1 / 3 * ω + 1 / 3 * ω ^ 2 = 0 := by linear_combination (1 / 3 : ℂ) * hω_sum
    have hωb : (1 / 3 : ℂ) + 1 / 3 * ω ^ 2 + 1 / 3 * ω = 0 := by linear_combination (1 / 3 : ℂ) * hω_sum
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte,
        (by decide : (0 : Fin 3) ≠ 1), (by decide : (0 : Fin 3) ≠ 2),
        (by decide : (1 : Fin 3) ≠ 0), (by decide : (1 : Fin 3) ≠ 2),
        (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        map_one, map_pow, hω_conj, mul_one] <;>
      (ring_nf; simp only [hω6, hω5, hω4, hω3, hs2]; first | exact hωa | exact hωb | norm_num)
  have hV_unit : V ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff] at hU_unit ⊢
    ext i j
    have hij := congr_arg (starRingEnd ℂ) (congr_fun (congr_fun hU_unit i) j)
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, map_sum, map_mul,
      Complex.star_def, V, matConj, Matrix.map_apply, RingHomCompTriple.comp_apply,
      RingHom.id_apply] at hij ⊢
    have hrhs : starRingEnd ℂ (if i = j then (1 : ℂ) else 0) = if i = j then 1 else 0 := by
      split_ifs <;> simp
    rw [hrhs] at hij
    exact hij
  refine ⟨U, V, hU_unit, hV_unit, fun i j => by simp [V, matConj], ?_⟩
  intro hEq
  have hb := bargmann_diagEquiv hEq 0 1 0 1
  rw [show V = matConj U from rfl, bargmann_matConj] at hb
  have hI : bargmann U 0 1 0 1 = (1 / 9 : ℂ) * ω := by
    have h00 : U 0 0 = s := by simp [hU_ent]
    have h01 : U 0 1 = s := by simp [hU_ent]
    have h10 : U 1 0 = s := by simp [hU_ent]
    have h11 : U 1 1 = s * ω := by simp [hU_ent]
    dsimp only [bargmann]; rw [h00, h01, h10, h11, hcs]
    calc s * s * (s * ω) * s = (s * s) * (s * s) * ω := by ring
      _ = (1 / 9 : ℂ) * ω := by rw [hs_sq]; ring
  rw [hI] at hb
  have hc9 : starRingEnd ℂ (1 / 9 : ℂ) = 1 / 9 := by
    rw [show (1 / 9 : ℂ) = ((1 / 9 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  have him := congr_arg Complex.im hb
  rw [map_mul, hc9] at him
  have him1 : ((1 / 9 : ℂ) * ω).im = (1 / 9 : ℝ) * ω.im := by
    rw [show (1 / 9 : ℂ) = ((1 / 9 : ℝ) : ℂ) by norm_num, Complex.mul_im]; simp
  have him2 : ((1 / 9 : ℂ) * starRingEnd ℂ ω).im = -(1 / 9 : ℝ) * ω.im := by
    rw [show (1 / 9 : ℂ) = ((1 / 9 : ℝ) : ℂ) by norm_num, Complex.mul_im]; simp
  rw [him1, him2] at him
  linarith

-- Part 5: explicit 1-parameter family F4(θ)
private lemma part5 :
    (∀ θ : ℝ, F4 θ ∈ Matrix.unitaryGroup (Fin 4) ℂ ∧ ∀ i j, ‖F4 θ i j‖ = (1 / 2 : ℝ)) ∧
    (∀ θ₁ θ₂ : ℝ, θ₁ ∈ Set.Icc 0 (Real.pi / 2) → θ₂ ∈ Set.Icc 0 (Real.pi / 2) → θ₁ ≠ θ₂ →
      ¬ DiagEquiv (F4 θ₁) (F4 θ₂) ∧ ¬ DiagEquiv (matConj (F4 θ₁)) (F4 θ₂)) := by
  constructor
  · intro θ
    let w : ℂ := Complex.I * Complex.exp (Complex.I * (θ : ℂ))
    have hw_n : ‖w‖ = 1 := by
      dsimp only [w]
      rw [norm_mul, Complex.norm_I, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hw_mc : w * starRingEnd ℂ w = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw_n]; norm_num
    constructor
    · rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      have hF4_ent : ∀ r c : Fin 4, F4 θ r c =
          (1 / 2 : ℂ) * (![![1, 1, 1, 1], ![1, w, -1, -w], ![1, -1, 1, -1], ![1, -w, -1, w]] : Matrix (Fin 4) (Fin 4) ℂ) r c :=
        fun _ _ => rfl
      have hc2 : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, Complex.star_def,
        Fin.sum_univ_four, hF4_ent, map_mul, hc2]
      have h1_mc : (1 / 2 : ℂ) + w * starRingEnd ℂ w * (1 / 2) = 1 := by rw [hw_mc]; norm_num
      have h0_mc : (1 / 2 : ℂ) + w * starRingEnd ℂ w * (-1 / 2) = 0 := by rw [hw_mc]; norm_num
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte,
          (by decide : (0 : Fin 4) ≠ 1), (by decide : (0 : Fin 4) ≠ 2), (by decide : (0 : Fin 4) ≠ 3),
          (by decide : (1 : Fin 4) ≠ 0), (by decide : (1 : Fin 4) ≠ 2), (by decide : (1 : Fin 4) ≠ 3),
          (by decide : (2 : Fin 4) ≠ 0), (by decide : (2 : Fin 4) ≠ 1), (by decide : (2 : Fin 4) ≠ 3),
          (by decide : (3 : Fin 4) ≠ 0), (by decide : (3 : Fin 4) ≠ 1), (by decide : (3 : Fin 4) ≠ 2),
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, map_one, map_neg] <;>
        (ring_nf; first | done | exact h1_mc | exact h0_mc)
    · intro i j
      have hF4_ent : ∀ r c : Fin 4, F4 θ r c =
          (1 / 2 : ℂ) * (![![1, 1, 1, 1], ![1, w, -1, -w], ![1, -1, 1, -1], ![1, -w, -1, w]] : Matrix (Fin 4) (Fin 4) ℂ) r c :=
        fun _ _ => rfl
      rw [hF4_ent, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
          Matrix.tail_cons, norm_one, norm_neg, hw_n, mul_one]
  · intro θ₁ θ₂ h1 h2 hne
    have hI_val : ∀ θ : ℝ, bargmann (F4 θ) 0 1 0 1 =
        (1 / 16 : ℂ) * (-(Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ)) := by
      intro θ
      have h00 : F4 θ 0 0 = 1 / 2 := by simp [F4]
      have h01 : F4 θ 0 1 = 1 / 2 := by simp [F4]
      have h10 : F4 θ 1 0 = 1 / 2 := by simp [F4]
      have h11 : F4 θ 1 1 = (1 / 2 : ℂ) * (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) := by simp [F4]
      dsimp only [bargmann]; rw [h00, h01, h10, h11]
      have hc : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
      rw [hc]
      have hw : Complex.I * Complex.exp (Complex.I * (θ : ℂ)) =
          -(Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ) := by
        rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, mul_add]
        rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (Real.sin θ : ℂ) * hI2
      rw [hw]; ring
    constructor
    · intro hEq
      have hb := bargmann_diagEquiv hEq 0 1 0 1
      rw [hI_val θ₁, hI_val θ₂] at hb
      have hre := congr_arg Complex.re hb
      have hre_f : ∀ θ : ℝ, ((1 / 16 : ℂ) * (-(Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ))).re =
          -(1 / 16 : ℝ) * Real.sin θ := fun θ => by
        rw [show (1 / 16 : ℂ) = ((1 / 16 : ℝ) : ℂ) by norm_num, Complex.mul_re]; simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
      rw [hre_f θ₁, hre_f θ₂] at hre
      have hsin : Real.sin θ₁ = Real.sin θ₂ := by linarith
      exact hne (Real.strictMonoOn_sin.injOn (by exact ⟨by linarith [h1.1, Real.pi_pos], h1.2⟩)
        (by exact ⟨by linarith [h2.1, Real.pi_pos], h2.2⟩) hsin)
    · intro hEq
      have hb := bargmann_diagEquiv hEq 0 1 0 1
      rw [bargmann_matConj, hI_val θ₁, hI_val θ₂] at hb
      have him := congr_arg Complex.im hb
      have him_f : ∀ θ : ℝ, ((1 / 16 : ℂ) * (-(Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ))).im =
          (1 / 16 : ℝ) * Real.cos θ := fun θ => by
        rw [show (1 / 16 : ℂ) = ((1 / 16 : ℝ) : ℂ) by norm_num, Complex.mul_im]; simp only [Complex.sub_im, Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
      rw [Complex.conj_im, him_f θ₁, him_f θ₂] at him
      have hcos_sum : Real.cos θ₁ + Real.cos θ₂ = 0 := by linarith
      have hc1 : 0 ≤ Real.cos θ₁ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [h1.1, Real.pi_pos], h1.2⟩
      have hc2 : 0 ≤ Real.cos θ₂ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [h2.1, Real.pi_pos], h2.2⟩
      have hcos1 : Real.cos θ₁ = 0 := by linarith
      have hcos2 : Real.cos θ₂ = 0 := by linarith
      have hθ1 : θ₁ = Real.pi / 2 :=
        Real.strictAntiOn_cos.injOn ⟨h1.1, by linarith [h1.2, Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by rw [hcos1, Real.cos_pi_div_two])
      have hθ2 : θ₂ = Real.pi / 2 :=
        Real.strictAntiOn_cos.injOn ⟨h2.1, by linarith [h2.2, Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by rw [hcos2, Real.cos_pi_div_two])
      exact hne (hθ1.trans hθ2.symm)

end OMA.P_mo_202874_c2

theorem OMA.solution : type_of% @OMA.S_mo_202874_c2.main := by
  open OMA.S_mo_202874_c2 OMA.P_mo_202874_c2 in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ a b U hU ha hb => part1 a b U hU ha hb
  · exact fun _ hN U V hU hV hmod => part2 hN U V hU hV hmod
  · exact fun U V hU hV hmod hnz => part3 U V hU hV hmod hnz
  · exact part4
  · exact part5
