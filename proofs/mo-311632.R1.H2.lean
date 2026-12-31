import OMAReductions.R_mo_311632_R1
import Mathlib

namespace OMA.P_mo_311632_R1_H2

open Polynomial Finset Matrix

private lemma hadamard_sq {D : ℕ} (W : Matrix (Fin D) (Fin D) ℂ) :
    ‖W.det‖ ^ 2 ≤ ∏ i : Fin D, ∑ j : Fin D, ‖W i j‖ ^ 2 := by
  by_cases hzero : ∃ i : Fin D, ∑ j : Fin D, ‖W i j‖ ^ 2 = 0
  · obtain ⟨i0, hi0⟩ := hzero
    have hrow : W i0 = 0 := by
      ext j
      have hle : ‖W i0 j‖ ^ 2 ≤ 0 := by
        rw [← hi0]
        exact Finset.single_le_sum (f := fun k => ‖W i0 k‖ ^ 2)
          (fun k _ => sq_nonneg _) (Finset.mem_univ j)
      have hsq : ‖W i0 j‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hdet : W.det = 0 := Matrix.det_eq_zero_of_row_eq_zero i0 (fun j => congrFun hrow j)
    rw [hdet, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  push Not at hzero
  have hpos : ∀ i : Fin D, 0 < ∑ j : Fin D, ‖W i j‖ ^ 2 := fun i =>
    lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _) (Ne.symm (hzero i))
  let s : Fin D → ℝ := fun i => Real.sqrt (∑ j : Fin D, ‖W i j‖ ^ 2)
  have hs_pos : ∀ i : Fin D, 0 < s i := fun i => Real.sqrt_pos.mpr (hpos i)
  have hs_sq : ∀ i : Fin D, (s i) ^ 2 = ∑ j : Fin D, ‖W i j‖ ^ 2 := fun i =>
    Real.sq_sqrt (hpos i).le
  let U : Matrix (Fin D) (Fin D) ℂ := Matrix.of fun i j => W i j / (s i : ℂ)
  have hWU : W = Matrix.diagonal (fun i => (s i : ℂ)) * U := by
    ext i j
    simp only [Matrix.diagonal_mul, U, Matrix.of_apply]
    have hne : (s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs_pos i).ne'
    field_simp [hne]
  have hdet_eq : ‖W.det‖ ^ 2 = (∏ i : Fin D, ∑ j : Fin D, ‖W i j‖ ^ 2) * ‖U.det‖ ^ 2 := by
    conv_lhs => rw [hWU]
    rw [Matrix.det_mul, Matrix.det_diagonal, norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (hs_pos i).le, hs_sq i]
  rw [hdet_eq]
  suffices hU : ‖U.det‖ ^ 2 ≤ 1 by
    calc (∏ i : Fin D, ∑ j : Fin D, ‖W i j‖ ^ 2) * ‖U.det‖ ^ 2
        ≤ (∏ i : Fin D, ∑ j : Fin D, ‖W i j‖ ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hU (Finset.prod_nonneg fun i _ => (hpos i).le)
      _ = ∏ i : Fin D, ∑ j : Fin D, ‖W i j‖ ^ 2 := mul_one _
  have hH : (U * Uᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self U
  have hdetH : (U * Uᴴ).det = ((‖U.det‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.mul_conj',
      Complex.ofReal_pow]
  have hdet_eig : ‖U.det‖ ^ 2 = ∏ i : Fin D, hH.eigenvalues i := by
    have h1 : ((‖U.det‖ ^ 2 : ℝ) : ℂ) = ((∏ i : Fin D, hH.eigenvalues i : ℝ) : ℂ) := by
      rw [← hdetH, hH.det_eq_prod_eigenvalues]
      push_cast
      rfl
    exact Complex.ofReal_injective h1
  have hrowU : ∀ i : Fin D, ∑ j : Fin D, ‖U i j‖ ^ 2 = 1 := by
    intro i
    have h1 : ∑ j : Fin D, ‖U i j‖ ^ 2 = (∑ j : Fin D, ‖W i j‖ ^ 2) / (s i) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [U, Matrix.of_apply, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (hs_pos i).le, div_pow]
    rw [h1, hs_sq i, div_self (hpos i).ne']
  have htr_eig : ∑ i : Fin D, hH.eigenvalues i = (D : ℝ) := by
    have htrC : (U * Uᴴ).trace = ((D : ℝ) : ℂ) := by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      have hdiag : ∀ i : Fin D, ∑ j : Fin D, U i j * (starRingEnd ℂ) (U i j) = (1 : ℂ) := by
        intro i
        have h2 : ∑ j : Fin D, U i j * (starRingEnd ℂ) (U i j) =
            ((∑ j : Fin D, ‖U i j‖ ^ 2 : ℝ) : ℂ) := by
          push_cast
          refine Finset.sum_congr rfl fun j _ => ?_
          exact Complex.mul_conj' (U i j)
        rw [h2, hrowU i]
        norm_num
      simp [hdiag]
    have h2 : ((∑ i : Fin D, hH.eigenvalues i : ℝ) : ℂ) = ((D : ℝ) : ℂ) := by
      rw [← htrC, hH.trace_eq_sum_eigenvalues]
      push_cast
      rfl
    exact Complex.ofReal_injective h2
  rw [hdet_eig]
  calc ∏ i : Fin D, hH.eigenvalues i
      ≤ ∏ i : Fin D, Real.exp (hH.eigenvalues i - 1) :=
        Finset.prod_le_prod
          (fun i _ => Matrix.eigenvalues_self_mul_conjTranspose_nonneg U i)
          (fun i _ => by linarith [Real.add_one_le_exp (hH.eigenvalues i - 1)])
    _ = Real.exp (∑ i : Fin D, (hH.eigenvalues i - 1)) := (Real.exp_sum _ _).symm
    _ = Real.exp 0 := by
        rw [Finset.sum_sub_distrib, htr_eig]
        simp
    _ = 1 := Real.exp_zero

private noncomputable def l2sq (Q : ℂ[X]) : ℝ :=
  ∑ k ∈ Q.support, ‖Q.coeff k‖ ^ 2

private lemma l2sq_eq_sum_range (Q : ℂ[X]) {N : ℕ} (hN : Q.natDegree < N) :
    l2sq Q = ∑ k ∈ Finset.range N, ‖Q.coeff k‖ ^ 2 := by
  unfold l2sq
  refine Finset.sum_subset (fun k hk => ?_) (fun k _ hk => ?_)
  · exact Finset.mem_range.mpr (lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp k hk) hN)
  · simp [Polynomial.notMem_support_iff.mp hk]

private lemma norm_sq_flip_diff (a u v : ℂ) :
    ‖u - a * v‖ ^ 2 - ‖star a * u - v‖ ^ 2 = (1 - ‖a‖ ^ 2) * (‖u‖ ^ 2 - ‖v‖ ^ 2) := by
  have h1 : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  simp only [h1, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma l2sq_flip (a : ℂ) (Q : ℂ[X]) :
    l2sq ((X - C a) * Q) = l2sq ((C (star a) * X - 1) * Q) := by
  set N := Q.natDegree + 2
  have h1 : ((X - C a) * Q).natDegree < N + 1 := by
    have hle := Polynomial.natDegree_mul_le (p := X - C a) (q := Q)
    have hX : (X - C a).natDegree ≤ 1 := by
      refine Polynomial.natDegree_sub_le_iff_left (by simp) |>.mpr ?_
      simp
    omega
  have h2 : ((C (star a) * X - 1) * Q).natDegree < N + 1 := by
    have hle := Polynomial.natDegree_mul_le (p := C (star a) * X - 1) (q := Q)
    have hX : (C (star a) * X - 1).natDegree ≤ 1 := by
      refine Polynomial.natDegree_sub_le_iff_left (by simp) |>.mpr ?_
      exact (Polynomial.natDegree_mul_le).trans (by simp)
    omega
  rw [l2sq_eq_sum_range _ h1, l2sq_eq_sum_range _ h2]
  have hc1_0 : ((X - C a) * Q).coeff 0 = -(a * Q.coeff 0) := by
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero,
      zero_mul, zero_sub, Polynomial.coeff_C_mul]
  have hc2_0 : ((C (star a) * X - 1) * Q).coeff 0 = -Q.coeff 0 := by
    rw [sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul,
      Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul, mul_zero, zero_sub]
  have hc1_s : ∀ k, ((X - C a) * Q).coeff (k + 1) = Q.coeff k - a * Q.coeff (k + 1) := by
    intro k
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
  have hc2_s : ∀ k, ((C (star a) * X - 1) * Q).coeff (k + 1) =
      star a * Q.coeff k - Q.coeff (k + 1) := by
    intro k
    rw [sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul]
  have hdiff :
      (∑ k ∈ Finset.range (N + 1), ‖((X - C a) * Q).coeff k‖ ^ 2) -
      (∑ k ∈ Finset.range (N + 1), ‖((C (star a) * X - 1) * Q).coeff k‖ ^ 2) = 0 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_range_succ']
    simp only [hc1_0, hc2_0, hc1_s, hc2_s, norm_neg, norm_mul, mul_pow]
    have htele :
        ∑ k ∈ Finset.range N, (‖Q.coeff k - a * Q.coeff (k + 1)‖ ^ 2 -
          ‖star a * Q.coeff k - Q.coeff (k + 1)‖ ^ 2) =
        (1 - ‖a‖ ^ 2) * (‖Q.coeff 0‖ ^ 2 - ‖Q.coeff N‖ ^ 2) := by
      simp_rw [norm_sq_flip_diff, ← Finset.mul_sum]
      congr 1
      clear h1 h2 hc1_0 hc2_0 hc1_s hc2_s
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    rw [htele]
    have hQN : Q.coeff N = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hQN, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    ring
  linarith

private noncomputable def flipFactor (a : ℂ) : ℂ[X] :=
  if 1 < ‖a‖ then C (star a) * X - 1 else X - C a

private lemma l2sq_flipFactor (a : ℂ) (Q : ℂ[X]) :
    l2sq ((X - C a) * Q) = l2sq (flipFactor a * Q) := by
  unfold flipFactor
  split_ifs with h
  · exact l2sq_flip a Q
  · rfl

private lemma l2sq_mul_prod_flip (s : Multiset ℂ) :
    ∀ Q : ℂ[X], l2sq (Q * (s.map fun a => X - C a).prod) =
      l2sq (Q * (s.map flipFactor).prod) := by
  induction s using Multiset.induction with
  | empty => intro Q; simp
  | cons a s ih =>
    intro Q
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have hL : Q * ((X - C a) * (s.map fun x => X - C x).prod) =
        (X - C a) * (Q * (s.map fun x => X - C x).prod) := by ring
    have hM : flipFactor a * (Q * (s.map fun x => X - C x).prod) =
        (Q * flipFactor a) * (s.map fun x => X - C x).prod := by ring
    have hR : (Q * flipFactor a) * (s.map flipFactor).prod =
        Q * (flipFactor a * (s.map flipFactor).prod) := by ring
    rw [hL, l2sq_flipFactor a, hM, ih (Q * flipFactor a), hR]

private lemma flipFactor_leadingCoeff_norm (a : ℂ) :
    ‖(flipFactor a).leadingCoeff‖ = max 1 ‖a‖ := by
  unfold flipFactor
  split_ifs with h
  · have hne : star a ≠ 0 := by
      intro hz
      have h0 : ‖a‖ = 0 := by simpa [hz] using (norm_star a).symm
      linarith
    have hdeg1 : (C (star a) * X).natDegree = 1 := Polynomial.natDegree_C_mul_X _ hne
    have hlc : (C (star a) * X - 1).leadingCoeff = star a := by
      rw [Polynomial.leadingCoeff_sub_of_degree_lt]
      · rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X,
          mul_one]
      · rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree (by
          intro hz
          have := congrArg Polynomial.natDegree hz
          rw [hdeg1, Polynomial.natDegree_zero] at this
          omega), hdeg1]
        norm_num
    rw [hlc, norm_star, max_eq_right h.le]
  · have hlc : (X - C a).leadingCoeff = 1 := (Polynomial.monic_X_sub_C a).leadingCoeff
    rw [hlc, norm_one, max_eq_left (not_lt.mp h)]

private lemma leadingCoeff_norm_prod_flip (s : Multiset ℂ) :
    ‖(s.map flipFactor).prod.leadingCoeff‖ = (s.map fun a => max 1 ‖a‖).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.leadingCoeff_mul, norm_mul,
      flipFactor_leadingCoeff_norm, ih]

private lemma leadingCoeff_sq_le_l2sq (Q : ℂ[X]) :
    ‖Q.leadingCoeff‖ ^ 2 ≤ l2sq Q := by
  by_cases hQ : Q = 0
  · simp [hQ, l2sq]
  · have hmem : Q.natDegree ∈ Q.support := Polynomial.natDegree_mem_support_of_nonzero hQ
    rw [Polynomial.leadingCoeff, l2sq]
    exact Finset.single_le_sum (f := fun k => ‖Q.coeff k‖ ^ 2) (fun k _ => sq_nonneg _) hmem

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma mahler_le_l1 (P : ℤ[X]) :
    |(P.leadingCoeff : ℝ)| * ((P.map (Int.castRingHom ℂ)).roots.map fun a => max 1 ‖a‖).prod ≤
      OMA.S_mo_311632.l1 P := by
  set Pc : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hdeg : Pc.natDegree = P.natDegree := Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
  have hlc : Pc.leadingCoeff = (P.leadingCoeff : ℂ) := by
    rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, hdeg, Polynomial.coeff_map]
    simp
  have hsplit : Pc.Splits := IsAlgClosed.splits Pc
  have hcard : Pc.roots.card = Pc.natDegree := hsplit.natDegree_eq_card_roots.symm
  have hfac : Pc = C Pc.leadingCoeff * (Pc.roots.map fun a => X - C a).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard).symm
  set Q : ℂ[X] := C Pc.leadingCoeff * (Pc.roots.map flipFactor).prod
  have hl2_eq : l2sq Pc = l2sq Q := by
    conv_lhs => rw [hfac]
    exact l2sq_mul_prod_flip Pc.roots (C Pc.leadingCoeff)
  have hQ_lc : ‖Q.leadingCoeff‖ = |(P.leadingCoeff : ℝ)| * (Pc.roots.map fun a => max 1 ‖a‖).prod := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, norm_mul,
      leadingCoeff_norm_prod_flip, hlc, Complex.norm_intCast]
  have hl2_le : l2sq Pc ≤ (OMA.S_mo_311632.l1 P) ^ 2 := by
    have hsup : Pc.support = P.support := by
      ext k
      simp [Pc, Polynomial.mem_support_iff, Polynomial.coeff_map]
    have hsum_eq : l2sq Pc = ∑ k ∈ P.support, |(P.coeff k : ℝ)| ^ 2 := by
      unfold l2sq
      rw [hsup]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Pc, Polynomial.coeff_map]
    have hl1_eq : OMA.S_mo_311632.l1 P = ∑ k ∈ P.support, |(P.coeff k : ℝ)| := by
      unfold OMA.S_mo_311632.l1
      push_cast
      rfl
    rw [hsum_eq, hl1_eq]
    exact sum_sq_le_sq_sum P.support (fun k => |(P.coeff k : ℝ)|) (fun k _ => abs_nonneg _)
  have hsq : (|(P.leadingCoeff : ℝ)| * (Pc.roots.map fun a => max 1 ‖a‖).prod) ^ 2 ≤
      (OMA.S_mo_311632.l1 P) ^ 2 := by
    calc (|(P.leadingCoeff : ℝ)| * (Pc.roots.map fun a => max 1 ‖a‖).prod) ^ 2
        = ‖Q.leadingCoeff‖ ^ 2 := by rw [hQ_lc]
      _ ≤ l2sq Q := leadingCoeff_sq_le_l2sq Q
      _ = l2sq Pc := hl2_eq.symm
      _ ≤ (OMA.S_mo_311632.l1 P) ^ 2 := hl2_le
  have hl1_nonneg : 0 ≤ OMA.S_mo_311632.l1 P := by
    unfold OMA.S_mo_311632.l1
    exact_mod_cast Finset.sum_nonneg fun k _ => abs_nonneg (P.coeff k)
  have hm_nonneg : 0 ≤ |(P.leadingCoeff : ℝ)| * (Pc.roots.map fun a => max 1 ‖a‖).prod :=
    mul_nonneg (abs_nonneg _) (Multiset.prod_nonneg fun x hx => by
      obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
      exact le_trans zero_le_one (le_max_left 1 ‖a‖))
  nlinarith

private lemma prod_offdiag_eq_det_vandermonde_sq {D : ℕ} (α : Fin D → ℂ) :
    ∏ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin D × Fin D)).filter (fun p => p.1 ≠ p.2),
      ‖α p.1 - α p.2‖ = ‖(Matrix.vandermonde α).det‖ ^ 2 := by
  have hpart :
      ((Finset.univ ×ˢ Finset.univ : Finset (Fin D × Fin D)).filter (fun p => p.1 ≠ p.2)) =
      ((Finset.univ ×ˢ Finset.univ : Finset (Fin D × Fin D)).filter (fun p => p.1 < p.2)) ∪
      ((Finset.univ ×ˢ Finset.univ : Finset (Fin D × Fin D)).filter (fun p => p.2 < p.1)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_union]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint
      ((Finset.univ ×ˢ Finset.univ : Finset (Fin D × Fin D)).filter (fun p => p.1 < p.2))
      ((Finset.univ ×ˢ Finset.univ : Finset (Fin D × Fin D)).filter (fun p => p.2 < p.1)) := by
    rw [Finset.disjoint_filter]
    intro ⟨i, j⟩ _ h1 h2
    exact lt_asymm h1 h2
  rw [hpart, Finset.prod_union hdisj]
  have hswap :
      ∏ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin D × Fin D)).filter (fun p => p.2 < p.1),
        ‖α p.1 - α p.2‖ =
      ∏ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin D × Fin D)).filter (fun p => p.1 < p.2),
        ‖α p.1 - α p.2‖ := by
    refine Finset.prod_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h ⊢
      exact h
    · intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ h
      simp only [Prod.mk.injEq] at h
      ext <;> simp [h]
    · intro ⟨i, j⟩ h
      refine ⟨(j, i), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h ⊢
      exact h
    · intro ⟨i, j⟩ _
      exact norm_sub_rev (α i) (α j)
  rw [hswap, ← sq]
  congr 1
  rw [Matrix.det_vandermonde, norm_prod]
  simp_rw [norm_prod]
  have h1 :
      ∏ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin D × Fin D)).filter (fun p => p.1 < p.2),
        ‖α p.1 - α p.2‖ =
      ∏ i : Fin D, ∏ j ∈ Finset.Ioi i, ‖α j - α i‖ := by
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun p _ => (⟨p.1, p.2⟩ : Σ _ : Fin D, Fin D)) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h
      simp [Finset.mem_sigma, Finset.mem_Ioi, h]
    · intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ h
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      ext <;> simp [h]
    · intro ⟨i, j⟩ h
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at h
      exact ⟨(i, j), by simp [h], rfl⟩
    · intro ⟨i, j⟩ _
      exact norm_sub_rev (α i) (α j)
  exact h1

private lemma one_le_l1 {P : ℤ[X]} (hP : P ≠ 0) : (1 : ℝ) ≤ OMA.S_mo_311632.l1 P := by
  have hint : (1 : ℤ) ≤ P.support.sum (fun i => |P.coeff i|) := by
    obtain ⟨i, hi⟩ := Polynomial.nonempty_support_iff.mpr hP
    have hne : P.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
    have h1 : (1 : ℤ) ≤ |P.coeff i| := by
      rcases lt_or_gt_of_ne hne with h | h
      · rw [abs_of_neg h]; omega
      · rw [abs_of_pos h]; omega
    exact le_trans h1 (Finset.single_le_sum (fun j _ => abs_nonneg (P.coeff j)) hi)
  unfold OMA.S_mo_311632.l1
  exact_mod_cast hint

end OMA.P_mo_311632_R1_H2

theorem OMA.solution : OMA.R_mo_311632_R1.H2 := by
  refine ⟨2, fun P hP hD hnd => ?_⟩
  set D := P.natDegree
  set Pc : Polynomial ℂ := P.map (Int.castRingHom ℂ)
  have hdeg : Pc.natDegree = D := Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
  have hsplit : Pc.Splits := IsAlgClosed.splits Pc
  have hcard_roots : Pc.roots.card = D := by
    rw [← hdeg]
    exact hsplit.natDegree_eq_card_roots.symm
  set S : Finset ℂ := Pc.roots.toFinset
  have hS_val : S.val = Pc.roots := by
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]
  have hS_card : S.card = D := by
    rw [Finset.card, hS_val, hcard_roots]
  let e : Fin D ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
  let α : Fin D → ℂ := fun i => (e i).val
  have hα_inj : Function.Injective α := fun i j h => e.injective (Subtype.ext h)
  have hprod_S :
      ∏ p ∈ (S ×ˢ S).filter (fun p => p.1 ≠ p.2), ‖p.1 - p.2‖ =
        ‖(Matrix.vandermonde α).det‖ ^ 2 := by
    rw [← OMA.P_mo_311632_R1_H2.prod_offdiag_eq_det_vandermonde_sq α]
    refine (Finset.prod_bij (fun p _ => (α p.1, α p.2)) ?_ ?_ ?_ ?_).symm
    · intro ⟨i, j⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨(e i).property, (e j).property⟩, fun heq => h (hα_inj heq)⟩
    · intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (hα_inj h.1) (hα_inj h.2)
    · intro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_product] at h
      refine ⟨(e.symm ⟨a, h.1.1⟩, e.symm ⟨b, h.1.2⟩), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        intro heq
        have := congrArg (fun x => (e x).val) heq
        simp only [Equiv.apply_symm_apply] at this
        exact h.2 this
      · simp [α]
    · intro ⟨i, j⟩ _
      rfl
  let r : Fin D → ℝ := fun i => max 1 ‖α i‖
  have hr_ge1 : ∀ i : Fin D, 1 ≤ r i := fun i => le_max_left 1 ‖α i‖
  have hr_pos : ∀ i : Fin D, 0 < r i := fun i => lt_of_lt_of_le zero_lt_one (hr_ge1 i)
  let V : Matrix (Fin D) (Fin D) ℂ := Matrix.vandermonde α
  let W : Matrix (Fin D) (Fin D) ℂ := Matrix.of fun i j => V i j / (r i : ℂ) ^ (D - 1)
  have hVW : V = Matrix.diagonal (fun i => (r i : ℂ) ^ (D - 1)) * W := by
    ext i j
    simp only [Matrix.diagonal_mul, W, Matrix.of_apply]
    have hne : (r i : ℂ) ^ (D - 1) ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hr_pos i).ne')
    field_simp [hne]
  have hW_entry : ∀ i j : Fin D, ‖W i j‖ ≤ 1 := by
    intro i j
    simp only [W, V, Matrix.of_apply, Matrix.vandermonde_apply, norm_div, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (hr_pos i).le]
    rw [div_le_one (pow_pos (hr_pos i) _)]
    calc ‖α i‖ ^ (j : ℕ)
        ≤ (r i) ^ (j : ℕ) := pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖α i‖) _
      _ ≤ (r i) ^ (D - 1) := pow_le_pow_right₀ (hr_ge1 i) (Nat.le_sub_one_of_lt j.isLt)
  have hW_det : ‖W.det‖ ^ 2 ≤ (D : ℝ) ^ D := by
    calc ‖W.det‖ ^ 2
        ≤ ∏ i : Fin D, ∑ j : Fin D, ‖W i j‖ ^ 2 := OMA.P_mo_311632_R1_H2.hadamard_sq W
      _ ≤ ∏ _i : Fin D, ∑ _j : Fin D, (1 : ℝ) := by
          refine Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) ?_
          intro i _
          refine Finset.sum_le_sum fun j _ => ?_
          have h1 := hW_entry i j
          have h0 := norm_nonneg (W i j)
          nlinarith
      _ = (D : ℝ) ^ D := by simp
  have hV_det : ‖V.det‖ ^ 2 ≤ (∏ i : Fin D, r i) ^ (2 * D - 2) * (D : ℝ) ^ D := by
    have h1 : ‖V.det‖ ^ 2 = (∏ i : Fin D, r i) ^ (2 * (D - 1)) * ‖W.det‖ ^ 2 := by
      rw [hVW, Matrix.det_mul, Matrix.det_diagonal, norm_mul, mul_pow, norm_prod,
        ← Finset.prod_pow, ← Finset.prod_pow]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (hr_pos i).le, ← pow_mul, mul_comm]
    have h2 : 2 * (D - 1) = 2 * D - 2 := by omega
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hW_det
      (pow_nonneg (Finset.prod_nonneg fun i _ => (hr_pos i).le) _)
  have hprod_r : ∏ i : Fin D, r i = (Pc.roots.map fun a => max 1 ‖a‖).prod := by
    rw [← hS_val]
    calc ∏ i : Fin D, r i
        = ∏ x : S, max 1 ‖x.val‖ := Fintype.prod_equiv e _ (fun x : S => max 1 ‖x.val‖) (fun _ => rfl)
      _ = ∏ a ∈ S, max 1 ‖a‖ := Finset.prod_coe_sort S (fun a => max 1 ‖a‖)
      _ = (S.val.map fun a => max 1 ‖a‖).prod := rfl
  have hdisc_pos : 0 < OMA.S_mo_311632.absDisc P := by
    unfold OMA.S_mo_311632.absDisc
    have hlc_pos : 0 < |(P.leadingCoeff : ℝ)| :=
      abs_pos.mpr (Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP))
    refine mul_pos (pow_pos hlc_pos _) (Finset.prod_pos fun p hp => ?_)
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hl1_ge1 : (1 : ℝ) ≤ OMA.S_mo_311632.l1 P := OMA.P_mo_311632_R1_H2.one_le_l1 hP
  have hl1_pos : 0 < OMA.S_mo_311632.l1 P := lt_of_lt_of_le zero_lt_one hl1_ge1
  have hM_le : |(P.leadingCoeff : ℝ)| * (∏ i : Fin D, r i) ≤ OMA.S_mo_311632.l1 P := by
    rw [hprod_r]
    exact OMA.P_mo_311632_R1_H2.mahler_le_l1 P
  have hdisc_le : OMA.S_mo_311632.absDisc P ≤ (OMA.S_mo_311632.l1 P) ^ (2 * D) * (D : ℝ) ^ D := by
    unfold OMA.S_mo_311632.absDisc
    change |(P.leadingCoeff : ℝ)| ^ (2 * D - 2) *
      ∏ p ∈ (S ×ˢ S).filter (fun p => p.1 ≠ p.2), ‖p.1 - p.2‖ ≤ _
    rw [hprod_S]
    calc |(P.leadingCoeff : ℝ)| ^ (2 * D - 2) * ‖V.det‖ ^ 2
        ≤ |(P.leadingCoeff : ℝ)| ^ (2 * D - 2) *
            ((∏ i : Fin D, r i) ^ (2 * D - 2) * (D : ℝ) ^ D) :=
          mul_le_mul_of_nonneg_left hV_det (pow_nonneg (abs_nonneg _) _)
      _ = (|(P.leadingCoeff : ℝ)| * ∏ i : Fin D, r i) ^ (2 * D - 2) * (D : ℝ) ^ D := by
          rw [mul_pow, mul_assoc]
      _ ≤ (OMA.S_mo_311632.l1 P) ^ (2 * D - 2) * (D : ℝ) ^ D := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg D) _)
          exact pow_le_pow_left₀
            (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun i _ => (hr_pos i).le))
            hM_le _
      _ ≤ (OMA.S_mo_311632.l1 P) ^ (2 * D) * (D : ℝ) ^ D := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg D) _)
          exact pow_le_pow_right₀ hl1_ge1 (by omega)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hlog : Real.log (OMA.S_mo_311632.absDisc P) ≤
      (2 * (D : ℝ)) * Real.log (OMA.S_mo_311632.l1 P) + (D : ℝ) * Real.log (D : ℝ) := by
    have h1 := Real.log_le_log hdisc_pos hdisc_le
    rw [Real.log_mul (pow_pos hl1_pos _).ne' (pow_pos hD_pos _).ne',
      Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  unfold OMA.S_mo_311632.d
  change (1 / (D : ℝ)) * Real.log (OMA.S_mo_311632.absDisc P) - Real.log (D : ℝ) ≤
    2 * Real.log (OMA.S_mo_311632.l1 P)
  have hmul : (1 / (D : ℝ)) * Real.log (OMA.S_mo_311632.absDisc P) ≤
      2 * Real.log (OMA.S_mo_311632.l1 P) + Real.log (D : ℝ) := by
    rw [one_div, inv_mul_le_iff₀ hD_pos]
    linarith
  linarith
