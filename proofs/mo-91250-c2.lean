import OMAStatements.S_mo_91250_c2

namespace OMA.P_mo_91250_c2
open Matrix Finset OMA.S_mo_91250_c2

lemma hadamard_ineq (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    M.det ^ 2 ≤ ∏ i, ∑ j, M i j ^ 2 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨by simp⟩
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let v := fun i => WithLp.toLp 2 (M i)
  have h := b.toBasis.orientation.abs_volumeForm_apply_le v
  rw [b.toBasis.orientation.volumeForm_robust b rfl, show b.toBasis.det v = M.det by
    rw [Module.Basis.det_apply, ← det_transpose]; congr 1] at h
  simpa [← prod_pow, EuclideanSpace.norm_sq_eq, v] using pow_le_pow_left₀ (abs_nonneg _) h 2

def border {k : ℕ} (C : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  Fin.cons 1 fun i => Fin.cons 1 fun j => 1 - 2 * C i j

lemma border_det {k : ℕ} (C : Matrix (Fin k) (Fin k) ℝ) :
    (border C).det = (-2) ^ k * C.det := by
  let B : Matrix (Fin (k+1)) (Fin (k+1)) ℝ := Fin.cons 1 fun i => Fin.cons 0 fun j => -2 * C i j
  refine (det_eq_of_forall_row_eq_smul_add_const (B := B) (Fin.cons 0 1) 0 rfl fun i j => ?_).trans ?_
  · induction i using Fin.cases <;> induction j using Fin.cases <;> simp [border, B] <;> ring
  rw [det_succ_column_zero, Fin.sum_univ_succ,
    show B.submatrix (Fin.succAbove 0) Fin.succ = (-2 : ℝ) • C from rfl, det_smul]
  simp [B]

lemma sub_bound {n k : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (i0 j0 : Fin n) (M : ℝ) (hM : 0 ≤ M)
    (hP : ∀ i j, (1 - 2 * P i j) ^ 2 = 1 + if i = i0 ∧ j = j0 then M else 0)
    (r c : Fin k → Fin n) (hr : Function.Injective r) (hc : Function.Injective c) :
    4 ^ k * (P.submatrix r c).det ^ 2 ≤ (k+1 : ℝ) ^ k * (k+1+M) := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, (k+1) * t = k+1+M := ⟨_, mul_div_cancel₀ _ (by positivity)⟩
  have ht1 : 1 ≤ t := by nlinarith
  have row : ∀ i, ∑ j, border (P.submatrix r c) i.succ j ^ 2 ≤ (k+1) * if r i = i0 then t else 1 := by
    intro i
    have : ∑ j, (if c j = j0 then M else 0) ≤ M := by
      rw [← sum_image (f := fun x => if x = j0 then M else 0) hc.injOn, sum_ite_eq']
      split_ifs <;> linarith
    simp only [border, Fin.cons_succ, Fin.sum_univ_succ, Fin.cons_zero, submatrix_apply, hP, ite_and,
      sum_add_distrib]
    split_ifs <;> simp [ht] <;> linarith
  have h := hadamard_ineq _ (border (P.submatrix r c))
  rw [border_det, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Fin.prod_univ_succ,
    show ∑ j, border (P.submatrix r c) 0 j ^ 2 = k+1 by simp [border]] at h
  norm_num at h
  refine h.trans ((mul_le_mul_of_nonneg_left (prod_le_prod
    (fun i _ => sum_nonneg fun j _ => sq_nonneg _) fun i _ => row i) (by positivity)).trans ?_)
  rw [prod_mul_distrib, ← prod_image (f := fun x => if x = i0 then t else 1) hr.injOn, prod_ite_eq',
    prod_const, card_fin, ← ht, mul_left_comm]
  gcongr
  split_ifs <;> linarith

lemma had {m n : ℕ} (hn : 2 ^ m = n + 1) (h3 : 3 ≤ n) : ∃ H : Matrix (Fin (n+1)) (Fin (n+1)) ℝ,
    (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H * H = ((n:ℝ)+1) • 1 ∧ (∀ j, H 0 j = 1) ∧
    (∀ i, H i 0 = 1) ∧ ∃ i j : Fin n, H i.succ j.succ = 1 ∧ H j.succ i.succ = 1 := by
  let e : Fin (n+1) ≃ (Fin m → Fin 2) := (finCongr hn.symm).trans finFunctionFinEquiv.symm
  have h0 : e 0 = 0 := by ext; simp [e]
  let H : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j => (-1) ^ ∑ t, (e i t : ℕ) * e j t
  refine ⟨H, fun _ _ => neg_one_pow_eq_or .., ?_, by simp [H, h0], by simp [H, h0],
    ⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
  · ext i j
    have p : ∀ a c : Fin 2, ∑ b : Fin 2, (-1:ℝ)^((a:ℕ)*b) * (-1)^((b:ℕ)*c) = if a = c then 2 else 0 := by
      norm_num [Fin.forall_fin_two, Fin.sum_univ_two]
    rw [Matrix.mul_apply]
    simp only [H, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    rw [show (n:ℝ)+1 = 2^m by exact_mod_cast hn.symm,
      e.sum_comp fun y => ∏ t, (-1:ℝ)^((e i t : ℕ) * y t) * (-1)^((y t : ℕ) * e j t),
      ← Fintype.prod_sum fun t (b : Fin 2) => (-1:ℝ)^((e i t : ℕ) * b) * (-1)^((b:ℕ) * e j t)]
    simp [p, prod_ite_zero, ← funext_iff, one_apply]
  · constructor <;> (simp only [H]; rw [sum_eq_zero, pow_zero]; rintro ⟨_|t, _⟩ _ <;>
      simp [e, pow_succ', ← Nat.div_div_eq_div_mul])

lemma num (M : ℝ) (hM : 0 ≤ M) : ∃ N0 : ℕ, ∀ k n : ℕ, N0 ≤ n → 1 ≤ k → k < n →
    ((k+1 : ℝ)^k * (k+1+M))^n < ((n:ℝ)+1) ^ ((n+1)*k) := by
  obtain ⟨N0, hN0⟩ := exists_nat_ge ((8*M+8)*(9*M+8))
  refine ⟨N0, fun k n hn hk hkn => ?_⟩
  have hN := hN0.trans (Nat.cast_le.2 hn)
  have hk' : (1:ℝ) ≤ k := mod_cast hk
  have hkn' : (k:ℝ) + 1 ≤ n := mod_cast hkn
  refine (Real.log_lt_log_iff (by positivity) (by positivity)).1 ?_
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  generalize hq : (k:ℝ)+1 = q
  have hq2 : 2 ≤ q := by linarith
  have hn0 : (0:ℝ) < n := by linarith
  by_cases hs : q < 8*M+8
  · have h1 := Real.log_lt_log (by positivity) (show q * (q+M) < n+1 by
      nlinarith [mul_le_mul hs.le (show q+M ≤ 9*M+8 by linarith) (by positivity) (by positivity)])
    rw [Real.log_mul (by positivity) (by positivity)] at h1
    have h2 : 0 ≤ Real.log (q+M) := Real.log_nonneg (by linarith)
    have h3 : 0 ≤ Real.log (n+1) := Real.log_nonneg (by linarith)
    nlinarith [mul_lt_mul_of_pos_left h1 (show (0:ℝ) < n*k by positivity),
      mul_nonneg (mul_nonneg hn0.le (sub_nonneg.2 hk')) h2, mul_nonneg (show (0:ℝ) ≤ k by positivity) h3]
  · push Not at hs
    have L : ∀ x y : ℝ, 0 < x → 0 < y → Real.log y - Real.log x ≤ y/x - 1 := fun x y hx hy =>
      Real.log_div hy.ne' hx.ne' ▸ Real.log_le_sub_one_of_pos (div_pos hy hx)
    have l1 := L 2 q two_pos (by positivity)
    have l2 := L q (q+M) (by positivity) (by positivity)
    rw [add_div, div_self (by positivity), add_sub_cancel_left] at l2
    have l3 := mul_le_mul_of_nonneg_left (L (n+1) q (by positivity) (by positivity))
      (show (0:ℝ) ≤ n+1 by positivity)
    rw [mul_sub_one, mul_div_cancel₀ _ (by positivity)] at l3
    have l4 : (n:ℝ) * (M/q) < ((n:ℝ)+1-q) * (q/4) := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ (n+1-q)*q by nlinarith) (show 0 ≤ q by positivity),
        mul_le_mul_of_nonneg_left hs hn0.le, mul_nonneg hn0.le hM]
    have l5 : q/4 ≤ k - Real.log q := by
      have := Real.log_two_lt_d9
      linarith
    subst q
    nlinarith [mul_le_mul_of_nonneg_left l2 hn0.le,
      mul_le_mul_of_nonneg_left l5 (show (0:ℝ) ≤ n-k by linarith),
      mul_le_mul_of_nonneg_left l3 (show (0:ℝ) ≤ k by positivity)]

lemma family (b : ℝ) (hb : 1 ≤ b) : ∃ n : ℕ, 0 < n ∧ ∃ A B : Matrix (Fin n) (Fin n) ℝ,
    (∀ i j, A i j = 0 ∨ A i j = 1) ∧ (∀ i j, B i j = 0 ∨ B i j = b) ∧ ¬ HasLargeSubmatrix A B := by
  obtain ⟨M, hM⟩ : ∃ M, M = (2*b-1)^2 - 1 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by nlinarith
  obtain ⟨N0, hN0⟩ := num M hM0
  obtain ⟨N1, hN1⟩ := exists_nat_gt b
  have hN : 1 < N1 := by exact_mod_cast hb.trans_lt hN1
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ (N0 + N1 + 2) = n + 1 := Nat.exists_eq_succ_of_ne_zero (by positivity)
  have hbig : N0 + N1 + 2 < n + 1 := hn ▸ Nat.lt_two_pow_self
  obtain ⟨H, h1, h2, h3, h4, i1, j1, h5, h6⟩ := had hn (by omega)
  have hbN : b < (n:ℝ) + 1 := hN1.trans (by exact_mod_cast (by omega : N1 < n + 1))
  let A : Matrix (Fin n) (Fin n) ℝ := fun i j => (1 - H i.succ j.succ) / 2
  let B : Matrix (Fin n) (Fin n) ℝ := fun i j => if i = i1 ∧ j = j1 then b else 0
  have hA : ∀ i j, A i j = 0 ∨ A i j = 1 := fun i j => by
    rcases h1 i.succ j.succ with a | a <;> norm_num [A, a]
  have hB : ∀ i j, B i j = 0 ∨ B i j = b := fun i j => by simp only [B]; split_ifs <;> simp
  have bA : border A = H := by
    ext i j
    induction i using Fin.cases <;> induction j using Fin.cases <;> simp [border, A, h3, h4] <;> ring
  have dH : H.det ^ 2 = ((n:ℝ)+1) ^ (n+1) := by simpa [← sq] using congrArg det h2
  have dA : 4 ^ n * A.det ^ 2 = ((n:ℝ)+1) ^ (n+1) := by
    rw [← dH, ← bA, border_det, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  have dP : (A + B).det = A.det * (1 - 2 * b / (n+1)) := by
    have e := congrArg det (show border (A + B) = H.updateRow i1.succ (H i1.succ + (-2*b) • Pi.single j1.succ 1) by
      rw [← bA]
      ext i j
      rw [updateRow_apply]
      induction i using Fin.cases <;> induction j using Fin.cases <;>
        simp [border, Pi.single_apply, (Fin.succ_ne_zero _).symm]
      simp only [B]
      split_ifs <;> simp_all <;> ring)
    rw [border_det, det_updateRow_add, det_updateRow_smul, updateRow_eq_self, ← adjugate_apply] at e
    have adj : ((n:ℝ)+1) * H.adjugate j1.succ i1.succ = H.det := by
      have := congrArg (H * ·) H.mul_adjugate
      rw [← Matrix.mul_assoc, h2, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at this
      simpa [h6] using congrFun₂ this j1.succ i1.succ
    refine mul_left_cancel₀ (pow_ne_zero n (show (-2:ℝ) ≠ 0 by norm_num)) ?_
    rw [e, ← mul_assoc, ← border_det, bA, ← adj]
    field_simp
    ring
  refine ⟨n, by omega, A, B, hA, hB, ?_⟩
  rintro ⟨k, hk, r, c, hr, hc, hle⟩
  rcases (show k ≤ n by simpa using Fintype.card_le_of_injective r hr).eq_or_lt with rfl | hlt
  · have hX : 0 < |A.det| := abs_pos.2 fun h =>
      (pow_pos (show (0:ℝ) < k+1 by positivity) (k+1)).ne (by simpa [h] using dA)
    rw [Real.rpow_le_rpow_iff (abs_nonneg _) (abs_nonneg _) (by positivity)] at hle
    replace hle := hle.trans_eq (abs_det_submatrix_equiv_equiv
      (.ofBijective r (Finite.injective_iff_bijective.1 hr))
      (.ofBijective c (Finite.injective_iff_bijective.1 hc)) (A + B))
    rw [dP, abs_mul] at hle
    have : |1 - 2 * b / ((k:ℝ)+1)| < 1 := by
      have : 0 < b / ((k:ℝ)+1) := by positivity
      have : b / ((k:ℝ)+1) < 1 := (div_lt_one (by positivity)).2 hbN
      rw [mul_div_assoc, abs_lt]; constructor <;> linarith
    exact hle.not_gt (mul_lt_of_lt_one_right hX this)
  · have hP : ∀ i j, (1 - 2 * (A + B) i j) ^ 2 = 1 + if i = i1 ∧ j = j1 then M else 0 := by
      intro i j
      rw [Matrix.add_apply]
      simp only [B]
      split_ifs with h
      · rw [h.1, h.2]
        simp only [A, h5, hM]
        ring
      · rcases hA i j with h | h <;> norm_num [h]
    have g := pow_le_pow_left₀ (by positivity) hle (n*k)
    rw [pow_mul, one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) (by omega), mul_comm, pow_mul,
      one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) hk.ne'] at g
    have gs := pow_le_pow_left₀ (by positivity) (sub_bound (A + B) i1 j1 M hM0 hP r c hr hc) n
    have gn := hN0 k n (by omega) hk hlt
    have g2 := pow_le_pow_left₀ (by positivity) g 2
    rw [pow_right_comm, sq_abs, pow_right_comm _ n, sq_abs] at g2
    refine gn.not_ge (le_trans ?_ gs)
    rw [pow_mul, ← dA, mul_pow, mul_pow, pow_right_comm]
    gcongr

end OMA.P_mo_91250_c2

open OMA.S_mo_91250_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_91250_c2.main := by
  refine ⟨fun K hK hcl => ?_, fun hcl => ?_⟩
  · obtain ⟨n, hn, A, B, hA, hB, hno⟩ := OMA.P_mo_91250_c2.family (K + 1) (by linarith)
    refine hno (hcl n hn A B ?_ ?_ fun i j hne r s => ?_)
    · intro i j; rcases hA i j with h | h <;> rw [h]; norm_num
    · intro i j; rcases hB i j with h | h <;> rw [h]; linarith
    rw [(hB i j).resolve_left hne]
    rcases hA r s with h | h <;> rw [h] <;> linarith
  · obtain ⟨n, hn, A, B, hA, hB, hno⟩ := OMA.P_mo_91250_c2.family 2 one_le_two
    refine hno (hcl n hn A B hA fun i j => ?_)
    rcases hB i j with h | h <;> rw [h]
    exacts [⟨le_rfl, 0, by simp⟩, ⟨zero_le_two, 1, by simp⟩]
