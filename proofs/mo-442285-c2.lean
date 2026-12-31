import OMAStatements.S_mo_442285_c2

namespace OMA
section poly
open Finset Polynomial OMA.S_mo_442285_c2

/-- `p` has degree at most `n` with coefficient one there. -/
def Mo (p : ℚ[X]) (n : ℕ) : Prop := p.natDegree ≤ n ∧ p.coeff n = 1

lemma Mo.mul {p q : ℚ[X]} {m n : ℕ} (hp : Mo p m) (hq : Mo q n) : Mo (p * q) (m + n) :=
  ⟨natDegree_mul_le.trans (add_le_add hp.1 hq.1), by
    rw [coeff_mul_add_eq_of_natDegree_le hp.1 hq.1, hp.2, hq.2, one_mul]⟩

lemma Mo.sub {p q : ℚ[X]} {n : ℕ} (hp : Mo p n) (hq : q.natDegree < n) : Mo (p - q) n :=
  ⟨(natDegree_sub_le _ _).trans (max_le hp.1 hq.le), by
    rw [coeff_sub, hp.2, coeff_eq_zero_of_natDegree_lt hq, sub_zero]⟩

lemma Mo_one : Mo 1 0 := ⟨by simp, by simp⟩
lemma Mo_X2 : Mo (X - C 2) 1 := ⟨by simp, by simp [coeff_X]⟩
lemma Mo_X (j : ℕ) : Mo (X ^ j) j := ⟨by simp, by simp⟩

noncomputable def uu : ℕ → ℚ[X]
  | 0 => 0
  | 1 => 1
  | j + 2 => (X - C 2) * uu (j + 1) - uu j

noncomputable def vv : ℕ → ℚ[X]
  | 0 => C 2
  | 1 => X - C 2
  | j + 2 => (X - C 2) * vv (j + 1) - vv j

noncomputable def ww (k : ℕ) : ℕ → ℚ[X]
  | 0 => 0
  | 1 => 1
  | a + 2 => vv k * ww k (a + 1) - ww k a

lemma uu_vv : ∀ k s : ℕ, uu (s + 2 * k) + uu s = vv k * uu (s + k)
  | 0, s => by
    simp only [mul_zero, add_zero, vv]
    rw [show (C 2 : ℚ[X]) = 2 from map_ofNat _ _]; ring
  | 1, s => by simp only [vv, uu]; ring
  | k + 2, s => by
    have h1 := uu_vv (k + 1) (s + 1)
    have h2 := uu_vv k (s + 2)
    rw [show s + 1 + 2 * (k + 1) = s + 2 * k + 3 by ring, show s + 1 + (k + 1) = s + k + 2 by ring] at h1
    rw [show s + 2 + 2 * k = s + 2 * k + 2 by ring, show s + 2 + k = s + k + 2 by ring] at h2
    rw [show s + 2 * (k + 2) = s + 2 * k + 2 + 2 by ring, show s + (k + 2) = s + k + 2 by ring, vv,
      show uu (s + 2 * k + 2 + 2) = (X - C 2) * uu (s + 2 * k + 3) - uu (s + 2 * k + 2) from rfl]
    have h3 : uu (s + 2) = (X - C 2) * uu (s + 1) - uu s := rfl
    linear_combination (X - C 2) * h1 - h2 + h3

lemma uu_ww (k : ℕ) : ∀ a : ℕ, uu (k * a) = uu k * ww k a
  | 0 => by simp [uu, ww]
  | 1 => by simp [ww]
  | a + 2 => by
    have h1 := uu_ww k (a + 1)
    have h2 := uu_ww k a
    have h3 := uu_vv k (k * a)
    rw [show k * a + 2 * k = k * (a + 2) by ring, show k * a + k = k * (a + 1) by ring, h1, h2] at h3
    rw [ww]
    linear_combination h3

lemma uu_Mo : ∀ j : ℕ, Mo (uu (j + 1)) j
  | 0 => Mo_one
  | 1 => by
    have : uu (1 + 1) = X - C 2 := by simp [uu]
    rw [this]; exact Mo_X2
  | j + 2 => by
    have h1 := uu_Mo (j + 1)
    have h2 := uu_Mo j
    have := (Mo_X2.mul h1).sub (q := uu (j + 1)) (h2.1.trans_lt (by omega))
    rw [show 1 + (j + 1) = j + 2 by ring] at this
    exact this

lemma vv_Mo : ∀ j : ℕ, Mo (vv (j + 1)) (j + 1)
  | 0 => Mo_X2
  | 1 => by
    have := (Mo_X2.mul Mo_X2).sub (q := C 2) (by simp)
    exact this
  | j + 2 => by
    have h1 := vv_Mo (j + 1)
    have h2 := vv_Mo j
    have := (Mo_X2.mul h1).sub (q := vv (j + 1)) (h2.1.trans_lt (by omega))
    rw [show 1 + (j + 1 + 1) = j + 2 + 1 by ring] at this
    exact this

lemma ww_Mo (k : ℕ) (hk : 0 < k) : ∀ a : ℕ, Mo (ww k (a + 1)) (k * a)
  | 0 => Mo_one
  | 1 => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have : ww (j + 1) (1 + 1) = vv (j + 1) := by simp [ww]
    rw [this, mul_one]; exact vv_Mo j
  | a + 2 => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have h1 := ww_Mo (j + 1) hk (a + 1)
    have h2 := ww_Mo (j + 1) hk a
    have := ((vv_Mo j).mul h1).sub (q := ww (j + 1) (a + 1)) (h2.1.trans_lt (by nlinarith))
    rw [show j + 1 + (j + 1) * (a + 1) = (j + 1) * (a + 2) by ring] at this
    exact this

lemma vv_zero : ∀ j : ℕ, (vv j).eval 0 = 2 * (-1) ^ j
  | 0 => by simp [vv]
  | 1 => by simp [vv]
  | j + 2 => by
    rw [vv, eval_sub, eval_mul, vv_zero (j + 1), vv_zero j]
    simp [pow_succ]; ring

lemma ww_zero (k : ℕ) : ∀ a : ℕ, (ww k a).eval 0 = a * (-1) ^ (k * (a + 1))
  | 0 => by simp [ww]
  | 1 => by simp [ww, pow_mul']
  | a + 2 => by
    have e : ((-1 : ℚ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
    rw [ww, eval_sub, eval_mul, ww_zero k (a + 1), ww_zero k a, vv_zero,
      show k * (a + 2 + 1) = k * (a + 1) + k + k by ring, show k * (a + 1 + 1) = k * (a + 1) + k by ring]
    simp only [pow_add]
    push_cast
    linear_combination (a * (-1 : ℚ) ^ (k * (a + 1))) * e

/-- The Catalan functional. -/
noncomputable def La : ℚ[X] →ₗ[ℚ] ℚ :=
  (Polynomial.basisMonomials ℚ).constr ℚ (fun t => catalanConvolution 1 (t + 1))

lemma La_X (t : ℕ) : La (X ^ t) = catalanConvolution 1 (t + 1) := by
  have := (Polynomial.basisMonomials ℚ).constr_basis ℚ (fun t => catalanConvolution 1 (t + 1)) t
  simp only [coe_basisMonomials, monomial_one_right_eq_X_pow] at this
  exact this

lemma cc_eq (k t : ℕ) : catalanConvolution k (t + 1)
    = ((2 * t + 1).choose (t + k) : ℚ) - ((2 * t + 1).choose (t + k + 1) : ℚ) := by
  unfold catalanConvolution
  by_cases h : k = 0
  · subst h
    rw [if_pos rfl, if_neg (Nat.succ_ne_zero t), Nat.choose_symm_half]
    simp
  · rw [if_neg h, if_neg (Nat.succ_ne_zero t), show 2 * (t + 1) - 1 = 2 * t + 1 by omega,
      show t + 1 + k - 1 = t + k by omega, show t + 1 + k = t + k + 1 by ring]

lemma cc_rec (k t : ℕ) : catalanConvolution (k + 1) (t + 2)
    = catalanConvolution (k + 2) (t + 1) + 2 * catalanConvolution (k + 1) (t + 1)
      + catalanConvolution k (t + 1) := by
  rw [show t + 2 = t + 1 + 1 by ring, cc_eq, cc_eq, cc_eq, cc_eq]
  have p : ∀ j, ((2 * (t + 1) + 1).choose (j + 2) : ℚ) = (2 * t + 1).choose j
      + 2 * (2 * t + 1).choose (j + 1) + (2 * t + 1).choose (j + 2) := fun j => by
    rw [show 2 * (t + 1) + 1 = 2 * t + 1 + 1 + 1 by ring]
    generalize 2 * t + 1 = M
    rw [Nat.choose_succ_succ' (M + 1) (j + 1), Nat.choose_succ_succ' M j,
      Nat.choose_succ_succ' M (j + 1)]
    push_cast; ring
  rw [show t + 1 + (k + 1) = t + k + 2 by ring, show t + k + 2 + 1 = t + k + 1 + 2 by ring, p, p,
    show t + (k + 2) = t + k + 2 by ring, show t + (k + 1) = t + k + 1 by ring]
  ring

lemma La_uu : ∀ k t : ℕ, La (uu k * X ^ t) = catalanConvolution k (t + 1)
  | 0, t => by simp [uu, catalanConvolution]
  | 1, t => by rw [uu, one_mul, La_X]
  | k + 2, t => by
    have h1 := La_uu (k + 1) (t + 1)
    have h2 := La_uu (k + 1) t
    have h3 := La_uu k t
    have e : uu (k + 2) * X ^ t = uu (k + 1) * X ^ (t + 1) - (2 : ℚ) • (uu (k + 1) * X ^ t)
        - uu k * X ^ t := by
      rw [uu, smul_eq_C_mul]; ring
    rw [e, map_sub, map_sub, map_smul, h1, h2, h3, cc_rec, smul_eq_mul]
    ring

lemma La_top (j : ℕ) (g : ℚ[X]) (hg : g.natDegree ≤ j) : La (uu (j + 1) * g) = g.coeff j := by
  conv_lhs => rw [g.as_sum_range' (j + 1) (Nat.lt_succ_of_le hg)]
  rw [mul_sum, map_sum, sum_range_succ, sum_eq_zero, zero_add]
  · rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, mul_comm _ (C _), mul_assoc, ← smul_eq_C_mul,
      map_smul, La_uu, cc_eq, show j + (j + 1) = 2 * j + 1 by ring, Nat.choose_self,
      Nat.choose_succ_self]
    simp
  · intro t ht
    have := mem_range.1 ht
    rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, mul_comm _ (C _), mul_assoc, ← smul_eq_C_mul,
      map_smul, La_uu, cc_eq, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma La_low (j : ℕ) (g : ℚ[X]) (hg : g.natDegree < j) : La (uu (j + 1) * g) = 0 := by
  rw [La_top j g hg.le, coeff_eq_zero_of_natDegree_lt hg]
end poly
section dets
open Finset Polynomial Matrix OMA.S_mo_442285_c2

lemma sign_rev (k : ℕ) : ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k)) : ℤ) : ℚ)
    = (-1) ^ (k.choose 2) := by
  have h1 := Matrix.det_permute (Fin.revPerm : Equiv.Perm (Fin k))
    (Matrix.vandermonde fun i : Fin k => ((i : ℕ) : ℚ))
  have h2 : (Matrix.vandermonde fun i : Fin k => ((i : ℕ) : ℚ)).submatrix (Fin.revPerm) id
      = Matrix.vandermonde fun i : Fin k => ((Fin.rev i : ℕ) : ℚ) := rfl
  rw [h2, Matrix.det_vandermonde, Matrix.det_vandermonde] at h1
  have h3 : ∏ i : Fin k, ∏ j ∈ Ioi i, (((Fin.rev j : ℕ) : ℚ) - ((Fin.rev i : ℕ) : ℚ))
      = (-1) ^ (k.choose 2) * ∏ i : Fin k, ∏ j ∈ Ioi i, (((j : ℕ) : ℚ) - ((i : ℕ) : ℚ)) := by
    have e : ∀ i : Fin k, ∏ j ∈ Ioi i, (((Fin.rev j : ℕ) : ℚ) - ((Fin.rev i : ℕ) : ℚ))
        = (-1) ^ (k - 1 - i) * ∏ j ∈ Ioi i, (((j : ℕ) : ℚ) - ((i : ℕ) : ℚ)) := by
      intro i
      rw [← Fin.card_Ioi i, ← prod_const, ← prod_mul_distrib]
      refine prod_congr rfl fun j _ => ?_
      have hi := i.2
      have hj := j.2
      rw [Fin.val_rev, Fin.val_rev, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    rw [prod_congr rfl fun i _ => e i, prod_mul_distrib, prod_pow_eq_pow_sum]
    congr 2
    rw [Fin.sum_univ_eq_sum_range (fun i => k - 1 - i), sum_range_reflect (fun i => i),
      sum_range_id, Nat.choose_two_right]
  rw [h3] at h1
  have h4 : ∏ i : Fin k, ∏ j ∈ Ioi i, (((j : ℕ) : ℚ) - ((i : ℕ) : ℚ)) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j hj => by
      have : ((i : ℕ) : ℚ) < ((j : ℕ) : ℚ) := by exact_mod_cast mem_Ioi.1 hj
      linarith
  exact (mul_right_cancel₀ h4 h1).symm

/-- An anti-triangular matrix with unit antidiagonal. -/
lemma anti (k : ℕ) (A : Matrix (Fin k) (Fin k) ℚ) (h0 : ∀ b c : Fin k, (b : ℕ) + c + 1 < k → A b c = 0)
    (h1 : ∀ b c : Fin k, (b : ℕ) + c + 1 = k → A b c = 1) : A.det = (-1) ^ (k.choose 2) := by
  have h2 := Matrix.det_permute' (Fin.revPerm : Equiv.Perm (Fin k)) A
  have h3 : (A.submatrix id Fin.revPerm).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · refine prod_eq_one fun i _ => h1 _ _ ?_
      have := i.2
      simp only [id, Fin.revPerm_apply, Fin.val_rev]; omega
    · intro i j hij
      have hij' : (i : ℕ) < j := hij
      have := j.2
      refine h0 _ _ ?_
      simp only [id, Fin.revPerm_apply, Fin.val_rev]; omega
  rw [h3, sign_rev] at h2
  have e : ((-1 : ℚ) ^ (k.choose 2)) * (-1) ^ (k.choose 2) = 1 := by rw [← mul_pow]; simp
  calc A.det = ((-1 : ℚ) ^ (k.choose 2) * (-1) ^ (k.choose 2)) * A.det := by rw [e, one_mul]
    _ = (-1 : ℚ) ^ (k.choose 2) * ((-1) ^ (k.choose 2) * A.det) := by ring
    _ = _ := by rw [← h2, mul_one]

/-- Change of basis in a Gram determinant. -/
lemma gram (N : ℕ) (φ : ℚ[X] →ₗ[ℚ] ℚ) (w : ℚ[X]) (e : ℕ → ℚ[X]) (he : ∀ i < N, Mo (e i) i) :
    (Matrix.of fun i j : Fin N => φ (w * (e i * e j))).det
      = (Matrix.of fun i j : Fin N => φ (w * X ^ ((i : ℕ) + j))).det := by
  set P : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun l i => (e i).coeff l with hP
  have dP : P.det = 1 := by
    rw [hP, Matrix.det_of_isUpperTriangular]
    · exact prod_eq_one fun i _ => (he i i.2).2
    · intro i j hij
      exact coeff_eq_zero_of_natDegree_lt ((he j j.2).1.trans_lt hij)
  have ex : ∀ i : Fin N, e i = ∑ l : Fin N, C (P l i) * X ^ (l : ℕ) := fun i => by
    have h := (e i).as_sum_range_C_mul_X_pow' (n := N) ((he i i.2).1.trans_lt i.2)
    exact h.trans (Fin.sum_univ_eq_sum_range (fun l => C ((e i).coeff l) * X ^ l) N).symm
  have key : (Matrix.of fun i j : Fin N => φ (w * (e i * e j)))
      = Pᵀ * (Matrix.of fun i j : Fin N => φ (w * X ^ ((i : ℕ) + j))) * P := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [ex i, ex j, sum_mul_sum, sum_comm, mul_sum, map_sum]
    refine sum_congr rfl fun l' _ => ?_
    rw [mul_sum, map_sum, sum_mul]
    refine sum_congr rfl fun l _ => ?_
    have : w * (C (P l i) * X ^ (l : ℕ) * (C (P l' j) * X ^ (l' : ℕ)))
        = (P l i * P l' j) • (w * X ^ ((l : ℕ) + l')) := by
      rw [smul_eq_C_mul, C_mul, pow_add]; ring
    rw [this, map_smul, smul_eq_mul]; ring
  rw [key, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, dP]
  ring

/-- Hankel matrix with density `uu k * X ^ m`. -/
lemma hankel_eq (k N m : ℕ) : hankel (catalanConvolution k) N m
    = (Matrix.of fun i j : Fin N => La (uu k * X ^ m * X ^ ((i : ℕ) + j))).det := by
  unfold hankel
  congr 1; ext i j
  simp only [Matrix.of_apply]
  rw [mul_assoc, ← pow_add, La_uu]
  congr 1; ring

lemma base (k n : ℕ) (hk : 0 < k) :
    hankel (catalanConvolution k) (n * k) 0 = (-1) ^ (k.choose 2 * n) := by
  rw [hankel_eq, pow_zero, mul_one]
  have he : ∀ i, Mo (ww k (i / k + 1) * uu (i % k + 1)) i := fun i => by
    have := (ww_Mo k hk (i / k)).mul (uu_Mo (i % k))
    rwa [Nat.div_add_mod] at this
  rw [← gram (n * k) La (uu k) (fun i => ww k (i / k + 1) * uu (i % k + 1)) fun i _ => he i,
    ← Matrix.det_submatrix_equiv_self (finProdFinEquiv : Fin n × Fin k ≃ Fin (n * k))]
  have dm : ∀ (a : Fin n) (b : Fin k), ((finProdFinEquiv (a, b) : Fin (n * k)) : ℕ) / k = a ∧
      ((finProdFinEquiv (a, b) : Fin (n * k)) : ℕ) % k = b := fun a b => by
    rw [finProdFinEquiv_apply_val]
    constructor
    · rw [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt b.2, zero_add]
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
  have lead : ∀ a b a' b' : ℕ, b + (k * a' + b') < k * a + k - 1 →
      La (uu k * (ww k (a + 1) * uu (b + 1) * (ww k (a' + 1) * uu (b' + 1)))) = 0 := by
    intro a b a' b' h
    have e : uu k * (ww k (a + 1) * uu (b + 1) * (ww k (a' + 1) * uu (b' + 1)))
        = uu ((k * a + k - 1) + 1) * (uu (b + 1) * (ww k (a' + 1) * uu (b' + 1))) := by
      rw [show k * a + k - 1 + 1 = k * (a + 1) by rw [Nat.mul_succ]; omega, uu_ww]; ring
    rw [e]
    exact La_low _ _ (((uu_Mo b).mul ((ww_Mo k hk a').mul (uu_Mo b'))).1.trans_lt h)
  have top : ∀ a b b' : ℕ, b + b' + 1 = k →
      La (uu k * (ww k (a + 1) * uu (b + 1) * (ww k (a + 1) * uu (b' + 1)))) = 1 := by
    intro a b b' h
    have e : uu k * (ww k (a + 1) * uu (b + 1) * (ww k (a + 1) * uu (b' + 1)))
        = uu ((k * a + k - 1) + 1) * (uu (b + 1) * (ww k (a + 1) * uu (b' + 1))) := by
      rw [show k * a + k - 1 + 1 = k * (a + 1) by rw [Nat.mul_succ]; omega, uu_ww]; ring
    have mo := (uu_Mo b).mul ((ww_Mo k hk a).mul (uu_Mo b'))
    rw [show b + (k * a + b') = k * a + k - 1 by omega] at mo
    rw [e, La_top _ _ mo.1, mo.2]
  have key : ((Matrix.of fun i j : Fin (n * k) => La (uu k * ((ww k ((i : ℕ) / k + 1) * uu ((i : ℕ) % k + 1))
        * (ww k ((j : ℕ) / k + 1) * uu ((j : ℕ) % k + 1))))).submatrix finProdFinEquiv finProdFinEquiv)
      = (Matrix.blockDiagonal fun a : Fin n => Matrix.of fun b b' : Fin k =>
          La (uu k * (ww k ((a : ℕ) + 1) * uu ((b : ℕ) + 1) * (ww k ((a : ℕ) + 1) * uu ((b' : ℕ) + 1))))).submatrix
            (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Equiv.prodComm_apply, Prod.swap,
      Matrix.blockDiagonal_apply, (dm a b).1, (dm a b).2, (dm a' b').1, (dm a' b').2]
    have hb := b.2
    have hb' := b'.2
    split_ifs with h
    · rw [h]
    · rcases lt_or_gt_of_ne (fun e => h (Fin.ext e) : (a : ℕ) ≠ a') with h1 | h1
      · have h2 : k * a + k ≤ k * a' := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k h1
        have := lead a' b' a b (by omega)
        rw [← this]; congr 1; ring
      · have h2 : k * a' + k ≤ k * a := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k h1
        exact lead a b a' b' (by omega)
  rw [key, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]
  have : ∀ a : Fin n, (Matrix.of fun b b' : Fin k =>
      La (uu k * (ww k ((a : ℕ) + 1) * uu ((b : ℕ) + 1) * (ww k ((a : ℕ) + 1) * uu ((b' : ℕ) + 1))))).det
      = (-1) ^ (k.choose 2) := fun a =>
    anti k _ (fun b c h => lead a b a c (by omega)) (fun b c h => top a b c h)
  rw [prod_congr rfl fun a _ => this a, prod_const, card_univ, Fintype.card_fin, pow_mul]

lemma step (k n m : ℕ) (hk : 0 < k) (hm : m + 1 ≤ k) :
    hankel (catalanConvolution k) (n * k) (m + 1)
      = (n + 1) * hankel (catalanConvolution k) (n * k) m := by
  have hW := ww_Mo k hk n
  have hW0 : (ww k (n + 1)).coeff 0 = (n + 1) * (-1) ^ (n * k) := by
    rw [coeff_zero_eq_eval_zero, ww_zero, show k * (n + 1 + 1) = n * k + (k + k) by ring, pow_add,
      ← two_mul, pow_mul]
    simp
  have van : ∀ j : ℕ, j < n * k → La (uu k * X ^ m * (ww k (n + 1) * X ^ j)) = 0 := by
    intro j hj
    have e : uu k * X ^ m * (ww k (n + 1) * X ^ j) = uu ((k * n + k - 1) + 1) * X ^ (m + j) := by
      rw [show k * n + k - 1 + 1 = k * (n + 1) by rw [Nat.mul_succ]; omega, uu_ww, pow_add]; ring
    rw [e]
    refine La_low _ _ ((Mo_X (m + j)).1.trans_lt ?_)
    rw [mul_comm n k] at hj
    omega
  rw [mul_comm k n] at hW
  rw [hankel_eq, hankel_eq]
  generalize hN : n * k = N at *
  cases N with
  | zero =>
    have : n = 0 := by
      rcases Nat.mul_eq_zero.1 hN with h | h
      · exact h
      · omega
    subst this; simp
  | succ M =>
    set W := ww k (n + 1) with hWdef
    set Cm : Matrix (Fin (M + 1)) (Fin (M + 1)) ℚ := Matrix.of fun i l =>
      if (i : ℕ) = M then -W.coeff l else if (l : ℕ) = i + 1 then 1 else 0 with hC
    have key : (Matrix.of fun i j : Fin (M + 1) => La (uu k * X ^ (m + 1) * X ^ ((i : ℕ) + j)))
        = Cm * (Matrix.of fun i j : Fin (M + 1) => La (uu k * X ^ m * X ^ ((i : ℕ) + j))) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.of_apply, hC]
      by_cases hi : (i : ℕ) = M
      · simp only [if_pos hi]
        have hv := van j j.2
        have ex : W = ∑ l ∈ range (M + 1), C (W.coeff l) * X ^ l + X ^ (M + 1) := by
          conv_lhs => rw [W.as_sum_range_C_mul_X_pow' (n := M + 1 + 1) (Nat.lt_succ_of_le hW.1)]
          rw [sum_range_succ, hW.2, C_1, one_mul]
        rw [ex, add_mul, sum_mul, mul_add, mul_sum, map_add, map_sum] at hv
        have e1 : uu k * X ^ m * (X ^ (M + 1) * X ^ (j : ℕ)) = uu k * X ^ (m + 1) * X ^ ((i : ℕ) + j) := by
          rw [hi]; ring
        rw [e1] at hv
        rw [Fin.sum_univ_eq_sum_range (fun l => -W.coeff l * La (uu k * X ^ m * X ^ (l + (j : ℕ)))),
          eq_neg_of_add_eq_zero_right hv, ← sum_neg_distrib]
        refine sum_congr rfl fun l _ => ?_
        have : uu k * X ^ m * (C (W.coeff l) * X ^ l * X ^ (j : ℕ))
            = W.coeff l • (uu k * X ^ m * X ^ (l + (j : ℕ))) := by
          rw [smul_eq_C_mul, pow_add]; ring
        rw [this, map_smul, smul_eq_mul]; ring
      · simp only [if_neg hi]
        have hi' : (i : ℕ) + 1 < M + 1 := by have := i.2; omega
        rw [sum_eq_single (⟨i + 1, hi'⟩ : Fin (M + 1))]
        · rw [if_pos rfl, one_mul]; congr 1; ring
        · intro l _ hl
          rw [if_neg fun e => hl (Fin.ext e), zero_mul]
        · intro h; exact absurd (mem_univ _) h
    have dC : Cm.det = n + 1 := by
      rw [Matrix.det_succ_column_zero, sum_eq_single (Fin.last M)]
      · have e1 : Cm.submatrix (Fin.last M).succAbove Fin.succ = 1 := by
          ext i j
          have := i.2
          simp only [hC, Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_last, Fin.val_castSucc,
            Fin.val_succ, Matrix.one_apply, Fin.ext_iff]
          rw [if_neg (by omega)]
          simp only [Nat.add_right_cancel_iff, eq_comm]
        rw [e1, Matrix.det_one, mul_one]
        simp only [hC, Matrix.of_apply, Fin.val_last, if_true, Fin.val_zero, hW0]
        have e : ((-1 : ℚ) ^ M) * (-1) ^ M = 1 := by rw [← mul_pow]; simp
        rw [pow_succ]
        linear_combination (n + 1 : ℚ) * e
      · intro i _ hi
        have h1 : (i : ℕ) ≠ M := fun e => hi (Fin.ext e)
        have h2 : Cm i 0 = 0 := by simp [hC, h1]
        rw [h2, mul_zero, zero_mul]
      · intro h; exact absurd (mem_univ _) h
    rw [key, Matrix.det_mul, dC]
end dets

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_442285_c2.main := by
  intro k hk n m
  induction m with
  | zero => intro _; rw [mul_comm k n, OMA.base k n hk]; simp
  | succ m ih =>
    intro hm
    rw [mul_comm k n, OMA.step k n m hk hm, mul_comm n k, ih (by omega)]
    push_cast; ring
