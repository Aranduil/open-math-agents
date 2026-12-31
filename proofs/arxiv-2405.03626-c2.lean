import OMAStatements.S_arxiv_2405_03626_c2
import Mathlib

/-!
Proof of the evaluation of `det [((j+k)/p) + ((j-k)/p) + ((jk)/p)]`, `1 ≤ j, k ≤ (p-1)/2`.

* For `A = [((j+k)/p) + ((j-k)/p)]`, `x = ((j/p))_j` and `J` the all-ones matrix,
  `A Aᵀ = p - (1 + (-1/p)) J - 2 x xᵀ`, which gives `(det A)²`. The sign of `det A` is read off
  modulo 4, because the off-diagonal entries of `A` are even. The rank one matrix `[(jk)/p] = x xᵀ`
  is added by the matrix determinant lemma.
* For `p ≡ 3 (mod 4)` the character sum `S` over the first half is `(2 - (2/p)) h(-p)`. This is proved
  from the sign of the quadratic Gauss sum, Abel's limit theorem for `∑ (d/p)/d`, the hyperbola
  method for `∑_{m ≤ N} ∑_{d ∣ m} (d/p)`, the identification of the inner sum with the number of
  ideals of norm `m` in `ℚ(√-p)`, and Mathlib's asymptotic count of ideals by norm.

The evaluation is due to Deyi Chen and Zhi-Wei Sun (arXiv:2409.08213, Theorem 1.2).
-/

namespace OMA.P_arxiv_2405_03626_c2

open OMA.S_arxiv_2405_03626_c2

/-! ### The determinant: its square and its sign modulo 4 -/

section
open Finset

section A
variable (p : ℕ) [Fact p.Prime]

/-- The quadratic character of `ZMod p` with integer values. -/
noncomputable abbrev c : MulChar (ZMod p) ℤ := quadraticChar (ZMod p)

theorem sum_zmod_range {M : Type*} [AddCommMonoid M] (f : ZMod p → M) :
    ∑ x : ZMod p, f x = ∑ i ∈ range p, f (i : ZMod p) := by
  symm
  refine Finset.sum_bij (fun i _ => (i : ZMod p)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb h
    have := (ZMod.natCast_eq_natCast_iff' a b p).1 h
    rwa [Nat.mod_eq_of_lt (mem_range.1 ha), Nat.mod_eq_of_lt (mem_range.1 hb)] at this
  · intro b _
    exact ⟨b.val, mem_range.2 (ZMod.val_lt b), by simp⟩

theorem sum_zmod_half {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : p = 2 * n + 1) (f : ZMod p → M) :
    ∑ x : ZMod p, f x =
      f 0 + ∑ k : Fin n, (f ((k : ℕ) + 1 : ZMod p) + f (-((k : ℕ) + 1 : ZMod p))) := by
  rw [sum_zmod_range]
  have h0 : ((2 * n + 1 : ℕ) : ZMod p) = 0 := by rw [← hn]; simp
  have e : range p = range (n + n + 1) := by rw [hn]; congr 1; omega
  rw [e, sum_range_succ', add_comm]
  congr 1
  · simp
  rw [sum_range_add, Finset.sum_add_distrib, Finset.sum_range, ← Finset.sum_range_reflect (fun i => f _) n,
    Finset.sum_range]
  congr 1
  · refine sum_congr rfl fun k _ => ?_
    push_cast; rfl
  · refine sum_congr rfl fun k _ => ?_
    congr 1
    have hk := k.2
    have : (((n + (n - 1 - (k : ℕ)) + 1 : ℕ) : ZMod p)) + ((k : ℕ) + 1) = 0 := by
      rw [← h0]
      have : n + (n - 1 - (k : ℕ)) + 1 + ((k : ℕ) + 1) = 2 * n + 1 := by omega
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) this
    exact eq_neg_of_add_eq_zero_left this

theorem c_mul (a b : ZMod p) : c p (a * b) = c p a * c p b := map_mul _ _ _

theorem c_sq {a : ZMod p} (ha : a ≠ 0) : c p a * c p a = 1 := by
  rw [← sq]; exact quadraticChar_sq_one ha

variable (hp2 : p ≠ 2)
include hp2

theorem ringChar_ne : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]

theorem c_ne_one : c p ≠ 1 := quadraticChar_ne_one (ringChar_ne p hp2)

theorem sum_shift (a : ZMod p) : ∑ x, c p (a + x) = 0 := by
  rw [Fintype.sum_equiv (Equiv.addLeft a) (fun x => c p (a + x)) (fun x => c p x) (fun x => rfl)]
  exact quadraticChar_sum_zero (ringChar_ne p hp2)

theorem sum_corr (a b : ZMod p) :
    ∑ x, c p (a + x) * c p (b + x) = (if a = b then (p : ℤ) else 0) - 1 := by
  split_ifs with h
  · subst h
    rw [Fintype.sum_equiv (Equiv.addLeft a) (fun x => c p (a + x) * c p (a + x))
      (fun x => c p x * c p x) (fun x => rfl)]
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p))]
    rw [Finset.sum_congr rfl (fun x hx => c_sq p (Finset.ne_of_mem_erase hx))]
    simp [ZMod.card, Nat.cast_sub (Fact.out : p.Prime).one_le]
  · have hd : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    have key : ∑ x : ZMod p, c p x * c p (1 - x) = -c p (-1) := by
      have h1 := jacobiSum_nontrivial_inv (c_ne_one p hp2)
      have h2 : (c p)⁻¹ = c p := (quadraticChar_isQuadratic (ZMod p)).inv
      rw [h2] at h1
      exact h1
    have hm : c p (-1) * c p (-1) = 1 := c_sq p (by simp)
    have e : ∑ x : ZMod p, c p x * c p (1 - x) = ∑ x, c p (-1) * (c p (a + x) * c p (b + x)) := by
      symm
      refine Fintype.sum_equiv ((Equiv.addLeft a).trans (Equiv.mulLeft₀ (-(b - a)⁻¹) (by simpa using hd))) _ _ ?_
      intro x
      change _ = c p (-(b - a)⁻¹ * (a + x)) * c p (1 - -(b - a)⁻¹ * (a + x))
      have e1 : 1 - -(b - a)⁻¹ * (a + x) = (b - a)⁻¹ * (b + x) := by
        field_simp; ring
      rw [e1, c_mul, c_mul, show -(b - a)⁻¹ = -1 * (b - a)⁻¹ by ring, c_mul]
      have := c_sq p (inv_ne_zero hd)
      linear_combination (-c p (-1) * c p (a + x) * c p (b + x)) * this
    rw [← Finset.mul_sum] at e
    rw [e] at key
    linear_combination c p (-1) * key - (∑ x, c p (a + x) * c p (b + x) + 1) * hm

end A

theorem det_mod_four {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (h : ∀ i j, i ≠ j → 2 ∣ M i j) :
    (4 : ℤ) ∣ M.det - ∏ i, M i i := by
  rw [Matrix.det_apply', ← Finset.add_sum_erase _ _ (mem_univ (1 : Equiv.Perm (Fin n)))]
  simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq,
    add_sub_cancel_left]
  refine Finset.dvd_sum fun s hs => Dvd.dvd.mul_left ?_ _
  have hs1 : s ≠ 1 := Finset.ne_of_mem_erase hs
  obtain ⟨i, hi⟩ : ∃ i, s i ≠ i := by
    by_contra hh; push Not at hh; exact hs1 (Equiv.ext hh)
  have hj : s (s i) ≠ s i := fun h => hi (s.injective h)
  rw [← Finset.mul_prod_erase _ _ (mem_univ i), ← Finset.mul_prod_erase _ _
    (mem_erase.2 ⟨hi, mem_univ (s i)⟩), ← mul_assoc]
  exact Dvd.dvd.mul_right (show (4 : ℤ) = 2 * 2 by norm_num ▸ mul_dvd_mul (h _ _ hi) (h _ _ hj)) _

section Det
variable (p : ℕ) [Fact p.Prime] (n : ℕ)

/-- The residue `j + 1`. -/
def v (j : Fin n) : ZMod p := (j : ℕ) + 1

/-- The matrix `((j+k)/p) + ((j-k)/p)`. -/
noncomputable def A : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun j k => c p (v p n j + v p n k) + c p (v p n j - v p n k)

/-- The character sum over the first half. -/
noncomputable def S : ℤ := ∑ k : Fin n, c p (v p n k)

variable (hn : p = 2 * n + 1)
include hn

theorem v_eq (j : Fin n) : v p n j = (((j : ℕ) + 1 : ℕ) : ZMod p) := by simp [v]

theorem v_ne (j : Fin n) : v p n j ≠ 0 := by
  rw [v_eq p n hn, Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd (by omega) h
  omega

theorem v_inj {a b : Fin n} : v p n a = v p n b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  rw [v_eq p n hn, v_eq p n hn, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at h
  exact Fin.ext (by omega)

theorem v_add_ne (a b : Fin n) : v p n a + v p n b ≠ 0 := by
  rw [v_eq p n hn, v_eq p n hn, ← Nat.cast_add, Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd (by omega) h
  omega

theorem p_ne : p ≠ 2 := by omega

theorem c_v_sq (j : Fin n) : c p (v p n j) * c p (v p n j) = 1 := c_sq p (v_ne p n hn j)

theorem half (f : ZMod p → ℤ) :
    ∑ k : Fin n, (f (v p n k) + f (-(v p n k))) = ∑ x, f x - f 0 := by
  rw [sum_zmod_half p hn f]; simp only [v]; ring

theorem A_one (j : Fin n) : ∑ k, A p n j k = -c p (v p n j) := by
  have := half p n hn (fun x => c p (v p n j + x))
  rw [sum_shift p (p_ne p n hn)] at this
  simp only [A, Matrix.of_apply, sub_eq_add_neg]
  rw [this]; simp

theorem A_mul (a b : Fin n) :
    ∑ k, A p n a k * A p n b k =
      (if a = b then (p : ℤ) else 0) - 1 - c p (-1) - 2 * (c p (v p n a) * c p (v p n b)) := by
  have hp2 := p_ne p n hn
  have h1 := half p n hn (fun x => c p (v p n a + x) * c p (v p n b + x))
  have h2 := half p n hn (fun x => c p (v p n a + x) * c p (v p n b - x))
  rw [sum_corr p hp2] at h1
  have e2 : ∑ x, c p (v p n a + x) * c p (v p n b - x) = -c p (-1) := by
    have := sum_corr p hp2 (v p n a) (-v p n b)
    rw [if_neg (fun h => v_add_ne p n hn a b (by rw [h]; ring))] at this
    have hx : ∀ x, c p (v p n a + x) * c p (v p n b - x) =
        c p (-1) * (c p (v p n a + x) * c p (-v p n b + x)) := by
      intro x
      rw [show v p n b - x = -1 * (-v p n b + x) by ring, c_mul]; ring
    rw [Finset.sum_congr rfl fun x _ => hx x, ← Finset.mul_sum, this]; ring
  rw [e2] at h2
  simp only [v_inj p n hn, add_zero, sub_zero] at h1 h2
  have : ∑ k, A p n a k * A p n b k =
      ∑ k : Fin n, (c p (v p n a + v p n k) * c p (v p n b + v p n k) +
        c p (v p n a + -v p n k) * c p (v p n b + -v p n k)) +
      ∑ k : Fin n, (c p (v p n a + v p n k) * c p (v p n b - v p n k) +
        c p (v p n a + -v p n k) * c p (v p n b - -v p n k)) := by
    rw [← Finset.sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [A, Matrix.of_apply, sub_eq_add_neg, neg_neg]
    ring
  rw [this, h1, h2]; ring

omit hn in
theorem det_one_add_rank_one (t : ℤ) (u w : Fin n → ℤ) :
    (1 + t • Matrix.vecMulVec u w).det = 1 + t * ∑ i, w i * u i := by
  have := Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Unit) (t • u) w
  rw [← Matrix.vecMulVec_eq, Matrix.smul_vecMulVec] at this
  rw [this, dotProduct_smul]
  rfl

theorem A_mulT : A p n * (A p n).transpose = (p : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) -
    (1 + c p (-1)) • Matrix.vecMulVec 1 1 -
    (2 : ℤ) • Matrix.vecMulVec (fun j => c p (v p n j)) (fun j => c p (v p n j)) := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  rw [A_mul p n hn]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply,
    Pi.one_apply, smul_eq_mul]
  split_ifs <;> ring

theorem S_zero (h : c p (-1) = 1) : S p n = 0 := by
  have := half p n hn (fun x => c p x)
  rw [quadraticChar_sum_zero (ringChar_ne p (p_ne p n hn))] at this
  have e : ∀ k : Fin n, c p (-v p n k) = c p (v p n k) := fun k => by
    rw [show -v p n k = -1 * v p n k by ring, c_mul, h, one_mul]
  simp only [e, ← two_mul, ← Finset.mul_sum] at this
  simp at this
  exact this

theorem det_sq_neg (h : c p (-1) = -1) : (A p n).det ^ 2 * p = (p : ℤ) ^ n := by
  have h1 := A_mulT p n hn
  set x : Fin n → ℤ := fun j => c p (v p n j) with hx
  have hxx : ∑ i, x i * x i = n := by
    rw [Finset.sum_congr rfl fun i _ => c_v_sq p n hn i]; simp
  have h2 : (A p n * (A p n).transpose) * (1 + (2 : ℤ) • Matrix.vecMulVec x x) =
      (p : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    rw [h1, h]
    have : Matrix.vecMulVec x x * Matrix.vecMulVec x x = (n : ℤ) • Matrix.vecMulVec x x := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
      rw [← hxx, Finset.sum_mul]
      exact sum_congr rfl fun i _ => by ring
    simp only [add_neg_cancel, zero_smul, sub_zero, mul_add, mul_one, sub_mul, smul_mul_assoc,
      mul_smul_comm, one_mul, this, smul_smul]
    rw [hn]; push_cast
    module
  have h3 := congrArg Matrix.det h2
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_one_add_rank_one, hxx,
    Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at h3
  rw [← h3]
  have : (p : ℤ) = 1 + 2 * n := by rw [hn]; push_cast; ring
  rw [← this]; ring

theorem det_sq_pos (h : c p (-1) = 1) : (A p n).det ^ 2 * p ^ 2 = (p : ℤ) ^ n := by
  have h1 := A_mulT p n hn
  have hS := S_zero p n hn h
  set x : Fin n → ℤ := fun j => c p (v p n j) with hx
  have hxx : ∑ i, x i * x i = n := by
    rw [Finset.sum_congr rfl fun i _ => c_v_sq p n hn i]; simp
  have hS' : ∑ i, x i = 0 := hS
  have e1 : Matrix.vecMulVec x x * Matrix.vecMulVec x x = (n : ℤ) • Matrix.vecMulVec x x := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← hxx, Finset.sum_mul]
    exact sum_congr rfl fun i _ => by ring
  have e2 : Matrix.vecMulVec (1 : Fin n → ℤ) (1 : Fin n → ℤ) *
      Matrix.vecMulVec (1 : Fin n → ℤ) (1 : Fin n → ℤ) =
      (n : ℤ) • Matrix.vecMulVec (1 : Fin n → ℤ) (1 : Fin n → ℤ) := by
    ext a b
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply]
  have e3 : Matrix.vecMulVec (1 : Fin n → ℤ) (1 : Fin n → ℤ) * Matrix.vecMulVec x x = 0 := by
    ext a b
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply, ← Finset.sum_mul, hS']
  have e4 : Matrix.vecMulVec x x * Matrix.vecMulVec (1 : Fin n → ℤ) (1 : Fin n → ℤ) = 0 := by
    ext a b
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply, ← Finset.mul_sum, hS']
  have h2 : (A p n * (A p n).transpose) * ((1 + (2 : ℤ) • Matrix.vecMulVec x x) *
      (1 + (2 : ℤ) • Matrix.vecMulVec 1 1)) = (p : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    rw [h1, h]
    simp only [mul_add, add_mul, mul_one, sub_mul, smul_mul_assoc,
      mul_smul_comm, one_mul, e1, e2, e3, e4, smul_smul, smul_zero, add_zero]
    rw [hn]; push_cast
    module
  have h3 := congrArg Matrix.det h2
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_one_add_rank_one,
    det_one_add_rank_one, hxx, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at h3
  rw [← h3]
  have : (p : ℤ) = 1 + 2 * n := by rw [hn]; push_cast; ring
  simp only [Pi.one_apply, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← this]; ring

theorem A_off (i j : Fin n) (h : i ≠ j) : 2 ∣ A p n i j := by
  have h1 := c_sq p (v_add_ne p n hn i j)
  have h2 := c_sq p (sub_ne_zero.2 (mt (v_inj p n hn).1 h))
  have g : ∀ a : ℤ, a * a = 1 → a = 1 ∨ a = -1 := fun a h => mul_self_eq_one_iff.1 h
  simp only [A, Matrix.of_apply]
  rcases g _ h1 with h | h <;> rcases g _ h2 with h' | h' <;> rw [h, h'] <;> decide

theorem det_mod : (4 : ℤ) ∣ (A p n).det - c p 2 ^ n * ∏ j, c p (v p n j) := by
  have := det_mod_four (A p n) (A_off p n hn)
  convert this using 2
  rw [show c p 2 ^ n = ∏ _j : Fin n, c p 2 by simp, ← Finset.prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  simp only [A, Matrix.of_apply, sub_self]
  rw [← c_mul, show c p 0 = 0 from MulChar.map_zero _, add_zero]; congr 1; ring

/-- The full determinant is `det A * (1 - S)`. -/
theorem det_full : (A p n + Matrix.of fun j k => c p (v p n j * v p n k)).det =
    (A p n).det * (1 - S p n) := by
  have : (A p n + Matrix.of fun j k => c p (v p n j * v p n k)) =
      A p n * (1 + (-1 : ℤ) • Matrix.vecMulVec 1 (fun j => c p (v p n j))) := by
    ext a b
    rw [mul_add, mul_one, Matrix.mul_smul, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.mul_apply]
    simp only [Matrix.vecMulVec_apply, Pi.one_apply, one_mul, ← Finset.sum_mul, A_one p n hn,
      Matrix.of_apply, c_mul]
    simp
  rw [this, Matrix.det_mul, det_one_add_rank_one]
  simp [S, sub_eq_add_neg]

/-- The number of non-residues in the first half. -/
theorem exists_N : ∃ N : ℕ, ∏ j, c p (v p n j) = (-1) ^ N ∧ S p n = n - 2 * N := by
  classical
  have g : ∀ j : Fin n, c p (v p n j) = if c p (v p n j) = -1 then -1 else 1 := fun j => by
    rcases mul_self_eq_one_iff.1 (c_v_sq p n hn j) with h | h <;> rw [h] <;> norm_num
  refine ⟨#{j | c p (v p n j) = -1}, ?_, ?_⟩
  · rw [Finset.prod_congr rfl fun j _ => g j, Finset.prod_ite]; simp
  · have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun j => c p (v p n j) = -1)
    rw [S, Finset.sum_congr rfl fun j _ => g j, Finset.sum_ite]
    simp only [sum_const, card_univ, Fintype.card_fin] at h1 ⊢
    simp only [nsmul_eq_mul, mul_one, mul_neg]
    have : (n : ℤ) = (#{j | c p (v p n j) = -1} : ℤ) + (#{j | ¬ c p (v p n j) = -1} : ℤ) := by
      exact_mod_cast h1.symm
    rw [this]; ring

theorem sign_lemma {d q s t : ℤ} (h : d ^ 2 = q ^ 2) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (h1 : (4 : ℤ) ∣ q - s) (h2 : (4 : ℤ) ∣ d - t) : d = s * t * q := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h <;> rcases hs with rfl | rfl <;>
    rcases ht with rfl | rfl <;> omega

theorem c_two (m r : ℕ) (hm : p = 4 * m + r) (hr : r = 1 ∨ r = 3) :
    c p 2 = (-1) ^ (m + r / 2) := by
  rw [c, quadraticChar_two (ringChar_ne p (p_ne p n hn)), ZMod.card, ZMod.χ₈_nat_eq_if_mod_eight]
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩ <;> rcases hr with rfl | rfl
  · rw [if_neg (by omega), if_pos (by omega)]; simp
  · rw [if_neg (by omega), if_neg (by omega)]; simp [pow_succ]
  · rw [if_neg (by omega), if_neg (by omega)]; simp [pow_succ]
  · rw [if_neg (by omega), if_pos (by omega)]; simp [pow_succ, pow_add]

theorem c_neg_one : c p (-1) = if p % 4 = 1 then 1 else -1 := by
  rw [c, quadraticChar_neg_one (ringChar_ne p (p_ne p n hn)), ZMod.card, ZMod.χ₄_nat_eq_if_mod_four]
  have := p_ne p n hn
  rw [if_neg (by omega)]

theorem main_one (h4 : p % 4 = 1) :
    (A p n + Matrix.of fun j k => c p (v p n j * v p n k)).det = c p 2 * (p : ℤ) ^ ((p - 5) / 4) := by
  have hp1 := (Fact.out : p.Prime).one_lt
  obtain ⟨m, hm⟩ : ∃ m, p = 4 * (m + 1) + 1 := ⟨p / 4 - 1, by omega⟩
  have hnm : n = 2 * (m + 1) := by omega
  have hc : c p (-1) = 1 := by rw [c_neg_one p n hn, if_pos h4]
  have hS := S_zero p n hn hc
  obtain ⟨N, hN, hSN⟩ := exists_N p n hn
  have hNm : N = m + 1 := by rw [hS, hnm] at hSN; push_cast at hSN; omega
  have h2 := c_two p n hn (m + 1) 1 hm (Or.inl rfl)
  have hpp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hsq := det_sq_pos p n hn hc
  have hd : (A p n).det ^ 2 = ((p : ℤ) ^ m) ^ 2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hpp)
    rw [hsq, hnm]; ring
  have hmod := det_mod p n hn
  have hc1 : c p 2 ^ n = 1 := by
    rw [hnm]
    rcases neg_one_pow_eq_or ℤ (m + 1 + 1 / 2) with h | h <;> rw [h2, h] <;> simp [pow_mul]
  rw [hN, hc1, one_mul] at hmod
  have hq : (4 : ℤ) ∣ (p : ℤ) ^ m - 1 := by
    have : (4 : ℤ) ∣ (p : ℤ) - 1 := by omega
    exact this.trans (sub_one_dvd_pow_sub_one _ _)
  have := sign_lemma p n hn hd (Or.inl rfl) (neg_one_pow_eq_or ℤ N) hq hmod
  rw [det_full p n hn, hS, this, h2, hNm, show (p - 5) / 4 = m by omega]
  simp

theorem main_three (h4 : p % 4 = 3) : ∃ N : ℕ, S p n = n - 2 * N ∧
    (A p n + Matrix.of fun j k => c p (v p n j * v p n k)).det =
      (-1) ^ (N + 1) * (1 - S p n) * (p : ℤ) ^ ((p - 3) / 4) := by
  obtain ⟨m, hm⟩ : ∃ m, p = 4 * m + 3 := ⟨p / 4, by omega⟩
  have hnm : n = 2 * m + 1 := by omega
  have hc : c p (-1) = -1 := by rw [c_neg_one p n hn, if_neg (by omega)]
  obtain ⟨N, hN, hSN⟩ := exists_N p n hn
  have h2 := c_two p n hn m 3 hm (Or.inr rfl)
  have hpp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hsq := det_sq_neg p n hn hc
  have hd : (A p n).det ^ 2 = ((p : ℤ) ^ m) ^ 2 := by
    apply mul_right_cancel₀ hpp
    rw [hsq, hnm]; ring
  have hmod := det_mod p n hn
  have hcn : c p 2 ^ n * (-1) ^ N = (-1) ^ (m + 1 + N) := by
    rw [h2, ← pow_mul, ← pow_add, show 3 / 2 = 1 from rfl]
    rw [show (m + 1) * n + N = 2 * ((m + 1) * m) + (m + 1 + N) by rw [hnm]; ring, pow_add, pow_mul,
      neg_one_sq, one_pow, one_mul]
  rw [hN, hcn] at hmod
  have hq : (4 : ℤ) ∣ (p : ℤ) ^ m - (-1) ^ m := by
    have : (4 : ℤ) ∣ (p : ℤ) - (-1) := by omega
    exact this.trans (sub_dvd_pow_sub_pow _ _ _)
  have := sign_lemma p n hn hd (neg_one_pow_eq_or ℤ m) (neg_one_pow_eq_or ℤ _) hq hmod
  refine ⟨N, hSN, ?_⟩
  rw [det_full p n hn, this, show (p - 3) / 4 = m by omega, ← pow_add,
    show m + (m + 1 + N) = 2 * m + (N + 1) by ring, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  ring

end Det

end

/-! ### A polynomial congruence that fixes the sign of the Gauss sum -/

section
open Finset Polynomial

section B
variable (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : p = 2 * n + 1)
include hn

theorem prod_half {M : Type*} [CommMonoid M] (f : ZMod p → M) (h0 : f 0 = 1) :
    ∏ x : ZMod p, f x = ∏ k : Fin n, (f (v p n k) * f (-v p n k)) := by
  have := sum_zmod_half (M := Additive M) p hn (fun x => Additive.ofMul (f x))
  have h := congrArg Additive.toMul this
  simp only [toMul_add, toMul_sum, toMul_ofMul, h0, one_mul] at h
  exact h

theorem fact_sq (h4 : p % 4 = 3) : ((n.factorial : ZMod p)) ^ 2 = 1 := by
  have h1 := prod_half p n hn (fun x => if x = 0 then (1 : ZMod p) else x) (by simp)
  have h2 : ∏ x : ZMod p, (if x = 0 then (1 : ZMod p) else x) = -1 := by
    have := FiniteField.prod_univ_units_id_eq_neg_one (K := ZMod p)
    have h := congrArg (Units.val) this
    rw [Units.coe_prod] at h
    simp only [Units.val_neg, Units.val_one] at h
    rw [← h, ← Finset.mul_prod_erase _ _ (mem_univ (0 : ZMod p)), if_pos rfl, one_mul]
    symm
    refine Finset.prod_bij (fun u _ => (u : ZMod p)) (fun u _ => by simp) (fun a _ b _ h => Units.ext h)
      (fun b hb => ⟨Units.mk0 b (ne_of_mem_erase hb), mem_univ _, rfl⟩) (fun u _ => by simp)
  rw [h2] at h1
  have h3 : ∀ k : Fin n, ((if v p n k = 0 then (1 : ZMod p) else v p n k) *
      (if -v p n k = 0 then 1 else -v p n k)) = (-1) * (v p n k) ^ 2 := by
    intro k
    rw [if_neg (v_ne p n hn k), if_neg (neg_ne_zero.2 (v_ne p n hn k))]; ring
  rw [Finset.prod_congr rfl fun k _ => h3 k, Finset.prod_mul_distrib, Finset.prod_pow] at h1
  have h4' : ∏ k : Fin n, v p n k = (n.factorial : ZMod p) := by
    rw [← Finset.prod_range_add_one_eq_factorial, Finset.prod_range]
    push_cast; rfl
  have hodd : Odd n := by rw [Nat.odd_iff]; omega
  rw [h4', prod_const, card_univ, Fintype.card_fin, hodd.neg_one_pow] at h1
  linear_combination h1

theorem sum_poly : ∑ x : ZMod p, x ^ n * (descPochhammer (ZMod p) n).eval x = -1 := by
  have hp := (Fact.out : p.Prime).two_le
  have hn0 : 0 < n := by omega
  set P : (ZMod p)[X] := X ^ n * descPochhammer (ZMod p) n with hP
  have hmon : P.Monic := (monic_X_pow n).mul (monic_descPochhammer _ _)
  have hdeg : P.natDegree = p - 1 := by
    rw [hP, (monic_X_pow n).natDegree_mul (monic_descPochhammer _ _), natDegree_X_pow,
      descPochhammer_natDegree]; omega
  have h1 : ∀ x : ZMod p, x ^ n * (descPochhammer (ZMod p) n).eval x = P.eval x := by
    intro x; simp [hP]
  rw [Finset.sum_congr rfl fun x _ => h1 x]
  simp_rw [eval_eq_sum_range, hdeg]
  rw [Finset.sum_comm, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  · rw [← Finset.mul_sum, ← hdeg, hmon.coeff_natDegree, one_mul, hdeg]
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p)), zero_pow (by omega), zero_add,
      Finset.sum_congr rfl fun x hx => ZMod.pow_card_sub_one_eq_one (ne_of_mem_erase hx)]
    simp [ZMod.card, Nat.cast_sub (Fact.out : p.Prime).one_le]
  · intro i hi
    rw [← Finset.mul_sum, FiniteField.sum_pow_lt_card_sub_one _ _ (by rw [ZMod.card]; exact mem_range.1 hi),
      mul_zero]

omit [Fact p.Prime] hn in
theorem coeff_prod {R : Type*} [CommRing R] (f : ℕ → R[X]) (h : ∀ k, (f k).coeff 0 = 0) (n : ℕ) :
    (∏ k ∈ range n, f k).coeff n = ∏ k ∈ range n, (f k).coeff 1 := by
  have : ∀ k, f k = X * (f k).divX := fun k => by
    have := X_mul_divX_add (f k)
    rw [h k, C_0, add_zero] at this; exact this.symm
  have e : ∏ k ∈ range n, f k = X ^ n * ∏ k ∈ range n, (f k).divX := by
    conv_lhs => rw [Finset.prod_congr rfl fun k _ => this k]
    rw [Finset.prod_mul_distrib]; simp
  rw [e, mul_comm, coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, coeff_zero_prod]
  simp [coeff_divX]

/-- The integer polynomial behind the sign of the Gauss sum. -/
noncomputable def F (e : ℤ) : ℤ[X] :=
  ∑ j ∈ range p, C (c p (j : ZMod p)) * X ^ j -
    C e * ∏ k ∈ range n, (X ^ (k + 1) - X ^ (p - (k + 1)))

theorem sign_of_root (h4 : p % 4 = 3) (e : ℤ) (z : ℂ) (hz : IsPrimitiveRoot z p)
    (h : aeval z (F p n e) = 0) : (e : ZMod p) = -(c p 2 : ℤ) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have h1 : cyclotomic p ℤ ∣ F p n e := by
    rw [cyclotomic_eq_minpoly hz hp0]
    exact minpoly.isIntegrallyClosed_dvd (hz.isIntegral hp0) h
  have h2 := Polynomial.map_dvd (Int.castRingHom (ZMod p)) h1
  rw [map_cyclotomic] at h2
  have h3 : cyclotomic p (ZMod p) = (X - 1) ^ (p - 1) := by
    have a := cyclotomic_prime_mul_X_sub_one (ZMod p) p
    have b : (X ^ p - 1 : (ZMod p)[X]) = (X - 1) ^ (p - 1) * (X - 1) := by
      rw [← pow_succ, Nat.sub_add_cancel hp0, sub_pow_char, one_pow]
    rw [b] at a
    have hne : (X - 1 : (ZMod p)[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ZMod p)
    exact mul_right_cancel₀ hne a
  rw [h3] at h2
  have h5 : (((X - 1) ^ (p - 1) : (ZMod p)[X])).comp (X + 1) ∣
      ((F p n e).map (Int.castRingHom (ZMod p))).comp (X + 1) := by
    obtain ⟨g, hg⟩ := h2
    exact ⟨g.comp (X + 1), by rw [hg, mul_comp]⟩
  simp only [pow_comp, sub_comp, X_comp, one_comp, add_sub_cancel_right] at h5
  have hc := (X_pow_dvd_iff.1 h5) n (by omega)
  have hm : ((F p n e).map (Int.castRingHom (ZMod p))).comp (X + 1) =
      ∑ j ∈ range p, C ((c p (j : ZMod p) : ℤ) : ZMod p) * (X + 1) ^ j -
        C (e : ZMod p) * ∏ k ∈ range n, ((X + 1) ^ (k + 1) - (X + 1) ^ (p - (k + 1))) := by
    simp [F, Polynomial.map_sum, Polynomial.map_prod, Polynomial.sum_comp, Polynomial.prod_comp]
  rw [hm, coeff_sub, coeff_C_mul, coeff_prod _ (fun k => by simp [coeff_X_add_one_pow]), finsetSum_coeff] at hc
  simp only [coeff_C_mul, coeff_X_add_one_pow, coeff_sub, Nat.choose_one_right] at hc
  have h6 : ∀ k ∈ range n, ((k + 1 : ℕ) : ZMod p) - ((p - (k + 1) : ℕ) : ZMod p) = 2 * ((k + 1 : ℕ) : ZMod p) := by
    intro k hk
    have := mem_range.1 hk
    rw [Nat.cast_sub (by omega)]; simp; ring
  rw [Finset.prod_congr rfl h6, Finset.prod_mul_distrib, ← Nat.cast_prod,
    Finset.prod_range_add_one_eq_factorial, prod_const, card_range] at hc
  have h7 : (n.factorial : ZMod p) * ∑ j ∈ range p, ((c p (j : ZMod p) : ℤ) : ZMod p) * (j.choose n : ZMod p) = -1 := by
    rw [← sum_poly p n hn, sum_zmod_range, Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
    have := quadraticChar_eq_pow_of_char_ne_two' (ringChar_ne p (p_ne p n hn)) (j : ZMod p)
    rw [ZMod.card, show p / 2 = n by omega] at this
    rw [c, this]; push_cast; ring
  have h8 := fact_sq p n hn h4
  have h9 := quadraticChar_eq_pow_of_char_ne_two' (ringChar_ne p (p_ne p n hn)) (2 : ZMod p)
  rw [ZMod.card, show p / 2 = n by omega] at h9
  have h10 := c_sq p (show (2 : ZMod p) ≠ 0 from fun h => by
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    omega)
  have h11 : ((c p 2 : ℤ) : ZMod p) * ((c p 2 : ℤ) : ZMod p) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) h10
  rw [← h9] at hc
  set u := ((c p 2 : ℤ) : ZMod p)
  linear_combination -(n.factorial * u) * hc + u * h7 - e * h11 - e * u * u * h8 
end B

end

/-! ### The Gauss sum -/

section
open Finset Polynomial

section C
variable (p : ℕ) [Fact p.Prime] (n : ℕ)

/-- The standard additive character. -/
noncomputable abbrev psi : AddChar (ZMod p) ℂ := ZMod.stdAddChar

/-- The Gauss sum of the quadratic character. -/
noncomputable def tau : ℂ := ∑ x : ZMod p, ((c p x : ℤ) : ℂ) * psi p x

theorem psi_nat (j : ℕ) : psi p (j : ZMod p) = Complex.exp (2 * Real.pi * Complex.I * j / p) := by
  have := ZMod.stdAddChar_coe (N := p) (j : ℤ)
  simpa using this

theorem psi_pow (j : ℕ) : psi p (j : ZMod p) = (psi p 1) ^ j := by
  rw [← AddChar.map_nsmul_eq_pow]; simp

theorem psi_one_prim : IsPrimitiveRoot (psi p 1) p := by
  have h := psi_nat p 1
  simp only [Nat.cast_one, mul_one] at h
  rw [h]
  exact Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero

theorem psi_neg (x : ZMod p) : psi p x * psi p (-x) = 1 := by
  rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

theorem psi_sum (s : Finset (ZMod p)) (f : ZMod p → ZMod p) :
    ∏ x ∈ s, psi p (f x) = psi p (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, AddChar.map_add_eq_mul]

variable (hn : p = 2 * n + 1)
include hn

theorem tau_sq (h4 : p % 4 = 3) : tau p ^ 2 = -(p : ℂ) := by
  set X : MulChar (ZMod p) ℂ := (c p).ringHomComp (Int.castRingHom ℂ) with hX
  have h1 : X ≠ 1 := (MulChar.ringHomComp_ne_one_iff (RingHom.injective_int _)).2 (c_ne_one p (p_ne p n hn))
  have h2 : X.IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp _
  have h3 := gaussSum_sq h1 h2 (ZMod.isPrimitive_stdAddChar p)
  have h5 : gaussSum X (psi p) = tau p := by
    simp [gaussSum, tau, hX, MulChar.ringHomComp_apply]
  rw [h5, ZMod.card] at h3
  rw [h3, hX, MulChar.ringHomComp_apply, c_neg_one p n hn, if_neg (by omega)]
  simp

/-- The product over the first half. -/
noncomputable def Q : ℂ := ∏ k : Fin n, (psi p (v p n k) - psi p (-v p n k))

theorem Q_sq (h4 : p % 4 = 3) : Q p n ^ 2 = -(p : ℂ) := by
  have h1 := prod_half p n hn (fun x => if x = 0 then (1 : ℂ) else psi p x - psi p (-x)) (by simp)
  have h3 : ∀ k : Fin n, ((if v p n k = 0 then (1 : ℂ) else psi p (v p n k) - psi p (-v p n k)) *
      (if -v p n k = 0 then 1 else psi p (-v p n k) - psi p (- -v p n k))) =
      (-1) * (psi p (v p n k) - psi p (-v p n k)) ^ 2 := by
    intro k
    rw [if_neg (v_ne p n hn k), if_neg (neg_ne_zero.2 (v_ne p n hn k)), neg_neg]; ring
  have hodd : Odd n := by rw [Nat.odd_iff]; omega
  rw [Finset.prod_congr rfl fun k _ => h3 k, Finset.prod_mul_distrib, Finset.prod_pow, prod_const,
    card_univ, Fintype.card_fin, hodd.neg_one_pow] at h1
  change _ = -1 * Q p n ^ 2 at h1
  have h2 : ∏ x : ZMod p, (if x = 0 then (1 : ℂ) else psi p x - psi p (-x)) = p := by
    have hp2 : (2 : ZMod p) ≠ 0 := fun h => by
      have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
      have := Nat.le_of_dvd (by norm_num) this
      have := (Fact.out : p.Prime).two_le
      omega
    have e1 : ∀ x : ZMod p, (if x = 0 then (1 : ℂ) else psi p x - psi p (-x)) =
        (-psi p (-x)) * (if x = 0 then -1 else 1 - psi p (2 * x)) := by
      intro x
      split_ifs with h
      · subst h; simp
      · have : psi p (2 * x) = psi p x * psi p x := by rw [two_mul, AddChar.map_add_eq_mul]
        rw [this]
        linear_combination (-psi p x) * psi_neg p x
    rw [Finset.prod_congr rfl fun x _ => e1 x, Finset.prod_mul_distrib]
    have e2 : ∏ x : ZMod p, (-psi p (-x)) = -1 := by
      rw [Finset.prod_neg, card_univ, ZMod.card, psi_sum]
      have : ∑ x : ZMod p, -x = 0 := by
        have h := sum_zmod_half p hn (fun x : ZMod p => -x)
        rw [h]; simp
      rw [this, AddChar.map_zero_eq_one, mul_one]
      have : Odd p := by rw [Nat.odd_iff]; omega
      exact this.neg_one_pow
    have e3 : ∏ x : ZMod p, (if x = 0 then (-1 : ℂ) else 1 - psi p (2 * x)) =
        ∏ x : ZMod p, (if x = 0 then (-1 : ℂ) else 1 - psi p x) :=
      Fintype.prod_equiv (Equiv.mulLeft₀ (2 : ZMod p) hp2) _ _ fun x => by
        change _ = if 2 * x = 0 then _ else _
        simp [hp2]
    have e4 : ∏ x : ZMod p, (if x = 0 then (-1 : ℂ) else 1 - psi p x) = -p := by
      have := sum_zmod_range (M := Additive ℂ) p (fun x => Additive.ofMul (if x = 0 then (-1 : ℂ) else 1 - psi p x))
      have h := congrArg Additive.toMul this
      simp only [toMul_sum, toMul_ofMul] at h
      rw [h]
      have hpp : p = (2 * n) + 1 := hn
      have hr := IsPrimitiveRoot.prod_one_sub_pow_eq_order (n := 2 * n) (μ := psi p 1)
        (by rw [← hn]; exact psi_one_prim p)
      have hr' : ∏ i ∈ range p, (if (i : ZMod p) = 0 then (-1 : ℂ) else 1 - psi p (i : ZMod p)) =
          ∏ i ∈ range (2 * n + 1), (if (i : ZMod p) = 0 then (-1 : ℂ) else 1 - psi p (i : ZMod p)) := by
        rw [← hn]
      rw [hr', Finset.prod_range_succ']
      rw [Finset.prod_congr rfl (g := fun i => 1 - psi p 1 ^ (i + 1)), hr]
      · simp; rw [hn]; push_cast; ring
      · intro i hi
        rw [if_neg, psi_pow]
        rw [ZMod.natCast_eq_zero_iff]
        intro h
        have := Nat.le_of_dvd (by omega) h
        have := mem_range.1 hi
        omega
    rw [e2, e3, e4]; ring
  rw [h2] at h1
  linear_combination h1

theorem Q_form : ∃ R : ℝ, 0 < R ∧ Q p n = Complex.I ^ n * R := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨∏ k : Fin n, (2 * Real.sin (2 * Real.pi * ((k : ℕ) + 1) / p)), ?_, ?_⟩
  · refine Finset.prod_pos fun k _ => mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
    · positivity
    · rw [div_lt_iff₀ hp0]
      have : (2 : ℝ) * ((k : ℕ) + 1) < p := by
        have := k.2
        exact_mod_cast (by omega : 2 * ((k : ℕ) + 1) < p)
      nlinarith [Real.pi_pos]
  · have : Complex.I ^ n = ∏ _k : Fin n, Complex.I := by simp
    rw [Q, this, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    have h1 : psi p (v p n k) = Complex.exp (((2 * Real.pi * ((k : ℕ) + 1) / p : ℝ) : ℂ) * Complex.I) := by
      rw [v_eq p n hn, psi_nat]; congr 1; push_cast; ring
    have h2 : psi p (-v p n k) = Complex.exp (-((2 * Real.pi * ((k : ℕ) + 1) / p : ℝ) : ℂ) * Complex.I) := by
      have := psi_neg p (v p n k)
      rw [h1] at this
      rw [eq_comm, neg_mul, Complex.exp_neg]
      exact inv_eq_of_mul_eq_one_right this
    rw [h1, h2]
    push_cast [Complex.sin]
    have := Complex.I_sq
    set a := Complex.exp (2 * Real.pi * ((k : ℕ) + 1) / p * Complex.I)
    set b := Complex.exp (-(2 * Real.pi * ((k : ℕ) + 1) / p) * Complex.I)
    linear_combination (a - b) * this

theorem tau_eq (h4 : p % 4 = 3) : tau p = Complex.I * (Real.sqrt p : ℝ) := by
  have hpr := (Fact.out : p.Prime)
  obtain ⟨m, hm⟩ : ∃ m, p = 4 * m + 3 := ⟨p / 4, by omega⟩
  have hnm : n = 2 * m + 1 := by omega
  obtain ⟨R, hR, hQ⟩ := Q_form p n hn
  have hQ2 := Q_sq p n hn h4
  have ht2 := tau_sq p n hn h4
  obtain ⟨e, he, hte⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ tau p = e * Q p n := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (ht2.trans hQ2.symm) with h | h
    · exact ⟨1, Or.inl rfl, by simp [h]⟩
    · exact ⟨-1, Or.inr rfl, by simp [h]⟩
  have hroot : aeval (psi p 1) (F p n e) = 0 := by
    have e1 : aeval (psi p 1) (F p n e) = tau p - e * Q p n := by
      rw [tau, sum_zmod_range, Q, F]
      simp only [map_sub, map_sum, map_mul, map_prod, map_pow, aeval_X, aeval_C, eq_intCast]
      congr 1
      · refine sum_congr rfl fun j _ => ?_
        rw [psi_pow]
        simp
      · congr 1
        · simp
        rw [Finset.prod_range]
        refine prod_congr rfl fun k _ => ?_
        rw [← psi_pow, ← psi_pow, v_eq p n hn]
        congr 2
        rw [Nat.cast_sub (by have := k.2; omega)]; simp
    rw [e1, hte, sub_self]
  have hs := sign_of_root p n hn h4 e _ (psi_one_prim p) hroot
  have h2 := c_two p n hn m 3 hm (Or.inr rfl)
  have hs' : e = (-1) ^ m := by
    rw [h2, show m + 3 / 2 = m + 1 from rfl, pow_succ] at hs
    have : ((e - (-1) ^ m : ℤ) : ZMod p) = 0 := by push_cast at hs ⊢; rw [hs]; ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    rcases he with rfl | rfl <;> rcases neg_one_pow_eq_or ℤ m with h | h <;> rw [h] at this ⊢
    · have := Int.le_of_dvd (by norm_num) this; omega
    · have := Int.le_of_dvd (by norm_num) ((dvd_neg).2 this); omega
  have hI : Complex.I ^ n = (-1) ^ m * Complex.I := by
    rw [hnm, pow_succ, pow_mul, Complex.I_sq]
  have h3 : tau p = Complex.I * R := by
    rw [hte, hQ, hs', hI]; push_cast
    rw [← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  have h5 : R ^ 2 = p := by
    rw [h3, mul_pow, Complex.I_sq] at ht2
    have : ((R ^ 2 : ℝ) : ℂ) = ((p : ℝ) : ℂ) := by push_cast; linear_combination -ht2
    exact_mod_cast this
  rw [h3, ← h5, Real.sqrt_sq hR.le]
end C

end

/-! ### The value of `∑ (d/p)/d` and the mean of `∑_{d ∣ m} (d/p)` -/

section
open Finset Filter Topology

section D
variable (p : ℕ) [Fact p.Prime] (n : ℕ)

/-- Partial sums of the character over `0, ..., N-1`. -/
noncomputable def Cs (N : ℕ) : ℤ := ∑ i ∈ range N, c p (i : ZMod p)

/-- The weighted sum `∑ a (a/p)`. -/
noncomputable def T : ℤ := ∑ x : ZMod p, (x.val : ℤ) * c p x

/-- The partial sums of `∑ (d/p)/d`. -/
noncomputable def a (N : ℕ) : ℝ := ∑ i ∈ range N, ((c p (i : ZMod p) : ℤ) : ℝ) / i

theorem c_abs (x : ZMod p) : |c p x| ≤ 1 := by
  by_cases h : x = 0
  · subst h; rw [show c p 0 = 0 from MulChar.map_zero _]; simp
  · rcases mul_self_eq_one_iff.1 (c_sq p h) with h | h <;> rw [h] <;> simp

theorem c_abs' (x : ZMod p) : |((c p x : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast c_abs p x

variable (hn : p = 2 * n + 1)
include hn

theorem Cs_add (N : ℕ) : Cs p (N + p) = Cs p N := by
  rw [Cs, sum_range_add, ← Cs]
  have := sum_shift p (p_ne p n hn) (N : ZMod p)
  rw [sum_zmod_range] at this
  push_cast
  rw [this, add_zero]

theorem Cs_bound (N : ℕ) : |Cs p N| ≤ p := by
  have hp0 := (Fact.out : p.Prime).pos
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases h : N < p
    · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => c_abs p _).trans ?_)
      simp; omega
    · obtain ⟨M, rfl⟩ : ∃ M, N = M + p := ⟨N - p, by omega⟩
      rw [Cs_add p n hn]; exact ih M (by omega)

theorem a_cauchy : CauchySeq (a p) := by
  have h1 : Antitone (fun i : ℕ => (1 : ℝ) / (max i 1 : ℕ)) := by
    intro i j hij
    apply one_div_le_one_div_of_le
    · exact_mod_cast (by omega : 0 < max i 1)
    · exact_mod_cast (by omega : max i 1 ≤ max j 1)
  have h2 : Tendsto (fun i : ℕ => (1 : ℝ) / (max i 1 : ℕ)) atTop (𝓝 0) := by
    refine tendsto_one_div_atTop_nhds_zero_nat.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with i hi
    rw [max_eq_left hi]
  have h3 := h1.cauchySeq_series_mul_of_tendsto_zero_of_bounded (b := (p : ℝ))
    (z := fun i => ((c p (i : ZMod p) : ℤ) : ℝ)) h2 (fun N => by
      have := Cs_bound p n hn N
      rw [Cs] at this
      rw [Real.norm_eq_abs]
      exact_mod_cast this)
  convert h3 using 2 with N
  refine sum_congr rfl fun i _ => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [show c p 0 = 0 from MulChar.map_zero _]
  · rw [max_eq_left hi, smul_eq_mul]; ring

theorem gs_mul (d : ZMod p) : ∑ x, ((c p x : ℤ) : ℂ) * psi p (x * d) = tau p * ((c p d : ℤ) : ℂ) := by
  by_cases hd : d = 0
  · subst hd
    simp only [mul_zero, AddChar.map_zero_eq_one, mul_one, show c p 0 = 0 from MulChar.map_zero _]
    have := quadraticChar_sum_zero (ringChar_ne p (p_ne p n hn))
    simp only [Int.cast_zero, mul_zero]
    exact_mod_cast this
  · rw [tau, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight₀ d hd) _ _ fun x => ?_
    change _ = ((c p (x * d) : ℤ) : ℂ) * psi p (x * d) * _
    rw [c_mul]
    have : ((c p d : ℤ) : ℂ) * ((c p d : ℤ) : ℂ) = 1 := by exact_mod_cast c_sq p hd
    push_cast
    linear_combination (-((c p x : ℤ) : ℂ) * psi p (x * d)) * this

omit hn in
theorem psi_norm (x : ZMod p) : ‖psi p x‖ = 1 := AddChar.norm_apply _ _

theorem series_x (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    tau p * ((∑' d : ℕ, ((c p (d : ZMod p) : ℤ) : ℝ) / d * x ^ d : ℝ) : ℂ) =
      ∑ y : ZMod p, ((c p y : ℤ) : ℂ) * (-Complex.log (1 - x * psi p y)) := by
  have hs : HasSum (fun d : ℕ => ∑ y : ZMod p, ((c p y : ℤ) : ℂ) * ((x * psi p y) ^ d / d))
      (∑ y : ZMod p, ((c p y : ℤ) : ℂ) * (-Complex.log (1 - x * psi p y))) := by
    refine hasSum_sum fun y _ => HasSum.mul_left _ (Complex.hasSum_taylorSeries_neg_log ?_)
    rw [norm_mul, psi_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le]; exact h1
  have e : ∀ d : ℕ, ∑ y : ZMod p, ((c p y : ℤ) : ℂ) * ((x * psi p y) ^ d / d) =
      tau p * ((((c p (d : ZMod p) : ℤ) : ℝ) / d * x ^ d : ℝ) : ℂ) := by
    intro d
    have := gs_mul p n hn d
    have e1 : ∀ y : ZMod p, ((c p y : ℤ) : ℂ) * ((x * psi p y) ^ d / d) =
        (((c p y : ℤ) : ℂ) * psi p (y * d)) * (x ^ d / d) := by
      intro y
      have : psi p (y * d) = psi p y ^ d := by
        rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm]
      rw [this, mul_pow]; ring
    rw [Finset.sum_congr rfl fun y _ => e1 y, ← Finset.sum_mul, this]
    push_cast; ring
  simp_rw [e] at hs
  rw [← hs.tsum_eq, tsum_mul_left, Complex.ofReal_tsum]

theorem arg_val (y : ZMod p) (hy : y ≠ 0) : 1 - psi p y ∈ Complex.slitPlane ∧
    (Complex.log (1 - psi p y)).im = Real.pi * y.val / p - Real.pi / 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hv0 : 0 < y.val := Nat.pos_of_ne_zero (by rwa [Ne, ZMod.val_eq_zero])
  have hv1 := ZMod.val_lt y
  set t : ℝ := Real.pi * y.val / p with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t < Real.pi := by
    rw [ht, div_lt_iff₀ hp0]
    have : (y.val : ℝ) < p := by exact_mod_cast hv1
    nlinarith [Real.pi_pos]
  have h1 : psi p y = Complex.exp (2 * t * Complex.I) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val y]
    rw [psi_nat]; congr 1; rw [ht]; push_cast; ring
  have hs := Real.sin_pos_of_pos_of_lt_pi ht0 ht1
  have h2 : 1 - psi p y = ((2 * Real.sin t : ℝ) : ℂ) * Complex.exp (((t - Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [h1]
    have e1 : Complex.exp (((t - Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.exp (t * Complex.I) * (-Complex.I) := by
      push_cast
      rw [sub_mul, Complex.exp_sub, Complex.exp_pi_div_two_mul_I, div_eq_mul_inv, Complex.inv_I]
    have e2 : Complex.exp (2 * t * Complex.I) = Complex.exp (t * Complex.I) * Complex.exp (t * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; ring
    have e3 : Complex.exp (-(t : ℂ) * Complex.I) * Complex.exp (t * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [e1, e2]
    push_cast [Complex.sin]
    have hI := Complex.I_sq
    set u := Complex.exp (t * Complex.I)
    set w := Complex.exp (-(t : ℂ) * Complex.I)
    linear_combination (-1 : ℂ) * e3 + (w * u - u * u) * hI
  have hne : Complex.exp (((t - Real.pi / 2 : ℝ) : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hlog : (Complex.log (1 - psi p y)).im = t - Real.pi / 2 := by
    rw [h2, Complex.log_ofReal_mul (by positivity) hne, Complex.log_exp]
    · simp
    · simp; linarith [Real.pi_pos]
    · simp; linarith [Real.pi_pos]
  refine ⟨?_, hlog⟩
  rw [Complex.mem_slitPlane_iff_arg]
  constructor
  · rw [← Complex.log_im, hlog]; linarith
  · rw [h2]; exact mul_ne_zero (by exact_mod_cast (by positivity : (2 * Real.sin t : ℝ) ≠ 0)) hne

theorem L_value (h4 : p % 4 = 3) :
    Tendsto (a p) atTop (𝓝 (-(Real.pi / (p * Real.sqrt p)) * T p)) := by
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (a_cauchy p n hn)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := Real.tendsto_tsum_powerSeries_nhdsWithin_lt (f := fun i : ℕ => ((c p (i : ZMod p) : ℤ) : ℝ) / i) hl
  have h2 : Tendsto (fun x : ℝ => tau p * ((∑' d : ℕ, ((c p (d : ZMod p) : ℤ) : ℝ) / d * x ^ d : ℝ) : ℂ))
      (𝓝[<] 1) (𝓝 (tau p * l)) :=
    (((Complex.continuous_ofReal.tendsto l).comp h1).const_mul (tau p))
  have h3 : Tendsto (fun x : ℝ => ∑ y : ZMod p, ((c p y : ℤ) : ℂ) * (-Complex.log (1 - x * psi p y)))
      (𝓝[<] 1) (𝓝 (∑ y : ZMod p, ((c p y : ℤ) : ℂ) * (-Complex.log (1 - (1 : ℝ) * psi p y)))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (tendsto_finsetSum _ fun y _ => ?_)
    by_cases hy : y = 0
    · subst hy; simp [show c p 0 = 0 from MulChar.map_zero _]
    · refine Tendsto.const_mul _ (Tendsto.neg ?_)
      have : ContinuousAt (fun x : ℝ => Complex.log (1 - x * psi p y)) 1 := by
        refine ContinuousAt.clog (by fun_prop) ?_
        simpa using (arg_val p n hn y hy).1
      exact this
  have h4' := tendsto_nhds_unique (h2.congr' (by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
    exact series_x p n hn x hx.1 hx.2)) h3
  rw [tau_eq p n hn h4] at h4'
  have h5 := congrArg Complex.im h4'
  have h6 : ∀ y : ZMod p, (((c p y : ℤ) : ℂ) * (-Complex.log (1 - (1 : ℝ) * psi p y))).im =
      ((c p y : ℤ) : ℝ) * (Real.pi / 2) - Real.pi / p * (((y.val : ℤ) * c p y : ℤ) : ℝ) := by
    intro y
    by_cases hy : y = 0
    · subst hy; simp [show c p 0 = 0 from MulChar.map_zero _]
    · have := (arg_val p n hn y hy).2
      rw [show (((c p y : ℤ) : ℂ)) = ((((c p y : ℤ) : ℝ)) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul]
      rw [Complex.neg_im, Complex.ofReal_one, one_mul, this]
      push_cast; ring
  rw [Complex.im_sum, Finset.sum_congr rfl fun y _ => h6 y, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Int.cast_sum, ← Int.cast_sum, quadraticChar_sum_zero (ringChar_ne p (p_ne p n hn)),
    ← T] at h5
  have h7 : l = -(Real.pi / (p * Real.sqrt p)) * T p := by
    have hs : 0 < Real.sqrt p := Real.sqrt_pos.2 hp0
    have : (Complex.I * (Real.sqrt p : ℝ) * (l : ℂ)).im = Real.sqrt p * l := by simp
    rw [this] at h5
    field_simp
    field_simp at h5
    simp at h5
    linarith
  rw [← h7]; exact hl

/-- `∑_{m ≤ N} ∑_{d ∣ m} (d/p)`. -/
noncomputable def G (N : ℕ) : ℤ := ∑ m ∈ Ioc 0 N, ∑ d ∈ m.divisors, c p (d : ZMod p)

/-- The character as an arithmetic function. -/
noncomputable def cA : ArithmeticFunction ℤ :=
  ⟨fun d => c p (d : ZMod p), by simp [show c p 0 = 0 from MulChar.map_zero _]⟩

omit hn in
theorem cA_zeta (m : ℕ) : (cA p * ArithmeticFunction.zeta) m = ∑ d ∈ m.divisors, c p (d : ZMod p) := by
  rw [ArithmeticFunction.coe_mul_zeta_apply]; rfl

omit hn in
theorem G_eq (N : ℕ) : G p N = ∑ d ∈ Ioc 0 N, c p (d : ZMod p) * (N / d : ℕ) := by
  have := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum (cA p) N
  simp only [cA_zeta] at this
  exact this

theorem G_bound (N : ℕ) : |(G p N : ℝ) - N * a p (Nat.sqrt N + 1)| ≤ (1 + 2 * p) * Nat.sqrt N := by
  set M := Nat.sqrt N with hM
  have hMN : M ≤ N := Nat.sqrt_le_self N
  have hlt : N < (M + 1) * (M + 1) := Nat.lt_succ_sqrt N
  have hle : M * M ≤ N := Nat.sqrt_le N
  have hsplit : G p N = ∑ d ∈ Ioc 0 M, c p (d : ZMod p) * (N / d : ℕ) +
      ∑ d ∈ Ioc M N, c p (d : ZMod p) * (N / d : ℕ) := by
    rw [G_eq, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le M) hMN]
  have h2 : |∑ d ∈ Ioc M N, c p (d : ZMod p) * (N / d : ℕ)| ≤ 2 * p * M := by
    have e1 : ∀ d ∈ Ioc M N, c p (d : ZMod p) * (N / d : ℕ) =
        ∑ e ∈ Ioc 0 M, if d * e ≤ N then c p (d : ZMod p) else 0 := by
      intro d hd
      rw [mem_Ioc] at hd
      rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      congr 2
      have : (Ioc 0 M).filter (fun e => d * e ≤ N) = Ioc 0 (N / d) := by
        ext e
        simp only [mem_filter, mem_Ioc]
        have hd0 : 0 < d := by omega
        rw [Nat.le_div_iff_mul_le hd0, mul_comm e d]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩
          refine ⟨⟨h1, ?_⟩, h3⟩
          by_contra hh
          have : (M + 1) * (M + 1) ≤ d * e := Nat.mul_le_mul (by omega) (by omega)
          omega
      rw [this]; simp
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have e2 : ∀ e ∈ Ioc 0 M, |∑ d ∈ Ioc M N, if d * e ≤ N then c p (d : ZMod p) else 0| ≤ 2 * p := by
      intro e he
      rw [mem_Ioc] at he
      have hMe : M ≤ N / e := by
        rw [Nat.le_div_iff_mul_le he.1]
        exact (Nat.mul_le_mul_left M he.2).trans hle
      have : (Ioc M N).filter (fun d => d * e ≤ N) = Ico (M + 1) (N / e + 1) := by
        ext d
        simp only [mem_filter, mem_Ioc, mem_Ico]
        rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le he.1]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩
          exact ⟨⟨h1, (Nat.le_mul_of_pos_right d he.1).trans h3⟩, h3⟩
      rw [← Finset.sum_filter, this, Finset.sum_Ico_eq_sub _ (by omega)]
      have a1 := Cs_bound p n hn (N / e + 1)
      have a2 := Cs_bound p n hn (M + 1)
      rw [Cs] at a1 a2
      exact (abs_sub _ _).trans (by linarith)
    refine (Finset.sum_le_sum e2).trans ?_
    simp; ring_nf; rfl
  have h1 : |((∑ d ∈ Ioc 0 M, c p (d : ZMod p) * (N / d : ℕ) : ℤ) : ℝ) - N * a p (M + 1)| ≤ M := by
    have e : a p (M + 1) = ∑ d ∈ Ioc 0 M, ((c p (d : ZMod p) : ℤ) : ℝ) / d := by
      rw [a, Finset.sum_range_succ', ← Finset.sum_Ioc_consecutive _ le_rfl (Nat.zero_le M)]
      simp only [Nat.cast_zero, div_zero, add_zero, Ioc_self, sum_empty, zero_add]
      rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun i : ℕ => ((c p (i : ZMod p) : ℤ) : ℝ) / i) 0 M 1]
      rfl
    rw [e, Finset.mul_sum]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ d ∈ Ioc 0 M, |((c p (d : ZMod p) : ℤ) : ℝ) * ((N / d : ℕ) : ℝ) - N * (((c p (d : ZMod p) : ℤ) : ℝ) / d)| ≤ 1 := by
      intro d hd
      rw [mem_Ioc] at hd
      have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
      have b1 : ((N / d : ℕ) : ℝ) ≤ N / d := Nat.cast_div_le
      have b2 : (N : ℝ) / d < (N / d : ℕ) + 1 := by
        rw [div_lt_iff₀ hd0]
        have := Nat.lt_div_mul_add (a := N) hd.1
        have h : N < (N / d + 1) * d := by rw [add_mul, one_mul]; exact this
        exact_mod_cast h
      rw [show ((c p (d : ZMod p) : ℤ) : ℝ) * ((N / d : ℕ) : ℝ) - N * (((c p (d : ZMod p) : ℤ) : ℝ) / d) =
        ((c p (d : ZMod p) : ℤ) : ℝ) * (((N / d : ℕ) : ℝ) - N / d) by ring, abs_mul]
      have b3 : |((N / d : ℕ) : ℝ) - N / d| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      calc _ ≤ 1 * 1 := mul_le_mul (c_abs' p _) b3 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have h2' : |((∑ d ∈ Ioc M N, c p (d : ZMod p) * (N / d : ℕ) : ℤ) : ℝ)| ≤ 2 * p * M := by exact_mod_cast h2
  rw [hsplit, Int.cast_add, show ∀ x y z : ℝ, x + y - z = (x - z) + y by intros; ring]
  refine (abs_add_le _ _).trans ?_
  linarith

theorem G_tendsto (l : ℝ) (hl : Tendsto (a p) atTop (𝓝 l)) :
    Tendsto (fun N : ℕ => (G p N : ℝ) / N) atTop (𝓝 l) := by
  have hsq : Tendsto (fun N : ℕ => Nat.sqrt N) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b * b)] with N hN
    exact Nat.le_sqrt.2 hN
  have h1 : Tendsto (fun N : ℕ => a p (Nat.sqrt N + 1)) atTop (𝓝 l) :=
    hl.comp ((tendsto_add_atTop_nat 1).comp hsq)
  have h2 : Tendsto (fun N : ℕ => (1 + 2 * (p : ℝ)) * (1 / (Nat.sqrt N : ℝ))) atTop (𝓝 0) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hsq
    simpa using this.const_mul (1 + 2 * (p : ℝ))
  have h3 : Tendsto (fun N : ℕ => (G p N : ℝ) / N - a p (Nat.sqrt N + 1)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hM : (0 : ℝ) < Nat.sqrt N := by exact_mod_cast Nat.sqrt_pos.2 hN
    have hM2 : (Nat.sqrt N : ℝ) * Nat.sqrt N ≤ N := by exact_mod_cast Nat.sqrt_le N
    have hb := G_bound p n hn N
    have e : (G p N : ℝ) / N - a p (Nat.sqrt N + 1) = ((G p N : ℝ) - N * a p (Nat.sqrt N + 1)) / N := by
      field_simp
    rw [e, Real.norm_eq_abs, abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
    refine hb.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hM]; exact hM2
  simpa using h3.add h1
theorem T_eq (h4 : p % 4 = 3) : (2 - c p 2) * T p = -(p * S p n) := by
  have hc : c p (-1) = -1 := by rw [c_neg_one p n hn, if_neg (by omega)]
  have hneg : ∀ x : ZMod p, c p (-x) = -c p x := fun x => by
    rw [show -x = -1 * x by ring, c_mul, hc]; ring
  have hp2 : (2 : ZMod p) ≠ 0 := fun h => by
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    have := (Fact.out : p.Prime).two_le
    omega
  have hval : ∀ j : ℕ, j < p → ((j : ZMod p)).val = j := fun j hj => ZMod.val_cast_of_lt hj
  have hval' : ∀ j : ℕ, 0 < j → j < p → ((-(j : ZMod p))).val = p - j := fun j h0 hj => by
    have : (-(j : ZMod p)) = ((p - j : ℕ) : ZMod p) := by
      rw [Nat.cast_sub hj.le]; simp
    rw [this, hval _ (by omega)]
  set U : ℤ := ∑ k : Fin n, (((k : ℕ) + 1 : ℕ) : ℤ) * c p (v p n k) with hU
  have h1 : T p = 2 * U - p * S p n := by
    rw [T, sum_zmod_half p hn (fun x => (x.val : ℤ) * c p x), S, hU, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    simp only [ZMod.val_zero, Nat.cast_zero, zero_mul, zero_add]
    refine sum_congr rfl fun k _ => ?_
    have hk := k.2
    change ((v p n k).val : ℤ) * c p (v p n k) + ((-v p n k).val : ℤ) * c p (-v p n k) = _
    rw [hneg, v_eq p n hn, hval _ (by omega), hval' _ (by omega) (by omega), Nat.cast_sub (by omega)]
    ring
  have h2 : T p = c p 2 * (4 * U - p * S p n) := by
    have e : T p = ∑ x : ZMod p, ((2 * x).val : ℤ) * c p (2 * x) :=
      (Fintype.sum_equiv (Equiv.mulLeft₀ (2 : ZMod p) hp2) _ _ fun x => rfl).symm
    rw [e, sum_zmod_half p hn (fun x => ((2 * x).val : ℤ) * c p (2 * x)), S, hU, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    simp only [mul_zero, ZMod.val_zero, Nat.cast_zero, zero_mul, zero_add]
    refine sum_congr rfl fun k _ => ?_
    have hk := k.2
    change ((2 * v p n k).val : ℤ) * c p (2 * v p n k) + ((2 * -v p n k).val : ℤ) * c p (2 * -v p n k) = _
    have e1 : 2 * v p n k = ((2 * ((k : ℕ) + 1) : ℕ) : ZMod p) := by rw [v]; push_cast; ring
    rw [mul_neg, hneg, c_mul, e1, hval _ (by omega), hval' _ (by omega) (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have h3 := c_sq p hp2
  have h4 : c p 2 * T p = 4 * U - p * S p n := by
    rw [h2]; linear_combination (4 * U - p * S p n) * h3
  linear_combination 2 * h1 - h4
end D

end

/-! ### Counting ideals of a quadratic field by their norm -/

section
open Finset Ideal NumberField

section E
variable (K : Type) [Field K] [NumberField K]

/-- The number of ideals of norm `m`. -/
noncomputable def cnt (m : ℕ) : ℕ := Nat.card {I : Ideal (𝓞 K) // absNorm I = m}

instance fin_cnt (m : ℕ) : Finite {I : Ideal (𝓞 K) // absNorm I = m} :=
  Ideal.finite_setOfPred_absNorm_eq m

variable {K}

theorem nat_mem {I : Ideal (𝓞 K)} {m : ℕ} (h : absNorm I = m) : span {(m : 𝓞 K)} ≤ I :=
  (span_singleton_le_iff_mem _).2 (h ▸ absNorm_mem I)

theorem cop_top {m k : ℕ} (hmk : m.Coprime k) : span {(m : 𝓞 K)} ⊔ span {(k : 𝓞 K)} = ⊤ := by
  rw [← Ideal.span_insert, Ideal.eq_top_iff_one, Ideal.mem_span_pair]
  have := Nat.isCoprime_iff_coprime.2 hmk
  obtain ⟨a, b, h⟩ := this
  exact ⟨a, b, by exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 K) h⟩

theorem split_mul {m k : ℕ} (hmk : m.Coprime k) (I : Ideal (𝓞 K)) (hI : absNorm I = m * k) :
    (I ⊔ span {(m : 𝓞 K)}) * (I ⊔ span {(k : 𝓞 K)}) = I := by
  apply le_antisymm
  · rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
    refine sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_left) (sup_le Ideal.mul_le_right ?_)
    rw [Ideal.span_singleton_mul_span_singleton]
    have := nat_mem hI
    rwa [Nat.cast_mul] at this
  · calc I = I * (span {(m : 𝓞 K)} ⊔ span {(k : 𝓞 K)}) := by rw [cop_top hmk, Ideal.mul_top]
      _ = I * span {(m : 𝓞 K)} ⊔ I * span {(k : 𝓞 K)} := Ideal.mul_sup _ _ _
      _ ≤ _ := by
        refine sup_le ?_ (Ideal.mul_mono le_sup_left le_sup_right)
        rw [mul_comm I]
        exact Ideal.mul_mono le_sup_right le_sup_left

theorem split_norm {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hmk : m.Coprime k) (I : Ideal (𝓞 K))
    (hI : absNorm I = m * k) :
    absNorm (I ⊔ span {(m : 𝓞 K)}) = m ∧ absNorm (I ⊔ span {(k : 𝓞 K)}) = k := by
  have key : ∀ a b : ℕ, a.Coprime b → absNorm I = a * b → absNorm (I ⊔ span {(a : 𝓞 K)}) ∣ a := by
    intro a b hab h
    have h1 : absNorm (I ⊔ span {(a : 𝓞 K)}) ∣ a * b := h ▸ absNorm_dvd_absNorm_of_le le_sup_left
    have h2 : absNorm (I ⊔ span {(a : 𝓞 K)}) ∣ a ^ Module.finrank ℤ (𝓞 K) :=
      absNorm_span_natCast (S := 𝓞 K) a ▸ absNorm_dvd_absNorm_of_le le_sup_right
    exact (Nat.Coprime.coprime_dvd_left h2 (hab.pow_left _)).dvd_of_dvd_mul_right h1
  have h1 := Nat.le_of_dvd hm (key m k hmk hI)
  have h2 := Nat.le_of_dvd hk (key k m hmk.symm (by rw [hI, mul_comm]))
  have h3 := congrArg absNorm (split_mul hmk I hI)
  rw [_root_.map_mul, hI] at h3
  constructor <;> nlinarith

theorem merge_sup {m k : ℕ} (hmk : m.Coprime k) (J L : Ideal (𝓞 K)) (hJ : absNorm J = m)
    (hL : absNorm L = k) : J * L ⊔ span {(m : 𝓞 K)} = J := by
  apply le_antisymm (sup_le Ideal.mul_le_left (nat_mem hJ))
  have h : L ⊔ span {(m : 𝓞 K)} = ⊤ := by
    rw [eq_top_iff, ← cop_top (K := K) hmk]
    exact sup_le le_sup_right ((nat_mem hL).trans le_sup_left)
  calc J = J * (L ⊔ span {(m : 𝓞 K)}) := by rw [h, Ideal.mul_top]
    _ = J * L ⊔ J * span {(m : 𝓞 K)} := Ideal.mul_sup _ _ _
    _ ≤ _ := sup_le_sup_left Ideal.mul_le_right _

theorem cnt_mul {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hmk : m.Coprime k) :
    cnt K (m * k) = cnt K m * cnt K k := by
  rw [cnt, cnt, cnt, ← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun I => (⟨I.1 ⊔ span {(m : 𝓞 K)}, (split_norm hm hk hmk I.1 I.2).1⟩,
        ⟨I.1 ⊔ span {(k : 𝓞 K)}, (split_norm hm hk hmk I.1 I.2).2⟩)
      invFun := fun x => ⟨x.1.1 * x.2.1, by rw [_root_.map_mul, x.1.2, x.2.2]⟩
      left_inv := fun I => Subtype.ext (split_mul hmk I.1 I.2)
      right_inv := fun x => Prod.ext (Subtype.ext (merge_sup hmk _ _ x.1.2 x.2.2))
        (Subtype.ext (by
          change x.1.1 * x.2.1 ⊔ _ = _
          rw [mul_comm]; exact merge_sup hmk.symm _ _ x.2.2 x.1.2)) }

theorem cnt_one : cnt K 1 = 1 := by
  rw [cnt, Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b => Subtype.ext ((absNorm_eq_one_iff.1 a.2).trans (absNorm_eq_one_iff.1 b.2).symm)⟩,
    ⟨⟨⊤, absNorm_top⟩⟩⟩

variable {q : ℕ} (hq : q.Prime)

/-- Ideals divisible by `P` correspond to their quotients. -/
theorem cnt_div (P : Ideal (𝓞 K)) (r : ℕ) (hr : 0 < r) (hP : absNorm P = r) (m : ℕ) :
    Nat.card {I : Ideal (𝓞 K) // absNorm I = r * m ∧ P ∣ I} = cnt K m := by
  have hP0 : P ≠ 0 := by
    rintro rfl; simp at hP; omega
  rw [cnt]
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun J => ⟨P * J.1, by rw [_root_.map_mul, hP, J.2], dvd_mul_right _ _⟩) ⟨?_, ?_⟩)
  · intro a b h
    exact Subtype.ext (mul_left_cancel₀ hP0 (congrArg Subtype.val h))
  · rintro ⟨I, hI, J, rfl⟩
    refine ⟨⟨J, ?_⟩, rfl⟩
    rw [_root_.map_mul, hP] at hI
    exact Nat.eq_of_mul_eq_mul_left hr hI

theorem cnt_split (P : Ideal (𝓞 K)) (m : ℕ) :
    cnt K m = Nat.card {I : Ideal (𝓞 K) // absNorm I = m ∧ P ∣ I} +
      Nat.card {I : Ideal (𝓞 K) // absNorm I = m ∧ ¬ P ∣ I} := by
  classical
  have : Fintype {I : Ideal (𝓞 K) // absNorm I = m} := Fintype.ofFinite _
  rw [cnt, ← Nat.card_congr (Equiv.sumCompl (fun I : {I : Ideal (𝓞 K) // absNorm I = m} => P ∣ I.1)),
    Nat.card_sum]
  congr 1
  · exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ (fun I => P ∣ I))
  · exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ (fun I => ¬ P ∣ I))

include hq

theorem exists_prime (I : Ideal (𝓞 K)) (h : q ∣ absNorm I) :
    ∃ Q : Ideal (𝓞 K), Prime Q ∧ Q ∣ span {(q : 𝓞 K)} ∧ Q ∣ I := by
  obtain ⟨P, hP, hu, hd⟩ := exists_isMaximal_dvd_of_dvd_absNorm' hq I h
  have hmem : (q : 𝓞 K) ∈ P := by
    have : (q : ℤ) ∈ P.under ℤ := by rw [hu]; exact mem_span_singleton_self _
    simpa [Ideal.under, Ideal.mem_comap] using this
  have hP0 : P ≠ ⊥ := by
    rintro rfl
    simp at hmem
    exact hq.ne_zero hmem
  exact ⟨P, Ideal.prime_of_isPrime hP0 hP.isPrime, dvd_span_singleton.2 hmem, hd⟩

theorem prime_of_norm (P : Ideal (𝓞 K)) (h : absNorm P = q) : Prime P := by
  have h1 : P.IsPrime := isPrime_of_irreducible_absNorm (by rw [h]; exact hq)
  refine Ideal.prime_of_isPrime ?_ h1
  rintro rfl
  simp at h; exact hq.ne_zero h.symm

theorem eq_of_prime_dvd {P Q : Ideal (𝓞 K)} (hQ : Prime Q) (hP : Prime P) (h : Q ∣ P) : Q = P :=
  associated_iff_eq.1 (hQ.associated_of_dvd hP h)

variable (hrank : Module.finrank ℤ (𝓞 K) = 2)
include hrank

theorem norm_q : absNorm (span {(q : 𝓞 K)}) = q ^ 2 := by rw [absNorm_span_natCast, hrank]

theorem eq_of_dvd_of_norm {A B : Ideal (𝓞 K)} (h : A ∣ B) (h1 : absNorm A = absNorm B)
    (h0 : absNorm B ≠ 0) : A = B := by
  obtain ⟨C, rfl⟩ := h
  rw [_root_.map_mul] at h1 h0
  have : absNorm C = 1 := by
    have h2 : absNorm A ≠ 0 := left_ne_zero_of_mul h0
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h2) (by omega)
  rw [absNorm_eq_one_iff.1 this, Ideal.mul_top]

theorem case_split (h : cnt K q = 2) (k : ℕ) : cnt K (q ^ k) = k + 1 := by
  obtain ⟨P1, P2, hne, -⟩ := Nat.card_eq_two_iff.1 h
  have p1 := prime_of_norm hq P1.1 P1.2
  have p2 := prime_of_norm hq P2.1 P2.2
  have hne' : P1.1 ≠ P2.1 := fun h => hne (Subtype.ext h)
  have hprod : P1.1 * P2.1 = span {(q : 𝓞 K)} := by
    apply eq_of_dvd_of_norm hq hrank
    · have d1 : P1.1 ∣ span {(q : 𝓞 K)} := Ideal.dvd_iff_le.2 (nat_mem P1.2)
      obtain ⟨C, hC⟩ := d1
      have d2 : P2.1 ∣ P1.1 * C := hC ▸ Ideal.dvd_iff_le.2 (nat_mem P2.2)
      rcases p2.dvd_or_dvd d2 with h | h
      · exact absurd (eq_of_prime_dvd hq p2 p1 h).symm hne'
      · rw [hC]; exact mul_dvd_mul_left _ h
    · rw [norm_q hq hrank, _root_.map_mul, P1.2, P2.2, sq]
    · rw [norm_q hq hrank]; exact pow_ne_zero _ hq.ne_zero
  have huniq : ∀ j : ℕ, ∀ I : Ideal (𝓞 K), absNorm I = q ^ j → ¬ P1.1 ∣ I → I = P2.1 ^ j := by
    intro j
    induction j with
    | zero => intro I hI _; rw [pow_zero] at hI ⊢; rw [absNorm_eq_one_iff.1 hI, Ideal.one_eq_top]
    | succ j ih =>
      intro I hI hnd
      obtain ⟨Q, hQ, hQq, hQI⟩ := exists_prime hq I (hI ▸ dvd_pow_self q (by omega))
      rw [← hprod] at hQq
      have : Q = P2.1 := by
        rcases hQ.dvd_or_dvd hQq with h | h
        · exact absurd (eq_of_prime_dvd hq hQ p1 h ▸ hQI) hnd
        · exact eq_of_prime_dvd hq hQ p2 h
      subst this
      obtain ⟨J, rfl⟩ := hQI
      rw [_root_.map_mul, P2.2, pow_succ'] at hI
      rw [ih J (Nat.eq_of_mul_eq_mul_left hq.pos hI) (fun h => hnd (h.mul_left _)), pow_succ']
  have hnd : ∀ j : ℕ, ¬ P1.1 ∣ P2.1 ^ j := fun j h =>
    hne' (eq_of_prime_dvd hq p1 p2 (p1.dvd_of_dvd_pow h))
  induction k with
  | zero => simpa using cnt_one
  | succ k ih =>
    rw [cnt_split P1.1, pow_succ', cnt_div P1.1 q hq.pos P1.2, ih]
    congr 1
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨P2.1 ^ (k + 1), ?_, hnd _⟩⟩⟩
    · rw [huniq (k + 1) a.1 (by rw [a.2.1, pow_succ']) a.2.2, huniq (k + 1) b.1 (by rw [b.2.1, pow_succ']) b.2.2]
    · rw [map_pow, P2.2, pow_succ']

theorem case_ram (h : cnt K q = 1) (k : ℕ) : cnt K (q ^ k) = 1 := by
  obtain ⟨hs, ⟨P⟩⟩ := Nat.card_eq_one_iff_unique.1 h
  have p1 := prime_of_norm hq P.1 P.2
  have hprod : span {(q : 𝓞 K)} = P.1 * P.1 := by
    have d1 : P.1 ∣ span {(q : 𝓞 K)} := Ideal.dvd_iff_le.2 (nat_mem P.2)
    obtain ⟨C, hC⟩ := d1
    have h1 := congrArg absNorm hC
    rw [norm_q hq hrank, _root_.map_mul, P.2, sq] at h1
    have h2 := Nat.eq_of_mul_eq_mul_left hq.pos h1
    have := hs.elim ⟨C, h2.symm⟩ P
    rw [hC, ← this]
  induction k with
  | zero => simpa using cnt_one
  | succ k ih =>
    rw [cnt_split P.1, pow_succ', cnt_div P.1 q hq.pos P.2, ih]
    have : IsEmpty {I : Ideal (𝓞 K) // absNorm I = q * q ^ k ∧ ¬ P.1 ∣ I} := by
      refine ⟨fun ⟨I, hI, hnd⟩ => ?_⟩
      obtain ⟨Q, hQ, hQq, hQI⟩ := exists_prime hq I (hI ▸ dvd_mul_right _ _)
      rw [hprod] at hQq
      have : Q ∣ P.1 := (hQ.dvd_or_dvd hQq).elim id id
      exact hnd (eq_of_prime_dvd hq hQ p1 this ▸ hQI)
    rw [Nat.card_of_isEmpty]

theorem case_inert (h : cnt K q = 0) (k : ℕ) : cnt K (q ^ k) = if Even k then 1 else 0 := by
  have hno : ∀ I : Ideal (𝓞 K), absNorm I ≠ q := fun I hI => by
    have : IsEmpty {I : Ideal (𝓞 K) // absNorm I = q} := (Finite.card_eq_zero_iff).1 h
    exact this.false ⟨I, hI⟩
  have hqd : ∀ I : Ideal (𝓞 K), q ∣ absNorm I → span {(q : 𝓞 K)} ∣ I := by
    intro I hI
    obtain ⟨Q, hQ, hQq, hQI⟩ := exists_prime hq I hI
    have h1 : absNorm Q ∣ q ^ 2 := norm_q hq hrank ▸ absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.1 hQq)
    obtain ⟨i, hi, hn⟩ := (Nat.dvd_prime_pow hq).1 h1
    have : Q = span {(q : 𝓞 K)} := by
      interval_cases i
      · exact absurd (absNorm_eq_one_iff.1 hn) (fun h => hQ.not_isUnit (Ideal.isUnit_iff.2 h))
      · exact absurd (hn.trans (pow_one q)) (hno Q)
      · exact eq_of_dvd_of_norm hq hrank hQq (hn.trans (norm_q hq hrank).symm)
          (by rw [norm_q hq hrank]; exact pow_ne_zero _ hq.ne_zero)
    exact this ▸ hQI
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simpa using cnt_one
    | 1 => simpa using h
    | k + 2 =>
      rw [cnt_split (span {(q : 𝓞 K)}), show q ^ (k + 2) = q ^ 2 * q ^ k by ring,
        cnt_div _ (q ^ 2) (pow_pos hq.pos 2) (norm_q hq hrank), ih k (by omega)]
      have : IsEmpty {I : Ideal (𝓞 K) // absNorm I = q ^ 2 * q ^ k ∧ ¬ span {(q : 𝓞 K)} ∣ I} :=
        ⟨fun ⟨I, hI, hnd⟩ => hnd (hqd I (hI ▸ (dvd_pow_self q two_ne_zero).mul_right _))⟩
      rw [Nat.card_of_isEmpty, add_zero]
      simp [Nat.even_add]

end E

section E2
variable {K : Type} [Field K] [NumberField K] (hrank : Module.finrank ℤ (𝓞 K) = 2)
variable (p : ℕ) [Fact p.Prime]
include hrank

theorem cnt_eq (h : ∀ q : ℕ, q.Prime → (cnt K q : ℤ) = 1 + c p (q : ZMod p)) (m : ℕ) (hm : 0 < m) :
    (cnt K m : ℤ) = ∑ d ∈ m.divisors, c p (d : ZMod p) := by
  have hmult : (cA p).IsMultiplicative := by
    refine ⟨by simp [cA], fun {a b} _ => ?_⟩
    simp only [cA, ArithmeticFunction.coe_mk]
    rw [Nat.cast_mul, c_mul]
  have hmult2 := hmult.mul (ArithmeticFunction.isMultiplicative_zeta.natCast (R := ℤ))
  rw [← cA_zeta]
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => rw [cnt_one, hmult2.1]; rfl
  | prime_pow q k hq hk =>
    rw [cA_zeta, Nat.sum_divisors_prime_pow hq]
    have e : ∀ i ∈ range (k + 1), c p ((q ^ i : ℕ) : ZMod p) = (c p (q : ZMod p)) ^ i := fun i _ => by
      rw [Nat.cast_pow]; exact map_pow _ _ _
    rw [Finset.sum_congr rfl e]
    have h1 := h q hq
    by_cases h0 : (q : ZMod p) = 0
    · rw [h0, show c p 0 = 0 from MulChar.map_zero _] at h1 ⊢
      rw [case_ram hq hrank (by omega)]
      simp [Finset.sum_range_succ']
    · rcases mul_self_eq_one_iff.1 (c_sq p h0) with h2 | h2 <;> rw [h2] at h1 ⊢
      · rw [case_split hq hrank (by omega)]; simp
      · rw [case_inert hq hrank (by omega), neg_one_geom_sum]
        simp only [Nat.even_add_one]
        split_ifs <;> simp_all
  | coprime a b ha hb hab iha ihb =>
    rw [cnt_mul (by omega) (by omega) hab, hmult2.2 hab, Nat.cast_mul, iha (by omega), ihb (by omega)]
end E2

end

/-! ### Integers, units, discriminant and regulator of `ℚ(√-p)` -/

section
open Finset Ideal NumberField

section F
variable {K : Type} [Field K] [NumberField K]

theorem no_rat {p : ℕ} (hp : 0 < p) {a : K} (ha : a ^ 2 = -(p : K)) (r : ℚ) : algebraMap ℚ K r ≠ a := by
  rintro rfl
  have h : algebraMap ℚ K (r ^ 2 + p) = 0 := by rw [map_add, map_pow, ha]; simp
  have h2 : r ^ 2 + p = 0 := (map_eq_zero_iff _ (algebraMap ℚ K).injective).1 h
  have : (0 : ℚ) < p := by exact_mod_cast hp
  nlinarith [sq_nonneg r]

theorem indep {p : ℕ} (hp : 0 < p) {a : K} (ha : a ^ 2 = -(p : K)) (s t : ℚ)
    (h : algebraMap ℚ K s + algebraMap ℚ K t * a = 0) : s = 0 ∧ t = 0 := by
  have ht : t = 0 := by
    by_contra ht
    apply no_rat hp ha (-s / t)
    have ht' : (algebraMap ℚ K t) ≠ 0 := (map_ne_zero (algebraMap ℚ K)).2 ht
    rw [map_div₀, map_neg, div_eq_iff ht']
    linear_combination -h
  subst ht
  rw [map_zero, zero_mul, add_zero] at h
  exact ⟨(map_eq_zero_iff _ (algebraMap ℚ K).injective).1 h, rfl⟩

theorem lin_indep {p : ℕ} (hp : 0 < p) {a : K} (ha : a ^ 2 = -(p : K)) : LinearIndependent ℚ ![(1 : K), a] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  rw [Algebra.smul_def, Algebra.smul_def, mul_one] at h
  exact indep hp ha s t h

theorem trace_a {p : ℕ} (hp : 0 < p) {a : K} (ha : a ^ 2 = -(p : K)) (hK : Module.finrank ℚ K = 2) :
    Algebra.trace ℚ K a = 0 ∧ ∀ x : K, ∃ r s : ℚ, x = algebraMap ℚ K r + algebraMap ℚ K s * a := by
  have hl := lin_indep hp ha
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin 2) ℚ K, ⇑b = ![(1 : K), a] :=
    ⟨basisOfLinearIndependentOfCardEqFinrank hl (by rw [hK]; rfl), by simp⟩
  have b0 : b 0 = 1 := by rw [hb]; rfl
  have b1 : b 1 = a := by rw [hb]; rfl
  constructor
  · rw [Algebra.trace_eq_matrix_trace b, Matrix.trace_fin_two, Algebra.leftMulMatrix_eq_repr_mul,
      Algebra.leftMulMatrix_eq_repr_mul, b0, b1, mul_one, ← sq, ha, ← b1, b.repr_self]
    have : (-(p : K)) = (-(p : ℚ)) • b 0 := by rw [b0, Algebra.smul_def]; simp
    rw [this, map_smul, b.repr_self]
    simp
  · intro x
    refine ⟨b.repr x 0, b.repr x 1, ?_⟩
    conv_lhs => rw [← b.sum_repr x]
    rw [Fin.sum_univ_two, b0, b1, Algebra.smul_def, Algebra.smul_def, mul_one]

theorem trace_int (x : K) (hx : IsIntegral ℤ x) : ∃ z : ℤ, Algebra.trace ℚ K x = z := by
  have := Algebra.isIntegral_trace (L := ℚ) hx
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact ⟨z, by simpa using hz.symm⟩

theorem exists_theta {p m : ℕ} (hp : p.Prime) (hm : p + 1 = 4 * m) {a : K} (ha : a ^ 2 = -(p : K))
    (hK : Module.finrank ℚ K = 2) :
    ∃ t : 𝓞 K, t * t = t - m ∧ (∀ x : 𝓞 K, ∃ u v : ℤ, x = u + v * t) ∧
      (∀ u v : ℤ, (u : 𝓞 K) + v * t = 0 → u = 0 ∧ v = 0) := by
  have hmK : (p : K) + 1 = 4 * m := by exact_mod_cast congrArg (Nat.cast : ℕ → K) hm
  obtain ⟨htr, hrep⟩ := trace_a hp.pos ha hK
  have hai : IsIntegral ℤ a := by
    refine ⟨Polynomial.X ^ 2 + Polynomial.C (p : ℤ), Polynomial.monic_X_pow_add_C _ two_ne_zero, ?_⟩
    simp [ha]
  have hti : IsIntegral ℤ ((1 + a) / 2) := by
    refine ⟨Polynomial.X ^ 2 + (-Polynomial.X + Polynomial.C (m : ℤ)), ?_, ?_⟩
    · refine Polynomial.monic_X_pow_add ?_
      compute_degree!
    · simp
      linear_combination (1 / 4 : K) * ha - (1 / 4 : K) * hmK
  refine ⟨⟨(1 + a) / 2, hti⟩, ?_, ?_, ?_⟩
  · apply RingOfIntegers.ext
    push_cast
    change (1 + a) / 2 * ((1 + a) / 2) = (1 + a) / 2 - m
    linear_combination (1 / 4 : K) * ha - (1 / 4 : K) * hmK
  · intro x
    obtain ⟨r, s, hrs⟩ := hrep x
    have hxi : IsIntegral ℤ (x : K) := x.2
    have hpQ : (0 : ℚ) < p := by exact_mod_cast hp.pos
    have tr : ∀ r s : ℚ, Algebra.trace ℚ K (algebraMap ℚ K r + algebraMap ℚ K s * a) = 2 * r := by
      intro r s
      rw [map_add, Algebra.trace_algebraMap, hK, ← Algebra.smul_def, map_smul, htr]; simp
    obtain ⟨z1, h1⟩ := trace_int _ hxi
    obtain ⟨z2, h2⟩ := trace_int _ (hxi.mul hai)
    obtain ⟨z3, h3⟩ := trace_int _ (hxi.mul hxi)
    rw [hrs, tr] at h1
    rw [show (x : K) * a = algebraMap ℚ K (-(p * s)) + algebraMap ℚ K r * a by
      rw [hrs]; simp only [map_neg, map_mul, map_natCast]; linear_combination (algebraMap ℚ K s) * ha, tr] at h2
    rw [show (x : K) * x = algebraMap ℚ K (r ^ 2 - p * s ^ 2) + algebraMap ℚ K (2 * r * s) * a by
      rw [hrs]; simp only [map_sub, map_mul, map_natCast, map_pow, map_ofNat]
      linear_combination (algebraMap ℚ K s) ^ 2 * ha, tr] at h3
    have e1 : (p : ℤ) * z1 ^ 2 - z2 ^ 2 = 2 * p * z3 := by
      have : ((p : ℚ)) * z1 ^ 2 - z2 ^ 2 = 2 * p * z3 := by rw [← h1, ← h2, ← h3]; ring
      exact_mod_cast this
    have hd : (p : ℤ) ∣ z2 := by
      have : (p : ℤ) ∣ z2 ^ 2 := ⟨z1 ^ 2 - 2 * z3, by linear_combination -e1⟩
      exact (Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow this
    obtain ⟨w, hw⟩ := hd
    have hs : 2 * s = -w := by
      rw [hw] at h2; push_cast at h2
      have : (p : ℚ) * (2 * s + w) = 0 := by linear_combination -h2
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hpQ.ne'
      · linarith
    have e2 : z1 ^ 2 - p * w ^ 2 = 2 * z3 := by
      rw [hw] at e1
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      apply mul_left_cancel₀ hp0; linear_combination e1
    have hpar : (2 : ℤ) ∣ z1 + w := by
      have hpm : (p : ℤ) = 4 * m - 1 := by omega
      rw [hpm] at e2
      have : (2 : ℤ) ∣ (z1 + w) ^ 2 := ⟨z3 + 2 * m * w ^ 2 + z1 * w, by linear_combination e2⟩
      exact Int.prime_two.dvd_of_dvd_pow this
    obtain ⟨u, hu⟩ := hpar
    refine ⟨u, -w, ?_⟩
    apply RingOfIntegers.ext
    push_cast
    change (x : K) = u + -w * ((1 + a) / 2)
    have hr : r = u - w / 2 := by
      have : (z1 : ℚ) + w = 2 * u := by exact_mod_cast hu
      linarith
    have hs' : s = -w / 2 := by linarith
    rw [hrs, hr, hs']
    simp only [map_sub, map_div₀, map_intCast, map_neg, map_ofNat]
    ring
  · intro u v h
    have h' := congrArg (fun x : 𝓞 K => (x : K)) h
    simp only [map_add, map_mul, map_intCast, map_zero] at h'
    change (u : K) + v * ((1 + a) / 2) = 0 at h'
    have := indep hp.pos ha (u + v / 2) (v / 2) (by
      simp only [map_add, map_div₀, map_intCast, map_ofNat]
      linear_combination h')
    have hv : (v : ℚ) = 0 := by linarith [this.2]
    have hu : (u : ℚ) = 0 := by linarith [this.1]
    exact ⟨by exact_mod_cast hu, by exact_mod_cast hv⟩

variable {t : 𝓞 K} {m : ℕ} (ht : t * t = t - m) (hrep : ∀ x : 𝓞 K, ∃ u v : ℤ, x = u + v * t)
  (huniq : ∀ u v : ℤ, (u : 𝓞 K) + v * t = 0 → u = 0 ∧ v = 0)

include ht huniq in
theorem mul_rep (u v u' v' u'' v'' : ℤ) (h : ((u : 𝓞 K) + v * t) * (u' + v' * t) = u'' + v'' * t) :
    u'' = u * u' - m * v * v' ∧ v'' = u * v' + v * u' + v * v' := by
  have := huniq (u'' - (u * u' - m * v * v')) (v'' - (u * v' + v * u' + v * v')) (by
    push_cast; linear_combination -h + (v : 𝓞 K) * v' * ht)
  omega

include ht huniq hrep in
theorem unit_pm (hm : 2 ≤ m) (x : (𝓞 K)ˣ) : x = 1 ∨ x = -1 := by
  obtain ⟨u, v, hx⟩ := hrep x
  obtain ⟨u', v', hy⟩ := hrep (x⁻¹ : (𝓞 K)ˣ)
  have h := mul_rep ht huniq u v u' v' 1 0 (by rw [← hx, ← hy]; simp)
  have hN : (u ^ 2 + u * v + m * v ^ 2) * (u' ^ 2 + u' * v' + m * v' ^ 2) = 1 := by
    have e : (u ^ 2 + u * v + m * v ^ 2) * (u' ^ 2 + u' * v' + m * v' ^ 2) =
      (u * u' - m * v * v') ^ 2 + (u * u' - m * v * v') * (u * v' + v * u' + v * v') +
        m * (u * v' + v * u' + v * v') ^ 2 := by ring
    rw [e, ← h.1, ← h.2]; ring
  have hm' : (2 : ℤ) ≤ m := by exact_mod_cast hm
  have h1 : u ^ 2 + u * v + m * v ^ 2 = 1 := by
    rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ hN) with h | h
    · exact h
    · nlinarith [sq_nonneg (2 * u + v), sq_nonneg v]
  have hv : v = 0 := by
    by_contra hv
    have : 1 ≤ v ^ 2 := by have := sq_nonneg v; have := pow_ne_zero 2 hv; omega
    nlinarith [sq_nonneg (2 * u + v)]
  subst hv
  have hu : u = 1 ∨ u = -1 := by
    have : u ^ 2 = 1 := by linarith
    exact mul_self_eq_one_iff.1 (by rw [← sq]; exact this)
  rcases hu with rfl | rfl
  · left; exact Units.ext (by rw [hx]; simp)
  · right; exact Units.ext (by rw [hx]; simp)

/-- The integral basis `1, t`. -/
noncomputable def bas : Module.Basis (Fin 2) ℤ (𝓞 K) :=
  Module.Basis.mk (v := ![(1 : 𝓞 K), t])
    (by
      rw [LinearIndependent.pair_iff]
      intro r s h
      exact huniq r s (by simpa [zsmul_eq_mul] using h))
    (by
      intro x _
      obtain ⟨u, v, rfl⟩ := hrep x
      rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union,
        Submodule.mem_span_pair]
      exact ⟨u, v, by simp [zsmul_eq_mul]⟩)

theorem bas0 : bas hrep huniq 0 = 1 := by simp [bas]
theorem bas1 : bas hrep huniq 1 = t := by simp [bas]

theorem repr_eq (u v : ℤ) : (bas hrep huniq).repr (u + v * t) = Finsupp.single 0 u + Finsupp.single 1 v := by
  have : (u : 𝓞 K) + v * t = u • bas hrep huniq 0 + v • bas hrep huniq 1 := by
    rw [bas0, bas1]; simp [zsmul_eq_mul]
  rw [this, map_add, map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self]
  simp

include ht hrep huniq in
theorem trace_rep (u v : ℤ) : Algebra.trace ℤ (𝓞 K) (u + v * t) = 2 * u + v := by
  rw [Algebra.trace_eq_matrix_trace (bas hrep huniq), Matrix.trace_fin_two, Algebra.leftMulMatrix_eq_repr_mul,
    Algebra.leftMulMatrix_eq_repr_mul, bas0, bas1, mul_one, repr_eq,
    show ((u : 𝓞 K) + v * t) * t = ((-(v * m) : ℤ) : 𝓞 K) + ((u + v : ℤ) : 𝓞 K) * t by
      push_cast; linear_combination (v : 𝓞 K) * ht, repr_eq]
  simp; ring

include ht hrep huniq in
theorem discr_val : discr K = 1 - 4 * m := by
  classical
  rw [← discr_eq_discr K (bas hrep huniq), Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, bas0, bas1, mul_one, one_mul]
  have e0 : Algebra.trace ℤ (𝓞 K) 1 = 2 := by
    simpa using trace_rep ht hrep huniq 1 0
  have e1 : Algebra.trace ℤ (𝓞 K) t = 1 := by
    simpa using trace_rep ht hrep huniq 0 1
  have e2 : Algebra.trace ℤ (𝓞 K) (t * t) = 1 - 2 * m := by
    have := trace_rep ht hrep huniq (-m) 1
    rw [ht, show t - (m : 𝓞 K) = ((-m : ℤ) : 𝓞 K) + ((1 : ℤ) : 𝓞 K) * t by push_cast; ring, this]; ring
  rw [e0, e1, e2]; ring

include ht hrep huniq in
theorem torsion_two (hm : 2 ≤ m) : Units.torsionOrder K = 2 := by
  have h1 := Units.even_torsionOrder K
  have h2 := Units.torsionOrder_pos K
  have h3 : Units.torsionOrder K ≤ 2 := by
    classical
    rw [Units.torsionOrder]
    have hf : (Set.univ : Set (𝓞 K)ˣ) ⊆ (({1, -1} : Finset (𝓞 K)ˣ) : Set (𝓞 K)ˣ) := by
      intro x _
      simpa using unit_pm ht hrep huniq hm x
    calc Nat.card (Units.torsion K) ≤ Nat.card (({1, -1} : Finset (𝓞 K)ˣ) : Set (𝓞 K)ˣ) :=
          Nat.card_le_card_of_injective (fun x => ⟨x.1, hf (Set.mem_univ _)⟩)
            (fun a b h => Subtype.ext (by have := Subtype.ext_iff.1 h; exact this))
      _ ≤ 2 := by
        rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]; exact Finset.card_le_two
  obtain ⟨k, hk⟩ := h1
  omega

theorem places {p : ℕ} (hp : 0 < p) {a : K} (ha : a ^ 2 = -(p : K)) (hK : Module.finrank ℚ K = 2) :
    InfinitePlace.nrRealPlaces K = 0 ∧ InfinitePlace.nrComplexPlaces K = 1 ∧ Units.regulator K = 1 := by
  classical
  have h0 : InfinitePlace.nrRealPlaces K = 0 := by
    rw [InfinitePlace.nrRealPlaces, Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨w, hw⟩ => ?_⟩
    have h := congrArg (InfinitePlace.embedding_of_isReal hw) ha
    rw [map_pow, map_neg, map_natCast] at h
    have : (0 : ℝ) < p := by exact_mod_cast hp
    nlinarith [sq_nonneg (InfinitePlace.embedding_of_isReal hw a)]
  have h1 := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [h0, hK] at h1
  have h2 : InfinitePlace.nrComplexPlaces K = 1 := by omega
  refine ⟨h0, h2, ?_⟩
  have h3 : Fintype.card (InfinitePlace K) = 1 := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, h0, h2]
  have h4 : Units.rank K = 0 := by rw [Units.rank, h3]
  have : IsEmpty (Fin (Units.rank K)) := by rw [h4]; infer_instance
  have w0 : InfinitePlace K := Classical.arbitrary _
  have h5 : IsEmpty {w : InfinitePlace K // w ≠ w0} := by
    have := Fintype.card_le_one_iff.1 h3.le
    exact ⟨fun ⟨w, hw⟩ => hw (this w w0)⟩
  have e : {w : InfinitePlace K // w ≠ w0} ≃ Fin (Units.rank K) := Equiv.equivOfIsEmpty _ _
  rw [Units.regulator_eq_regOfFamily_fundSystem, Units.regOfFamily_eq_det _ w0 e, Matrix.det_isEmpty, abs_one]

end F

end

/-! ### Ideals of prime norm -/

section
open Finset Ideal NumberField

section G
variable {K : Type} [Field K] [NumberField K]
variable {t : 𝓞 K} {m : ℕ} (ht : t * t = t - m) (hrep : ∀ x : 𝓞 K, ∃ u v : ℤ, x = u + v * t)
  (huniq : ∀ u v : ℤ, (u : 𝓞 K) + v * t = 0 → u = 0 ∧ v = 0)

include huniq in
theorem rep_inj {u v u' v' : ℤ} (h : (u : 𝓞 K) + v * t = u' + v' * t) : u = u' ∧ v = v' := by
  have := huniq (u - u') (v - v') (by push_cast; linear_combination h)
  omega

include ht hrep huniq in
/-- Each root of `X² - X + m` modulo `q` gives a ring homomorphism. -/
theorem exists_hom (q : ℕ) (r : ZMod q) (hr : r * r = r - m) :
    ∃ f : 𝓞 K →+* ZMod q, f t = r := by
  choose U V hUV using hrep
  have key : ∀ (x : 𝓞 K) (u v : ℤ), x = u + v * t → U x = u ∧ V x = v := fun x u v h =>
    rep_inj huniq ((hUV x).symm.trans h)
  refine ⟨{ toFun := fun x => (U x : ZMod q) + V x * r
            map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, ?_⟩
  · have := key 1 1 0 (by simp)
    rw [this.1, this.2]; simp
  · intro x y
    have h : x * y = ((U x * U y - m * V x * V y : ℤ) : 𝓞 K) + ((U x * V y + V x * U y + V x * V y : ℤ) : 𝓞 K) * t := by
      conv_lhs => rw [hUV x, hUV y]
      push_cast
      linear_combination ((V x : 𝓞 K) * V y) * ht
    have := key _ _ _ h
    rw [this.1, this.2]
    push_cast
    linear_combination (-(V x : ZMod q) * V y) * hr
  · have := key 0 0 0 (by simp)
    rw [this.1, this.2]; simp
  · intro x y
    have h : x + y = ((U x + U y : ℤ) : 𝓞 K) + ((V x + V y : ℤ) : 𝓞 K) * t := by
      conv_lhs => rw [hUV x, hUV y]
      push_cast; ring
    have := key _ _ _ h
    rw [this.1, this.2]
    push_cast; ring
  · have := key t 0 1 (by simp)
    change ((U t : ℤ) : ZMod q) + (V t : ℤ) * r = r
    rw [this.1, this.2]; simp

include hrep in
theorem hom_ext {q : ℕ} (f g : 𝓞 K →+* ZMod q) (h : f t = g t) : f = g := by
  ext x
  obtain ⟨u, v, rfl⟩ := hrep x
  simp [h]

theorem hom_surj {q : ℕ} (f : 𝓞 K →+* ZMod q) : Function.Surjective f := fun x => by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  exact ⟨z, map_intCast f z⟩

theorem norm_ker {q : ℕ} (f : 𝓞 K →+* ZMod q) : absNorm (RingHom.ker f) = q := by
  rw [absNorm_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr (RingHom.quotientKerEquivOfSurjective (hom_surj f)).toEquiv).trans (Nat.card_zmod q)

theorem exists_ker {q : ℕ} (hq : q.Prime) (I : Ideal (𝓞 K)) (hI : absNorm I = q) :
    ∃ f : 𝓞 K →+* ZMod q, RingHom.ker f = I := by
  rw [absNorm_apply, Submodule.cardQuot_apply] at hI
  change Nat.card (𝓞 K ⧸ I) = q at hI
  have : Finite (𝓞 K ⧸ I) := Nat.finite_of_card_ne_zero (by rw [hI]; exact hq.ne_zero)
  have : Fintype (𝓞 K ⧸ I) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hI
  let e := ZMod.ringEquivOfPrime (𝓞 K ⧸ I) hq hI
  refine ⟨(e.symm : (𝓞 K ⧸ I) →+* ZMod q).comp (Ideal.Quotient.mk I), ?_⟩
  ext x
  rw [RingHom.mem_ker, RingHom.comp_apply]
  change e.symm _ = 0 ↔ _
  rw [map_eq_zero_iff _ e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]

include ht hrep huniq in
theorem cnt_roots {q : ℕ} (hq : q.Prime) : cnt K q = Nat.card {r : ZMod q // r * r = r - m} := by
  rw [cnt]
  symm
  choose f hf using fun r : {r : ZMod q // r * r = r - m} => exists_hom ht hrep huniq q r.1 r.2
  refine Nat.card_congr (Equiv.ofBijective (fun r => ⟨RingHom.ker (f r), norm_ker _⟩) ⟨?_, ?_⟩)
  · intro r s h
    have h' : RingHom.ker (f r) = RingHom.ker (f s) := congrArg Subtype.val h
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective r.1
    have h1 : t - (z : 𝓞 K) ∈ RingHom.ker (f r) := by
      rw [RingHom.mem_ker, map_sub, hf, map_intCast, hz, sub_self]
    rw [h', RingHom.mem_ker, map_sub, hf, map_intCast, hz, sub_eq_zero] at h1
    exact Subtype.ext h1.symm
  · rintro ⟨I, hI⟩
    obtain ⟨g, hg⟩ := exists_ker hq I hI
    have hr : g t * g t = g t - m := by rw [← map_mul, ht, map_sub, map_natCast]
    refine ⟨⟨g t, hr⟩, Subtype.ext ?_⟩
    change RingHom.ker (f _) = I
    rw [hom_ext hrep (f ⟨g t, hr⟩) g (hf _), hg]

theorem roots_two_zero : Nat.card {r : ZMod 2 // r * r = r - ((0 : ℕ) : ZMod 2)} = 2 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem roots_two_one : Nat.card {r : ZMod 2 // r * r = r - ((1 : ℕ) : ZMod 2)} = 0 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem roots_card (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 3) (m : ℕ) (hm : p + 1 = 4 * m) (q : ℕ) (hq : q.Prime) :
    (Nat.card {r : ZMod q // r * r = r - m} : ℤ) = 1 + c p (q : ZMod p) := by
  have hqF : Fact q.Prime := ⟨hq⟩
  by_cases h2 : q = 2
  · subst h2
    have hc := c_two p (2 * m - 1) (by omega) (m - 1) 3 (by omega) (Or.inr rfl)
    rw [show ((2 : ℕ) : ZMod p) = 2 by norm_num, hc, show m - 1 + 3 / 2 = m by omega]
    have hm2 : (m : ZMod 2) = ((m % 2 : ℕ) : ZMod 2) := by simp
    rw [hm2]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · rw [h, roots_two_zero, (Nat.even_iff.2 h).neg_one_pow]; rfl
    · rw [h, roots_two_one, (Nat.odd_iff.2 h).neg_one_pow]; rfl
  · have h20 : (2 : ZMod q) ≠ 0 := fun h => by
      have := (ZMod.natCast_eq_zero_iff 2 q).1 (by exact_mod_cast h)
      exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 this)
    have hmq : (p : ZMod q) + 1 = 4 * m := by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod q) hm
    have e : Nat.card {r : ZMod q // r * r = r - m} = Nat.card {y : ZMod q // y ^ 2 = -(p : ZMod q)} := by
      refine Nat.card_congr
        { toFun := fun r => ⟨2 * r.1 - 1, by linear_combination 4 * r.2 + hmq⟩
          invFun := fun y => ⟨(y.1 + 1) / 2, by
            have := y.2
            field_simp
            linear_combination this - hmq⟩
          left_inv := fun r => Subtype.ext (by field_simp; ring)
          right_inv := fun y => Subtype.ext (by field_simp; ring) }
    have h3 := quadraticChar_card_sqrts (F := ZMod q) (by rw [ZMod.ringChar_zmod_n]; exact h2) (-(p : ZMod q))
    have e2 : (Nat.card {y : ZMod q // y ^ 2 = -(p : ZMod q)} : ℤ) = quadraticChar (ZMod q) (-(p : ZMod q)) + 1 := by
      rw [← h3, Nat.card_eq_fintype_card]
      congr 1
      rw [Set.toFinset_card]
      rfl
    rw [e, e2, add_comm]
    congr 1
    by_cases hpq : p = q
    · subst hpq; simp [show c p 0 = 0 from MulChar.map_zero _]
    · have hp2 : p ≠ 2 := by omega
      have f1 : quadraticChar (ZMod q) (-(p : ZMod q)) = legendreSym q (-p) := by simp [legendreSym]
      have f2 : c p (q : ZMod p) = legendreSym p q := by simp [legendreSym, c]
      rw [f1, f2, show (-(p : ℤ)) = -1 * p by ring, legendreSym.mul, legendreSym.at_neg_one h2,
        legendreSym.quadratic_reciprocity' h2 hp2,
        ZMod.χ₄_eq_neg_one_pow (hq.eq_two_or_odd.resolve_left h2), pow_mul',
        (Nat.odd_iff.2 (by omega : p / 2 % 2 = 1)).neg_one_pow]
end G

end

/-! ### The class number formula and the result -/

section
open Finset Ideal NumberField Filter Topology
open scoped nonZeroDivisors

section H
variable {K : Type} [Field K] [NumberField K]

theorem count_eq (N : ℕ) :
    Nat.card {I : (Ideal (𝓞 K))⁰ // (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ (N : ℝ)} = ∑ m ∈ Ioc 0 N, cnt K m := by
  rw [← Finset.sum_coe_sort]
  unfold cnt
  rw [← Nat.card_sigma]
  refine Nat.card_congr
    { toFun := fun I => ⟨⟨absNorm (I.1 : Ideal (𝓞 K)), mem_Ioc.2 ⟨absNorm_pos_of_nonZeroDivisors I.1,
        by exact_mod_cast I.2⟩⟩, ⟨I.1.1, rfl⟩⟩
      invFun := fun x => ⟨⟨x.2.1, mem_nonZeroDivisors_of_ne_zero (by
        intro h
        have h1 := x.2.2
        have h2 := (mem_Ioc.1 x.1.2).1
        rw [h] at h1
        simp at h1
        omega)⟩, by
          have h1 := x.2.2
          have h2 := (mem_Ioc.1 x.1.2).2
          change (absNorm x.2.1 : ℝ) ≤ N
          rw [h1]; exact_mod_cast h2⟩
      left_inv := fun I => rfl
      right_inv := ?_ }
  rintro ⟨⟨m, hm⟩, ⟨I, hI⟩⟩
  change absNorm I = m at hI
  subst hI
  rfl

theorem class_number (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : p = 2 * n + 1) (h4 : p % 4 = 3) (h3 : 3 < p)
    (hK : Module.finrank ℚ K = 2) (a : K) (ha : a ^ 2 = -(p : K)) :
    (p : ℤ) * classNumber K = -T p := by
  have hp : p.Prime := Fact.out
  obtain ⟨m, hm⟩ : ∃ m, p + 1 = 4 * m := ⟨(p + 1) / 4, by omega⟩
  obtain ⟨t, ht, hrep, huniq⟩ := exists_theta hp hm ha hK
  obtain ⟨r1, r2, r3⟩ := places hp.pos ha hK
  have hd : discr K = -(p : ℤ) := by rw [discr_val ht hrep huniq]; omega
  have hrank : Module.finrank ℤ (𝓞 K) = 2 := by rw [RingOfIntegers.rank, hK]
  have hc : ∀ q : ℕ, q.Prime → (cnt K q : ℤ) = 1 + c p (q : ZMod p) := fun q hq => by
    rw [cnt_roots ht hrep huniq hq, roots_card p h4 m hm q hq]
  have hG : ∀ N : ℕ, (G p N : ℝ) =
      (Nat.card {I : (Ideal (𝓞 K))⁰ // (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ (N : ℝ)} : ℝ) := fun N => by
    rw [count_eq, G, ← Finset.sum_congr rfl fun m hm => cnt_eq hrank p hc m (mem_Ioc.1 hm).1]
    push_cast; rfl
  have l1 := G_tendsto p n hn _ (L_value p n hn h4)
  have l2 := (NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop
  have l3 := tendsto_nhds_unique (l1.congr fun N => by rw [hG N]; rfl) l2
  rw [r1, r2, r3, hd, torsion_two ht hrep huniq (by omega)] at l3
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.2 hp0
  have hpi := Real.pi_pos
  rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_pos hp0] at l3
  have : (p : ℝ) * classNumber K = -(T p : ℝ) := by
    push_cast at l3
    field_simp at l3
    linarith
  exact_mod_cast this

theorem sign_three (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : p = 2 * n + 1) (h4 : p % 4 = 3)
    (h N : ℕ) (hS : S p n = n - 2 * N) (hT : (p : ℤ) * h = -T p) :
    S p n = (2 - c p 2) * h ∧ (-1 : ℤ) ^ (N + 1) = (-1) ^ ((h - 1) / 2) := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h1 : S p n = (2 - c p 2) * h := by
    apply mul_left_cancel₀ hp0
    linear_combination (T_eq p n hn h4) - (2 - c p 2) * hT
  refine ⟨h1, ?_⟩
  have hc := c_two p n hn (p / 4) 3 (by omega) (Or.inr rfl)
  rw [h1] at hS
  have h8 : p % 8 = 3 ∨ p % 8 = 7 := by omega
  have key : (N + 1) % 2 = ((h - 1) / 2) % 2 := by
    rcases h8 with h8 | h8
    · rw [Odd.neg_one_pow (Nat.odd_iff.2 (by omega))] at hc
      rw [hc] at hS; omega
    · rw [Even.neg_one_pow (Nat.even_iff.2 (by omega))] at hc
      rw [hc] at hS; omega
  rw [neg_one_pow_eq_pow_mod_two, key, ← neg_one_pow_eq_pow_mod_two]
end H

theorem entry (p : ℕ) [Fact p.Prime] (x : ℤ) : legendreSym p x = c p (x : ZMod p) := rfl

theorem final : ∀ (p : ℕ) [Fact p.Prime], 3 < p →
    (p % 4 = 1 → (legendreMatrix p).det = legendreSym p 2 * (p : ℤ) ^ ((p - 5) / 4)) ∧
    (p % 4 = 3 → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
      (∃ a : K, a ^ 2 = -(p : K)) →
      (legendreMatrix p).det =
        (-1) ^ ((NumberField.classNumber K - 1) / 2) *
          (1 - (2 - legendreSym p 2) * (NumberField.classNumber K : ℤ)) *
          (p : ℤ) ^ ((p - 3) / 4)) := by
  intro p _ h3
  have hodd := (Fact.out : p.Prime).eq_two_or_odd
  have hn : p = 2 * ((p - 1) / 2) + 1 := by omega
  have hM : legendreMatrix p = A p ((p - 1) / 2) +
      Matrix.of fun j k => c p (v p ((p - 1) / 2) j * v p ((p - 1) / 2) k) := by
    ext j k
    simp only [legendreMatrix, A, v, Matrix.add_apply, Matrix.of_apply, entry]
    push_cast
    rfl
  have h2 : legendreSym p 2 = c p 2 := by rw [entry]; norm_num
  rw [hM, h2]
  refine ⟨fun h4 => main_one p _ hn h4, fun h4 K _ _ hK ⟨a, ha⟩ => ?_⟩
  obtain ⟨N, hN, hdet⟩ := main_three p _ hn h4
  obtain ⟨hS, hsgn⟩ := sign_three p _ hn h4 _ N hN (class_number p _ hn h4 h3 hK a ha)
  rw [hdet, hsgn, hS]

end

end OMA.P_arxiv_2405_03626_c2

open OMA.S_arxiv_2405_03626_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2405_03626_c2.main := by
  exact OMA.P_arxiv_2405_03626_c2.final
