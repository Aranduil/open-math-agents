import OMAStatements.S_mo_456701_c2

namespace OMA.P_mo_456701_c2

open Finset Nat PowerSeries
open OMA.S_mo_456701_c2

/-- coefficients of the generating function -/
noncomputable def F : ℚ⟦X⟧ := mk fun n => x n / n !
noncomputable def G : ℚ⟦X⟧ := mk fun n => x (n + 1) / (n + 1)!
noncomputable def A (n l : ℕ) : ℚ := n ! / l ! * coeff n (F ^ l)

lemma x_rec (n : ℕ) : x (n + 2) = (n : ℚ) ^ 2 * x n := by
  rcases n with _ | _ | n <;> simp [x, Nat.add_mod_right]
  split_ifs <;> ring

lemma F_eq : F = X * G := by
  ext (_ | n) <;> simp [F, G, x]

lemma bell_eq (n k : ℕ) (h : k ≤ n) : bell n k x = A n k := by
  obtain ⟨H, hH⟩ : X ∣ ∑ j ∈ Icc 1 (n - k + 1), C (x j / j !) * X ^ j :=
    dvd_sum fun j hj => (dvd_pow_self X (by simp at hj; omega)).mul_left _
  have hd : X ^ (n - k + 1 + 1) ∣ X * G - X * H := by
    rw [← F_eq, ← hH, X_pow_dvd_iff]
    intro i hi
    simp only [map_sub, map_sum, coeff_C_mul_X_pow, F, coeff_mk, sum_ite_eq, mem_Icc]
    split_ifs
    · exact sub_self _
    · obtain rfl : i = 0 := by omega
      simp [x]
  rw [← mul_sub, _root_.pow_succ', mul_dvd_mul_iff_left X_ne_zero] at hd
  have h2 := mul_dvd_mul_left (X ^ k) (hd.trans (sub_dvd_pow_sub_pow G H k))
  rw [← pow_add, mul_sub, ← mul_pow, ← mul_pow, ← F_eq, ← hH, X_pow_dvd_iff] at h2
  simp only [map_sub, sub_eq_zero] at h2
  rw [A, h2 n (by omega), sum_pow_eq_sum_piAntidiag, map_sum, mul_sum, bell, sum_filter]
  refine sum_congr rfl fun c hc => ?_
  simp only [mul_pow, prod_mul_distrib, ← pow_mul, prod_pow_eq_pow_sum, ← map_pow, ← map_prod]
  rw [← map_natCast (C (R := ℚ)), ← mul_assoc, ← map_mul, coeff_C_mul_X_pow, Nat.multinomial,
    Nat.cast_div (Nat.prod_factorial_dvd_factorial_sum _ _) (by positivity),
    (mem_piAntidiag.1 hc).1]
  simp only [eq_comm (a := n)]
  split_ifs
  · push_cast; field_simp
  · simp

lemma theta (H : ℚ⟦X⟧) (n : ℕ) : coeff n (X * d⁄dX ℚ H) = n * coeff n H := by
  cases n <;> simp [coeff_succ_X_mul, coeff_derivative, mul_comm]

lemma dE (f : ℕ → ℚ) : d⁄dX ℚ (mk fun n => f n / n !) = mk fun n => f (n + 1) / n ! := by
  ext n
  simp [coeff_derivative, Nat.factorial_succ]
  field_simp

/-- the first differential equation -/
lemma ode1 : d⁄dX ℚ (d⁄dX ℚ F) = X * d⁄dX ℚ (X * d⁄dX ℚ F) := by
  ext n
  rw [theta, theta, F, dE, dE, coeff_mk, coeff_mk, x_rec]
  ring

lemma ode2 : (1 - X ^ 2) * (d⁄dX ℚ F) ^ 2 = 1 := by
  apply PowerSeries.derivative.ext
  · have h := ode1
    simp [Derivation.leibniz, Derivation.leibniz_pow] at h ⊢
    linear_combination 2 * d⁄dX ℚ F * h
  · simp [F, dE, x]

lemma ode3 (k : ℕ) : d⁄dX ℚ (d⁄dX ℚ (F ^ (k + 2))) = C (((k : ℚ) + 2) * (k + 1)) * F ^ k +
    X * d⁄dX ℚ (X * d⁄dX ℚ (F ^ (k + 2))) := by
  have h := ode1
  simp only [derivative_pow, Derivation.leibniz, Derivation.map_natCast, derivative_X, smul_eq_mul,
    map_mul, map_add, map_natCast, map_ofNat, map_one] at h ⊢
  push_cast
  linear_combination ((k : ℚ⟦X⟧) + 2) * F ^ (k + 1) * h +
    ((k : ℚ⟦X⟧) + 2) * ((k : ℚ⟦X⟧) + 1) * F ^ k * ode2

lemma A_rec (n k : ℕ) : A (n + 2) (k + 2) = (n : ℚ) ^ 2 * A n (k + 2) + A n k := by
  have h := congrArg (coeff n) (ode3 k)
  simp only [map_add, coeff_C_mul, theta, coeff_derivative] at h
  simp only [A, Nat.factorial_succ]
  push_cast at h ⊢
  field_simp
  linear_combination h

lemma A_one (n : ℕ) : A n 1 = x n := by
  simp [A, F, mul_div_cancel₀, Nat.factorial_ne_zero]

lemma A_self (l : ℕ) : A l l = 1 := by
  simp [A, F_eq, mul_pow, coeff_X_pow_mul', G, x, Nat.factorial_ne_zero]

/-- the index set of `sigma` -/
def J (n : ℕ) : Finset ℕ := (range n).filter (fun j => 0 < j ∧ j % 2 = n % 2)

lemma J_succ (n : ℕ) (h : 0 < n) : J (n + 2) = insert n (J n) := by
  ext j
  simp only [J, mem_filter, mem_range, mem_insert]
  omega

lemma J_not_mem (n : ℕ) : n ∉ J n := by simp [J]

lemma J_card : ∀ n : ℕ, (J n).card = (n - 1) / 2
  | 0 | 1 | 2 => by decide
  | n + 3 => by
    rw [J_succ (n + 1) (by omega), card_insert_of_notMem (J_not_mem _), J_card (n + 1)]
    omega

lemma J_pos {n j : ℕ} (h : j ∈ J n) : (0 : ℚ) < (j : ℚ) ^ 2 :=
  pow_pos (Nat.cast_pos.2 (mem_filter.1 h).2.1) 2

lemma sigma_def (k n : ℕ) : sigma k n = ∑ T ∈ powersetCard k (J n), ∏ j ∈ T, 1 / (j : ℚ) ^ 2 := rfl

lemma sigma_pos (k n : ℕ) (h : k ≤ (n - 1) / 2) : 0 < sigma k n :=
  sum_pos (fun _ hT => prod_pos fun _ hj => one_div_pos.2 (J_pos ((mem_powersetCard.1 hT).1 hj)))
    (powersetCard_nonempty.2 (h.trans_eq (J_card n).symm))

lemma sigma_succ (k n : ℕ) (h : 0 < n) :
    sigma (k + 1) (n + 2) = sigma (k + 1) n + 1 / (n : ℚ) ^ 2 * sigma k n := by
  simp only [sigma_def, ← esymm_map_val, J_succ n h, insert_val_of_notMem (J_not_mem n)]
  simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.sum_map_mul_left]

def Q (n : ℕ) : ℚ := ∏ j ∈ J n, (j : ℚ) ^ 2

lemma Q_pos (n : ℕ) : 0 < Q n := prod_pos fun _ => J_pos

lemma Q_succ (n : ℕ) (h : 0 < n) : Q (n + 2) = (n : ℚ) ^ 2 * Q n := by
  rw [Q, J_succ n h, prod_insert (J_not_mem n), Q]

lemma Q_sigma (l : ℕ) : Q l * sigma ((l - 1) / 2) l = 1 := by
  rw [sigma_def, ← J_card l, powersetCard_self, sum_singleton, Q, ← prod_mul_distrib]
  exact prod_eq_one fun _ hj => mul_one_div_cancel (J_pos hj).ne'

lemma closed : ∀ l m : ℕ, A (l + 1 + 2 * m) (l + 1) =
    Q (l + 1 + 2 * m) * sigma (l / 2) (l + 1 + 2 * m) := by
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro m
    induction m with
    | zero => exact (A_self _).trans (Q_sigma (l + 1)).symm
    | succ m im =>
      rw [mul_add_one, ← add_assoc, Q_succ _ (by omega)]
      rcases l with _ | _ | l
      · rw [A_one, x_rec, ← A_one, im]; simp [sigma_def]
      · rw [A_rec, im]; simp [A, sigma_def, coeff_one]
      · have h2 := ih l (by omega) (m + 1)
        rw [show l + 1 + 2 * (m + 1) = l + 1 + 1 + 1 + 2 * m by ring] at h2
        rw [A_rec, im, h2, show (l + 1 + 1) / 2 = l / 2 + 1 by omega, sigma_succ _ _ (by omega)]
        field_simp

end OMA.P_mo_456701_c2

open OMA.S_mo_456701_c2 OMA.P_mo_456701_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_456701_c2.main := by
  intro l m hl
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hl
  have hA (m) : bell (l + 1 + 2 * m) (l + 1) x =
      Q (l + 1 + 2 * m) * sigma (l / 2) (l + 1 + 2 * m) := by
    rw [bell_eq _ _ (by omega), closed]
  have hs := sigma_pos (l / 2) (l + 1 + 2 * m) (by omega)
  have hQ := Q_pos (l + 1 + 2 * m)
  rw [Nat.add_sub_cancel]
  refine ⟨by rw [hA]; positivity, hs, ?_⟩
  have h2 := hA (m + 1)
  rw [mul_add_one, ← add_assoc, Q_succ _ (by omega)] at h2
  rw [h2, hA]
  push_cast
  field_simp
