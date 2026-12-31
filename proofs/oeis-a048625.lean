import OMAStatements.S_oeis_a048625
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

open OMA.S_oeis_a048625 PowerSeries

def b : ℕ → ℤ
  | 0 => 4
  | 1 => 6
  | 2 => 9
  | n+3 => b (n+2) + b n

-- The error determinant follows a recurrence with a minus sign.
-- Bounding its two terms separately works since b (n+1) < b (n+2).
def d (n) := b (n+1)^2 - b n * b (n+2)

theorem bounds (n) : 0 < b n ∧ b n < b (n+1) ∧ -b n < 2 * d n ∧ 2 * d n ≤ b n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _|_|_|m <;> try decide
    have e : d (m+3) = d m - d (m+1) := by simp only [d,b]; ring
    have := ih m (by omega)
    have := ih (m+1) (by omega)
    have := ih (m+2) (by omega)
    rw [e]
    simp only [b,Nat.add_assoc,Nat.reduceAdd] at *
    omega

theorem ab (n) : a n = b n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _|_|m <;> try rfl
    rw [a,ih m (by omega),ih (m+1) (by omega),Int.ceil_eq_iff]
    obtain ⟨p,_,l,u⟩ := bounds m
    unfold d at l u
    have P : (0:ℚ) < b m := by exact_mod_cast p
    have L : -(b m:ℚ) < 2*((b (m+1):ℚ)^2-b m*b (m+2)) := by exact_mod_cast l
    have U : 2*((b (m+1):ℚ)^2-b m*b (m+2)) ≤ b m := by exact_mod_cast u
    rw [lt_sub_iff_add_lt,lt_div_iff₀ P,sub_le_iff_le_add,div_le_iff₀ P]
    constructor <;> linarith

-- The tail at k is the ratio of consecutive cubic polynomials.
noncomputable def D (k : ℕ) : ℚ⟦X⟧ := 1 - X * (C (2*(k:ℚ)+1) + X^2)
noncomputable def Q (k) := (D k + 2*X) * (D k)⁻¹

theorem unitD (k) : constantCoeff (D k) = 1 := by simp [D,map_ofNat]

theorem clearD (k) : Q k * D k = D k + 2*X := by
  rw [Q,mul_assoc,PowerSeries.inv_mul_cancel _ (by simp [unitD]),mul_one]

theorem tails : TailFamily Q := by
  intro k
  refine ⟨by simp [Q,unitD,constantCoeff_inv],?_⟩
  apply mul_right_cancel₀ (show D (k+1) ≠ 0 from fun e => by simpa [e] using unitD (k+1))
  rw [mul_assoc,sub_mul,mul_assoc,clearD]
  have step : D (k+1) + 2*X = D k := by simp [D,map_ofNat]; ring
  rw [step,clearD]
  simp [D,map_ofNat]
  ring

-- Each further tail can affect only terms one degree higher.
theorem unique (R) (h : TailFamily R) : R = Q := by
  have agree (n k : ℕ) : X^n ∣ R k - Q k := by
    induction n generalizing k with
    | zero => simp
    | succ n ih =>
      have u : IsUnit (R (k+1)) := isUnit_iff_constantCoeff.mpr (by simp [(h _).1])
      rw [← u.dvd_mul_right,pow_succ']
      let A : ℚ⟦X⟧ := 1 + X^3 + C (2*(k:ℚ)+3)*X
      have e : (R k-Q k)*R (k+1) = (A-Q k)*(R (k+1)-Q (k+1)) := by
        unfold A
        linear_combination (h k).2 - (tails k).2
      rw [e]
      exact mul_dvd_mul (X_dvd_iff.mpr (by simp [A,(tails _).1])) (ih _)
  funext k
  ext n
  exact sub_eq_zero.mp (by rw [← map_sub]; exact X_pow_dvd_iff.mp (agree (n+1) k) n (by omega))

theorem OMA.solution : type_of% @OMA.S_oeis_a048625.main := by
  refine ⟨?_,Q,tails,unique,?_⟩
  · rintro (_|_|_|n) h <;> try omega
    simp only [ab]; rfl
  let F : ℚ⟦X⟧ := mk fun n => (a n : ℚ)
  have h : (1-X^1-X^3)*F = C 4 + C 2*X^1 + C 3*X^2 := by
    ext n
    match n with
    | 0 | 1 | 2 | n+3 =>
      norm_num [F,sub_mul,coeff_X_pow_mul',-pow_one,coeff_C_mul_X_pow,coeff_C,ab,b]
      all_goals split_ifs <;> first | omega | ring
  simp only [map_ofNat] at h
  have half : (1/2:ℚ) • (Q 0-1) = X * (D 0)⁻¹ := by
    rw [Q,add_mul,PowerSeries.mul_inv_cancel _ (by simp [unitD]),add_sub_cancel_left,
      smul_eq_C_mul,← mul_assoc,← mul_assoc,← map_ofNat (C : ℚ →+* ℚ⟦X⟧) 2,← map_mul]
    norm_num
  rw [half,eq_sub_iff_add_eq]
  apply (eq_mul_inv_iff_mul_eq (by simp [unitD])).mpr
  simp [D]
  linear_combination X^6*h
