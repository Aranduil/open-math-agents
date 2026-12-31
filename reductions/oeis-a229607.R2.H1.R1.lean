import OMAReductions.R_oeis_a229607_R2

namespace OMA.R_oeis_a229607_R2_H1_R1
open OMA.S_oeis_a229607

private lemma coeff_bound {i m : ℕ} {x : ℝ}
    (h : m*2^4543 + 1 ≤ T i 4600)
    (hu : x ≤ (m:ℝ) / 2^58 * (1-20/1000000000)) :
    x ≤ (T i 4600:ℝ) / 2^4601 * (1-20/1000000000) := by
  have hn : (m:ℝ)*2^4543 ≤ (T i 4600:ℝ) := by
    exact_mod_cast (Nat.le_of_succ_le h)
  apply hu.trans
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  rw [show (4601:ℕ) = 4543 + 58 by decide, pow_add (2:ℝ) 4543, div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr hn) (by positivity)

def H1 : Prop := 87615245857229634*2^4543+1 ≤ OMA.S_oeis_a229607.T 0 4600

def H2 : Prop := 1224730567383239141*2^4543+1 ≤ OMA.S_oeis_a229607.T 1 4600

def H3 : Prop := 1976513038902603992*2^4543+1 ≤ OMA.S_oeis_a229607.T 2 4600

def H4 : Prop := 3526559277681831381*2^4543+1 ≤ OMA.S_oeis_a229607.T 3 4600

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a229607_R2.H1 := by
  intro h0 h1 h2 h3 i
  fin_cases i
  · exact coeff_bound h0 (by norm_num)
  · exact coeff_bound h1 (by norm_num)
  · exact coeff_bound h2 (by norm_num)
  · exact coeff_bound h3 (by norm_num)

end OMA.R_oeis_a229607_R2_H1_R1
