import OMAReductions.R_oeis_a229609_R2

namespace OMA.R_oeis_a229609_R2_H1_R1
open OMA.S_oeis_a229609

private lemma coeff_bound {i m : ℕ} {x : ℝ}
    (h : m ≤ T i 2900) (b : ℕ) (hb : x = (b:ℝ)/1000000)
    (hu : b * 1000 * 3^2901 ≤ m * 999999980) :
    x ≤ (T i 2900:ℝ) / 3^2901 * (1-20/1000000000) := by
  rw [hb]
  have ht : (b:ℝ) * 1000 * 3^2901 ≤ (T i 2900:ℝ) * 999999980 := by
    exact_mod_cast hu.trans (Nat.mul_le_mul_right _ h)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  generalize (3:ℝ)^2901 = q at ht ⊢
  linarith only [ht]

def H1 : Prop := 1956360903083279071*2^4536+1 ≤ OMA.S_oeis_a229609.T 0 2900

def H2 : Prop := 1442670108059408355*2^4537+1 ≤ OMA.S_oeis_a229609.T 1 2900

def H3 : Prop := 1831350554699414004*2^4539+1 ≤ OMA.S_oeis_a229609.T 2 2900

def H4 : Prop := 1422098652129746670*2^4540+1 ≤ OMA.S_oeis_a229609.T 3 2900

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a229609_R2.H1 := by
  intro h0 h1 h2 h3 i
  fin_cases i
  · exact coeff_bound h0 431270 (by norm_num) (by decide +kernel)
  · exact coeff_bound h1 636059 (by norm_num) (by decide +kernel)
  · exact coeff_bound h2 3229697 (by norm_num) (by decide +kernel)
  · exact coeff_bound h3 5015914 (by norm_num) (by decide +kernel)

end OMA.R_oeis_a229609_R2_H1_R1
