import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib
/- Exact independently kernel-accepted corrected original normalized PSD evaluation generic proof. Credit: @nlhoahiep (problem), merged reduction authors, @damred (proof). -/
namespace Astra2.FourBentNormalizedPolynomialV1
open MvPolynomial
open scoped BigOperators
def take (e:Fin 18→₀ ℕ)(i:Fin 18):ℕ:=if i=10∨i=11 then min (e 10) (e 11) else if i=13∨i=14 then min (e 13) (e 14) else 0
noncomputable def normWeight (v:Fin 18→ℝ)(e:Fin 18→₀ ℕ):ℝ:=((∏ i,v i^(e i-take e i))*(v 16+(v 12)^2)^(min (e 10) (e 11))*(v 17+(v 15)^2)^(min (e 13) (e 14)))
lemma take_le (e : Fin 18→₀ ℕ)(i:Fin 18):take e i≤e i := by
  fin_cases i <;> simp [take,min_le_left,min_le_right]
lemma normWeight_eq (v:Fin 18→ℝ)(e:Fin 18→₀ ℕ)
    (h0:v 10*v 11=v 16+(v 12)^2) (h1:v 13*v 14=v 17+(v 15)^2) : (∏ i,v i^(e i))=normWeight v e := by
  have P : (∏ i,v i^(e i))=(∏ i,v i^(e i-take e i))*(∏ i,v i^(take e i)) := by
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [←pow_add,Nat.sub_add_cancel (take_le e i)]
  have Q : (∏ i,v i^(take e i))=(v 10*v 11)^(min (e 10) (e 11))*(v 13*v 14)^(min (e 13) (e 14)) := by
    simp [Fin.prod_univ_succ,take,mul_pow,mul_assoc]
  rw [P,Q,h0,h1,normWeight]
  ring
theorem normalized_eval_eq (p:MvPolynomial (Fin 18) ℂ)(v:Fin 18→ℝ)
    (h0:v 10*v 11=v 16+(v 12)^2) (h1:v 13*v 14=v 17+(v 15)^2) :
    (MvPolynomial.eval (fun i=>(v i:ℂ)) p).re=∑ e∈p.support,(p.coeff e).re*normWeight v e := by
  classical
  rw [MvPolynomial.eval_eq',Complex.re_sum]
  apply Finset.sum_congr rfl
  intro e he
  have H : (∏ i,(v i:ℂ)^e i)=((∏ i,v i^e i:ℝ):ℂ) := by
    push_cast
    rfl
  rw [H,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [normWeight_eq v e h0 h1]
end Astra2.FourBentNormalizedPolynomialV1

theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 :=
  Astra2.FourBentNormalizedPolynomialV1.normalized_eval_eq
