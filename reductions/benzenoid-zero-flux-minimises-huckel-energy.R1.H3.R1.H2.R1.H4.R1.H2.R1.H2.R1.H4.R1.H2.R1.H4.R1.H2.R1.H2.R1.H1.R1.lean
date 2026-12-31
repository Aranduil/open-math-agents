import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib
/-! Four disjoint degree ranges of the determinant after clearing the rank-one Schur denominator.  All hypotheses concern actual polynomial coefficients, not aliases of the parent. Credit: the original problem and @damred for the parent reduction. -/
open scoped BigOperators Matrix
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
def H1 : Prop :=
  ∀ (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ), (∀ i,0≤v i) → v 7≤1/2 → v 8≤1/2 → v 9≤1/2 → v 10≤1 → v 11≤1 → v 12≤1 → v 1*v 2=v 13+(v 7)^2 → v 3*v 4=v 14+(v 8)^2 → v 5*v 6=v 15+(v 9)^2 →
  let X : Polynomial ℂ := Polynomial.X
  let d : Fin 6 → ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]
  let b : Fin 6 → ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]
  let e (φ : Fin 6 → ℝ) (i : Fin 6) := Polynomial.C (if i.val%2=0 then 1-b i*Complex.exp ((φ i:ℂ)*Complex.I) else b i*Complex.exp ((φ i:ℂ)*Complex.I))
  let N (φ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) (Polynomial ℂ) := fun i j =>
    (X+3)*(if i=j then 1+X+Polynomial.C (d i) else if j=i+1 then e φ i else if i=j+1 then e (-φ) j else 0)-1
  ∀ k : ℕ, k≤3 → ((N θ).det.coeff k).re ≤ ((N 0).det.coeff k).re
def H2 : Prop :=
  ∀ (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ), (∀ i,0≤v i) → v 7≤1/2 → v 8≤1/2 → v 9≤1/2 → v 10≤1 → v 11≤1 → v 12≤1 → v 1*v 2=v 13+(v 7)^2 → v 3*v 4=v 14+(v 8)^2 → v 5*v 6=v 15+(v 9)^2 →
  let X : Polynomial ℂ := Polynomial.X
  let d : Fin 6 → ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]
  let b : Fin 6 → ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]
  let e (φ : Fin 6 → ℝ) (i : Fin 6) := Polynomial.C (if i.val%2=0 then 1-b i*Complex.exp ((φ i:ℂ)*Complex.I) else b i*Complex.exp ((φ i:ℂ)*Complex.I))
  let N (φ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) (Polynomial ℂ) := fun i j =>
    (X+3)*(if i=j then 1+X+Polynomial.C (d i) else if j=i+1 then e φ i else if i=j+1 then e (-φ) j else 0)-1
  ∀ k : ℕ, 4≤k ∧ k≤6 → ((N θ).det.coeff k).re ≤ ((N 0).det.coeff k).re
def H3 : Prop :=
  ∀ (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ), (∀ i,0≤v i) → v 7≤1/2 → v 8≤1/2 → v 9≤1/2 → v 10≤1 → v 11≤1 → v 12≤1 → v 1*v 2=v 13+(v 7)^2 → v 3*v 4=v 14+(v 8)^2 → v 5*v 6=v 15+(v 9)^2 →
  let X : Polynomial ℂ := Polynomial.X
  let d : Fin 6 → ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]
  let b : Fin 6 → ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]
  let e (φ : Fin 6 → ℝ) (i : Fin 6) := Polynomial.C (if i.val%2=0 then 1-b i*Complex.exp ((φ i:ℂ)*Complex.I) else b i*Complex.exp ((φ i:ℂ)*Complex.I))
  let N (φ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) (Polynomial ℂ) := fun i j =>
    (X+3)*(if i=j then 1+X+Polynomial.C (d i) else if j=i+1 then e φ i else if i=j+1 then e (-φ) j else 0)-1
  ∀ k : ℕ, 7≤k ∧ k≤9 → ((N θ).det.coeff k).re ≤ ((N 0).det.coeff k).re
def H4 : Prop :=
  ∀ (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ), (∀ i,0≤v i) → v 7≤1/2 → v 8≤1/2 → v 9≤1/2 → v 10≤1 → v 11≤1 → v 12≤1 → v 1*v 2=v 13+(v 7)^2 → v 3*v 4=v 14+(v 8)^2 → v 5*v 6=v 15+(v 9)^2 →
  let X : Polynomial ℂ := Polynomial.X
  let d : Fin 6 → ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]
  let b : Fin 6 → ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]
  let e (φ : Fin 6 → ℝ) (i : Fin 6) := Polynomial.C (if i.val%2=0 then 1-b i*Complex.exp ((φ i:ℂ)*Complex.I) else b i*Complex.exp ((φ i:ℂ)*Complex.I))
  let N (φ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) (Polynomial ℂ) := fun i j =>
    (X+3)*(if i=j then 1+X+Polynomial.C (d i) else if j=i+1 then e φ i else if i=j+1 then e (-φ) j else 0)-1
  ∀ k : ℕ, 10≤k → ((N θ).det.coeff k).re ≤ ((N 0).det.coeff k).re

theorem eval_le_of_coeff_re_le (p q : Polynomial ℂ) (r : ℝ) (hr : 0≤r)
    (h : ∀ k, (p.coeff k).re ≤ (q.coeff k).re) :
    (p.eval (r:ℂ)).re ≤ (q.eval (r:ℂ)).re := by
  let n := max p.natDegree q.natDegree + 1
  have hp : p.natDegree < n := by unfold n; omega
  have hq : q.natDegree < n := by unfold n; omega
  rw [Polynomial.eval_eq_sum_range' hp,Polynomial.eval_eq_sum_range' hq]
  simp only [map_sum,Complex.re_sum,← Complex.ofReal_pow,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (h k) (pow_nonneg hr k)

theorem main : H1 → H2 → H3 → H4 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  intro v θ hv h7 h8 h9 h10 h11 h12 h0 hA hB
  dsimp only
  let d : Fin 6 → ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]
  let b : Fin 6 → ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]
  let f (φ : Fin 6 → ℝ) (i : Fin 6) : ℂ := if i.val%2=0 then 1-b i*Complex.exp ((φ i:ℂ)*Complex.I) else b i*Complex.exp ((φ i:ℂ)*Complex.I)
  let M (φ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℂ := fun i j =>
    (if i=j then 1+(v 0:ℂ)*(1+d i) else if j=i+1 then (v 0:ℂ)*f φ i else if i=j+1 then (v 0:ℂ)*f (-φ) j else 0)-
    (v 0:ℂ)^2/(1+3*(v 0:ℂ))
  change (M θ).det.re ≤ (M 0).det.re
  by_cases hz : v 0=0
  · have he (φ : Fin 6→ℝ) : M φ = 1 := by
      ext i j; by_cases hij:i=j <;> simp [M,hz,hij,Matrix.one_apply]
    rw [he,he]
  · have hx : 0<v 0 := lt_of_le_of_ne (hv 0) (Ne.symm hz)
    let r : ℝ := 1/v 0
    have hr : 0<r := div_pos (by norm_num) hx
    let N (φ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) (Polynomial ℂ) := fun i j =>
      (Polynomial.X+3)*(if i=j then 1+Polynomial.X+Polynomial.C (d i) else if j=i+1 then Polynomial.C (f φ i) else if i=j+1 then Polynomial.C (f (-φ) j) else 0)-1
    have hc : ∀ k, ((N θ).det.coeff k).re ≤ ((N 0).det.coeff k).re := by
      intro k
      by_cases hk:k≤3
      · exact h1 v θ hv h7 h8 h9 h10 h11 h12 h0 hA hB k hk
      by_cases hk2:k≤6
      · exact h2 v θ hv h7 h8 h9 h10 h11 h12 h0 hA hB k ⟨by omega,hk2⟩
      by_cases hk3:k≤9
      · exact h3 v θ hv h7 h8 h9 h10 h11 h12 h0 hA hB k ⟨by omega,hk3⟩
      exact h4 v θ hv h7 h8 h9 h10 h11 h12 h0 hA hB k (by omega)
    have hcomp := eval_le_of_coeff_re_le (N θ).det (N 0).det r hr.le hc
    let a : ℝ := (v 0)/(r+3)
    have ha : 0<a := div_pos hx (by linarith)
    have hnon : (r:ℂ)+3≠0 := by
      have hp : 0 < r+3 := by linarith
      exact_mod_cast ne_of_gt hp
    have hxC : (v 0:ℂ)≠0 := by exact_mod_cast hz
    have hscale (φ : Fin 6→ℝ) :
      M φ = (a:ℂ) • (N φ).map (Polynomial.eval (r:ℂ)) := by
      ext i j
      have hrx : (r:ℂ) = 1/(v 0:ℂ) := by unfold r; push_cast; rfl
      have haC : (a:ℂ)=(v 0:ℂ)/((r:ℂ)+3) := by unfold a;push_cast;rfl
      have hden : 1+3*(v 0:ℂ)≠0 := by
        have hp : 0<1+3*v 0 := by linarith
        exact_mod_cast ne_of_gt hp
      have hden2 : 1/(v 0:ℂ)+3≠0 := by rw [←hrx]; exact hnon
      have hden3 : 1+(v 0:ℂ)*3≠0 := by simpa [mul_comm] using hden
      change M φ i j = (a:ℂ)*Polynomial.eval (r:ℂ) (N φ i j)
      by_cases hij:i=j
      · simp only [M,N,if_pos hij,Polynomial.eval_sub,Polynomial.eval_mul,
          Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_one,
          Polynomial.eval_ofNat,haC,hrx]
        field_simp [hxC,hden,hden2,hden3] <;> ring
      by_cases hj:j=i+1
      · simp only [M,N,if_neg hij,if_pos hj,Polynomial.eval_sub,Polynomial.eval_mul,
          Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_one,
          Polynomial.eval_ofNat,haC,hrx]
        field_simp [hxC,hden,hden2,hden3] <;> ring
      by_cases hi:i=j+1
      · simp only [M,N,if_neg hij,if_neg hj,if_pos hi,Polynomial.eval_sub,Polynomial.eval_mul,
          Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_one,
          Polynomial.eval_ofNat,haC,hrx]
        field_simp [hxC,hden,hden2,hden3] <;> ring
      · simp only [M,N,if_neg hij,if_neg hj,if_neg hi,Polynomial.eval_sub,Polynomial.eval_mul,
          Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_one,
          Polynomial.eval_zero,Polynomial.eval_ofNat,haC,hrx]
        field_simp [hxC,hden,hden2,hden3] <;> ring
    have heval (φ : Fin 6→ℝ) :
        ((N φ).map (Polynomial.eval (r:ℂ))).det = ((N φ).det.eval (r:ℂ)) := by
      simpa using ((Polynomial.evalRingHom (r:ℂ)).map_det (N φ)).symm
    rw [hscale θ,hscale 0,Matrix.det_smul,Matrix.det_smul,heval,heval]
    simp only [Fintype.card_fin,← Complex.ofReal_pow,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_le_mul_of_nonneg_left hcomp (pow_nonneg ha.le 6)

end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
