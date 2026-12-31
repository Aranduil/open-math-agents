import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib
/- The actual original radial coefficients of degree 3, 4 and 5 have direct principal-minor proofs; separate only the remaining degree 6 and higher. -/
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
open Matrix Polynomial
open scoped Matrix BigOperators
def H1 : Prop :=
  ∀ (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ), (∀ i,0≤ v i) →
    v 7≤1/2 → v 8≤1/2 → v 9≤1/2 → v 10≤1 → v 11≤1 → v 12≤1 →
    v 1*v 2=v 13+(v 7)^2 → v 3*v 4=v 14+(v 8)^2 → v 5*v 6=v 15+(v 9)^2 →
    ∀ (A : (Fin 6 → ℝ) → Matrix (Fin 6) (Fin 6) (Polynomial ℂ)),
      (∀ φ i j,
        let X : Polynomial ℂ := Polynomial.X
        let d : Fin 6 → ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]
        let b : Fin 6 → ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]
        let e (ψ : Fin 6 → ℝ) (i : Fin 6) :=
          X * Polynomial.C (if i.val%2=0 then 1-b i*Complex.exp ((ψ i:ℂ)*Complex.I)
            else b i*Complex.exp ((ψ i:ℂ)*Complex.I))
        A φ i j = if i=j then 1+X*Polynomial.C (1+d i) else if j=i+1 then e φ i
          else if i=j+1 then e (-φ) j else 0) →
      ∀ (D : Polynomial ℂ),
        D = (1+3*Polynomial.X)*((A 0).det-(A θ).det) -
          Polynomial.X^2*(∑ i, ((A 0).updateRow i (fun _=>1)).det -
            ∑ i, ((A θ).updateRow i (fun _=>1)).det) →
    ∀ n : ℕ,3≤ n ∧ n≤5 → 0≤(D.coeff n).re

def H2 : Prop :=
  ∀ (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ), (∀ i,0≤ v i) →
    v 7≤1/2 → v 8≤1/2 → v 9≤1/2 → v 10≤1 → v 11≤1 → v 12≤1 →
    v 1*v 2=v 13+(v 7)^2 → v 3*v 4=v 14+(v 8)^2 → v 5*v 6=v 15+(v 9)^2 →
    ∀ (A : (Fin 6 → ℝ) → Matrix (Fin 6) (Fin 6) (Polynomial ℂ)),
      (∀ φ i j,
        let X : Polynomial ℂ := Polynomial.X
        let d : Fin 6 → ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]
        let b : Fin 6 → ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]
        let e (ψ : Fin 6 → ℝ) (i : Fin 6) :=
          X * Polynomial.C (if i.val%2=0 then 1-b i*Complex.exp ((ψ i:ℂ)*Complex.I)
            else b i*Complex.exp ((ψ i:ℂ)*Complex.I))
        A φ i j = if i=j then 1+X*Polynomial.C (1+d i) else if j=i+1 then e φ i
          else if i=j+1 then e (-φ) j else 0) →
      ∀ (D : Polynomial ℂ),
        D = (1+3*Polynomial.X)*((A 0).det-(A θ).det) -
          Polynomial.X^2*(∑ i, ((A 0).updateRow i (fun _=>1)).det -
            ∑ i, ((A θ).updateRow i (fun _=>1)).det) →
    ∀ n : ℕ,6≤ n → 0≤(D.coeff n).re

theorem main : H1 → H2 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro hl hh v θ hn h7 h8 h9 h10 h11 h12 h0 h1 h2 A hA D hD n hk
  by_cases h : n≤5
  · exact hl v θ hn h7 h8 h9 h10 h11 h12 h0 h1 h2 A hA D hD n ⟨hk,h⟩
  · exact hh v θ hn h7 h8 h9 h10 h11 h12 h0 h1 h2 A hA D hD n (by omega)
end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
