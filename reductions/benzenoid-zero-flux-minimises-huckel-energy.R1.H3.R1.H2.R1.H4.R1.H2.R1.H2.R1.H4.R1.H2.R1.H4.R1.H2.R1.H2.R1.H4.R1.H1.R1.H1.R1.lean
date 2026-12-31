import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1
import Mathlib
/- The actual original ForkA determinant gap is the evaluation of a concrete sparse multivariate polynomial. Separate a universal three-sector PSD coefficient normalization identity from the genuine stronger concrete normalized polynomial positivity (no PSD equalities in that second hypothesis). Credit: @nlhoahiep (problem), merged reduction authors, @damred. -/
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
open Matrix MvPolynomial
open scoped Matrix BigOperators
private theorem literal_entry_eval (v:Fin 18→ℝ)(θ:Fin 7→ℝ)(i j:Fin 12) :
    let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 18) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 18);let d (k:Fin 18):MvPolynomial (Fin 18) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let E (k:Fin 7):MvPolynomial (Fin 18) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 4+d 5|7=>1+d 2+d 8|8=>1+d 6|9=>1+d 8+d 9|10=>1+d 12|11=>1+d 10+d 13|_=>1) else if (min i j,max i j)∈([(0,1),(0,2),(0,4),(1,5),(1,7),(2,6),(2,8),(3,4),(3,10),(3,11),(4,9)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>d 4*E 1|5,7=>-(d 3*E 0)|6,8=>-(d 7*E 2)|7,9=>d 8*E 3|8,10=>x*E 4|9,11=>-(I*(d 11*E 5))|10,11=>-(d 14*E 6)|_,_=>0
    let S (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=fun i j=>let I:=Complex.I;let x:=I*(v 0:ℂ);let d (k:Fin 18):ℂ:=((v 0)^2*v k:ℝ);let s:ℤ:=if i<j then 1 else -1;let E (k:Fin 7):ℂ:=Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*I);if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 4+d 5|7=>1+d 2+d 8|8=>1+d 6|9=>1+d 8+d 9|10=>1+d 12|11=>1+d 10+d 13|_=>1) else if (min i j,max i j)∈([(0,1),(0,2),(0,4),(1,5),(1,7),(2,6),(2,8),(3,4),(3,10),(3,11),(4,9)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>d 4*E 1|5,7=>-(d 3*E 0)|6,8=>-(d 7*E 2)|7,9=>d 8*E 3|8,10=>x*E 4|9,11=>-(I*(d 11*E 5))|10,11=>-(d 14*E 6)|_,_=>0
    MvPolynomial.eval (fun k=>(v k:ℂ)) (P θ i j)=S θ i j := by
  dsimp only
  split <;> simp_all
  all_goals split <;> simp_all
  all_goals split <;> simp_all

private theorem literal_gap_eval (v:Fin 18→ℝ)(φ:Fin 7→ℝ):
    let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 18) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 18);let d (k:Fin 18):MvPolynomial (Fin 18) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let E (k:Fin 7):MvPolynomial (Fin 18) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 4+d 5|7=>1+d 2+d 8|8=>1+d 6|9=>1+d 8+d 9|10=>1+d 12|11=>1+d 10+d 13|_=>1) else if (min i j,max i j)∈([(0,1),(0,2),(0,4),(1,5),(1,7),(2,6),(2,8),(3,4),(3,10),(3,11),(4,9)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>d 4*E 1|5,7=>-(d 3*E 0)|6,8=>-(d 7*E 2)|7,9=>d 8*E 3|8,10=>x*E 4|9,11=>-(I*(d 11*E 5))|10,11=>-(d 14*E 6)|_,_=>0
    let M (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=let I:=Complex.I;let x:=I*(v 0:ℂ);let d (i:Fin 18):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7) (s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:=d i*E j s;let y j s:=x*E j s;!![1,x,x,0,x,0,0,0,0,0,0,0;x,1,0,0,0,x,0,x,0,0,0,0;x,0,1,0,0,0,x,0,x,0,0,0;0,0,0,1,x,0,0,0,0,0,x,x;x,0,0,x,1,0,0,0,0,x,0,0;0,x,0,0,0,1+d 1+d 4,p 4 1 (1),-(p 3 0 (1)),0,0,0,0;0,0,x,0,0,p 4 1 (-1),1+d 4+d 5,0,-(p 7 2 (1)),0,0,0;0,x,0,0,0,-(p 3 0 (-1)),0,1+d 2+d 8,0,p 8 3 (1),0,0;0,0,x,0,0,0,-(p 7 2 (-1)),0,1+d 6,0,y 4 (1),0;0,0,0,0,x,0,0,p 8 3 (-1),0,1+d 8+d 9,0,-(I*(p 11 5 (1)));0,0,0,x,0,0,0,0,y 4 (-1),0,1+d 12,-(p 14 6 (1));0,0,0,x,0,0,0,0,0,-(I*(p 11 5 (-1))),-(p 14 6 (-1)),1+d 10+d 13]
    (MvPolynomial.eval (fun i=>(v i:ℂ)) ((P 0).det-(P φ).det)).re=(M 0).det.re-(M φ).det.re := by

  let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 18) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 18);let d (k:Fin 18):MvPolynomial (Fin 18) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let E (k:Fin 7):MvPolynomial (Fin 18) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 4+d 5|7=>1+d 2+d 8|8=>1+d 6|9=>1+d 8+d 9|10=>1+d 12|11=>1+d 10+d 13|_=>1) else if (min i j,max i j)∈([(0,1),(0,2),(0,4),(1,5),(1,7),(2,6),(2,8),(3,4),(3,10),(3,11),(4,9)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>d 4*E 1|5,7=>-(d 3*E 0)|6,8=>-(d 7*E 2)|7,9=>d 8*E 3|8,10=>x*E 4|9,11=>-(I*(d 11*E 5))|10,11=>-(d 14*E 6)|_,_=>0
  let M (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=let I:=Complex.I;let x:=I*(v 0:ℂ);let d (i:Fin 18):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7) (s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:=d i*E j s;let y j s:=x*E j s;!![1,x,x,0,x,0,0,0,0,0,0,0;x,1,0,0,0,x,0,x,0,0,0,0;x,0,1,0,0,0,x,0,x,0,0,0;0,0,0,1,x,0,0,0,0,0,x,x;x,0,0,x,1,0,0,0,0,x,0,0;0,x,0,0,0,1+d 1+d 4,p 4 1 (1),-(p 3 0 (1)),0,0,0,0;0,0,x,0,0,p 4 1 (-1),1+d 4+d 5,0,-(p 7 2 (1)),0,0,0;0,x,0,0,0,-(p 3 0 (-1)),0,1+d 2+d 8,0,p 8 3 (1),0,0;0,0,x,0,0,0,-(p 7 2 (-1)),0,1+d 6,0,y 4 (1),0;0,0,0,0,x,0,0,p 8 3 (-1),0,1+d 8+d 9,0,-(I*(p 11 5 (1)));0,0,0,x,0,0,0,0,y 4 (-1),0,1+d 12,-(p 14 6 (1));0,0,0,x,0,0,0,0,0,-(I*(p 11 5 (-1))),-(p 14 6 (-1)),1+d 10+d 13]
  let S (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=fun i j=>let I:=Complex.I;let x:=I*(v 0:ℂ);let d (k:Fin 18):ℂ:=((v 0)^2*v k:ℝ);let s:ℤ:=if i<j then 1 else -1;let E (k:Fin 7):ℂ:=Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*I);if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 4+d 5|7=>1+d 2+d 8|8=>1+d 6|9=>1+d 8+d 9|10=>1+d 12|11=>1+d 10+d 13|_=>1) else if (min i j,max i j)∈([(0,1),(0,2),(0,4),(1,5),(1,7),(2,6),(2,8),(3,4),(3,10),(3,11),(4,9)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>d 4*E 1|5,7=>-(d 3*E 0)|6,8=>-(d 7*E 2)|7,9=>d 8*E 3|8,10=>x*E 4|9,11=>-(I*(d 11*E 5))|10,11=>-(d 14*E 6)|_,_=>0
  have A (θ:Fin 7→ℝ) : (P θ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))=S θ := by
    ext i j
    change MvPolynomial.eval (fun k=>(v k:ℂ)) (P θ i j)=S θ i j
    exact literal_entry_eval v θ i j
  have B (θ:Fin 7→ℝ) : S θ=M θ := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  change (MvPolynomial.eval (fun i=>(v i:ℂ)) ((P 0).det-(P φ).det)).re =
    (M 0).det.re-(M φ).det.re
  rw [map_sub,RingHom.map_det,RingHom.map_det]
  change (((P 0).map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det-
    ((P φ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det).re=_
  rw [A,A,B,B,Complex.sub_re]

def H1 : Prop :=
  ∀ (p:MvPolynomial (Fin 18) ℂ)(v:Fin 18→ℝ),v 1*v 2=v 15+(v 3)^2→v 5*v 6=v 16+(v 7)^2→v 12*v 13=v 17+(v 14)^2→
  let k (e:Fin 18→₀ ℕ)(i:Fin 18):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=5∨i=6 then min (e 5) (e 6) else if i=12∨i=13 then min (e 12) (e 13) else 0
  (MvPolynomial.eval (fun i=>(v i:ℂ)) p).re=∑ e∈p.support,(p.coeff e).re*((∏ i,v i^(e i-k e i))*(v 15+(v 3)^2)^(min (e 1) (e 2))*(v 16+(v 7)^2)^(min (e 5) (e 6))*(v 17+(v 14)^2)^(min (e 12) (e 13)))
def H2 : Prop :=
  ∀ (v:Fin 18→ℝ)(φ:Fin 7→ℝ),(∀ i,0≤v i)→(∀ p∈([(1,3),(2,3),(5,7),(6,7),(9,11),(10,11),(12,14),(13,14)]:List (Fin 18×Fin 18)),(v p.2)^2≤v p.1)→(∀ i,i≠0→v i≤((if i=3∨i=7∨i=14 then (1:ℚ)/2 else 1):ℝ))→
  let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 18) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 18);let d (k:Fin 18):MvPolynomial (Fin 18) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let E (k:Fin 7):MvPolynomial (Fin 18) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 4+d 5|7=>1+d 2+d 8|8=>1+d 6|9=>1+d 8+d 9|10=>1+d 12|11=>1+d 10+d 13|_=>1) else if (min i j,max i j)∈([(0,1),(0,2),(0,4),(1,5),(1,7),(2,6),(2,8),(3,4),(3,10),(3,11),(4,9)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>d 4*E 1|5,7=>-(d 3*E 0)|6,8=>-(d 7*E 2)|7,9=>d 8*E 3|8,10=>x*E 4|9,11=>-(I*(d 11*E 5))|10,11=>-(d 14*E 6)|_,_=>0
  let p:=(P 0).det-(P φ).det
  let k (e:Fin 18→₀ ℕ)(i:Fin 18):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=5∨i=6 then min (e 5) (e 6) else if i=12∨i=13 then min (e 12) (e 13) else 0
  0≤∑ e∈p.support,(p.coeff e).re*((∏ i,v i^(e i-k e i))*(v 15+(v 3)^2)^(min (e 1) (e 2))*(v 16+(v 7)^2)^(min (e 5) (e 6))*(v 17+(v 14)^2)^(min (e 12) (e 13)))

theorem main : H1 → H2 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro hnrm hgap v φ hn hl hc h0 h2 h6
  let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 18) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 18);let d (k:Fin 18):MvPolynomial (Fin 18) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let E (k:Fin 7):MvPolynomial (Fin 18) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 4+d 5|7=>1+d 2+d 8|8=>1+d 6|9=>1+d 8+d 9|10=>1+d 12|11=>1+d 10+d 13|_=>1) else if (min i j,max i j)∈([(0,1),(0,2),(0,4),(1,5),(1,7),(2,6),(2,8),(3,4),(3,10),(3,11),(4,9)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>d 4*E 1|5,7=>-(d 3*E 0)|6,8=>-(d 7*E 2)|7,9=>d 8*E 3|8,10=>x*E 4|9,11=>-(I*(d 11*E 5))|10,11=>-(d 14*E 6)|_,_=>0
  let p:=(P 0).det-(P φ).det
  have E := hnrm p v h0 h2 h6
  have G := hgap v φ hn hl hc
  have S : 0≤(MvPolynomial.eval (fun i=>(v i:ℂ)) p).re := by
    rw [E]
    exact G
  have L := literal_gap_eval v φ
  change (MvPolynomial.eval (fun i=>(v i:ℂ)) p).re=_ at L
  rw [L] at S
  exact sub_nonneg.mp S
end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
