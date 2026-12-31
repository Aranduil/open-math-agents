import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
/-! Exact generic normalized determinant evaluation and independent zero-slack base plus the two original mixed-diagonal cofactor restorations. All actual weights, signs and PSD slack coordinates retained. Credit: @nlhoahiep (problem), merged reduction authors, @damred. -/
open Matrix MvPolynomial
open scoped Matrix BigOperators
private lemma literal_matrix_eval (v:Fin 18→ℝ)(φ:Fin 7→ℝ):
  let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 18) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 18);let d (k:Fin 18):MvPolynomial (Fin 18) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 18) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 5+d 8|8=>1+d 7+d 9|9=>1+d 8+d 10|10=>1+d 9+d 13|11=>1+d 11+d 14|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,7),(1,5),(1,6),(2,3),(2,4),(2,9),(3,8),(4,10),(4,11)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,7=>-(I*(d 6*e 1))|6,8=>d 7*e 2|7,9=>d 8*e 3|8,10=>d 9*e 4|9,11=>-(I*(d 12*e 5))|10,11=>-(d 15*e 6)|_,_=>0
  let M (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=fun i j=>let I:=Complex.I;let x:=I*(v 0:ℂ);let d (k:Fin 18):ℂ:=((v 0)^2*v k:ℝ);let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):ℂ:=Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*I);if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 5+d 8|8=>1+d 7+d 9|9=>1+d 8+d 10|10=>1+d 9+d 13|11=>1+d 11+d 14|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,7),(1,5),(1,6),(2,3),(2,4),(2,9),(3,8),(4,10),(4,11)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,7=>-(I*(d 6*e 1))|6,8=>d 7*e 2|7,9=>d 8*e 3|8,10=>d 9*e 4|9,11=>-(I*(d 12*e 5))|10,11=>-(d 15*e 6)|_,_=>0
  (P φ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))=M φ := by
  let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 18) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 18);let d (k:Fin 18):MvPolynomial (Fin 18) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 18) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 5+d 8|8=>1+d 7+d 9|9=>1+d 8+d 10|10=>1+d 9+d 13|11=>1+d 11+d 14|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,7),(1,5),(1,6),(2,3),(2,4),(2,9),(3,8),(4,10),(4,11)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,7=>-(I*(d 6*e 1))|6,8=>d 7*e 2|7,9=>d 8*e 3|8,10=>d 9*e 4|9,11=>-(I*(d 12*e 5))|10,11=>-(d 15*e 6)|_,_=>0
  let M (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=fun i j=>let I:=Complex.I;let x:=I*(v 0:ℂ);let d (k:Fin 18):ℂ:=((v 0)^2*v k:ℝ);let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):ℂ:=Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*I);if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 5+d 8|8=>1+d 7+d 9|9=>1+d 8+d 10|10=>1+d 9+d 13|11=>1+d 11+d 14|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,7),(1,5),(1,6),(2,3),(2,4),(2,9),(3,8),(4,10),(4,11)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,7=>-(I*(d 6*e 1))|6,8=>d 7*e 2|7,9=>d 8*e 3|8,10=>d 9*e 4|9,11=>-(I*(d 12*e 5))|10,11=>-(d 15*e 6)|_,_=>0
  change (P φ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))=M φ
  funext i j
  change MvPolynomial.eval (fun k=>(v k:ℂ)) (P φ i j)=M φ i j
  simp only [P,M]
  split <;> simp_all
  all_goals split <;> simp_all
  all_goals split <;> simp_all
private lemma literal_gap_eval (v:Fin 18→ℝ)(φ:Fin 7→ℝ):
  let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 18) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 18);let d (k:Fin 18):MvPolynomial (Fin 18) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 18) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 5+d 8|8=>1+d 7+d 9|9=>1+d 8+d 10|10=>1+d 9+d 13|11=>1+d 11+d 14|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,7),(1,5),(1,6),(2,3),(2,4),(2,9),(3,8),(4,10),(4,11)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,7=>-(I*(d 6*e 1))|6,8=>d 7*e 2|7,9=>d 8*e 3|8,10=>d 9*e 4|9,11=>-(I*(d 12*e 5))|10,11=>-(d 15*e 6)|_,_=>0
  let M (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=fun i j=>let I:=Complex.I;let x:=I*(v 0:ℂ);let d (k:Fin 18):ℂ:=((v 0)^2*v k:ℝ);let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):ℂ:=Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*I);if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 5+d 8|8=>1+d 7+d 9|9=>1+d 8+d 10|10=>1+d 9+d 13|11=>1+d 11+d 14|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,7),(1,5),(1,6),(2,3),(2,4),(2,9),(3,8),(4,10),(4,11)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,7=>-(I*(d 6*e 1))|6,8=>d 7*e 2|7,9=>d 8*e 3|8,10=>d 9*e 4|9,11=>-(I*(d 12*e 5))|10,11=>-(d 15*e 6)|_,_=>0
  (MvPolynomial.eval (fun i=>(v i:ℂ)) ((P 0).det-(P φ).det)).re=(M 0).det.re-(M φ).det.re := by
  let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 18) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 18);let d (k:Fin 18):MvPolynomial (Fin 18) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 18) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 5+d 8|8=>1+d 7+d 9|9=>1+d 8+d 10|10=>1+d 9+d 13|11=>1+d 11+d 14|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,7),(1,5),(1,6),(2,3),(2,4),(2,9),(3,8),(4,10),(4,11)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,7=>-(I*(d 6*e 1))|6,8=>d 7*e 2|7,9=>d 8*e 3|8,10=>d 9*e 4|9,11=>-(I*(d 12*e 5))|10,11=>-(d 15*e 6)|_,_=>0
  let M (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=fun i j=>let I:=Complex.I;let x:=I*(v 0:ℂ);let d (k:Fin 18):ℂ:=((v 0)^2*v k:ℝ);let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):ℂ:=Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*I);if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 5+d 8|8=>1+d 7+d 9|9=>1+d 8+d 10|10=>1+d 9+d 13|11=>1+d 11+d 14|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,7),(1,5),(1,6),(2,3),(2,4),(2,9),(3,8),(4,10),(4,11)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,7=>-(I*(d 6*e 1))|6,8=>d 7*e 2|7,9=>d 8*e 3|8,10=>d 9*e 4|9,11=>-(I*(d 12*e 5))|10,11=>-(d 15*e 6)|_,_=>0
  change (MvPolynomial.eval (fun i=>(v i:ℂ)) ((P 0).det-(P φ).det)).re=(M 0).det.re-(M φ).det.re
  rw [map_sub,RingHom.map_det,RingHom.map_det]
  change (((P 0).map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det-
    ((P φ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det).re=_
  have E0 := literal_matrix_eval v 0
  have Eφ := literal_matrix_eval v φ
  change ((P 0).map (MvPolynomial.eval (fun i=>(v i:ℂ))))=M 0 at E0
  change ((P φ).map (MvPolynomial.eval (fun i=>(v i:ℂ))))=M φ at Eφ
  rw [E0,Eφ,Complex.sub_re]
def H1 : Prop :=
  ∀ (g:MvPolynomial (Fin 18) ℂ)(v:Fin 18→ℝ),
    v 1*v 2=v 16+(v 3)^2→v 13*v 14=v 17+(v 15)^2→
  let k (e:Fin 18→₀ℕ)(i:Fin 18):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=13∨i=14 then min (e 13) (e 14) else 0
  (MvPolynomial.eval (fun i=>(v i:ℂ)) g).re=∑ e∈g.support,(g.coeff e).re*((∏ i,v i^(e i-k e i))*(v 16+(v 3)^2)^(min (e 1) (e 2))*(v 17+(v 15)^2)^(min (e 13) (e 14)))

def H2 : Prop :=
  ∀ (v:Fin 18→ℝ)(φ:Fin 7→ℝ),(∀ i,0≤v i)→
    (∀ q∈([(1,3),(2,3),(4,6),(5,6),(10,12),(11,12),(13,15),(14,15)]:List (Fin 18×Fin 18)),(v q.2)^2≤v q.1)→
    (∀ i,i≠0→v i≤((if i=3∨i=15 then (1:ℚ)/2 else 1):ℝ))→
  let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 18) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 18);let d (k:Fin 18):MvPolynomial (Fin 18) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 18) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 5+d 8|8=>1+d 7+d 9|9=>1+d 8+d 10|10=>1+d 9+d 13|11=>1+d 11+d 14|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,7),(1,5),(1,6),(2,3),(2,4),(2,9),(3,8),(4,10),(4,11)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,7=>-(I*(d 6*e 1))|6,8=>d 7*e 2|7,9=>d 8*e 3|8,10=>d 9*e 4|9,11=>-(I*(d 12*e 5))|10,11=>-(d 15*e 6)|_,_=>0
  let g:=(P 0).det-(P φ).det
  let k (e:Fin 18→₀ℕ)(i:Fin 18):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=13∨i=14 then min (e 13) (e 14) else 0
  let F (w:Fin 18→ℝ):ℝ:=∑ e∈g.support,(g.coeff e).re*((∏ i,w i^(e i-k e i))*(w 16+(w 3)^2)^(min (e 1) (e 2))*(w 17+(w 15)^2)^(min (e 13) (e 14)))
  0≤F (fun i=>if i=16∨i=17 then 0 else v i)

def H3 : Prop :=
  ∀ (v:Fin 18→ℝ)(φ:Fin 7→ℝ),(∀ i,0≤v i)→
    (∀ q∈([(1,3),(2,3),(4,6),(5,6),(10,12),(11,12),(13,15),(14,15)]:List (Fin 18×Fin 18)),(v q.2)^2≤v q.1)→
    (∀ i,i≠0→v i≤((if i=3∨i=15 then (1:ℚ)/2 else 1):ℝ))→
  let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 18) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 18);let d (k:Fin 18):MvPolynomial (Fin 18) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 18) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 5+d 8|8=>1+d 7+d 9|9=>1+d 8+d 10|10=>1+d 9+d 13|11=>1+d 11+d 14|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,7),(1,5),(1,6),(2,3),(2,4),(2,9),(3,8),(4,10),(4,11)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,7=>-(I*(d 6*e 1))|6,8=>d 7*e 2|7,9=>d 8*e 3|8,10=>d 9*e 4|9,11=>-(I*(d 12*e 5))|10,11=>-(d 15*e 6)|_,_=>0
  let g:=(P 0).det-(P φ).det
  let k (e:Fin 18→₀ℕ)(i:Fin 18):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=13∨i=14 then min (e 13) (e 14) else 0
  let F (w:Fin 18→ℝ):ℝ:=∑ e∈g.support,(g.coeff e).re*((∏ i,w i^(e i-k e i))*(w 16+(w 3)^2)^(min (e 1) (e 2))*(w 17+(w 15)^2)^(min (e 13) (e 14)))
  F (fun i=>if i=16∨i=17 then 0 else v i)≤F (fun i=>if i=17 then 0 else v i)

def H4 : Prop :=
  ∀ (v:Fin 18→ℝ)(φ:Fin 7→ℝ),(∀ i,0≤v i)→
    (∀ q∈([(1,3),(2,3),(4,6),(5,6),(10,12),(11,12),(13,15),(14,15)]:List (Fin 18×Fin 18)),(v q.2)^2≤v q.1)→
    (∀ i,i≠0→v i≤((if i=3∨i=15 then (1:ℚ)/2 else 1):ℝ))→
  let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 18) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 18);let d (k:Fin 18):MvPolynomial (Fin 18) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 18) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 5+d 8|8=>1+d 7+d 9|9=>1+d 8+d 10|10=>1+d 9+d 13|11=>1+d 11+d 14|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,7),(1,5),(1,6),(2,3),(2,4),(2,9),(3,8),(4,10),(4,11)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,7=>-(I*(d 6*e 1))|6,8=>d 7*e 2|7,9=>d 8*e 3|8,10=>d 9*e 4|9,11=>-(I*(d 12*e 5))|10,11=>-(d 15*e 6)|_,_=>0
  let g:=(P 0).det-(P φ).det
  let k (e:Fin 18→₀ℕ)(i:Fin 18):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=13∨i=14 then min (e 13) (e 14) else 0
  let F (w:Fin 18→ℝ):ℝ:=∑ e∈g.support,(g.coeff e).re*((∏ i,w i^(e i-k e i))*(w 16+(w 3)^2)^(min (e 1) (e 2))*(w 17+(w 15)^2)^(min (e 13) (e 14)))
  F (fun i=>if i=17 then 0 else v i)≤F v

theorem main : H1 → H2 → H3 → H4 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro hnrm hbase hfirst hsecond v φ hn hl hc h0 h1
  let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 18) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 18);let d (k:Fin 18):MvPolynomial (Fin 18) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 18) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 5+d 8|8=>1+d 7+d 9|9=>1+d 8+d 10|10=>1+d 9+d 13|11=>1+d 11+d 14|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,7),(1,5),(1,6),(2,3),(2,4),(2,9),(3,8),(4,10),(4,11)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,7=>-(I*(d 6*e 1))|6,8=>d 7*e 2|7,9=>d 8*e 3|8,10=>d 9*e 4|9,11=>-(I*(d 12*e 5))|10,11=>-(d 15*e 6)|_,_=>0
  let g:=(P 0).det-(P φ).det
  have E := hnrm g v h0 h1
  have A := hbase v φ hn hl (by
    intro i hi
    by_cases h : i=3∨i=15 <;> simpa [h] using hc i hi)
  have B := hfirst v φ hn hl (by
    intro i hi
    by_cases h : i=3∨i=15 <;> simpa [h] using hc i hi)
  have C := hsecond v φ hn hl (by
    intro i hi
    by_cases h : i=3∨i=15 <;> simpa [h] using hc i hi)
  have G := (A.trans B).trans C
  have Q : 0≤(MvPolynomial.eval (fun i=>(v i:ℂ)) g).re := by
    rw [E]
    exact G
  have L := literal_gap_eval v φ
  have L' : (MvPolynomial.eval (fun i=>(v i:ℂ)) g).re=_ := L
  rw [L'] at Q
  exact sub_nonneg.mp Q
end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
