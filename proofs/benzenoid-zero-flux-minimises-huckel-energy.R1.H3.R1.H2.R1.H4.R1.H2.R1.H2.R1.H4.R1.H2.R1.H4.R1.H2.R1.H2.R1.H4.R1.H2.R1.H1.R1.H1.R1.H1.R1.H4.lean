import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib
/-! Exact original normalized weighted PathA/B physical cofactor gap and independent PSD cone. Credit: @nlhoahiep (problem), merged reduction authors, @damred; prior credited @yhay81 and @SirMacke analytic/topological helpers preserved. Private exact kernel receipt graph; this prospective standalone must pass official current-main scope separately. -/

section
/-!
Separate the full closed-five family, including both native simple five-path
representatives as well as native forks, from genuinely nonclosed higher
components. The first hypothesis permits arbitrary physical size and all
antisymmetric phases.
Credit: @nlhoahiep (problem), the merged reduction authors, @damred.
-/
namespace Astra2.ExtendedClosedFiveComplementV1
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy

def ParentLiteral : Prop :=
  let V := ℤ×ℤ×Bool
  let F (H : Finset (ℤ×ℤ)) (u:V) : Prop := cellsOf u⊆H
  let L (u v:V) : Prop := u≠v ∧ (cellsOf u∩cellsOf v).card=2
  let C (H:Finset (ℤ×ℤ)) (K:Finset V):Prop := (∀ a∈K,F H a) ∧ ∀ a∈K,∀ z,F H z → z∉K → (cellsOf a∩cellsOf z).card≤1
  let E (H:Finset (ℤ×ℤ)):Prop := ∀ u v w z p,F H u→F H v→F H w→F H z→F H p→u≠w→v≠z→u≠z→L u v→L v w→L w z→p∉({u,v,w,z}:Finset V)→(L u p∨L v p∨L w p∨L z p)→C H ({u,v,w,z,p}:Finset V)
  let N (H:Finset (ℤ×ℤ)):Prop := ∀ u v w z p,F H u→F H v→F H w→F H z→F H p→u≠w→v≠z→w≠p→u≠p→L u v→L v w→L w z→L z p→False
  ∀ H,IsBenzenoid H→7≤H.card→(8≤H.card∨27≤(verts H).card)→
    (∃ u v:V,u≠v ∧ F H u ∧ F H v)→
    (¬∃ u v:V,F H u ∧ F H v ∧ L u v ∧ ∀ w,F H w→w=u∨w=v)→
    (∃ u v:V,F H u∧F H v∧u≠v∧2≤(cellsOf u∩cellsOf v).card)→
    ¬(∀ u v:V,F H u→F H v→L u v→∀ w,F H w→w≠u→w≠v→(cellsOf u∩cellsOf w).card≤1 ∧ (cellsOf v∩cellsOf w).card≤1)→
    ¬(∀ u v w:V,F H u→F H v→F H w→u≠w→L u v→L v w→C H ({u,v,w}:Finset V))→
    ¬(∀ u v w z:V,F H u→F H v→F H w→F H z→u≠w→v≠z→u≠z→L u v→L v w→L w z→C H ({u,v,w,z}:Finset V))→
    ¬(E H ∧ N H)→∀ θ:V→V→ℝ,(∀ u v,θ v u= -θ u v)→(∀ u v,-Real.pi≤θ u v ∧ θ u v≤Real.pi)→traceAbs (hamiltonian H θ)≤traceAbs (hamiltonian H fun _ _=>0)

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy

def H1 : Prop :=
  let V := ℤ×ℤ×Bool
  let F (H : Finset (ℤ×ℤ)) (u:V) : Prop := cellsOf u⊆H
  let L (u v:V) : Prop := u≠v ∧ (cellsOf u∩cellsOf v).card=2
  let C (H:Finset (ℤ×ℤ)) (K:Finset V):Prop := (∀ a∈K,F H a) ∧ ∀ a∈K,∀ z,F H z → z∉K → (cellsOf a∩cellsOf z).card≤1
  let E (H:Finset (ℤ×ℤ)):Prop := ∀ u v w z p,F H u→F H v→F H w→F H z→F H p→u≠w→v≠z→u≠z→L u v→L v w→L w z→p∉({u,v,w,z}:Finset V)→(L u p∨L v p∨L w p∨L z p)→C H ({u,v,w,z,p}:Finset V)
  ∀ H,IsBenzenoid H→E H→∀ θ:V→V→ℝ,(∀ u v,θ v u= -θ u v)→traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0)

def H2 : Prop :=
  let V := ℤ×ℤ×Bool
  let F (H : Finset (ℤ×ℤ)) (u:V) : Prop := cellsOf u⊆H
  let L (u v:V) : Prop := u≠v ∧ (cellsOf u∩cellsOf v).card=2
  let C (H:Finset (ℤ×ℤ)) (K:Finset V):Prop := (∀ a∈K,F H a) ∧ ∀ a∈K,∀ z,F H z → z∉K → (cellsOf a∩cellsOf z).card≤1
  let E (H:Finset (ℤ×ℤ)):Prop := ∀ u v w z p,F H u→F H v→F H w→F H z→F H p→u≠w→v≠z→u≠z→L u v→L v w→L w z→p∉({u,v,w,z}:Finset V)→(L u p∨L v p∨L w p∨L z p)→C H ({u,v,w,z,p}:Finset V)
  ∀ H,IsBenzenoid H→7≤H.card→(8≤H.card∨27≤(verts H).card)→
    (∃ u v:V,u≠v ∧ F H u ∧ F H v)→
    (¬∃ u v:V,F H u ∧ F H v ∧ L u v ∧ ∀ w,F H w→w=u∨w=v)→
    (∃ u v:V,F H u∧F H v∧u≠v∧2≤(cellsOf u∩cellsOf v).card)→
    ¬(∀ u v:V,F H u→F H v→L u v→∀ w,F H w→w≠u→w≠v→(cellsOf u∩cellsOf w).card≤1 ∧ (cellsOf v∩cellsOf w).card≤1)→
    ¬(∀ u v w:V,F H u→F H v→F H w→u≠w→L u v→L v w→C H ({u,v,w}:Finset V))→
    ¬(∀ u v w z:V,F H u→F H v→F H w→F H z→u≠w→v≠z→u≠z→L u v→L v w→L w z→C H ({u,v,w,z}:Finset V))→
    ¬E H→∀ θ:V→V→ℝ,(∀ u v,θ v u= -θ u v)→(∀ u v,-Real.pi≤θ u v ∧ θ u v≤Real.pi)→traceAbs (hamiltonian H θ)≤traceAbs (hamiltonian H fun _ _=>0)

theorem main : H1 → H2 → ParentLiteral := by
  intro h1 h2 H hb hsize hlarge hm hno hAdj hNM h3 h4 hEN θ hs hbd
  unfold H1 at h1
  unfold H2 at h2
  dsimp only at h1 h2
  let V := ℤ×ℤ×Bool
  let F (H : Finset (ℤ×ℤ)) (u:V) : Prop := cellsOf u⊆H
  let L (u v:V) : Prop := u≠v ∧ (cellsOf u∩cellsOf v).card=2
  let C (H:Finset (ℤ×ℤ)) (K:Finset V):Prop := (∀ a∈K,F H a) ∧ ∀ a∈K,∀ z,F H z → z∉K → (cellsOf a∩cellsOf z).card≤1
  let E (H:Finset (ℤ×ℤ)):Prop := ∀ u v w z p,F H u→F H v→F H w→F H z→F H p→u≠w→v≠z→u≠z→L u v→L v w→L w z→p∉({u,v,w,z}:Finset V)→(L u p∨L v p∨L w p∨L z p)→C H ({u,v,w,z,p}:Finset V)
  by_cases h : E H
  · exact h1 H hb h θ hs
  · exact h2 H hb hsize hlarge hm hno hAdj hNM h3 h4 h θ hs hbd

end Astra2.ExtendedClosedFiveComplementV1
end

section
/-! The three literal native weighted joining theorems, for PathA, PathB and ForkA, plus the original arbitrary-size induction converting all three loaded inequalities to physical Hückel-energy minimization. Credit: @nlhoahiep (problem), merged reduction authors, @damred. -/
namespace Astra2.ExtendedClosedFiveNativeSplitV1
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix

def H1 : Prop :=
  let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0≤W u v)→(∀ u v,W u v≤W' u v)→∀(r r':V→ℝ),(∀ u,1≤r u)→(∀ u,r u≤r' u)→P W r→P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖≤‖(M 0 W' r' t).det‖
  let J (S : ℤ→ℤ→Finset V):Prop:=∀ H:Finset (ℤ×ℤ),IsBenzenoid H→∀ a b:ℤ,let A:Finset V:=S a b;((∀ u∈A,cellsOf u⊆H)∧∀ u∈A,∀ z:V,cellsOf z⊆H→z∉A→(cellsOf u∩cellsOf z).card≤1)→(∀ K:Finset (ℤ×ℤ),K⊆H→K.card<H.card→IsBenzenoid K→G K)→G H
  J (fun a b:ℤ=>{(a,b,true),(a,b,false),(a+1,b,true),(a+1,b,false),(a+1,b+1,true)})

def H2 : Prop :=
  let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0≤W u v)→(∀ u v,W u v≤W' u v)→∀(r r':V→ℝ),(∀ u,1≤r u)→(∀ u,r u≤r' u)→P W r→P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖≤‖(M 0 W' r' t).det‖
  let J (S : ℤ→ℤ→Finset V):Prop:=∀ H:Finset (ℤ×ℤ),IsBenzenoid H→∀ a b:ℤ,let A:Finset V:=S a b;((∀ u∈A,cellsOf u⊆H)∧∀ u∈A,∀ z:V,cellsOf z⊆H→z∉A→(cellsOf u∩cellsOf z).card≤1)→(∀ K:Finset (ℤ×ℤ),K⊆H→K.card<H.card→IsBenzenoid K→G K)→G H
  J (fun a b:ℤ=>{(a,b,true),(a,b,false),(a+1,b,true),(a+1,b,false),(a+2,b,true)})

def H3 : Prop :=
  let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0≤W u v)→(∀ u v,W u v≤W' u v)→∀(r r':V→ℝ),(∀ u,1≤r u)→(∀ u,r u≤r' u)→P W r→P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖≤‖(M 0 W' r' t).det‖
  let J (S : ℤ→ℤ→Finset V):Prop:=∀ H:Finset (ℤ×ℤ),IsBenzenoid H→∀ a b:ℤ,let A:Finset V:=S a b;((∀ u∈A,cellsOf u⊆H)∧∀ u∈A,∀ z:V,cellsOf z⊆H→z∉A→(cellsOf u∩cellsOf z).card≤1)→(∀ K:Finset (ℤ×ℤ),K⊆H→K.card<H.card→IsBenzenoid K→G K)→G H
  J (fun a b:ℤ=>{(a,b,true),(a,b,false),(a+1,b,true),(a,b+1,true),(a+1,b,false)})

def H4 : Prop :=
  let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0≤W u v)→(∀ u v,W u v≤W' u v)→∀(r r':V→ℝ),(∀ u,1≤r u)→(∀ u,r u≤r' u)→P W r→P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖≤‖(M 0 W' r' t).det‖
  let J (S : ℤ→ℤ→Finset V):Prop:=∀ H:Finset (ℤ×ℤ),IsBenzenoid H→∀ a b:ℤ,let A:Finset V:=S a b;((∀ u∈A,cellsOf u⊆H)∧∀ u∈A,∀ z:V,cellsOf z⊆H→z∉A→(cellsOf u∩cellsOf z).card≤1)→(∀ K:Finset (ℤ×ℤ),K⊆H→K.card<H.card→IsBenzenoid K→G K)→G H
  J (fun a b:ℤ=>{(a,b,true),(a,b,false),(a+1,b,true),(a+1,b,false),(a+1,b+1,true)})→
  J (fun a b:ℤ=>{(a,b,true),(a,b,false),(a+1,b,true),(a+1,b,false),(a+2,b,true)})→
  J (fun a b:ℤ=>{(a,b,true),(a,b,false),(a+1,b,true),(a,b+1,true),(a+1,b,false)})→
  (let V := ℤ×ℤ×Bool
  let F (H : Finset (ℤ×ℤ)) (u:V) : Prop := cellsOf u⊆H
  let L (u v:V) : Prop := u≠v ∧ (cellsOf u∩cellsOf v).card=2
  let C (H:Finset (ℤ×ℤ)) (K:Finset V):Prop := (∀ a∈K,F H a) ∧ ∀ a∈K,∀ z,F H z → z∉K → (cellsOf a∩cellsOf z).card≤1
  let E (H:Finset (ℤ×ℤ)):Prop := ∀ u v w z p,F H u→F H v→F H w→F H z→F H p→u≠w→v≠z→u≠z→L u v→L v w→L w z→p∉({u,v,w,z}:Finset V)→(L u p∨L v p∨L w p∨L z p)→C H ({u,v,w,z,p}:Finset V)
  ∀ H,IsBenzenoid H→E H→∀ θ:V→V→ℝ,(∀ u v,θ v u= -θ u v)→traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0))

theorem main : H1 → H2 → H3 → H4 → Astra2.ExtendedClosedFiveComplementV1.H1 := by
  intro a b c d
  exact d a b c
end Astra2.ExtendedClosedFiveNativeSplitV1
end

section
namespace Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Matrix
open scoped Matrix ComplexOrder BigOperators
noncomputable def compactMatrix (v:Fin 19→ℝ) (φ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ :=
  fun i j=>let I:=Complex.I;let x:=I*(v 0:ℂ);let d (k:Fin 19):ℂ:=((v 0)^2*v k:ℝ);let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):ℂ:=Complex.exp ((((s:ℝ)*φ k:ℝ):ℂ)*I);if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 8|8=>1+d 5|9=>1+d 7+d 11|10=>1+d 9+d 14|11=>1+d 12+d 15|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,8),(1,5),(1,6),(2,3),(2,4),(2,11),(3,9),(4,7),(4,10)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,8=>-(I*(d 6*e 1))|6,9=>d 7*e 2|7,8=>x*e 3|7,10=>-(d 10*e 4)|9,11=>-(I*(d 13*e 5))|10,11=>-(I*(d 16*e 6))|_,_=>0

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Matrix
open scoped Matrix ComplexOrder BigOperators
def H1 : Prop :=
  ∀ (v:Fin 19→ℝ)(φ:Fin 7→ℝ),(∀ i,0≤v i)→(∀ q∈([(1,3),(2,3),(4,6),(5,6),(8,10),(9,10),(11,13),(12,13),(14,16),(15,16)]:List (Fin 19×Fin 19)),(v q.2)^2≤v q.1)→(∀ i,i≠0→v i≤((if i=3∨i=10 then 1/2 else 1:ℚ):ℝ))→v 1*v 2=v 17+(v 3)^2→v 8*v 9=v 18+(v 10)^2→let M (φ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=fun i j=>let I:=Complex.I;let x:=I*(v 0:ℂ);let d (k:Fin 19):ℂ:=((v 0)^2*v k:ℝ);let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):ℂ:=Complex.exp ((((s:ℝ)*φ k:ℝ):ℂ)*I);if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 8|8=>1+d 5|9=>1+d 7+d 11|10=>1+d 9+d 14|11=>1+d 12+d 15|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,8),(1,5),(1,6),(2,3),(2,4),(2,11),(3,9),(4,7),(4,10)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,8=>-(I*(d 6*e 1))|6,9=>d 7*e 2|7,8=>x*e 3|7,10=>-(d 10*e 4)|9,11=>-(I*(d 13*e 5))|10,11=>-(I*(d 16*e 6))|_,_=>0;(M φ).det.re≤(M 0).det.re

def H2 : Prop :=
  (∀ (v:Fin 19→ℝ)(φ:Fin 7→ℝ),(∀ i,0≤v i)→(∀ q∈([(1,3),(2,3),(4,6),(5,6),(8,10),(9,10),(11,13),(12,13),(14,16),(15,16)]:List (Fin 19×Fin 19)),(v q.2)^2≤v q.1)→(∀ i,i≠0→v i≤((if i=3∨i=10 then 1/2 else 1:ℚ):ℝ))→v 1*v 2=v 17+(v 3)^2→v 8*v 9=v 18+(v 10)^2→let M (φ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=fun i j=>let I:=Complex.I;let x:=I*(v 0:ℂ);let d (k:Fin 19):ℂ:=((v 0)^2*v k:ℝ);let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):ℂ:=Complex.exp ((((s:ℝ)*φ k:ℝ):ℂ)*I);if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 8|8=>1+d 5|9=>1+d 7+d 11|10=>1+d 9+d 14|11=>1+d 12+d 15|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,8),(1,5),(1,6),(2,3),(2,4),(2,11),(3,9),(4,7),(4,10)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,8=>-(I*(d 6*e 1))|6,9=>d 7*e 2|7,8=>x*e 3|7,10=>-(d 10*e 4)|9,11=>-(I*(d 13*e 5))|10,11=>-(I*(d 16*e 6))|_,_=>0;(M φ).det.re≤(M 0).det.re) → (let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0≤W u v)→(∀ u v,W u v≤W' u v)→∀(r r':V→ℝ),(∀ u,1≤r u)→(∀ u,r u≤r' u)→P W r→P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖≤‖(M 0 W' r' t).det‖
  let J (S : ℤ→ℤ→Finset V):Prop:=∀ H:Finset (ℤ×ℤ),IsBenzenoid H→∀ a b:ℤ,let A:Finset V:=S a b;((∀ u∈A,cellsOf u⊆H)∧∀ u∈A,∀ z:V,cellsOf z⊆H→z∉A→(cellsOf u∩cellsOf z).card≤1)→(∀ K:Finset (ℤ×ℤ),K⊆H→K.card<H.card→IsBenzenoid K→G K)→G H
  J (fun a b:ℤ=>{(a,b,true),(a,b,false),(a+1,b,true),(a+1,b,false),(a+1,b+1,true)}))

theorem main : H1 → H2 → Astra2.ExtendedClosedFiveNativeSplitV1.H1 := fun a b => b a
end Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathACompactNormalizedFourPartSplitV4
/-! Exact generic normalized determinant evaluation and independent zero-slack base plus the two original mixed-diagonal cofactor restorations. All actual weights, signs and PSD slack coordinates retained. Credit: @nlhoahiep (problem), merged reduction authors, @damred. -/
open Matrix MvPolynomial
open scoped Matrix BigOperators
private noncomputable def literalP (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 19) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 19);let d (k:Fin 19):MvPolynomial (Fin 19) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 19) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 8|8=>1+d 5|9=>1+d 7+d 11|10=>1+d 9+d 14|11=>1+d 12+d 15|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,8),(1,5),(1,6),(2,3),(2,4),(2,11),(3,9),(4,7),(4,10)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,8=>-(I*(d 6*e 1))|6,9=>d 7*e 2|7,8=>x*e 3|7,10=>-(d 10*e 4)|9,11=>-(I*(d 13*e 5))|10,11=>-(I*(d 16*e 6))|_,_=>0
private noncomputable def literalM (v:Fin 19→ℝ) (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) ℂ:=fun i j=>let I:=Complex.I;let x:=I*(v 0:ℂ);let d (k:Fin 19):ℂ:=((v 0)^2*v k:ℝ);let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):ℂ:=Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*I);if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 8|8=>1+d 5|9=>1+d 7+d 11|10=>1+d 9+d 14|11=>1+d 12+d 15|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,8),(1,5),(1,6),(2,3),(2,4),(2,11),(3,9),(4,7),(4,10)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,8=>-(I*(d 6*e 1))|6,9=>d 7*e 2|7,8=>x*e 3|7,10=>-(d 10*e 4)|9,11=>-(I*(d 13*e 5))|10,11=>-(I*(d 16*e 6))|_,_=>0
private lemma literal_matrix_eval (v:Fin 19→ℝ)(φ:Fin 7→ℝ):
    (literalP φ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))=literalM v φ := by
  ext i j
  simp only [Matrix.map_apply,literalP,literalM]
  split <;> simp_all
  all_goals split <;> simp_all
  all_goals split <;> simp_all
private lemma literal_gap_eval (v:Fin 19→ℝ)(φ:Fin 7→ℝ):
    (MvPolynomial.eval (fun i=>(v i:ℂ)) ((literalP 0).det-(literalP φ).det)).re=
    (literalM v 0).det.re-(literalM v φ).det.re := by
  rw [map_sub,RingHom.map_det,RingHom.map_det]
  change (((literalP 0).map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det-
    ((literalP φ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det).re=_
  rw [literal_matrix_eval,literal_matrix_eval,Complex.sub_re]
def H1 : Prop :=
  ∀ (g:MvPolynomial (Fin 19) ℂ)(v:Fin 19→ℝ),
    v 1*v 2=v 17+(v 3)^2→v 8*v 9=v 18+(v 10)^2→
  let k (e:Fin 19→₀ℕ)(i:Fin 19):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=8∨i=9 then min (e 8) (e 9) else 0
  (MvPolynomial.eval (fun i=>(v i:ℂ)) g).re=∑ e∈g.support,(g.coeff e).re*((∏ i,v i^(e i-k e i))*(v 17+(v 3)^2)^(min (e 1) (e 2))*(v 18+(v 10)^2)^(min (e 8) (e 9)))

def H2 : Prop :=
  ∀ (v:Fin 19→ℝ)(φ:Fin 7→ℝ),(∀ i,0≤v i)→
    (∀ q∈([(1,3),(2,3),(4,6),(5,6),(8,10),(9,10),(11,13),(12,13),(14,16),(15,16)]:List (Fin 19×Fin 19)),(v q.2)^2≤v q.1)→
    (∀ i,i≠0→v i≤((if i=3∨i=10 then (1:ℚ)/2 else 1):ℝ))→
  let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 19) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 19);let d (k:Fin 19):MvPolynomial (Fin 19) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 19) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 8|8=>1+d 5|9=>1+d 7+d 11|10=>1+d 9+d 14|11=>1+d 12+d 15|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,8),(1,5),(1,6),(2,3),(2,4),(2,11),(3,9),(4,7),(4,10)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,8=>-(I*(d 6*e 1))|6,9=>d 7*e 2|7,8=>x*e 3|7,10=>-(d 10*e 4)|9,11=>-(I*(d 13*e 5))|10,11=>-(I*(d 16*e 6))|_,_=>0
  let g:=(P 0).det-(P φ).det
  let k (e:Fin 19→₀ℕ)(i:Fin 19):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=8∨i=9 then min (e 8) (e 9) else 0
  let F (w:Fin 19→ℝ):ℝ:=∑ e∈g.support,(g.coeff e).re*((∏ i,w i^(e i-k e i))*(w 17+(w 3)^2)^(min (e 1) (e 2))*(w 18+(w 10)^2)^(min (e 8) (e 9)))
  0≤F (fun i=>if i=17∨i=18 then 0 else v i)

def H3 : Prop :=
  ∀ (v:Fin 19→ℝ)(φ:Fin 7→ℝ),(∀ i,0≤v i)→
    (∀ q∈([(1,3),(2,3),(4,6),(5,6),(8,10),(9,10),(11,13),(12,13),(14,16),(15,16)]:List (Fin 19×Fin 19)),(v q.2)^2≤v q.1)→
    (∀ i,i≠0→v i≤((if i=3∨i=10 then (1:ℚ)/2 else 1):ℝ))→
  let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 19) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 19);let d (k:Fin 19):MvPolynomial (Fin 19) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 19) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 8|8=>1+d 5|9=>1+d 7+d 11|10=>1+d 9+d 14|11=>1+d 12+d 15|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,8),(1,5),(1,6),(2,3),(2,4),(2,11),(3,9),(4,7),(4,10)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,8=>-(I*(d 6*e 1))|6,9=>d 7*e 2|7,8=>x*e 3|7,10=>-(d 10*e 4)|9,11=>-(I*(d 13*e 5))|10,11=>-(I*(d 16*e 6))|_,_=>0
  let g:=(P 0).det-(P φ).det
  let k (e:Fin 19→₀ℕ)(i:Fin 19):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=8∨i=9 then min (e 8) (e 9) else 0
  let F (w:Fin 19→ℝ):ℝ:=∑ e∈g.support,(g.coeff e).re*((∏ i,w i^(e i-k e i))*(w 17+(w 3)^2)^(min (e 1) (e 2))*(w 18+(w 10)^2)^(min (e 8) (e 9)))
  F (fun i=>if i=17∨i=18 then 0 else v i)≤F (fun i=>if i=18 then 0 else v i)

def H4 : Prop :=
  ∀ (v:Fin 19→ℝ)(φ:Fin 7→ℝ),(∀ i,0≤v i)→
    (∀ q∈([(1,3),(2,3),(4,6),(5,6),(8,10),(9,10),(11,13),(12,13),(14,16),(15,16)]:List (Fin 19×Fin 19)),(v q.2)^2≤v q.1)→
    (∀ i,i≠0→v i≤((if i=3∨i=10 then (1:ℚ)/2 else 1):ℝ))→
  let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 19) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 19);let d (k:Fin 19):MvPolynomial (Fin 19) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 19) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 8|8=>1+d 5|9=>1+d 7+d 11|10=>1+d 9+d 14|11=>1+d 12+d 15|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,8),(1,5),(1,6),(2,3),(2,4),(2,11),(3,9),(4,7),(4,10)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,8=>-(I*(d 6*e 1))|6,9=>d 7*e 2|7,8=>x*e 3|7,10=>-(d 10*e 4)|9,11=>-(I*(d 13*e 5))|10,11=>-(I*(d 16*e 6))|_,_=>0
  let g:=(P 0).det-(P φ).det
  let k (e:Fin 19→₀ℕ)(i:Fin 19):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=8∨i=9 then min (e 8) (e 9) else 0
  let F (w:Fin 19→ℝ):ℝ:=∑ e∈g.support,(g.coeff e).re*((∏ i,w i^(e i-k e i))*(w 17+(w 3)^2)^(min (e 1) (e 2))*(w 18+(w 10)^2)^(min (e 8) (e 9)))
  F (fun i=>if i=18 then 0 else v i)≤F v

theorem main : H1 → H2 → H3 → H4 → Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2.H1 := by
  intro hnrm hbase hfirst hsecond v φ hn hl hc h0 h1
  let P (θ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 19) ℂ):=fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 19);let d (k:Fin 19):MvPolynomial (Fin 19) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 19) ℂ:=C (Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 8|8=>1+d 5|9=>1+d 7+d 11|10=>1+d 9+d 14|11=>1+d 12+d 15|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,8),(1,5),(1,6),(2,3),(2,4),(2,11),(3,9),(4,7),(4,10)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,8=>-(I*(d 6*e 1))|6,9=>d 7*e 2|7,8=>x*e 3|7,10=>-(d 10*e 4)|9,11=>-(I*(d 13*e 5))|10,11=>-(I*(d 16*e 6))|_,_=>0
  let g:=(P 0).det-(P φ).det
  have E := hnrm g v h0 h1
  have A := hbase v φ hn hl (by
    intro i hi
    by_cases h : i=3∨i=10 <;> simpa [h] using hc i hi)
  have B := hfirst v φ hn hl (by
    intro i hi
    by_cases h : i=3∨i=10 <;> simpa [h] using hc i hi)
  have C := hsecond v φ hn hl (by
    intro i hi
    by_cases h : i=3∨i=10 <;> simpa [h] using hc i hi)
  have G := (A.trans B).trans C
  have Q : 0≤(MvPolynomial.eval (fun i=>(v i:ℂ)) g).re := by
    rw [E]
    exact G
  have L := literal_gap_eval v φ
  have L' : (MvPolynomial.eval (fun i=>(v i:ℂ)) g).re=_ := L
  rw [L'] at Q
  exact sub_nonneg.mp Q
end Astra2.ExtendedClosedFivePathACompactNormalizedFourPartSplitV4
end

section
namespace Astra2.FivePathAOriginalNormalizedPolynomialV1
open MvPolynomial
open scoped BigOperators
def take (e:Fin 19→₀ ℕ)(i:Fin 19):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=8∨i=9 then min (e 8) (e 9) else 0
noncomputable def normWeight (v:Fin 19→ℝ)(e:Fin 19→₀ ℕ):ℝ:=((∏ i,v i^(e i-take e i))*(v 17+(v 3)^2)^(min (e 1) (e 2))*(v 18+(v 10)^2)^(min (e 8) (e 9)))
lemma take_le (e : Fin 19→₀ ℕ)(i:Fin 19):take e i≤e i := by
  fin_cases i <;> simp [take,min_le_left,min_le_right]
lemma normWeight_eq (v:Fin 19→ℝ)(e:Fin 19→₀ ℕ)
    (h0:v 1*v 2=v 17+(v 3)^2) (h1:v 8*v 9=v 18+(v 10)^2) : (∏ i,v i^(e i))=normWeight v e := by
  have P : (∏ i,v i^(e i))=(∏ i,v i^(e i-take e i))*(∏ i,v i^(take e i)) := by
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [←pow_add,Nat.sub_add_cancel (take_le e i)]
  have Q : (∏ i,v i^(take e i))=(v 1*v 2)^(min (e 1) (e 2))*(v 8*v 9)^(min (e 8) (e 9)) := by
    simp [Fin.prod_univ_succ,take,mul_pow,mul_assoc]
  rw [P,Q,h0,h1,normWeight]
  ring
theorem normalized_eval_eq (p:MvPolynomial (Fin 19) ℂ)(v:Fin 19→ℝ)
    (h0:v 1*v 2=v 17+(v 3)^2) (h1:v 8*v 9=v 18+(v 10)^2) :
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
end Astra2.FivePathAOriginalNormalizedPolynomialV1
end

section
namespace Astra2.FivePathAOriginalNormalizedPolynomialV1
open scoped BigOperators
lemma prod_single_power (v:Fin 19→ℝ) (j:Fin 19) :
    (∏ i, v i^(Finsupp.single j (1:ℕ) i))=v j := by
  rw [←Finsupp.prod_fintype (Finsupp.single j (1:ℕ)) (fun i n=>v i^n) (fun _=>pow_zero _)]
  simp

lemma take_add_free (e:Fin 19→₀ ℕ) (j i:Fin 19)
    (h1:j≠1) (h2:j≠2) (h5:j≠8) (h6:j≠9) :
    take (e+Finsupp.single j 1) i=take e i := by
  simp [take,Finsupp.add_apply,Finsupp.single_apply,h1,h2,h5,h6,
    Ne.symm h1,Ne.symm h2,Ne.symm h5,Ne.symm h6]

theorem normWeight_mul_free (v:Fin 19→ℝ) (e:Fin 19→₀ ℕ) (j:Fin 19)
    (h1:j≠1) (h2:j≠2) (h5:j≠8) (h6:j≠9) :
    normWeight v (e+Finsupp.single j 1)=normWeight v e*v j := by
  let f : Fin 19→₀ℕ := e+Finsupp.single j 1
  have A (i:Fin 19) : f i-take f i=
      e i-take e i+Finsupp.single j 1 i := by
    dsimp only [f]
    rw [Finsupp.add_apply,take_add_free e j i h1 h2 h5 h6]
    have h := take_le e i
    omega
  have P : (∏ i,v i^(f i-take f i))=
      (∏ i,v i^(e i-take e i))*v j := by
    simp_rw [A,pow_add]
    rw [Finset.prod_mul_distrib,prod_single_power]
  change normWeight v f=_
  unfold normWeight
  rw [P]
  simp only [f,Finsupp.add_apply,Finsupp.single_apply,h1,h2,h5,h6,
    Ne.symm h1,Ne.symm h2,Ne.symm h5,Ne.symm h6,if_false,add_zero]
  ring

/-- Adding the actual pair of physical PSD variables multiplies the normalized
weight by its substituted polynomial, with no PSD equality assumption. -/
theorem normWeight_mul_pair_1_2 (v:Fin 19→ℝ) (e:Fin 19→₀ ℕ) :
    normWeight v (e+Finsupp.single 1 1+Finsupp.single 2 1)=
      normWeight v e*(v 17+(v 3)^2) := by
  let f := e+Finsupp.single 1 (1:ℕ)+Finsupp.single 2 (1:ℕ)
  have A (i:Fin 19) : f i-take f i=e i-take e i := by
    fin_cases i <;> simp [f,take,Finsupp.add_apply,Finsupp.single_apply] <;> omega
  have P : (∏ i,v i^(f i-take f i))=∏ i,v i^(e i-take e i) := by
    simp_rw [A]
  change normWeight v f=_
  unfold normWeight
  rw [P]
  have M : min (f 1) (f 2)=min (e 1) (e 2)+1 := by
    simp [f,Finsupp.add_apply,Finsupp.single_apply] <;> omega
  rw [M,pow_succ]
  have M5 : min (f 8) (f 9)=min (e 8) (e 9) := by
    simp [f,Finsupp.add_apply,Finsupp.single_apply]
  rw [M5]
  ring

/-- Adding the actual pair of physical PSD variables multiplies the normalized
weight by its substituted polynomial, with no PSD equality assumption. -/
theorem normWeight_mul_pair_8_9 (v:Fin 19→ℝ) (e:Fin 19→₀ ℕ) :
    normWeight v (e+Finsupp.single 8 1+Finsupp.single 9 1)=
      normWeight v e*(v 18+(v 10)^2) := by
  let f := e+Finsupp.single 8 (1:ℕ)+Finsupp.single 9 (1:ℕ)
  have A (i:Fin 19) : f i-take f i=e i-take e i := by
    fin_cases i <;> simp [f,take,Finsupp.add_apply,Finsupp.single_apply] <;> omega
  have P : (∏ i,v i^(f i-take f i))=∏ i,v i^(e i-take e i) := by
    simp_rw [A]
  change normWeight v f=_
  unfold normWeight
  rw [P]
  have M : min (f 8) (f 9)=min (e 8) (e 9)+1 := by
    simp [f,Finsupp.add_apply,Finsupp.single_apply] <;> omega
  rw [M,pow_succ]
  have M1 : min (f 1) (f 2)=min (e 1) (e 2) := by
    simp [f,Finsupp.add_apply,Finsupp.single_apply]
  rw [M1]
  ring

end Astra2.FivePathAOriginalNormalizedPolynomialV1
end

section
namespace Astra2.FivePathAOriginalNormalizedPolynomialV1
open MvPolynomial
open scoped BigOperators
noncomputable def normLinear (v:Fin 19→ℝ) : MvPolynomial (Fin 19) ℝ →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ (normWeight v)).comp (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

lemma normLinear_apply (v:Fin 19→ℝ) (P:MvPolynomial (Fin 19) ℝ) :
    normLinear v P=∑ e∈P.support,P.coeff e*normWeight v e := by
  change Finsupp.linearCombination ℝ (normWeight v) (AddMonoidAlgebra.coeff P)=_
  rw [Finsupp.linearCombination_apply]
  rfl
lemma normLinear_monomial (v:Fin 19→ℝ) (e:Fin 19→₀ℕ) (c:ℝ) :
    normLinear v (monomial e c)=c*normWeight v e := by
  change Finsupp.linearCombination ℝ (normWeight v) (Finsupp.single e c)=_
  rw [Finsupp.linearCombination_single]
  rfl

lemma normLinear_mul_monomial (v:Fin 19→ℝ) (P:MvPolynomial (Fin 19) ℝ)
    (e:Fin 19→₀ℕ) (c a:ℝ) (h:∀ k,normWeight v (k+e)=normWeight v k*a) :
    normLinear v (P*monomial e c)=normLinear v P*c*a := by
  conv_lhs=>rw [P.as_sum]
  simp only [Finset.sum_mul,map_sum,monomial_mul,normLinear_monomial]
  rw [normLinear_apply,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [h]
  ring

theorem normLinear_mul_free (v:Fin 19→ℝ) (P:MvPolynomial (Fin 19) ℝ) (j:Fin 19)
    (h1:j≠1) (h2:j≠2) (h5:j≠8) (h6:j≠9) :
    normLinear v (P*X j)=normLinear v P*v j := by
  unfold X
  have E := normLinear_mul_monomial v P (Finsupp.single j 1) 1 (v j)
    (fun k=>normWeight_mul_free v k j h1 h2 h5 h6)
  simpa only [mul_one] using E

lemma normLinear_mul_pair_1_2 (v:Fin 19→ℝ) (P:MvPolynomial (Fin 19) ℝ):
    normLinear v (P*X 1*X 2)=normLinear v P*(v 17+(v 3)^2) := by
  rw [mul_assoc]
  unfold X
  rw [monomial_mul,mul_one]
  have E := normLinear_mul_monomial v P (Finsupp.single 1 1+Finsupp.single 2 1) 1 (v 17+(v 3)^2)
    (fun k=>by simpa only [add_assoc] using normWeight_mul_pair_1_2 v k)
  simpa only [mul_one] using E

lemma normLinear_mul_pair_8_9 (v:Fin 19→ℝ) (P:MvPolynomial (Fin 19) ℝ):
    normLinear v (P*X 8*X 9)=normLinear v P*(v 18+(v 10)^2) := by
  rw [mul_assoc]
  unfold X
  rw [monomial_mul,mul_one]
  have E := normLinear_mul_monomial v P (Finsupp.single 8 1+Finsupp.single 9 1) 1 (v 18+(v 10)^2)
    (fun k=>by simpa only [add_assoc] using normWeight_mul_pair_8_9 v k)
  simpa only [mul_one] using E

/-- Original two-sector substitution, preserving the normalized linear
functional despite not preserving ordinary evaluation on arbitrary magnitudes. -/
noncomputable def psdSub (i:Fin 19):MvPolynomial (Fin 19) ℝ :=
  if i=17 then X 1*X 2-X 3^2 else if i=18 then X 8*X 9-X 10^2 else X i
noncomputable def psdSpecialize : MvPolynomial (Fin 19) ℝ →+* MvPolynomial (Fin 19) ℝ :=
  MvPolynomial.eval₂Hom C psdSub

lemma normLinear_mul_sub (v:Fin 19→ℝ) (P:MvPolynomial (Fin 19) ℝ) (i:Fin 19) :
    normLinear v (P*psdSub i)=normLinear v (P*X i) := by
  by_cases h15:i=17
  · subst i
    unfold psdSub
    rw [if_pos rfl,mul_sub,map_sub,pow_two,←mul_assoc,←mul_assoc]
    rw [normLinear_mul_pair_1_2,
      normLinear_mul_free v (P*X 3) 3 (by decide) (by decide) (by decide) (by decide),
      normLinear_mul_free v P 3 (by decide) (by decide) (by decide) (by decide),
      normLinear_mul_free v P 17 (by decide) (by decide) (by decide) (by decide)]
    ring
  by_cases h16:i=18
  · subst i
    unfold psdSub
    rw [if_neg h15,if_pos rfl,mul_sub,map_sub,pow_two,←mul_assoc,←mul_assoc]
    rw [normLinear_mul_pair_8_9,
      normLinear_mul_free v (P*X 10) 10 (by decide) (by decide) (by decide) (by decide),
      normLinear_mul_free v P 10 (by decide) (by decide) (by decide) (by decide),
      normLinear_mul_free v P 18 (by decide) (by decide) (by decide) (by decide)]
    ring
  simp [psdSub,h15,h16]

lemma normLinear_pow_sub (v:Fin 19→ℝ) (P:MvPolynomial (Fin 19) ℝ) (i:Fin 19) (n:ℕ) :
    normLinear v (P*(psdSub i)^n)=normLinear v (P*(X i)^n) := by
  induction n generalizing P with
  | zero=>simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    calc
      _=normLinear v ((P*psdSub i)*(psdSub i)^n) := by congr 1;ac_rfl
      _=normLinear v ((P*psdSub i)*(X i)^n) := ih _
      _=normLinear v ((P*(X i)^n)*psdSub i) := by congr 1;ac_rfl
      _=normLinear v ((P*(X i)^n)*X i) := normLinear_mul_sub v _ i
      _=_ := by rw [mul_assoc]

lemma normLinear_prod_sub (v:Fin 19→ℝ) (S:Finset (Fin 19)) (e:Fin 19→ℕ)
    (P:MvPolynomial (Fin 19) ℝ) :
    normLinear v (P*∏ i∈S,(psdSub i)^e i)=normLinear v (P*∏ i∈S,(X i)^e i) := by
  classical
  induction S using Finset.induction_on generalizing P with
  | empty=>simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    calc
      _=normLinear v ((P*(psdSub i)^e i)*∏ j∈S,(psdSub j)^e j) := by congr 1;ac_rfl
      _=normLinear v ((P*(psdSub i)^e i)*∏ j∈S,(X j)^e j) := ih _
      _=normLinear v ((P*∏ j∈S,(X j)^e j)*(psdSub i)^e i) := by congr 1;ac_rfl
      _=normLinear v ((P*∏ j∈S,(X j)^e j)*(X i)^e i) := normLinear_pow_sub v _ i (e i)
      _=_ := by congr 1;ac_rfl

theorem normLinear_psdSpecialize (v:Fin 19→ℝ) (P:MvPolynomial (Fin 19) ℝ) :
    normLinear v (psdSpecialize P)=normLinear v P := by
  conv_lhs=>rw [P.as_sum]
  conv_rhs=>rw [P.as_sum]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro e he
  change normLinear v (MvPolynomial.eval₂ C psdSub (monomial e (P.coeff e)))=_
  rw [MvPolynomial.eval₂_monomial,monomial_eq]
  rw [Finsupp.prod_fintype e (fun i n=>(psdSub i)^n) (fun _=>pow_zero _),
      Finsupp.prod_fintype e (fun i n=>(X i: MvPolynomial (Fin 19) ℝ)^n) (fun _=>pow_zero _)]
  exact normLinear_prod_sub v Finset.univ e (C (P.coeff e))
end Astra2.FivePathAOriginalNormalizedPolynomialV1
end

section
namespace Astra2.BenzenoidScalarCertificate
open scoped BigOperators

/-- Monomials represented by genuine finite exponent vectors, avoiding
the repeated long factor lists of earlier finite four-core certificates. -/
noncomputable def expMono {n : ℕ} (v : Fin n→ℝ) (k : Fin n→ℕ) : ℝ :=
  ∏ i, v i^(k i)

def expSingle {n : ℕ} (i : Fin n) (d : ℕ) : Fin n→ℕ := fun j=>if j=i then d else 0

lemma expMono_nonneg {n : ℕ} (v : Fin n→ℝ) (k : Fin n→ℕ)
    (h : ∀ i,0≤v i) : 0≤expMono v k :=
  Finset.prod_nonneg (fun i _=>pow_nonneg (h i) _)

lemma expMono_add {n : ℕ} (v : Fin n→ℝ) (k l : Fin n→ℕ) :
    expMono v (fun i=>k i+l i)=expMono v k*expMono v l := by
  simp [expMono,pow_add,Finset.prod_mul_distrib]

lemma expMono_single {n : ℕ} (v : Fin n→ℝ) (i : Fin n) (d : ℕ) :
    expMono v (expSingle i d)=v i^d := by
  classical
  unfold expMono expSingle
  rw [Finset.prod_eq_single i]
  · simp
  · intro j hj hji; simp [hji]
  · simp

/-- Replace only the excess donor power at a diagonal by twice its
power at the phase modulus, using the true local m²≤a inequality. -/
def expLowerStep {n : ℕ} (k l : Fin n→ℕ) (a m : Fin n) : Fin n→ℕ :=
  let d := l a-k a
  fun i=>l i-expSingle a d i+expSingle m (2*d) i

lemma expLowerStep_bound {n : ℕ} (v : Fin n→ℝ) (k l : Fin n→ℕ) (a m : Fin n)
    (hn : ∀ i,0≤v i) (h : (v m)^2≤v a) :
    expMono v (expLowerStep k l a m)≤expMono v l := by
  let d := l a-k a
  let base : Fin n→ℕ := fun i=>l i-expSingle a d i
  have he : l=(fun i=>base i+expSingle a d i) := by
    funext i
    by_cases hi : i=a
    · subst i
      simp [base,expSingle,d]
    · simp [base,expSingle,hi]
  change expMono v (fun i=>base i+expSingle m (2*d) i)≤_
  calc
    _ = expMono v base*(v m)^(2*d) := by rw [expMono_add,expMono_single]
    _ = expMono v base*((v m)^2)^d := by rw [pow_mul]
    _ ≤ expMono v base*(v a)^d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h _) (expMono_nonneg v _ hn)
    _ = expMono v l := by rw [he,expMono_add,expMono_single]

def expLowerAll {n : ℕ} (k : Fin n→ℕ) : List (Fin n×Fin n)→(Fin n→ℕ)→Fin n→ℕ
  | [],l=>l
  | p::ps,l=>expLowerAll k ps (expLowerStep k l p.1 p.2)

lemma expLowerAll_bound {n : ℕ} (v : Fin n→ℝ) (k l : Fin n→ℕ)
    (R : List (Fin n×Fin n)) (hn : ∀ i,0≤v i)
    (h : ∀ p∈R,(v p.2)^2≤v p.1) :
    expMono v (expLowerAll k R l)≤expMono v l := by
  induction R generalizing l with
  | nil => exact le_rfl
  | cons p ps ih =>
    exact (ih (expLowerStep k l p.1 p.2) (fun q hq=>h q (List.mem_cons_of_mem _ hq))).trans
      (expLowerStep_bound v k l p.1 p.2 hn (h p (by simp)))

/-- Universal exact normalized exponent-ratio certificate. The finite
arithmetic checks are dominance of transformed donor exponents and the
rational product of the unused unit/half factors. No division by a
possibly zero physical variable occurs. -/
theorem expRatio_bound {n : ℕ} (v : Fin n→ℝ) (k l : Fin n→ℕ)
    (R : List (Fin n×Fin n)) (cap : Fin n→ℚ)
    (hn : ∀ i,0≤v i) (hR : ∀ p∈R,(v p.2)^2≤v p.1)
    (hdom : ∀ i,expLowerAll k R l i≤k i)
    (hcap : ∀ i,k i-expLowerAll k R l i≠0→v i≤(cap i:ℝ)) :
    expMono v k≤((∏ i,cap i^(k i-expLowerAll k R l i):ℚ):ℝ)*expMono v l := by
  let m := expLowerAll k R l
  let extra : Fin n→ℕ := fun i=>k i-m i
  have hm : expMono v m≤expMono v l := expLowerAll_bound v k l R hn hR
  have he : k=(fun i=>m i+extra i) := by
    funext i
    change k i=m i+(k i-m i)
    exact (Nat.add_sub_of_le (hdom i)).symm
  have hx : expMono v extra≤((∏ i,cap i^(extra i):ℚ):ℝ) := by
    unfold expMono
    push_cast
    apply Finset.prod_le_prod
    · intro i hi; exact pow_nonneg (hn i) _
    · intro i hi
      by_cases h0 : extra i=0
      · simp [h0]
      · exact pow_le_pow_left₀ (hn i) (hcap i h0) _
  change expMono v k≤((∏ i,cap i^(extra i):ℚ):ℝ)*expMono v l
  calc
    _ = expMono v m*expMono v extra := by rw [he,expMono_add]
    _ ≤ expMono v m*((∏ i,cap i^(extra i):ℚ):ℝ) :=
      mul_le_mul_of_nonneg_left hx (expMono_nonneg v m hn)
    _ ≤ expMono v l*((∏ i,cap i^(extra i):ℚ):ℝ) :=
      mul_le_mul_of_nonneg_right hm ((expMono_nonneg v extra hn).trans hx)
    _ = _ := mul_comm _ _

end Astra2.BenzenoidScalarCertificate
end

section
/-! Sparse determinant engine adapted to five phase coordinates from @yhay81,
actual public blob fd23e019309a3c76add4d9cdb9d6c917a3dc7569. -/
namespace Astra2.BenzenoidFive
open scoped BigOperators Matrix ComplexConjugate

-- ===== Part 3: Sparse determinant & cosine-polynomial engine =====

abbrev Exp5 := ℤ × ℤ × ℤ × ℤ × ℤ
abbrev LPoly := List (ℤ × Exp5)
abbrev UPoly := List (ℕ × LPoly)

inductive Entry
  | zero
  | diag (d : ℤ)
  | off (e : Exp5)
  deriving DecidableEq

def dotVec (v : Exp5) (φ : Fin 5 → ℝ) : ℝ :=
  (v.1 : ℝ) * φ 0 + (v.2.1 : ℝ) * φ 1 + (v.2.2.1 : ℝ) * φ 2 + (v.2.2.2.1 : ℝ) * φ 3 + (v.2.2.2.2 : ℝ) * φ 4

def addVec (a b : Exp5) : Exp5 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2 + b.2.2.2.2)

def negVec (a : Exp5) : Exp5 :=
  (-a.1, -a.2.1, -a.2.2.1, -a.2.2.2.1, -a.2.2.2.2)

def ltVec (a b : Exp5) : Bool :=
  if a.1 != b.1 then a.1 < b.1
  else if a.2.1 != b.2.1 then a.2.1 < b.2.1
  else if a.2.2.1 != b.2.2.1 then a.2.2.1 < b.2.2.1
  else if a.2.2.2.1 != b.2.2.2.1 then a.2.2.2.1 < b.2.2.2.1
  else a.2.2.2.2 < b.2.2.2.2

def insertLP (c : ℤ) (v : Exp5) : LPoly → LPoly
  | [] => if c == 0 then [] else [(c, v)]
  | (c', v') :: rest =>
    if v == v' then
      let s := c + c'
      if s == 0 then rest else (s, v') :: rest
    else if ltVec v v' then
      if c == 0 then (c', v') :: rest else (c, v) :: (c', v') :: rest
    else
      (c', v') :: insertLP c v rest

def addLP (p q : LPoly) : LPoly :=
  p.foldl (fun acc x => insertLP x.1 x.2 acc) q

def insertUP (k : ℕ) (lp : LPoly) : UPoly → UPoly
  | [] => if lp.isEmpty then [] else [(k, lp)]
  | (k', lp') :: rest =>
    if k == k' then
      let s := addLP lp lp'
      if s.isEmpty then rest else (k', s) :: rest
    else if k < k' then
      if lp.isEmpty then (k', lp') :: rest else (k, lp) :: (k', lp') :: rest
    else
      (k', lp') :: insertUP k lp rest

def addUP (p q : UPoly) : UPoly :=
  p.foldl (fun acc x => insertUP x.1 x.2 acc) q

def negUP (p : UPoly) : UPoly :=
  p.map fun (k, lp) => (k, lp.map fun (c, v) => (-c, v))

def shiftScaleUP (sh : ℕ) (sc : ℤ) (e : Exp5) (p : UPoly) : UPoly :=
  if sc == 0 then [] else
  p.map fun (k, lp) => (k + sh, lp.map fun (c, v) => (c * sc, addVec v e))

noncomputable def evalLP (φ : Fin 5 → ℝ) : LPoly → ℂ
  | [] => 0
  | (c, v) :: rest => (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℝ)) + evalLP φ rest

noncomputable def evalUP (φ : Fin 5 → ℝ) (u : ℂ) : UPoly → ℂ
  | [] => 0
  | (k, lp) :: rest => u ^ k * evalLP φ lp + evalUP φ u rest

noncomputable def evalEntryOff (φ : Fin 5 → ℝ) : Entry → ℂ
  | Entry.zero => 0
  | Entry.diag d => (d : ℂ)
  | Entry.off e => Complex.exp (Complex.I * (dotVec e φ : ℝ))

noncomputable def evalEntry (φ : Fin 5 → ℝ) (u : ℂ) (e : Entry) : ℂ :=
  match e with
  | Entry.zero => 0
  | Entry.diag d => 1 + u * (d : ℂ)
  | Entry.off v => u * Complex.exp (Complex.I * (dotVec v φ : ℝ))

lemma dotVec_add (a b : Exp5) (φ : Fin 5 → ℝ) :
    dotVec (addVec a b) φ = dotVec a φ + dotVec b φ := by
  simp only [dotVec, addVec]; push_cast; ring

lemma dotVec_neg (a : Exp5) (φ : Fin 5 → ℝ) :
    dotVec (negVec a) φ = -dotVec a φ := by
  simp only [dotVec, negVec]; push_cast; ring

lemma dotVec_zero (φ : Fin 5 → ℝ) : dotVec (0, 0, 0, 0, 0) φ = 0 := by
  simp [dotVec]

lemma evalLP_insertLP (φ : Fin 5 → ℝ) (c : ℤ) (v : Exp5) (p : LPoly) :
    evalLP φ (insertLP c v p) = (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℝ)) + evalLP φ p := by
  induction p with
  | nil =>
    unfold insertLP
    by_cases hc : c = 0
    · simp [hc, evalLP]
    · simp [hc, evalLP]
  | cons hd tl ih =>
    rcases hd with ⟨c', v'⟩
    unfold insertLP
    by_cases hv : v = v'
    · subst hv
      by_cases hs : c + c' = 0
      · simp [hs, evalLP]
        have : (c : ℂ) + (c' : ℂ) = 0 := by exact_mod_cast hs
        linear_combination -this * Complex.exp (Complex.I * (dotVec v φ : ℝ))
      · simp [hs, evalLP]; push_cast; ring
    · by_cases hlt : ltVec v v' = true
      · by_cases hc : c = 0
        · simp [hv, hlt, hc, evalLP]
        · simp [hv, hlt, hc, evalLP]
      · simp [hv, hlt, evalLP, ih]; ring

lemma evalLP_addLP (φ : Fin 5 → ℝ) (p q : LPoly) :
    evalLP φ (addLP p q) = evalLP φ p + evalLP φ q := by
  unfold addLP
  induction p generalizing q with
  | nil => simp [evalLP]
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, evalLP_insertLP, evalLP]
    ring

lemma evalUP_insertUP (φ : Fin 5 → ℝ) (u : ℂ) (k : ℕ) (lp : LPoly) (p : UPoly) :
    evalUP φ u (insertUP k lp p) = u ^ k * evalLP φ lp + evalUP φ u p := by
  induction p with
  | nil =>
    unfold insertUP
    cases lp with
    | nil => simp [evalUP, evalLP]
    | cons hd tl => simp [evalUP]
  | cons hd tl ih =>
    rcases hd with ⟨k', lp'⟩
    unfold insertUP
    by_cases hk : k = k'
    · subst hk
      cases hs : addLP lp lp' with
      | nil =>
        have h0 : evalLP φ lp + evalLP φ lp' = 0 := by
          rw [← evalLP_addLP, hs]; rfl
        simp [hs, evalUP]
        linear_combination -u ^ k * h0
      | cons hd' tl' =>
        have h0 : evalLP φ (hd' :: tl') = evalLP φ lp + evalLP φ lp' := by
          rw [← hs, evalLP_addLP]
        simp [hs, evalUP, h0]; ring
    · by_cases hlt : k < k'
      · cases lp with
        | nil => simp [hk, hlt, evalUP, evalLP]
        | cons hd' tl' => simp [hk, hlt, evalUP]
      · simp [hk, hlt, evalUP, ih]; ring

lemma evalUP_addUP (φ : Fin 5 → ℝ) (u : ℂ) (p q : UPoly) :
    evalUP φ u (addUP p q) = evalUP φ u p + evalUP φ u q := by
  unfold addUP
  induction p generalizing q with
  | nil => simp [evalUP]
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, evalUP_insertUP, evalUP]
    ring

lemma evalLP_neg (φ : Fin 5 → ℝ) (p : LPoly) :
    evalLP φ (p.map fun (c, v) => (-c, v)) = -evalLP φ p := by
  induction p with
  | nil => simp [evalLP]
  | cons hd tl ih => rcases hd with ⟨c, v⟩; simp [evalLP, ih]; ring

lemma evalUP_negUP (φ : Fin 5 → ℝ) (u : ℂ) (p : UPoly) :
    evalUP φ u (negUP p) = -evalUP φ u p := by
  unfold negUP
  induction p with
  | nil => simp [evalUP]
  | cons hd tl ih => rcases hd with ⟨k, lp⟩; simp [evalUP, evalLP_neg, ih]; ring

lemma evalLP_shiftScale (φ : Fin 5 → ℝ) (sc : ℤ) (e : Exp5) (p : LPoly) :
    evalLP φ (p.map fun (c, v) => (c * sc, addVec v e)) =
    (sc : ℂ) * Complex.exp (Complex.I * (dotVec e φ : ℝ)) * evalLP φ p := by
  induction p with
  | nil => simp [evalLP]
  | cons hd tl ih =>
    rcases hd with ⟨c, v⟩
    simp only [List.map_cons, evalLP, ih, dotVec_add, Complex.ofReal_add, mul_add, Complex.exp_add]
    push_cast; ring

lemma evalUP_shiftScaleUP (φ : Fin 5 → ℝ) (u : ℂ) (sh : ℕ) (sc : ℤ) (e : Exp5) (p : UPoly) :
    evalUP φ u (shiftScaleUP sh sc e p) =
    u ^ sh * ((sc : ℂ) * Complex.exp (Complex.I * (dotVec e φ : ℝ))) * evalUP φ u p := by
  unfold shiftScaleUP
  by_cases hsc : sc = 0
  · simp [hsc, evalUP]
  · simp only [beq_iff_eq, hsc, ↓reduceIte]
    induction p with
    | nil => simp [evalUP]
    | cons hd tl ih =>
      rcases hd with ⟨k, lp⟩
      simp only [List.map_cons, evalUP, evalLP_shiftScale, ih, pow_add]
      ring

def mulEntry (e : Entry) (p : UPoly) : UPoly :=
  match e with
  | Entry.zero => []
  | Entry.diag d => addUP p (shiftScaleUP 1 d (0, 0, 0, 0, 0) p)
  | Entry.off v => shiftScaleUP 1 1 v p

lemma evalUP_mulEntry (φ : Fin 5 → ℝ) (u : ℂ) (e : Entry) (p : UPoly) :
    evalUP φ u (mulEntry e p) = evalEntry φ u e * evalUP φ u p := by
  cases e with
  | zero => simp [mulEntry, evalUP, evalEntry]
  | diag d =>
    simp [mulEntry, evalUP_addUP, evalUP_shiftScaleUP, evalEntry, dotVec_zero]
    ring
  | off v =>
    simp [mulEntry, evalUP_shiftScaleUP, evalEntry]


def detAuxGo {m : ℕ} (detRec : List (Fin m) → ℕ → UPoly) (M : Fin m → Fin m → Entry)
    (j : ℕ) (pre : List (Fin m)) : List (Fin m) → UPoly
  | [] => []
  | r :: rest =>
    let tail := detAuxGo detRec M j (pre ++ [r]) rest
    let ent := if hj : j < m then M r ⟨j, hj⟩ else Entry.zero
    match ent with
    | Entry.zero => tail
    | _ =>
      let term := mulEntry ent (detRec (pre ++ rest) (j + 1))
      let signed := if pre.length % 2 == 0 then term else negUP term
      addUP signed tail

def detFuel {m : ℕ} : ℕ → (Fin m → Fin m → Entry) → List (Fin m) → ℕ → UPoly
  | 0, _, _, _ => [(0, [(1, (0, 0, 0, 0, 0))])]
  | k + 1, M, rows, j => detAuxGo (detFuel k M) M j [] rows

lemma detAuxGo_eval {m : ℕ} (detRec : List (Fin m) → ℕ → UPoly) (M : Fin m → Fin m → Entry)
    (φ : Fin 5 → ℝ) (u : ℂ) (j : ℕ) (pre cur : List (Fin m)) :
    evalUP φ u (detAuxGo detRec M j pre cur) =
    ∑ a : Fin cur.length,
      (-1 : ℂ) ^ (pre.length + a.val) *
      (if hj : j < m then evalEntry φ u (M (cur.get a) ⟨j, hj⟩) else 0) *
      evalUP φ u (detRec (pre ++ cur.eraseIdx a.val) (j + 1)) := by
  induction cur generalizing pre with
  | nil => simp [detAuxGo, evalUP]
  | cons r rs ih =>
    simp only [detAuxGo]
    have hsum := Fin.sum_univ_succ (n := rs.length) (fun a : Fin (rs.length + 1) =>
      (-1 : ℂ) ^ (pre.length + a.val) *
      (if hj : j < m then evalEntry φ u (M ((r :: rs).get a) ⟨j, hj⟩) else 0) *
      evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx a.val) (j + 1)))
    change _ = ∑ a : Fin (rs.length + 1), _
    rw [hsum]
    have hih := ih (pre ++ [r])
    have htail :
        (∑ a : Fin rs.length,
          (-1 : ℂ) ^ ((pre ++ [r]).length + a.val) *
          (if hj : j < m then evalEntry φ u (M (rs.get a) ⟨j, hj⟩) else 0) *
          evalUP φ u (detRec ((pre ++ [r]) ++ rs.eraseIdx a.val) (j + 1))) =
        (∑ a : Fin rs.length,
          (-1 : ℂ) ^ (pre.length + a.succ.val) *
          (if hj : j < m then evalEntry φ u (M ((r :: rs).get a.succ) ⟨j, hj⟩) else 0) *
          evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx a.succ.val) (j + 1))) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [List.length_append, List.eraseIdx_cons_succ, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [htail] at hih
    have hhead :
        (-1 : ℂ) ^ (pre.length + (0 : Fin (rs.length + 1)).val) *
        (if hj : j < m then evalEntry φ u (M ((r :: rs).get 0) ⟨j, hj⟩) else 0) *
        evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx (0 : Fin (rs.length + 1)).val) (j + 1)) =
        (if pre.length % 2 == 0 then 1 else -1) *
        (if hj : j < m then evalEntry φ u (M r ⟨j, hj⟩) else 0) *
        evalUP φ u (detRec (pre ++ rs) (j + 1)) := by
      simp only [Fin.val_zero, add_zero, List.get_eq_getElem, List.getElem_cons_zero, List.eraseIdx_zero, List.tail_cons]
      rcases Nat.mod_two_eq_zero_or_one pre.length with h | h
      · simp [h, (Nat.even_iff.mpr h).neg_one_pow]
      · simp [h, (Nat.odd_iff.mpr h).neg_one_pow]
    rw [hhead]
    set ent := if hj : j < m then M r ⟨j, hj⟩ else Entry.zero
    have hent : (if hj : j < m then evalEntry φ u (M r ⟨j, hj⟩) else 0) = evalEntry φ u ent := by
      dsimp only [ent]; split_ifs <;> simp [evalEntry]
    rw [hent]
    cases ent with
    | zero => simp [evalEntry, hih]
    | diag d =>
      simp only [evalUP_addUP, hih]
      by_cases hp : pre.length % 2 == 0
      · simp [hp, evalUP_mulEntry]
      · simp [hp, evalUP_negUP, evalUP_mulEntry]
    | off v =>
      simp only [evalUP_addUP, hih]
      by_cases hp : pre.length % 2 == 0
      · simp [hp, evalUP_mulEntry]
      · simp [hp, evalUP_negUP, evalUP_mulEntry]

lemma detFuel_eval {m : ℕ} (k : ℕ) (M : Fin m → Fin m → Entry) (φ : Fin 5 → ℝ) (u : ℂ) :
    ∀ (rows : List (Fin m)) (j : ℕ) (hlen : rows.length = k) (hj : j + k = m),
      evalUP φ u (detFuel k M rows j) =
      (Matrix.of fun (a b : Fin k) =>
        evalEntry φ u (M (rows.get (a.cast hlen.symm)) ⟨j + b.val, by omega⟩)).det := by
  induction k with
  | zero =>
    intro rows j hlen hj
    have hr : rows = [] := List.eq_nil_of_length_eq_zero hlen
    subst hr
    simp [detFuel, evalUP, evalLP, dotVec_zero, Matrix.det_isEmpty]
  | succ k ih =>
    intro rows j hlen hj
    rw [detFuel, detAuxGo_eval]
    simp only [List.nil_append, List.length_nil, zero_add]
    have hdet := Matrix.det_succ_column_zero (Matrix.of fun (a b : Fin (k + 1)) =>
      evalEntry φ u (M (rows.get (a.cast hlen.symm)) ⟨j + b.val, by omega⟩))
    rw [hdet]
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun a => ?_
    have hlen' : rows.length = k + 1 := hlen
    have ha_lt : a.val < rows.length := a.isLt
    have hsub_len : (rows.eraseIdx a.val).length = k := by
      rw [List.length_eraseIdx_of_lt ha_lt]; omega
    have hih := ih (rows.eraseIdx a.val) (j + 1) hsub_len (by omega)
    rw [hih]
    have hjlt : j < m := by omega
    simp only [hjlt, ↓reduceDIte, finCongr_apply, Fin.val_cast, Matrix.of_apply]
    have hrow : rows.get a = rows.get ((finCongr hlen' a).cast hlen'.symm) := by
      congr 1
    rw [hrow]
    congr 1
    congr 1
    ext r c
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.val_succ, add_assoc, Nat.add_comm 1 c.val]
    have hget : (rows.eraseIdx a.val).get (r.cast hsub_len.symm) =
        rows.get (((finCongr hlen' a).succAbove r).cast hlen'.symm) := by
      simp only [List.get_eq_getElem, Fin.val_cast, finCongr_apply]
      rw [List.getElem_eraseIdx]
      simp only [Fin.succAbove]
      by_cases hlt : r.val < a.val
      · have hlt' : r.castSucc < a.cast hlen' := by simp [Fin.lt_def, hlt]
        simp [hlt, hlt']
      · have hlt' : ¬ r.castSucc < a.cast hlen' := by simp [Fin.lt_def, hlt]
        simp [hlt, hlt']
    rw [hget]; rfl

lemma detFuel_eq_det {m : ℕ} (M : Fin m → Fin m → Entry) (φ : Fin 5 → ℝ) (u : ℂ)
    (A : Matrix (Fin m) (Fin m) ℂ)
    (hdiag : ∀ i : Fin m, ∃ d, M i i = Entry.diag d)
    (hno_diag : ∀ i k : Fin m, ∀ d, M i k = Entry.diag d → i = k)
    (hA : ∀ i k : Fin m, A i k = evalEntryOff φ (M i k)) :
    evalUP φ u (detFuel m M (List.finRange m) 0) =
    ((1 : Matrix (Fin m) (Fin m) ℂ) + u • A).det := by
  have hlen : (List.finRange m).length = m := List.length_finRange
  rw [detFuel_eval m M φ u (List.finRange m) 0 hlen (by omega)]
  congr 1
  ext i k
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    zero_add, List.get_eq_getElem, List.getElem_finRange, Fin.val_cast, Fin.cast_mk, hA i k]
  by_cases hik : i = k
  · subst hik
    have hdi : ∃ d, M i i = Entry.diag d := hdiag i
    obtain ⟨d, hd⟩ := hdi
    simp [hd, evalEntry, evalEntryOff]
  · cases hM : M i k with
    | zero => simp [evalEntry, evalEntryOff, hik]
    | diag d => exact (hik (hno_diag i k d hM)).elim
    | off v => simp [evalEntry, evalEntryOff, hik]

noncomputable def evalLPR (φ : Fin 5 → ℝ) : LPoly → ℝ
  | [] => 0
  | (c, v) :: rest => (c : ℝ) * Real.cos (dotVec v φ) + evalLPR φ rest

noncomputable def evalUPR (φ : Fin 5 → ℝ) (p : UPoly) (x : ℝ) : ℝ :=
  match p with
  | [] => 0
  | (k, lp) :: rest => x ^ k * evalLPR φ lp + evalUPR φ rest x

lemma evalLP_re (φ : Fin 5 → ℝ) (lp : LPoly) :
    (evalLP φ lp).re = evalLPR φ lp := by
  induction lp with
  | nil => simp [evalLP, evalLPR]
  | cons hd tl ih =>
    rcases hd with ⟨c, v⟩
    simp only [evalLP, evalLPR, Complex.add_re, ih]
    have h1 : Complex.exp (Complex.I * (dotVec v φ : ℂ)) =
        Complex.cos (dotVec v φ : ℂ) + Complex.sin (dotVec v φ : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]
    rw [show (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℂ)) =
        ((c : ℝ) : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℂ)) by push_cast; rfl]
    rw [Complex.re_ofReal_mul, h1, Complex.add_re, Complex.mul_I_re]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma evalUP_re (φ : Fin 5 → ℝ) (p : UPoly) (x : ℝ) :
    (evalUP φ (x : ℂ) p).re = evalUPR φ p x := by
  induction p with
  | nil => simp [evalUP, evalUPR]
  | cons hd tl ih =>
    rcases hd with ⟨k, lp⟩
    simp only [evalUP, evalUPR, Complex.add_re, ih]
    rw [show (x : ℂ) ^ k = ((x ^ k : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, evalLP_re]

lemma evalUPR_le_of_rows (φ : Fin 5 → ℝ) (p : UPoly) (x : ℝ) (hx : 0 ≤ x)
    (h : ∀ q ∈ p, evalLPR φ q.2 ≤ evalLPR (fun _ => 0) q.2) :
    evalUPR φ p x ≤ evalUPR (fun _ => 0) p x := by
  induction p with
  | nil => simp [evalUPR]
  | cons hd tl ih =>
    simp only [evalUPR]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (h hd (List.mem_cons_self ..)) (pow_nonneg hx _)
    · exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)


end Astra2.BenzenoidFive
end

section
namespace Astra2.BenzenoidFive

lemma one_sub_cos_add_le_narrow (a b : ℝ) :
    1 - Real.cos (a + b) ≤ 2 * (1 - Real.cos a) + 2 * (1 - Real.cos b) := by
  have h1 : 1 - Real.cos (a + b) = 2 * Real.sin ((a + b) / 2) ^ 2 := by
    have := Real.cos_two_mul ((a + b) / 2)
    have hsq := Real.sin_sq_add_cos_sq ((a + b) / 2)
    rw [show 2 * ((a + b) / 2) = a + b by ring] at this
    linarith
  have h2 : 1 - Real.cos a = 2 * Real.sin (a / 2) ^ 2 := by
    have := Real.cos_two_mul (a / 2)
    have hsq := Real.sin_sq_add_cos_sq (a / 2)
    rw [show 2 * (a / 2) = a by ring] at this
    linarith
  have h3 : 1 - Real.cos b = 2 * Real.sin (b / 2) ^ 2 := by
    have := Real.cos_two_mul (b / 2)
    have hsq := Real.sin_sq_add_cos_sq (b / 2)
    rw [show 2 * (b / 2) = b by ring] at this
    linarith
  rw [h1, h2, h3, show (a + b) / 2 = a / 2 + b / 2 by ring, Real.sin_add]
  nlinarith [sq_nonneg (Real.sin (a / 2) * Real.cos (b / 2) - Real.cos (a / 2) * Real.sin (b / 2)),
    sq_nonneg (Real.sin (a / 2)), sq_nonneg (Real.sin (b / 2)),
    Real.cos_sq_le_one (a / 2), Real.cos_sq_le_one (b / 2)]



def zeroVec : Exp5 := (0,0,0,0,0)

noncomputable def gap (φ : Fin 5 → ℝ) (v : Exp5) : ℝ :=
  1 - Real.cos (dotVec v φ)

lemma gap_nonneg (φ : Fin 5 → ℝ) (v : Exp5) : 0 ≤ gap φ v :=
  sub_nonneg.mpr (Real.cos_le_one _)

lemma gap_zero (φ : Fin 5 → ℝ) : gap φ zeroVec = 0 := by
  simp [gap,zeroVec,dotVec_zero]

lemma gap_neg (φ : Fin 5 → ℝ) (v : Exp5) : gap φ (negVec v) = gap φ v := by
  simp [gap,dotVec_neg,Real.cos_neg]

lemma gap_add (φ : Fin 5 → ℝ) (a b : Exp5) :
    gap φ (addVec a b) ≤ 2*gap φ a + 2*gap φ b := by
  simpa [gap,dotVec_add] using one_sub_cos_add_le_narrow (dotVec a φ) (dotVec b φ)

noncomputable def evalGap (φ : Fin 5 → ℝ) : LPoly → ℝ
  | [] => 0
  | (c,v)::tl => (c:ℝ)*gap φ v + evalGap φ tl

lemma evalGap_insertLP (φ : Fin 5 → ℝ) (c : ℤ) (v : Exp5) (p : LPoly) :
    evalGap φ (insertLP c v p) = (c:ℝ)*gap φ v + evalGap φ p := by
  induction p with
  | nil =>
    unfold insertLP
    by_cases hc : c=0
    · simp [hc,evalGap]
    · simp [hc,evalGap]
  | cons hd tl ih =>
    rcases hd with ⟨c',v'⟩
    unfold insertLP
    by_cases hv : v=v'
    · subst hv
      by_cases hs : c+c'=0
      · simp [hs,evalGap]
        have H : (c:ℝ)+(c':ℝ)=0 := by exact_mod_cast hs
        linear_combination -H * gap φ v
      · simp [hs,evalGap];push_cast;ring
    · by_cases hlt : ltVec v v'=true
      · by_cases hc : c=0
        · simp [hv,hlt,hc,evalGap]
        · simp [hv,hlt,hc,evalGap]
      · simp [hv,hlt,evalGap,ih];ring

def gapCanon (v : Exp5) : Exp5 :=
  if ltVec v zeroVec then negVec v else v

lemma gapCanon_eq (φ : Fin 5 → ℝ) (v : Exp5) :
    gap φ (gapCanon v)=gap φ v := by
  unfold gapCanon
  split_ifs
  · exact gap_neg _ _
  · rfl

def normGapLP : LPoly → LPoly
  | [] => []
  | (c,v)::tl =>
    if v=zeroVec then normGapLP tl else insertLP c (gapCanon v) (normGapLP tl)

lemma evalGap_norm (φ : Fin 5 → ℝ) (p : LPoly) :
    evalGap φ (normGapLP p)=evalGap φ p := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c,v⟩
    by_cases hv : v=zeroVec
    · simp [normGapLP,hv,evalGap,gap_zero,ih]
    · simp [normGapLP,hv,evalGap_insertLP,gapCanon_eq,evalGap,ih]

lemma evalGap_eq (φ : Fin 5 → ℝ) (p : LPoly) :
    evalGap φ p=evalLPR (fun _ => 0) p-evalLPR φ p := by
  induction p with
  | nil => simp [evalGap,evalLPR]
  | cons hd tl ih =>
    rcases hd with ⟨c,v⟩
    simp [evalGap,evalLPR,gap,dotVec,ih]
    ring

abbrev CompList := List (ℕ × Exp5 × Exp5)
abbrev Residual := List (ℕ × Exp5)
abbrev CertRow := CompList × Residual

def compLP : CompList → Residual → LPoly
  | [], R => R.map fun (c,v) => ((c:ℤ),v)
  | (c,a,b)::cs, R =>
    (2*(c:ℤ),a)::(2*(c:ℤ),b)::(-(c:ℤ),addVec a b)::compLP cs R

lemma evalGap_residual (φ : Fin 5 → ℝ) (R : Residual) :
    0 ≤ evalGap φ (R.map fun (c,v) => ((c:ℤ),v)) := by
  induction R with
  | nil => simp [evalGap]
  | cons hd tl ih =>
    rcases hd with ⟨c,v⟩
    simp only [List.map_cons,evalGap,Int.cast_natCast]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (gap_nonneg _ _)) ih

lemma compLP_nonneg (φ : Fin 5 → ℝ) (C : CompList) (R : Residual) :
    0 ≤ evalGap φ (compLP C R) := by
  induction C with
  | nil => exact evalGap_residual φ R
  | cons hd tl ih =>
    rcases hd with ⟨c,a,b⟩
    simp only [compLP,evalGap,Int.cast_mul,Int.cast_ofNat,Int.cast_neg,Int.cast_natCast]
    have H := mul_le_mul_of_nonneg_left (gap_add φ a b) (Nat.cast_nonneg c : (0:ℝ)≤c)
    nlinarith [ih]

lemma evalLPR_le_cert (φ : Fin 5 → ℝ) (p : LPoly) (C : CertRow)
    (h : normGapLP p=normGapLP (compLP C.1 C.2)) :
    evalLPR φ p ≤ evalLPR (fun _=>0) p := by
  have H := congrArg (evalGap φ) h
  rw [evalGap_norm,evalGap_norm] at H
  have G := compLP_nonneg φ C.1 C.2
  rw [← H,evalGap_eq] at G
  linarith

def normUP (p : UPoly) : List LPoly := p.map fun r => normGapLP r.2

def normCert (C : List CertRow) : List LPoly :=
  C.map fun r => normGapLP (compLP r.1 r.2)

lemma evalUPR_le_cert (φ : Fin 5 → ℝ) (p : UPoly) (C : List CertRow) (x : ℝ) (hx : 0≤x)
    (h : normUP p=normCert C) :
    evalUPR φ p x ≤ evalUPR (fun _=>0) p x := by
  induction p generalizing C with
  | nil => simp [evalUPR]
  | cons hd tl ih =>
    cases C with
    | nil => simp [normUP,normCert] at h
    | cons cd ct =>
      have H : normGapLP hd.2::normUP tl = normGapLP (compLP cd.1 cd.2)::normCert ct := h
      obtain ⟨hp, ht⟩ := List.cons.inj H
      simp only [evalUPR]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (evalLPR_le_cert φ hd.2 cd hp) (pow_nonneg hx _))
        (ih ct ht)

end Astra2.BenzenoidFive


namespace Astra2.BenzenoidFive

open Finset
open scoped BigOperators Matrix ComplexConjugate

noncomputable def phaseEntry (φ : Fin 5 → ℝ) (v : Exp5) : ℂ :=
  Complex.exp (Complex.I * (dotVec v φ : ℝ))

lemma phaseEntry_mul_star (φ : Fin 5 → ℝ) (v w : Exp5) :
    phaseEntry φ v * star (phaseEntry φ w) = phaseEntry φ (addVec v (negVec w)) := by
  simp only [phaseEntry,Complex.star_def,← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp [dotVec_add,dotVec_neg]
  ring

def common {m n : ℕ} (adj : Fin m → Fin n → Bool) (i k : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun j => adj i j = true ∧ adj k j = true

noncomputable def codedB {m n : ℕ} (adj : Fin m → Fin n → Bool)
    (vec : Fin m → Fin n → Exp5) (φ : Fin 5 → ℝ) : Matrix (Fin m) (Fin n) ℂ :=
  fun i j => if adj i j=true then phaseEntry φ (vec i j) else 0

lemma BBH_sum {m n : ℕ} (adj : Fin m → Fin n → Bool)
    (vec : Fin m → Fin n → Exp5) (φ : Fin 5 → ℝ) (i k : Fin m) :
    (codedB adj vec φ * (codedB adj vec φ)ᴴ) i k =
      ∑ j ∈ common adj i k, phaseEntry φ (addVec (vec i j) (negVec (vec k j))) := by
  classical
  rw [Matrix.mul_apply,common,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [codedB,Matrix.conjTranspose_apply]
  by_cases hi : adj i j=true <;> by_cases hk : adj k j=true <;> simp [hi,hk]
  exact phaseEntry_mul_star φ (vec i j) (vec k j)

lemma BBH_eq {m n : ℕ} (adj : Fin m → Fin n → Bool)
    (vec : Fin m → Fin n → Exp5) (M : Fin m → Fin m → Entry)
    (hd : ∀ i, M i i=Entry.diag ((common adj i i).card : ℤ))
    (hoff : ∀ i k, i≠k →
      (common adj i k=∅ ∧ M i k=Entry.zero) ∨
      ∃ j : Fin n, common adj i k={j} ∧ M i k=Entry.off (addVec (vec i j) (negVec (vec k j))))
    (φ : Fin 5 → ℝ) (i k : Fin m) :
    (codedB adj vec φ * (codedB adj vec φ)ᴴ) i k = evalEntryOff φ (M i k) := by
  rw [BBH_sum]
  by_cases h : i=k
  · subst k
    rw [hd]
    simp only [evalEntryOff]
    have E (j : Fin n) : phaseEntry φ (addVec (vec i j) (negVec (vec i j)))=1 := by
      simp only [phaseEntry,dotVec_add,dotVec_neg,add_neg_cancel,Complex.ofReal_zero,mul_zero,Complex.exp_zero]
    simp only [E,Finset.sum_const, nsmul_eq_mul, mul_one]
    norm_cast
  · rcases hoff i k h with ⟨he,hM⟩|⟨j,hj,hM⟩
    · simp [he,hM,evalEntryOff]
    · simp [hj,hM,evalEntryOff,phaseEntry]

end Astra2.BenzenoidFive
end

section
namespace Astra2.BenzenoidOneInterior

open Astra2.BenzenoidFive

noncomputable def rgap (φ : ℝ) : ℝ := 1 - Real.cos φ

lemma rgap_nonneg (φ : ℝ) : 0 ≤ rgap φ := by
  exact sub_nonneg.mpr (Real.cos_le_one _)

lemma rgap_add (a b : ℝ) : rgap (a + b) ≤ 2 * rgap a + 2 * rgap b := by
  simpa [rgap] using one_sub_cos_add_le_narrow a b

noncomputable def coreDet
    (x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ : ℝ) : ℝ :=
  d₁ * d₂ * d₃ -
    d₃ * (x^2 + b₁^2 - 2*x*b₁*Real.cos φ₁) -
    d₁ * (x^2 + b₂^2 - 2*x*b₂*Real.cos φ₂) -
    d₂ * (x^2 + b₃^2 - 2*x*b₃*Real.cos φ₃) +
  2 * (x^3 - x^2 * (b₁*Real.cos φ₁ + b₂*Real.cos φ₂ + b₃*Real.cos φ₃) +
    x * (b₁*b₂*Real.cos (φ₁+φ₂) + b₂*b₃*Real.cos (φ₂+φ₃) +
         b₃*b₁*Real.cos (φ₃+φ₁)) - b₁*b₂*b₃*Real.cos (φ₁+(φ₂+φ₃)))

/-- Actual expanded three-sector determinant difference, with quantitative
    strict residuals of the inner one-vertex compensation. -/
lemma core_align_quantitative
    (x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ : ℝ)
    (hx : 0 ≤ x) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃)
    (hd₁ : x ≤ d₁) (hd₂ : x ≤ d₂) (hd₃ : x + 1 ≤ d₃)
    (hhalf : 2*b₁ ≤ x) (hcomp : x + 2*b₂*b₃ ≤ x*(d₃-x)) :
    2*(x*b₁*rgap φ₁ + x*b₂*(d₁-x)*rgap φ₂ +
      x*b₃*(d₂-x)*rgap φ₃) ≤
    coreDet x d₁ d₂ d₃ b₁ b₂ b₃ 0 0 0 -
      coreDet x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ := by
  have hB : 0 ≤ b₁*b₂*b₃ := by positivity
  have h1 : 0 ≤ x*b₁*(d₃-x) - 2*b₁*b₂*b₃ - x*b₁ := by
    calc
      0 ≤ x*(d₃-x)*b₁ - (x+2*b₂*b₃)*b₁ :=
        sub_nonneg.mpr (mul_le_mul_of_nonneg_right hcomp hb₁)
      _ = _ := by ring
  have h23 : 0 ≤ x*b₂*b₃ - 2*b₁*b₂*b₃ := by
    calc
      0 ≤ x*(b₂*b₃) - (2*b₁)*(b₂*b₃) :=
        sub_nonneg.mpr (mul_le_mul_of_nonneg_right hhalf (mul_nonneg hb₂ hb₃))
      _ = _ := by ring
  have ha := mul_nonneg h1 (rgap_nonneg φ₁)
  have hc := mul_nonneg h23 (rgap_nonneg (φ₂+φ₃))
  have hd := mul_nonneg (mul_nonneg (mul_nonneg hx hb₁) hb₂) (rgap_nonneg (φ₁+φ₂))
  have he := mul_nonneg (mul_nonneg (mul_nonneg hx hb₃) hb₁) (rgap_nonneg (φ₃+φ₁))
  have hf := mul_nonneg hB (sub_nonneg.mpr (rgap_add φ₁ (φ₂+φ₃)))
  let R := (x*b₁*(d₃-x)-2*b₁*b₂*b₃-x*b₁)*rgap φ₁ +
      (x*b₂*b₃-2*b₁*b₂*b₃)*rgap (φ₂+φ₃) +
      (x*b₁*b₂)*rgap (φ₁+φ₂) + (x*b₃*b₁)*rgap (φ₃+φ₁) +
      (b₁*b₂*b₃)*(2*rgap φ₁+2*rgap (φ₂+φ₃)-rgap (φ₁+(φ₂+φ₃)))
  have hR : 0 ≤ R := add_nonneg (add_nonneg (add_nonneg (add_nonneg ha hc) hd) he) hf
  calc
    _ ≤ 2*(x*b₁*rgap φ₁ + x*b₂*(d₁-x)*rgap φ₂ +
        x*b₃*(d₂-x)*rgap φ₃) + 2*R :=
      le_add_of_nonneg_right (mul_nonneg (by norm_num) hR)
    _ = _ := by
      unfold R coreDet rgap
      simp only [add_zero, Real.cos_zero]
      ring

/-- Actual real three-terminal Schur determinant after effective alignment. -/
lemma core_glue_det
    (x da db dc p q u v b : ℝ) :
    Matrix.det (!![da+u,x-b,p; x-b,db+v,q; p,q,dc] : Matrix (Fin 3) (Fin 3) ℝ) =
     Matrix.det (!![da,x,p; x,db,q; p,q,dc] : Matrix (Fin 3) (Fin 3) ℝ)
       + (db*dc-q^2)*u + (da*dc-p^2)*v + dc*(u*v-b^2) + 2*(x*dc-p*q)*b := by
  simp [Matrix.det_fin_three]
  ring

lemma core_glue_nonnegative_coefficient
    (x dc p q : ℝ) (hx : 0 ≤ x) (hd : x ≤ dc)
    (hp : 0 ≤ p) (hpp : p ≤ x) (hq : 0 ≤ q) (hqq : q ≤ x) :
    0 ≤ x*dc-p*q := by
  have h₁ := mul_le_mul_of_nonneg_right hpp hq
  have h₂ := mul_le_mul_of_nonneg_left hqq hx
  have h₃ := mul_le_mul_of_nonneg_left hd hx
  linarith


end Astra2.BenzenoidOneInterior
end

section
namespace Astra2.BenzenoidTwoAdjacent

open Astra2.BenzenoidOneInterior

lemma rgap_neg (φ : ℝ) : rgap (-φ)=rgap φ := by simp [rgap]

lemma weighted_square_le (k l A B : ℝ) (hk : 1<k) (hl : (k-1)*(l-1)=1) :
    (A+B)^2≤k*A^2+l*B^2 := by
  have hh : 0≤(k-1)*(k*A^2+l*B^2-(A+B)^2) := by
    calc
      _ = ((k-1)*A-B)^2 + ((k-1)*(l-1)-1)*B^2 := by ring
      _ ≥ 0 := by rw [hl,sub_self,zero_mul,add_zero]; exact sq_nonneg _
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by linarith))

lemma rgap_weighted_add (k l u v : ℝ) (hk : 1<k) (hl : 1<l)
    (hrel : (k-1)*(l-1)=1) :
    rgap (u+v)≤k*rgap u+l*rgap v := by
  have h (x : ℝ) : rgap x=2*Real.sin (x/2)^2 := by
    have hc := Real.cos_two_mul (x/2)
    have hs := Real.sin_sq_add_cos_sq (x/2)
    rw [show 2*(x/2)=x by ring] at hc
    unfold rgap
    linarith
  rw [h,h,h,show (u+v)/2=u/2+v/2 by ring,Real.sin_add]
  have hw := weighted_square_le k l
      (Real.sin (u/2)*Real.cos (v/2)) (Real.cos (u/2)*Real.sin (v/2)) hk hrel
  have h₁ : (Real.sin (u/2)*Real.cos (v/2))^2≤Real.sin (u/2)^2 := by
    rw [mul_pow]
    simpa using mul_le_mul_of_nonneg_left (Real.cos_sq_le_one (v/2)) (sq_nonneg (Real.sin (u/2)))
  have h₂ : (Real.cos (u/2)*Real.sin (v/2))^2≤Real.sin (v/2)^2 := by
    rw [mul_pow]
    simpa using mul_le_mul_of_nonneg_right (Real.cos_sq_le_one (u/2)) (sq_nonneg (Real.sin (v/2)))
  have h₃ := mul_le_mul_of_nonneg_left h₁ (by linarith : 0≤k)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (by linarith : 0≤l)
  linarith

noncomputable def centerA (x : ℝ) : ℝ := x/(1+x)
noncomputable def weightK (x : ℝ) : ℝ := max 2 (1+4/(1+x))
noncomputable def weightL (x : ℝ) : ℝ := weightK x/(weightK x-1)

lemma pair_budget_corner (x a l b e : ℝ) (hx : 0<x) (ha : 0≤a) (hl : 0≤l)
    (hl2 : l≤2) (hcorner : l*a*x≤a*x+x^2/4)
    (hb : 0≤b) (hbb : b≤x/2) (he : 0≤e) (hee : e≤x/2) :
    l*a*(b+e)≤a*x+b*e := by
  let G (u v : ℝ) := a*x-l*a*(u+v)+u*v
  have g00 : 0≤G 0 0 := by unfold G; simp; positivity
  have g10 : 0≤G (x/2) 0 := by
    unfold G
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl2 ha) (by linarith : 0≤x/2)
    linarith
  have g01 : 0≤G 0 (x/2) := by
    unfold G
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl2 ha) (by linarith : 0≤x/2)
    linarith
  have g11 : 0≤G (x/2) (x/2) := by unfold G; nlinarith only [hcorner]
  have hform : (x/2)^2*G b e =
      (x/2-b)*(x/2-e)*G 0 0 + b*(x/2-e)*G (x/2) 0 +
      (x/2-b)*e*G 0 (x/2) + b*e*G (x/2) (x/2) := by unfold G; ring
  have hh : 0≤(x/2)^2*G b e := by
    rw [hform]
    have h₁ := sub_nonneg.mpr hbb
    have h₂ := sub_nonneg.mpr hee
    positivity
  have hg := nonneg_of_mul_nonneg_right hh (by positivity : 0<(x/2)^2)
  unfold G at hg
  linarith

theorem weight_properties (x : ℝ) (hx : 0<x) :
    1<weightK x ∧ 1<weightL x ∧ weightL x≤2 ∧
    (weightK x-1)*(weightL x-1)=1 ∧ centerA x*weightK x≤2 ∧
    weightL x*centerA x*x≤centerA x*x+x^2/4 := by
  let a := centerA x
  let k := weightK x
  let l := weightL x
  have hden : 0<1+x := by linarith
  have hk2 : 2≤k := le_max_left _ _
  have hk : 1<k := by linarith
  have hkm : 0<k-1 := by linarith
  have hrel : (k-1)*(l-1)=1 := by
    change (k-1)*(k/(k-1)-1)=1
    field_simp [ne_of_gt hkm] <;> ring
  have hl : 1<l := by
    unfold l weightL
    exact (lt_div_iff₀ hkm).mpr (by linarith)
  have hl2 : l≤2 := by
    unfold l weightL
    exact (div_le_iff₀ hkm).mpr (by linarith)
  have ha0 : 0≤a := div_nonneg hx.le hden.le
  have ha1 : a≤1 := (div_le_iff₀ hden).mpr (by linarith)
  have hak : a*k≤2 := by
    by_cases h : 1+4/(1+x)≤2
    · have h' : k=2 := max_eq_left h
      rw [h']; linarith
    · have h' : k=1+4/(1+x) := max_eq_right (le_of_not_ge h)
      rw [h']; unfold a centerA
      -- Clear the positive denominator after combining fractions.
      field_simp [ne_of_gt hden]
      nlinarith only [sq_nonneg (x-1/2)]
  have hc : l*a*x≤a*x+x^2/4 := by
    by_cases h : 3≤x
    · have hk' : k=2 := by
        unfold k weightK
        apply max_eq_left
        have hh : 4/(1+x)≤1 := (div_le_iff₀ hden).mpr (by linarith)
        linarith
      have hl' : l=2 := by unfold l weightL; rw [show weightK x=2 from hk']; norm_num
      rw [hl']
      have hax : a≤x/4 := by
        unfold a centerA
        apply (div_le_iff₀ hden).mpr
        have hp := mul_nonneg hx.le (sub_nonneg.mpr h)
        nlinarith only [hp]
      have hmul := mul_le_mul_of_nonneg_right hax hx.le
      linarith
    · have hk' : k=1+4/(1+x) := by
        unfold k weightK
        apply max_eq_right
        have hh : 1≤4/(1+x) := (le_div_iff₀ hden).mpr (by linarith)
        linarith
      have hl' : l=(5+x)/4 := by
        unfold l weightL
        rw [show weightK x=1+4/(1+x) from hk']
        field_simp [ne_of_gt hden]
        ring
      rw [hl']
      unfold a centerA
      field_simp [ne_of_gt hden]
      ring_nf
      linarith
  exact ⟨hk,hl,hl2,hrel,hak,hc⟩

/-- Entire compensation budget with exactly the two negative Fourier pairs.
The balanced rerouting produces the same single-angle coefficients on both
terminal pairs, independent of how much phase difference is reallocated. -/
theorem adjacent_negative_budget (x b e f g φ ψ η ξ : ℝ)
    (hx : 0<x) (hb : 0≤b) (hbb : b≤x/2) (he : 0≤e) (hee : e≤x/2)
    (hf : 0≤f) (hg : 0≤g) :
    centerA x*f*g*(b*rgap (φ-η+ξ)+e*rgap (ψ+η-ξ)) ≤
      2*b*f*g*rgap φ + 2*e*f*g*rgap ψ +
      centerA x*x*f*g*rgap (η-ξ) + b*e*f*g*rgap (φ-ψ-η+ξ) := by
  let a := centerA x
  let k := weightK x
  let l := weightL x
  let δ := η-ξ
  let ε := φ-ψ-δ
  obtain ⟨hk,hl,hl2,hrel,hak,hcorner⟩ := weight_properties x hx
  have ha : 0≤a := div_nonneg hx.le (by linarith)
  have hl0 : 0<l := by linarith
  have hcapacity := pair_budget_corner x a l b e hx ha hl0.le hl2 hcorner hb hbb he hee
  let h := max 0 (b+e-x/l)
  have hh0 : 0≤h := le_max_left _ _
  have hxl : x/2≤x/l := by
    apply (le_div_iff₀ hl0).mpr
    have hh := mul_le_mul_of_nonneg_left hl2 (by linarith : 0≤x/2)
    linarith
  have hhb : h≤b := max_le hb (by linarith)
  have hhe : h≤e := max_le he (by linarith)
  have hδ : l*(b+e-h)≤x := by
    have hh : b+e-h≤x/l := by have := le_max_right 0 (b+e-x/l); linarith
    have h' := (le_div_iff₀ hl0).mp hh
    simpa [mul_comm] using h'
  have hε : l*a*h≤b*e := by
    by_cases hz : b+e-x/l≤0
    · have hz' : h=0 := max_eq_left hz
      rw [hz',mul_zero]; positivity
    · have hz' : h=b+e-x/l := max_eq_right (le_of_not_ge hz)
      rw [hz']
      have hh : l*a*(b+e-x/l)=l*a*(b+e)-a*x := by
        field_simp [ne_of_gt hl0]
      rw [hh]
      linarith only [hcapacity]
  have haδ : rgap (φ-η+ξ)≤k*rgap φ+l*rgap δ := by
    rw [show φ-η+ξ=φ+(-δ) by unfold δ; ring]
    simpa [rgap_neg] using rgap_weighted_add k l φ (-δ) hk hl hrel
  have heδ : rgap (ψ+η-ξ)≤k*rgap ψ+l*rgap δ := by
    rw [show ψ+η-ξ=ψ+δ by unfold δ; ring]
    exact rgap_weighted_add k l ψ δ hk hl hrel
  have haε : rgap (φ-η+ξ)≤k*rgap ψ+l*rgap ε := by
    rw [show φ-η+ξ=ψ+ε by unfold ε δ; ring]
    exact rgap_weighted_add k l ψ ε hk hl hrel
  have heε : rgap (ψ+η-ξ)≤k*rgap φ+l*rgap ε := by
    rw [show ψ+η-ξ=φ+(-ε) by unfold ε δ; ring]
    simpa [rgap_neg] using rgap_weighted_add k l φ (-ε) hk hl hrel
  have ha₁ := mul_le_mul_of_nonneg_left haδ (show 0≤b-h/2 by linarith)
  have he₁ := mul_le_mul_of_nonneg_left heδ (show 0≤e-h/2 by linarith)
  have ha₂ := mul_le_mul_of_nonneg_left haε (show 0≤h/2 by linarith)
  have he₂ := mul_le_mul_of_nonneg_left heε (show 0≤h/2 by linarith)
  have hcombined : b*rgap (φ-η+ξ)+e*rgap (ψ+η-ξ) ≤
      k*(b*rgap φ+e*rgap ψ)+l*(b+e-h)*rgap δ+l*h*rgap ε := by
    linarith only [ha₁,he₁,ha₂,he₂]
  have hh := mul_le_mul_of_nonneg_left hcombined (mul_nonneg (mul_nonneg ha hf) hg)
  have hpφ := rgap_nonneg φ
  have hpψ := rgap_nonneg ψ
  have hpδ := rgap_nonneg δ
  have hpε := rgap_nonneg ε
  have hφ := mul_le_mul_of_nonneg_right hak (by positivity : 0≤b*f*g*rgap φ)
  have hψ := mul_le_mul_of_nonneg_right hak (by positivity : 0≤e*f*g*rgap ψ)
  have hδ' := mul_le_mul_of_nonneg_right hδ (by positivity : 0≤a*f*g*rgap δ)
  have hε' := mul_le_mul_of_nonneg_right hε (by positivity : 0≤f*g*rgap ε)
  change a*f*g*(b*rgap (φ-η+ξ)+e*rgap (ψ+η-ξ)) ≤
      2*b*f*g*rgap φ+2*e*f*g*rgap ψ+a*x*f*g*rgap (η-ξ)+b*e*f*g*rgap (φ-ψ-η+ξ)
  rw [show η-ξ=δ from rfl,show φ-ψ-η+ξ=ε by unfold ε δ; ring]
  linarith only [hh,hφ,hψ,hδ',hε']


end Astra2.BenzenoidTwoAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

/-- Weighted angular triangle bound; the exact coefficient is the sum
of positive weights divided by the particular weight. -/
lemma star_gap_two (a b u v : ℝ) (ha : 0<a) (hb : 0<b) :
    rgap (u+v)≤((a+b)/a)*rgap u+((a+b)/b)*rgap v := by
  apply rgap_weighted_add
  · exact (lt_div_iff₀ ha).mpr (by linarith)
  · exact (lt_div_iff₀ hb).mpr (by linarith)
  · field_simp [ha.ne', hb.ne'] <;> ring

/-- Genuine signed three-angle compensation uses the same weighted
Cauchy inequality, not an unweighted replacement. -/
lemma star_gap_three (a b c u v w : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    rgap (u+v+w)≤((a+b+c)/a)*rgap u+((a+b+c)/b)*rgap v+((a+b+c)/c)*rgap w := by
  have H := star_gap_two (a+b) c (u+v) w (by positivity) hc
  have G := star_gap_two a b u v ha hb
  have hp : 0≤(a+b+c)/(a+b) := by positivity
  calc
    _ ≤ _ := H
    _ ≤ ((a+b+c)/(a+b))*(((a+b)/a)*rgap u+((a+b)/b)*rgap v)+((a+b+c)/c)*rgap w :=
      add_le_add (mul_le_mul_of_nonneg_left G hp) le_rfl
    _ = _ := by
      have hab : a+b ≠ 0 := by positivity
      field_simp [ha.ne',hb.ne',hc.ne',hab] <;> ring

/-- Scale a donor with an exact real capacity and nonnegative gap. -/
lemma star_scaled_charge (n p c w z : ℝ) (hn : 0≤n) (hp : 0≤p) (hc : 0≤c)
    (hw : 0≤w) (h : n≤c*p) :
    w*n*rgap z ≤ (w*c)*p*rgap z := by
  have g := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hw) (rgap_nonneg z)
  simpa [mul_assoc] using g

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidFourAdjacent
open scoped BigOperators

noncomputable def expAngle {n : ℕ} (θ : Fin n→ℝ) (q : Fin n→ℤ) : ℝ :=
  ∑ i,(q i:ℝ)*θ i

lemma expAngle_add {n : ℕ} (θ : Fin n→ℝ) (q r : Fin n→ℤ) :
    expAngle θ (fun i=>q i+r i)=expAngle θ q+expAngle θ r := by
  simp [expAngle,Int.cast_add,add_mul,Finset.sum_add_distrib]

lemma expAngle_neg {n : ℕ} (θ : Fin n→ℝ) (q : Fin n→ℤ) :
    expAngle θ (fun i=> -q i)= -expAngle θ q := by
  simp [expAngle,Int.cast_neg,neg_mul,Finset.sum_neg_distrib]

lemma expAngle_scale_sign {n : ℕ} (θ : Fin n→ℝ) (q : Fin n→ℤ)
    (s : ℤ) (hs : s=1 ∨ s= -1) :
    rgap (expAngle θ (fun i=>s*q i))=rgap (expAngle θ q) := by
  rcases hs with rfl|rfl
  · simp
  · simp [expAngle_neg,rgap]

theorem expAngle_gap_two {n : ℕ} (θ : Fin n→ℝ) (q p r : Fin n→ℤ)
    (s t : ℤ) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1)
    (h : ∀ i,q i=s*p i+t*r i) :
    rgap (expAngle θ q)≤2*rgap (expAngle θ p)+2*rgap (expAngle θ r) := by
  have he : q=(fun i=>s*p i+t*r i) := funext h
  rw [he,expAngle_add]
  have H := star_gap_two 1 1 (expAngle θ (fun i=>s*p i)) (expAngle θ (fun i=>t*r i)) (by norm_num) (by norm_num)
  rw [expAngle_scale_sign θ p s hs,expAngle_scale_sign θ r t ht] at H
  norm_num at H
  exact H

theorem expAngle_gap_three {n : ℕ} (θ : Fin n→ℝ) (q p r u : Fin n→ℤ)
    (s t w : ℤ) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) (hw : w=1 ∨ w= -1)
    (h : ∀ i,q i=s*p i+t*r i+w*u i) :
    rgap (expAngle θ q)≤3*rgap (expAngle θ p)+3*rgap (expAngle θ r)+3*rgap (expAngle θ u) := by
  have he : q=(fun i=>s*p i+t*r i+w*u i) := funext h
  rw [he,expAngle_add,expAngle_add]
  have H := star_gap_three 1 1 1 (expAngle θ (fun i=>s*p i)) (expAngle θ (fun i=>t*r i)) (expAngle θ (fun i=>w*u i)) (by norm_num) (by norm_num) (by norm_num)
  rw [expAngle_scale_sign θ p s hs,expAngle_scale_sign θ r t ht,expAngle_scale_sign θ u w hw] at H
  norm_num at H
  exact H

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

/-- Precisely the normalized physical scalar cone for the straight
four-center path. T is unbounded, all other diagonal/mass/gap loads
are in [0,1], distinct endpoint moduli have the half bound, and the
four actual two-port contractions lower-bound both diagonal loads. -/
structure StraightScalarData where
  v : Fin 17 → ℝ
  nonneg : ∀ i,0≤v i
  unitBound : ∀ i, i≠0 → v i≤1
  hs0 : v 3≤1/2
  hs5 : v 14≤1/2
  h0a : (v 3)^2≤v 1
  h0b : (v 3)^2≤v 2
  h2a : (v 7)^2≤v 5
  h2b : (v 7)^2≤v 6
  h3a : (v 10)^2≤v 8
  h3b : (v 10)^2≤v 9
  h5a : (v 14)^2≤v 12
  h5b : (v 14)^2≤v 13

noncomputable def straightProd (v : Fin 17 → ℝ) : List (Fin 17) → ℝ
  | [] => 1
  | i::l => v i*straightProd v l

lemma straightProd_nonneg (d : StraightScalarData) (l : List (Fin 17)) : 0≤ straightProd d.v l := by
  induction l with
  | nil => simp [straightProd]
  | cons i l ih => exact mul_nonneg (d.nonneg i) ih

noncomputable def straightCap (d : StraightScalarData) (i : Fin 17) : ℝ :=
  if i=3 ∨ i=14 then 1/2 else if i=0 then d.v i else 1

lemma straightCap_bound (d : StraightScalarData) (i : Fin 17) : d.v i≤ straightCap d i := by
  by_cases h : i=3 ∨ i=14
  · rw [straightCap,if_pos h]
    rcases h with rfl|rfl
    · exact d.hs0
    · exact d.hs5
  · rw [straightCap,if_neg h]
    split
    · exact le_rfl
    · exact d.unitBound i ‹i≠0›

lemma straightCap_nonneg (d : StraightScalarData) (i : Fin 17) : 0≤ straightCap d i :=
  (d.nonneg i).trans (straightCap_bound d i)

lemma straightProd_cap (d : StraightScalarData) (l : List (Fin 17)) :
    straightProd d.v l≤ straightProd (straightCap d) l := by
  induction l with
  | nil => simp [straightProd]
  | cons i l ih =>
    exact mul_le_mul (straightCap_bound d i) ih (straightProd_nonneg d l) (straightCap_nonneg d i)

lemma straightProduct_drop (d : StraightScalarData) (l q e : List (Fin 17)) (c : ℝ)
    (h : straightProd d.v l=straightProd d.v q*straightProd d.v e)
    (hc : straightProd (straightCap d) e≤c) :
    straightProd d.v l≤c*straightProd d.v q := by
  rw [h,mul_comm c]
  exact mul_le_mul_of_nonneg_left ((straightProd_cap d e).trans hc) (straightProd_nonneg d q)

/-- Replacing one actual diagonal with the square of its physical
cross modulus preserves a lower bound on the donor monomial. -/
lemma straightProduct_lower_replace (d : StraightScalarData) (l k c : List (Fin 17))
    (a m : Fin 17) (h : (d.v m)^2≤d.v a)
    (hl : straightProd d.v l=d.v a*straightProd d.v c)
    (hk : straightProd d.v k=(d.v m)^2*straightProd d.v c) :
    straightProd d.v k≤ straightProd d.v l := by
  rw [hl,hk]
  exact mul_le_mul_of_nonneg_right h (straightProd_nonneg d c)

/-- Exact weighted AM-GM scalar capacity used by the straight-path
angular certificate; the two donors carry the same physical angle.
It permits different T degrees and the true cross-contraction factors. -/
theorem straightAMGM_capacity (n p q r w : ℝ) (hn : 0≤n) (hp : 0≤p) (hq : 0≤q)
    (hr : 0≤r) (hw : 0<w) (h : n^2≤r*p*q) :
    n≤(w/2)*p+(r/(2*w))*q := by
  let A := (w/2)*p
  let B := (r/(2*w))*q
  have hA : 0≤A := by unfold A;positivity
  have hB : 0≤B := by unfold B;positivity
  have hAB : 4*A*B=r*p*q := by
    unfold A B
    field_simp [hw.ne'] <;> ring
  have hsq : n^2≤(A+B)^2 := by
    nlinarith only [h,hAB,sq_nonneg (A-B)]
  by_contra hn'
  have hlt : A+B<n := lt_of_not_ge hn'
  have hpos := mul_pos (sub_pos.mpr hlt) (show 0<n+(A+B) by linarith)
  nlinarith only [hsq,hpos]

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

/-- Exact normalized variables: X,a0,b0,a1,b1,a2,b2,s0,s1,s2,m0,m1,m2,p0,p1,p2.
p_i are nonnegative PSD gaps. Algebraic relation to a_i b_i-s_i² is
not required for this angular certificate; it is used separately. -/
structure StarScalarData where
  v : Fin 16 → ℝ
  nonneg : ∀ i, 0≤v i
  hs0 : v 7 ≤ 1/2
  hs1 : v 8 ≤ 1/2
  hs2 : v 9 ≤ 1/2
  hm0 : v 10 ≤ 1
  hm1 : v 11 ≤ 1
  hm2 : v 12 ≤ 1

noncomputable def starProd (v : Fin 16 → ℝ) : List (Fin 16) → ℝ
  | [] => 1
  | i::l => v i * starProd v l

lemma starProd_nonneg (d : StarScalarData) (l : List (Fin 16)) : 0≤ starProd d.v l := by
  induction l with
  | nil => simp [starProd]
  | cons i l ih => exact mul_nonneg (d.nonneg i) ih

noncomputable def starCap (d : StarScalarData) (i : Fin 16) : ℝ :=
  if 7 ≤ i.val ∧ i.val < 10 then 1/2 else if 10 ≤ i.val ∧ i.val < 13 then 1 else d.v i

lemma starCap_bound (d : StarScalarData) (i : Fin 16) : d.v i ≤ starCap d i := by
  fin_cases i <;> norm_num [starCap]
  all_goals first | exact d.hs0 | exact d.hs1 | exact d.hs2 | exact d.hm0 | exact d.hm1 | exact d.hm2

lemma starCap_nonneg (d : StarScalarData) (i : Fin 16) : 0≤ starCap d i :=
  (d.nonneg i).trans (starCap_bound d i)

lemma starProd_cap (d : StarScalarData) (l : List (Fin 16)) :
    starProd d.v l ≤ starProd (starCap d) l := by
  induction l with
  | nil => simp [starProd]
  | cons i l ih =>
    exact mul_le_mul (starCap_bound d i) ih (starProd_nonneg d l) (starCap_nonneg d i)

noncomputable def starAngle (θ : Fin 6 → ℝ) : List (Fin 6 × ℤ) → ℝ
  | [] => 0
  | (i,j)::l => (j:ℝ)*θ i + starAngle θ l

noncomputable def starTerm (d : StarScalarData) (θ : Fin 6 → ℝ)
    (l : List (Fin 16)) (q : List (Fin 6 × ℤ)) : ℝ :=
  starProd d.v l * rgap (starAngle θ q)

lemma starTerm_nonneg (d : StarScalarData) (θ : Fin 6 → ℝ)
    (l : List (Fin 16)) (q : List (Fin 6 × ℤ)) : 0≤ starTerm d θ l q :=
  mul_nonneg (starProd_nonneg d l) (rgap_nonneg _)

lemma starProduct_drop (d : StarScalarData) (l q e : List (Fin 16)) (c : ℝ)
    (h : starProd d.v l = starProd d.v q * starProd d.v e)
    (hc : starProd (starCap d) e ≤ c) :
    starProd d.v l ≤ c*starProd d.v q := by
  rw [h,mul_comm c]
  exact mul_le_mul_of_nonneg_left ((starProd_cap d e).trans hc) (starProd_nonneg d q)

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

lemma straightProd_append (v : Fin 17 → ℝ) (l r : List (Fin 17)) :
    straightProd v (l++r)=straightProd v l*straightProd v r := by
  induction l with
  | nil => simp [straightProd]
  | cons i l ih => simp [straightProd,ih,mul_assoc]

lemma straightProd_perm (v : Fin 17 → ℝ) {l r : List (Fin 17)} (h : l.Perm r) :
    straightProd v l=straightProd v r := by
  induction h with
  | nil => rfl
  | cons i h ih => simp [straightProd,ih]
  | swap i j l => simp [straightProd]; ring
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

lemma straightProd_lower_perms (d : StraightScalarData) (l k c : List (Fin 17))
    (a m : Fin 17) (h : (d.v m)^2≤d.v a)
    (hl : l.Perm (a::c)) (hk : k.Perm (m::m::c)) :
    straightProd d.v k≤ straightProd d.v l := by
  apply straightProduct_lower_replace d l k c a m h
  · simpa [straightProd] using straightProd_perm d.v hl
  · calc
      _ = straightProd d.v (m::m::c) := straightProd_perm d.v hk
      _ = _ := by simp [straightProd] <;> ring

lemma straightProd_drop_perm (d : StraightScalarData) (l q e : List (Fin 17))
    (c : ℝ) (h : l.Perm (q++e)) (hc : straightProd (straightCap d) e≤c) :
    straightProd d.v l≤c*straightProd d.v q := by
  exact straightProduct_drop d l q e c
    ((straightProd_perm _ h).trans (straightProd_append _ _ _)) hc

lemma straightProd_pair_perm (v : Fin 17 → ℝ) (p q r : List (Fin 17))
    (h : (p++q).Perm r) :
    straightProd v p*straightProd v q=straightProd v r := by
  rw [←straightProd_append,straightProd_perm _ h]

noncomputable def straightTerm (d : StraightScalarData) (θ : Fin 6 → ℝ)
    (l : List (Fin 17)) (q : List (Fin 6 × ℤ)) : ℝ :=
  straightProd d.v l*rgap (starAngle θ q)

lemma straightTerm_nonneg (d : StraightScalarData) (θ : Fin 6 → ℝ)
    (l : List (Fin 17)) (q : List (Fin 6 × ℤ)) : 0≤ straightTerm d θ l q :=
  mul_nonneg (straightProd_nonneg d l) (rgap_nonneg _)

lemma straight_scaled_AMGM_charge (n p q r u w z : ℝ)
    (hn : 0≤n) (hp : 0≤p) (hq : 0≤q) (hr : 0≤r) (hu : 0<u) (hw : 0≤w)
    (h : n^2≤r*p*q) :
    w*n*rgap z≤(w*(u/2))*p*rgap z+(w*(r/(2*u)))*q*rgap z := by
  calc
    _ ≤ w*((u/2)*p+(r/(2*u))*q)*rgap z :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (straightAMGM_capacity n p q r u hn hp hq hr hu h) hw)
        (rgap_nonneg z)
    _ = _ := by ring
end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidFourAdjacent
open scoped BigOperators

structure ExpTerm (n m : ℕ) where
  power : Fin n→ℕ
  phase : Fin m→ℤ

noncomputable def expTermValue {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (p : ExpTerm n m) : ℝ := expMono v p.power*rgap (expAngle θ p.phase)

lemma expTermValue_nonneg {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (hn : ∀ i,0≤v i) (p : ExpTerm n m) : 0≤expTermValue v θ p :=
  mul_nonneg (expMono_nonneg v _ hn) (rgap_nonneg _)

lemma expMono_double {n : ℕ} (v : Fin n→ℝ) (k : Fin n→ℕ) :
    expMono v (fun i=>2*k i)=(expMono v k)^2 := by
  have he : (fun i=>2*k i)=(fun i=>k i+k i) := by
    funext i; omega
  rw [he,expMono_add,pow_two]

/-- The rational limits apply to all bounded coordinates; one explicitly
unbounded coordinate (the physical imaginary spectral parameter) can
never have an unpaid residual exponent. -/
structure ExpCone (n : ℕ) where
  v : Fin n→ℝ
  lower : List (Fin n×Fin n)
  cap : Fin n→ℚ
  unbounded : Fin n
  nonnegative : ∀ i,0≤v i
  lower_valid : ∀ p∈lower,(v p.2)^2≤v p.1
  cap_valid : ∀ i,i≠unbounded→v i≤(cap i:ℝ)

def expRatioValid {n : ℕ} (R : List (Fin n×Fin n)) (c : Fin n→ℚ) (u : Fin n)
    (k l : Fin n→ℕ) (r : ℚ) : Prop :=
  (∀ i,expLowerAll k R l i≤k i) ∧ k u=expLowerAll k R l u ∧
  (∏ i,c i^(k i-expLowerAll k R l i))≤r

instance {n : ℕ} (R : List (Fin n×Fin n)) (c : Fin n→ℚ) (u : Fin n)
    (k l : Fin n→ℕ) (r : ℚ) : Decidable (expRatioValid R c u k l r) := by
  unfold expRatioValid
  infer_instance

lemma expRatioValid_bound {n : ℕ} (d : ExpCone n) (k l : Fin n→ℕ) (r : ℚ)
    (h : expRatioValid d.lower d.cap d.unbounded k l r) :
    expMono d.v k≤(r:ℝ)*expMono d.v l := by
  rcases h with ⟨hd,hu,hc⟩
  apply (expRatio_bound d.v k l d.lower d.cap d.nonnegative d.lower_valid hd ?_).trans
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (expMono_nonneg d.v _ d.nonnegative)
  · intro i hi
    apply d.cap_valid i
    intro he; subst i
    exact hi (by rw [hu,Nat.sub_self])

lemma expDirectPayment {n m : ℕ} (d : ExpCone n) (θ : Fin m→ℝ)
    (k : Fin n→ℕ) (p : ExpTerm n m) (r w : ℚ)
    (hw : 0≤w) (h : expRatioValid d.lower d.cap d.unbounded k p.power r) :
    (w:ℝ)*expMono d.v k*rgap (expAngle θ p.phase)≤
      ((w*r:ℚ):ℝ)*expTermValue d.v θ p := by
  have H := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (expRatioValid_bound d k p.power r h) (show (0:ℝ)≤(w:ℝ) by exact_mod_cast hw))
    (rgap_nonneg (expAngle θ p.phase))
  push_cast
  unfold expTermValue
  calc
    _ ≤ _ := H
    _ = _ := by ring

lemma expAMGMPayment {n m : ℕ} (d : ExpCone n) (θ : Fin m→ℝ)
    (k : Fin n→ℕ) (p q : ExpTerm n m) (r u w : ℚ)
    (hr : 0≤r) (hu : 0<u) (hw : 0≤w)
    (h : expRatioValid d.lower d.cap d.unbounded (fun i=>2*k i) (fun i=>p.power i+q.power i) r)
    (hphase : q.phase=p.phase) :
    (w:ℝ)*expMono d.v k*rgap (expAngle θ p.phase)≤
      ((w*(u/2):ℚ):ℝ)*expTermValue d.v θ p+
      ((w*(r/(2*u)):ℚ):ℝ)*expTermValue d.v θ q := by
  have H := expRatioValid_bound d (fun i=>2*k i) (fun i=>p.power i+q.power i) r h
  rw [expMono_double,expMono_add] at H
  have G := straight_scaled_AMGM_charge (expMono d.v k) (expMono d.v p.power) (expMono d.v q.power)
    (r:ℝ) (u:ℝ) (w:ℝ) (expAngle θ p.phase)
    (expMono_nonneg d.v _ d.nonnegative) (expMono_nonneg d.v _ d.nonnegative)
    (expMono_nonneg d.v _ d.nonnegative) (by exact_mod_cast hr) (by exact_mod_cast hu)
    (by exact_mod_cast hw) (by simpa [mul_assoc] using H)
  unfold expTermValue
  rw [hphase]
  push_cast
  calc
    _ ≤ _ := G
    _ = _ := by ring

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidFourAdjacent

/-- Finite receipts name either one donor or two literal AMGM donors. -/
inductive ExpRep where
  | direct (i : ℕ) (ratio : ℚ)
  | amgm (i j : ℕ) (ratio scale : ℚ)
  deriving DecidableEq

def expRepPhase {n m : ℕ} (p : ℕ→ExpTerm n m) (r : ExpRep) : Fin m→ℤ :=
  match r with
  | .direct i _ => (p i).phase
  | .amgm i _ _ _ => (p i).phase

def expRepValid {n m : ℕ} (p : ℕ→ExpTerm n m)
    (R : List (Fin n×Fin n)) (c : Fin n→ℚ) (u : Fin n) (k : Fin n→ℕ)
    (r : ExpRep) : Prop :=
  match r with
  | .direct i a => 0≤a ∧ expRatioValid R c u k (p i).power a
  | .amgm i j a b => 0≤a ∧ 0<b ∧ (∀ t,(p j).phase t=(p i).phase t) ∧
    expRatioValid R c u (fun t=>2*k t) (fun t=>(p i).power t+(p j).power t) a

instance {n m : ℕ} (p : ℕ→ExpTerm n m)
    (R : List (Fin n×Fin n)) (c : Fin n→ℚ) (u : Fin n) (k : Fin n→ℕ)
    (r : ExpRep) : Decidable (expRepValid p R c u k r) := by
  cases r <;> unfold expRepValid <;> infer_instance

abbrev ExpCosts := List (ℕ×ℚ)

def expRepCosts (w : ℚ) (r : ExpRep) : ExpCosts :=
  match r with
  | .direct i a => [(i,w*a)]
  | .amgm i j a b => [(i,w*(b/2)),(j,w*(a/(2*b)))]

noncomputable def expCostsValue (v : ℕ→ℝ) (r : ExpCosts) : ℝ :=
  (r.map (fun p=>(p.2:ℝ)*v p.1)).sum

lemma expCostsValue_nil (v : ℕ→ℝ) : expCostsValue v []=0 := rfl
lemma expCostsValue_cons (v : ℕ→ℝ) (p : ℕ×ℚ) (r : ExpCosts) :
    expCostsValue v (p::r)=(p.2:ℝ)*v p.1+expCostsValue v r := rfl
lemma expCostsValue_append (v : ℕ→ℝ) (p r : ExpCosts) :
    expCostsValue v (p++r)=expCostsValue v p+expCostsValue v r := by
  simp [expCostsValue]

lemma expCostsValue_nonneg (v : ℕ→ℝ) (r : ExpCosts) (hv : ∀ i,0≤v i)
    (hr : ∀ p∈r,0≤p.2) : 0≤expCostsValue v r := by
  induction r with
  | nil => simp [expCostsValue]
  | cons p r ih =>
    rw [expCostsValue_cons]
    exact add_nonneg (mul_nonneg (by exact_mod_cast hr p (by simp)) (hv p.1))
      (ih (fun q hq=>hr q (List.mem_cons_of_mem _ hq)))

theorem expRepValid_sound {n m : ℕ} (d : ExpCone n) (θ : Fin m→ℝ)
    (p : ℕ→ExpTerm n m) (k : Fin n→ℕ) (r : ExpRep) (w : ℚ)
    (hw : 0≤w) (h : expRepValid p d.lower d.cap d.unbounded k r) :
    (w:ℝ)*expMono d.v k*rgap (expAngle θ (expRepPhase p r))≤
      expCostsValue (fun i=>expTermValue d.v θ (p i)) (expRepCosts w r) := by
  cases r with
  | direct i a =>
    rcases h with ⟨ha,h⟩
    simpa [expRepPhase,expRepCosts,expCostsValue] using expDirectPayment d θ k (p i) a w hw h
  | amgm i j a b =>
    rcases h with ⟨ha,hb,hp,h⟩
    simpa [expRepPhase,expRepCosts,expCostsValue] using
      expAMGMPayment d θ k (p i) (p j) a b w ha hb hw h (funext hp)

inductive ExpCharge where
  | two (amount : ℚ) (s t : ℤ) (p q : ExpRep)
  | three (amount : ℚ) (s t u : ℤ) (p q r : ExpRep)
  deriving DecidableEq

def expChargeAmount : ExpCharge→ℚ
  | .two a _ _ _ _=>a
  | .three a _ _ _ _ _ _=>a

def expChargeCosts : ExpCharge→ExpCosts
  | .two a _ _ p q=>expRepCosts (2*a) p++expRepCosts (2*a) q
  | .three a _ _ _ p q r=>expRepCosts (3*a) p++expRepCosts (3*a) q++expRepCosts (3*a) r

def expChargeValid {n m : ℕ} (p : ℕ→ExpTerm n m)
    (R : List (Fin n×Fin n)) (c : Fin n→ℚ) (u : Fin n) (k : ExpTerm n m) :
    ExpCharge→Prop
  | .two a s t x y=>0≤a ∧ (s=1∨s= -1) ∧ (t=1∨t= -1) ∧
     (∀ i,k.phase i=s*expRepPhase p x i+t*expRepPhase p y i) ∧
     expRepValid p R c u k.power x ∧ expRepValid p R c u k.power y
  | .three a s t z x y w=>0≤a ∧ (s=1∨s= -1) ∧ (t=1∨t= -1) ∧ (z=1∨z= -1) ∧
     (∀ i,k.phase i=s*expRepPhase p x i+t*expRepPhase p y i+z*expRepPhase p w i) ∧
     expRepValid p R c u k.power x ∧ expRepValid p R c u k.power y ∧
     expRepValid p R c u k.power w

instance {n m : ℕ} (p : ℕ→ExpTerm n m) (R : List (Fin n×Fin n))
    (c : Fin n→ℚ) (u : Fin n) (k : ExpTerm n m) (a : ExpCharge) :
    Decidable (expChargeValid p R c u k a) := by
  cases a <;> unfold expChargeValid <;> infer_instance

theorem expChargeValid_sound {n m : ℕ} (d : ExpCone n) (θ : Fin m→ℝ)
    (p : ℕ→ExpTerm n m) (k : ExpTerm n m) (a : ExpCharge)
    (h : expChargeValid p d.lower d.cap d.unbounded k a) :
    (expChargeAmount a:ℝ)*expTermValue d.v θ k≤
      expCostsValue (fun i=>expTermValue d.v θ (p i)) (expChargeCosts a) := by
  cases a with
  | two a s t x y =>
    rcases h with ⟨ha,hs,ht,hphase,hx,hy⟩
    have H := expAngle_gap_two θ k.phase (expRepPhase p x) (expRepPhase p y) s t hs ht hphase
    have ha0 : (0:ℝ)≤a := by exact_mod_cast ha
    have H' := mul_le_mul_of_nonneg_left H (mul_nonneg ha0 (expMono_nonneg d.v k.power d.nonnegative))
    have Gx := expRepValid_sound d θ p k.power x (2*a) (by positivity) hx
    have Gy := expRepValid_sound d θ p k.power y (2*a) (by positivity) hy
    simp only [expChargeAmount,expChargeCosts,expCostsValue_append]
    change (a:ℝ)*(expMono d.v k.power*rgap (expAngle θ k.phase))≤_
    push_cast at Gx Gy
    nlinarith only [H',Gx,Gy]
  | three a s t z x y w =>
    rcases h with ⟨ha,hs,ht,hz,hphase,hx,hy,hw⟩
    have H := expAngle_gap_three θ k.phase (expRepPhase p x) (expRepPhase p y) (expRepPhase p w) s t z hs ht hz hphase
    have ha0 : (0:ℝ)≤a := by exact_mod_cast ha
    have H' := mul_le_mul_of_nonneg_left H (mul_nonneg ha0 (expMono_nonneg d.v k.power d.nonnegative))
    have Gx := expRepValid_sound d θ p k.power x (3*a) (by positivity) hx
    have Gy := expRepValid_sound d θ p k.power y (3*a) (by positivity) hy
    have Gw := expRepValid_sound d θ p k.power w (3*a) (by positivity) hw
    simp only [expChargeAmount,expChargeCosts,expCostsValue_append]
    change (a:ℝ)*(expMono d.v k.power*rgap (expAngle θ k.phase))≤_
    push_cast at Gx Gy Gw
    nlinarith only [H',Gx,Gy,Gw]

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior

/-- Each physical debt is paid by a literal list of angular charges. -/
theorem expCharges_sound {n m : ℕ} (d : ExpCone n) (θ : Fin m→ℝ)
    (p : ℕ→ExpTerm n m) (k : ExpTerm n m) (a : List ExpCharge)
    (h : ∀ x∈a,expChargeValid p d.lower d.cap d.unbounded k x) :
    (((a.map expChargeAmount).sum:ℚ):ℝ)*expTermValue d.v θ k≤
      expCostsValue (fun i=>expTermValue d.v θ (p i)) (a.flatMap expChargeCosts) := by
  induction a with
  | nil => simp [expCostsValue]
  | cons x a ih =>
    have H := expChargeValid_sound d θ p k x (h x (by simp))
    have G := ih (fun y hy=>h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,expCostsValue_append,Rat.cast_add]
    rw [add_mul]
    exact add_le_add H G

structure ExpDebt where
  index : ℕ
  charges : List ExpCharge

def expDebtAmount (a : ExpDebt) : ℚ := (a.charges.map expChargeAmount).sum
def expDebtCosts (a : ExpDebt) : ExpCosts := a.charges.flatMap expChargeCosts

/-- Independent debt pages may be joined without repeating any scalar
ratio or angle check. -/
theorem expDebtBook_sound {n m : ℕ} (d : ExpCone n) (θ : Fin m→ℝ)
    (p k : ℕ→ExpTerm n m) (a : List ExpDebt)
    (h : ∀ e∈a,∀ x∈e.charges,expChargeValid p d.lower d.cap d.unbounded (k e.index) x) :
    expCostsValue (fun i=>expTermValue d.v θ (k i)) (a.map (fun e=>(e.index,expDebtAmount e)))≤
      expCostsValue (fun i=>expTermValue d.v θ (p i)) (a.flatMap expDebtCosts) := by
  induction a with
  | nil => simp [expCostsValue]
  | cons e a ih =>
    simp only [List.map_cons,List.flatMap_cons,expCostsValue_cons,expCostsValue_append]
    exact add_le_add (expCharges_sound d θ p (k e.index) e.charges (h e (by simp)))
      (ih (fun f hf=>h f (List.mem_cons_of_mem _ hf)))

lemma expCostsValue_perm (v : ℕ→ℝ) {a b : ExpCosts} (h : a.Perm b) :
    expCostsValue v a=expCostsValue v b := by
  unfold expCostsValue
  exact (h.map _).sum_eq

/-- Collapse adjacent payments at the same actual donor, exactly over ℚ. -/
def expCostsCollapseAux (p : ℕ×ℚ) : ExpCosts→ExpCosts
  | []=>[p]
  | q::qs=>if p.1=q.1 then expCostsCollapseAux (p.1,p.2+q.2) qs
    else p::expCostsCollapseAux q qs

def expCostsCollapse : ExpCosts→ExpCosts
  | []=>[]
  | p::ps=>expCostsCollapseAux p ps

lemma expCostsCollapseAux_sound (v : ℕ→ℝ) (p : ℕ×ℚ) (a : ExpCosts) :
    expCostsValue v (expCostsCollapseAux p a)=expCostsValue v (p::a) := by
  induction a generalizing p with
  | nil => rfl
  | cons q a ih =>
    unfold expCostsCollapseAux
    by_cases h : p.1=q.1
    · rw [if_pos h,ih]
      simp only [expCostsValue_cons,Prod.fst,Prod.snd,Rat.cast_add,h]
      ring
    · rw [if_neg h,expCostsValue_cons,ih]
      rfl

lemma expCostsCollapse_sound (v : ℕ→ℝ) (a : ExpCosts) :
    expCostsValue v (expCostsCollapse a)=expCostsValue v a := by
  cases a with
  | nil => rfl
  | cons p a => exact expCostsCollapseAux_sound v p a

def expCostsSortedCompact (a : ExpCosts) : ExpCosts :=
  expCostsCollapse (a.mergeSort (fun p q=>p.1≤q.1))

lemma expCostsSortedCompact_sound (v : ℕ→ℝ) (a : ExpCosts) :
    expCostsValue v (expCostsSortedCompact a)=expCostsValue v a := by
  rw [expCostsSortedCompact,expCostsCollapse_sound]
  exact expCostsValue_perm v (List.mergeSort_perm _ _)

/-- Equality of an exact compact payment book plus nonnegative unused
capacity with the original coefficient list verifies no donor overspent. -/
theorem expCostsBudget_sound (v : ℕ→ℝ) (pay spare capacity : ExpCosts)
    (hv : ∀ i,0≤v i) (hs : ∀ p∈spare,0≤p.2)
    (h : expCostsSortedCompact (pay++spare)=capacity) :
    expCostsValue v pay≤expCostsValue v capacity := by
  have H := expCostsSortedCompact_sound v (pay++spare)
  rw [h,expCostsValue_append] at H
  rw [H]
  exact le_add_of_nonneg_right (expCostsValue_nonneg v spare hv hs)

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.FivePathAOriginalNormalizedPolynomialV1
open Matrix MvPolynomial Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior
open scoped BigOperators
noncomputable def powerFinsupp (t:ExpTerm 19 7):Fin 19→₀ℕ :=
  (Finsupp.equivFunOnFinite : (Fin 19→₀ℕ) ≃ (Fin 19→ℕ)).symm t.power
lemma powerFinsupp_apply (t:ExpTerm 19 7) (i:Fin 19) : powerFinsupp t i=t.power i := rfl
noncomputable def expectedTerm (θ:Fin 7→ℝ)(c:ℚ)(t:ExpTerm 19 7):MvPolynomial (Fin 19) ℝ :=
  monomial (powerFinsupp t) ((c:ℝ)*rgap (expAngle θ t.phase))
lemma expectedTerm_eval (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(c:ℚ)(t:ExpTerm 19 7):
    MvPolynomial.eval v (expectedTerm θ c t)=(c:ℝ)*expTermValue v θ t := by
  rw [expectedTerm,eval_monomial,Finsupp.prod_fintype (powerFinsupp t) (fun i n=>v i^n) (fun _=>pow_zero _)]
  simp only [powerFinsupp_apply,expTermValue,expMono]
  ring
def cleanTerm (t:ExpTerm 19 7):Prop := min (t.power 1) (t.power 2)=0 ∧ min (t.power 8) (t.power 9)=0
instance (t:ExpTerm 19 7):Decidable (cleanTerm t) := by unfold cleanTerm;infer_instance
lemma normWeight_clean (v:Fin 19→ℝ)(t:ExpTerm 19 7)(h:cleanTerm t):
    normWeight v (powerFinsupp t)=expMono v t.power := by
  rcases h with ⟨h0,h1⟩
  have H (i:Fin 19):take (powerFinsupp t) i=0 := by
    simp [take,powerFinsupp_apply,h0,h1]
  unfold normWeight expMono
  simp only [H,Nat.sub_zero,powerFinsupp_apply,h0,h1,pow_zero,mul_one]
lemma normLinear_expectedTerm_of_clean (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(c:ℚ)(t:ExpTerm 19 7)(h:cleanTerm t):
    normLinear v (expectedTerm θ c t)=(c:ℝ)*expTermValue v θ t := by
  rw [expectedTerm,normLinear_monomial,normWeight_clean v t h,expTermValue]
  ring
end Astra2.FivePathAOriginalNormalizedPolynomialV1
end

section
namespace Astra2.BenzenoidTwoAdjacent

open Matrix

/-- Literal four-by-four determinant expansion, used to authenticate the exact
    four-terminal Fourier gap table. -/
theorem det_four_literal (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M.det =
    M 0 0*(M 1 1*(M 2 2*M 3 3-M 2 3*M 3 2)-M 1 2*(M 2 1*M 3 3-M 2 3*M 3 1)+M 1 3*(M 2 1*M 3 2-M 2 2*M 3 1)) -
    M 0 1*(M 1 0*(M 2 2*M 3 3-M 2 3*M 3 2)-M 1 2*(M 2 0*M 3 3-M 2 3*M 3 0)+M 1 3*(M 2 0*M 3 2-M 2 2*M 3 0)) +
    M 0 2*(M 1 0*(M 2 1*M 3 3-M 2 3*M 3 1)-M 1 1*(M 2 0*M 3 3-M 2 3*M 3 0)+M 1 3*(M 2 0*M 3 1-M 2 1*M 3 0)) -
    M 0 3*(M 1 0*(M 2 1*M 3 2-M 2 2*M 3 1)-M 1 1*(M 2 0*M 3 2-M 2 2*M 3 0)+M 1 2*(M 2 0*M 3 1-M 2 1*M 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove] <;> ring


end Astra2.BenzenoidTwoAdjacent
end

section
namespace Astra2.BenzenoidTwoAdjacent
open Matrix
lemma fourier_page_0 (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    ((d1 * ((d2 * (((-1) * ((a + ((-1) * e)) ^ 2)) + (d3 * d4))) + ((J * (c * ((J * ((a + ((-1) * e)) * (c + g))) + (((-1) * J) * (c * d4))))) + (((-1) * J) * ((c + g) * ((J * (d3 * (c + g))) + (((-1) * J) * (c * (a + ((-1) * e)))))))))) + ((-1) * (d1 * ((d2 * ((d3 * d4) + ((-1) * ((a + ((-1) * (V * e))) * (a + ((-1) * (e * v))))))) + ((J * (c * ((J * ((a + ((-1) * (e * v))) * (c + (Y * g)))) + (((-1) * J) * (c * d4))))) + (((-1) * J) * ((c + (g * y)) * ((J * (d3 * (c + (Y * g)))) + (((-1) * J) * (c * (a + ((-1) * (V * e))))))))))))) = (((((2 * d1) * (e * (c ^ 2))) + ((((-1) * V) * (d1 * (e * (c ^ 2)))) + (((-1) * d1) * (e * (v * (c ^ 2)))))) + (((((-2) * a) * (c * (d1 * g))) + ((2 * a) * (d1 * (d2 * e)))) + (((2 * c) * (d1 * (d3 * g))) + ((2 * c) * (d1 * (e * g)))))) + (((((Y * a) * (c * (d1 * g))) + ((a * c) * (d1 * (g * y)))) + ((((-1) * (V * a)) * (d1 * (d2 * e))) + (((-1) * (Y * c)) * (d1 * (d3 * g))))) + (((((-1) * (a * d1)) * (d2 * (e * v))) + (((-1) * (c * d1)) * (d3 * (g * y)))) + ((((-1) * (V * c)) * ((d1 * e) * (g * y))) + (((-1) * (Y * c)) * ((d1 * e) * (g * v))))))) := by
  calc
    _ = (((((2 * d1) * (e * (c ^ 2))) + ((((-1) * V) * (d1 * (e * (c ^ 2)))) + (((-1) * d1) * (e * (v * (c ^ 2)))))) + (((((-2) * a) * (c * (d1 * g))) + ((2 * a) * (d1 * (d2 * e)))) + (((2 * c) * (d1 * (d3 * g))) + ((2 * c) * (d1 * (e * g)))))) + (((((Y * a) * (c * (d1 * g))) + ((a * c) * (d1 * (g * y)))) + ((((-1) * (V * a)) * (d1 * (d2 * e))) + (((-1) * (Y * c)) * (d1 * (d3 * g))))) + (((((-1) * (a * d1)) * (d2 * (e * v))) + (((-1) * (c * d1)) * (d3 * (g * y)))) + ((((-1) * (V * c)) * ((d1 * e) * (g * y))) + (((-1) * (Y * c)) * ((d1 * e) * (g * v))))))) + (((d1 * (d2 * (e ^ 2))) * (v*V-1)) + ((((d1 * d3) * ((J ^ 2) * (g ^ 2))) * (y*Y-1)) + (((((((-2) * d1) * (e * (c ^ 2))) + (((V * d1) * (e * (c ^ 2))) + ((d1 * e) * (v * (c ^ 2))))) + ((((-2) * c) * (d1 * (d3 * g))) + ((((-2) * c) * (d1 * (e * g))) + ((2 * a) * (c * (d1 * g)))))) + ((((Y * c) * (d1 * (d3 * g))) + (((c * d1) * (d3 * (g * y))) + (((-1) * (Y * a)) * (c * (d1 * g))))) + ((((-1) * (a * c)) * (d1 * (g * y))) + (((V * (c * d1)) * (e * (g * y))) + ((Y * (c * d1)) * (e * (g * v))))))) * (J^2+1)))) := by ring
    _ = _ := by
      simp only [hz,hv,hw,hy,hJ,sub_self,neg_add_cancel,zero_mul,mul_zero,add_zero,zero_add]

end Astra2.BenzenoidTwoAdjacent
end

section
namespace Astra2.BenzenoidTwoAdjacent
open Matrix
lemma fourier_page_1 (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    (((b + ((-1) * a)) * (((a + ((-1) * b)) * (((-1) * ((a + ((-1) * e)) ^ 2)) + (d3 * d4))) + ((J * (c * ((J * (c * (a + ((-1) * e)))) + (((-1) * J) * (d4 * (c + f)))))) + (((-1) * J) * ((c + g) * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * e)) * (c + f))))))))) + ((-1) * ((((-1) * a) + (b * z)) * (((a + ((-1) * (Z * b))) * ((d3 * d4) + ((-1) * ((a + ((-1) * (V * e))) * (a + ((-1) * (e * v))))))) + ((J * (c * ((J * (c * (a + ((-1) * (e * v))))) + (((-1) * J) * (d4 * (c + (W * f))))))) + (((-1) * J) * ((c + (g * y)) * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * (V * e))) * (c + (W * f)))))))))))) = ((((((((-2) * (b * (a ^ 3))) + ((-2) * (e * (a ^ 3)))) + ((V * (e * (a ^ 3))) + (Z * (b * (a ^ 3))))) + (((b * (d3 * (c ^ 2))) + (b * (d4 * (c ^ 2)))) + ((b * (z * (a ^ 3))) + (c * (f * (a ^ 2)))))) + ((((c * (g * (a ^ 2))) + (e * (v * (a ^ 3)))) + ((f * (g * (a ^ 2))) + (((-2) * a) * (b * (c ^ 2))))) + (((((-2) * a) * (b * (e ^ 2))) + (((-2) * a) * (e * (b ^ 2)))) + ((((-2) * a) * (e * (c ^ 2))) + ((2 * b) * (e * (c ^ 2))))))) + ((((((4 * b) * (e * (a ^ 2))) + ((V * a) * (e * (b ^ 2)))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (e ^ 2))))) + ((((a * b) * (z * (e ^ 2))) + ((a * e) * (v * (b ^ 2)))) + (((a * e) * (v * (c ^ 2))) + ((b * c) * (d3 * g))))) + (((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g)))) + (((((-1) * W) * (c * (f * (a ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + ((((((((-1) * a) * (c * (d3 * g))) + (((-1) * a) * (c * (d4 * f)))) + ((((-1) * a) * (c * (e * f))) + (((-1) * a) * (c * (e * g))))) + (((((-1) * a) * (e * (f * g))) + (((-1) * b) * (d3 * (z * (c ^ 2))))) + ((((-1) * b) * (d4 * (z * (c ^ 2)))) + (((-1) * c) * (g * (y * (a ^ 2))))))) + (((((2 * a) * (b * (d3 * d4))) + ((2 * a) * (b * (z * (c ^ 2))))) + (((W * a) * (c * (d4 * f))) + ((a * c) * (d3 * (g * y))))) + (((((-1) * (V * Z)) * (b * (e * (a ^ 2)))) + (((-1) * (V * b)) * (e * (z * (a ^ 2))))) + ((((-1) * (V * b)) * (e * (z * (c ^ 2)))) + (((-1) * (W * f)) * (g * (y * (a ^ 2)))))))) + (((((((-1) * (Z * a)) * (b * (d3 * d4))) + (((-1) * (Z * b)) * (e * (v * (a ^ 2))))) + ((((-1) * (a * b)) * (d3 * (d4 * z))) + (((-1) * (b * e)) * (v * (z * (a ^ 2)))))) + (((((-1) * (b * e)) * (v * (z * (c ^ 2)))) + ((V * (W * a)) * (c * (e * f)))) + (((V * (a * c)) * (e * (g * y))) + ((W * (a * b)) * (c * (f * z)))))) + (((((a * (b * c)) * (g * (y * z))) + (((-1) * (W * b)) * ((c * d4) * (f * z)))) + ((((-1) * (b * c)) * ((d3 * g) * (y * z))) + ((V * (W * a)) * ((e * f) * (g * y))))) + ((((W * (a * b)) * ((f * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((c * e) * (f * z)))) + (((((-1) * V) * (b * c)) * ((e * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((e * f) * (g * (y * z)))))))))) := by
  calc
    _ = ((((((((-2) * (b * (a ^ 3))) + ((-2) * (e * (a ^ 3)))) + ((V * (e * (a ^ 3))) + (Z * (b * (a ^ 3))))) + (((b * (d3 * (c ^ 2))) + (b * (d4 * (c ^ 2)))) + ((b * (z * (a ^ 3))) + (c * (f * (a ^ 2)))))) + ((((c * (g * (a ^ 2))) + (e * (v * (a ^ 3)))) + ((f * (g * (a ^ 2))) + (((-2) * a) * (b * (c ^ 2))))) + (((((-2) * a) * (b * (e ^ 2))) + (((-2) * a) * (e * (b ^ 2)))) + ((((-2) * a) * (e * (c ^ 2))) + ((2 * b) * (e * (c ^ 2))))))) + ((((((4 * b) * (e * (a ^ 2))) + ((V * a) * (e * (b ^ 2)))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (e ^ 2))))) + ((((a * b) * (z * (e ^ 2))) + ((a * e) * (v * (b ^ 2)))) + (((a * e) * (v * (c ^ 2))) + ((b * c) * (d3 * g))))) + (((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g)))) + (((((-1) * W) * (c * (f * (a ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + ((((((((-1) * a) * (c * (d3 * g))) + (((-1) * a) * (c * (d4 * f)))) + ((((-1) * a) * (c * (e * f))) + (((-1) * a) * (c * (e * g))))) + (((((-1) * a) * (e * (f * g))) + (((-1) * b) * (d3 * (z * (c ^ 2))))) + ((((-1) * b) * (d4 * (z * (c ^ 2)))) + (((-1) * c) * (g * (y * (a ^ 2))))))) + (((((2 * a) * (b * (d3 * d4))) + ((2 * a) * (b * (z * (c ^ 2))))) + (((W * a) * (c * (d4 * f))) + ((a * c) * (d3 * (g * y))))) + (((((-1) * (V * Z)) * (b * (e * (a ^ 2)))) + (((-1) * (V * b)) * (e * (z * (a ^ 2))))) + ((((-1) * (V * b)) * (e * (z * (c ^ 2)))) + (((-1) * (W * f)) * (g * (y * (a ^ 2)))))))) + (((((((-1) * (Z * a)) * (b * (d3 * d4))) + (((-1) * (Z * b)) * (e * (v * (a ^ 2))))) + ((((-1) * (a * b)) * (d3 * (d4 * z))) + (((-1) * (b * e)) * (v * (z * (a ^ 2)))))) + (((((-1) * (b * e)) * (v * (z * (c ^ 2)))) + ((V * (W * a)) * (c * (e * f)))) + (((V * (a * c)) * (e * (g * y))) + ((W * (a * b)) * (c * (f * z)))))) + (((((a * (b * c)) * (g * (y * z))) + (((-1) * (W * b)) * ((c * d4) * (f * z)))) + ((((-1) * (b * c)) * ((d3 * g) * (y * z))) + ((V * (W * a)) * ((e * f) * (g * y))))) + ((((W * (a * b)) * ((f * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((c * e) * (f * z)))) + (((((-1) * V) * (b * c)) * ((e * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((e * f) * (g * (y * z)))))))))) + ((((((-1) * ((a ^ 2) * (b ^ 2))) + (d3 * (d4 * (b ^ 2)))) + (((V * a) * (e * (b ^ 2))) + (((a * e) * (v * (b ^ 2))) + (((-1) * V) * (v * ((b ^ 2) * (e ^ 2))))))) * (z*Z-1)) + ((((((-1) * ((a ^ 2) * (e ^ 2))) + ((-1) * ((b ^ 2) * (e ^ 2)))) + (((Z * a) * (b * (e ^ 2))) + ((a * b) * (z * (e ^ 2))))) * (v*V-1)) + (((((((((-1) * b) * (d3 * (c ^ 2))) + (((-1) * b) * (d4 * (c ^ 2)))) + ((((-1) * c) * (f * (a ^ 2))) + ((((-1) * c) * (g * (a ^ 2))) + (((-1) * f) * (g * (a ^ 2)))))) + (((((-2) * b) * (e * (c ^ 2))) + (((2 * a) * (b * (c ^ 2))) + ((2 * a) * (e * (c ^ 2))))) + (((W * c) * (f * (a ^ 2))) + (((a * b) * (c * f)) + ((a * b) * (c * g)))))) + (((((a * b) * (f * g)) + ((a * c) * (d3 * g))) + (((a * c) * (d4 * f)) + (((a * c) * (e * f)) + ((a * c) * (e * g))))) + ((((a * e) * (f * g)) + (((b * d3) * (z * (c ^ 2))) + ((b * d4) * (z * (c ^ 2))))) + (((c * g) * (y * (a ^ 2))) + ((((-1) * V) * (a * (e * (c ^ 2)))) + (((-1) * a) * (e * (v * (c ^ 2))))))))) + (((((((-1) * b) * (c * (d3 * g))) + (((-1) * b) * (c * (d4 * f)))) + ((((-1) * b) * (c * (e * f))) + ((((-1) * b) * (c * (e * g))) + (((-1) * b) * (e * (f * g)))))) + (((((-2) * a) * (b * (z * (c ^ 2)))) + (((V * b) * (e * (z * (c ^ 2)))) + ((W * f) * (g * (y * (a ^ 2)))))) + (((b * e) * (v * (z * (c ^ 2)))) + ((((-1) * (W * a)) * (c * (d4 * f))) + (((-1) * (a * c)) * (d3 * (g * y))))))) + (((((W * (b * c)) * (d4 * (f * z))) + ((b * (c * d3)) * (g * (y * z)))) + ((((-1) * (V * W)) * ((a * c) * (e * f))) + ((((-1) * (V * a)) * ((c * e) * (g * y))) + (((-1) * (W * a)) * ((b * c) * (f * z)))))) + (((((-1) * (a * b)) * ((c * g) * (y * z))) + (((V * (W * b)) * ((c * e) * (f * z))) + ((V * (b * c)) * ((e * g) * (y * z))))) + (((((-1) * V) * (W * a)) * ((e * f) * (g * y))) + (((((-1) * W) * (a * b)) * ((f * g) * (y * z))) + (((V * W) * (b * e)) * ((f * g) * (y * z))))))))) * (J^2+1)))) := by ring
    _ = _ := by
      simp only [hz,hv,hw,hy,hJ,sub_self,neg_add_cancel,zero_mul,mul_zero,add_zero,zero_add]

end Astra2.BenzenoidTwoAdjacent
end

section
namespace Astra2.BenzenoidTwoAdjacent
open Matrix
lemma fourier_page_2 (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    ((J * ((c + (f * w)) * (((a + ((-1) * (Z * b))) * ((J * ((a + ((-1) * (e * v))) * (c + (Y * g)))) + (((-1) * J) * (c * d4)))) + (((-1) * (d2 * ((J * (c * (a + ((-1) * (e * v))))) + (((-1) * J) * (d4 * (c + (W * f))))))) + (((-1) * J) * ((c + (g * y)) * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + (W * f)) * (c + (Y * g))))))))))) + (((-1) * J) * ((c + f) * (((a + ((-1) * b)) * ((J * ((a + ((-1) * e)) * (c + g))) + (((-1) * J) * (c * d4)))) + (((-1) * (d2 * ((J * (c * (a + ((-1) * e)))) + (((-1) * J) * (d4 * (c + f)))))) + (((-1) * J) * ((c + g) * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + f) * (c + g))))))))))) = ((((((f * (c ^ 3)) + ((g * (c ^ 3)) + (b * (d4 * (c ^ 2))))) + (((b * (e * (c ^ 2))) + (c * (f * (a ^ 2)))) + ((c * (g * (a ^ 2))) + (d2 * (e * (c ^ 2)))))) + (((f * (g * (a ^ 2))) + ((((-1) * W) * (f * (c ^ 3))) + (((-1) * Y) * (g * (c ^ 3))))) + (((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2)))) + (((2 * c) * (f * (g ^ 2))) + ((2 * c) * (g * (f ^ 2))))))) + (((((3 * f) * (g * (c ^ 2))) + (((Z * a) * (b * (c ^ 2))) + ((a * e) * (v * (c ^ 2))))) + ((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g))))) + (((((c * d2) * (e * f)) + (((-1) * W) * (c * (f * (g ^ 2))))) + ((((-1) * Y) * (c * (g * (a ^ 2)))) + (((-1) * Y) * (c * (g * (f ^ 2)))))) + (((((-1) * Z) * (b * (d4 * (c ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + (((((((-1) * a) * (c * (d2 * f))) + ((((-1) * a) * (c * (d4 * f))) + (((-1) * a) * (c * (e * f))))) + (((((-1) * a) * (c * (e * g))) + (((-1) * a) * (e * (f * g)))) + ((((-1) * c) * (f * (w * (a ^ 2)))) + (((-1) * c) * (f * (w * (g ^ 2))))))) + ((((((-1) * c) * (g * (y * (f ^ 2)))) + (((-1) * d2) * (e * (v * (c ^ 2))))) + (((2 * c) * (d2 * (d4 * f))) + ((a * c) * (d2 * (f * w))))) + ((((a * c) * (d4 * (f * w))) + (((-1) * (W * Y)) * (f * (g * (c ^ 2))))) + ((((-1) * (W * c)) * (d2 * (d4 * f))) + (((-1) * (W * f)) * (g * (y * (c ^ 2)))))))) + ((((((-1) * (Y * f)) * (g * (w * (a ^ 2)))) + ((((-1) * (Y * f)) * (g * (w * (c ^ 2)))) + (((-1) * (Z * b)) * (e * (v * (c ^ 2)))))) + (((((-1) * (c * d2)) * (d4 * (f * w))) + ((Y * (Z * a)) * (b * (c * g)))) + (((Y * (a * c)) * (e * (g * v))) + ((Z * (a * b)) * (c * (f * w)))))) + (((((a * (c * e)) * (f * (v * w))) + (((-1) * (Z * b)) * ((c * d4) * (f * w)))) + ((((-1) * (c * d2)) * ((e * f) * (v * w))) + ((Y * (Z * a)) * ((b * f) * (g * w))))) + ((((Y * (a * e)) * ((f * g) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((c * e) * (g * v)))) + (((((-1) * Z) * (b * c)) * ((e * f) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((e * f) * (g * (v * w)))))))))) := by
  calc
    _ = ((((((f * (c ^ 3)) + ((g * (c ^ 3)) + (b * (d4 * (c ^ 2))))) + (((b * (e * (c ^ 2))) + (c * (f * (a ^ 2)))) + ((c * (g * (a ^ 2))) + (d2 * (e * (c ^ 2)))))) + (((f * (g * (a ^ 2))) + ((((-1) * W) * (f * (c ^ 3))) + (((-1) * Y) * (g * (c ^ 3))))) + (((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2)))) + (((2 * c) * (f * (g ^ 2))) + ((2 * c) * (g * (f ^ 2))))))) + (((((3 * f) * (g * (c ^ 2))) + (((Z * a) * (b * (c ^ 2))) + ((a * e) * (v * (c ^ 2))))) + ((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g))))) + (((((c * d2) * (e * f)) + (((-1) * W) * (c * (f * (g ^ 2))))) + ((((-1) * Y) * (c * (g * (a ^ 2)))) + (((-1) * Y) * (c * (g * (f ^ 2)))))) + (((((-1) * Z) * (b * (d4 * (c ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + (((((((-1) * a) * (c * (d2 * f))) + ((((-1) * a) * (c * (d4 * f))) + (((-1) * a) * (c * (e * f))))) + (((((-1) * a) * (c * (e * g))) + (((-1) * a) * (e * (f * g)))) + ((((-1) * c) * (f * (w * (a ^ 2)))) + (((-1) * c) * (f * (w * (g ^ 2))))))) + ((((((-1) * c) * (g * (y * (f ^ 2)))) + (((-1) * d2) * (e * (v * (c ^ 2))))) + (((2 * c) * (d2 * (d4 * f))) + ((a * c) * (d2 * (f * w))))) + ((((a * c) * (d4 * (f * w))) + (((-1) * (W * Y)) * (f * (g * (c ^ 2))))) + ((((-1) * (W * c)) * (d2 * (d4 * f))) + (((-1) * (W * f)) * (g * (y * (c ^ 2)))))))) + ((((((-1) * (Y * f)) * (g * (w * (a ^ 2)))) + ((((-1) * (Y * f)) * (g * (w * (c ^ 2)))) + (((-1) * (Z * b)) * (e * (v * (c ^ 2)))))) + (((((-1) * (c * d2)) * (d4 * (f * w))) + ((Y * (Z * a)) * (b * (c * g)))) + (((Y * (a * c)) * (e * (g * v))) + ((Z * (a * b)) * (c * (f * w)))))) + (((((a * (c * e)) * (f * (v * w))) + (((-1) * (Z * b)) * ((c * d4) * (f * w)))) + ((((-1) * (c * d2)) * ((e * f) * (v * w))) + ((Y * (Z * a)) * ((b * f) * (g * w))))) + ((((Y * (a * e)) * ((f * g) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((c * e) * (g * v)))) + (((((-1) * Z) * (b * c)) * ((e * f) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((e * f) * (g * (v * w)))))))))) + (((((((-1) * (J ^ 4)) * ((c ^ 2) * (f ^ 2))) + ((d2 * d4) * ((J ^ 2) * (f ^ 2)))) + ((((-1) * (Y * c)) * (g * ((J ^ 4) * (f ^ 2)))) + ((((-1) * (Y * y)) * ((J ^ 4) * ((f ^ 2) * (g ^ 2)))) + (((-1) * (c * g)) * (y * ((J ^ 4) * (f ^ 2))))))) * (w*W-1)) + (((((((-1) * (J ^ 4)) * ((c ^ 2) * (g ^ 2))) + (((-1) * (J ^ 4)) * ((f ^ 2) * (g ^ 2)))) + ((((-1) * (W * c)) * (f * ((J ^ 4) * (g ^ 2)))) + (((-1) * (c * f)) * (w * ((J ^ 4) * (g ^ 2)))))) * (y*Y-1)) + (((((((((-1) * (f * (c ^ 3))) + ((-1) * (g * (c ^ 3)))) + ((W * (f * (c ^ 3))) + (Y * (g * (c ^ 3))))) + (((a * (b * (c ^ 2))) + (a * (e * (c ^ 2)))) + ((f * ((J ^ 2) * (c ^ 3))) + ((g * ((J ^ 2) * (c ^ 3))) + (((-1) * b) * (d4 * (c ^ 2))))))) + ((((((-1) * b) * (e * (c ^ 2))) + (((-1) * c) * (f * (a ^ 2)))) + ((((-1) * c) * (g * (a ^ 2))) + (((-1) * d2) * (e * (c ^ 2))))) + (((((-1) * f) * (g * (a ^ 2))) + (((-3) * f) * (g * (c ^ 2)))) + ((((-2) * c) * (f * (g ^ 2))) + ((((-2) * c) * (g * (f ^ 2))) + ((W * c) * (f * (g ^ 2)))))))) + ((((((Y * c) * (g * (a ^ 2))) + ((Y * c) * (g * (f ^ 2)))) + (((Z * b) * (d4 * (c ^ 2))) + ((a * b) * (c * f)))) + ((((a * b) * (c * g)) + ((a * b) * (f * g))) + (((a * c) * (d2 * f)) + (((a * c) * (d4 * f)) + ((a * c) * (e * f)))))) + (((((a * c) * (e * g)) + ((a * e) * (f * g))) + (((c * f) * (w * (a ^ 2))) + ((c * f) * (w * (g ^ 2))))) + ((((c * g) * (y * (f ^ 2))) + ((d2 * e) * (v * (c ^ 2)))) + ((((-1) * W) * (f * ((J ^ 2) * (c ^ 3)))) + ((((-1) * Y) * (g * ((J ^ 2) * (c ^ 3)))) + (((-1) * Z) * (a * (b * (c ^ 2)))))))))) + ((((((((-1) * a) * (e * (v * (c ^ 2)))) + (((-1) * b) * (c * (d4 * f)))) + ((((-1) * b) * (c * (e * f))) + (((-1) * b) * (c * (e * g))))) + (((((-1) * b) * (e * (f * g))) + (((-1) * c) * (d2 * (e * f)))) + ((((-2) * c) * (d2 * (d4 * f))) + (((2 * c) * (f * ((J ^ 2) * (g ^ 2)))) + ((2 * c) * (g * ((J ^ 2) * (f ^ 2)))))))) + (((((3 * f) * (g * ((J ^ 2) * (c ^ 2)))) + ((W * Y) * (f * (g * (c ^ 2))))) + (((W * c) * (d2 * (d4 * f))) + ((W * f) * (g * (y * (c ^ 2)))))) + ((((Y * f) * (g * (w * (a ^ 2)))) + ((Y * f) * (g * (w * (c ^ 2))))) + (((Z * b) * (e * (v * (c ^ 2)))) + (((c * d2) * (d4 * (f * w))) + (((-1) * (W * c)) * (f * ((J ^ 2) * (g ^ 2))))))))) + (((((((-1) * (Y * c)) * (g * ((J ^ 2) * (f ^ 2)))) + (((-1) * (a * c)) * (d2 * (f * w)))) + ((((-1) * (a * c)) * (d4 * (f * w))) + (((-1) * (c * f)) * (w * ((J ^ 2) * (g ^ 2)))))) + (((((-1) * (c * g)) * (y * ((J ^ 2) * (f ^ 2)))) + ((Z * (b * c)) * (d4 * (f * w)))) + (((c * (d2 * e)) * (f * (v * w))) + ((((-1) * (W * Y)) * ((f * g) * ((J ^ 2) * (c ^ 2)))) + (((-1) * (W * f)) * ((g * y) * ((J ^ 2) * (c ^ 2)))))))) + ((((((-1) * (Y * Z)) * ((a * b) * (c * g))) + (((-1) * (Y * a)) * ((c * e) * (g * v)))) + ((((-1) * (Y * f)) * ((g * w) * ((J ^ 2) * (c ^ 2)))) + ((((-1) * (Z * a)) * ((b * c) * (f * w))) + (((-1) * (a * c)) * ((e * f) * (v * w)))))) + ((((Y * (Z * b)) * ((c * e) * (g * v))) + ((Z * (b * c)) * ((e * f) * (v * w)))) + (((((-1) * Y) * (Z * a)) * ((b * f) * (g * w))) + (((((-1) * Y) * (a * e)) * ((f * g) * (v * w))) + (((Y * Z) * (b * e)) * ((f * g) * (v * w)))))))))) * (J^2+1)))) := by ring
    _ = _ := by
      simp only [hz,hv,hw,hy,hJ,sub_self,neg_add_cancel,zero_mul,mul_zero,add_zero,zero_add]

end Astra2.BenzenoidTwoAdjacent
end

section
namespace Astra2.BenzenoidTwoAdjacent
open Matrix
lemma fourier_page_3 (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    ((J * (c * (((a + ((-1) * b)) * ((J * (d3 * (c + g))) + (((-1) * J) * (c * (a + ((-1) * e)))))) + (((-1) * (d2 * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * e)) * (c + f)))))) + (((-1) * J) * (c * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + f) * (c + g)))))))))) + (((-1) * J) * (c * (((a + ((-1) * (Z * b))) * ((J * (d3 * (c + (Y * g)))) + (((-1) * J) * (c * (a + ((-1) * (V * e))))))) + (((-1) * (d2 * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * (V * e))) * (c + (W * f))))))) + (((-1) * J) * (c * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + (W * f)) * (c + (Y * g)))))))))))) = ((((((-1) * (f * (c ^ 3))) + (((-1) * (g * (c ^ 3))) + (W * (f * (c ^ 3))))) + ((Y * (g * (c ^ 3))) + ((b * (d3 * (c ^ 2))) + (b * (e * (c ^ 2)))))) + (((d2 * (e * (c ^ 2))) + ((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2))))) + ((((-1) * f) * (g * (c ^ 2))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (c ^ 2))))))) + (((((b * c) * (d3 * g)) + (((c * d2) * (e * f)) + (((-1) * V) * (d2 * (e * (c ^ 2)))))) + ((((-1) * Z) * (b * (d3 * (c ^ 2)))) + ((((-1) * a) * (c * (d2 * f))) + (((-1) * a) * (c * (d3 * g)))))) + ((((W * Y) * (f * (g * (c ^ 2)))) + (((W * a) * (c * (d2 * f))) + ((Y * a) * (c * (d3 * g))))) + ((((-1) * (V * Z)) * (b * (e * (c ^ 2)))) + ((((-1) * (V * W)) * ((c * d2) * (e * f))) + (((-1) * (Y * Z)) * ((b * c) * (d3 * g)))))))) := by
  calc
    _ = ((((((-1) * (f * (c ^ 3))) + (((-1) * (g * (c ^ 3))) + (W * (f * (c ^ 3))))) + ((Y * (g * (c ^ 3))) + ((b * (d3 * (c ^ 2))) + (b * (e * (c ^ 2)))))) + (((d2 * (e * (c ^ 2))) + ((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2))))) + ((((-1) * f) * (g * (c ^ 2))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (c ^ 2))))))) + (((((b * c) * (d3 * g)) + (((c * d2) * (e * f)) + (((-1) * V) * (d2 * (e * (c ^ 2)))))) + ((((-1) * Z) * (b * (d3 * (c ^ 2)))) + ((((-1) * a) * (c * (d2 * f))) + (((-1) * a) * (c * (d3 * g)))))) + ((((W * Y) * (f * (g * (c ^ 2)))) + (((W * a) * (c * (d2 * f))) + ((Y * a) * (c * (d3 * g))))) + ((((-1) * (V * Z)) * (b * (e * (c ^ 2)))) + ((((-1) * (V * W)) * ((c * d2) * (e * f))) + (((-1) * (Y * Z)) * ((b * c) * (d3 * g)))))))) + ((((((f * (c ^ 3)) + ((g * (c ^ 3)) + (a * (b * (c ^ 2))))) + (((a * (e * (c ^ 2))) + (f * (g * (c ^ 2)))) + ((((-1) * W) * (f * (c ^ 3))) + (((-1) * Y) * (g * (c ^ 3)))))) + ((((((-1) * b) * (d3 * (c ^ 2))) + (((-1) * b) * (e * (c ^ 2)))) + ((((-1) * d2) * (e * (c ^ 2))) + (((-1) * f) * ((J ^ 2) * (c ^ 3))))) + (((((-1) * g) * ((J ^ 2) * (c ^ 3))) + ((V * d2) * (e * (c ^ 2)))) + (((W * f) * ((J ^ 2) * (c ^ 3))) + ((Y * g) * ((J ^ 2) * (c ^ 3))))))) + (((((Z * b) * (d3 * (c ^ 2))) + (((a * c) * (d2 * f)) + ((a * c) * (d3 * g)))) + (((((-1) * V) * (a * (e * (c ^ 2)))) + (((-1) * Z) * (a * (b * (c ^ 2))))) + ((((-1) * b) * (c * (d3 * g))) + (((-1) * c) * (d2 * (e * f)))))) + ((((((-1) * f) * (g * ((J ^ 2) * (c ^ 2)))) + ((V * Z) * (b * (e * (c ^ 2))))) + ((((-1) * (W * Y)) * (f * (g * (c ^ 2)))) + (((-1) * (W * a)) * (c * (d2 * f))))) + (((((-1) * (Y * a)) * (c * (d3 * g))) + ((V * (W * c)) * (d2 * (e * f)))) + (((W * (Y * f)) * (g * ((J ^ 2) * (c ^ 2)))) + ((Y * (Z * b)) * (c * (d3 * g)))))))) * (J^2+1)) := by ring
    _ = _ := by
      simp only [hz,hv,hw,hy,hJ,sub_self,neg_add_cancel,zero_mul,mul_zero,add_zero,zero_add]

end Astra2.BenzenoidTwoAdjacent
end

section
namespace Astra2.BenzenoidTwoAdjacent
open Matrix

/-- Join the independently checked four exact pages. -/
theorem four_terminal_fourier (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    (!![d1, a - b, -J * (c + f), -J * c;
      a - b, d2, -J * c, -J * (c + g);
      -J * (c + f), -J * c, d3, a - e;
      -J * c, -J * (c + g), a - e, d4] : Matrix (Fin 4) (Fin 4) ℂ).det -
    (!![d1, a - b * z, -J * (c + f * w), -J * c;
      -Z * b + a, d2, -J * c, -J * (c + g * y);
      -J * (W * f + c), -J * c, d3, a - e * v;
      -J * c, -J * (Y * g + c), -V * e + a, d4] : Matrix (Fin 4) (Fin 4) ℂ).det =
    (c * g * (a ^ 2 - a * d1 - a * d3 + d1 * d3 + f ^ 2)) * (2 - y - Y) +
    (f * g * (a ^ 2 + c ^ 2)) * (2 - Y * w - W * y) +
    (c * f * (a ^ 2 - a * d2 - a * d4 + d2 * d4 + g ^ 2)) * (2 - w - W) +
    (-c * e * g * (a - d1)) * (2 - Y * v - V * y) +
    (-e * (a ^ 3 + a * b ^ 2 + 2 * a * c ^ 2 - a * d1 * d2 - c ^ 2 * d1 - c ^ 2 * d2)) * (2 - v - V) +
    (-a * e * f * g) * (2 - Y * v * w - V * W * y) +
    (-c * e * f * (a - d2)) * (2 - v * w - V * W) +
    (b * c * e * f) * (2 - V * W * z - Z * v * w) +
    (b * e * f * g) * (2 - V * W * y * z - Y * Z * v * w) +
    (b * e * (a ^ 2 + c ^ 2)) * (2 - V * z - Z * v) +
    (b * c * e * g) * (2 - V * y * z - Y * Z * v) +
    (-b * c * f * (a - d4)) * (2 - W * z - Z * w) +
    (-a * b * f * g) * (2 - W * y * z - Y * Z * w) +
    (-b * (a ^ 3 + 2 * a * c ^ 2 - a * d3 * d4 + a * e ^ 2 - c ^ 2 * d3 - c ^ 2 * d4)) * (2 - z - Z) +
    (-b * c * g * (a - d3)) * (2 - y * z - Y * Z) +
    (b * e * (a ^ 2 + c ^ 2)) * (2 - v * z - V * Z) := by
  rw [det_four_literal,det_four_literal]
  change ( (d1)*((d2)*((d3)*(d4)-(a - e)*(a - e))-(-J * c)*((-J * c)*(d4)-(a - e)*(-J * (c + g)))+(-J * (c + g))*((-J * c)*(a - e)-(d3)*(-J * (c + g)))) - (a - b)*((a - b)*((d3)*(d4)-(a - e)*(a - e))-(-J * c)*((-J * (c + f))*(d4)-(a - e)*(-J * c))+(-J * (c + g))*((-J * (c + f))*(a - e)-(d3)*(-J * c))) + (-J * (c + f))*((a - b)*((-J * c)*(d4)-(a - e)*(-J * (c + g)))-(d2)*((-J * (c + f))*(d4)-(a - e)*(-J * c))+(-J * (c + g))*((-J * (c + f))*(-J * (c + g))-(-J * c)*(-J * c))) - (-J * c)*((a - b)*((-J * c)*(a - e)-(d3)*(-J * (c + g)))-(d2)*((-J * (c + f))*(a - e)-(d3)*(-J * c))+(-J * c)*((-J * (c + f))*(-J * (c + g))-(-J * c)*(-J * c)))) - ( (d1)*((d2)*((d3)*(d4)-(a - e * v)*(-V * e + a))-(-J * c)*((-J * c)*(d4)-(a - e * v)*(-J * (Y * g + c)))+(-J * (c + g * y))*((-J * c)*(-V * e + a)-(d3)*(-J * (Y * g + c)))) - (a - b * z)*((-Z * b + a)*((d3)*(d4)-(a - e * v)*(-V * e + a))-(-J * c)*((-J * (W * f + c))*(d4)-(a - e * v)*(-J * c))+(-J * (c + g * y))*((-J * (W * f + c))*(-V * e + a)-(d3)*(-J * c))) + (-J * (c + f * w))*((-Z * b + a)*((-J * c)*(d4)-(a - e * v)*(-J * (Y * g + c)))-(d2)*((-J * (W * f + c))*(d4)-(a - e * v)*(-J * c))+(-J * (c + g * y))*((-J * (W * f + c))*(-J * (Y * g + c))-(-J * c)*(-J * c))) - (-J * c)*((-Z * b + a)*((-J * c)*(-V * e + a)-(d3)*(-J * (Y * g + c)))-(d2)*((-J * (W * f + c))*(-V * e + a)-(d3)*(-J * c))+(-J * c)*((-J * (W * f + c))*(-J * (Y * g + c))-(-J * c)*(-J * c)))) = _
  calc
    _ = ((((d1 * ((d2 * (((-1) * ((a + ((-1) * e)) ^ 2)) + (d3 * d4))) + ((J * (c * ((J * ((a + ((-1) * e)) * (c + g))) + (((-1) * J) * (c * d4))))) + (((-1) * J) * ((c + g) * ((J * (d3 * (c + g))) + (((-1) * J) * (c * (a + ((-1) * e)))))))))) + ((-1) * (d1 * ((d2 * ((d3 * d4) + ((-1) * ((a + ((-1) * (V * e))) * (a + ((-1) * (e * v))))))) + ((J * (c * ((J * ((a + ((-1) * (e * v))) * (c + (Y * g)))) + (((-1) * J) * (c * d4))))) + (((-1) * J) * ((c + (g * y)) * ((J * (d3 * (c + (Y * g)))) + (((-1) * J) * (c * (a + ((-1) * (V * e))))))))))))) + (((b + ((-1) * a)) * (((a + ((-1) * b)) * (((-1) * ((a + ((-1) * e)) ^ 2)) + (d3 * d4))) + ((J * (c * ((J * (c * (a + ((-1) * e)))) + (((-1) * J) * (d4 * (c + f)))))) + (((-1) * J) * ((c + g) * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * e)) * (c + f))))))))) + ((-1) * ((((-1) * a) + (b * z)) * (((a + ((-1) * (Z * b))) * ((d3 * d4) + ((-1) * ((a + ((-1) * (V * e))) * (a + ((-1) * (e * v))))))) + ((J * (c * ((J * (c * (a + ((-1) * (e * v))))) + (((-1) * J) * (d4 * (c + (W * f))))))) + (((-1) * J) * ((c + (g * y)) * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * (V * e))) * (c + (W * f))))))))))))) + (((J * ((c + (f * w)) * (((a + ((-1) * (Z * b))) * ((J * ((a + ((-1) * (e * v))) * (c + (Y * g)))) + (((-1) * J) * (c * d4)))) + (((-1) * (d2 * ((J * (c * (a + ((-1) * (e * v))))) + (((-1) * J) * (d4 * (c + (W * f))))))) + (((-1) * J) * ((c + (g * y)) * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + (W * f)) * (c + (Y * g))))))))))) + (((-1) * J) * ((c + f) * (((a + ((-1) * b)) * ((J * ((a + ((-1) * e)) * (c + g))) + (((-1) * J) * (c * d4)))) + (((-1) * (d2 * ((J * (c * (a + ((-1) * e)))) + (((-1) * J) * (d4 * (c + f)))))) + (((-1) * J) * ((c + g) * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + f) * (c + g))))))))))) + ((J * (c * (((a + ((-1) * b)) * ((J * (d3 * (c + g))) + (((-1) * J) * (c * (a + ((-1) * e)))))) + (((-1) * (d2 * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * e)) * (c + f)))))) + (((-1) * J) * (c * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + f) * (c + g)))))))))) + (((-1) * J) * (c * (((a + ((-1) * (Z * b))) * ((J * (d3 * (c + (Y * g)))) + (((-1) * J) * (c * (a + ((-1) * (V * e))))))) + (((-1) * (d2 * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * (V * e))) * (c + (W * f))))))) + (((-1) * J) * (c * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + (W * f)) * (c + (Y * g)))))))))))))) := by ring
    _ = (((((((2 * d1) * (e * (c ^ 2))) + ((((-1) * V) * (d1 * (e * (c ^ 2)))) + (((-1) * d1) * (e * (v * (c ^ 2)))))) + (((((-2) * a) * (c * (d1 * g))) + ((2 * a) * (d1 * (d2 * e)))) + (((2 * c) * (d1 * (d3 * g))) + ((2 * c) * (d1 * (e * g)))))) + (((((Y * a) * (c * (d1 * g))) + ((a * c) * (d1 * (g * y)))) + ((((-1) * (V * a)) * (d1 * (d2 * e))) + (((-1) * (Y * c)) * (d1 * (d3 * g))))) + (((((-1) * (a * d1)) * (d2 * (e * v))) + (((-1) * (c * d1)) * (d3 * (g * y)))) + ((((-1) * (V * c)) * ((d1 * e) * (g * y))) + (((-1) * (Y * c)) * ((d1 * e) * (g * v))))))) + ((((((((-2) * (b * (a ^ 3))) + ((-2) * (e * (a ^ 3)))) + ((V * (e * (a ^ 3))) + (Z * (b * (a ^ 3))))) + (((b * (d3 * (c ^ 2))) + (b * (d4 * (c ^ 2)))) + ((b * (z * (a ^ 3))) + (c * (f * (a ^ 2)))))) + ((((c * (g * (a ^ 2))) + (e * (v * (a ^ 3)))) + ((f * (g * (a ^ 2))) + (((-2) * a) * (b * (c ^ 2))))) + (((((-2) * a) * (b * (e ^ 2))) + (((-2) * a) * (e * (b ^ 2)))) + ((((-2) * a) * (e * (c ^ 2))) + ((2 * b) * (e * (c ^ 2))))))) + ((((((4 * b) * (e * (a ^ 2))) + ((V * a) * (e * (b ^ 2)))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (e ^ 2))))) + ((((a * b) * (z * (e ^ 2))) + ((a * e) * (v * (b ^ 2)))) + (((a * e) * (v * (c ^ 2))) + ((b * c) * (d3 * g))))) + (((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g)))) + (((((-1) * W) * (c * (f * (a ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + ((((((((-1) * a) * (c * (d3 * g))) + (((-1) * a) * (c * (d4 * f)))) + ((((-1) * a) * (c * (e * f))) + (((-1) * a) * (c * (e * g))))) + (((((-1) * a) * (e * (f * g))) + (((-1) * b) * (d3 * (z * (c ^ 2))))) + ((((-1) * b) * (d4 * (z * (c ^ 2)))) + (((-1) * c) * (g * (y * (a ^ 2))))))) + (((((2 * a) * (b * (d3 * d4))) + ((2 * a) * (b * (z * (c ^ 2))))) + (((W * a) * (c * (d4 * f))) + ((a * c) * (d3 * (g * y))))) + (((((-1) * (V * Z)) * (b * (e * (a ^ 2)))) + (((-1) * (V * b)) * (e * (z * (a ^ 2))))) + ((((-1) * (V * b)) * (e * (z * (c ^ 2)))) + (((-1) * (W * f)) * (g * (y * (a ^ 2)))))))) + (((((((-1) * (Z * a)) * (b * (d3 * d4))) + (((-1) * (Z * b)) * (e * (v * (a ^ 2))))) + ((((-1) * (a * b)) * (d3 * (d4 * z))) + (((-1) * (b * e)) * (v * (z * (a ^ 2)))))) + (((((-1) * (b * e)) * (v * (z * (c ^ 2)))) + ((V * (W * a)) * (c * (e * f)))) + (((V * (a * c)) * (e * (g * y))) + ((W * (a * b)) * (c * (f * z)))))) + (((((a * (b * c)) * (g * (y * z))) + (((-1) * (W * b)) * ((c * d4) * (f * z)))) + ((((-1) * (b * c)) * ((d3 * g) * (y * z))) + ((V * (W * a)) * ((e * f) * (g * y))))) + ((((W * (a * b)) * ((f * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((c * e) * (f * z)))) + (((((-1) * V) * (b * c)) * ((e * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((e * f) * (g * (y * z))))))))))) + (((((((f * (c ^ 3)) + ((g * (c ^ 3)) + (b * (d4 * (c ^ 2))))) + (((b * (e * (c ^ 2))) + (c * (f * (a ^ 2)))) + ((c * (g * (a ^ 2))) + (d2 * (e * (c ^ 2)))))) + (((f * (g * (a ^ 2))) + ((((-1) * W) * (f * (c ^ 3))) + (((-1) * Y) * (g * (c ^ 3))))) + (((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2)))) + (((2 * c) * (f * (g ^ 2))) + ((2 * c) * (g * (f ^ 2))))))) + (((((3 * f) * (g * (c ^ 2))) + (((Z * a) * (b * (c ^ 2))) + ((a * e) * (v * (c ^ 2))))) + ((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g))))) + (((((c * d2) * (e * f)) + (((-1) * W) * (c * (f * (g ^ 2))))) + ((((-1) * Y) * (c * (g * (a ^ 2)))) + (((-1) * Y) * (c * (g * (f ^ 2)))))) + (((((-1) * Z) * (b * (d4 * (c ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + (((((((-1) * a) * (c * (d2 * f))) + ((((-1) * a) * (c * (d4 * f))) + (((-1) * a) * (c * (e * f))))) + (((((-1) * a) * (c * (e * g))) + (((-1) * a) * (e * (f * g)))) + ((((-1) * c) * (f * (w * (a ^ 2)))) + (((-1) * c) * (f * (w * (g ^ 2))))))) + ((((((-1) * c) * (g * (y * (f ^ 2)))) + (((-1) * d2) * (e * (v * (c ^ 2))))) + (((2 * c) * (d2 * (d4 * f))) + ((a * c) * (d2 * (f * w))))) + ((((a * c) * (d4 * (f * w))) + (((-1) * (W * Y)) * (f * (g * (c ^ 2))))) + ((((-1) * (W * c)) * (d2 * (d4 * f))) + (((-1) * (W * f)) * (g * (y * (c ^ 2)))))))) + ((((((-1) * (Y * f)) * (g * (w * (a ^ 2)))) + ((((-1) * (Y * f)) * (g * (w * (c ^ 2)))) + (((-1) * (Z * b)) * (e * (v * (c ^ 2)))))) + (((((-1) * (c * d2)) * (d4 * (f * w))) + ((Y * (Z * a)) * (b * (c * g)))) + (((Y * (a * c)) * (e * (g * v))) + ((Z * (a * b)) * (c * (f * w)))))) + (((((a * (c * e)) * (f * (v * w))) + (((-1) * (Z * b)) * ((c * d4) * (f * w)))) + ((((-1) * (c * d2)) * ((e * f) * (v * w))) + ((Y * (Z * a)) * ((b * f) * (g * w))))) + ((((Y * (a * e)) * ((f * g) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((c * e) * (g * v)))) + (((((-1) * Z) * (b * c)) * ((e * f) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((e * f) * (g * (v * w)))))))))) + ((((((-1) * (f * (c ^ 3))) + (((-1) * (g * (c ^ 3))) + (W * (f * (c ^ 3))))) + ((Y * (g * (c ^ 3))) + ((b * (d3 * (c ^ 2))) + (b * (e * (c ^ 2)))))) + (((d2 * (e * (c ^ 2))) + ((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2))))) + ((((-1) * f) * (g * (c ^ 2))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (c ^ 2))))))) + (((((b * c) * (d3 * g)) + (((c * d2) * (e * f)) + (((-1) * V) * (d2 * (e * (c ^ 2)))))) + ((((-1) * Z) * (b * (d3 * (c ^ 2)))) + ((((-1) * a) * (c * (d2 * f))) + (((-1) * a) * (c * (d3 * g)))))) + ((((W * Y) * (f * (g * (c ^ 2)))) + (((W * a) * (c * (d2 * f))) + ((Y * a) * (c * (d3 * g))))) + ((((-1) * (V * Z)) * (b * (e * (c ^ 2)))) + ((((-1) * (V * W)) * ((c * d2) * (e * f))) + (((-1) * (Y * Z)) * ((b * c) * (d3 * g)))))))))) := by
      rw [fourier_page_0 a b e c f g d1 d2 d3 d4 z Z v V w W y Y J hz hv hw hy hJ, fourier_page_1 a b e c f g d1 d2 d3 d4 z Z v V w W y Y J hz hv hw hy hJ, fourier_page_2 a b e c f g d1 d2 d3 d4 z Z v V w W y Y J hz hv hw hy hJ, fourier_page_3 a b e c f g d1 d2 d3 d4 z Z v V w W y Y J hz hv hw hy hJ]
    _ = _ := by ring

end Astra2.BenzenoidTwoAdjacent
end

section
namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior

noncomputable def phase (u : ℝ) : ℂ := Complex.exp ((u : ℂ)*Complex.I)
lemma phase_add (u v : ℝ) : phase (u+v)=phase u*phase v := by
  unfold phase
  rw [Complex.ofReal_add,add_mul,Complex.exp_add]
lemma phase_zero : phase 0=1 := by simp [phase]
lemma phase_unit (u : ℝ) : phase u*phase (-u)=1 := by
  rw [← phase_add,add_neg_cancel,phase_zero]
lemma phase_re (u : ℝ) : (phase u).re=Real.cos u := by simp [phase,Complex.exp_re,Complex.mul_re,Complex.mul_im]
lemma phase_im (u : ℝ) : (phase u).im=Real.sin u := by simp [phase,Complex.exp_im,Complex.mul_re,Complex.mul_im]
lemma phase_gap (u : ℝ) : (2:ℂ)-phase u-phase (-u)=((2*rgap u:ℝ):ℂ) := by
  apply Complex.ext
  · simp only [Complex.sub_re,Complex.re_ofNat,phase_re,Real.cos_neg,Complex.ofReal_re,rgap]
    ring
  · simp only [Complex.sub_im,Complex.im_ofNat,phase_im,Real.sin_neg,Complex.ofReal_im]
    ring

noncomputable def coreMatrix (a b e c f g d1 d2 d3 d4 φ ψ η ξ : ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
    !![(d1 : ℂ), (a : ℂ) - (b : ℂ) * phase (φ), -Complex.I * ((c : ℂ) + (f : ℂ) * phase (η)), -Complex.I * (c : ℂ);
      -phase (-φ) * (b : ℂ) + (a : ℂ), (d2 : ℂ), -Complex.I * (c : ℂ), -Complex.I * ((c : ℂ) + (g : ℂ) * phase (ξ));
      -Complex.I * (phase (-η) * (f : ℂ) + (c : ℂ)), -Complex.I * (c : ℂ), (d3 : ℂ), (a : ℂ) - (e : ℂ) * phase (ψ);
      -Complex.I * (c : ℂ), -Complex.I * (phase (-ξ) * (g : ℂ) + (c : ℂ)), -phase (-ψ) * (e : ℂ) + (a : ℂ), (d4 : ℂ)]

noncomputable def gapTable (a b e c f g d1 d2 d3 d4 φ ψ η ξ : ℝ) : ℝ :=
    (c * g * (a ^ 2 - a * d1 - a * d3 + d1 * d3 + f ^ 2)) * rgap (ξ) +
    (f * g * (a ^ 2 + c ^ 2)) * rgap (η - ξ) +
    (c * f * (a ^ 2 - a * d2 - a * d4 + d2 * d4 + g ^ 2)) * rgap (η) +
    (-c * e * g * (a - d1)) * rgap (-ξ + ψ) +
    (-e * (a ^ 3 + a * b ^ 2 + 2 * a * c ^ 2 - a * d1 * d2 - c ^ 2 * d1 - c ^ 2 * d2)) * rgap (ψ) +
    (-a * e * f * g) * rgap (η - ξ + ψ) +
    (-c * e * f * (a - d2)) * rgap (η + ψ) +
    (b * c * e * f) * rgap (-η + φ - ψ) +
    (b * e * f * g) * rgap (-η + ξ + φ - ψ) +
    (b * e * (a ^ 2 + c ^ 2)) * rgap (φ - ψ) +
    (b * c * e * g) * rgap (ξ + φ - ψ) +
    (-b * c * f * (a - d4)) * rgap (-η + φ) +
    (-a * b * f * g) * rgap (-η + ξ + φ) +
    (-b * (a ^ 3 + 2 * a * c ^ 2 - a * d3 * d4 + a * e ^ 2 - c ^ 2 * d3 - c ^ 2 * d4)) * rgap (φ) +
    (-b * c * g * (a - d3)) * rgap (ξ + φ) +
    (b * e * (a ^ 2 + c ^ 2)) * rgap (φ + ψ)

theorem four_terminal_real_gap (a b e c f g d1 d2 d3 d4 φ ψ η ξ : ℝ) :
    (coreMatrix a b e c f g d1 d2 d3 d4 0 0 0 0).det.re -
      (coreMatrix a b e c f g d1 d2 d3 d4 φ ψ η ξ).det.re =
    2*gapTable a b e c f g d1 d2 d3 d4 φ ψ η ξ := by
  have H := four_terminal_fourier (a:ℂ) (b:ℂ) (e:ℂ) (c:ℂ) (f:ℂ) (g:ℂ)
    (d1:ℂ) (d2:ℂ) (d3:ℂ) (d4:ℂ)
    (phase φ) (phase (-φ)) (phase ψ) (phase (-ψ))
    (phase η) (phase (-η)) (phase ξ) (phase (-ξ)) Complex.I
    (phase_unit φ) (phase_unit ψ) (phase_unit η) (phase_unit ξ) Complex.I_sq
  have h0 : (2:ℂ)-phase (ξ)-phase (-ξ) = ((2*rgap (ξ):ℝ):ℂ) := by
    exact phase_gap (ξ)
  have h1 : (2:ℂ)-phase (-ξ) * phase (η)-phase (-η) * phase (ξ) = ((2*rgap (η - ξ):ℝ):ℂ) := by
    rw [show phase (-ξ) * phase (η)=phase (η - ξ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-η) * phase (ξ)=phase (-(η - ξ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (η - ξ)
  have h2 : (2:ℂ)-phase (η)-phase (-η) = ((2*rgap (η):ℝ):ℂ) := by
    exact phase_gap (η)
  have h3 : (2:ℂ)-phase (-ξ) * phase (ψ)-phase (-ψ) * phase (ξ) = ((2*rgap (-ξ + ψ):ℝ):ℂ) := by
    rw [show phase (-ξ) * phase (ψ)=phase (-ξ + ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ψ) * phase (ξ)=phase (-(-ξ + ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-ξ + ψ)
  have h4 : (2:ℂ)-phase (ψ)-phase (-ψ) = ((2*rgap (ψ):ℝ):ℂ) := by
    exact phase_gap (ψ)
  have h5 : (2:ℂ)-phase (-ξ) * phase (ψ) * phase (η)-phase (-ψ) * phase (-η) * phase (ξ) = ((2*rgap (η - ξ + ψ):ℝ):ℂ) := by
    rw [show phase (-ξ) * phase (ψ) * phase (η)=phase (η - ξ + ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ψ) * phase (-η) * phase (ξ)=phase (-(η - ξ + ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (η - ξ + ψ)
  have h6 : (2:ℂ)-phase (ψ) * phase (η)-phase (-ψ) * phase (-η) = ((2*rgap (η + ψ):ℝ):ℂ) := by
    rw [show phase (ψ) * phase (η)=phase (η + ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ψ) * phase (-η)=phase (-(η + ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (η + ψ)
  have h7 : (2:ℂ)-phase (-ψ) * phase (-η) * phase (φ)-phase (-φ) * phase (ψ) * phase (η) = ((2*rgap (-η + φ - ψ):ℝ):ℂ) := by
    rw [show phase (-ψ) * phase (-η) * phase (φ)=phase (-η + φ - ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-φ) * phase (ψ) * phase (η)=phase (-(-η + φ - ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-η + φ - ψ)
  have h8 : (2:ℂ)-phase (-ψ) * phase (-η) * phase (ξ) * phase (φ)-phase (-ξ) * phase (-φ) * phase (ψ) * phase (η) = ((2*rgap (-η + ξ + φ - ψ):ℝ):ℂ) := by
    rw [show phase (-ψ) * phase (-η) * phase (ξ) * phase (φ)=phase (-η + ξ + φ - ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ξ) * phase (-φ) * phase (ψ) * phase (η)=phase (-(-η + ξ + φ - ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-η + ξ + φ - ψ)
  have h9 : (2:ℂ)-phase (-ψ) * phase (φ)-phase (-φ) * phase (ψ) = ((2*rgap (φ - ψ):ℝ):ℂ) := by
    rw [show phase (-ψ) * phase (φ)=phase (φ - ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-φ) * phase (ψ)=phase (-(φ - ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (φ - ψ)
  have h10 : (2:ℂ)-phase (-ψ) * phase (ξ) * phase (φ)-phase (-ξ) * phase (-φ) * phase (ψ) = ((2*rgap (ξ + φ - ψ):ℝ):ℂ) := by
    rw [show phase (-ψ) * phase (ξ) * phase (φ)=phase (ξ + φ - ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ξ) * phase (-φ) * phase (ψ)=phase (-(ξ + φ - ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (ξ + φ - ψ)
  have h11 : (2:ℂ)-phase (-η) * phase (φ)-phase (-φ) * phase (η) = ((2*rgap (-η + φ):ℝ):ℂ) := by
    rw [show phase (-η) * phase (φ)=phase (-η + φ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-φ) * phase (η)=phase (-(-η + φ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-η + φ)
  have h12 : (2:ℂ)-phase (-η) * phase (ξ) * phase (φ)-phase (-ξ) * phase (-φ) * phase (η) = ((2*rgap (-η + ξ + φ):ℝ):ℂ) := by
    rw [show phase (-η) * phase (ξ) * phase (φ)=phase (-η + ξ + φ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ξ) * phase (-φ) * phase (η)=phase (-(-η + ξ + φ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-η + ξ + φ)
  have h13 : (2:ℂ)-phase (φ)-phase (-φ) = ((2*rgap (φ):ℝ):ℂ) := by
    exact phase_gap (φ)
  have h14 : (2:ℂ)-phase (ξ) * phase (φ)-phase (-ξ) * phase (-φ) = ((2*rgap (ξ + φ):ℝ):ℂ) := by
    rw [show phase (ξ) * phase (φ)=phase (ξ + φ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ξ) * phase (-φ)=phase (-(ξ + φ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (ξ + φ)
  have h15 : (2:ℂ)-phase (ψ) * phase (φ)-phase (-ψ) * phase (-φ) = ((2*rgap (φ + ψ):ℝ):ℂ) := by
    rw [show phase (ψ) * phase (φ)=phase (φ + ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ψ) * phase (-φ)=phase (-(φ + ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (φ + ψ)
  rw [h0] at H
  rw [h1] at H
  rw [h2] at H
  rw [h3] at H
  rw [h4] at H
  rw [h5] at H
  rw [h6] at H
  rw [h7] at H
  rw [h8] at H
  rw [h9] at H
  rw [h10] at H
  rw [h11] at H
  rw [h12] at H
  rw [h13] at H
  rw [h14] at H
  rw [h15] at H
  have HH : (coreMatrix a b e c f g d1 d2 d3 d4 0 0 0 0).det -
      (coreMatrix a b e c f g d1 d2 d3 d4 φ ψ η ξ).det =
      ((2*gapTable a b e c f g d1 d2 d3 d4 φ ψ η ξ:ℝ):ℂ) := by
    convert H using 1
    · congr 1
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [coreMatrix,phase_zero] <;> ring
    · unfold gapTable
      push_cast
      ring
  simpa only [Complex.sub_re,Complex.ofReal_re] using congrArg Complex.re HH

end Astra2.BenzenoidTwoAdjacent
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators

lemma ExpTerm.ext {n m : ℕ} {a b : ExpTerm n m}
    (hp : ∀ i,a.power i=b.power i) (hq : ∀ i,a.phase i=b.phase i) : a=b := by
  cases a; cases b
  congr
  · exact funext hp
  · exact funext hq

instance {n m : ℕ} : DecidableEq (ExpTerm n m) := fun a b =>
  if h : (∀ i,a.power i=b.power i)∧(∀ i,a.phase i=b.phase i) then
    isTrue (ExpTerm.ext h.1 h.2)
  else isFalse (fun e=>h (by subst b; exact ⟨fun _=>rfl,fun _=>rfl⟩))

def expKeyZero (n m : ℕ) : ExpTerm n m := ⟨fun _=>0,fun _=>0⟩
def expKeyAdd {n m : ℕ} (a b : ExpTerm n m) : ExpTerm n m :=
  ⟨fun i=>a.power i+b.power i,fun i=>a.phase i+b.phase i⟩

/-- Gaussian integer coefficients track the physical imaginary diagonal/bond
factors exactly, without assuming the real determinant property. -/
structure ExpGaussian where
  re : ℤ
  im : ℤ
  deriving DecidableEq

def expGAdd (a b : ExpGaussian) : ExpGaussian := ⟨a.re+b.re,a.im+b.im⟩
def expGMul (a b : ExpGaussian) : ExpGaussian :=
  ⟨a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re⟩
def expGScale (a : ℤ) (b : ExpGaussian) : ExpGaussian := ⟨a*b.re,a*b.im⟩
def expGZero : ExpGaussian := ⟨0,0⟩

noncomputable def expGEval (a : ExpGaussian) : ℂ := (a.re:ℂ)+(a.im:ℂ)*Complex.I

lemma expGAdd_eval (a b : ExpGaussian) : expGEval (expGAdd a b)=expGEval a+expGEval b := by
  simp [expGEval,expGAdd]; ring
lemma expGMul_eval (a b : ExpGaussian) : expGEval (expGMul a b)=expGEval a*expGEval b := by
  simp [expGEval,expGMul]
  ring_nf
  rw [Complex.I_sq]
  ring
lemma expGScale_eval (a : ℤ) (b : ExpGaussian) : expGEval (expGScale a b)=(a:ℂ)*expGEval b := by
  simp [expGEval,expGScale]; ring

structure ExpRawTerm (n m : ℕ) where
  coeff : ExpGaussian
  key : ExpTerm n m
  deriving DecidableEq

def expRawOne (n m : ℕ) : ExpRawTerm n m := ⟨⟨1,0⟩,expKeyZero n m⟩
def expRawMul {n m : ℕ} (a b : ExpRawTerm n m) : ExpRawTerm n m :=
  ⟨expGMul a.coeff b.coeff,expKeyAdd a.key b.key⟩
def expRawScale {n m : ℕ} (c : ℤ) (a : ExpRawTerm n m) : ExpRawTerm n m :=
  ⟨expGScale c a.coeff,a.key⟩

noncomputable def expRawEval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (a : ExpRawTerm n m) : ℂ :=
  expGEval a.coeff*((expMono v a.key.power:ℝ):ℂ)*phase (expAngle θ a.key.phase)

lemma expRawOne_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) :
    expRawEval v θ (expRawOne n m)=1 := by
  simp [expRawEval,expRawOne,expGEval,expKeyZero,expMono,expAngle,phase_zero]

lemma expRawMul_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (a b : ExpRawTerm n m) :
    expRawEval v θ (expRawMul a b)=expRawEval v θ a*expRawEval v θ b := by
  simp only [expRawEval,expRawMul,expKeyAdd,expGMul_eval,expMono_add,expAngle_add,phase_add]
  push_cast
  ring

lemma expRawScale_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (c : ℤ) (a : ExpRawTerm n m) :
    expRawEval v θ (expRawScale c a)=(c:ℂ)*expRawEval v θ a := by
  simp only [expRawEval,expRawScale,expGScale_eval]
  ring

abbrev ExpRawPoly (n m : ℕ) := List (ExpRawTerm n m)

noncomputable def expRawSum {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (a : ExpRawPoly n m) : ℂ := (a.map (expRawEval v θ)).sum

lemma expRawSum_append {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (a b : ExpRawPoly n m) :
    expRawSum v θ (a++b)=expRawSum v θ a+expRawSum v θ b := by simp [expRawSum]

lemma expRawSum_perm {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) {a b : ExpRawPoly n m}
    (h : a.Perm b) : expRawSum v θ a=expRawSum v θ b := (h.map _).sum_eq

def expRawPolyMul {n m : ℕ} (a b : ExpRawPoly n m) : ExpRawPoly n m :=
  a.flatMap fun p=>b.map (expRawMul p)

lemma expRawSum_map_mul {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (a : ExpRawTerm n m) (b : ExpRawPoly n m) :
    expRawSum v θ (b.map (expRawMul a))=expRawEval v θ a*expRawSum v θ b := by
  induction b with
  | nil => simp [expRawSum]
  | cons p b ih =>
    change expRawEval v θ (expRawMul a p)+expRawSum v θ (b.map (expRawMul a))=
      expRawEval v θ a*(expRawEval v θ p+expRawSum v θ b)
    rw [expRawMul_eval,ih,mul_add]

lemma expRawPolyMul_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (a b : ExpRawPoly n m) :
    expRawSum v θ (expRawPolyMul a b)=expRawSum v θ a*expRawSum v θ b := by
  induction a with
  | nil => simp [expRawPolyMul,expRawSum]
  | cons p a ih =>
    change expRawSum v θ (b.map (expRawMul p)++expRawPolyMul a b)=_
    rw [expRawSum_append,expRawSum_map_mul,ih]
    simp [expRawSum,add_mul]

lemma expRawPolyScale_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (c : ℤ) (a : ExpRawPoly n m) :
    expRawSum v θ (a.map (expRawScale c))=(c:ℂ)*expRawSum v θ a := by
  induction a with
  | nil => simp [expRawSum]
  | cons p a ih =>
    change expRawEval v θ (expRawScale c p)+expRawSum v θ (a.map (expRawScale c))=
      (c:ℂ)*(expRawEval v θ p+expRawSum v θ a)
    rw [expRawScale_eval,ih,mul_add]

lemma expRawSum_flatten {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (a : List (ExpRawPoly n m)) :
    expRawSum v θ a.flatten=(a.map (expRawSum v θ)).sum := by
  induction a with
  | nil => rfl
  | cons p a ih => simp [List.flatten_cons,expRawSum_append,ih]

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open scoped BigOperators

/-- Little-endian radix 32 words, used for both nonnegative exponents
and degree-shifted angular exponents. The addition lemma proves exactly
when arithmetic addition is componentwise, rather than assuming it. -/
def expRadixEncode : (n : ℕ) → (Fin n→ℕ) → ℕ
  | 0,_ => 0
  | n+1,f => f 0+32*expRadixEncode n (fun j=>f j.succ)

def expRadixDigit : ℕ→ℕ→ℕ
  | a,0 => a%32
  | a,i+1 => expRadixDigit (a/32) i

def expRadixDecode (n a : ℕ) : Fin n→ℕ := fun i=>expRadixDigit a i.val

lemma expRadixEncode_add (n : ℕ) (a b : Fin n→ℕ) :
    expRadixEncode n (fun i=>a i+b i)=expRadixEncode n a+expRadixEncode n b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [expRadixEncode,ih]
    omega

lemma expRadixDecode_encode (n : ℕ) (a : Fin n→ℕ) (h : ∀ i,a i<32) :
    expRadixDecode n (expRadixEncode n a)=a := by
  induction n with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · change (a 0+32*expRadixEncode n (fun j=>a j.succ))%32=a 0
      have K:=h 0
      omega
    · change expRadixDigit ((a 0+32*expRadixEncode n (fun j=>a j.succ))/32) j.val=a j.succ
      have K:=h 0
      have D : (a 0+32*expRadixEncode n (fun j=>a j.succ))/32=
          expRadixEncode n (fun j=>a j.succ) := by omega
      rw [D]
      exact congrFun (ih (fun j=>a j.succ) (fun j=>h j.succ)) j

def expRadixFits (n a : ℕ) : Prop := expRadixEncode n (expRadixDecode n a)=a

lemma expRadixDecode_add (n a b : ℕ)
    (ha : expRadixFits n a) (hb : expRadixFits n b)
    (h : ∀ i,expRadixDecode n a i+expRadixDecode n b i<32) :
    expRadixDecode n (a+b)=fun i=>expRadixDecode n a i+expRadixDecode n b i := by
  have E := expRadixDecode_encode n (fun i=>expRadixDecode n a i+expRadixDecode n b i) h
  rw [expRadixEncode_add,ha,hb] at E
  exact E

lemma expRadixFits_add (n a b : ℕ)
    (ha : expRadixFits n a) (hb : expRadixFits n b)
    (h : ∀ i,expRadixDecode n a i+expRadixDecode n b i<32) :
    expRadixFits n (a+b) := by
  unfold expRadixFits
  rw [expRadixDecode_add n a b ha hb h,expRadixEncode_add,ha,hb]

lemma expRadixEncode_zero (n : ℕ) : expRadixEncode n (fun _=>0)=0 := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [expRadixEncode,ih]

lemma expRadixDecode_zero (n : ℕ) : expRadixDecode n 0=fun _=>0 := by
  have E := expRadixDecode_encode n (fun _=>0) (fun _=>by decide)
  rw [expRadixEncode_zero] at E
  exact E

lemma expRadixFits_zero (n : ℕ) : expRadixFits n 0 := by
  simp [expRadixFits,expRadixDecode_zero,expRadixEncode_zero]

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open scoped BigOperators

/-- Only compact integers in a computational term. At multiplication
degree d, each angle digit stores the actual exponent plus d. Thus
ordinary natural-word addition is signed-phase addition whenever the
proved digit bound is within the radix. -/
structure ExpRadixTerm where
  powerCode : ℕ
  angleCode : ℕ
  coeff : ExpGaussian
  deriving DecidableEq

abbrev ExpRadixPoly := List ExpRadixTerm

def expRadixRaw (n m d : ℕ) (a : ExpRadixTerm) : ExpRawTerm n m :=
  ⟨a.coeff,⟨expRadixDecode n a.powerCode,fun i=>(expRadixDecode m a.angleCode i:ℤ)-(d:ℤ)⟩⟩

def expRadixGood (n m d : ℕ) (a : ExpRadixTerm) : Prop :=
  expRadixFits n a.powerCode ∧ expRadixFits m a.angleCode ∧
  (∀ i,expRadixDecode n a.powerCode i≤2*d) ∧ (∀ i,expRadixDecode m a.angleCode i≤2*d)

def expRadixMul (a b : ExpRadixTerm) : ExpRadixTerm :=
  ⟨a.powerCode+b.powerCode,a.angleCode+b.angleCode,expGMul a.coeff b.coeff⟩

def expRadixScale (c : ℤ) (a : ExpRadixTerm) : ExpRadixTerm :=
  ⟨a.powerCode,a.angleCode,expGScale c a.coeff⟩

def expRadixOne : ExpRadixTerm := ⟨0,0,⟨1,0⟩⟩

lemma expRadixOne_good (n m : ℕ) : expRadixGood n m 0 expRadixOne := by
  simp [expRadixGood,expRadixOne,expRadixFits_zero,expRadixDecode_zero]

lemma expRadixScale_good (n m d : ℕ) (c : ℤ) (a : ExpRadixTerm)
    (h : expRadixGood n m d a) : expRadixGood n m d (expRadixScale c a) := h

lemma expRadixMul_key_add (n m aDegree bDegree : ℕ) (a b : ExpRadixTerm)
    (ha : expRadixGood n m aDegree a) (hb : expRadixGood n m bDegree b)
    (hd : aDegree+bDegree≤15) :
    expRadixDecode n (a.powerCode+b.powerCode)=(fun i=>expRadixDecode n a.powerCode i+expRadixDecode n b.powerCode i) ∧
    expRadixDecode m (a.angleCode+b.angleCode)=(fun i=>expRadixDecode m a.angleCode i+expRadixDecode m b.angleCode i) := by
  constructor
  · apply expRadixDecode_add n _ _ ha.1 hb.1
    intro i
    have H:=ha.2.2.1 i
    have J:=hb.2.2.1 i
    omega
  · apply expRadixDecode_add m _ _ ha.2.1 hb.2.1
    intro i
    have H:=ha.2.2.2 i
    have J:=hb.2.2.2 i
    omega

lemma expRadixMul_good (n m aDegree bDegree : ℕ) (a b : ExpRadixTerm)
    (ha : expRadixGood n m aDegree a) (hb : expRadixGood n m bDegree b)
    (hd : aDegree+bDegree≤15) :
    expRadixGood n m (aDegree+bDegree) (expRadixMul a b) := by
  have E:=expRadixMul_key_add n m aDegree bDegree a b ha hb hd
  refine ⟨?_,?_,?_,?_⟩
  · apply expRadixFits_add n _ _ ha.1 hb.1
    intro i
    have A:=ha.2.2.1 i; have B:=hb.2.2.1 i
    omega
  · apply expRadixFits_add m _ _ ha.2.1 hb.2.1
    intro i
    have A:=ha.2.2.2 i; have B:=hb.2.2.2 i
    omega
  · intro i
    change expRadixDecode n (a.powerCode+b.powerCode) i≤_
    rw [E.1]
    have A:=ha.2.2.1 i; have B:=hb.2.2.1 i
    dsimp only
    omega
  · intro i
    change expRadixDecode m (a.angleCode+b.angleCode) i≤_
    rw [E.2]
    have A:=ha.2.2.2 i; have B:=hb.2.2.2 i
    dsimp only
    omega

lemma expRadixMul_raw (n m aDegree bDegree : ℕ) (a b : ExpRadixTerm)
    (ha : expRadixGood n m aDegree a) (hb : expRadixGood n m bDegree b)
    (hd : aDegree+bDegree≤15) :
    expRadixRaw n m (aDegree+bDegree) (expRadixMul a b)=
      expRawMul (expRadixRaw n m aDegree a) (expRadixRaw n m bDegree b) := by
  have E:=expRadixMul_key_add n m aDegree bDegree a b ha hb hd
  unfold expRadixRaw expRawMul expRadixMul expKeyAdd
  congr 1
  apply ExpTerm.ext
  · intro i
    exact congrFun E.1 i
  · intro i
    dsimp only
    rw [E.2]
    push_cast
    ring

lemma expRadixScale_raw (n m d : ℕ) (c : ℤ) (a : ExpRadixTerm) :
    expRadixRaw n m d (expRadixScale c a)=expRawScale c (expRadixRaw n m d a) := rfl

lemma expRadixOne_raw (n m : ℕ) : expRadixRaw n m 0 expRadixOne=expRawOne n m := by
  simp [expRadixRaw,expRadixOne,expRadixDecode_zero,expRawOne,expKeyZero]

noncomputable def expRadixEval {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (a : ExpRadixTerm) : ℂ := expRawEval v θ (expRadixRaw n m d a)

lemma expRadixMul_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (aDegree bDegree : ℕ) (a b : ExpRadixTerm)
    (ha : expRadixGood n m aDegree a) (hb : expRadixGood n m bDegree b) (hd : aDegree+bDegree≤15) :
    expRadixEval (aDegree+bDegree) v θ (expRadixMul a b)=expRadixEval aDegree v θ a*expRadixEval bDegree v θ b := by
  unfold expRadixEval
  rw [expRadixMul_raw n m aDegree bDegree a b ha hb hd,expRawMul_eval]

lemma expRadixScale_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (d : ℕ) (c : ℤ) (a : ExpRadixTerm) :
    expRadixEval d v θ (expRadixScale c a)=(c:ℂ)*expRadixEval d v θ a := by
  unfold expRadixEval
  rw [expRadixScale_raw,expRawScale_eval]

lemma expRadixOne_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) :
    expRadixEval 0 v θ expRadixOne=1 := by
  unfold expRadixEval
  rw [expRadixOne_raw,expRawOne_eval]

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators

lemma starProd_append (v : Fin 16 → ℝ) (l r : List (Fin 16)) :
    starProd v (l++r)=starProd v l*starProd v r := by
  induction l with
  | nil => simp [starProd]
  | cons i l ih => simp [starProd,ih,mul_assoc]

lemma starProd_perm (v : Fin 16 → ℝ) {l r : List (Fin 16)} (h : l.Perm r) :
    starProd v l=starProd v r := by
  induction h with
  | nil => rfl
  | cons i h ih => simp [starProd,ih]
  | swap i j l => simp [starProd]; ring
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

def starPhaseCoeff (r : List (Fin 6 × ℤ)) (i : Fin 6) : ℤ :=
  ((r.filter fun p => p.1=i).map Prod.snd).sum

lemma starPhaseCoeff_append (l r : List (Fin 6 × ℤ)) (i : Fin 6) :
    starPhaseCoeff (l++r) i=starPhaseCoeff l i+starPhaseCoeff r i := by
  simp [starPhaseCoeff,List.filter_append,List.map_append,List.sum_append]

/-- Relation between literal signed angular words and their canonical
integer coefficient vector, useful as an independently checked
certificate normalization. -/
lemma starAngle_coeff_sum (θ : Fin 6 → ℝ) (r : List (Fin 6 × ℤ)) :
    starAngle θ r = ∑ i, (starPhaseCoeff r i:ℝ)*θ i := by
  induction r with
  | nil => simp [starAngle,starPhaseCoeff]
  | cons h r ih =>
    rcases h with ⟨j,k⟩
    have H (i : Fin 6) : starPhaseCoeff ((j,k)::r) i =
        (if j=i then k else 0)+starPhaseCoeff r i := by
      by_cases e : j=i <;> simp [starPhaseCoeff,e]
    rw [starAngle,ih]
    simp_rw [H,Int.cast_add,add_mul,Finset.sum_add_distrib]
    simp [Int.cast_ite,ite_mul,Finset.sum_ite_eq',eq_comm]

def starPhaseNorm (r : List (Fin 6 × ℤ)) : List (Fin 6 × ℤ) :=
  [(0,starPhaseCoeff r 0),(1,starPhaseCoeff r 1),(2,starPhaseCoeff r 2),
    (3,starPhaseCoeff r 3),(4,starPhaseCoeff r 4),(5,starPhaseCoeff r 5)]

lemma starPhaseNorm_coeff (r : List (Fin 6 × ℤ)) (i : Fin 6) :
    starPhaseCoeff (starPhaseNorm r) i=starPhaseCoeff r i := by
  fin_cases i <;> simp [starPhaseCoeff,starPhaseNorm]

lemma starAngle_norm (θ : Fin 6 → ℝ) (r : List (Fin 6 × ℤ)) :
    starAngle θ (starPhaseNorm r)=starAngle θ r := by
  rw [starAngle_coeff_sum,starAngle_coeff_sum]
  simp only [starPhaseNorm_coeff]

lemma starAngle_append (θ : Fin 6 → ℝ) (l r : List (Fin 6 × ℤ)) :
    starAngle θ (l++r)=starAngle θ l+starAngle θ r := by
  induction l with
  | nil => simp [starAngle]
  | cons h l ih =>
    rcases h with ⟨i,j⟩
    simp [starAngle,ih,add_assoc]

structure StarRawKey where
  scalar : List (Fin 16)
  angle : List (Fin 6 × ℤ)
  deriving DecidableEq

def starRawKeyCompare (a b : StarRawKey) : Ordering :=
  match compare a.scalar b.scalar with
  | .eq => compare (a.angle.map Prod.snd) (b.angle.map Prod.snd)
  | o => o

structure StarRawTerm where
  coeff : ℤ
  key : StarRawKey
  deriving DecidableEq

def starRawNorm (t : StarRawTerm) : StarRawTerm :=
  ⟨t.coeff,⟨t.key.scalar.mergeSort (fun a b => decide (a ≤ b)),starPhaseNorm t.key.angle⟩⟩

noncomputable def starRawEval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (t : StarRawTerm) : ℂ :=
  (t.coeff:ℂ)*((starProd v t.key.scalar:ℝ):ℂ)*phase (starAngle θ t.key.angle)

lemma starRawNorm_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (t : StarRawTerm) :
    starRawEval v θ (starRawNorm t)=starRawEval v θ t := by
  unfold starRawEval starRawNorm
  dsimp only
  rw [starProd_perm v (List.mergeSort_perm _ _),starAngle_norm]

def starRawMul (p q : StarRawTerm) : StarRawTerm :=
  ⟨p.coeff*q.coeff,⟨p.key.scalar++q.key.scalar,p.key.angle++q.key.angle⟩⟩

lemma starRawMul_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (p q : StarRawTerm) :
    starRawEval v θ (starRawMul p q)=starRawEval v θ p*starRawEval v θ q := by
  unfold starRawEval starRawMul
  dsimp only
  rw [starProd_append,starAngle_append,phase_add]
  push_cast
  ring

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

noncomputable def starRawSum (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) : List StarRawTerm → ℂ
  | [] => 0
  | a::r => starRawEval v θ a + starRawSum v θ r

lemma starRawSum_append (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (l r : List StarRawTerm) :
    starRawSum v θ (l++r)=starRawSum v θ l+starRawSum v θ r := by
  induction l with
  | nil => simp [starRawSum]
  | cons a l ih => simp [starRawSum,ih,add_assoc]

lemma starRawSum_perm (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) {l r : List StarRawTerm}
    (h : l.Perm r) : starRawSum v θ l=starRawSum v θ r := by
  induction h with
  | nil => rfl
  | cons i h ih => simp [starRawSum,ih]
  | swap i j l => simp [starRawSum]; ring
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

def starRawPolyMul (p q : List StarRawTerm) : List StarRawTerm :=
  p.flatMap fun a => q.map (starRawMul a)

lemma starRawSum_map_mul (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ)
    (a : StarRawTerm) (q : List StarRawTerm) :
    starRawSum v θ (q.map (starRawMul a))=starRawEval v θ a*starRawSum v θ q := by
  induction q with
  | nil => simp [starRawSum]
  | cons b q ih =>
    simp [starRawSum,starRawMul_eval,ih,mul_add]

lemma starRawPolyMul_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ)
    (p q : List StarRawTerm) :
    starRawSum v θ (starRawPolyMul p q)=starRawSum v θ p*starRawSum v θ q := by
  induction p with
  | nil => simp [starRawPolyMul,starRawSum]
  | cons a p ih =>
    change starRawSum v θ (q.map (starRawMul a) ++ starRawPolyMul p q) = _
    rw [starRawSum_append,starRawSum_map_mul,ih,starRawSum,add_mul]

lemma starRawSum_map_norm (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (p : List StarRawTerm) :
    starRawSum v θ (p.map starRawNorm)=starRawSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [starRawSum,starRawNorm_eval,ih]

/-- Add adjacent equal normalized keys, after exact finite sorting. -/
def starRawCollect : List StarRawTerm → List StarRawTerm
  | [] => []
  | a::r =>
    match starRawCollect r with
    | [] => [a]
    | b::q =>
      if a.key=b.key then ⟨a.coeff+b.coeff,a.key⟩::q else a::b::q

lemma starRawEval_join (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (a b : StarRawTerm)
    (h : a.key=b.key) :
    starRawEval v θ ⟨a.coeff+b.coeff,a.key⟩=starRawEval v θ a+starRawEval v θ b := by
  unfold starRawEval
  dsimp only
  rw [←h]
  push_cast
  ring

lemma starRawCollect_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (p : List StarRawTerm) :
    starRawSum v θ (starRawCollect p)=starRawSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [starRawSum,←ih]
    simp only [starRawCollect]
    cases hp : starRawCollect p with
    | nil => simp [starRawSum]
    | cons b q =>
      by_cases h : a.key=b.key
      · simp only [if_pos h,starRawSum]
        rw [starRawEval_join v θ a b h,add_assoc]
      · simp [h,starRawSum]

lemma starRawSum_filter_nonzero (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (p : List StarRawTerm) :
    starRawSum v θ (p.filter fun a => a.coeff≠0)=starRawSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have I : starRawSum v θ (p.filter fun a => !decide (a.coeff=0))=starRawSum v θ p := by
      simpa only [decide_not] using ih
    by_cases h : a.coeff=0
    · simp [h,starRawSum,I,starRawEval]
    · simp [h,starRawSum,I]

def starRawNormalize (p : List StarRawTerm) : List StarRawTerm :=
  (starRawCollect ((p.map starRawNorm).mergeSort fun a b => starRawKeyCompare a.key b.key != .gt)).filter
    (fun a => a.coeff≠0)

/-- Verified normalization of actual polynomial certificates; it is a
real algebraic theorem and the finite equality is checked separately
by kernel reduction. -/
theorem starRawNormalize_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (p : List StarRawTerm) :
    starRawSum v θ (starRawNormalize p)=starRawSum v θ p := by
  unfold starRawNormalize
  rw [starRawSum_filter_nonzero,starRawCollect_eval,
    starRawSum_perm v θ (List.mergeSort_perm _ _),starRawSum_map_norm]

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent

/-- Structurally recursive merge with explicit fuel, preserving every
term even if fuel is exhausted. This uses transparent kernel recursion
rather than the library's optimized well-founded sort. -/
def starMergeFuel {α : Type*} (cmp : α → α → Bool) : ℕ → List α → List α → List α
  | 0,l,r => l++r
  | _+1,[],r => r
  | _+1,l,[] => l
  | n+1,a::l,b::r =>
    if cmp a b then a::starMergeFuel cmp n l (b::r)
    else b::starMergeFuel cmp n (a::l) r

lemma starMergeFuel_perm {α : Type*} (cmp : α → α → Bool) (n : ℕ) (l r : List α) :
    (starMergeFuel cmp n l r).Perm (l++r) := by
  induction n generalizing l r with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => simp [starMergeFuel]
    | cons a l =>
      cases r with
      | nil => simp [starMergeFuel]
      | cons b r =>
        by_cases h : cmp a b
        · simp only [starMergeFuel,h,if_pos,List.cons_append]
          exact (ih l (b::r)).cons a
        · simp only [starMergeFuel,h,if_neg,List.cons_append]
          exact ((ih (a::l) r).cons b).trans List.perm_middle.symm

def starSortFuel {α : Type*} (cmp : α → α → Bool) : ℕ → List α → List α
  | 0,l => l
  | n+1,l =>
    if l.length≤1 then l
    else starMergeFuel cmp l.length (starSortFuel cmp n (l.take (l.length/2)))
      (starSortFuel cmp n (l.drop (l.length/2)))

lemma starSortFuel_perm {α : Type*} (cmp : α → α → Bool) (n : ℕ) (l : List α) :
    (starSortFuel cmp n l).Perm l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    by_cases h : l.length≤1
    · simp [starSortFuel,h]
    · rw [starSortFuel,if_neg h]
      exact (starMergeFuel_perm cmp _ _ _).trans (((ih _).append (ih _)).trans (by rw [List.take_append_drop]))

/-- Transparent scalar word and signed-key sorting. The proof of
preserved evaluation requires permutation only, not a completeness
claim for unbounded list normalization. -/
def starRawTransparentNorm (t : StarRawTerm) : StarRawTerm :=
  ⟨t.coeff,⟨starSortFuel (fun a b=>decide (a≤b)) t.key.scalar.length t.key.scalar,
    starPhaseNorm t.key.angle⟩⟩

lemma starRawTransparentNorm_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (t : StarRawTerm) :
    starRawEval v θ (starRawTransparentNorm t)=starRawEval v θ t := by
  unfold starRawTransparentNorm starRawEval
  dsimp only
  rw [starProd_perm v (starSortFuel_perm _ _ _),starAngle_norm]

lemma starRawSum_map_transparentNorm (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ)
    (p : List StarRawTerm) :
    starRawSum v θ (p.map starRawTransparentNorm)=starRawSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [starRawSum,starRawTransparentNorm_eval,ih]

def starRawTransparentNormalize (p : List StarRawTerm) : List StarRawTerm :=
  (starRawCollect (starSortFuel (fun a b=>starRawKeyCompare a.key b.key != .gt)
    p.length (p.map starRawTransparentNorm))).filter (fun a=>a.coeff≠0)

theorem starRawTransparentNormalize_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ)
    (p : List StarRawTerm) :
    starRawSum v θ (starRawTransparentNormalize p)=starRawSum v θ p := by
  unfold starRawTransparentNormalize
  rw [starRawSum_filter_nonzero,starRawCollect_eval,
    starRawSum_perm v θ (starSortFuel_perm _ _ _),starRawSum_map_transparentNorm]

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidScalarCertificate
open Matrix Astra2.BenzenoidFourAdjacent
open scoped Matrix BigOperators

def expRawKeyCompare {n m : ℕ} (a b : ExpTerm n m) : Ordering :=
  match compare (List.ofFn a.power) (List.ofFn b.power) with
  | .eq => compare (List.ofFn a.phase) (List.ofFn b.phase)
  | o=>o

def expRawCollect {n m : ℕ} : ExpRawPoly n m→ExpRawPoly n m
  | []=>[]
  | a::r=>match expRawCollect r with
    | []=>[a]
    | b::q=>if a.key=b.key then ⟨expGAdd a.coeff b.coeff,a.key⟩::q else a::b::q

lemma expRawEval_coeff_add {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (a b : ExpRawTerm n m) (h : a.key=b.key) :
    expRawEval v θ ⟨expGAdd a.coeff b.coeff,a.key⟩=expRawEval v θ a+expRawEval v θ b := by
  simp only [expRawEval,expGAdd_eval]
  rw [h]
  ring

lemma expRawCollect_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (p : ExpRawPoly n m) : expRawSum v θ (expRawCollect p)=expRawSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change expRawSum v θ (expRawCollect (a::p))=expRawEval v θ a+expRawSum v θ p
    rw [←ih]
    simp only [expRawCollect]
    cases hp : expRawCollect p with
    | nil => simp [expRawSum]
    | cons b q =>
      by_cases h : a.key=b.key
      · simp only [if_pos h,expRawSum,List.map_cons,List.sum_cons]
        rw [expRawEval_coeff_add v θ a b h,add_assoc]
      · simp [h,expRawSum]

lemma expRawSum_filter_nonzero {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (p : ExpRawPoly n m) : expRawSum v θ (p.filter fun a=>a.coeff≠expGZero)=expRawSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have E : (a::p).filter (fun t=>t.coeff≠expGZero)=
      if a.coeff=expGZero then p.filter (fun t=>t.coeff≠expGZero)
      else a::p.filter (fun t=>t.coeff≠expGZero) := by
      by_cases h : a.coeff=expGZero <;> simp [h]
    rw [E]
    by_cases h : a.coeff=expGZero
    · rw [if_pos h,ih]
      change expRawSum v θ p=expRawEval v θ a+expRawSum v θ p
      have Z : expRawEval v θ a=0 := by simp [expRawEval,h,expGZero,expGEval]
      rw [Z,zero_add]
    · rw [if_neg h]
      change expRawEval v θ a+expRawSum v θ (p.filter (fun t=>t.coeff≠expGZero))=
        expRawEval v θ a+expRawSum v θ p
      rw [ih]

def expRawNormalize {n m : ℕ} (p : ExpRawPoly n m) : ExpRawPoly n m :=
  (expRawCollect (starSortFuel (fun a b=>expRawKeyCompare a.key b.key != .gt) p.length p)).filter
    (fun a=>a.coeff≠expGZero)

theorem expRawNormalize_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (p : ExpRawPoly n m) : expRawSum v θ (expRawNormalize p)=expRawSum v θ p := by
  rw [expRawNormalize,expRawSum_filter_nonzero,expRawCollect_eval]
  exact expRawSum_perm v θ (starSortFuel_perm _ _ _)

/-- Genuine sparse row-zero Laplace expansion, now normalized at each
smaller minor. All complex coefficients and every physical monomial
have an exact arithmetic representation. -/
def expRawSparseDet {n m : ℕ} : (k : ℕ)→Matrix (Fin k) (Fin k) (ExpRawPoly n m)→ExpRawPoly n m
  | 0,_ => [expRawOne n m]
  | k+1,A=>expRawNormalize
      ((List.ofFn fun j : Fin (k+1)=>
        if A 0 j=[] then []
        else (expRawPolyMul (A 0 j) (expRawSparseDet k (A.submatrix Fin.succ j.succAbove))).map
          (expRawScale ((-1:ℤ)^j.val))).flatten)

noncomputable def expRawMatrixEval {n m k : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (A : Matrix (Fin k) (Fin k) (ExpRawPoly n m)) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j=>expRawSum v θ (A i j)

theorem expRawSparseDet_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (k : ℕ) (A : Matrix (Fin k) (Fin k) (ExpRawPoly n m)) :
    expRawSum v θ (expRawSparseDet k A)=(expRawMatrixEval v θ A).det := by
  induction k with
  | zero => simp [expRawSparseDet,expRawSum,expRawOne_eval]
  | succ k ih =>
    unfold expRawSparseDet
    rw [expRawNormalize_eval,expRawSum_flatten]
    simp only [List.map_ofFn,List.sum_ofFn,id_eq]
    rw [Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : A 0 j=[]
    · simp [h,expRawSum,expRawMatrixEval]
    · dsimp only [Function.comp_apply]
      rw [if_neg h,expRawPolyScale_eval,expRawPolyMul_eval,ih]
      have hM : expRawMatrixEval v θ (A.submatrix Fin.succ j.succAbove)=
        (expRawMatrixEval v θ A).submatrix Fin.succ j.succAbove := rfl
      rw [hM]
      change (((-1:ℤ)^j.val:ℤ):ℂ)*
          (expRawSum v θ (A 0 j)*((expRawMatrixEval v θ A).submatrix Fin.succ j.succAbove).det)=_
      push_cast
      simp only [expRawMatrixEval]
      ring

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidFourAdjacent
open scoped BigOperators

noncomputable def expRadixSum {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (p : ExpRadixPoly) : ℂ := (p.map (expRadixEval d v θ)).sum

def expRadixPolyGood (n m d : ℕ) (p : ExpRadixPoly) : Prop :=
  ∀ a∈p,expRadixGood n m d a

lemma expRadixSum_erase {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRadixPoly) :
    expRadixSum d v θ p=expRawSum v θ (p.map (expRadixRaw n m d)) := by
  simp only [expRadixSum,expRawSum,List.map_map]
  rfl

lemma expRadixSum_append {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ) (a b : ExpRadixPoly) :
    expRadixSum d v θ (a++b)=expRadixSum d v θ a+expRadixSum d v θ b := by simp [expRadixSum]

lemma expRadixSum_perm {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ)
    {a b : ExpRadixPoly} (h : a.Perm b) : expRadixSum d v θ a=expRadixSum d v θ b := (h.map _).sum_eq

lemma expRadixSum_flatten {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ) (a : List ExpRadixPoly) :
    expRadixSum d v θ a.flatten=(a.map (expRadixSum d v θ)).sum := by
  induction a with
  | nil=>rfl
  | cons p a ih=>simp [List.flatten_cons,expRadixSum_append,ih]

def expRadixPolyMul (a b : ExpRadixPoly) : ExpRadixPoly :=
  a.flatMap fun p=>b.map (expRadixMul p)

lemma expRadixPolyMul_good (n m aDegree bDegree : ℕ) (a b : ExpRadixPoly)
    (ha : expRadixPolyGood n m aDegree a) (hb : expRadixPolyGood n m bDegree b)
    (hd : aDegree+bDegree≤15) : expRadixPolyGood n m (aDegree+bDegree) (expRadixPolyMul a b) := by
  intro t ht
  simp only [expRadixPolyMul,List.mem_flatMap,List.mem_map] at ht
  obtain ⟨p,hp,q,hq,rfl⟩:=ht
  exact expRadixMul_good n m aDegree bDegree p q (ha p hp) (hb q hq) hd

lemma expRadixSum_map_mul {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (aDegree bDegree : ℕ)
    (a : ExpRadixTerm) (b : ExpRadixPoly) (ha : expRadixGood n m aDegree a)
    (hb : expRadixPolyGood n m bDegree b) (hd : aDegree+bDegree≤15) :
    expRadixSum (aDegree+bDegree) v θ (b.map (expRadixMul a))=expRadixEval aDegree v θ a*expRadixSum bDegree v θ b := by
  induction b with
  | nil=>simp [expRadixSum]
  | cons p b ih=>
    change expRadixEval (aDegree+bDegree) v θ (expRadixMul a p)+expRadixSum (aDegree+bDegree) v θ (b.map (expRadixMul a))=
      expRadixEval aDegree v θ a*(expRadixEval bDegree v θ p+expRadixSum bDegree v θ b)
    rw [expRadixMul_eval v θ aDegree bDegree a p ha (hb p (by simp)) hd,
      ih (fun q hq=>hb q (by simp [hq])),mul_add]

lemma expRadixPolyMul_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (aDegree bDegree : ℕ)
    (a b : ExpRadixPoly) (ha : expRadixPolyGood n m aDegree a) (hb : expRadixPolyGood n m bDegree b)
    (hd : aDegree+bDegree≤15) :
    expRadixSum (aDegree+bDegree) v θ (expRadixPolyMul a b)=expRadixSum aDegree v θ a*expRadixSum bDegree v θ b := by
  induction a with
  | nil=>simp [expRadixPolyMul,expRadixSum]
  | cons p a ih=>
    change expRadixSum (aDegree+bDegree) v θ (b.map (expRadixMul p)++expRadixPolyMul a b)=_
    rw [expRadixSum_append,expRadixSum_map_mul v θ aDegree bDegree p b (ha p (by simp)) hb hd,
      ih (fun q hq=>ha q (by simp [hq]))]
    simp [expRadixSum,add_mul]

lemma expRadixPolyScale_good (n m d : ℕ) (c : ℤ) (p : ExpRadixPoly)
    (h : expRadixPolyGood n m d p) : expRadixPolyGood n m d (p.map (expRadixScale c)) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
  exact expRadixScale_good n m d c b (h b hb)

lemma expRadixPolyScale_eval {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ) (c : ℤ) (a : ExpRadixPoly) :
    expRadixSum d v θ (a.map (expRadixScale c))=(c:ℂ)*expRadixSum d v θ a := by
  induction a with
  | nil=>simp [expRadixSum]
  | cons p a ih=>
    change expRadixEval d v θ (expRadixScale c p)+expRadixSum d v θ (a.map (expRadixScale c))=
      (c:ℂ)*(expRadixEval d v θ p+expRadixSum d v θ a)
    rw [expRadixScale_eval,ih,mul_add]

/-- Comparison and equality both use only compact exact natural words.
Identical words imply identical actual decoded keys, independently of
any bounds; the digit invariant is needed only for multiplication. -/
def expRadixKey (a : ExpRadixTerm) : ℕ×ℕ := (a.angleCode,a.powerCode)

def expRadixCollect : ExpRadixPoly→ExpRadixPoly
  | []=>[]
  | a::r=>match expRadixCollect r with
    | []=>[a]
    | b::q=>if expRadixKey a=expRadixKey b then
        ⟨a.powerCode,a.angleCode,expGAdd a.coeff b.coeff⟩::q
      else a::b::q

lemma expRadixCollect_eval {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRadixPoly) :
    expRadixSum d v θ (expRadixCollect p)=expRadixSum d v θ p := by
  induction p with
  | nil=>rfl
  | cons a p ih=>
    change expRadixSum d v θ (expRadixCollect (a::p))=expRadixEval d v θ a+expRadixSum d v θ p
    rw [←ih]
    simp only [expRadixCollect]
    cases hp : expRadixCollect p with
    | nil=>simp [expRadixSum]
    | cons b q=>
      by_cases h : expRadixKey a=expRadixKey b
      · have hk : (expRadixRaw n m d a).key=(expRadixRaw n m d b).key := by
          simp only [expRadixKey,Prod.mk.injEq] at h
          simp only [expRadixRaw,h.1,h.2]
        simp only [if_pos h,expRadixSum,List.map_cons,List.sum_cons,expRadixEval]
        have E := expRawEval_coeff_add v θ (expRadixRaw n m d a) (expRadixRaw n m d b) hk
        exact (congrArg (fun z=>z+(q.map (expRadixEval d v θ)).sum) E).trans (add_assoc _ _ _)
      · simp [h,expRadixSum]

lemma expRadixCollect_good (n m d : ℕ) (p : ExpRadixPoly) (h : expRadixPolyGood n m d p) :
    expRadixPolyGood n m d (expRadixCollect p) := by
  induction p with
  | nil=>exact h
  | cons a p ih=>
    have H:=ih (fun q hq=>h q (by simp [hq]))
    have A:=h a (by simp)
    simp only [expRadixCollect]
    cases hp : expRadixCollect p with
    | nil=>
      intro b hb
      simp only [List.mem_singleton] at hb
      simpa [hb] using A
    | cons b q=>
      rw [hp] at H
      change expRadixPolyGood n m d (if expRadixKey a=expRadixKey b then
        ⟨a.powerCode,a.angleCode,expGAdd a.coeff b.coeff⟩::q else a::b::q)
      by_cases K : expRadixKey a=expRadixKey b
      · rw [if_pos K]
        intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact A
        · exact H t (List.mem_cons_of_mem _ ht)
      · rw [if_neg K]
        intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact A
        · exact H t ht

lemma expRadixSum_filter_nonzero {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRadixPoly) :
    expRadixSum d v θ (p.filter fun a=>a.coeff≠expGZero)=expRadixSum d v θ p := by
  induction p with
  | nil=>rfl
  | cons a p ih=>
    have E : (a::p).filter (fun t=>t.coeff≠expGZero)=
      if a.coeff=expGZero then p.filter (fun t=>t.coeff≠expGZero)
      else a::p.filter (fun t=>t.coeff≠expGZero) := by
      by_cases h : a.coeff=expGZero <;> simp [h]
    rw [E]
    by_cases h : a.coeff=expGZero
    · rw [if_pos h,ih]
      change expRadixSum d v θ p=expRadixEval d v θ a+expRadixSum d v θ p
      have Z : expRadixEval d v θ a=0 := by simp [expRadixEval,expRawEval,expRadixRaw,h,expGZero,expGEval]
      rw [Z,zero_add]
    · rw [if_neg h]
      change expRadixEval d v θ a+expRadixSum d v θ (p.filter (fun t=>t.coeff≠expGZero))=
        expRadixEval d v θ a+expRadixSum d v θ p
      rw [ih]

def expRadixKeyLE (a b : ExpRadixTerm) : Bool :=
  if a.angleCode=b.angleCode then decide (a.powerCode≤b.powerCode) else decide (a.angleCode≤b.angleCode)

def expRadixNormalize (p : ExpRadixPoly) : ExpRadixPoly :=
  (expRadixCollect (starSortFuel expRadixKeyLE p.length p)).filter
    (fun a=>a.coeff≠expGZero)

theorem expRadixNormalize_eval {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRadixPoly) :
    expRadixSum d v θ (expRadixNormalize p)=expRadixSum d v θ p := by
  rw [expRadixNormalize,expRadixSum_filter_nonzero,expRadixCollect_eval]
  exact expRadixSum_perm d v θ (starSortFuel_perm _ _ _)

theorem expRadixNormalize_good (n m d : ℕ) (p : ExpRadixPoly) (h : expRadixPolyGood n m d p) :
    expRadixPolyGood n m d (expRadixNormalize p) := by
  intro a ha
  unfold expRadixNormalize at ha
  apply expRadixCollect_good n m d (starSortFuel expRadixKeyLE p.length p)
  · intro b hb
    exact h b ((starSortFuel_perm expRadixKeyLE p.length p).mem_iff.mp hb)
  · exact (List.mem_filter.mp ha).1

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Matrix
open scoped Matrix BigOperators

def expRadixExpand {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly)
    (i : Fin (k+1)) (C : Fin (k+1)→ExpRadixPoly) : ExpRadixPoly :=
  expRadixNormalize ((List.ofFn fun j : Fin (k+1)=>
    if A i j=[] then []
    else (expRadixPolyMul (C j) (A i j)).map (expRadixScale ((-1:ℤ)^(i.val+j.val)))).flatten)

def expRadixMatrixGood (n m k : ℕ) (A : Matrix (Fin k) (Fin k) ExpRadixPoly) : Prop :=
  ∀ i j,expRadixPolyGood n m 1 (A i j)

noncomputable def expRadixMatrixEval {n m k : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (A : Matrix (Fin k) (Fin k) ExpRadixPoly) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j=>expRadixSum 1 v θ (A i j)

lemma expRadixExpand_good {n m k : ℕ}
    (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly)
    (i : Fin (k+1)) (C : Fin (k+1)→ExpRadixPoly)
    (HA : expRadixMatrixGood n m (k+1) A) (HC : ∀ j,A i j≠[]→expRadixPolyGood n m k (C j))
    (hk : k+1≤15) : expRadixPolyGood n m (k+1) (expRadixExpand A i C) := by
  apply expRadixNormalize_good
  intro t ht
  obtain ⟨p,hp,ht⟩:=List.mem_flatten.mp ht
  obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hp
  by_cases h : A i j=[]
  · simp [h] at ht
  · rw [if_neg h] at ht
    exact expRadixPolyScale_good n m (k+1) _ _ (expRadixPolyMul_good n m k 1 _ _ (HC j h) (HA i j) hk) t ht

theorem expRadixExpand_eval {n m k : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly)
    (i : Fin (k+1)) (C : Fin (k+1)→ExpRadixPoly)
    (HA : expRadixMatrixGood n m (k+1) A)
    (HC : ∀ j,A i j≠[]→expRadixPolyGood n m k (C j))
    (H : ∀ j,A i j≠[]→expRadixSum k v θ (C j)=
      ((expRadixMatrixEval v θ A).submatrix i.succAbove j.succAbove).det)
    (hk : k+1≤15) : expRadixSum (k+1) v θ (expRadixExpand A i C)=(expRadixMatrixEval v θ A).det := by
  unfold expRadixExpand
  rw [expRadixNormalize_eval,expRadixSum_flatten]
  simp only [List.map_ofFn,List.sum_ofFn,id_eq]
  rw [Matrix.det_succ_row _ i]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : A i j=[]
  · simp [h,expRadixSum,expRadixMatrixEval]
  · dsimp only [Function.comp_apply]
    rw [if_neg h,expRadixPolyScale_eval,expRadixPolyMul_eval v θ k 1 _ _ (HC j h) (HA i j) hk,H j h]
    push_cast
    simp only [expRadixMatrixEval]
    ring

def expRadixRowScore {k : ℕ} (A : Matrix (Fin k) (Fin k) ExpRadixPoly) (i : Fin k) : ℕ×ℕ :=
  let e:=List.ofFn (A i)
  ((e.filter fun r=>r≠[]).length,(e.map List.length).sum)

def expRadixPickRow {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly) : Fin (k+1) :=
  (List.finRange (k+1)).foldl (fun i j=>if (expRadixRowScore A j).1<(expRadixRowScore A i).1 ∨
    ((expRadixRowScore A j).1=(expRadixRowScore A i).1 ∧ (expRadixRowScore A j).2<(expRadixRowScore A i).2) then j else i) 0

def expRadixSparseDet : (k : ℕ)→Matrix (Fin k) (Fin k) ExpRadixPoly→ExpRadixPoly
  | 0,_=>[expRadixOne]
  | k+1,A=>
    let i:=expRadixPickRow A
    expRadixExpand A i (fun j=>if A i j=[] then [] else expRadixSparseDet k (A.submatrix i.succAbove j.succAbove))

theorem expRadixSparseDet_correct {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (k : ℕ) (A : Matrix (Fin k) (Fin k) ExpRadixPoly) (HA : expRadixMatrixGood n m k A) (hk : k≤15) :
    expRadixPolyGood n m k (expRadixSparseDet k A) ∧ expRadixSum k v θ (expRadixSparseDet k A)=(expRadixMatrixEval v θ A).det := by
  induction k with
  | zero=>
    constructor
    · intro a ha
      simp only [expRadixSparseDet,List.mem_singleton] at ha
      subst a
      exact expRadixOne_good n m
    · simp [expRadixSparseDet,expRadixSum,expRadixOne_eval]
  | succ k ih =>
    let i:=expRadixPickRow A
    let C : Fin (k+1)→ExpRadixPoly := fun j=>if A i j=[] then [] else expRadixSparseDet k (A.submatrix i.succAbove j.succAbove)
    have H (j : Fin (k+1)) (h : A i j≠[]) :
        expRadixPolyGood n m k (C j) ∧ expRadixSum k v θ (C j)=((expRadixMatrixEval v θ A).submatrix i.succAbove j.succAbove).det := by
      dsimp only [C]
      rw [if_neg h]
      exact ih (A.submatrix i.succAbove j.succAbove) (fun u w=>HA (i.succAbove u) (j.succAbove w)) (by omega)
    change expRadixPolyGood n m (k+1) (expRadixExpand A i C) ∧ expRadixSum (k+1) v θ (expRadixExpand A i C)=(expRadixMatrixEval v θ A).det
    exact ⟨expRadixExpand_good A i C HA (fun j h=>(H j h).1) hk,
      expRadixExpand_eval v θ A i C HA (fun j h=>(H j h).1) (fun j h=>(H j h).2) hk⟩

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

def expPSDBase {n : ℕ} (k : Fin n→ℕ) (a b : Fin n) : Fin n→ℕ :=
  fun i=>k i-expSingle a 1 i-expSingle b 1 i

def expPSDStep {n m : ℕ} (a b s p : Fin n) (r : ExpRawTerm n m) : ExpRawPoly n m :=
  if 0<r.key.power a ∧ 0<r.key.power b then
    let base := expPSDBase r.key.power a b
    [⟨r.coeff,⟨fun i=>base i+expSingle p 1 i,r.key.phase⟩⟩,
     ⟨r.coeff,⟨fun i=>base i+expSingle s 2 i,r.key.phase⟩⟩]
  else [r]

lemma expPSDBase_eq {n : ℕ} (k : Fin n→ℕ) (a b : Fin n)
    (hab : a≠b) (ha : 0<k a) (hb : 0<k b) :
    k=(fun i=>(expPSDBase k a b i+expSingle a 1 i)+expSingle b 1 i) := by
  funext i
  by_cases hia : i=a
  · subst i; simp [expPSDBase,expSingle,hab] <;> omega
  · by_cases hib : i=b
    · subst i; simp [expPSDBase,expSingle,hab.symm] <;> omega
    · simp [expPSDBase,expSingle,hia,hib]

lemma expPSDStep_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (a b s p : Fin n) (hab : a≠b) (h : v a*v b=v p+(v s)^2)
    (r : ExpRawTerm n m) : expRawSum v θ (expPSDStep a b s p r)=expRawEval v θ r := by
  by_cases H : 0<r.key.power a ∧ 0<r.key.power b
  · have E := expPSDBase_eq r.key.power a b hab H.1 H.2
    have G : expMono v r.key.power=expMono v (expPSDBase r.key.power a b)*(v p+(v s)^2) := by
      conv_lhs=>rw [E]
      rw [expMono_add,expMono_add,expMono_single,expMono_single,pow_one,pow_one,mul_assoc,h]
    rw [expPSDStep,if_pos H]
    simp only [expRawSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,expRawEval,
      expMono_add,expMono_single,pow_one,G]
    push_cast
    ring
  · simp [expPSDStep,H,expRawSum]

def expPSDPolyStep {n m : ℕ} (a b s p : Fin n) (r : ExpRawPoly n m) : ExpRawPoly n m :=
  r.flatMap (expPSDStep a b s p)

lemma expPSDPolyStep_eval {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (a b s p : Fin n) (hab : a≠b) (h : v a*v b=v p+(v s)^2)
    (r : ExpRawPoly n m) : expRawSum v θ (expPSDPolyStep a b s p r)=expRawSum v θ r := by
  induction r with
  | nil => rfl
  | cons t r ih =>
    change expRawSum v θ (expPSDStep a b s p t++expPSDPolyStep a b s p r)=_
    rw [expRawSum_append,expPSDStep_eval v θ a b s p hab h,ih]
    rfl

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

noncomputable def expRawGap {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRawPoly n m) : ℂ :=
  expRawSum v 0 p-expRawSum v θ p

lemma expAngle_zero {m : ℕ} (q : Fin m→ℤ) : expAngle 0 q=0 := by simp [expAngle]

lemma expRawEval_re_pure {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (t : ExpRawTerm n m)
    (h : t.coeff.im=0) :
    (expRawEval v θ t).re=(t.coeff.re:ℝ)*expMono v t.key.power*Real.cos (expAngle θ t.key.phase) := by
  simp [expRawEval,expGEval,h,Complex.mul_re,Complex.mul_im,phase_re]

noncomputable def expRawGapTerm {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (t : ExpRawTerm n m) : ℝ :=
  (t.coeff.re:ℝ)*expTermValue v θ t.key

noncomputable def expRawGapSum {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRawPoly n m) : ℝ :=
  (p.map (expRawGapTerm v θ)).sum

theorem expRawGap_re_eq {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRawPoly n m)
    (h : ∀ a∈p,a.coeff.im=0) :
    (expRawGap v θ p).re=expRawGapSum v θ p := by
  induction p with
  | nil => simp [expRawGap,expRawSum,expRawGapSum]
  | cons a p ih =>
    have H := h a (by simp)
    have G := ih (fun t ht=>h t (List.mem_cons_of_mem _ ht))
    simp only [expRawGap,expRawSum,expRawGapSum,List.map_cons,List.sum_cons,Complex.sub_re,
      Complex.add_re,expRawEval_re_pure v 0 a H,expRawEval_re_pure v θ a H,expAngle_zero,
      Real.cos_zero,mul_one,expRawGapTerm,expTermValue,rgap] at G ⊢
    linear_combination G

def expRawCanonical {n m : ℕ} (t : ExpRawTerm n m) : ExpRawTerm n m :=
  let q := t.key.phase
  let r := fun i=> -q i
  ⟨t.coeff,⟨t.key.power,if compare (List.ofFn q) (List.ofFn r)=.lt then r else q⟩⟩

lemma expRawCanonical_gap_term {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (t : ExpRawTerm n m) :
    expRawGapTerm v θ (expRawCanonical t)=expRawGapTerm v θ t := by
  unfold expRawCanonical expRawGapTerm expTermValue
  dsimp only
  split
  · rw [expAngle_neg,rgap_neg]
  · rfl

theorem expRawCanonical_gap {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRawPoly n m) :
    expRawGapSum v θ (p.map expRawCanonical)=expRawGapSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change expRawGapTerm v θ (expRawCanonical a)+expRawGapSum v θ (p.map expRawCanonical)=_
    rw [expRawCanonical_gap_term,ih]
    rfl

def expRawNonconstant {n m : ℕ} (t : ExpRawTerm n m) : Prop := ∃ i,t.key.phase i≠0
instance {n m : ℕ} (t : ExpRawTerm n m) : Decidable (expRawNonconstant t) := by
  unfold expRawNonconstant; infer_instance

def expRawNonconstantTerms {n m : ℕ} (p : ExpRawPoly n m) : ExpRawPoly n m :=
  p.filter fun t=>decide (expRawNonconstant t)

lemma expRawGapTerm_constant {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (t : ExpRawTerm n m)
    (h : ¬expRawNonconstant t) : expRawGapTerm v θ t=0 := by
  have H (i : Fin m) : t.key.phase i=0 := by
    by_contra hn
    exact h ⟨i,hn⟩
  have E : expAngle θ t.key.phase=0 := by simp [expAngle,H]
  simp [expRawGapTerm,expTermValue,E,rgap]

theorem expRawNonconstant_gap {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRawPoly n m) :
    expRawGapSum v θ (expRawNonconstantTerms p)=expRawGapSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    by_cases h : expRawNonconstant a
    · simp [expRawNonconstantTerms,expRawGapSum,h] at ih ⊢
      rw [ih]
    · simp [expRawNonconstantTerms,expRawGapSum,h,expRawGapTerm_constant v θ a h] at ih ⊢
      exact ih

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Matrix Astra2.BenzenoidTwoAdjacent
open scoped Matrix BigOperators

noncomputable def expRadixGap {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ) (p : ExpRadixPoly) : ℂ :=
  expRadixSum d v (0 : Fin m→ℝ) p-expRadixSum d v θ p

def expRadixZeroPhase (m d : ℕ) : ℕ := expRadixEncode m (fun _=>d)

def expRadixNonconstant (m d : ℕ) (p : ExpRadixPoly) : ExpRadixPoly :=
  p.filter fun t=>t.angleCode≠expRadixZeroPhase m d

lemma expRadixZeroPhase_eval {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ) (a : ExpRadixTerm)
    (hd : d<32) (h : a.angleCode=expRadixZeroPhase m d) :
    expRadixEval d v (0 : Fin m→ℝ) a=expRadixEval d v θ a := by
  have E : (expRadixRaw n m d a).key.phase=fun _=>0 := by
    funext i
    change (expRadixDecode m a.angleCode i:ℤ)-(d:ℤ)=0
    rw [h,expRadixZeroPhase,expRadixDecode_encode m (fun _=>d) (fun _=>hd)]
    simp
  unfold expRadixEval
  simp [expRawEval,E,expAngle,phase_zero]

lemma expRadixGap_cons {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ) (a : ExpRadixTerm) (p : ExpRadixPoly) :
    expRadixGap d v θ (a::p)=expRadixEval d v (0 : Fin m→ℝ) a-expRadixEval d v θ a+expRadixGap d v θ p := by
  unfold expRadixGap expRadixSum
  simp only [List.map_cons,List.sum_cons]
  ring

theorem expRadixNonconstant_gap {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (p : ExpRadixPoly) (hd : d<32) : expRadixGap d v θ (expRadixNonconstant m d p)=expRadixGap d v θ p := by
  induction p with
  | nil=>rfl
  | cons a p ih=>
    have E : expRadixNonconstant m d (a::p)=if a.angleCode=expRadixZeroPhase m d then expRadixNonconstant m d p
      else a::expRadixNonconstant m d p := by
      by_cases h : a.angleCode=expRadixZeroPhase m d <;> simp [expRadixNonconstant,h]
    rw [E,expRadixGap_cons]
    by_cases h : a.angleCode=expRadixZeroPhase m d
    · rw [if_pos h,ih,expRadixZeroPhase_eval d v θ a hd h,sub_self,zero_add]
    · rw [if_neg h,expRadixGap_cons,ih]

/-- At the final row only, exact degree-shifted zero phase may be
omitted before numeric sorting and merging. -/
def expRadixExpandGap (m : ℕ) {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly)
    (i : Fin (k+1)) (C : Fin (k+1)→ExpRadixPoly) : ExpRadixPoly :=
  expRadixNormalize (expRadixNonconstant m (k+1) ((List.ofFn fun j : Fin (k+1)=>
    if A i j=[] then []
    else (expRadixPolyMul (C j) (A i j)).map (expRadixScale ((-1:ℤ)^(i.val+j.val)))).flatten))

lemma expRadixExpandGap_eq {n m k : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly)
    (i : Fin (k+1)) (C : Fin (k+1)→ExpRadixPoly) (hk : k+1<32) :
    expRadixGap (k+1) v θ (expRadixExpandGap m A i C)=expRadixGap (k+1) v θ (expRadixExpand A i C) := by
  unfold expRadixExpandGap expRadixExpand
  have norm (p : ExpRadixPoly) : expRadixGap (k+1) v θ (expRadixNormalize p)=expRadixGap (k+1) v θ p := by
    unfold expRadixGap
    rw [expRadixNormalize_eval,expRadixNormalize_eval]
  rw [norm,norm,expRadixNonconstant_gap _ v θ _ hk]

def expRadixRootGapPoly (m : ℕ) {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly) : ExpRadixPoly :=
  let i:=expRadixPickRow A
  expRadixExpandGap m A i (fun j=>if A i j=[] then [] else expRadixSparseDet k (A.submatrix i.succAbove j.succAbove))

theorem expRadixRootGapPoly_eval {n m k : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly)
    (HA : expRadixMatrixGood n m (k+1) A) (hk : k+1≤15) :
    expRadixGap (k+1) v θ (expRadixRootGapPoly m A)=
      (expRadixMatrixEval v (0 : Fin m→ℝ) A).det-(expRadixMatrixEval v θ A).det := by
  unfold expRadixRootGapPoly
  rw [expRadixExpandGap_eq v θ _ _ _ (by omega)]
  change expRadixGap (k+1) v θ (expRadixSparseDet (k+1) A)=_
  unfold expRadixGap
  rw [(expRadixSparseDet_correct v (0 : Fin m→ℝ) (k+1) A HA hk).2,
    (expRadixSparseDet_correct v θ (k+1) A HA hk).2]

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators
def pathACofactor10ReducedTerm {n m:ℕ}(a s:Fin n)(t:ExpTerm n m):ExpTerm n m :=
  ⟨fun i=>t.power i-(if i=a then 4 else if i=s then 1 else 0),t.phase⟩
lemma pathACofactor10ReducedTerm_scale {n m:ℕ}(v:Fin n→ℝ)(θ:Fin m→ℝ)(a s:Fin n)
    (has:a≠s)(t:ExpTerm n m)(ha:4≤t.power a)(hs:t.power s=1):
    (v a)^4*v s*expTermValue v θ (pathACofactor10ReducedTerm a s t)=expTermValue v θ t := by
  have E:(fun i=>((expSingle a 4 i+expSingle s 1 i)+(pathACofactor10ReducedTerm a s t).power i))=t.power := by
    funext i
    by_cases h:i=a
    · subst i; simp [expSingle,pathACofactor10ReducedTerm,has,Ne.symm has]; omega
    · by_cases j:i=s
      · subst i; simp [expSingle,pathACofactor10ReducedTerm,h,hs]
      · simp [expSingle,pathACofactor10ReducedTerm,h,j]
  unfold expTermValue
  rw [←E,expMono_add,expMono_add,expMono_single,expMono_single,pow_one]
  exact (mul_assoc ((v a)^4*v s) (expMono v (pathACofactor10ReducedTerm a s t).power)
    (rgap (expAngle θ t.phase))).symm
lemma pathACofactor10ReducedTerm_fits {n m:ℕ}(a s:Fin n)(t:ExpTerm n m)(h:∀ i,t.power i<32):
    ∀ i,(pathACofactor10ReducedTerm a s t).power i<32 := by
  intro i
  exact lt_of_le_of_lt (Nat.sub_le _ _) (h i)
def pathACofactor10PairRadix {n m:ℕ}(a s:Fin n)(sign coeff:ℤ)(t:ExpTerm n m):ExpRadixPoly :=
  let u:=pathACofactor10ReducedTerm a s t
  [⟨expRadixEncode n u.power,expRadixEncode m (fun i=>(10+t.phase i).toNat),⟨sign*coeff,0⟩⟩,
   ⟨expRadixEncode n u.power,expRadixEncode m (fun i=>(10-t.phase i).toNat),⟨sign*coeff,0⟩⟩]
lemma pathACofactor10PairRadix_positive_raw {n m:ℕ}(a s:Fin n)(sign coeff:ℤ)(t:ExpTerm n m)
    (h:∀ i,t.power i<32)(hq:∀ i,-1≤t.phase i ∧ t.phase i≤1):
    expRadixRaw n m 10 ⟨expRadixEncode n (pathACofactor10ReducedTerm a s t).power,
      expRadixEncode m (fun i=>(10+t.phase i).toNat),⟨sign*coeff,0⟩⟩=
      ⟨⟨sign*coeff,0⟩,pathACofactor10ReducedTerm a s t⟩ := by
  have P : ∀ i:Fin m,(10+t.phase i).toNat<32 := by
    intro i; have H:=hq i; omega
  change (⟨⟨sign*coeff,0⟩,⟨expRadixDecode n (expRadixEncode n (pathACofactor10ReducedTerm a s t).power),
    fun i=>(expRadixDecode m (expRadixEncode m (fun j=>(10+t.phase j).toNat)) i:ℤ)-10⟩⟩:ExpRawTerm n m)=_
  rw [expRadixDecode_encode _ _ (pathACofactor10ReducedTerm_fits a s t h),expRadixDecode_encode _ _ P]
  congr 1
  apply ExpTerm.ext
  · intro i; rfl
  · intro i; have H:=hq i; change ((10+t.phase i).toNat:ℤ)-10=t.phase i; omega
lemma pathACofactor10PairRadix_negative_raw {n m:ℕ}(a s:Fin n)(sign coeff:ℤ)(t:ExpTerm n m)
    (h:∀ i,t.power i<32)(hq:∀ i,-1≤t.phase i ∧ t.phase i≤1):
    expRadixRaw n m 10 ⟨expRadixEncode n (pathACofactor10ReducedTerm a s t).power,
      expRadixEncode m (fun i=>(10-t.phase i).toNat),⟨sign*coeff,0⟩⟩=
      ⟨⟨sign*coeff,0⟩,⟨(pathACofactor10ReducedTerm a s t).power,fun i=> -t.phase i⟩⟩ := by
  have P : ∀ i:Fin m,(10-t.phase i).toNat<32 := by
    intro i; have H:=hq i; omega
  change (⟨⟨sign*coeff,0⟩,⟨expRadixDecode n (expRadixEncode n (pathACofactor10ReducedTerm a s t).power),
    fun i=>(expRadixDecode m (expRadixEncode m (fun j=>(10-t.phase j).toNat)) i:ℤ)-10⟩⟩:ExpRawTerm n m)=_
  rw [expRadixDecode_encode _ _ (pathACofactor10ReducedTerm_fits a s t h),expRadixDecode_encode _ _ P]
  congr 1
  apply ExpTerm.ext
  · intro i; rfl
  · intro i; have H:=hq i; change ((10-t.phase i).toNat:ℤ)-10= -t.phase i; omega
lemma pathACofactor10RadixRawGap {n m:ℕ}(v:Fin n→ℝ)(θ:Fin m→ℝ)(p:ExpRadixPoly):
    expRadixGap 10 v θ p=expRawGap v θ (p.map (expRadixRaw n m 10)) := by
  unfold expRadixGap expRawGap
  rw [expRadixSum_erase,expRadixSum_erase]
theorem pathACofactor10PairRadix_gap {n m:ℕ}(v:Fin n→ℝ)(θ:Fin m→ℝ)(a s:Fin n)(sign coeff:ℤ)(t:ExpTerm n m)
    (h:∀ i,t.power i<32)(hq:∀ i,-1≤t.phase i ∧ t.phase i≤1):
    (expRadixGap 10 v θ (pathACofactor10PairRadix a s sign coeff t)).re=
      2*(sign:ℝ)*(coeff:ℝ)*expTermValue v θ (pathACofactor10ReducedTerm a s t) := by
  rw [pathACofactor10RadixRawGap]
  simp only [pathACofactor10PairRadix,List.map_cons,List.map_nil,
    pathACofactor10PairRadix_positive_raw a s sign coeff t h hq,pathACofactor10PairRadix_negative_raw a s sign coeff t h hq]
  rw [expRawGap_re_eq _ _ _ (by simp)]
  simp only [expRawGapSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    expRawGapTerm,expTermValue,pathACofactor10ReducedTerm,expAngle_neg,rgap_neg,Int.cast_mul]
  ring
def pathACofactor10ValidTerm {n m:ℕ}(a s:Fin n)(t:ExpTerm n m):Prop :=
  4≤t.power a ∧ t.power s=1 ∧ (∀ i,t.power i<32) ∧ (∀ i,-1≤t.phase i∧t.phase i≤1)
instance {n m:ℕ}(a s:Fin n)(t:ExpTerm n m):Decidable (pathACofactor10ValidTerm a s t) := by
  unfold pathACofactor10ValidTerm; infer_instance
lemma pathACofactor10RadixGap_append {n m:ℕ}(v:Fin n→ℝ)(θ:Fin m→ℝ)(p q:ExpRadixPoly):
    expRadixGap 10 v θ (p++q)=expRadixGap 10 v θ p+expRadixGap 10 v θ q := by
  simp only [expRadixGap,expRadixSum,List.map_append,List.sum_append]
  ring
lemma pathACofactor10RadixGap_normalize {n m:ℕ}(v:Fin n→ℝ)(θ:Fin m→ℝ)(p:ExpRadixPoly):
    expRadixGap 10 v θ (expRadixNormalize p)=expRadixGap 10 v θ p := by
  unfold expRadixGap
  rw [expRadixNormalize_eval,expRadixNormalize_eval]
lemma pathACofactor10PairRadix_flatMap_gap {n m:ℕ}(v:Fin n→ℝ)(θ:Fin m→ℝ)(a s:Fin n)(sign:ℤ)(l:ExpCosts)
    (t:ℕ→ExpTerm n m)(h:∀ p∈l,p.2.den=1∧pathACofactor10ValidTerm a s (t p.1)):
    (expRadixGap 10 v θ (l.flatMap fun p=>pathACofactor10PairRadix a s sign p.2.num (t p.1))).re=
      2*(sign:ℝ)*expCostsValue (fun i=>expTermValue v θ (pathACofactor10ReducedTerm a s (t i))) l := by
  induction l with
  | nil=>simp [expRadixGap,expRadixSum,expCostsValue]
  | cons p l ih=>
    have H:=h p (by simp)
    have G:=ih (fun q hp=>h q (List.mem_cons_of_mem _ hp))
    have R : (p.2.num:ℝ)=(p.2:ℝ) := by
      rw [Rat.cast_def,H.1,Nat.cast_one,div_one]
    rw [List.flatMap_cons,pathACofactor10RadixGap_append,Complex.add_re,
      pathACofactor10PairRadix_gap v θ a s sign p.2.num _ H.2.2.2.1 H.2.2.2.2,G,
      expCostsValue_cons,R]
    ring
lemma pathACofactor10ReducedCosts_scale {n m:ℕ}(v:Fin n→ℝ)(θ:Fin m→ℝ)(a s:Fin n)(has:a≠s)
    (l:ExpCosts)(t:ℕ→ExpTerm n m)(h:∀ p∈l,pathACofactor10ValidTerm a s (t p.1)):
    (v a)^4*v s*expCostsValue (fun i=>expTermValue v θ (pathACofactor10ReducedTerm a s (t i))) l=
      expCostsValue (fun i=>expTermValue v θ (t i)) l := by
  induction l with
  | nil=>simp [expCostsValue]
  | cons p l ih=>
    have H:=h p (by simp)
    have G:=ih (fun q hp=>h q (List.mem_cons_of_mem _ hp))
    rw [expCostsValue_cons,expCostsValue_cons,mul_add,G]
    have E:=pathACofactor10ReducedTerm_scale v θ a s has (t p.1) H.1 H.2.1
    linear_combination (p.2:ℝ)*E
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate

abbrev PathAPackedTerm := ℕ×ℕ×ℕ
def pathAUnpack (r : PathAPackedTerm) : ExpTerm 19 7 :=
  ⟨fun i=>r.1 / 32^i.val % 32, fun i=>(Int.ofNat (r.2.1 / 3^i.val % 3))-1⟩
def pathALower : List (Fin 19×Fin 19) := [(1,3),(2,3),(4,6),(5,6),(8,10),(9,10),(11,13),(12,13),(14,16),(15,16)]
def pathACap (i : Fin 19) : ℚ := if i=3∨i=10 then 1/2 else 1
def pathAUnbounded : Fin 19 := 0

def pathACone (v : Fin 19→ℝ) (hn : ∀ i,0≤v i)
    (hl : ∀ p∈pathALower,(v p.2)^2≤v p.1)
    (hc : ∀ i,i≠pathAUnbounded→v i≤(pathACap i:ℝ)) : ExpCone 19 :=
  ⟨v,pathALower,pathACap,pathAUnbounded,hn,hl,hc⟩
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pathASecondSlackRemainingPos : List PathAPackedTerm := [(1276625702406536555908825101,1336,1), (1276625702406536555908825103,1336,2), (1276625702406536555942379535,1336,1), (1276625702406536555942379537,1336,1)]
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate

/-- Standalone purely integer data kernel for the same degree-shifted
radix determinant algorithm. It needs no real/complex analytic imports.
The separately checked bridge identifies these computations with the
mathematically proved radix determinant, rather than assuming a native
result. -/
structure PureRadixTerm where
  powerCode : ℕ
  angleCode : ℕ
  re : ℤ
  im : ℤ
  deriving DecidableEq

abbrev PureRadixPoly := List PureRadixTerm
abbrev PureRadixMatrix (k : ℕ) := Fin k→Fin k→PureRadixPoly

def pureRadixMul (a b : PureRadixTerm) : PureRadixTerm :=
  ⟨a.powerCode+b.powerCode,a.angleCode+b.angleCode,a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re⟩

def pureRadixScale (c : ℤ) (a : PureRadixTerm) : PureRadixTerm :=
  ⟨a.powerCode,a.angleCode,c*a.re,c*a.im⟩

def pureRadixOne : PureRadixTerm := ⟨0,0,1,0⟩

def pureRadixKey (a : PureRadixTerm) : ℕ×ℕ := (a.angleCode,a.powerCode)

def pureRadixKeyLE (a b : PureRadixTerm) : Bool :=
  if a.angleCode=b.angleCode then decide (a.powerCode≤b.powerCode) else decide (a.angleCode≤b.angleCode)

def pureRadixMergeFuel {α : Type*} (cmp : α→α→Bool) : ℕ→List α→List α→List α
  | 0,l,r=>l++r
  | _+1,[],r=>r
  | _+1,l,[]=>l
  | n+1,a::l,b::r=>if cmp a b then a::pureRadixMergeFuel cmp n l (b::r)
    else b::pureRadixMergeFuel cmp n (a::l) r

def pureRadixSortFuel {α : Type*} (cmp : α→α→Bool) : ℕ→List α→List α
  | 0,l=>l
  | n+1,l=>if l.length≤1 then l else
    pureRadixMergeFuel cmp l.length (pureRadixSortFuel cmp n (l.take (l.length/2)))
      (pureRadixSortFuel cmp n (l.drop (l.length/2)))

def pureRadixCollect : PureRadixPoly→PureRadixPoly
  | []=>[]
  | a::r=>match pureRadixCollect r with
    | []=>[a]
    | b::q=>if pureRadixKey a=pureRadixKey b then
        ⟨a.powerCode,a.angleCode,a.re+b.re,a.im+b.im⟩::q
      else a::b::q

def pureRadixNormalize (p : PureRadixPoly) : PureRadixPoly :=
  (pureRadixCollect (pureRadixSortFuel pureRadixKeyLE p.length p)).filter
    (fun a=>a.re≠0∨a.im≠0)

def pureRadixPolyMul (a b : PureRadixPoly) : PureRadixPoly :=
  a.flatMap fun p=>b.map (pureRadixMul p)

def pureRadixRowScore {k : ℕ} (A : PureRadixMatrix k) (i : Fin k) : ℕ×ℕ :=
  let e:=List.ofFn (A i)
  ((e.filter fun r=>r≠[]).length,(e.map List.length).sum)

def pureRadixPickRow {k : ℕ} (A : PureRadixMatrix (k+1)) : Fin (k+1) :=
  (List.finRange (k+1)).foldl (fun i j=>if (pureRadixRowScore A j).1<(pureRadixRowScore A i).1 ∨
    ((pureRadixRowScore A j).1=(pureRadixRowScore A i).1 ∧ (pureRadixRowScore A j).2<(pureRadixRowScore A i).2) then j else i) 0

def pureRadixExpand {k : ℕ} (A : PureRadixMatrix (k+1)) (i : Fin (k+1))
    (C : Fin (k+1)→PureRadixPoly) : PureRadixPoly :=
  pureRadixNormalize ((List.ofFn fun j : Fin (k+1)=>
    if A i j=[] then []
    else (pureRadixPolyMul (C j) (A i j)).map (pureRadixScale ((-1:ℤ)^(i.val+j.val)))).flatten)

def pureRadixSparseDet : (k : ℕ)→PureRadixMatrix k→PureRadixPoly
  | 0,_=>[pureRadixOne]
  | k+1,A=>
    let i:=pureRadixPickRow A
    pureRadixExpand A i (fun j=>if A i j=[] then [] else
      pureRadixSparseDet k (fun u v=>A (i.succAbove u) (j.succAbove v)))

def pureRadixZeroPhase (d : ℕ) : ℕ→ℕ
  | 0=>0
  | m+1=>d+32*pureRadixZeroPhase d m

def pureRadixNonconstant (m d : ℕ) (p : PureRadixPoly) : PureRadixPoly :=
  p.filter fun a=>a.angleCode≠pureRadixZeroPhase d m

def pureRadixExpandGap (m : ℕ) {k : ℕ} (A : PureRadixMatrix (k+1)) (i : Fin (k+1))
    (C : Fin (k+1)→PureRadixPoly) : PureRadixPoly :=
  pureRadixNormalize (pureRadixNonconstant m (k+1) ((List.ofFn fun j : Fin (k+1)=>
    if A i j=[] then []
    else (pureRadixPolyMul (C j) (A i j)).map (pureRadixScale ((-1:ℤ)^(i.val+j.val)))).flatten))

def pureRadixRootGapPoly (m : ℕ) {k : ℕ} (A : PureRadixMatrix (k+1)) : PureRadixPoly :=
  let i:=pureRadixPickRow A
  pureRadixExpandGap m A i (fun j=>if A i j=[] then [] else
    pureRadixSparseDet k (fun u v=>A (i.succAbove u) (j.succAbove v)))

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate

def pureRadixWordEncode : (n : ℕ)→(Fin n→ℕ)→ℕ
  | 0,_=>0
  | n+1,f=>f 0+32*pureRadixWordEncode n (fun j=>f j.succ)

def pureRadixWordDigit : ℕ→ℕ→ℕ
  | a,0=>a%32
  | a,i+1=>pureRadixWordDigit (a/32) i

def pureRadixWordDecode (n a : ℕ) : Fin n→ℕ := fun i=>pureRadixWordDigit a i.val

def pureRadixTargetAdmissible (m d q : ℕ) : Prop :=
  pureRadixWordEncode m (pureRadixWordDecode m q)=q ∧
    ∀ i,pureRadixWordDecode m q i≤2*d

instance (m d q : ℕ) : Decidable (pureRadixTargetAdmissible m d q) := by
  unfold pureRadixTargetAdmissible
  infer_instance

def pureRadixTargetExpand {k : ℕ} (q : ℕ) (A : PureRadixMatrix (k+1))
    (i : Fin (k+1)) (C : Fin (k+1)→ℕ→PureRadixPoly) : PureRadixPoly :=
  pureRadixNormalize ((List.ofFn fun j : Fin (k+1)=>
    (A i j).flatMap (fun a=>if a.angleCode≤q then
      ((C j (q-a.angleCode)).map (fun b=>pureRadixScale ((-1:ℤ)^(i.val+j.val)) (pureRadixMul b a)))
      else [])).flatten)

def pureRadixSparseDetAtPruned (m : ℕ) : (k : ℕ)→ℕ→PureRadixMatrix k→PureRadixPoly
  | 0,q,_=>if q=0 then [pureRadixOne] else []
  | k+1,q,A=>
    if pureRadixTargetAdmissible m (k+1) q then
      let i:=pureRadixPickRow A
      pureRadixTargetExpand q A i (fun j r=>pureRadixSparseDetAtPruned m k r (fun u v=>A (i.succAbove u) (j.succAbove v)))
    else []

def purePhaseCollect : List ℕ→List ℕ
  | []=>[]
  | a::r=>match purePhaseCollect r with
    | []=>[a]
    | b::q=>if a=b then b::q else a::b::q

def purePhaseNormalize (p : List ℕ) : List ℕ :=
  purePhaseCollect (pureRadixSortFuel (fun a b=>decide (a≤b)) p.length p)

def pureRadixPhaseExpand {k : ℕ} (A : PureRadixMatrix (k+1)) (i : Fin (k+1)) (C : Fin (k+1)→List ℕ) : List ℕ :=
  purePhaseNormalize ((List.ofFn fun j : Fin (k+1)=>
    if A i j=[] then [] else (C j).flatMap (fun q=>(A i j).map (fun a=>q+a.angleCode))).flatten)

def pureRadixPhaseCandidates : (k : ℕ)→PureRadixMatrix k→List ℕ
  | 0,_=>[0]
  | k+1,A=>
    let i:=pureRadixPickRow A
    pureRadixPhaseExpand A i (fun j=>if A i j=[] then [] else
      pureRadixPhaseCandidates k (fun u v=>A (i.succAbove u) (j.succAbove v)))

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate

lemma pureRadixMerge_perm {α : Type*} (cmp : α→α→Bool) (n : ℕ) (l r : List α) :
    (pureRadixMergeFuel cmp n l r).Perm (l++r) := by
  induction n generalizing l r with
  | zero=>rfl
  | succ n ih=>
    cases l with
    | nil=>simp [pureRadixMergeFuel]
    | cons a l=>
      cases r with
      | nil=>simp [pureRadixMergeFuel]
      | cons b r=>
        by_cases h : cmp a b
        · simp only [pureRadixMergeFuel,h,if_pos,List.cons_append]
          exact (ih l (b::r)).cons a
        · simp only [pureRadixMergeFuel,h,if_neg,List.cons_append]
          exact ((ih (a::l) r).cons b).trans List.perm_middle.symm

lemma pureRadixSort_perm {α : Type*} (cmp : α→α→Bool) (n : ℕ) (l : List α) :
    (pureRadixSortFuel cmp n l).Perm l := by
  induction n generalizing l with
  | zero=>rfl
  | succ n ih=>
    by_cases h : l.length≤1
    · simp [pureRadixSortFuel,h]
    · rw [pureRadixSortFuel,if_neg h]
      exact (pureRadixMerge_perm cmp _ _ _).trans (((ih _).append (ih _)).trans (by rw [List.take_append_drop]))

lemma purePhaseCollect_mem (x : ℕ) (p : List ℕ) : x∈purePhaseCollect p↔x∈p := by
  induction p with
  | nil=>rfl
  | cons a p ih=>
    simp only [purePhaseCollect]
    cases hp : purePhaseCollect p with
    | nil=>
      rw [hp] at ih
      simp only [List.not_mem_nil,List.mem_cons] at ih ⊢
      tauto
    | cons b q=>
      rw [hp] at ih
      by_cases h : a=b
      · subst b
        simp only [if_true,List.mem_cons] at ih ⊢
        tauto
      · simp only [if_neg h,List.mem_cons] at ih ⊢
        tauto

lemma purePhaseNormalize_mem (x : ℕ) (p : List ℕ) : x∈purePhaseNormalize p↔x∈p := by
  rw [purePhaseNormalize,purePhaseCollect_mem]
  exact (pureRadixSort_perm _ _ _).mem_iff

lemma pureRadixCollect_phase_mem (p : PureRadixPoly) (a : PureRadixTerm)
    (h : a∈pureRadixCollect p) : a.angleCode∈p.map PureRadixTerm.angleCode := by
  induction p with
  | nil=>simpa [pureRadixCollect] using h
  | cons b p ih=>
    simp only [pureRadixCollect] at h
    cases hp : pureRadixCollect p with
    | nil=>
      rw [hp] at h
      simp only [List.mem_singleton] at h
      subst a
      simp
    | cons c q=>
      rw [hp] at ih h
      change a∈(if pureRadixKey b=pureRadixKey c then
        ⟨b.powerCode,b.angleCode,b.re+c.re,b.im+c.im⟩::q else b::c::q) at h
      by_cases K : pureRadixKey b=pureRadixKey c
      · rw [if_pos K] at h
        rcases List.mem_cons.mp h with rfl|h
        · simp
        · exact List.mem_cons_of_mem _ (ih (List.mem_cons_of_mem _ h))
      · rw [if_neg K] at h
        rcases List.mem_cons.mp h with rfl|h
        · simp
        · exact List.mem_cons_of_mem _ (ih h)

lemma pureRadixNormalize_phase_mem (p : PureRadixPoly) (a : PureRadixTerm)
    (h : a∈pureRadixNormalize p) : a.angleCode∈p.map PureRadixTerm.angleCode := by
  unfold pureRadixNormalize at h
  have H := pureRadixCollect_phase_mem _ a (List.mem_filter.mp h).1
  exact ((pureRadixSort_perm pureRadixKeyLE p.length p).map PureRadixTerm.angleCode).mem_iff.mp H

/-- Target recursion creates terms at only the requested exact phase;
if any is present, the coefficient-independent support contains it.
Both facts are proved by induction over actual row/column minors. -/
theorem pureRadixTarget_admits_support (m k q : ℕ) (A : PureRadixMatrix k) :
    (∀ a∈pureRadixSparseDetAtPruned m k q A,a.angleCode=q) ∧
    (pureRadixSparseDetAtPruned m k q A≠[]→q∈pureRadixPhaseCandidates k A) := by
  induction k generalizing q with
  | zero=>
    by_cases h : q=0
    · subst q
      simp [pureRadixSparseDetAtPruned,pureRadixPhaseCandidates,pureRadixOne]
    · simp [pureRadixSparseDetAtPruned,pureRadixPhaseCandidates,h]
  | succ k ih=>
    by_cases h : pureRadixTargetAdmissible m (k+1) q
    · let i:=pureRadixPickRow A
      let F : Fin (k+1)→ℕ→PureRadixPoly :=
        fun j r=>pureRadixSparseDetAtPruned m k r (fun u v=>A (i.succAbove u) (j.succAbove v))
      let C : Fin (k+1)→List ℕ := fun j=>if A i j=[] then [] else
        pureRadixPhaseCandidates k (fun u v=>A (i.succAbove u) (j.succAbove v))
      simp only [pureRadixSparseDetAtPruned,if_pos h,pureRadixPhaseCandidates]
      change (∀ a∈pureRadixTargetExpand q A i F,a.angleCode=q) ∧
        (pureRadixTargetExpand q A i F≠[]→q∈pureRadixPhaseExpand A i C)
      have H (t : PureRadixTerm) (ht : t∈pureRadixTargetExpand q A i F) :
          t.angleCode=q ∧ q∈pureRadixPhaseExpand A i C := by
        have E := pureRadixNormalize_phase_mem _ t ht
        obtain ⟨b,hb,hbq⟩:=List.mem_map.mp E
        obtain ⟨p,hp,hb⟩:=List.mem_flatten.mp hb
        obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hp
        obtain ⟨a,ha,hb⟩:=List.mem_flatMap.mp hb
        by_cases Hq : a.angleCode≤q
        · rw [if_pos Hq] at hb
          obtain ⟨c,hc,he⟩:=List.mem_map.mp hb
          subst b
          have I:=ih (q-a.angleCode) (fun u v=>A (i.succAbove u) (j.succAbove v))
          have B : c.angleCode=q-a.angleCode := I.1 c hc
          have J : F j (q-a.angleCode)≠[] := by intro J;rw [J] at hc;cases hc
          have K:=I.2 J
          have Aj : A i j≠[] := by intro Aj;rw [Aj] at ha;cases ha
          change c.angleCode+a.angleCode=t.angleCode at hbq
          refine ⟨by omega,?_⟩
          rw [pureRadixPhaseExpand,purePhaseNormalize_mem]
          apply List.mem_flatten.mpr
          refine ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,?_⟩
          rw [if_neg Aj]
          apply List.mem_flatMap.mpr
          refine ⟨q-a.angleCode,?_,?_⟩
          · dsimp only [C]
            rw [if_neg Aj]
            exact K
          · apply List.mem_map.mpr
            exact ⟨a,ha,by omega⟩
        · simp [Hq] at hb
      refine ⟨fun t ht=>(H t ht).1,?_⟩
      intro N
      have E : ∃ t,t∈pureRadixTargetExpand q A i F := by
        cases hp : pureRadixTargetExpand q A i F with
        | nil=>exact False.elim (N hp)
        | cons a r=>exact ⟨a,by simp [hp]⟩
      obtain ⟨t,ht⟩:=E
      exact (H t ht).2
    · simp [pureRadixSparseDetAtPruned,h]

/-- Further target pruning uses proven complete actual cofactor
support. A missing phase is rejected before doing any coefficients. -/
def pureRadixSparseDetAtSupported (m : ℕ) : (k : ℕ)→ℕ→PureRadixMatrix k→PureRadixPoly
  | 0,q,_=>if q=0 then [pureRadixOne] else []
  | k+1,q,A=>
    if q∈pureRadixPhaseCandidates (k+1) A then
      if pureRadixTargetAdmissible m (k+1) q then
        let i:=pureRadixPickRow A
        pureRadixTargetExpand q A i (fun j r=>pureRadixSparseDetAtSupported m k r (fun u v=>A (i.succAbove u) (j.succAbove v)))
      else []
    else []

theorem pureRadixSparseDetAtSupported_exact (m k q : ℕ) (A : PureRadixMatrix k) :
    pureRadixSparseDetAtSupported m k q A=pureRadixSparseDetAtPruned m k q A := by
  induction k generalizing q with
  | zero=>rfl
  | succ k ih=>
    by_cases H : q∈pureRadixPhaseCandidates (k+1) A
    · by_cases h : pureRadixTargetAdmissible m (k+1) q
      · simp only [pureRadixSparseDetAtSupported,pureRadixSparseDetAtPruned,if_pos H,if_pos h]
        congr 1
        funext j r
        exact ih r _
      · simp [pureRadixSparseDetAtSupported,pureRadixSparseDetAtPruned,H,h]
    · rw [pureRadixSparseDetAtSupported,if_neg H]
      symm
      by_contra N
      exact H ((pureRadixTarget_admits_support m (k+1) q A).2 N)

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate

/-- Literal coefficient-independent cofactor memo node for a fixed
physical twelve-row matrix. Child indices, row/column deletion and
the local phase support arithmetic are all checked. -/
structure PurePhaseMemoNode where
  rows : List (Fin 12)
  cols : List (Fin 12)
  support : List ℕ
  children : List ℕ
  deriving Inhabited

def pureMemoGet (T : Array PurePhaseMemoNode) (i : ℕ) : PurePhaseMemoNode := T.getD i default

def pureMemoMinor (A : PureRadixMatrix 12) (k : ℕ) (rows cols : List (Fin 12)) : PureRadixMatrix k :=
  fun i j=>A (rows.getD i.val 0) (cols.getD j.val 0)

def pureMemoDelete (k : ℕ) (rows : List (Fin 12)) (i : Fin (k+1)) : List (Fin 12) :=
  List.ofFn (fun j : Fin k=>rows.getD (i.succAbove j).val 0)

lemma pureMemoDelete_length (k : ℕ) (rows : List (Fin 12)) (i : Fin (k+1)) :
    (pureMemoDelete k rows i).length=k := by simp [pureMemoDelete]

lemma pureMemoDelete_getD (k : ℕ) (rows : List (Fin 12)) (i : Fin (k+1)) (j : Fin k) :
    (pureMemoDelete k rows i).getD j.val 0=rows.getD (i.succAbove j).val 0 := by
  unfold pureMemoDelete
  have H : j.val<(List.ofFn (fun u : Fin k=>rows.getD (i.succAbove u).val 0)).length := by simpa using j.isLt
  rw [List.getD_eq_getElem _ _ H,List.getElem_ofFn]

lemma pureMemoMinor_delete (A : PureRadixMatrix 12) (k : ℕ) (rows cols : List (Fin 12)) (i j : Fin (k+1)) :
    pureMemoMinor A k (pureMemoDelete k rows i) (pureMemoDelete k cols j)=
      (fun u v=>pureMemoMinor A (k+1) rows cols (i.succAbove u) (j.succAbove v)) := by
  funext u v
  simp only [pureMemoMinor,pureMemoDelete_getD]

def pureMemoNodeCorrect (A : PureRadixMatrix 12) (T : Array PurePhaseMemoNode) (idx : ℕ) : Prop :=
  let N:=pureMemoGet T idx
  match N.rows.length with
  | 0=>N.support=[0]
  | k+1=>
    let M:=pureMemoMinor A (k+1) N.rows N.cols
    let i:=pureRadixPickRow M
    (∀ j : Fin (k+1),M i j≠[]→
      let c:=N.children.getD j.val 0
      c<T.size ∧ (pureMemoGet T c).rows=pureMemoDelete k N.rows i ∧
        (pureMemoGet T c).cols=pureMemoDelete k N.cols j) ∧
    N.support=pureRadixPhaseExpand M i (fun j=>if M i j=[] then [] else (pureMemoGet T (N.children.getD j.val 0)).support)

def pureMemoNodeCheck (A : PureRadixMatrix 12) (T : Array PurePhaseMemoNode) (idx : ℕ) : Bool :=
  let N:=pureMemoGet T idx
  match N.rows.length with
  | 0=>decide (N.support=[0])
  | k+1=>
    let M:=pureMemoMinor A (k+1) N.rows N.cols
    let i:=pureRadixPickRow M
    decide ((∀ j : Fin (k+1),M i j≠[]→
      let c:=N.children.getD j.val 0
      c<T.size ∧ (pureMemoGet T c).rows=pureMemoDelete k N.rows i ∧
        (pureMemoGet T c).cols=pureMemoDelete k N.cols j) ∧
    N.support=pureRadixPhaseExpand M i (fun j=>if M i j=[] then [] else (pureMemoGet T (N.children.getD j.val 0)).support))

lemma pureMemoNodeCheck_sound (A : PureRadixMatrix 12) (T : Array PurePhaseMemoNode) (idx : ℕ)
    (h : pureMemoNodeCheck A T idx=true) : pureMemoNodeCorrect A T idx := by
  unfold pureMemoNodeCheck at h
  unfold pureMemoNodeCorrect
  dsimp only at h ⊢
  cases H : (pureMemoGet T idx).rows.length <;> simp only [H] at h ⊢ <;> exact of_decide_eq_true h

/-- Exact support of every memo node follows by strict matrix degree
induction from the complete literal local checks. It is not assumed
that an arbitrary proposed support table is correct. -/
theorem pureMemoNodeSound (A : PureRadixMatrix 12) (T : Array PurePhaseMemoNode)
    (h : ∀ idx,idx<T.size→pureMemoNodeCorrect A T idx)
    (k idx : ℕ) (hi : idx<T.size) (hk : (pureMemoGet T idx).rows.length=k) :
    pureRadixPhaseCandidates k (pureMemoMinor A k (pureMemoGet T idx).rows (pureMemoGet T idx).cols)=
      (pureMemoGet T idx).support := by
  induction k using Nat.strong_induction_on generalizing idx with
  | _ k ih=>
    have H:=h idx hi
    let N:=pureMemoGet T idx
    cases k with
    | zero=>
      unfold pureMemoNodeCorrect at H
      dsimp only at H
      rw [hk] at H
      exact H.symm
    | succ k=>
      let M:=pureMemoMinor A (k+1) N.rows N.cols
      let i:=pureRadixPickRow M
      unfold pureMemoNodeCorrect at H
      dsimp only at H
      rw [hk] at H
      change ((∀ j : Fin (k+1),M i j≠[]→
        let c:=N.children.getD j.val 0
        c<T.size ∧ (pureMemoGet T c).rows=pureMemoDelete k N.rows i ∧
          (pureMemoGet T c).cols=pureMemoDelete k N.cols j) ∧
        N.support=pureRadixPhaseExpand M i (fun j=>if M i j=[] then [] else (pureMemoGet T (N.children.getD j.val 0)).support)) at H
      have E :
          (fun j : Fin (k+1)=>if M i j=[] then [] else pureRadixPhaseCandidates k (fun u v=>M (i.succAbove u) (j.succAbove v)))=
          (fun j : Fin (k+1)=>if M i j=[] then [] else (pureMemoGet T (N.children.getD j.val 0)).support) := by
        funext j
        by_cases HJ : M i j=[]
        · simp [HJ]
        · simp only [if_neg HJ]
          let c:=N.children.getD j.val 0
          have HC:=H.1 j HJ
          have hlen : (pureMemoGet T c).rows.length=k := by rw [HC.2.1,pureMemoDelete_length]
          have I:=ih k (by omega) c HC.1 hlen
          rw [HC.2.1,HC.2.2,pureMemoMinor_delete] at I
          exact I
      change pureRadixPhaseCandidates (k+1) M=N.support
      unfold pureRadixPhaseCandidates
      dsimp only
      rw [E,←H.2]

/-- Memoized target computation reads previously certified whole phase
support and uses the exact physical cofactor row/column data. -/
def pureMemoTarget (A : PureRadixMatrix 12) (T : Array PurePhaseMemoNode) (m : ℕ) : (k : ℕ)→ℕ→ℕ→PureRadixPoly
  | 0,_,q=>if q=0 then [pureRadixOne] else []
  | k+1,idx,q=>
    let N:=pureMemoGet T idx
    if q∈N.support then
      if pureRadixTargetAdmissible m (k+1) q then
        let M:=pureMemoMinor A (k+1) N.rows N.cols
        let i:=pureRadixPickRow M
        pureRadixTargetExpand q M i (fun j r=>pureMemoTarget A T m k (N.children.getD j.val 0) r)
      else []
    else []

/-- A target expands only over actual nonempty entries and only the
specific complementary target needed by that physical monomial. -/
lemma pureRadixTargetExpand_congr {k : ℕ} (q : ℕ) (M : PureRadixMatrix (k+1)) (i : Fin (k+1))
    (C D : Fin (k+1)→ℕ→PureRadixPoly)
    (h : ∀ j a,a∈M i j→a.angleCode≤q→C j (q-a.angleCode)=D j (q-a.angleCode)) :
    pureRadixTargetExpand q M i C=pureRadixTargetExpand q M i D := by
  unfold pureRadixTargetExpand
  congr 2
  congr 1
  funext j
  apply List.flatMap_congr
  intro a ha
  by_cases H : a.angleCode≤q
  · rw [if_pos H,if_pos H,h j a ha H]
  · simp [H]

theorem pureMemoTarget_exact (A : PureRadixMatrix 12) (T : Array PurePhaseMemoNode)
    (h : ∀ idx,idx<T.size→pureMemoNodeCorrect A T idx)
    (m k idx q : ℕ) (hi : idx<T.size) (hk : (pureMemoGet T idx).rows.length=k) :
    pureMemoTarget A T m k idx q=
      pureRadixSparseDetAtSupported m k q (pureMemoMinor A k (pureMemoGet T idx).rows (pureMemoGet T idx).cols) := by
  induction k using Nat.strong_induction_on generalizing idx q with
  | _ k ih=>
    have H:=h idx hi
    let N:=pureMemoGet T idx
    cases k with
    | zero=>rfl
    | succ k=>
      let M:=pureMemoMinor A (k+1) N.rows N.cols
      let i:=pureRadixPickRow M
      have HS:=pureMemoNodeSound A T h (k+1) idx hi hk
      unfold pureMemoNodeCorrect at H
      dsimp only at H
      rw [hk] at H
      change ((∀ j : Fin (k+1),M i j≠[]→
        let c:=N.children.getD j.val 0
        c<T.size ∧ (pureMemoGet T c).rows=pureMemoDelete k N.rows i ∧
          (pureMemoGet T c).cols=pureMemoDelete k N.cols j) ∧
        N.support=pureRadixPhaseExpand M i (fun j=>if M i j=[] then [] else (pureMemoGet T (N.children.getD j.val 0)).support)) at H
      change pureMemoTarget A T m (k+1) idx q=pureRadixSparseDetAtSupported m (k+1) q M
      change pureRadixPhaseCandidates (k+1) M=N.support at HS
      unfold pureMemoTarget pureRadixSparseDetAtSupported
      dsimp only
      rw [HS]
      by_cases HQ : q∈N.support
      · rw [if_pos HQ,if_pos HQ]
        by_cases Hq : pureRadixTargetAdmissible m (k+1) q
        · rw [if_pos Hq,if_pos Hq]
          apply pureRadixTargetExpand_congr
          intro j a ha haq
          change a∈M i j at ha
          have HJ : M i j≠[] := by intro HJ;rw [HJ] at ha;cases ha
          let c:=N.children.getD j.val 0
          have HC:=H.1 j HJ
          have hlen : (pureMemoGet T c).rows.length=k := by rw [HC.2.1,pureMemoDelete_length]
          have I:=ih k (by omega) c (q-a.angleCode) HC.1 hlen
          rw [HC.2.1,HC.2.2,pureMemoMinor_delete] at I
          exact I
        · rw [if_neg Hq,if_neg Hq]
      · rw [if_neg HQ,if_neg HQ]

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
structure PureFullMemoNode where
  rows : List (Fin 12)
  cols : List (Fin 12)
  value : PureRadixPoly
  children : List ℕ
  direct : Bool
  deriving Inhabited

def pureFullMemoNodeCorrect (A : PureRadixMatrix 12) (T : ℕ→PureFullMemoNode) (count idx : ℕ) : Prop :=
  let N:=T idx
  if N.direct then N.value=pureRadixSparseDet N.rows.length (pureMemoMinor A N.rows.length N.rows N.cols)
  else match N.rows.length with
  | 0=>N.value=[pureRadixOne]
  | k+1=>
    let M:=pureMemoMinor A (k+1) N.rows N.cols
    let i:=pureRadixPickRow M
    (∀ j : Fin (k+1),M i j≠[]→
      let c:=N.children.getD j.val 0
      c<count ∧ (T c).rows=pureMemoDelete k N.rows i ∧
        (T c).cols=pureMemoDelete k N.cols j) ∧
    N.value=pureRadixExpand M i (fun j=>if M i j=[] then [] else (T (N.children.getD j.val 0)).value)

def pureFullMemoNodeCheck (A : PureRadixMatrix 12) (T : ℕ→PureFullMemoNode) (count idx : ℕ) : Bool :=
  let N:=T idx
  if N.direct then decide (N.value=pureRadixSparseDet N.rows.length (pureMemoMinor A N.rows.length N.rows N.cols))
  else match N.rows.length with
  | 0=>decide (N.value=[pureRadixOne])
  | k+1=>
    let M:=pureMemoMinor A (k+1) N.rows N.cols
    let i:=pureRadixPickRow M
    decide ((∀ j : Fin (k+1),M i j≠[]→
      let c:=N.children.getD j.val 0
      c<count ∧ (T c).rows=pureMemoDelete k N.rows i ∧
        (T c).cols=pureMemoDelete k N.cols j) ∧
    N.value=pureRadixExpand M i (fun j=>if M i j=[] then [] else (T (N.children.getD j.val 0)).value))

lemma pureFullMemoNodeCheck_sound (A : PureRadixMatrix 12) (T : ℕ→PureFullMemoNode) (count idx : ℕ)
    (h : pureFullMemoNodeCheck A T count idx=true) : pureFullMemoNodeCorrect A T count idx := by
  unfold pureFullMemoNodeCheck at h
  unfold pureFullMemoNodeCorrect
  dsimp only at h ⊢
  by_cases Hd : (T idx).direct
  · simp only [Hd,if_true] at h ⊢
    exact of_decide_eq_true h
  · simp only [Hd,if_false] at h ⊢
    cases H : (T idx).rows.length <;> simp only [H] at h ⊢ <;> exact of_decide_eq_true h

/-- Exact whole coefficients of every node follow from independently
checked direct leaves and literal local cofactor recurrences. -/
theorem pureFullMemoNodeSound (A : PureRadixMatrix 12) (T : ℕ→PureFullMemoNode) (count : ℕ)
    (h : ∀ idx,idx<count→pureFullMemoNodeCorrect A T count idx)
    (k idx : ℕ) (hi : idx<count) (hk : (T idx).rows.length=k) :
    pureRadixSparseDet k (pureMemoMinor A k (T idx).rows (T idx).cols)=
      (T idx).value := by
  induction k using Nat.strong_induction_on generalizing idx with
  | _ k ih=>
    have H:=h idx hi
    let N:=T idx
    unfold pureFullMemoNodeCorrect at H
    dsimp only at H
    by_cases Hd : N.direct
    · change (T idx).direct=true at Hd
      simp only [Hd,if_true] at H
      subst k
      exact H.symm
    · change ¬(T idx).direct=true at Hd
      simp only [Hd,if_false] at H
      rw [hk] at H
      cases k with
      | zero=>exact H.symm
      | succ k=>
        let M:=pureMemoMinor A (k+1) N.rows N.cols
        let i:=pureRadixPickRow M
        change ((∀ j : Fin (k+1),M i j≠[]→
          let c:=N.children.getD j.val 0
          c<count ∧ (T c).rows=pureMemoDelete k N.rows i ∧
            (T c).cols=pureMemoDelete k N.cols j) ∧
          N.value=pureRadixExpand M i (fun j=>if M i j=[] then [] else (T (N.children.getD j.val 0)).value)) at H
        have E :
            (fun j : Fin (k+1)=>if M i j=[] then [] else pureRadixSparseDet k (fun u v=>M (i.succAbove u) (j.succAbove v)))=
            (fun j : Fin (k+1)=>if M i j=[] then [] else (T (N.children.getD j.val 0)).value) := by
          funext j
          by_cases HJ : M i j=[]
          · simp [HJ]
          · simp only [if_neg HJ]
            let c:=N.children.getD j.val 0
            have HC:=H.1 j HJ
            have hlen : (T c).rows.length=k := by rw [HC.2.1,pureMemoDelete_length]
            have I:=ih k (by omega) c HC.1 hlen
            rw [HC.2.1,HC.2.2,pureMemoMinor_delete] at I
            exact I
        change pureRadixSparseDet (k+1) M=N.value
        unfold pureRadixSparseDet
        dsimp only
        rw [E,←H.2]
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pathASecondSlackPureMemoNode00 : PureFullMemoNode := ⟨[5, 6, 9, 11],[5, 6, 9, 11],[⟨0,4433514628,1,0⟩,
  ⟨34,4433514628,1,0⟩,
  ⟨1026,4433514628,1,0⟩,
  ⟨1060,4433514628,1,0⟩,
  ⟨65540,4433514628,(-1),0⟩,
  ⟨1048578,4433514628,1,0⟩,
  ⟨1049604,4433514628,1,0⟩,
  ⟨34359738370,4433514628,2,0⟩,
  ⟨34359738404,4433514628,2,0⟩,
  ⟨34359739396,4433514628,1,0⟩,
  ⟨34359739430,4433514628,1,0⟩,
  ⟨34359803910,4433514628,(-1),0⟩,
  ⟨34360786948,4433514628,2,0⟩,
  ⟨34360787974,4433514628,1,0⟩,
  ⟨36028797018963970,4433514628,1,0⟩,
  ⟨36028797018964004,4433514628,1,0⟩,
  ⟨36028797018964996,4433514628,1,0⟩,
  ⟨36028797018965030,4433514628,1,0⟩,
  ⟨36028797019029510,4433514628,(-1),0⟩,
  ⟨36028797020012548,4433514628,1,0⟩,
  ⟨36028797020013574,4433514628,1,0⟩,
  ⟨36028831378702340,4433514628,1,0⟩,
  ⟨36028831378702374,4433514628,1,0⟩,
  ⟨36028831379750918,4433514628,1,0⟩,
  ⟨1152921504606846978,4433514628,1,0⟩,
  ⟨1152921504606847012,4433514628,1,0⟩,
  ⟨1152921504606848004,4433514628,1,0⟩,
  ⟨1152921504606848038,4433514628,1,0⟩,
  ⟨1152921504606912518,4433514628,(-1),0⟩,
  ⟨1152921504607895556,4433514628,1,0⟩,
  ⟨1152921504607896582,4433514628,1,0⟩,
  ⟨1152921538966585348,4433514628,2,0⟩,
  ⟨1152921538966585382,4433514628,2,0⟩,
  ⟨1152921538966586374,4433514628,1,0⟩,
  ⟨1152921538966586408,4433514628,1,0⟩,
  ⟨1152921538966650888,4433514628,(-1),0⟩,
  ⟨1152921538967633926,4433514628,2,0⟩,
  ⟨1152921538967634952,4433514628,1,0⟩,
  ⟨1188950301625810948,4433514628,1,0⟩,
  ⟨1188950301625810982,4433514628,1,0⟩,
  ⟨1188950301625811974,4433514628,1,0⟩,
  ⟨1188950301625812008,4433514628,1,0⟩,
  ⟨1188950301625876488,4433514628,(-1),0⟩,
  ⟨1188950301626859526,4433514628,1,0⟩,
  ⟨1188950301626860552,4433514628,1,0⟩,
  ⟨1188950335985549318,4433514628,1,0⟩,
  ⟨1188950335985549352,4433514628,1,0⟩,
  ⟨1188950335986597896,4433514628,1,0⟩,
  ⟨73786976294838206468,4433514628,1,0⟩,
  ⟨73786976294838206502,4433514628,1,0⟩,
  ⟨73786976294838207494,4433514628,1,0⟩,
  ⟨73786976294838207528,4433514628,1,0⟩,
  ⟨73786976294838272008,4433514628,(-1),0⟩,
  ⟨73786976294839255046,4433514628,1,0⟩,
  ⟨73786976294839256072,4433514628,1,0⟩,
  ⟨73786976329197944838,4433514628,1,0⟩,
  ⟨73786976329197944872,4433514628,1,0⟩,
  ⟨73786976329198993416,4433514628,1,0⟩,
  ⟨37778931862957161709570,4433514628,1,0⟩,
  ⟨37778931862957161709604,4433514628,1,0⟩,
  ⟨37778931862957161710596,4433514628,1,0⟩,
  ⟨37778931862957161710630,4433514628,1,0⟩,
  ⟨37778931862957161775110,4433514628,(-1),0⟩,
  ⟨37778931862957162758148,4433514628,1,0⟩,
  ⟨37778931862957162759174,4433514628,1,0⟩,
  ⟨37778931862991521447940,4433514628,2,0⟩,
  ⟨37778931862991521447974,4433514628,2,0⟩,
  ⟨37778931862991521448966,4433514628,1,0⟩,
  ⟨37778931862991521449000,4433514628,1,0⟩,
  ⟨37778931862991521513480,4433514628,(-1),0⟩,
  ⟨37778931862991522496518,4433514628,2,0⟩,
  ⟨37778931862991522497544,4433514628,1,0⟩,
  ⟨37778967891754180673540,4433514628,1,0⟩,
  ⟨37778967891754180673574,4433514628,1,0⟩,
  ⟨37778967891754180674566,4433514628,1,0⟩,
  ⟨37778967891754180674600,4433514628,1,0⟩,
  ⟨37778967891754180739080,4433514628,(-1),0⟩,
  ⟨37778967891754181722118,4433514628,1,0⟩,
  ⟨37778967891754181723144,4433514628,1,0⟩,
  ⟨37778967891788540411910,4433514628,1,0⟩,
  ⟨37778967891788540411944,4433514628,1,0⟩,
  ⟨37778967891788541460488,4433514628,1,0⟩],[0, 0, 0, 0],true⟩
def pathASecondSlackPureMemoNode01 : PureFullMemoNode := ⟨[5, 6, 9, 11],[6, 8, 9, 11],[⟨1073741826,4433514660,0,1⟩,
  ⟨1073742852,4433514660,0,1⟩,
  ⟨35433480196,4433514660,0,2⟩,
  ⟨35433481222,4433514660,0,1⟩,
  ⟨36028798092705796,4433514660,0,1⟩,
  ⟨36028798092706822,4433514660,0,1⟩,
  ⟨36028832452444166,4433514660,0,1⟩,
  ⟨1152921505680588804,4433514660,0,1⟩,
  ⟨1152921505680589830,4433514660,0,1⟩,
  ⟨1152921540040327174,4433514660,0,2⟩,
  ⟨1152921540040328200,4433514660,0,1⟩,
  ⟨1188950302699552774,4433514660,0,1⟩,
  ⟨1188950302699553800,4433514660,0,1⟩,
  ⟨1188950337059291144,4433514660,0,1⟩,
  ⟨73786976295911948294,4433514660,0,1⟩,
  ⟨73786976295911949320,4433514660,0,1⟩,
  ⟨73786976330271686664,4433514660,0,1⟩,
  ⟨37778931862958235451396,4433514660,0,1⟩,
  ⟨37778931862958235452422,4433514660,0,1⟩,
  ⟨37778931862992595189766,4433514660,0,2⟩,
  ⟨37778931862992595190792,4433514660,0,1⟩,
  ⟨37778967891755254415366,4433514660,0,1⟩,
  ⟨37778967891755254416392,4433514660,0,1⟩,
  ⟨37778967891789614153736,4433514660,0,1⟩],[0, 0, 0, 0],true⟩
def pathASecondSlackPureMemoNode02 : PureFullMemoNode := ⟨[0, 1, 5, 6, 8],[0, 1, 3, 5, 8],[⟨32773,5541893284,0,1⟩,
  ⟨33587207,5541893284,0,1⟩,
  ⟨3,5541893285,0,1⟩,
  ⟨37,5541893285,0,1⟩,
  ⟨1048581,5541893285,0,1⟩,
  ⟨33554437,5541893285,0,1⟩,
  ⟨33554471,5541893285,0,1⟩,
  ⟨34603015,5541893285,0,1⟩,
  ⟨2147483655,5541893285,0,1⟩,
  ⟨1073774598,5541893316,0,(-1)⟩,
  ⟨1073741830,5541893317,0,1⟩],[0, 0, 0, 0, 0],true⟩
def pathASecondSlackPureMemoNode03 : PureFullMemoNode := ⟨[0, 1, 5, 6, 8],[0, 1, 5, 6, 8],[⟨1073741829,5541893253,1,0⟩,
  ⟨1073742855,5541893253,1,0⟩,
  ⟨35433480199,5541893253,1,0⟩,
  ⟨1073774599,5541893254,1,0⟩,
  ⟨32772,5541893284,1,0⟩,
  ⟨32774,5541893284,1,0⟩,
  ⟨33587206,5541893284,1,0⟩,
  ⟨0,5541893285,1,0⟩,
  ⟨2,5541893285,4,0⟩,
  ⟨4,5541893285,2,0⟩,
  ⟨34,5541893285,1,0⟩,
  ⟨36,5541893285,3,0⟩,
  ⟨38,5541893285,1,0⟩,
  ⟨1026,5541893285,1,0⟩,
  ⟨1028,5541893285,3,0⟩,
  ⟨1030,5541893285,1,0⟩,
  ⟨1060,5541893285,1,0⟩,
  ⟨1062,5541893285,2,0⟩,
  ⟨65540,5541893285,(-1),0⟩,
  ⟨65542,5541893285,(-2),0⟩,
  ⟨1048578,5541893285,1,0⟩,
  ⟨1048580,5541893285,3,0⟩,
  ⟨1048582,5541893285,1,0⟩,
  ⟨1049604,5541893285,1,0⟩,
  ⟨1049606,5541893285,2,0⟩,
  ⟨33554434,5541893285,1,0⟩,
  ⟨33554436,5541893285,3,0⟩,
  ⟨33554468,5541893285,1,0⟩,
  ⟨33554470,5541893285,2,0⟩,
  ⟨33555460,5541893285,1,0⟩,
  ⟨33555462,5541893285,2,0⟩,
  ⟨33555494,5541893285,1,0⟩,
  ⟨33555496,5541893285,1,0⟩,
  ⟨33619974,5541893285,(-1),0⟩,
  ⟨33619976,5541893285,(-1),0⟩,
  ⟨34603012,5541893285,1,0⟩,
  ⟨34603014,5541893285,2,0⟩,
  ⟨34604038,5541893285,1,0⟩,
  ⟨34604040,5541893285,1,0⟩,
  ⟨2147483652,5541893285,1,0⟩,
  ⟨2147483654,5541893285,2,0⟩,
  ⟨2147484678,5541893285,1,0⟩,
  ⟨2147484680,5541893285,1,0⟩,
  ⟨34359738370,5541893285,1,0⟩,
  ⟨34359738372,5541893285,3,0⟩,
  ⟨34359738374,5541893285,1,0⟩,
  ⟨34359738404,5541893285,1,0⟩,
  ⟨34359738406,5541893285,2,0⟩,
  ⟨34360786948,5541893285,1,0⟩,
  ⟨34360786950,5541893285,2,0⟩,
  ⟨34393292804,5541893285,1,0⟩,
  ⟨34393292806,5541893285,2,0⟩,
  ⟨34393292838,5541893285,1,0⟩,
  ⟨34393292840,5541893285,1,0⟩,
  ⟨34394341382,5541893285,1,0⟩,
  ⟨34394341384,5541893285,1,0⟩,
  ⟨36507222022,5541893285,1,0⟩,
  ⟨36507222024,5541893285,1,0⟩,
  ⟨32772,5541893286,1,0⟩,
  ⟨32774,5541893286,1,0⟩,
  ⟨33587206,5541893286,1,0⟩,
  ⟨1073774599,5541893316,1,0⟩,
  ⟨1073741829,5541893317,1,0⟩,
  ⟨1073742855,5541893317,1,0⟩,
  ⟨35433480199,5541893317,1,0⟩],[0, 0, 0, 0, 0],true⟩
def pathASecondSlackPureMemoNode04 : PureFullMemoNode := ⟨[0, 1, 5, 6, 8],[0, 1, 5, 8, 9],[⟨35433480199,5541894277,(-1),0⟩,
  ⟨34359738370,5541894309,(-1),0⟩,
  ⟨34359738372,5541894309,(-3),0⟩,
  ⟨34359738374,5541894309,(-1),0⟩,
  ⟨34359738404,5541894309,(-1),0⟩,
  ⟨34359738406,5541894309,(-2),0⟩,
  ⟨34360786948,5541894309,(-1),0⟩,
  ⟨34360786950,5541894309,(-2),0⟩,
  ⟨34393292804,5541894309,(-1),0⟩,
  ⟨34393292806,5541894309,(-2),0⟩,
  ⟨34393292838,5541894309,(-1),0⟩,
  ⟨34393292840,5541894309,(-1),0⟩,
  ⟨34394341382,5541894309,(-1),0⟩,
  ⟨34394341384,5541894309,(-1),0⟩,
  ⟨36507222022,5541894309,(-1),0⟩,
  ⟨36507222024,5541894309,(-1),0⟩,
  ⟨35433480199,5541894341,(-1),0⟩],[0, 0, 0, 0, 0],true⟩
def pathASecondSlackPureMemoNode05 : PureFullMemoNode := ⟨[0, 1, 5, 6, 8],[0, 1, 5, 8, 11],[],[0, 0, 0, 0, 0],true⟩
def pathASecondSlackPureMemoNode06 : PureFullMemoNode := ⟨[0, 1, 5, 6, 8],[1, 2, 5, 6, 8],[],[0, 0, 0, 0, 0],true⟩
def pathASecondSlackPureMemoNode07 : PureFullMemoNode := ⟨[1, 5, 6, 9, 11],[1, 2, 5, 6, 11],[⟨36893488147419136007,5575447716,(-1),0⟩,
  ⟨36893488147419103235,5575447717,(-1),0⟩,
  ⟨36893488147419103237,5575447717,(-2),0⟩,
  ⟨36893488147419103269,5575447717,(-1),0⟩,
  ⟨36893488147419103271,5575447717,(-1),0⟩,
  ⟨36893488147419104261,5575447717,(-1),0⟩,
  ⟨36893488147419104263,5575447717,(-1),0⟩,
  ⟨36893488147419104295,5575447717,(-1),0⟩,
  ⟨36893488147419168775,5575447717,1,0⟩,
  ⟨36893488147420151813,5575447717,(-1),0⟩,
  ⟨36893488147420151815,5575447717,(-1),0⟩,
  ⟨36893488147420152839,5575447717,(-1),0⟩,
  ⟨36893488181778841605,5575447717,(-1),0⟩,
  ⟨36893488181778841607,5575447717,(-1),0⟩,
  ⟨36893488181778841639,5575447717,(-1),0⟩,
  ⟨36893488181779890183,5575447717,(-1),0⟩,
  ⟨36893488147419136007,5575447718,(-1),0⟩],[0, 0, 0, 0, 0],true⟩
def pathASecondSlackPureMemoNode08 : PureFullMemoNode := ⟨[1, 5, 6, 9, 11],[1, 5, 6, 9, 11],[⟨32772,5541893284,1,0⟩,
  ⟨34359771142,5541893284,1,0⟩,
  ⟨36028797018996742,5541893284,1,0⟩,
  ⟨1152921504606879750,5541893284,1,0⟩,
  ⟨1152921538966618120,5541893284,1,0⟩,
  ⟨1188950301625843720,5541893284,1,0⟩,
  ⟨73786976294838239240,5541893284,1,0⟩,
  ⟨37778931862957161742342,5541893284,1,0⟩,
  ⟨37778931862991521480712,5541893284,1,0⟩,
  ⟨37778967891754180706312,5541893284,1,0⟩,
  ⟨0,5541893285,1,0⟩,
  ⟨2,5541893285,2,0⟩,
  ⟨34,5541893285,1,0⟩,
  ⟨36,5541893285,1,0⟩,
  ⟨1026,5541893285,1,0⟩,
  ⟨1028,5541893285,1,0⟩,
  ⟨1060,5541893285,1,0⟩,
  ⟨65540,5541893285,(-1),0⟩,
  ⟨1048578,5541893285,1,0⟩,
  ⟨1048580,5541893285,1,0⟩,
  ⟨1049604,5541893285,1,0⟩,
  ⟨34359738370,5541893285,2,0⟩,
  ⟨34359738372,5541893285,3,0⟩,
  ⟨34359738404,5541893285,2,0⟩,
  ⟨34359738406,5541893285,1,0⟩,
  ⟨34359739396,5541893285,1,0⟩,
  ⟨34359739398,5541893285,1,0⟩,
  ⟨34359739430,5541893285,1,0⟩,
  ⟨34359803910,5541893285,(-1),0⟩,
  ⟨34360786948,5541893285,2,0⟩,
  ⟨34360786950,5541893285,1,0⟩,
  ⟨34360787974,5541893285,1,0⟩,
  ⟨36028797018963970,5541893285,1,0⟩,
  ⟨36028797018963972,5541893285,2,0⟩,
  ⟨36028797018964004,5541893285,1,0⟩,
  ⟨36028797018964006,5541893285,1,0⟩,
  ⟨36028797018964996,5541893285,1,0⟩,
  ⟨36028797018964998,5541893285,1,0⟩,
  ⟨36028797018965030,5541893285,1,0⟩,
  ⟨36028797019029510,5541893285,(-1),0⟩,
  ⟨36028797020012548,5541893285,1,0⟩,
  ⟨36028797020012550,5541893285,1,0⟩,
  ⟨36028797020013574,5541893285,1,0⟩,
  ⟨36028831378702340,5541893285,1,0⟩,
  ⟨36028831378702342,5541893285,1,0⟩,
  ⟨36028831378702374,5541893285,1,0⟩,
  ⟨36028831379750918,5541893285,1,0⟩,
  ⟨1152921504606846978,5541893285,1,0⟩,
  ⟨1152921504606846980,5541893285,2,0⟩,
  ⟨1152921504606847012,5541893285,1,0⟩,
  ⟨1152921504606847014,5541893285,1,0⟩,
  ⟨1152921504606848004,5541893285,1,0⟩,
  ⟨1152921504606848006,5541893285,1,0⟩,
  ⟨1152921504606848038,5541893285,1,0⟩,
  ⟨1152921504606912518,5541893285,(-1),0⟩,
  ⟨1152921504607895556,5541893285,1,0⟩,
  ⟨1152921504607895558,5541893285,1,0⟩,
  ⟨1152921504607896582,5541893285,1,0⟩,
  ⟨1152921538966585348,5541893285,2,0⟩,
  ⟨1152921538966585350,5541893285,3,0⟩,
  ⟨1152921538966585382,5541893285,2,0⟩,
  ⟨1152921538966585384,5541893285,1,0⟩,
  ⟨1152921538966586374,5541893285,1,0⟩,
  ⟨1152921538966586376,5541893285,1,0⟩,
  ⟨1152921538966586408,5541893285,1,0⟩,
  ⟨1152921538966650888,5541893285,(-1),0⟩,
  ⟨1152921538967633926,5541893285,2,0⟩,
  ⟨1152921538967633928,5541893285,1,0⟩,
  ⟨1152921538967634952,5541893285,1,0⟩,
  ⟨1188950301625810948,5541893285,1,0⟩,
  ⟨1188950301625810950,5541893285,2,0⟩,
  ⟨1188950301625810982,5541893285,1,0⟩,
  ⟨1188950301625810984,5541893285,1,0⟩,
  ⟨1188950301625811974,5541893285,1,0⟩,
  ⟨1188950301625811976,5541893285,1,0⟩,
  ⟨1188950301625812008,5541893285,1,0⟩,
  ⟨1188950301625876488,5541893285,(-1),0⟩,
  ⟨1188950301626859526,5541893285,1,0⟩,
  ⟨1188950301626859528,5541893285,1,0⟩,
  ⟨1188950301626860552,5541893285,1,0⟩,
  ⟨1188950335985549318,5541893285,1,0⟩,
  ⟨1188950335985549320,5541893285,1,0⟩,
  ⟨1188950335985549352,5541893285,1,0⟩,
  ⟨1188950335986597896,5541893285,1,0⟩,
  ⟨73786976294838206468,5541893285,1,0⟩,
  ⟨73786976294838206470,5541893285,2,0⟩,
  ⟨73786976294838206502,5541893285,1,0⟩,
  ⟨73786976294838206504,5541893285,1,0⟩,
  ⟨73786976294838207494,5541893285,1,0⟩,
  ⟨73786976294838207496,5541893285,1,0⟩,
  ⟨73786976294838207528,5541893285,1,0⟩,
  ⟨73786976294838272008,5541893285,(-1),0⟩,
  ⟨73786976294839255046,5541893285,1,0⟩,
  ⟨73786976294839255048,5541893285,1,0⟩,
  ⟨73786976294839256072,5541893285,1,0⟩,
  ⟨73786976329197944838,5541893285,1,0⟩,
  ⟨73786976329197944840,5541893285,1,0⟩,
  ⟨73786976329197944872,5541893285,1,0⟩,
  ⟨73786976329198993416,5541893285,1,0⟩,
  ⟨37778931862957161709570,5541893285,1,0⟩,
  ⟨37778931862957161709572,5541893285,2,0⟩,
  ⟨37778931862957161709604,5541893285,1,0⟩,
  ⟨37778931862957161709606,5541893285,1,0⟩,
  ⟨37778931862957161710596,5541893285,1,0⟩,
  ⟨37778931862957161710598,5541893285,1,0⟩,
  ⟨37778931862957161710630,5541893285,1,0⟩,
  ⟨37778931862957161775110,5541893285,(-1),0⟩,
  ⟨37778931862957162758148,5541893285,1,0⟩,
  ⟨37778931862957162758150,5541893285,1,0⟩,
  ⟨37778931862957162759174,5541893285,1,0⟩,
  ⟨37778931862991521447940,5541893285,2,0⟩,
  ⟨37778931862991521447942,5541893285,3,0⟩,
  ⟨37778931862991521447974,5541893285,2,0⟩,
  ⟨37778931862991521447976,5541893285,1,0⟩,
  ⟨37778931862991521448966,5541893285,1,0⟩,
  ⟨37778931862991521448968,5541893285,1,0⟩,
  ⟨37778931862991521449000,5541893285,1,0⟩,
  ⟨37778931862991521513480,5541893285,(-1),0⟩,
  ⟨37778931862991522496518,5541893285,2,0⟩,
  ⟨37778931862991522496520,5541893285,1,0⟩,
  ⟨37778931862991522497544,5541893285,1,0⟩,
  ⟨37778967891754180673540,5541893285,1,0⟩,
  ⟨37778967891754180673542,5541893285,2,0⟩,
  ⟨37778967891754180673574,5541893285,1,0⟩,
  ⟨37778967891754180673576,5541893285,1,0⟩,
  ⟨37778967891754180674566,5541893285,1,0⟩,
  ⟨37778967891754180674568,5541893285,1,0⟩,
  ⟨37778967891754180674600,5541893285,1,0⟩,
  ⟨37778967891754180739080,5541893285,(-1),0⟩,
  ⟨37778967891754181722118,5541893285,1,0⟩,
  ⟨37778967891754181722120,5541893285,1,0⟩,
  ⟨37778967891754181723144,5541893285,1,0⟩,
  ⟨37778967891788540411910,5541893285,1,0⟩,
  ⟨37778967891788540411912,5541893285,1,0⟩,
  ⟨37778967891788540411944,5541893285,1,0⟩,
  ⟨37778967891788541460488,5541893285,1,0⟩,
  ⟨32772,5541893286,1,0⟩,
  ⟨34359771142,5541893286,1,0⟩,
  ⟨36028797018996742,5541893286,1,0⟩,
  ⟨1152921504606879750,5541893286,1,0⟩,
  ⟨1152921538966618120,5541893286,1,0⟩,
  ⟨1188950301625843720,5541893286,1,0⟩,
  ⟨73786976294838239240,5541893286,1,0⟩,
  ⟨37778931862957161742342,5541893286,1,0⟩,
  ⟨37778931862991521480712,5541893286,1,0⟩,
  ⟨37778967891754180706312,5541893286,1,0⟩],[0, 0, 0, 0, 0],true⟩
def pathASecondSlackPureMemoNode09 : PureFullMemoNode := ⟨[1, 5, 6, 9, 11],[1, 6, 8, 9, 11],[⟨1073741826,5541893317,0,1⟩,
  ⟨1073741828,5541893317,0,1⟩,
  ⟨1073742852,5541893317,0,1⟩,
  ⟨35433480196,5541893317,0,2⟩,
  ⟨35433480198,5541893317,0,1⟩,
  ⟨35433481222,5541893317,0,1⟩,
  ⟨36028798092705796,5541893317,0,1⟩,
  ⟨36028798092705798,5541893317,0,1⟩,
  ⟨36028798092706822,5541893317,0,1⟩,
  ⟨36028832452444166,5541893317,0,1⟩,
  ⟨1152921505680588804,5541893317,0,1⟩,
  ⟨1152921505680588806,5541893317,0,1⟩,
  ⟨1152921505680589830,5541893317,0,1⟩,
  ⟨1152921540040327174,5541893317,0,2⟩,
  ⟨1152921540040327176,5541893317,0,1⟩,
  ⟨1152921540040328200,5541893317,0,1⟩,
  ⟨1188950302699552774,5541893317,0,1⟩,
  ⟨1188950302699552776,5541893317,0,1⟩,
  ⟨1188950302699553800,5541893317,0,1⟩,
  ⟨1188950337059291144,5541893317,0,1⟩,
  ⟨73786976295911948294,5541893317,0,1⟩,
  ⟨73786976295911948296,5541893317,0,1⟩,
  ⟨73786976295911949320,5541893317,0,1⟩,
  ⟨73786976330271686664,5541893317,0,1⟩,
  ⟨37778931862958235451396,5541893317,0,1⟩,
  ⟨37778931862958235451398,5541893317,0,1⟩,
  ⟨37778931862958235452422,5541893317,0,1⟩,
  ⟨37778931862992595189766,5541893317,0,2⟩,
  ⟨37778931862992595189768,5541893317,0,1⟩,
  ⟨37778931862992595190792,5541893317,0,1⟩,
  ⟨37778967891755254415366,5541893317,0,1⟩,
  ⟨37778967891755254415368,5541893317,0,1⟩,
  ⟨37778967891755254416392,5541893317,0,1⟩,
  ⟨37778967891789614153736,5541893317,0,1⟩],[0, 0, 0, 0, 0],true⟩
def pathASecondSlackPureMemoNode10 : PureFullMemoNode := ⟨[5, 6, 8, 9, 11],[2, 5, 6, 8, 11],[⟨36893488147419103235,5575447717,1,0⟩,
  ⟨36893488147419103269,5575447717,1,0⟩,
  ⟨36893488147419104261,5575447717,1,0⟩,
  ⟨36893488147419104295,5575447717,1,0⟩,
  ⟨36893488147419168775,5575447717,(-1),0⟩,
  ⟨36893488147420151813,5575447717,1,0⟩,
  ⟨36893488147420152839,5575447717,1,0⟩,
  ⟨36893488147452657669,5575447717,1,0⟩,
  ⟨36893488147452657703,5575447717,1,0⟩,
  ⟨36893488147452658695,5575447717,1,0⟩,
  ⟨36893488147452658729,5575447717,1,0⟩,
  ⟨36893488147452723209,5575447717,(-1),0⟩,
  ⟨36893488147453706247,5575447717,1,0⟩,
  ⟨36893488147453707273,5575447717,1,0⟩,
  ⟨36893488149566586887,5575447717,1,0⟩,
  ⟨36893488149566587913,5575447717,1,0⟩,
  ⟨36893488181778841605,5575447717,1,0⟩,
  ⟨36893488181778841639,5575447717,1,0⟩,
  ⟨36893488181779890183,5575447717,1,0⟩,
  ⟨36893488181812396039,5575447717,1,0⟩,
  ⟨36893488181812396073,5575447717,1,0⟩,
  ⟨36893488181813444617,5575447717,1,0⟩,
  ⟨36893488183926325257,5575447717,1,0⟩],[0, 0, 0, 0, 0],true⟩
def pathASecondSlackPureMemoNode11 : PureFullMemoNode := ⟨[5, 6, 8, 9, 11],[5, 6, 8, 9, 11],[⟨0,5541893285,1,0⟩,
  ⟨34,5541893285,1,0⟩,
  ⟨1026,5541893285,1,0⟩,
  ⟨1060,5541893285,1,0⟩,
  ⟨65540,5541893285,(-1),0⟩,
  ⟨1048578,5541893285,1,0⟩,
  ⟨1049604,5541893285,1,0⟩,
  ⟨33554434,5541893285,1,0⟩,
  ⟨33554468,5541893285,1,0⟩,
  ⟨33555460,5541893285,1,0⟩,
  ⟨33555494,5541893285,1,0⟩,
  ⟨33619974,5541893285,(-1),0⟩,
  ⟨34603012,5541893285,1,0⟩,
  ⟨34604038,5541893285,1,0⟩,
  ⟨2147483652,5541893285,1,0⟩,
  ⟨2147484678,5541893285,1,0⟩,
  ⟨34359738370,5541893285,2,0⟩,
  ⟨34359738404,5541893285,2,0⟩,
  ⟨34359739396,5541893285,1,0⟩,
  ⟨34359739430,5541893285,1,0⟩,
  ⟨34359803910,5541893285,(-1),0⟩,
  ⟨34360786948,5541893285,2,0⟩,
  ⟨34360787974,5541893285,1,0⟩,
  ⟨34393292804,5541893285,2,0⟩,
  ⟨34393292838,5541893285,2,0⟩,
  ⟨34393293830,5541893285,1,0⟩,
  ⟨34393293864,5541893285,1,0⟩,
  ⟨34393358344,5541893285,(-1),0⟩,
  ⟨34394341382,5541893285,2,0⟩,
  ⟨34394342408,5541893285,1,0⟩,
  ⟨36507222022,5541893285,2,0⟩,
  ⟨36507223048,5541893285,1,0⟩,
  ⟨36028797018963970,5541893285,1,0⟩,
  ⟨36028797018964004,5541893285,1,0⟩,
  ⟨36028797018964996,5541893285,1,0⟩,
  ⟨36028797018965030,5541893285,1,0⟩,
  ⟨36028797019029510,5541893285,(-1),0⟩,
  ⟨36028797020012548,5541893285,1,0⟩,
  ⟨36028797020013574,5541893285,1,0⟩,
  ⟨36028797052518404,5541893285,1,0⟩,
  ⟨36028797052518438,5541893285,1,0⟩,
  ⟨36028797052519430,5541893285,1,0⟩,
  ⟨36028797052519464,5541893285,1,0⟩,
  ⟨36028797052583944,5541893285,(-1),0⟩,
  ⟨36028797053566982,5541893285,1,0⟩,
  ⟨36028797053568008,5541893285,1,0⟩,
  ⟨36028799166447622,5541893285,1,0⟩,
  ⟨36028799166448648,5541893285,1,0⟩,
  ⟨36028831378702340,5541893285,1,0⟩,
  ⟨36028831378702374,5541893285,1,0⟩,
  ⟨36028831379750918,5541893285,1,0⟩,
  ⟨36028831412256774,5541893285,1,0⟩,
  ⟨36028831412256808,5541893285,1,0⟩,
  ⟨36028831413305352,5541893285,1,0⟩,
  ⟨36028833526185992,5541893285,1,0⟩,
  ⟨1152921504606846978,5541893285,1,0⟩,
  ⟨1152921504606847012,5541893285,1,0⟩,
  ⟨1152921504606848004,5541893285,1,0⟩,
  ⟨1152921504606848038,5541893285,1,0⟩,
  ⟨1152921504606912518,5541893285,(-1),0⟩,
  ⟨1152921504607895556,5541893285,1,0⟩,
  ⟨1152921504607896582,5541893285,1,0⟩,
  ⟨1152921504640401412,5541893285,1,0⟩,
  ⟨1152921504640401446,5541893285,1,0⟩,
  ⟨1152921504640402438,5541893285,1,0⟩,
  ⟨1152921504640402472,5541893285,1,0⟩,
  ⟨1152921504640466952,5541893285,(-1),0⟩,
  ⟨1152921504641449990,5541893285,1,0⟩,
  ⟨1152921504641451016,5541893285,1,0⟩,
  ⟨1152921506754330630,5541893285,1,0⟩,
  ⟨1152921506754331656,5541893285,1,0⟩,
  ⟨1152921538966585348,5541893285,2,0⟩,
  ⟨1152921538966585382,5541893285,2,0⟩,
  ⟨1152921538966586374,5541893285,1,0⟩,
  ⟨1152921538966586408,5541893285,1,0⟩,
  ⟨1152921538966650888,5541893285,(-1),0⟩,
  ⟨1152921538967633926,5541893285,2,0⟩,
  ⟨1152921538967634952,5541893285,1,0⟩,
  ⟨1152921539000139782,5541893285,2,0⟩,
  ⟨1152921539000139816,5541893285,2,0⟩,
  ⟨1152921539000140808,5541893285,1,0⟩,
  ⟨1152921539000140842,5541893285,1,0⟩,
  ⟨1152921539000205322,5541893285,(-1),0⟩,
  ⟨1152921539001188360,5541893285,2,0⟩,
  ⟨1152921539001189386,5541893285,1,0⟩,
  ⟨1152921541114069000,5541893285,2,0⟩,
  ⟨1152921541114070026,5541893285,1,0⟩,
  ⟨1188950301625810948,5541893285,1,0⟩,
  ⟨1188950301625810982,5541893285,1,0⟩,
  ⟨1188950301625811974,5541893285,1,0⟩,
  ⟨1188950301625812008,5541893285,1,0⟩,
  ⟨1188950301625876488,5541893285,(-1),0⟩,
  ⟨1188950301626859526,5541893285,1,0⟩,
  ⟨1188950301626860552,5541893285,1,0⟩,
  ⟨1188950301659365382,5541893285,1,0⟩,
  ⟨1188950301659365416,5541893285,1,0⟩,
  ⟨1188950301659366408,5541893285,1,0⟩,
  ⟨1188950301659366442,5541893285,1,0⟩,
  ⟨1188950301659430922,5541893285,(-1),0⟩,
  ⟨1188950301660413960,5541893285,1,0⟩,
  ⟨1188950301660414986,5541893285,1,0⟩,
  ⟨1188950303773294600,5541893285,1,0⟩,
  ⟨1188950303773295626,5541893285,1,0⟩,
  ⟨1188950335985549318,5541893285,1,0⟩,
  ⟨1188950335985549352,5541893285,1,0⟩,
  ⟨1188950335986597896,5541893285,1,0⟩,
  ⟨1188950336019103752,5541893285,1,0⟩,
  ⟨1188950336019103786,5541893285,1,0⟩,
  ⟨1188950336020152330,5541893285,1,0⟩,
  ⟨1188950338133032970,5541893285,1,0⟩,
  ⟨73786976294838206468,5541893285,1,0⟩,
  ⟨73786976294838206502,5541893285,1,0⟩,
  ⟨73786976294838207494,5541893285,1,0⟩,
  ⟨73786976294838207528,5541893285,1,0⟩,
  ⟨73786976294838272008,5541893285,(-1),0⟩,
  ⟨73786976294839255046,5541893285,1,0⟩,
  ⟨73786976294839256072,5541893285,1,0⟩,
  ⟨73786976294871760902,5541893285,1,0⟩,
  ⟨73786976294871760936,5541893285,1,0⟩,
  ⟨73786976294871761928,5541893285,1,0⟩,
  ⟨73786976294871761962,5541893285,1,0⟩,
  ⟨73786976294871826442,5541893285,(-1),0⟩,
  ⟨73786976294872809480,5541893285,1,0⟩,
  ⟨73786976294872810506,5541893285,1,0⟩,
  ⟨73786976296985690120,5541893285,1,0⟩,
  ⟨73786976296985691146,5541893285,1,0⟩,
  ⟨73786976329197944838,5541893285,1,0⟩,
  ⟨73786976329197944872,5541893285,1,0⟩,
  ⟨73786976329198993416,5541893285,1,0⟩,
  ⟨73786976329231499272,5541893285,1,0⟩,
  ⟨73786976329231499306,5541893285,1,0⟩,
  ⟨73786976329232547850,5541893285,1,0⟩,
  ⟨73786976331345428490,5541893285,1,0⟩,
  ⟨37778931862957161709570,5541893285,1,0⟩,
  ⟨37778931862957161709604,5541893285,1,0⟩,
  ⟨37778931862957161710596,5541893285,1,0⟩,
  ⟨37778931862957161710630,5541893285,1,0⟩,
  ⟨37778931862957161775110,5541893285,(-1),0⟩,
  ⟨37778931862957162758148,5541893285,1,0⟩,
  ⟨37778931862957162759174,5541893285,1,0⟩,
  ⟨37778931862957195264004,5541893285,1,0⟩,
  ⟨37778931862957195264038,5541893285,1,0⟩,
  ⟨37778931862957195265030,5541893285,1,0⟩,
  ⟨37778931862957195265064,5541893285,1,0⟩,
  ⟨37778931862957195329544,5541893285,(-1),0⟩,
  ⟨37778931862957196312582,5541893285,1,0⟩,
  ⟨37778931862957196313608,5541893285,1,0⟩,
  ⟨37778931862959309193222,5541893285,1,0⟩,
  ⟨37778931862959309194248,5541893285,1,0⟩,
  ⟨37778931862991521447940,5541893285,2,0⟩,
  ⟨37778931862991521447974,5541893285,2,0⟩,
  ⟨37778931862991521448966,5541893285,1,0⟩,
  ⟨37778931862991521449000,5541893285,1,0⟩,
  ⟨37778931862991521513480,5541893285,(-1),0⟩,
  ⟨37778931862991522496518,5541893285,2,0⟩,
  ⟨37778931862991522497544,5541893285,1,0⟩,
  ⟨37778931862991555002374,5541893285,2,0⟩,
  ⟨37778931862991555002408,5541893285,2,0⟩,
  ⟨37778931862991555003400,5541893285,1,0⟩,
  ⟨37778931862991555003434,5541893285,1,0⟩,
  ⟨37778931862991555067914,5541893285,(-1),0⟩,
  ⟨37778931862991556050952,5541893285,2,0⟩,
  ⟨37778931862991556051978,5541893285,1,0⟩,
  ⟨37778931862993668931592,5541893285,2,0⟩,
  ⟨37778931862993668932618,5541893285,1,0⟩,
  ⟨37778967891754180673540,5541893285,1,0⟩,
  ⟨37778967891754180673574,5541893285,1,0⟩,
  ⟨37778967891754180674566,5541893285,1,0⟩,
  ⟨37778967891754180674600,5541893285,1,0⟩,
  ⟨37778967891754180739080,5541893285,(-1),0⟩,
  ⟨37778967891754181722118,5541893285,1,0⟩,
  ⟨37778967891754181723144,5541893285,1,0⟩,
  ⟨37778967891754214227974,5541893285,1,0⟩,
  ⟨37778967891754214228008,5541893285,1,0⟩,
  ⟨37778967891754214229000,5541893285,1,0⟩,
  ⟨37778967891754214229034,5541893285,1,0⟩,
  ⟨37778967891754214293514,5541893285,(-1),0⟩,
  ⟨37778967891754215276552,5541893285,1,0⟩,
  ⟨37778967891754215277578,5541893285,1,0⟩,
  ⟨37778967891756328157192,5541893285,1,0⟩,
  ⟨37778967891756328158218,5541893285,1,0⟩,
  ⟨37778967891788540411910,5541893285,1,0⟩,
  ⟨37778967891788540411944,5541893285,1,0⟩,
  ⟨37778967891788541460488,5541893285,1,0⟩,
  ⟨37778967891788573966344,5541893285,1,0⟩,
  ⟨37778967891788573966378,5541893285,1,0⟩,
  ⟨37778967891788575014922,5541893285,1,0⟩,
  ⟨37778967891790687895562,5541893285,1,0⟩],[1, 0, 0, 0, 0],false⟩
def pathASecondSlackPureMemoNode12 : PureFullMemoNode := ⟨[0, 1, 3, 5, 6, 8],[0, 1, 2, 3, 5, 8],[⟨32774,6650271941,(-1),0⟩,
  ⟨33587208,6650271941,(-1),0⟩,
  ⟨4,6650271942,(-1),0⟩,
  ⟨38,6650271942,(-1),0⟩,
  ⟨1048582,6650271942,(-1),0⟩,
  ⟨33554438,6650271942,(-1),0⟩,
  ⟨33554472,6650271942,(-1),0⟩,
  ⟨34603016,6650271942,(-1),0⟩,
  ⟨2147483656,6650271942,(-1),0⟩,
  ⟨1073774599,6650271973,1,0⟩,
  ⟨1073741831,6650271974,(-1),0⟩],[0, 0, 0, 0, 0, 0],true⟩
def pathASecondSlackPureMemoNode13 : PureFullMemoNode := ⟨[0, 1, 3, 5, 6, 8],[0, 1, 2, 5, 6, 8],[⟨1073741830,6650271910,0,1⟩,
  ⟨1073742856,6650271910,0,1⟩,
  ⟨35433480200,6650271910,0,1⟩,
  ⟨1073774600,6650271911,0,1⟩,
  ⟨32773,6650271941,0,1⟩,
  ⟨32775,6650271941,0,1⟩,
  ⟨33587207,6650271941,0,1⟩,
  ⟨1,6650271942,0,1⟩,
  ⟨3,6650271942,0,4⟩,
  ⟨5,6650271942,0,2⟩,
  ⟨35,6650271942,0,1⟩,
  ⟨37,6650271942,0,3⟩,
  ⟨39,6650271942,0,1⟩,
  ⟨1027,6650271942,0,1⟩,
  ⟨1029,6650271942,0,3⟩,
  ⟨1031,6650271942,0,1⟩,
  ⟨1061,6650271942,0,1⟩,
  ⟨1063,6650271942,0,2⟩,
  ⟨65541,6650271942,0,(-1)⟩,
  ⟨65543,6650271942,0,(-2)⟩,
  ⟨1048579,6650271942,0,1⟩,
  ⟨1048581,6650271942,0,3⟩,
  ⟨1048583,6650271942,0,1⟩,
  ⟨1049605,6650271942,0,1⟩,
  ⟨1049607,6650271942,0,2⟩,
  ⟨33554435,6650271942,0,1⟩,
  ⟨33554437,6650271942,0,3⟩,
  ⟨33554469,6650271942,0,1⟩,
  ⟨33554471,6650271942,0,2⟩,
  ⟨33555461,6650271942,0,1⟩,
  ⟨33555463,6650271942,0,2⟩,
  ⟨33555495,6650271942,0,1⟩,
  ⟨33555497,6650271942,0,1⟩,
  ⟨33619975,6650271942,0,(-1)⟩,
  ⟨33619977,6650271942,0,(-1)⟩,
  ⟨34603013,6650271942,0,1⟩,
  ⟨34603015,6650271942,0,2⟩,
  ⟨34604039,6650271942,0,1⟩,
  ⟨34604041,6650271942,0,1⟩,
  ⟨2147483653,6650271942,0,1⟩,
  ⟨2147483655,6650271942,0,2⟩,
  ⟨2147484679,6650271942,0,1⟩,
  ⟨2147484681,6650271942,0,1⟩,
  ⟨34359738371,6650271942,0,1⟩,
  ⟨34359738373,6650271942,0,3⟩,
  ⟨34359738375,6650271942,0,1⟩,
  ⟨34359738405,6650271942,0,1⟩,
  ⟨34359738407,6650271942,0,2⟩,
  ⟨34360786949,6650271942,0,1⟩,
  ⟨34360786951,6650271942,0,2⟩,
  ⟨34393292805,6650271942,0,1⟩,
  ⟨34393292807,6650271942,0,2⟩,
  ⟨34393292839,6650271942,0,1⟩,
  ⟨34393292841,6650271942,0,1⟩,
  ⟨34394341383,6650271942,0,1⟩,
  ⟨34394341385,6650271942,0,1⟩,
  ⟨36507222023,6650271942,0,1⟩,
  ⟨36507222025,6650271942,0,1⟩,
  ⟨32773,6650271943,0,1⟩,
  ⟨32775,6650271943,0,1⟩,
  ⟨33587207,6650271943,0,1⟩,
  ⟨1073774600,6650271973,0,1⟩,
  ⟨1073741830,6650271974,0,1⟩,
  ⟨1073742856,6650271974,0,1⟩,
  ⟨35433480200,6650271974,0,1⟩],[6, 0, 3, 0, 0, 0],false⟩
def pathASecondSlackPureMemoNode14 : PureFullMemoNode := ⟨[0, 1, 5, 6, 8, 9],[0, 1, 3, 5, 6, 8],[⟨34359771143,6650270917,0,(-1)⟩,
  ⟨34393325577,6650270917,0,(-1)⟩,
  ⟨34359738373,6650270918,0,(-1)⟩,
  ⟨34359738407,6650270918,0,(-1)⟩,
  ⟨34360786951,6650270918,0,(-1)⟩,
  ⟨34393292807,6650270918,0,(-1)⟩,
  ⟨34393292841,6650270918,0,(-1)⟩,
  ⟨34394341385,6650270918,0,(-1)⟩,
  ⟨36507222025,6650270918,0,(-1)⟩,
  ⟨35433512968,6650270949,0,1⟩,
  ⟨35433480200,6650270950,0,(-1)⟩,
  ⟨1073741830,6650271910,0,(-1)⟩,
  ⟨1073742856,6650271910,0,(-1)⟩,
  ⟨35433480200,6650271910,0,(-1)⟩,
  ⟨1073774600,6650271911,0,(-1)⟩,
  ⟨32773,6650271941,0,(-1)⟩,
  ⟨32775,6650271941,0,(-1)⟩,
  ⟨33587207,6650271941,0,(-1)⟩,
  ⟨1,6650271942,0,(-1)⟩,
  ⟨3,6650271942,0,(-4)⟩,
  ⟨5,6650271942,0,(-2)⟩,
  ⟨35,6650271942,0,(-1)⟩,
  ⟨37,6650271942,0,(-3)⟩,
  ⟨39,6650271942,0,(-1)⟩,
  ⟨1027,6650271942,0,(-1)⟩,
  ⟨1029,6650271942,0,(-3)⟩,
  ⟨1031,6650271942,0,(-1)⟩,
  ⟨1061,6650271942,0,(-1)⟩,
  ⟨1063,6650271942,0,(-2)⟩,
  ⟨65541,6650271942,0,1⟩,
  ⟨65543,6650271942,0,2⟩,
  ⟨1048579,6650271942,0,(-1)⟩,
  ⟨1048581,6650271942,0,(-3)⟩,
  ⟨1048583,6650271942,0,(-1)⟩,
  ⟨1049605,6650271942,0,(-1)⟩,
  ⟨1049607,6650271942,0,(-2)⟩,
  ⟨33554435,6650271942,0,(-1)⟩,
  ⟨33554437,6650271942,0,(-3)⟩,
  ⟨33554469,6650271942,0,(-1)⟩,
  ⟨33554471,6650271942,0,(-2)⟩,
  ⟨33555461,6650271942,0,(-1)⟩,
  ⟨33555463,6650271942,0,(-2)⟩,
  ⟨33555495,6650271942,0,(-1)⟩,
  ⟨33555497,6650271942,0,(-1)⟩,
  ⟨33619975,6650271942,0,1⟩,
  ⟨33619977,6650271942,0,1⟩,
  ⟨34603013,6650271942,0,(-1)⟩,
  ⟨34603015,6650271942,0,(-2)⟩,
  ⟨34604039,6650271942,0,(-1)⟩,
  ⟨34604041,6650271942,0,(-1)⟩,
  ⟨2147483653,6650271942,0,(-1)⟩,
  ⟨2147483655,6650271942,0,(-2)⟩,
  ⟨2147484679,6650271942,0,(-1)⟩,
  ⟨2147484681,6650271942,0,(-1)⟩,
  ⟨34359738371,6650271942,0,(-1)⟩,
  ⟨34359738373,6650271942,0,(-3)⟩,
  ⟨34359738375,6650271942,0,(-1)⟩,
  ⟨34359738405,6650271942,0,(-1)⟩,
  ⟨34359738407,6650271942,0,(-2)⟩,
  ⟨34360786949,6650271942,0,(-1)⟩,
  ⟨34360786951,6650271942,0,(-2)⟩,
  ⟨34393292805,6650271942,0,(-1)⟩,
  ⟨34393292807,6650271942,0,(-2)⟩,
  ⟨34393292839,6650271942,0,(-1)⟩,
  ⟨34393292841,6650271942,0,(-1)⟩,
  ⟨34394341383,6650271942,0,(-1)⟩,
  ⟨34394341385,6650271942,0,(-1)⟩,
  ⟨36507222023,6650271942,0,(-1)⟩,
  ⟨36507222025,6650271942,0,(-1)⟩,
  ⟨32773,6650271943,0,(-1)⟩,
  ⟨32775,6650271943,0,(-1)⟩,
  ⟨33587207,6650271943,0,(-1)⟩,
  ⟨1073774600,6650271973,0,(-1)⟩,
  ⟨1073741830,6650271974,0,(-1)⟩,
  ⟨1073742856,6650271974,0,(-1)⟩,
  ⟨35433480200,6650271974,0,(-1)⟩],[0, 0, 3, 0, 2, 0],false⟩
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pathASecondSlackPureMemoNode15 : PureFullMemoNode := ⟨[0, 1, 5, 6, 8, 9],[0, 1, 4, 5, 6, 8],[],[0, 0, 0, 0, 0, 0],true⟩
def pathASecondSlackPureMemoNode16 : PureFullMemoNode := ⟨[0, 1, 5, 6, 8, 9],[0, 1, 5, 6, 8, 9],[⟨1073741829,6650271910,1,0⟩,
  ⟨1073742855,6650271910,1,0⟩,
  ⟨35433480199,6650271910,2,0⟩,
  ⟨35433481225,6650271910,1,0⟩,
  ⟨36028798092705799,6650271910,1,0⟩,
  ⟨36028798092706825,6650271910,1,0⟩,
  ⟨36028832452444169,6650271910,1,0⟩,
  ⟨1073774599,6650271911,1,0⟩,
  ⟨35433512969,6650271911,1,0⟩,
  ⟨36028798092738569,6650271911,1,0⟩,
  ⟨32772,6650271941,1,0⟩,
  ⟨32774,6650271941,1,0⟩,
  ⟨33587206,6650271941,1,0⟩,
  ⟨34359771142,6650271941,1,0⟩,
  ⟨34359771144,6650271941,1,0⟩,
  ⟨34393325576,6650271941,1,0⟩,
  ⟨36028797018996742,6650271941,1,0⟩,
  ⟨36028797018996744,6650271941,1,0⟩,
  ⟨36028797052551176,6650271941,1,0⟩,
  ⟨0,6650271942,1,0⟩,
  ⟨2,6650271942,4,0⟩,
  ⟨4,6650271942,2,0⟩,
  ⟨34,6650271942,1,0⟩,
  ⟨36,6650271942,3,0⟩,
  ⟨38,6650271942,1,0⟩,
  ⟨1026,6650271942,1,0⟩,
  ⟨1028,6650271942,3,0⟩,
  ⟨1030,6650271942,1,0⟩,
  ⟨1060,6650271942,1,0⟩,
  ⟨1062,6650271942,2,0⟩,
  ⟨65540,6650271942,(-1),0⟩,
  ⟨65542,6650271942,(-2),0⟩,
  ⟨1048578,6650271942,1,0⟩,
  ⟨1048580,6650271942,3,0⟩,
  ⟨1048582,6650271942,1,0⟩,
  ⟨1049604,6650271942,1,0⟩,
  ⟨1049606,6650271942,2,0⟩,
  ⟨33554434,6650271942,1,0⟩,
  ⟨33554436,6650271942,3,0⟩,
  ⟨33554468,6650271942,1,0⟩,
  ⟨33554470,6650271942,2,0⟩,
  ⟨33555460,6650271942,1,0⟩,
  ⟨33555462,6650271942,2,0⟩,
  ⟨33555494,6650271942,1,0⟩,
  ⟨33555496,6650271942,1,0⟩,
  ⟨33619974,6650271942,(-1),0⟩,
  ⟨33619976,6650271942,(-1),0⟩,
  ⟨34603012,6650271942,1,0⟩,
  ⟨34603014,6650271942,2,0⟩,
  ⟨34604038,6650271942,1,0⟩,
  ⟨34604040,6650271942,1,0⟩,
  ⟨2147483652,6650271942,1,0⟩,
  ⟨2147483654,6650271942,2,0⟩,
  ⟨2147484678,6650271942,1,0⟩,
  ⟨2147484680,6650271942,1,0⟩,
  ⟨34359738370,6650271942,2,0⟩,
  ⟨34359738372,6650271942,7,0⟩,
  ⟨34359738374,6650271942,3,0⟩,
  ⟨34359738404,6650271942,2,0⟩,
  ⟨34359738406,6650271942,5,0⟩,
  ⟨34359738408,6650271942,1,0⟩,
  ⟨34359739396,6650271942,1,0⟩,
  ⟨34359739398,6650271942,3,0⟩,
  ⟨34359739400,6650271942,1,0⟩,
  ⟨34359739430,6650271942,1,0⟩,
  ⟨34359739432,6650271942,2,0⟩,
  ⟨34359803910,6650271942,(-1),0⟩,
  ⟨34359803912,6650271942,(-2),0⟩,
  ⟨34360786948,6650271942,2,0⟩,
  ⟨34360786950,6650271942,5,0⟩,
  ⟨34360786952,6650271942,1,0⟩,
  ⟨34360787974,6650271942,1,0⟩,
  ⟨34360787976,6650271942,2,0⟩,
  ⟨34393292804,6650271942,2,0⟩,
  ⟨34393292806,6650271942,5,0⟩,
  ⟨34393292838,6650271942,2,0⟩,
  ⟨34393292840,6650271942,3,0⟩,
  ⟨34393293830,6650271942,1,0⟩,
  ⟨34393293832,6650271942,2,0⟩,
  ⟨34393293864,6650271942,1,0⟩,
  ⟨34393293866,6650271942,1,0⟩,
  ⟨34393358344,6650271942,(-1),0⟩,
  ⟨34393358346,6650271942,(-1),0⟩,
  ⟨34394341382,6650271942,2,0⟩,
  ⟨34394341384,6650271942,3,0⟩,
  ⟨34394342408,6650271942,1,0⟩,
  ⟨34394342410,6650271942,1,0⟩,
  ⟨36507222022,6650271942,2,0⟩,
  ⟨36507222024,6650271942,3,0⟩,
  ⟨36507223048,6650271942,1,0⟩,
  ⟨36507223050,6650271942,1,0⟩,
  ⟨36028797018963970,6650271942,1,0⟩,
  ⟨36028797018963972,6650271942,4,0⟩,
  ⟨36028797018963974,6650271942,2,0⟩,
  ⟨36028797018964004,6650271942,1,0⟩,
  ⟨36028797018964006,6650271942,3,0⟩,
  ⟨36028797018964008,6650271942,1,0⟩,
  ⟨36028797018964996,6650271942,1,0⟩,
  ⟨36028797018964998,6650271942,3,0⟩,
  ⟨36028797018965000,6650271942,1,0⟩,
  ⟨36028797018965030,6650271942,1,0⟩,
  ⟨36028797018965032,6650271942,2,0⟩,
  ⟨36028797019029510,6650271942,(-1),0⟩,
  ⟨36028797019029512,6650271942,(-2),0⟩,
  ⟨36028797020012548,6650271942,1,0⟩,
  ⟨36028797020012550,6650271942,3,0⟩,
  ⟨36028797020012552,6650271942,1,0⟩,
  ⟨36028797020013574,6650271942,1,0⟩,
  ⟨36028797020013576,6650271942,2,0⟩,
  ⟨36028797052518404,6650271942,1,0⟩,
  ⟨36028797052518406,6650271942,3,0⟩,
  ⟨36028797052518438,6650271942,1,0⟩,
  ⟨36028797052518440,6650271942,2,0⟩,
  ⟨36028797052519430,6650271942,1,0⟩,
  ⟨36028797052519432,6650271942,2,0⟩,
  ⟨36028797052519464,6650271942,1,0⟩,
  ⟨36028797052519466,6650271942,1,0⟩,
  ⟨36028797052583944,6650271942,(-1),0⟩,
  ⟨36028797052583946,6650271942,(-1),0⟩,
  ⟨36028797053566982,6650271942,1,0⟩,
  ⟨36028797053566984,6650271942,2,0⟩,
  ⟨36028797053568008,6650271942,1,0⟩,
  ⟨36028797053568010,6650271942,1,0⟩,
  ⟨36028799166447622,6650271942,1,0⟩,
  ⟨36028799166447624,6650271942,2,0⟩,
  ⟨36028799166448648,6650271942,1,0⟩,
  ⟨36028799166448650,6650271942,1,0⟩,
  ⟨36028831378702340,6650271942,1,0⟩,
  ⟨36028831378702342,6650271942,3,0⟩,
  ⟨36028831378702344,6650271942,1,0⟩,
  ⟨36028831378702374,6650271942,1,0⟩,
  ⟨36028831378702376,6650271942,2,0⟩,
  ⟨36028831379750918,6650271942,1,0⟩,
  ⟨36028831379750920,6650271942,2,0⟩,
  ⟨36028831412256774,6650271942,1,0⟩,
  ⟨36028831412256776,6650271942,2,0⟩,
  ⟨36028831412256808,6650271942,1,0⟩,
  ⟨36028831412256810,6650271942,1,0⟩,
  ⟨36028831413305352,6650271942,1,0⟩,
  ⟨36028831413305354,6650271942,1,0⟩,
  ⟨36028833526185992,6650271942,1,0⟩,
  ⟨36028833526185994,6650271942,1,0⟩,
  ⟨32772,6650271943,1,0⟩,
  ⟨32774,6650271943,1,0⟩,
  ⟨33587206,6650271943,1,0⟩,
  ⟨34359771142,6650271943,1,0⟩,
  ⟨34359771144,6650271943,1,0⟩,
  ⟨34393325576,6650271943,1,0⟩,
  ⟨36028797018996742,6650271943,1,0⟩,
  ⟨36028797018996744,6650271943,1,0⟩,
  ⟨36028797052551176,6650271943,1,0⟩,
  ⟨1073774599,6650271973,1,0⟩,
  ⟨35433512969,6650271973,1,0⟩,
  ⟨36028798092738569,6650271973,1,0⟩,
  ⟨1073741829,6650271974,1,0⟩,
  ⟨1073742855,6650271974,1,0⟩,
  ⟨35433480199,6650271974,2,0⟩,
  ⟨35433481225,6650271974,1,0⟩,
  ⟨36028798092705799,6650271974,1,0⟩,
  ⟨36028798092706825,6650271974,1,0⟩,
  ⟨36028832452444169,6650271974,1,0⟩],[0, 0, 0, 4, 0, 3],false⟩
def pathASecondSlackPureMemoNode17 : PureFullMemoNode := ⟨[0, 1, 5, 6, 8, 9],[0, 1, 5, 6, 8, 11],[⟨36893488148492845063,6683826342,0,(-1)⟩,
  ⟨36893488148492846089,6683826342,0,(-1)⟩,
  ⟨36893488182852583433,6683826342,0,(-1)⟩,
  ⟨36893488148492877833,6683826343,0,(-1)⟩,
  ⟨36893488147419136006,6683826373,0,(-1)⟩,
  ⟨36893488147419136008,6683826373,0,(-1)⟩,
  ⟨36893488147452690440,6683826373,0,(-1)⟩,
  ⟨36893488147419103234,6683826374,0,(-1)⟩,
  ⟨36893488147419103236,6683826374,0,(-4)⟩,
  ⟨36893488147419103238,6683826374,0,(-2)⟩,
  ⟨36893488147419103268,6683826374,0,(-1)⟩,
  ⟨36893488147419103270,6683826374,0,(-3)⟩,
  ⟨36893488147419103272,6683826374,0,(-1)⟩,
  ⟨36893488147419104260,6683826374,0,(-1)⟩,
  ⟨36893488147419104262,6683826374,0,(-3)⟩,
  ⟨36893488147419104264,6683826374,0,(-1)⟩,
  ⟨36893488147419104294,6683826374,0,(-1)⟩,
  ⟨36893488147419104296,6683826374,0,(-2)⟩,
  ⟨36893488147419168774,6683826374,0,1⟩,
  ⟨36893488147419168776,6683826374,0,2⟩,
  ⟨36893488147420151812,6683826374,0,(-1)⟩,
  ⟨36893488147420151814,6683826374,0,(-3)⟩,
  ⟨36893488147420151816,6683826374,0,(-1)⟩,
  ⟨36893488147420152838,6683826374,0,(-1)⟩,
  ⟨36893488147420152840,6683826374,0,(-2)⟩,
  ⟨36893488147452657668,6683826374,0,(-1)⟩,
  ⟨36893488147452657670,6683826374,0,(-3)⟩,
  ⟨36893488147452657702,6683826374,0,(-1)⟩,
  ⟨36893488147452657704,6683826374,0,(-2)⟩,
  ⟨36893488147452658694,6683826374,0,(-1)⟩,
  ⟨36893488147452658696,6683826374,0,(-2)⟩,
  ⟨36893488147452658728,6683826374,0,(-1)⟩,
  ⟨36893488147452658730,6683826374,0,(-1)⟩,
  ⟨36893488147452723208,6683826374,0,1⟩,
  ⟨36893488147452723210,6683826374,0,1⟩,
  ⟨36893488147453706246,6683826374,0,(-1)⟩,
  ⟨36893488147453706248,6683826374,0,(-2)⟩,
  ⟨36893488147453707272,6683826374,0,(-1)⟩,
  ⟨36893488147453707274,6683826374,0,(-1)⟩,
  ⟨36893488149566586886,6683826374,0,(-1)⟩,
  ⟨36893488149566586888,6683826374,0,(-2)⟩,
  ⟨36893488149566587912,6683826374,0,(-1)⟩,
  ⟨36893488149566587914,6683826374,0,(-1)⟩,
  ⟨36893488181778841604,6683826374,0,(-1)⟩,
  ⟨36893488181778841606,6683826374,0,(-3)⟩,
  ⟨36893488181778841608,6683826374,0,(-1)⟩,
  ⟨36893488181778841638,6683826374,0,(-1)⟩,
  ⟨36893488181778841640,6683826374,0,(-2)⟩,
  ⟨36893488181779890182,6683826374,0,(-1)⟩,
  ⟨36893488181779890184,6683826374,0,(-2)⟩,
  ⟨36893488181812396038,6683826374,0,(-1)⟩,
  ⟨36893488181812396040,6683826374,0,(-2)⟩,
  ⟨36893488181812396072,6683826374,0,(-1)⟩,
  ⟨36893488181812396074,6683826374,0,(-1)⟩,
  ⟨36893488181813444616,6683826374,0,(-1)⟩,
  ⟨36893488181813444618,6683826374,0,(-1)⟩,
  ⟨36893488183926325256,6683826374,0,(-1)⟩,
  ⟨36893488183926325258,6683826374,0,(-1)⟩,
  ⟨36893488147419136006,6683826375,0,(-1)⟩,
  ⟨36893488147419136008,6683826375,0,(-1)⟩,
  ⟨36893488147452690440,6683826375,0,(-1)⟩,
  ⟨36893488148492877833,6683826405,0,(-1)⟩,
  ⟨36893488148492845063,6683826406,0,(-1)⟩,
  ⟨36893488148492846089,6683826406,0,(-1)⟩,
  ⟨36893488182852583433,6683826406,0,(-1)⟩],[0, 0, 0, 5, 0, 3],false⟩
def pathASecondSlackPureMemoNode18 : PureFullMemoNode := ⟨[0, 1, 5, 6, 8, 9],[1, 3, 5, 6, 8, 9],[⟨32773,6650271941,0,(-1)⟩,
  ⟨33587207,6650271941,0,(-1)⟩,
  ⟨34359771143,6650271941,0,(-1)⟩,
  ⟨34393325577,6650271941,0,(-1)⟩,
  ⟨36028797018996743,6650271941,0,(-1)⟩,
  ⟨36028797052551177,6650271941,0,(-1)⟩,
  ⟨1,6650271942,0,(-1)⟩,
  ⟨3,6650271942,0,(-2)⟩,
  ⟨35,6650271942,0,(-1)⟩,
  ⟨37,6650271942,0,(-1)⟩,
  ⟨1027,6650271942,0,(-1)⟩,
  ⟨1029,6650271942,0,(-1)⟩,
  ⟨1061,6650271942,0,(-1)⟩,
  ⟨65541,6650271942,0,1⟩,
  ⟨1048579,6650271942,0,(-1)⟩,
  ⟨1048581,6650271942,0,(-1)⟩,
  ⟨1049605,6650271942,0,(-1)⟩,
  ⟨33554435,6650271942,0,(-1)⟩,
  ⟨33554437,6650271942,0,(-2)⟩,
  ⟨33554469,6650271942,0,(-1)⟩,
  ⟨33554471,6650271942,0,(-1)⟩,
  ⟨33555461,6650271942,0,(-1)⟩,
  ⟨33555463,6650271942,0,(-1)⟩,
  ⟨33555495,6650271942,0,(-1)⟩,
  ⟨33619975,6650271942,0,1⟩,
  ⟨34603013,6650271942,0,(-1)⟩,
  ⟨34603015,6650271942,0,(-1)⟩,
  ⟨34604039,6650271942,0,(-1)⟩,
  ⟨2147483653,6650271942,0,(-1)⟩,
  ⟨2147483655,6650271942,0,(-1)⟩,
  ⟨2147484679,6650271942,0,(-1)⟩,
  ⟨34359738371,6650271942,0,(-2)⟩,
  ⟨34359738373,6650271942,0,(-3)⟩,
  ⟨34359738405,6650271942,0,(-2)⟩,
  ⟨34359738407,6650271942,0,(-1)⟩,
  ⟨34359739397,6650271942,0,(-1)⟩,
  ⟨34359739399,6650271942,0,(-1)⟩,
  ⟨34359739431,6650271942,0,(-1)⟩,
  ⟨34359803911,6650271942,0,1⟩,
  ⟨34360786949,6650271942,0,(-2)⟩,
  ⟨34360786951,6650271942,0,(-1)⟩,
  ⟨34360787975,6650271942,0,(-1)⟩,
  ⟨34393292805,6650271942,0,(-2)⟩,
  ⟨34393292807,6650271942,0,(-3)⟩,
  ⟨34393292839,6650271942,0,(-2)⟩,
  ⟨34393292841,6650271942,0,(-1)⟩,
  ⟨34393293831,6650271942,0,(-1)⟩,
  ⟨34393293833,6650271942,0,(-1)⟩,
  ⟨34393293865,6650271942,0,(-1)⟩,
  ⟨34393358345,6650271942,0,1⟩,
  ⟨34394341383,6650271942,0,(-2)⟩,
  ⟨34394341385,6650271942,0,(-1)⟩,
  ⟨34394342409,6650271942,0,(-1)⟩,
  ⟨36507222023,6650271942,0,(-2)⟩,
  ⟨36507222025,6650271942,0,(-1)⟩,
  ⟨36507223049,6650271942,0,(-1)⟩,
  ⟨36028797018963971,6650271942,0,(-1)⟩,
  ⟨36028797018963973,6650271942,0,(-2)⟩,
  ⟨36028797018964005,6650271942,0,(-1)⟩,
  ⟨36028797018964007,6650271942,0,(-1)⟩,
  ⟨36028797018964997,6650271942,0,(-1)⟩,
  ⟨36028797018964999,6650271942,0,(-1)⟩,
  ⟨36028797018965031,6650271942,0,(-1)⟩,
  ⟨36028797019029511,6650271942,0,1⟩,
  ⟨36028797020012549,6650271942,0,(-1)⟩,
  ⟨36028797020012551,6650271942,0,(-1)⟩,
  ⟨36028797020013575,6650271942,0,(-1)⟩,
  ⟨36028797052518405,6650271942,0,(-1)⟩,
  ⟨36028797052518407,6650271942,0,(-2)⟩,
  ⟨36028797052518439,6650271942,0,(-1)⟩,
  ⟨36028797052518441,6650271942,0,(-1)⟩,
  ⟨36028797052519431,6650271942,0,(-1)⟩,
  ⟨36028797052519433,6650271942,0,(-1)⟩,
  ⟨36028797052519465,6650271942,0,(-1)⟩,
  ⟨36028797052583945,6650271942,0,1⟩,
  ⟨36028797053566983,6650271942,0,(-1)⟩,
  ⟨36028797053566985,6650271942,0,(-1)⟩,
  ⟨36028797053568009,6650271942,0,(-1)⟩,
  ⟨36028799166447623,6650271942,0,(-1)⟩,
  ⟨36028799166447625,6650271942,0,(-1)⟩,
  ⟨36028799166448649,6650271942,0,(-1)⟩,
  ⟨36028831378702341,6650271942,0,(-1)⟩,
  ⟨36028831378702343,6650271942,0,(-1)⟩,
  ⟨36028831378702375,6650271942,0,(-1)⟩,
  ⟨36028831379750919,6650271942,0,(-1)⟩,
  ⟨36028831412256775,6650271942,0,(-1)⟩,
  ⟨36028831412256777,6650271942,0,(-1)⟩,
  ⟨36028831412256809,6650271942,0,(-1)⟩,
  ⟨36028831413305353,6650271942,0,(-1)⟩,
  ⟨36028833526185993,6650271942,0,(-1)⟩,
  ⟨32773,6650271943,0,(-1)⟩,
  ⟨33587207,6650271943,0,(-1)⟩,
  ⟨34359771143,6650271943,0,(-1)⟩,
  ⟨34393325577,6650271943,0,(-1)⟩,
  ⟨36028797018996743,6650271943,0,(-1)⟩,
  ⟨36028797052551177,6650271943,0,(-1)⟩,
  ⟨35433480200,6650272934,0,(-1)⟩,
  ⟨35433512968,6650272935,0,1⟩,
  ⟨34359738373,6650272966,0,(-1)⟩,
  ⟨34359738407,6650272966,0,(-1)⟩,
  ⟨34360786951,6650272966,0,(-1)⟩,
  ⟨34393292807,6650272966,0,(-1)⟩,
  ⟨34393292841,6650272966,0,(-1)⟩,
  ⟨34394341385,6650272966,0,(-1)⟩,
  ⟨36507222025,6650272966,0,(-1)⟩,
  ⟨34359771143,6650272967,0,(-1)⟩,
  ⟨34393325577,6650272967,0,(-1)⟩],[0, 0, 0, 0, 0, 0],true⟩
def pathASecondSlackPureMemoNode19 : PureFullMemoNode := ⟨[0, 1, 5, 6, 8, 9],[1, 3, 5, 6, 8, 11],[⟨36893488147419136007,6683826373,(-1),0⟩,
  ⟨36893488147452690441,6683826373,(-1),0⟩,
  ⟨36893488147419103235,6683826374,(-1),0⟩,
  ⟨36893488147419103237,6683826374,(-2),0⟩,
  ⟨36893488147419103269,6683826374,(-1),0⟩,
  ⟨36893488147419103271,6683826374,(-1),0⟩,
  ⟨36893488147419104261,6683826374,(-1),0⟩,
  ⟨36893488147419104263,6683826374,(-1),0⟩,
  ⟨36893488147419104295,6683826374,(-1),0⟩,
  ⟨36893488147419168775,6683826374,1,0⟩,
  ⟨36893488147420151813,6683826374,(-1),0⟩,
  ⟨36893488147420151815,6683826374,(-1),0⟩,
  ⟨36893488147420152839,6683826374,(-1),0⟩,
  ⟨36893488147452657669,6683826374,(-1),0⟩,
  ⟨36893488147452657671,6683826374,(-2),0⟩,
  ⟨36893488147452657703,6683826374,(-1),0⟩,
  ⟨36893488147452657705,6683826374,(-1),0⟩,
  ⟨36893488147452658695,6683826374,(-1),0⟩,
  ⟨36893488147452658697,6683826374,(-1),0⟩,
  ⟨36893488147452658729,6683826374,(-1),0⟩,
  ⟨36893488147452723209,6683826374,1,0⟩,
  ⟨36893488147453706247,6683826374,(-1),0⟩,
  ⟨36893488147453706249,6683826374,(-1),0⟩,
  ⟨36893488147453707273,6683826374,(-1),0⟩,
  ⟨36893488149566586887,6683826374,(-1),0⟩,
  ⟨36893488149566586889,6683826374,(-1),0⟩,
  ⟨36893488149566587913,6683826374,(-1),0⟩,
  ⟨36893488181778841605,6683826374,(-1),0⟩,
  ⟨36893488181778841607,6683826374,(-1),0⟩,
  ⟨36893488181778841639,6683826374,(-1),0⟩,
  ⟨36893488181779890183,6683826374,(-1),0⟩,
  ⟨36893488181812396039,6683826374,(-1),0⟩,
  ⟨36893488181812396041,6683826374,(-1),0⟩,
  ⟨36893488181812396073,6683826374,(-1),0⟩,
  ⟨36893488181813444617,6683826374,(-1),0⟩,
  ⟨36893488183926325257,6683826374,(-1),0⟩,
  ⟨36893488147419136007,6683826375,(-1),0⟩,
  ⟨36893488147452690441,6683826375,(-1),0⟩],[0, 0, 0, 0, 0, 0],true⟩
def pathASecondSlackPureMemoNode20 : PureFullMemoNode := ⟨[1, 3, 5, 6, 9, 11],[0, 1, 2, 6, 9, 11],[⟨3,6650271942,0,1⟩,
  ⟨1029,6650271942,0,1⟩,
  ⟨34359738373,6650271942,0,2⟩,
  ⟨34359739399,6650271942,0,1⟩,
  ⟨36028797018963973,6650271942,0,1⟩,
  ⟨36028797018964999,6650271942,0,1⟩,
  ⟨36028831378702343,6650271942,0,1⟩,
  ⟨1152921504606846981,6650271942,0,1⟩,
  ⟨1152921504606848007,6650271942,0,1⟩,
  ⟨1152921538966585351,6650271942,0,2⟩,
  ⟨1152921538966586377,6650271942,0,1⟩,
  ⟨1188950301625810951,6650271942,0,1⟩,
  ⟨1188950301625811977,6650271942,0,1⟩,
  ⟨1188950335985549321,6650271942,0,1⟩,
  ⟨73786976294838206471,6650271942,0,1⟩,
  ⟨73786976294838207497,6650271942,0,1⟩,
  ⟨73786976329197944841,6650271942,0,1⟩,
  ⟨37778931862957161709573,6650271942,0,1⟩,
  ⟨37778931862957161710599,6650271942,0,1⟩,
  ⟨37778931862991521447943,6650271942,0,2⟩,
  ⟨37778931862991521448969,6650271942,0,1⟩,
  ⟨37778967891754180673543,6650271942,0,1⟩,
  ⟨37778967891754180674569,6650271942,0,1⟩,
  ⟨37778967891788540411913,6650271942,0,1⟩,
  ⟨32773,6650271943,0,1⟩,
  ⟨34359771143,6650271943,0,1⟩,
  ⟨36028797018996743,6650271943,0,1⟩,
  ⟨1152921504606879751,6650271943,0,1⟩,
  ⟨1152921538966618121,6650271943,0,1⟩,
  ⟨1188950301625843721,6650271943,0,1⟩,
  ⟨73786976294838239241,6650271943,0,1⟩,
  ⟨37778931862957161742343,6650271943,0,1⟩,
  ⟨37778931862991521480713,6650271943,0,1⟩,
  ⟨37778967891754180706313,6650271943,0,1⟩,
  ⟨36893488147419103238,6683826374,0,1⟩,
  ⟨36893488147419104264,6683826374,0,1⟩,
  ⟨36893488181778841608,6683826374,0,1⟩,
  ⟨36893488147419136008,6683826375,0,1⟩,
  ⟨36893488181778841608,6683827398,0,1⟩,
  ⟨36893488181778874376,6683827399,0,(-1)⟩],[0, 0, 0, 0, 0, 0],true⟩
def pathASecondSlackPureMemoNode21 : PureFullMemoNode := ⟨[1, 3, 5, 6, 9, 11],[1, 2, 5, 6, 9, 11],[⟨32773,6650271941,0,1⟩,
  ⟨34359771143,6650271941,0,1⟩,
  ⟨36028797018996743,6650271941,0,1⟩,
  ⟨1152921504606879751,6650271941,0,1⟩,
  ⟨1152921538966618121,6650271941,0,1⟩,
  ⟨1188950301625843721,6650271941,0,1⟩,
  ⟨73786976294838239241,6650271941,0,1⟩,
  ⟨37778931862957161742343,6650271941,0,1⟩,
  ⟨37778931862991521480713,6650271941,0,1⟩,
  ⟨37778967891754180706313,6650271941,0,1⟩,
  ⟨1,6650271942,0,1⟩,
  ⟨3,6650271942,0,2⟩,
  ⟨35,6650271942,0,1⟩,
  ⟨37,6650271942,0,1⟩,
  ⟨1027,6650271942,0,1⟩,
  ⟨1029,6650271942,0,1⟩,
  ⟨1061,6650271942,0,1⟩,
  ⟨65541,6650271942,0,(-1)⟩,
  ⟨1048579,6650271942,0,1⟩,
  ⟨1048581,6650271942,0,1⟩,
  ⟨1049605,6650271942,0,1⟩,
  ⟨34359738371,6650271942,0,2⟩,
  ⟨34359738373,6650271942,0,3⟩,
  ⟨34359738405,6650271942,0,2⟩,
  ⟨34359738407,6650271942,0,1⟩,
  ⟨34359739397,6650271942,0,1⟩,
  ⟨34359739399,6650271942,0,1⟩,
  ⟨34359739431,6650271942,0,1⟩,
  ⟨34359803911,6650271942,0,(-1)⟩,
  ⟨34360786949,6650271942,0,2⟩,
  ⟨34360786951,6650271942,0,1⟩,
  ⟨34360787975,6650271942,0,1⟩,
  ⟨36028797018963971,6650271942,0,1⟩,
  ⟨36028797018963973,6650271942,0,2⟩,
  ⟨36028797018964005,6650271942,0,1⟩,
  ⟨36028797018964007,6650271942,0,1⟩,
  ⟨36028797018964997,6650271942,0,1⟩,
  ⟨36028797018964999,6650271942,0,1⟩,
  ⟨36028797018965031,6650271942,0,1⟩,
  ⟨36028797019029511,6650271942,0,(-1)⟩,
  ⟨36028797020012549,6650271942,0,1⟩,
  ⟨36028797020012551,6650271942,0,1⟩,
  ⟨36028797020013575,6650271942,0,1⟩,
  ⟨36028831378702341,6650271942,0,1⟩,
  ⟨36028831378702343,6650271942,0,1⟩,
  ⟨36028831378702375,6650271942,0,1⟩,
  ⟨36028831379750919,6650271942,0,1⟩,
  ⟨1152921504606846979,6650271942,0,1⟩,
  ⟨1152921504606846981,6650271942,0,2⟩,
  ⟨1152921504606847013,6650271942,0,1⟩,
  ⟨1152921504606847015,6650271942,0,1⟩,
  ⟨1152921504606848005,6650271942,0,1⟩,
  ⟨1152921504606848007,6650271942,0,1⟩,
  ⟨1152921504606848039,6650271942,0,1⟩,
  ⟨1152921504606912519,6650271942,0,(-1)⟩,
  ⟨1152921504607895557,6650271942,0,1⟩,
  ⟨1152921504607895559,6650271942,0,1⟩,
  ⟨1152921504607896583,6650271942,0,1⟩,
  ⟨1152921538966585349,6650271942,0,2⟩,
  ⟨1152921538966585351,6650271942,0,3⟩,
  ⟨1152921538966585383,6650271942,0,2⟩,
  ⟨1152921538966585385,6650271942,0,1⟩,
  ⟨1152921538966586375,6650271942,0,1⟩,
  ⟨1152921538966586377,6650271942,0,1⟩,
  ⟨1152921538966586409,6650271942,0,1⟩,
  ⟨1152921538966650889,6650271942,0,(-1)⟩,
  ⟨1152921538967633927,6650271942,0,2⟩,
  ⟨1152921538967633929,6650271942,0,1⟩,
  ⟨1152921538967634953,6650271942,0,1⟩,
  ⟨1188950301625810949,6650271942,0,1⟩,
  ⟨1188950301625810951,6650271942,0,2⟩,
  ⟨1188950301625810983,6650271942,0,1⟩,
  ⟨1188950301625810985,6650271942,0,1⟩,
  ⟨1188950301625811975,6650271942,0,1⟩,
  ⟨1188950301625811977,6650271942,0,1⟩,
  ⟨1188950301625812009,6650271942,0,1⟩,
  ⟨1188950301625876489,6650271942,0,(-1)⟩,
  ⟨1188950301626859527,6650271942,0,1⟩,
  ⟨1188950301626859529,6650271942,0,1⟩,
  ⟨1188950301626860553,6650271942,0,1⟩,
  ⟨1188950335985549319,6650271942,0,1⟩,
  ⟨1188950335985549321,6650271942,0,1⟩,
  ⟨1188950335985549353,6650271942,0,1⟩,
  ⟨1188950335986597897,6650271942,0,1⟩,
  ⟨73786976294838206469,6650271942,0,1⟩,
  ⟨73786976294838206471,6650271942,0,2⟩,
  ⟨73786976294838206503,6650271942,0,1⟩,
  ⟨73786976294838206505,6650271942,0,1⟩,
  ⟨73786976294838207495,6650271942,0,1⟩,
  ⟨73786976294838207497,6650271942,0,1⟩,
  ⟨73786976294838207529,6650271942,0,1⟩,
  ⟨73786976294838272009,6650271942,0,(-1)⟩,
  ⟨73786976294839255047,6650271942,0,1⟩,
  ⟨73786976294839255049,6650271942,0,1⟩,
  ⟨73786976294839256073,6650271942,0,1⟩,
  ⟨73786976329197944839,6650271942,0,1⟩,
  ⟨73786976329197944841,6650271942,0,1⟩,
  ⟨73786976329197944873,6650271942,0,1⟩,
  ⟨73786976329198993417,6650271942,0,1⟩,
  ⟨37778931862957161709571,6650271942,0,1⟩,
  ⟨37778931862957161709573,6650271942,0,2⟩,
  ⟨37778931862957161709605,6650271942,0,1⟩,
  ⟨37778931862957161709607,6650271942,0,1⟩,
  ⟨37778931862957161710597,6650271942,0,1⟩,
  ⟨37778931862957161710599,6650271942,0,1⟩,
  ⟨37778931862957161710631,6650271942,0,1⟩,
  ⟨37778931862957161775111,6650271942,0,(-1)⟩,
  ⟨37778931862957162758149,6650271942,0,1⟩,
  ⟨37778931862957162758151,6650271942,0,1⟩,
  ⟨37778931862957162759175,6650271942,0,1⟩,
  ⟨37778931862991521447941,6650271942,0,2⟩,
  ⟨37778931862991521447943,6650271942,0,3⟩,
  ⟨37778931862991521447975,6650271942,0,2⟩,
  ⟨37778931862991521447977,6650271942,0,1⟩,
  ⟨37778931862991521448967,6650271942,0,1⟩,
  ⟨37778931862991521448969,6650271942,0,1⟩,
  ⟨37778931862991521449001,6650271942,0,1⟩,
  ⟨37778931862991521513481,6650271942,0,(-1)⟩,
  ⟨37778931862991522496519,6650271942,0,2⟩,
  ⟨37778931862991522496521,6650271942,0,1⟩,
  ⟨37778931862991522497545,6650271942,0,1⟩,
  ⟨37778967891754180673541,6650271942,0,1⟩,
  ⟨37778967891754180673543,6650271942,0,2⟩,
  ⟨37778967891754180673575,6650271942,0,1⟩,
  ⟨37778967891754180673577,6650271942,0,1⟩,
  ⟨37778967891754180674567,6650271942,0,1⟩,
  ⟨37778967891754180674569,6650271942,0,1⟩,
  ⟨37778967891754180674601,6650271942,0,1⟩,
  ⟨37778967891754180739081,6650271942,0,(-1)⟩,
  ⟨37778967891754181722119,6650271942,0,1⟩,
  ⟨37778967891754181722121,6650271942,0,1⟩,
  ⟨37778967891754181723145,6650271942,0,1⟩,
  ⟨37778967891788540411911,6650271942,0,1⟩,
  ⟨37778967891788540411913,6650271942,0,1⟩,
  ⟨37778967891788540411945,6650271942,0,1⟩,
  ⟨37778967891788541460489,6650271942,0,1⟩,
  ⟨32773,6650271943,0,1⟩,
  ⟨34359771143,6650271943,0,1⟩,
  ⟨36028797018996743,6650271943,0,1⟩,
  ⟨1152921504606879751,6650271943,0,1⟩,
  ⟨1152921538966618121,6650271943,0,1⟩,
  ⟨1188950301625843721,6650271943,0,1⟩,
  ⟨73786976294838239241,6650271943,0,1⟩,
  ⟨37778931862957161742343,6650271943,0,1⟩,
  ⟨37778931862991521480713,6650271943,0,1⟩,
  ⟨37778967891754180706313,6650271943,0,1⟩,
  ⟨36893488147419136008,6683826373,0,1⟩,
  ⟨36893488147419103236,6683826374,0,1⟩,
  ⟨36893488147419103238,6683826374,0,2⟩,
  ⟨36893488147419103270,6683826374,0,1⟩,
  ⟨36893488147419103272,6683826374,0,1⟩,
  ⟨36893488147419104262,6683826374,0,1⟩,
  ⟨36893488147419104264,6683826374,0,1⟩,
  ⟨36893488147419104296,6683826374,0,1⟩,
  ⟨36893488147419168776,6683826374,0,(-1)⟩,
  ⟨36893488147420151814,6683826374,0,1⟩,
  ⟨36893488147420151816,6683826374,0,1⟩,
  ⟨36893488147420152840,6683826374,0,1⟩,
  ⟨36893488181778841606,6683826374,0,1⟩,
  ⟨36893488181778841608,6683826374,0,1⟩,
  ⟨36893488181778841640,6683826374,0,1⟩,
  ⟨36893488181779890184,6683826374,0,1⟩,
  ⟨36893488147419136008,6683826375,0,1⟩],[0, 8, 0, 0, 7, 0],false⟩
def pathASecondSlackPureMemoNode22 : PureFullMemoNode := ⟨[1, 5, 6, 8, 9, 11],[1, 2, 5, 6, 8, 11],[⟨36893488147419136007,6683826373,1,0⟩,
  ⟨36893488147452690441,6683826373,1,0⟩,
  ⟨36893488147419103235,6683826374,1,0⟩,
  ⟨36893488147419103237,6683826374,2,0⟩,
  ⟨36893488147419103269,6683826374,1,0⟩,
  ⟨36893488147419103271,6683826374,1,0⟩,
  ⟨36893488147419104261,6683826374,1,0⟩,
  ⟨36893488147419104263,6683826374,1,0⟩,
  ⟨36893488147419104295,6683826374,1,0⟩,
  ⟨36893488147419168775,6683826374,(-1),0⟩,
  ⟨36893488147420151813,6683826374,1,0⟩,
  ⟨36893488147420151815,6683826374,1,0⟩,
  ⟨36893488147420152839,6683826374,1,0⟩,
  ⟨36893488147452657669,6683826374,1,0⟩,
  ⟨36893488147452657671,6683826374,2,0⟩,
  ⟨36893488147452657703,6683826374,1,0⟩,
  ⟨36893488147452657705,6683826374,1,0⟩,
  ⟨36893488147452658695,6683826374,1,0⟩,
  ⟨36893488147452658697,6683826374,1,0⟩,
  ⟨36893488147452658729,6683826374,1,0⟩,
  ⟨36893488147452723209,6683826374,(-1),0⟩,
  ⟨36893488147453706247,6683826374,1,0⟩,
  ⟨36893488147453706249,6683826374,1,0⟩,
  ⟨36893488147453707273,6683826374,1,0⟩,
  ⟨36893488149566586887,6683826374,1,0⟩,
  ⟨36893488149566586889,6683826374,1,0⟩,
  ⟨36893488149566587913,6683826374,1,0⟩,
  ⟨36893488181778841605,6683826374,1,0⟩,
  ⟨36893488181778841607,6683826374,1,0⟩,
  ⟨36893488181778841639,6683826374,1,0⟩,
  ⟨36893488181779890183,6683826374,1,0⟩,
  ⟨36893488181812396039,6683826374,1,0⟩,
  ⟨36893488181812396041,6683826374,1,0⟩,
  ⟨36893488181812396073,6683826374,1,0⟩,
  ⟨36893488181813444617,6683826374,1,0⟩,
  ⟨36893488183926325257,6683826374,1,0⟩,
  ⟨36893488147419136007,6683826375,1,0⟩,
  ⟨36893488147452690441,6683826375,1,0⟩],[0, 0, 0, 0, 0, 0],true⟩
def pathASecondSlackPureMemoNode23 : PureFullMemoNode := ⟨[1, 5, 6, 8, 9, 11],[1, 5, 6, 8, 9, 11],[⟨32772,6650271941,1,0⟩,
  ⟨33587206,6650271941,1,0⟩,
  ⟨34359771142,6650271941,1,0⟩,
  ⟨34393325576,6650271941,1,0⟩,
  ⟨36028797018996742,6650271941,1,0⟩,
  ⟨36028797052551176,6650271941,1,0⟩,
  ⟨1152921504606879750,6650271941,1,0⟩,
  ⟨1152921504640434184,6650271941,1,0⟩,
  ⟨1152921538966618120,6650271941,1,0⟩,
  ⟨1152921539000172554,6650271941,1,0⟩,
  ⟨1188950301625843720,6650271941,1,0⟩,
  ⟨1188950301659398154,6650271941,1,0⟩,
  ⟨73786976294838239240,6650271941,1,0⟩,
  ⟨73786976294871793674,6650271941,1,0⟩,
  ⟨37778931862957161742342,6650271941,1,0⟩,
  ⟨37778931862957195296776,6650271941,1,0⟩,
  ⟨37778931862991521480712,6650271941,1,0⟩,
  ⟨37778931862991555035146,6650271941,1,0⟩,
  ⟨37778967891754180706312,6650271941,1,0⟩,
  ⟨37778967891754214260746,6650271941,1,0⟩,
  ⟨0,6650271942,1,0⟩,
  ⟨2,6650271942,2,0⟩,
  ⟨34,6650271942,1,0⟩,
  ⟨36,6650271942,1,0⟩,
  ⟨1026,6650271942,1,0⟩,
  ⟨1028,6650271942,1,0⟩,
  ⟨1060,6650271942,1,0⟩,
  ⟨65540,6650271942,(-1),0⟩,
  ⟨1048578,6650271942,1,0⟩,
  ⟨1048580,6650271942,1,0⟩,
  ⟨1049604,6650271942,1,0⟩,
  ⟨33554434,6650271942,1,0⟩,
  ⟨33554436,6650271942,2,0⟩,
  ⟨33554468,6650271942,1,0⟩,
  ⟨33554470,6650271942,1,0⟩,
  ⟨33555460,6650271942,1,0⟩,
  ⟨33555462,6650271942,1,0⟩,
  ⟨33555494,6650271942,1,0⟩,
  ⟨33619974,6650271942,(-1),0⟩,
  ⟨34603012,6650271942,1,0⟩,
  ⟨34603014,6650271942,1,0⟩,
  ⟨34604038,6650271942,1,0⟩,
  ⟨2147483652,6650271942,1,0⟩,
  ⟨2147483654,6650271942,1,0⟩,
  ⟨2147484678,6650271942,1,0⟩,
  ⟨34359738370,6650271942,2,0⟩,
  ⟨34359738372,6650271942,3,0⟩,
  ⟨34359738404,6650271942,2,0⟩,
  ⟨34359738406,6650271942,1,0⟩,
  ⟨34359739396,6650271942,1,0⟩,
  ⟨34359739398,6650271942,1,0⟩,
  ⟨34359739430,6650271942,1,0⟩,
  ⟨34359803910,6650271942,(-1),0⟩,
  ⟨34360786948,6650271942,2,0⟩,
  ⟨34360786950,6650271942,1,0⟩,
  ⟨34360787974,6650271942,1,0⟩,
  ⟨34393292804,6650271942,2,0⟩,
  ⟨34393292806,6650271942,3,0⟩,
  ⟨34393292838,6650271942,2,0⟩,
  ⟨34393292840,6650271942,1,0⟩,
  ⟨34393293830,6650271942,1,0⟩,
  ⟨34393293832,6650271942,1,0⟩,
  ⟨34393293864,6650271942,1,0⟩,
  ⟨34393358344,6650271942,(-1),0⟩,
  ⟨34394341382,6650271942,2,0⟩,
  ⟨34394341384,6650271942,1,0⟩,
  ⟨34394342408,6650271942,1,0⟩,
  ⟨36507222022,6650271942,2,0⟩,
  ⟨36507222024,6650271942,1,0⟩,
  ⟨36507223048,6650271942,1,0⟩,
  ⟨36028797018963970,6650271942,1,0⟩,
  ⟨36028797018963972,6650271942,2,0⟩,
  ⟨36028797018964004,6650271942,1,0⟩,
  ⟨36028797018964006,6650271942,1,0⟩,
  ⟨36028797018964996,6650271942,1,0⟩,
  ⟨36028797018964998,6650271942,1,0⟩,
  ⟨36028797018965030,6650271942,1,0⟩,
  ⟨36028797019029510,6650271942,(-1),0⟩,
  ⟨36028797020012548,6650271942,1,0⟩,
  ⟨36028797020012550,6650271942,1,0⟩,
  ⟨36028797020013574,6650271942,1,0⟩,
  ⟨36028797052518404,6650271942,1,0⟩,
  ⟨36028797052518406,6650271942,2,0⟩,
  ⟨36028797052518438,6650271942,1,0⟩,
  ⟨36028797052518440,6650271942,1,0⟩,
  ⟨36028797052519430,6650271942,1,0⟩,
  ⟨36028797052519432,6650271942,1,0⟩,
  ⟨36028797052519464,6650271942,1,0⟩,
  ⟨36028797052583944,6650271942,(-1),0⟩,
  ⟨36028797053566982,6650271942,1,0⟩,
  ⟨36028797053566984,6650271942,1,0⟩,
  ⟨36028797053568008,6650271942,1,0⟩,
  ⟨36028799166447622,6650271942,1,0⟩,
  ⟨36028799166447624,6650271942,1,0⟩,
  ⟨36028799166448648,6650271942,1,0⟩,
  ⟨36028831378702340,6650271942,1,0⟩,
  ⟨36028831378702342,6650271942,1,0⟩,
  ⟨36028831378702374,6650271942,1,0⟩,
  ⟨36028831379750918,6650271942,1,0⟩,
  ⟨36028831412256774,6650271942,1,0⟩,
  ⟨36028831412256776,6650271942,1,0⟩,
  ⟨36028831412256808,6650271942,1,0⟩,
  ⟨36028831413305352,6650271942,1,0⟩,
  ⟨36028833526185992,6650271942,1,0⟩,
  ⟨1152921504606846978,6650271942,1,0⟩,
  ⟨1152921504606846980,6650271942,2,0⟩,
  ⟨1152921504606847012,6650271942,1,0⟩,
  ⟨1152921504606847014,6650271942,1,0⟩,
  ⟨1152921504606848004,6650271942,1,0⟩,
  ⟨1152921504606848006,6650271942,1,0⟩,
  ⟨1152921504606848038,6650271942,1,0⟩,
  ⟨1152921504606912518,6650271942,(-1),0⟩,
  ⟨1152921504607895556,6650271942,1,0⟩,
  ⟨1152921504607895558,6650271942,1,0⟩,
  ⟨1152921504607896582,6650271942,1,0⟩,
  ⟨1152921504640401412,6650271942,1,0⟩,
  ⟨1152921504640401414,6650271942,2,0⟩,
  ⟨1152921504640401446,6650271942,1,0⟩,
  ⟨1152921504640401448,6650271942,1,0⟩,
  ⟨1152921504640402438,6650271942,1,0⟩,
  ⟨1152921504640402440,6650271942,1,0⟩,
  ⟨1152921504640402472,6650271942,1,0⟩,
  ⟨1152921504640466952,6650271942,(-1),0⟩,
  ⟨1152921504641449990,6650271942,1,0⟩,
  ⟨1152921504641449992,6650271942,1,0⟩,
  ⟨1152921504641451016,6650271942,1,0⟩,
  ⟨1152921506754330630,6650271942,1,0⟩,
  ⟨1152921506754330632,6650271942,1,0⟩,
  ⟨1152921506754331656,6650271942,1,0⟩,
  ⟨1152921538966585348,6650271942,2,0⟩,
  ⟨1152921538966585350,6650271942,3,0⟩,
  ⟨1152921538966585382,6650271942,2,0⟩,
  ⟨1152921538966585384,6650271942,1,0⟩,
  ⟨1152921538966586374,6650271942,1,0⟩,
  ⟨1152921538966586376,6650271942,1,0⟩,
  ⟨1152921538966586408,6650271942,1,0⟩,
  ⟨1152921538966650888,6650271942,(-1),0⟩,
  ⟨1152921538967633926,6650271942,2,0⟩,
  ⟨1152921538967633928,6650271942,1,0⟩,
  ⟨1152921538967634952,6650271942,1,0⟩,
  ⟨1152921539000139782,6650271942,2,0⟩,
  ⟨1152921539000139784,6650271942,3,0⟩,
  ⟨1152921539000139816,6650271942,2,0⟩,
  ⟨1152921539000139818,6650271942,1,0⟩,
  ⟨1152921539000140808,6650271942,1,0⟩,
  ⟨1152921539000140810,6650271942,1,0⟩,
  ⟨1152921539000140842,6650271942,1,0⟩,
  ⟨1152921539000205322,6650271942,(-1),0⟩,
  ⟨1152921539001188360,6650271942,2,0⟩,
  ⟨1152921539001188362,6650271942,1,0⟩,
  ⟨1152921539001189386,6650271942,1,0⟩,
  ⟨1152921541114069000,6650271942,2,0⟩,
  ⟨1152921541114069002,6650271942,1,0⟩,
  ⟨1152921541114070026,6650271942,1,0⟩,
  ⟨1188950301625810948,6650271942,1,0⟩,
  ⟨1188950301625810950,6650271942,2,0⟩,
  ⟨1188950301625810982,6650271942,1,0⟩,
  ⟨1188950301625810984,6650271942,1,0⟩,
  ⟨1188950301625811974,6650271942,1,0⟩,
  ⟨1188950301625811976,6650271942,1,0⟩,
  ⟨1188950301625812008,6650271942,1,0⟩,
  ⟨1188950301625876488,6650271942,(-1),0⟩,
  ⟨1188950301626859526,6650271942,1,0⟩,
  ⟨1188950301626859528,6650271942,1,0⟩,
  ⟨1188950301626860552,6650271942,1,0⟩,
  ⟨1188950301659365382,6650271942,1,0⟩,
  ⟨1188950301659365384,6650271942,2,0⟩,
  ⟨1188950301659365416,6650271942,1,0⟩,
  ⟨1188950301659365418,6650271942,1,0⟩,
  ⟨1188950301659366408,6650271942,1,0⟩,
  ⟨1188950301659366410,6650271942,1,0⟩,
  ⟨1188950301659366442,6650271942,1,0⟩,
  ⟨1188950301659430922,6650271942,(-1),0⟩,
  ⟨1188950301660413960,6650271942,1,0⟩,
  ⟨1188950301660413962,6650271942,1,0⟩,
  ⟨1188950301660414986,6650271942,1,0⟩,
  ⟨1188950303773294600,6650271942,1,0⟩,
  ⟨1188950303773294602,6650271942,1,0⟩,
  ⟨1188950303773295626,6650271942,1,0⟩,
  ⟨1188950335985549318,6650271942,1,0⟩,
  ⟨1188950335985549320,6650271942,1,0⟩,
  ⟨1188950335985549352,6650271942,1,0⟩,
  ⟨1188950335986597896,6650271942,1,0⟩,
  ⟨1188950336019103752,6650271942,1,0⟩,
  ⟨1188950336019103754,6650271942,1,0⟩,
  ⟨1188950336019103786,6650271942,1,0⟩,
  ⟨1188950336020152330,6650271942,1,0⟩,
  ⟨1188950338133032970,6650271942,1,0⟩,
  ⟨73786976294838206468,6650271942,1,0⟩,
  ⟨73786976294838206470,6650271942,2,0⟩,
  ⟨73786976294838206502,6650271942,1,0⟩,
  ⟨73786976294838206504,6650271942,1,0⟩,
  ⟨73786976294838207494,6650271942,1,0⟩,
  ⟨73786976294838207496,6650271942,1,0⟩,
  ⟨73786976294838207528,6650271942,1,0⟩,
  ⟨73786976294838272008,6650271942,(-1),0⟩,
  ⟨73786976294839255046,6650271942,1,0⟩,
  ⟨73786976294839255048,6650271942,1,0⟩,
  ⟨73786976294839256072,6650271942,1,0⟩,
  ⟨73786976294871760902,6650271942,1,0⟩,
  ⟨73786976294871760904,6650271942,2,0⟩,
  ⟨73786976294871760936,6650271942,1,0⟩,
  ⟨73786976294871760938,6650271942,1,0⟩,
  ⟨73786976294871761928,6650271942,1,0⟩,
  ⟨73786976294871761930,6650271942,1,0⟩,
  ⟨73786976294871761962,6650271942,1,0⟩,
  ⟨73786976294871826442,6650271942,(-1),0⟩,
  ⟨73786976294872809480,6650271942,1,0⟩,
  ⟨73786976294872809482,6650271942,1,0⟩,
  ⟨73786976294872810506,6650271942,1,0⟩,
  ⟨73786976296985690120,6650271942,1,0⟩,
  ⟨73786976296985690122,6650271942,1,0⟩,
  ⟨73786976296985691146,6650271942,1,0⟩,
  ⟨73786976329197944838,6650271942,1,0⟩,
  ⟨73786976329197944840,6650271942,1,0⟩,
  ⟨73786976329197944872,6650271942,1,0⟩,
  ⟨73786976329198993416,6650271942,1,0⟩,
  ⟨73786976329231499272,6650271942,1,0⟩,
  ⟨73786976329231499274,6650271942,1,0⟩,
  ⟨73786976329231499306,6650271942,1,0⟩,
  ⟨73786976329232547850,6650271942,1,0⟩,
  ⟨73786976331345428490,6650271942,1,0⟩,
  ⟨37778931862957161709570,6650271942,1,0⟩,
  ⟨37778931862957161709572,6650271942,2,0⟩,
  ⟨37778931862957161709604,6650271942,1,0⟩,
  ⟨37778931862957161709606,6650271942,1,0⟩,
  ⟨37778931862957161710596,6650271942,1,0⟩,
  ⟨37778931862957161710598,6650271942,1,0⟩,
  ⟨37778931862957161710630,6650271942,1,0⟩,
  ⟨37778931862957161775110,6650271942,(-1),0⟩,
  ⟨37778931862957162758148,6650271942,1,0⟩,
  ⟨37778931862957162758150,6650271942,1,0⟩,
  ⟨37778931862957162759174,6650271942,1,0⟩,
  ⟨37778931862957195264004,6650271942,1,0⟩,
  ⟨37778931862957195264006,6650271942,2,0⟩,
  ⟨37778931862957195264038,6650271942,1,0⟩,
  ⟨37778931862957195264040,6650271942,1,0⟩,
  ⟨37778931862957195265030,6650271942,1,0⟩,
  ⟨37778931862957195265032,6650271942,1,0⟩,
  ⟨37778931862957195265064,6650271942,1,0⟩,
  ⟨37778931862957195329544,6650271942,(-1),0⟩,
  ⟨37778931862957196312582,6650271942,1,0⟩,
  ⟨37778931862957196312584,6650271942,1,0⟩,
  ⟨37778931862957196313608,6650271942,1,0⟩,
  ⟨37778931862959309193222,6650271942,1,0⟩,
  ⟨37778931862959309193224,6650271942,1,0⟩,
  ⟨37778931862959309194248,6650271942,1,0⟩,
  ⟨37778931862991521447940,6650271942,2,0⟩,
  ⟨37778931862991521447942,6650271942,3,0⟩,
  ⟨37778931862991521447974,6650271942,2,0⟩,
  ⟨37778931862991521447976,6650271942,1,0⟩,
  ⟨37778931862991521448966,6650271942,1,0⟩,
  ⟨37778931862991521448968,6650271942,1,0⟩,
  ⟨37778931862991521449000,6650271942,1,0⟩,
  ⟨37778931862991521513480,6650271942,(-1),0⟩,
  ⟨37778931862991522496518,6650271942,2,0⟩,
  ⟨37778931862991522496520,6650271942,1,0⟩,
  ⟨37778931862991522497544,6650271942,1,0⟩,
  ⟨37778931862991555002374,6650271942,2,0⟩,
  ⟨37778931862991555002376,6650271942,3,0⟩,
  ⟨37778931862991555002408,6650271942,2,0⟩,
  ⟨37778931862991555002410,6650271942,1,0⟩,
  ⟨37778931862991555003400,6650271942,1,0⟩,
  ⟨37778931862991555003402,6650271942,1,0⟩,
  ⟨37778931862991555003434,6650271942,1,0⟩,
  ⟨37778931862991555067914,6650271942,(-1),0⟩,
  ⟨37778931862991556050952,6650271942,2,0⟩,
  ⟨37778931862991556050954,6650271942,1,0⟩,
  ⟨37778931862991556051978,6650271942,1,0⟩,
  ⟨37778931862993668931592,6650271942,2,0⟩,
  ⟨37778931862993668931594,6650271942,1,0⟩,
  ⟨37778931862993668932618,6650271942,1,0⟩,
  ⟨37778967891754180673540,6650271942,1,0⟩,
  ⟨37778967891754180673542,6650271942,2,0⟩,
  ⟨37778967891754180673574,6650271942,1,0⟩,
  ⟨37778967891754180673576,6650271942,1,0⟩,
  ⟨37778967891754180674566,6650271942,1,0⟩,
  ⟨37778967891754180674568,6650271942,1,0⟩,
  ⟨37778967891754180674600,6650271942,1,0⟩,
  ⟨37778967891754180739080,6650271942,(-1),0⟩,
  ⟨37778967891754181722118,6650271942,1,0⟩,
  ⟨37778967891754181722120,6650271942,1,0⟩,
  ⟨37778967891754181723144,6650271942,1,0⟩,
  ⟨37778967891754214227974,6650271942,1,0⟩,
  ⟨37778967891754214227976,6650271942,2,0⟩,
  ⟨37778967891754214228008,6650271942,1,0⟩,
  ⟨37778967891754214228010,6650271942,1,0⟩,
  ⟨37778967891754214229000,6650271942,1,0⟩,
  ⟨37778967891754214229002,6650271942,1,0⟩,
  ⟨37778967891754214229034,6650271942,1,0⟩,
  ⟨37778967891754214293514,6650271942,(-1),0⟩,
  ⟨37778967891754215276552,6650271942,1,0⟩,
  ⟨37778967891754215276554,6650271942,1,0⟩,
  ⟨37778967891754215277578,6650271942,1,0⟩,
  ⟨37778967891756328157192,6650271942,1,0⟩,
  ⟨37778967891756328157194,6650271942,1,0⟩,
  ⟨37778967891756328158218,6650271942,1,0⟩,
  ⟨37778967891788540411910,6650271942,1,0⟩,
  ⟨37778967891788540411912,6650271942,1,0⟩,
  ⟨37778967891788540411944,6650271942,1,0⟩,
  ⟨37778967891788541460488,6650271942,1,0⟩,
  ⟨37778967891788573966344,6650271942,1,0⟩,
  ⟨37778967891788573966346,6650271942,1,0⟩,
  ⟨37778967891788573966378,6650271942,1,0⟩,
  ⟨37778967891788575014922,6650271942,1,0⟩,
  ⟨37778967891790687895562,6650271942,1,0⟩,
  ⟨32772,6650271943,1,0⟩,
  ⟨33587206,6650271943,1,0⟩,
  ⟨34359771142,6650271943,1,0⟩,
  ⟨34393325576,6650271943,1,0⟩,
  ⟨36028797018996742,6650271943,1,0⟩,
  ⟨36028797052551176,6650271943,1,0⟩,
  ⟨1152921504606879750,6650271943,1,0⟩,
  ⟨1152921504640434184,6650271943,1,0⟩,
  ⟨1152921538966618120,6650271943,1,0⟩,
  ⟨1152921539000172554,6650271943,1,0⟩,
  ⟨1188950301625843720,6650271943,1,0⟩,
  ⟨1188950301659398154,6650271943,1,0⟩,
  ⟨73786976294838239240,6650271943,1,0⟩,
  ⟨73786976294871793674,6650271943,1,0⟩,
  ⟨37778931862957161742342,6650271943,1,0⟩,
  ⟨37778931862957195296776,6650271943,1,0⟩,
  ⟨37778931862991521480712,6650271943,1,0⟩,
  ⟨37778931862991555035146,6650271943,1,0⟩,
  ⟨37778967891754180706312,6650271943,1,0⟩,
  ⟨37778967891754214260746,6650271943,1,0⟩],[0, 9, 0, 8, 0, 0],false⟩
def pathASecondSlackPureMemoNode24 : PureFullMemoNode := ⟨[3, 5, 6, 8, 9, 11],[0, 2, 5, 8, 9, 11],[⟨1073774598,6650271973,0,(-1)⟩,
  ⟨35433512968,6650271973,0,(-1)⟩,
  ⟨36028798092738568,6650271973,0,(-1)⟩,
  ⟨1152921505680621576,6650271973,0,(-1)⟩,
  ⟨1152921540040359946,6650271973,0,(-1)⟩,
  ⟨1188950302699585546,6650271973,0,(-1)⟩,
  ⟨73786976295911981066,6650271973,0,(-1)⟩,
  ⟨37778931862958235484168,6650271973,0,(-1)⟩,
  ⟨37778931862992595222538,6650271973,0,(-1)⟩,
  ⟨37778967891755254448138,6650271973,0,(-1)⟩,
  ⟨36893488148492877833,6683826405,0,(-1)⟩,
  ⟨36893488181778841606,6683827398,0,(-1)⟩,
  ⟨36893488181778841640,6683827398,0,(-1)⟩,
  ⟨36893488181779890184,6683827398,0,(-1)⟩,
  ⟨36893488181812396040,6683827398,0,(-1)⟩,
  ⟨36893488181812396074,6683827398,0,(-1)⟩,
  ⟨36893488181813444618,6683827398,0,(-1)⟩,
  ⟨36893488183926325258,6683827398,0,(-1)⟩],[0, 0, 0, 0, 0, 0],true⟩
def pathASecondSlackPureMemoNode25 : PureFullMemoNode := ⟨[3, 5, 6, 8, 9, 11],[0, 2, 6, 8, 9, 11],[⟨1073741828,6650271974,0,1⟩,
  ⟨1073742854,6650271974,0,1⟩,
  ⟨35433480198,6650271974,0,2⟩,
  ⟨35433481224,6650271974,0,1⟩,
  ⟨36028798092705798,6650271974,0,1⟩,
  ⟨36028798092706824,6650271974,0,1⟩,
  ⟨36028832452444168,6650271974,0,1⟩,
  ⟨1152921505680588806,6650271974,0,1⟩,
  ⟨1152921505680589832,6650271974,0,1⟩,
  ⟨1152921540040327176,6650271974,0,2⟩,
  ⟨1152921540040328202,6650271974,0,1⟩,
  ⟨1188950302699552776,6650271974,0,1⟩,
  ⟨1188950302699553802,6650271974,0,1⟩,
  ⟨1188950337059291146,6650271974,0,1⟩,
  ⟨73786976295911948296,6650271974,0,1⟩,
  ⟨73786976295911949322,6650271974,0,1⟩,
  ⟨73786976330271686666,6650271974,0,1⟩,
  ⟨37778931862958235451398,6650271974,0,1⟩,
  ⟨37778931862958235452424,6650271974,0,1⟩,
  ⟨37778931862992595189768,6650271974,0,2⟩,
  ⟨37778931862992595190794,6650271974,0,1⟩,
  ⟨37778967891755254415368,6650271974,0,1⟩,
  ⟨37778967891755254416394,6650271974,0,1⟩,
  ⟨37778967891789614153738,6650271974,0,1⟩,
  ⟨36893488148492845063,6683826406,0,1⟩,
  ⟨36893488148492846089,6683826406,0,1⟩,
  ⟨36893488182852583433,6683826406,0,1⟩,
  ⟨36893488181778874376,6683827399,0,1⟩,
  ⟨36893488181812428810,6683827399,0,1⟩],[0, 0, 0, 0, 0, 0],true⟩
def pathASecondSlackPureMemoNode26 : PureFullMemoNode := ⟨[3, 5, 6, 8, 9, 11],[2, 5, 6, 8, 9, 11],[⟨1,6650271942,0,1⟩,
  ⟨35,6650271942,0,1⟩,
  ⟨1027,6650271942,0,1⟩,
  ⟨1061,6650271942,0,1⟩,
  ⟨65541,6650271942,0,(-1)⟩,
  ⟨1048579,6650271942,0,1⟩,
  ⟨1049605,6650271942,0,1⟩,
  ⟨33554435,6650271942,0,1⟩,
  ⟨33554469,6650271942,0,1⟩,
  ⟨33555461,6650271942,0,1⟩,
  ⟨33555495,6650271942,0,1⟩,
  ⟨33619975,6650271942,0,(-1)⟩,
  ⟨34603013,6650271942,0,1⟩,
  ⟨34604039,6650271942,0,1⟩,
  ⟨2147483653,6650271942,0,1⟩,
  ⟨2147484679,6650271942,0,1⟩,
  ⟨34359738371,6650271942,0,2⟩,
  ⟨34359738405,6650271942,0,2⟩,
  ⟨34359739397,6650271942,0,1⟩,
  ⟨34359739431,6650271942,0,1⟩,
  ⟨34359803911,6650271942,0,(-1)⟩,
  ⟨34360786949,6650271942,0,2⟩,
  ⟨34360787975,6650271942,0,1⟩,
  ⟨34393292805,6650271942,0,2⟩,
  ⟨34393292839,6650271942,0,2⟩,
  ⟨34393293831,6650271942,0,1⟩,
  ⟨34393293865,6650271942,0,1⟩,
  ⟨34393358345,6650271942,0,(-1)⟩,
  ⟨34394341383,6650271942,0,2⟩,
  ⟨34394342409,6650271942,0,1⟩,
  ⟨36507222023,6650271942,0,2⟩,
  ⟨36507223049,6650271942,0,1⟩,
  ⟨36028797018963971,6650271942,0,1⟩,
  ⟨36028797018964005,6650271942,0,1⟩,
  ⟨36028797018964997,6650271942,0,1⟩,
  ⟨36028797018965031,6650271942,0,1⟩,
  ⟨36028797019029511,6650271942,0,(-1)⟩,
  ⟨36028797020012549,6650271942,0,1⟩,
  ⟨36028797020013575,6650271942,0,1⟩,
  ⟨36028797052518405,6650271942,0,1⟩,
  ⟨36028797052518439,6650271942,0,1⟩,
  ⟨36028797052519431,6650271942,0,1⟩,
  ⟨36028797052519465,6650271942,0,1⟩,
  ⟨36028797052583945,6650271942,0,(-1)⟩,
  ⟨36028797053566983,6650271942,0,1⟩,
  ⟨36028797053568009,6650271942,0,1⟩,
  ⟨36028799166447623,6650271942,0,1⟩,
  ⟨36028799166448649,6650271942,0,1⟩,
  ⟨36028831378702341,6650271942,0,1⟩,
  ⟨36028831378702375,6650271942,0,1⟩,
  ⟨36028831379750919,6650271942,0,1⟩,
  ⟨36028831412256775,6650271942,0,1⟩,
  ⟨36028831412256809,6650271942,0,1⟩,
  ⟨36028831413305353,6650271942,0,1⟩,
  ⟨36028833526185993,6650271942,0,1⟩,
  ⟨1152921504606846979,6650271942,0,1⟩,
  ⟨1152921504606847013,6650271942,0,1⟩,
  ⟨1152921504606848005,6650271942,0,1⟩,
  ⟨1152921504606848039,6650271942,0,1⟩,
  ⟨1152921504606912519,6650271942,0,(-1)⟩,
  ⟨1152921504607895557,6650271942,0,1⟩,
  ⟨1152921504607896583,6650271942,0,1⟩,
  ⟨1152921504640401413,6650271942,0,1⟩,
  ⟨1152921504640401447,6650271942,0,1⟩,
  ⟨1152921504640402439,6650271942,0,1⟩,
  ⟨1152921504640402473,6650271942,0,1⟩,
  ⟨1152921504640466953,6650271942,0,(-1)⟩,
  ⟨1152921504641449991,6650271942,0,1⟩,
  ⟨1152921504641451017,6650271942,0,1⟩,
  ⟨1152921506754330631,6650271942,0,1⟩,
  ⟨1152921506754331657,6650271942,0,1⟩,
  ⟨1152921538966585349,6650271942,0,2⟩,
  ⟨1152921538966585383,6650271942,0,2⟩,
  ⟨1152921538966586375,6650271942,0,1⟩,
  ⟨1152921538966586409,6650271942,0,1⟩,
  ⟨1152921538966650889,6650271942,0,(-1)⟩,
  ⟨1152921538967633927,6650271942,0,2⟩,
  ⟨1152921538967634953,6650271942,0,1⟩,
  ⟨1152921539000139783,6650271942,0,2⟩,
  ⟨1152921539000139817,6650271942,0,2⟩,
  ⟨1152921539000140809,6650271942,0,1⟩,
  ⟨1152921539000140843,6650271942,0,1⟩,
  ⟨1152921539000205323,6650271942,0,(-1)⟩,
  ⟨1152921539001188361,6650271942,0,2⟩,
  ⟨1152921539001189387,6650271942,0,1⟩,
  ⟨1152921541114069001,6650271942,0,2⟩,
  ⟨1152921541114070027,6650271942,0,1⟩,
  ⟨1188950301625810949,6650271942,0,1⟩,
  ⟨1188950301625810983,6650271942,0,1⟩,
  ⟨1188950301625811975,6650271942,0,1⟩,
  ⟨1188950301625812009,6650271942,0,1⟩,
  ⟨1188950301625876489,6650271942,0,(-1)⟩,
  ⟨1188950301626859527,6650271942,0,1⟩,
  ⟨1188950301626860553,6650271942,0,1⟩,
  ⟨1188950301659365383,6650271942,0,1⟩,
  ⟨1188950301659365417,6650271942,0,1⟩,
  ⟨1188950301659366409,6650271942,0,1⟩,
  ⟨1188950301659366443,6650271942,0,1⟩,
  ⟨1188950301659430923,6650271942,0,(-1)⟩,
  ⟨1188950301660413961,6650271942,0,1⟩,
  ⟨1188950301660414987,6650271942,0,1⟩,
  ⟨1188950303773294601,6650271942,0,1⟩,
  ⟨1188950303773295627,6650271942,0,1⟩,
  ⟨1188950335985549319,6650271942,0,1⟩,
  ⟨1188950335985549353,6650271942,0,1⟩,
  ⟨1188950335986597897,6650271942,0,1⟩,
  ⟨1188950336019103753,6650271942,0,1⟩,
  ⟨1188950336019103787,6650271942,0,1⟩,
  ⟨1188950336020152331,6650271942,0,1⟩,
  ⟨1188950338133032971,6650271942,0,1⟩,
  ⟨73786976294838206469,6650271942,0,1⟩,
  ⟨73786976294838206503,6650271942,0,1⟩,
  ⟨73786976294838207495,6650271942,0,1⟩,
  ⟨73786976294838207529,6650271942,0,1⟩,
  ⟨73786976294838272009,6650271942,0,(-1)⟩,
  ⟨73786976294839255047,6650271942,0,1⟩,
  ⟨73786976294839256073,6650271942,0,1⟩,
  ⟨73786976294871760903,6650271942,0,1⟩,
  ⟨73786976294871760937,6650271942,0,1⟩,
  ⟨73786976294871761929,6650271942,0,1⟩,
  ⟨73786976294871761963,6650271942,0,1⟩,
  ⟨73786976294871826443,6650271942,0,(-1)⟩,
  ⟨73786976294872809481,6650271942,0,1⟩,
  ⟨73786976294872810507,6650271942,0,1⟩,
  ⟨73786976296985690121,6650271942,0,1⟩,
  ⟨73786976296985691147,6650271942,0,1⟩,
  ⟨73786976329197944839,6650271942,0,1⟩,
  ⟨73786976329197944873,6650271942,0,1⟩,
  ⟨73786976329198993417,6650271942,0,1⟩,
  ⟨73786976329231499273,6650271942,0,1⟩,
  ⟨73786976329231499307,6650271942,0,1⟩,
  ⟨73786976329232547851,6650271942,0,1⟩,
  ⟨73786976331345428491,6650271942,0,1⟩,
  ⟨37778931862957161709571,6650271942,0,1⟩,
  ⟨37778931862957161709605,6650271942,0,1⟩,
  ⟨37778931862957161710597,6650271942,0,1⟩,
  ⟨37778931862957161710631,6650271942,0,1⟩,
  ⟨37778931862957161775111,6650271942,0,(-1)⟩,
  ⟨37778931862957162758149,6650271942,0,1⟩,
  ⟨37778931862957162759175,6650271942,0,1⟩,
  ⟨37778931862957195264005,6650271942,0,1⟩,
  ⟨37778931862957195264039,6650271942,0,1⟩,
  ⟨37778931862957195265031,6650271942,0,1⟩,
  ⟨37778931862957195265065,6650271942,0,1⟩,
  ⟨37778931862957195329545,6650271942,0,(-1)⟩,
  ⟨37778931862957196312583,6650271942,0,1⟩,
  ⟨37778931862957196313609,6650271942,0,1⟩,
  ⟨37778931862959309193223,6650271942,0,1⟩,
  ⟨37778931862959309194249,6650271942,0,1⟩,
  ⟨37778931862991521447941,6650271942,0,2⟩,
  ⟨37778931862991521447975,6650271942,0,2⟩,
  ⟨37778931862991521448967,6650271942,0,1⟩,
  ⟨37778931862991521449001,6650271942,0,1⟩,
  ⟨37778931862991521513481,6650271942,0,(-1)⟩,
  ⟨37778931862991522496519,6650271942,0,2⟩,
  ⟨37778931862991522497545,6650271942,0,1⟩,
  ⟨37778931862991555002375,6650271942,0,2⟩,
  ⟨37778931862991555002409,6650271942,0,2⟩,
  ⟨37778931862991555003401,6650271942,0,1⟩,
  ⟨37778931862991555003435,6650271942,0,1⟩,
  ⟨37778931862991555067915,6650271942,0,(-1)⟩,
  ⟨37778931862991556050953,6650271942,0,2⟩,
  ⟨37778931862991556051979,6650271942,0,1⟩,
  ⟨37778931862993668931593,6650271942,0,2⟩,
  ⟨37778931862993668932619,6650271942,0,1⟩,
  ⟨37778967891754180673541,6650271942,0,1⟩,
  ⟨37778967891754180673575,6650271942,0,1⟩,
  ⟨37778967891754180674567,6650271942,0,1⟩,
  ⟨37778967891754180674601,6650271942,0,1⟩,
  ⟨37778967891754180739081,6650271942,0,(-1)⟩,
  ⟨37778967891754181722119,6650271942,0,1⟩,
  ⟨37778967891754181723145,6650271942,0,1⟩,
  ⟨37778967891754214227975,6650271942,0,1⟩,
  ⟨37778967891754214228009,6650271942,0,1⟩,
  ⟨37778967891754214229001,6650271942,0,1⟩,
  ⟨37778967891754214229035,6650271942,0,1⟩,
  ⟨37778967891754214293515,6650271942,0,(-1)⟩,
  ⟨37778967891754215276553,6650271942,0,1⟩,
  ⟨37778967891754215277579,6650271942,0,1⟩,
  ⟨37778967891756328157193,6650271942,0,1⟩,
  ⟨37778967891756328158219,6650271942,0,1⟩,
  ⟨37778967891788540411911,6650271942,0,1⟩,
  ⟨37778967891788540411945,6650271942,0,1⟩,
  ⟨37778967891788541460489,6650271942,0,1⟩,
  ⟨37778967891788573966345,6650271942,0,1⟩,
  ⟨37778967891788573966379,6650271942,0,1⟩,
  ⟨37778967891788575014923,6650271942,0,1⟩,
  ⟨37778967891790687895563,6650271942,0,1⟩,
  ⟨36893488147419103236,6683826374,0,1⟩,
  ⟨36893488147419103270,6683826374,0,1⟩,
  ⟨36893488147419104262,6683826374,0,1⟩,
  ⟨36893488147419104296,6683826374,0,1⟩,
  ⟨36893488147419168776,6683826374,0,(-1)⟩,
  ⟨36893488147420151814,6683826374,0,1⟩,
  ⟨36893488147420152840,6683826374,0,1⟩,
  ⟨36893488147452657670,6683826374,0,1⟩,
  ⟨36893488147452657704,6683826374,0,1⟩,
  ⟨36893488147452658696,6683826374,0,1⟩,
  ⟨36893488147452658730,6683826374,0,1⟩,
  ⟨36893488147452723210,6683826374,0,(-1)⟩,
  ⟨36893488147453706248,6683826374,0,1⟩,
  ⟨36893488147453707274,6683826374,0,1⟩,
  ⟨36893488149566586888,6683826374,0,1⟩,
  ⟨36893488149566587914,6683826374,0,1⟩,
  ⟨36893488181778841606,6683826374,0,1⟩,
  ⟨36893488181778841640,6683826374,0,1⟩,
  ⟨36893488181779890184,6683826374,0,1⟩,
  ⟨36893488181812396040,6683826374,0,1⟩,
  ⟨36893488181812396074,6683826374,0,1⟩,
  ⟨36893488181813444618,6683826374,0,1⟩,
  ⟨36893488183926325258,6683826374,0,1⟩],[11, 0, 0, 0, 10, 0],false⟩
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pathASecondSlackPureMemoNode27 : PureFullMemoNode := ⟨[0, 1, 2, 5, 6, 8, 9],[0, 1, 4, 5, 6, 8, 11],[⟨36893488148492845064,7792204999,1,0⟩,
  ⟨36893488148492846090,7792204999,1,0⟩,
  ⟨36893488182852583434,7792204999,1,0⟩,
  ⟨36893488148492877834,7792205000,1,0⟩,
  ⟨36893488147419136007,7792205030,1,0⟩,
  ⟨36893488147419136009,7792205030,1,0⟩,
  ⟨36893488147452690441,7792205030,1,0⟩,
  ⟨36893488147419103235,7792205031,1,0⟩,
  ⟨36893488147419103237,7792205031,4,0⟩,
  ⟨36893488147419103239,7792205031,2,0⟩,
  ⟨36893488147419103269,7792205031,1,0⟩,
  ⟨36893488147419103271,7792205031,3,0⟩,
  ⟨36893488147419103273,7792205031,1,0⟩,
  ⟨36893488147419104261,7792205031,1,0⟩,
  ⟨36893488147419104263,7792205031,3,0⟩,
  ⟨36893488147419104265,7792205031,1,0⟩,
  ⟨36893488147419104295,7792205031,1,0⟩,
  ⟨36893488147419104297,7792205031,2,0⟩,
  ⟨36893488147419168775,7792205031,(-1),0⟩,
  ⟨36893488147419168777,7792205031,(-2),0⟩,
  ⟨36893488147420151813,7792205031,1,0⟩,
  ⟨36893488147420151815,7792205031,3,0⟩,
  ⟨36893488147420151817,7792205031,1,0⟩,
  ⟨36893488147420152839,7792205031,1,0⟩,
  ⟨36893488147420152841,7792205031,2,0⟩,
  ⟨36893488147452657669,7792205031,1,0⟩,
  ⟨36893488147452657671,7792205031,3,0⟩,
  ⟨36893488147452657703,7792205031,1,0⟩,
  ⟨36893488147452657705,7792205031,2,0⟩,
  ⟨36893488147452658695,7792205031,1,0⟩,
  ⟨36893488147452658697,7792205031,2,0⟩,
  ⟨36893488147452658729,7792205031,1,0⟩,
  ⟨36893488147452658731,7792205031,1,0⟩,
  ⟨36893488147452723209,7792205031,(-1),0⟩,
  ⟨36893488147452723211,7792205031,(-1),0⟩,
  ⟨36893488147453706247,7792205031,1,0⟩,
  ⟨36893488147453706249,7792205031,2,0⟩,
  ⟨36893488147453707273,7792205031,1,0⟩,
  ⟨36893488147453707275,7792205031,1,0⟩,
  ⟨36893488149566586887,7792205031,1,0⟩,
  ⟨36893488149566586889,7792205031,2,0⟩,
  ⟨36893488149566587913,7792205031,1,0⟩,
  ⟨36893488149566587915,7792205031,1,0⟩,
  ⟨36893488181778841605,7792205031,1,0⟩,
  ⟨36893488181778841607,7792205031,3,0⟩,
  ⟨36893488181778841609,7792205031,1,0⟩,
  ⟨36893488181778841639,7792205031,1,0⟩,
  ⟨36893488181778841641,7792205031,2,0⟩,
  ⟨36893488181779890183,7792205031,1,0⟩,
  ⟨36893488181779890185,7792205031,2,0⟩,
  ⟨36893488181812396039,7792205031,1,0⟩,
  ⟨36893488181812396041,7792205031,2,0⟩,
  ⟨36893488181812396073,7792205031,1,0⟩,
  ⟨36893488181812396075,7792205031,1,0⟩,
  ⟨36893488181813444617,7792205031,1,0⟩,
  ⟨36893488181813444619,7792205031,1,0⟩,
  ⟨36893488183926325257,7792205031,1,0⟩,
  ⟨36893488183926325259,7792205031,1,0⟩,
  ⟨36893488147419136007,7792205032,1,0⟩,
  ⟨36893488147419136009,7792205032,1,0⟩,
  ⟨36893488147452690441,7792205032,1,0⟩,
  ⟨36893488148492877834,7792205062,1,0⟩,
  ⟨36893488148492845064,7792205063,1,0⟩,
  ⟨36893488148492846090,7792205063,1,0⟩,
  ⟨36893488182852583434,7792205063,1,0⟩],[0, 0, 17, 0, 0, 0, 15],false⟩
def pathASecondSlackPureMemoNode28 : PureFullMemoNode := ⟨[0, 1, 2, 5, 6, 8, 9],[1, 3, 4, 5, 6, 8, 11],[⟨36893488147419136008,7792205030,0,(-1)⟩,
  ⟨36893488147452690442,7792205030,0,(-1)⟩,
  ⟨36893488147419103236,7792205031,0,(-1)⟩,
  ⟨36893488147419103238,7792205031,0,(-2)⟩,
  ⟨36893488147419103270,7792205031,0,(-1)⟩,
  ⟨36893488147419103272,7792205031,0,(-1)⟩,
  ⟨36893488147419104262,7792205031,0,(-1)⟩,
  ⟨36893488147419104264,7792205031,0,(-1)⟩,
  ⟨36893488147419104296,7792205031,0,(-1)⟩,
  ⟨36893488147419168776,7792205031,0,1⟩,
  ⟨36893488147420151814,7792205031,0,(-1)⟩,
  ⟨36893488147420151816,7792205031,0,(-1)⟩,
  ⟨36893488147420152840,7792205031,0,(-1)⟩,
  ⟨36893488147452657670,7792205031,0,(-1)⟩,
  ⟨36893488147452657672,7792205031,0,(-2)⟩,
  ⟨36893488147452657704,7792205031,0,(-1)⟩,
  ⟨36893488147452657706,7792205031,0,(-1)⟩,
  ⟨36893488147452658696,7792205031,0,(-1)⟩,
  ⟨36893488147452658698,7792205031,0,(-1)⟩,
  ⟨36893488147452658730,7792205031,0,(-1)⟩,
  ⟨36893488147452723210,7792205031,0,1⟩,
  ⟨36893488147453706248,7792205031,0,(-1)⟩,
  ⟨36893488147453706250,7792205031,0,(-1)⟩,
  ⟨36893488147453707274,7792205031,0,(-1)⟩,
  ⟨36893488149566586888,7792205031,0,(-1)⟩,
  ⟨36893488149566586890,7792205031,0,(-1)⟩,
  ⟨36893488149566587914,7792205031,0,(-1)⟩,
  ⟨36893488181778841606,7792205031,0,(-1)⟩,
  ⟨36893488181778841608,7792205031,0,(-1)⟩,
  ⟨36893488181778841640,7792205031,0,(-1)⟩,
  ⟨36893488181779890184,7792205031,0,(-1)⟩,
  ⟨36893488181812396040,7792205031,0,(-1)⟩,
  ⟨36893488181812396042,7792205031,0,(-1)⟩,
  ⟨36893488181812396074,7792205031,0,(-1)⟩,
  ⟨36893488181813444618,7792205031,0,(-1)⟩,
  ⟨36893488183926325258,7792205031,0,(-1)⟩,
  ⟨36893488147419136008,7792205032,0,(-1)⟩,
  ⟨36893488147452690442,7792205032,0,(-1)⟩],[0, 0, 0, 0, 0, 0, 0],true⟩
def pathASecondSlackPureMemoNode29 : PureFullMemoNode := ⟨[0, 1, 3, 5, 6, 8, 9],[0, 1, 2, 3, 5, 6, 8],[⟨34359771144,7758649574,1,0⟩,
  ⟨34393325578,7758649574,1,0⟩,
  ⟨34359738374,7758649575,1,0⟩,
  ⟨34359738408,7758649575,1,0⟩,
  ⟨34360786952,7758649575,1,0⟩,
  ⟨34393292808,7758649575,1,0⟩,
  ⟨34393292842,7758649575,1,0⟩,
  ⟨34394341386,7758649575,1,0⟩,
  ⟨36507222026,7758649575,1,0⟩,
  ⟨35433512969,7758649606,(-1),0⟩,
  ⟨35433480201,7758649607,1,0⟩,
  ⟨1073741831,7758650567,1,0⟩,
  ⟨1073742857,7758650567,1,0⟩,
  ⟨35433480201,7758650567,1,0⟩,
  ⟨1073774601,7758650568,1,0⟩,
  ⟨32774,7758650598,1,0⟩,
  ⟨32776,7758650598,1,0⟩,
  ⟨33587208,7758650598,1,0⟩,
  ⟨2,7758650599,1,0⟩,
  ⟨4,7758650599,4,0⟩,
  ⟨6,7758650599,2,0⟩,
  ⟨36,7758650599,1,0⟩,
  ⟨38,7758650599,3,0⟩,
  ⟨40,7758650599,1,0⟩,
  ⟨1028,7758650599,1,0⟩,
  ⟨1030,7758650599,3,0⟩,
  ⟨1032,7758650599,1,0⟩,
  ⟨1062,7758650599,1,0⟩,
  ⟨1064,7758650599,2,0⟩,
  ⟨65542,7758650599,(-1),0⟩,
  ⟨65544,7758650599,(-2),0⟩,
  ⟨1048580,7758650599,1,0⟩,
  ⟨1048582,7758650599,3,0⟩,
  ⟨1048584,7758650599,1,0⟩,
  ⟨1049606,7758650599,1,0⟩,
  ⟨1049608,7758650599,2,0⟩,
  ⟨33554436,7758650599,1,0⟩,
  ⟨33554438,7758650599,3,0⟩,
  ⟨33554470,7758650599,1,0⟩,
  ⟨33554472,7758650599,2,0⟩,
  ⟨33555462,7758650599,1,0⟩,
  ⟨33555464,7758650599,2,0⟩,
  ⟨33555496,7758650599,1,0⟩,
  ⟨33555498,7758650599,1,0⟩,
  ⟨33619976,7758650599,(-1),0⟩,
  ⟨33619978,7758650599,(-1),0⟩,
  ⟨34603014,7758650599,1,0⟩,
  ⟨34603016,7758650599,2,0⟩,
  ⟨34604040,7758650599,1,0⟩,
  ⟨34604042,7758650599,1,0⟩,
  ⟨2147483654,7758650599,1,0⟩,
  ⟨2147483656,7758650599,2,0⟩,
  ⟨2147484680,7758650599,1,0⟩,
  ⟨2147484682,7758650599,1,0⟩,
  ⟨34359738372,7758650599,1,0⟩,
  ⟨34359738374,7758650599,3,0⟩,
  ⟨34359738376,7758650599,1,0⟩,
  ⟨34359738406,7758650599,1,0⟩,
  ⟨34359738408,7758650599,2,0⟩,
  ⟨34360786950,7758650599,1,0⟩,
  ⟨34360786952,7758650599,2,0⟩,
  ⟨34393292806,7758650599,1,0⟩,
  ⟨34393292808,7758650599,2,0⟩,
  ⟨34393292840,7758650599,1,0⟩,
  ⟨34393292842,7758650599,1,0⟩,
  ⟨34394341384,7758650599,1,0⟩,
  ⟨34394341386,7758650599,1,0⟩,
  ⟨36507222024,7758650599,1,0⟩,
  ⟨36507222026,7758650599,1,0⟩,
  ⟨32774,7758650600,1,0⟩,
  ⟨32776,7758650600,1,0⟩,
  ⟨33587208,7758650600,1,0⟩,
  ⟨1073774601,7758650630,1,0⟩,
  ⟨1073741831,7758650631,1,0⟩,
  ⟨1073742857,7758650631,1,0⟩,
  ⟨35433480201,7758650631,1,0⟩],[0, 0, 0, 13, 0, 12, 0],false⟩
def pathASecondSlackPureMemoNode30 : PureFullMemoNode := ⟨[0, 1, 3, 5, 6, 8, 9],[0, 1, 3, 5, 6, 8, 9],[⟨34359771144,7758649574,1,0⟩,
  ⟨34393325578,7758649574,1,0⟩,
  ⟨34359738374,7758649575,1,0⟩,
  ⟨34359738408,7758649575,1,0⟩,
  ⟨34360786952,7758649575,1,0⟩,
  ⟨34393292808,7758649575,1,0⟩,
  ⟨34393292842,7758649575,1,0⟩,
  ⟨34394341386,7758649575,1,0⟩,
  ⟨36507222026,7758649575,1,0⟩,
  ⟨35433512969,7758649606,(-1),0⟩,
  ⟨35433480201,7758649607,1,0⟩,
  ⟨1073741829,7758650567,1,0⟩,
  ⟨1073741831,7758650567,1,0⟩,
  ⟨1073742855,7758650567,1,0⟩,
  ⟨1073742857,7758650567,1,0⟩,
  ⟨35433480199,7758650567,2,0⟩,
  ⟨35433480201,7758650567,1,0⟩,
  ⟨35433481225,7758650567,1,0⟩,
  ⟨36028798092705799,7758650567,1,0⟩,
  ⟨36028798092706825,7758650567,1,0⟩,
  ⟨36028832452444169,7758650567,1,0⟩,
  ⟨1073774599,7758650568,1,0⟩,
  ⟨1073774601,7758650568,1,0⟩,
  ⟨35433512969,7758650568,1,0⟩,
  ⟨36028798092738569,7758650568,1,0⟩,
  ⟨32772,7758650598,1,0⟩,
  ⟨32774,7758650598,3,0⟩,
  ⟨32776,7758650598,1,0⟩,
  ⟨33587206,7758650598,1,0⟩,
  ⟨33587208,7758650598,2,0⟩,
  ⟨34359771142,7758650598,1,0⟩,
  ⟨34359771144,7758650598,2,0⟩,
  ⟨34393325576,7758650598,1,0⟩,
  ⟨34393325578,7758650598,1,0⟩,
  ⟨36028797018996742,7758650598,1,0⟩,
  ⟨36028797018996744,7758650598,2,0⟩,
  ⟨36028797052551176,7758650598,1,0⟩,
  ⟨36028797052551178,7758650598,1,0⟩,
  ⟨0,7758650599,1,0⟩,
  ⟨2,7758650599,6,0⟩,
  ⟨4,7758650599,8,0⟩,
  ⟨6,7758650599,2,0⟩,
  ⟨34,7758650599,1,0⟩,
  ⟨36,7758650599,5,0⟩,
  ⟨38,7758650599,5,0⟩,
  ⟨40,7758650599,1,0⟩,
  ⟨1026,7758650599,1,0⟩,
  ⟨1028,7758650599,5,0⟩,
  ⟨1030,7758650599,5,0⟩,
  ⟨1032,7758650599,1,0⟩,
  ⟨1060,7758650599,1,0⟩,
  ⟨1062,7758650599,4,0⟩,
  ⟨1064,7758650599,2,0⟩,
  ⟨65540,7758650599,(-1),0⟩,
  ⟨65542,7758650599,(-4),0⟩,
  ⟨65544,7758650599,(-2),0⟩,
  ⟨1048578,7758650599,1,0⟩,
  ⟨1048580,7758650599,5,0⟩,
  ⟨1048582,7758650599,5,0⟩,
  ⟨1048584,7758650599,1,0⟩,
  ⟨1049604,7758650599,1,0⟩,
  ⟨1049606,7758650599,4,0⟩,
  ⟨1049608,7758650599,2,0⟩,
  ⟨33554434,7758650599,1,0⟩,
  ⟨33554436,7758650599,5,0⟩,
  ⟨33554438,7758650599,5,0⟩,
  ⟨33554468,7758650599,1,0⟩,
  ⟨33554470,7758650599,4,0⟩,
  ⟨33554472,7758650599,3,0⟩,
  ⟨33555460,7758650599,1,0⟩,
  ⟨33555462,7758650599,4,0⟩,
  ⟨33555464,7758650599,3,0⟩,
  ⟨33555494,7758650599,1,0⟩,
  ⟨33555496,7758650599,3,0⟩,
  ⟨33555498,7758650599,1,0⟩,
  ⟨33619974,7758650599,(-1),0⟩,
  ⟨33619976,7758650599,(-3),0⟩,
  ⟨33619978,7758650599,(-1),0⟩,
  ⟨34603012,7758650599,1,0⟩,
  ⟨34603014,7758650599,4,0⟩,
  ⟨34603016,7758650599,3,0⟩,
  ⟨34604038,7758650599,1,0⟩,
  ⟨34604040,7758650599,3,0⟩,
  ⟨34604042,7758650599,1,0⟩,
  ⟨2147483652,7758650599,1,0⟩,
  ⟨2147483654,7758650599,4,0⟩,
  ⟨2147483656,7758650599,3,0⟩,
  ⟨2147484678,7758650599,1,0⟩,
  ⟨2147484680,7758650599,3,0⟩,
  ⟨2147484682,7758650599,1,0⟩,
  ⟨34359738370,7758650599,2,0⟩,
  ⟨34359738372,7758650599,10,0⟩,
  ⟨34359738374,7758650599,9,0⟩,
  ⟨34359738376,7758650599,1,0⟩,
  ⟨34359738404,7758650599,2,0⟩,
  ⟨34359738406,7758650599,8,0⟩,
  ⟨34359738408,7758650599,4,0⟩,
  ⟨34359739396,7758650599,1,0⟩,
  ⟨34359739398,7758650599,4,0⟩,
  ⟨34359739400,7758650599,2,0⟩,
  ⟨34359739430,7758650599,1,0⟩,
  ⟨34359739432,7758650599,3,0⟩,
  ⟨34359803910,7758650599,(-1),0⟩,
  ⟨34359803912,7758650599,(-3),0⟩,
  ⟨34360786948,7758650599,2,0⟩,
  ⟨34360786950,7758650599,8,0⟩,
  ⟨34360786952,7758650599,4,0⟩,
  ⟨34360787974,7758650599,1,0⟩,
  ⟨34360787976,7758650599,3,0⟩,
  ⟨34393292804,7758650599,2,0⟩,
  ⟨34393292806,7758650599,8,0⟩,
  ⟨34393292808,7758650599,5,0⟩,
  ⟨34393292838,7758650599,2,0⟩,
  ⟨34393292840,7758650599,6,0⟩,
  ⟨34393292842,7758650599,2,0⟩,
  ⟨34393293830,7758650599,1,0⟩,
  ⟨34393293832,7758650599,3,0⟩,
  ⟨34393293834,7758650599,1,0⟩,
  ⟨34393293864,7758650599,1,0⟩,
  ⟨34393293866,7758650599,2,0⟩,
  ⟨34393358344,7758650599,(-1),0⟩,
  ⟨34393358346,7758650599,(-2),0⟩,
  ⟨34394341382,7758650599,2,0⟩,
  ⟨34394341384,7758650599,6,0⟩,
  ⟨34394341386,7758650599,2,0⟩,
  ⟨34394342408,7758650599,1,0⟩,
  ⟨34394342410,7758650599,2,0⟩,
  ⟨36507222022,7758650599,2,0⟩,
  ⟨36507222024,7758650599,6,0⟩,
  ⟨36507222026,7758650599,2,0⟩,
  ⟨36507223048,7758650599,1,0⟩,
  ⟨36507223050,7758650599,2,0⟩,
  ⟨36028797018963970,7758650599,1,0⟩,
  ⟨36028797018963972,7758650599,5,0⟩,
  ⟨36028797018963974,7758650599,4,0⟩,
  ⟨36028797018964004,7758650599,1,0⟩,
  ⟨36028797018964006,7758650599,4,0⟩,
  ⟨36028797018964008,7758650599,2,0⟩,
  ⟨36028797018964996,7758650599,1,0⟩,
  ⟨36028797018964998,7758650599,4,0⟩,
  ⟨36028797018965000,7758650599,2,0⟩,
  ⟨36028797018965030,7758650599,1,0⟩,
  ⟨36028797018965032,7758650599,3,0⟩,
  ⟨36028797019029510,7758650599,(-1),0⟩,
  ⟨36028797019029512,7758650599,(-3),0⟩,
  ⟨36028797020012548,7758650599,1,0⟩,
  ⟨36028797020012550,7758650599,4,0⟩,
  ⟨36028797020012552,7758650599,2,0⟩,
  ⟨36028797020013574,7758650599,1,0⟩,
  ⟨36028797020013576,7758650599,3,0⟩,
  ⟨36028797052518404,7758650599,1,0⟩,
  ⟨36028797052518406,7758650599,4,0⟩,
  ⟨36028797052518408,7758650599,2,0⟩,
  ⟨36028797052518438,7758650599,1,0⟩,
  ⟨36028797052518440,7758650599,3,0⟩,
  ⟨36028797052518442,7758650599,1,0⟩,
  ⟨36028797052519430,7758650599,1,0⟩,
  ⟨36028797052519432,7758650599,3,0⟩,
  ⟨36028797052519434,7758650599,1,0⟩,
  ⟨36028797052519464,7758650599,1,0⟩,
  ⟨36028797052519466,7758650599,2,0⟩,
  ⟨36028797052583944,7758650599,(-1),0⟩,
  ⟨36028797052583946,7758650599,(-2),0⟩,
  ⟨36028797053566982,7758650599,1,0⟩,
  ⟨36028797053566984,7758650599,3,0⟩,
  ⟨36028797053566986,7758650599,1,0⟩,
  ⟨36028797053568008,7758650599,1,0⟩,
  ⟨36028797053568010,7758650599,2,0⟩,
  ⟨36028799166447622,7758650599,1,0⟩,
  ⟨36028799166447624,7758650599,3,0⟩,
  ⟨36028799166447626,7758650599,1,0⟩,
  ⟨36028799166448648,7758650599,1,0⟩,
  ⟨36028799166448650,7758650599,2,0⟩,
  ⟨36028831378702340,7758650599,1,0⟩,
  ⟨36028831378702342,7758650599,4,0⟩,
  ⟨36028831378702344,7758650599,2,0⟩,
  ⟨36028831378702374,7758650599,1,0⟩,
  ⟨36028831378702376,7758650599,3,0⟩,
  ⟨36028831379750918,7758650599,1,0⟩,
  ⟨36028831379750920,7758650599,3,0⟩,
  ⟨36028831412256774,7758650599,1,0⟩,
  ⟨36028831412256776,7758650599,3,0⟩,
  ⟨36028831412256778,7758650599,1,0⟩,
  ⟨36028831412256808,7758650599,1,0⟩,
  ⟨36028831412256810,7758650599,2,0⟩,
  ⟨36028831413305352,7758650599,1,0⟩,
  ⟨36028831413305354,7758650599,2,0⟩,
  ⟨36028833526185992,7758650599,1,0⟩,
  ⟨36028833526185994,7758650599,2,0⟩,
  ⟨32772,7758650600,1,0⟩,
  ⟨32774,7758650600,3,0⟩,
  ⟨32776,7758650600,1,0⟩,
  ⟨33587206,7758650600,1,0⟩,
  ⟨33587208,7758650600,2,0⟩,
  ⟨34359771142,7758650600,1,0⟩,
  ⟨34359771144,7758650600,2,0⟩,
  ⟨34393325576,7758650600,1,0⟩,
  ⟨34393325578,7758650600,1,0⟩,
  ⟨36028797018996742,7758650600,1,0⟩,
  ⟨36028797018996744,7758650600,2,0⟩,
  ⟨36028797052551176,7758650600,1,0⟩,
  ⟨36028797052551178,7758650600,1,0⟩,
  ⟨1073774599,7758650630,1,0⟩,
  ⟨1073774601,7758650630,1,0⟩,
  ⟨35433512969,7758650630,1,0⟩,
  ⟨36028798092738569,7758650630,1,0⟩,
  ⟨1073741829,7758650631,1,0⟩,
  ⟨1073741831,7758650631,1,0⟩,
  ⟨1073742855,7758650631,1,0⟩,
  ⟨1073742857,7758650631,1,0⟩,
  ⟨35433480199,7758650631,2,0⟩,
  ⟨35433480201,7758650631,1,0⟩,
  ⟨35433481225,7758650631,1,0⟩,
  ⟨36028798092705799,7758650631,1,0⟩,
  ⟨36028798092706825,7758650631,1,0⟩,
  ⟨36028832452444169,7758650631,1,0⟩,
  ⟨35433480201,7758651591,1,0⟩,
  ⟨35433512969,7758651592,(-1),0⟩,
  ⟨34359738374,7758651623,1,0⟩,
  ⟨34359738408,7758651623,1,0⟩,
  ⟨34360786952,7758651623,1,0⟩,
  ⟨34393292808,7758651623,1,0⟩,
  ⟨34393292842,7758651623,1,0⟩,
  ⟨34394341386,7758651623,1,0⟩,
  ⟨36507222026,7758651623,1,0⟩,
  ⟨34359771144,7758651624,1,0⟩,
  ⟨34393325578,7758651624,1,0⟩],[18, 0, 16, 0, 0, 0, 14],false⟩
def pathASecondSlackPureMemoNode31 : PureFullMemoNode := ⟨[0, 1, 3, 5, 6, 8, 9],[0, 1, 3, 5, 6, 8, 11],[⟨36893488148492845063,7792204999,0,(-1)⟩,
  ⟨36893488148492846089,7792204999,0,(-1)⟩,
  ⟨36893488182852583433,7792204999,0,(-1)⟩,
  ⟨36893488148492877833,7792205000,0,(-1)⟩,
  ⟨36893488147419136006,7792205030,0,(-1)⟩,
  ⟨36893488147419136008,7792205030,0,(-2)⟩,
  ⟨36893488147452690440,7792205030,0,(-1)⟩,
  ⟨36893488147452690442,7792205030,0,(-1)⟩,
  ⟨36893488147419103234,7792205031,0,(-1)⟩,
  ⟨36893488147419103236,7792205031,0,(-5)⟩,
  ⟨36893488147419103238,7792205031,0,(-4)⟩,
  ⟨36893488147419103268,7792205031,0,(-1)⟩,
  ⟨36893488147419103270,7792205031,0,(-4)⟩,
  ⟨36893488147419103272,7792205031,0,(-2)⟩,
  ⟨36893488147419104260,7792205031,0,(-1)⟩,
  ⟨36893488147419104262,7792205031,0,(-4)⟩,
  ⟨36893488147419104264,7792205031,0,(-2)⟩,
  ⟨36893488147419104294,7792205031,0,(-1)⟩,
  ⟨36893488147419104296,7792205031,0,(-3)⟩,
  ⟨36893488147419168774,7792205031,0,1⟩,
  ⟨36893488147419168776,7792205031,0,3⟩,
  ⟨36893488147420151812,7792205031,0,(-1)⟩,
  ⟨36893488147420151814,7792205031,0,(-4)⟩,
  ⟨36893488147420151816,7792205031,0,(-2)⟩,
  ⟨36893488147420152838,7792205031,0,(-1)⟩,
  ⟨36893488147420152840,7792205031,0,(-3)⟩,
  ⟨36893488147452657668,7792205031,0,(-1)⟩,
  ⟨36893488147452657670,7792205031,0,(-4)⟩,
  ⟨36893488147452657672,7792205031,0,(-2)⟩,
  ⟨36893488147452657702,7792205031,0,(-1)⟩,
  ⟨36893488147452657704,7792205031,0,(-3)⟩,
  ⟨36893488147452657706,7792205031,0,(-1)⟩,
  ⟨36893488147452658694,7792205031,0,(-1)⟩,
  ⟨36893488147452658696,7792205031,0,(-3)⟩,
  ⟨36893488147452658698,7792205031,0,(-1)⟩,
  ⟨36893488147452658728,7792205031,0,(-1)⟩,
  ⟨36893488147452658730,7792205031,0,(-2)⟩,
  ⟨36893488147452723208,7792205031,0,1⟩,
  ⟨36893488147452723210,7792205031,0,2⟩,
  ⟨36893488147453706246,7792205031,0,(-1)⟩,
  ⟨36893488147453706248,7792205031,0,(-3)⟩,
  ⟨36893488147453706250,7792205031,0,(-1)⟩,
  ⟨36893488147453707272,7792205031,0,(-1)⟩,
  ⟨36893488147453707274,7792205031,0,(-2)⟩,
  ⟨36893488149566586886,7792205031,0,(-1)⟩,
  ⟨36893488149566586888,7792205031,0,(-3)⟩,
  ⟨36893488149566586890,7792205031,0,(-1)⟩,
  ⟨36893488149566587912,7792205031,0,(-1)⟩,
  ⟨36893488149566587914,7792205031,0,(-2)⟩,
  ⟨36893488181778841604,7792205031,0,(-1)⟩,
  ⟨36893488181778841606,7792205031,0,(-4)⟩,
  ⟨36893488181778841608,7792205031,0,(-2)⟩,
  ⟨36893488181778841638,7792205031,0,(-1)⟩,
  ⟨36893488181778841640,7792205031,0,(-3)⟩,
  ⟨36893488181779890182,7792205031,0,(-1)⟩,
  ⟨36893488181779890184,7792205031,0,(-3)⟩,
  ⟨36893488181812396038,7792205031,0,(-1)⟩,
  ⟨36893488181812396040,7792205031,0,(-3)⟩,
  ⟨36893488181812396042,7792205031,0,(-1)⟩,
  ⟨36893488181812396072,7792205031,0,(-1)⟩,
  ⟨36893488181812396074,7792205031,0,(-2)⟩,
  ⟨36893488181813444616,7792205031,0,(-1)⟩,
  ⟨36893488181813444618,7792205031,0,(-2)⟩,
  ⟨36893488183926325256,7792205031,0,(-1)⟩,
  ⟨36893488183926325258,7792205031,0,(-2)⟩,
  ⟨36893488147419136006,7792205032,0,(-1)⟩,
  ⟨36893488147419136008,7792205032,0,(-2)⟩,
  ⟨36893488147452690440,7792205032,0,(-1)⟩,
  ⟨36893488147452690442,7792205032,0,(-1)⟩,
  ⟨36893488148492877833,7792205062,0,(-1)⟩,
  ⟨36893488148492845063,7792205063,0,(-1)⟩,
  ⟨36893488148492846089,7792205063,0,(-1)⟩,
  ⟨36893488182852583433,7792205063,0,(-1)⟩],[19, 0, 17, 0, 0, 0, 0],false⟩
def pathASecondSlackPureMemoNode32 : PureFullMemoNode := ⟨[0, 1, 3, 5, 6, 8, 9],[0, 1, 4, 5, 6, 8, 9],[],[0, 0, 0, 0, 0, 0, 0],true⟩
def pathASecondSlackPureMemoNode33 : PureFullMemoNode := ⟨[1, 3, 5, 6, 8, 9, 11],[0, 1, 2, 5, 6, 9, 11],[⟨1073741829,7758650567,(-1),0⟩,
  ⟨1073742855,7758650567,(-1),0⟩,
  ⟨35433480199,7758650567,(-2),0⟩,
  ⟨35433481225,7758650567,(-1),0⟩,
  ⟨36028798092705799,7758650567,(-1),0⟩,
  ⟨36028798092706825,7758650567,(-1),0⟩,
  ⟨36028832452444169,7758650567,(-1),0⟩,
  ⟨1152921505680588807,7758650567,(-1),0⟩,
  ⟨1152921505680589833,7758650567,(-1),0⟩,
  ⟨1152921540040327177,7758650567,(-2),0⟩,
  ⟨1152921540040328203,7758650567,(-1),0⟩,
  ⟨1188950302699552777,7758650567,(-1),0⟩,
  ⟨1188950302699553803,7758650567,(-1),0⟩,
  ⟨1188950337059291147,7758650567,(-1),0⟩,
  ⟨73786976295911948297,7758650567,(-1),0⟩,
  ⟨73786976295911949323,7758650567,(-1),0⟩,
  ⟨73786976330271686667,7758650567,(-1),0⟩,
  ⟨37778931862958235451399,7758650567,(-1),0⟩,
  ⟨37778931862958235452425,7758650567,(-1),0⟩,
  ⟨37778931862992595189769,7758650567,(-2),0⟩,
  ⟨37778931862992595190795,7758650567,(-1),0⟩,
  ⟨37778967891755254415369,7758650567,(-1),0⟩,
  ⟨37778967891755254416395,7758650567,(-1),0⟩,
  ⟨37778967891789614153739,7758650567,(-1),0⟩,
  ⟨1073774599,7758650568,(-1),0⟩,
  ⟨35433512969,7758650568,(-1),0⟩,
  ⟨36028798092738569,7758650568,(-1),0⟩,
  ⟨1152921505680621577,7758650568,(-1),0⟩,
  ⟨1152921540040359947,7758650568,(-1),0⟩,
  ⟨1188950302699585547,7758650568,(-1),0⟩,
  ⟨73786976295911981067,7758650568,(-1),0⟩,
  ⟨37778931862958235484169,7758650568,(-1),0⟩,
  ⟨37778931862992595222539,7758650568,(-1),0⟩,
  ⟨37778967891755254448139,7758650568,(-1),0⟩,
  ⟨32774,7758650598,(-1),0⟩,
  ⟨34359771144,7758650598,(-1),0⟩,
  ⟨36028797018996744,7758650598,(-1),0⟩,
  ⟨1152921504606879752,7758650598,(-1),0⟩,
  ⟨1152921538966618122,7758650598,(-1),0⟩,
  ⟨1188950301625843722,7758650598,(-1),0⟩,
  ⟨73786976294838239242,7758650598,(-1),0⟩,
  ⟨37778931862957161742344,7758650598,(-1),0⟩,
  ⟨37778931862991521480714,7758650598,(-1),0⟩,
  ⟨37778967891754180706314,7758650598,(-1),0⟩,
  ⟨2,7758650599,(-1),0⟩,
  ⟨4,7758650599,(-2),0⟩,
  ⟨36,7758650599,(-1),0⟩,
  ⟨38,7758650599,(-1),0⟩,
  ⟨1028,7758650599,(-1),0⟩,
  ⟨1030,7758650599,(-1),0⟩,
  ⟨1062,7758650599,(-1),0⟩,
  ⟨65542,7758650599,1,0⟩,
  ⟨1048580,7758650599,(-1),0⟩,
  ⟨1048582,7758650599,(-1),0⟩,
  ⟨1049606,7758650599,(-1),0⟩,
  ⟨34359738372,7758650599,(-2),0⟩,
  ⟨34359738374,7758650599,(-3),0⟩,
  ⟨34359738406,7758650599,(-2),0⟩,
  ⟨34359738408,7758650599,(-1),0⟩,
  ⟨34359739398,7758650599,(-1),0⟩,
  ⟨34359739400,7758650599,(-1),0⟩,
  ⟨34359739432,7758650599,(-1),0⟩,
  ⟨34359803912,7758650599,1,0⟩,
  ⟨34360786950,7758650599,(-2),0⟩,
  ⟨34360786952,7758650599,(-1),0⟩,
  ⟨34360787976,7758650599,(-1),0⟩,
  ⟨36028797018963972,7758650599,(-1),0⟩,
  ⟨36028797018963974,7758650599,(-2),0⟩,
  ⟨36028797018964006,7758650599,(-1),0⟩,
  ⟨36028797018964008,7758650599,(-1),0⟩,
  ⟨36028797018964998,7758650599,(-1),0⟩,
  ⟨36028797018965000,7758650599,(-1),0⟩,
  ⟨36028797018965032,7758650599,(-1),0⟩,
  ⟨36028797019029512,7758650599,1,0⟩,
  ⟨36028797020012550,7758650599,(-1),0⟩,
  ⟨36028797020012552,7758650599,(-1),0⟩,
  ⟨36028797020013576,7758650599,(-1),0⟩,
  ⟨36028831378702342,7758650599,(-1),0⟩,
  ⟨36028831378702344,7758650599,(-1),0⟩,
  ⟨36028831378702376,7758650599,(-1),0⟩,
  ⟨36028831379750920,7758650599,(-1),0⟩,
  ⟨1152921504606846980,7758650599,(-1),0⟩,
  ⟨1152921504606846982,7758650599,(-2),0⟩,
  ⟨1152921504606847014,7758650599,(-1),0⟩,
  ⟨1152921504606847016,7758650599,(-1),0⟩,
  ⟨1152921504606848006,7758650599,(-1),0⟩,
  ⟨1152921504606848008,7758650599,(-1),0⟩,
  ⟨1152921504606848040,7758650599,(-1),0⟩,
  ⟨1152921504606912520,7758650599,1,0⟩,
  ⟨1152921504607895558,7758650599,(-1),0⟩,
  ⟨1152921504607895560,7758650599,(-1),0⟩,
  ⟨1152921504607896584,7758650599,(-1),0⟩,
  ⟨1152921538966585350,7758650599,(-2),0⟩,
  ⟨1152921538966585352,7758650599,(-3),0⟩,
  ⟨1152921538966585384,7758650599,(-2),0⟩,
  ⟨1152921538966585386,7758650599,(-1),0⟩,
  ⟨1152921538966586376,7758650599,(-1),0⟩,
  ⟨1152921538966586378,7758650599,(-1),0⟩,
  ⟨1152921538966586410,7758650599,(-1),0⟩,
  ⟨1152921538966650890,7758650599,1,0⟩,
  ⟨1152921538967633928,7758650599,(-2),0⟩,
  ⟨1152921538967633930,7758650599,(-1),0⟩,
  ⟨1152921538967634954,7758650599,(-1),0⟩,
  ⟨1188950301625810950,7758650599,(-1),0⟩,
  ⟨1188950301625810952,7758650599,(-2),0⟩,
  ⟨1188950301625810984,7758650599,(-1),0⟩,
  ⟨1188950301625810986,7758650599,(-1),0⟩,
  ⟨1188950301625811976,7758650599,(-1),0⟩,
  ⟨1188950301625811978,7758650599,(-1),0⟩,
  ⟨1188950301625812010,7758650599,(-1),0⟩,
  ⟨1188950301625876490,7758650599,1,0⟩,
  ⟨1188950301626859528,7758650599,(-1),0⟩,
  ⟨1188950301626859530,7758650599,(-1),0⟩,
  ⟨1188950301626860554,7758650599,(-1),0⟩,
  ⟨1188950335985549320,7758650599,(-1),0⟩,
  ⟨1188950335985549322,7758650599,(-1),0⟩,
  ⟨1188950335985549354,7758650599,(-1),0⟩,
  ⟨1188950335986597898,7758650599,(-1),0⟩,
  ⟨73786976294838206470,7758650599,(-1),0⟩,
  ⟨73786976294838206472,7758650599,(-2),0⟩,
  ⟨73786976294838206504,7758650599,(-1),0⟩,
  ⟨73786976294838206506,7758650599,(-1),0⟩,
  ⟨73786976294838207496,7758650599,(-1),0⟩,
  ⟨73786976294838207498,7758650599,(-1),0⟩,
  ⟨73786976294838207530,7758650599,(-1),0⟩,
  ⟨73786976294838272010,7758650599,1,0⟩,
  ⟨73786976294839255048,7758650599,(-1),0⟩,
  ⟨73786976294839255050,7758650599,(-1),0⟩,
  ⟨73786976294839256074,7758650599,(-1),0⟩,
  ⟨73786976329197944840,7758650599,(-1),0⟩,
  ⟨73786976329197944842,7758650599,(-1),0⟩,
  ⟨73786976329197944874,7758650599,(-1),0⟩,
  ⟨73786976329198993418,7758650599,(-1),0⟩,
  ⟨37778931862957161709572,7758650599,(-1),0⟩,
  ⟨37778931862957161709574,7758650599,(-2),0⟩,
  ⟨37778931862957161709606,7758650599,(-1),0⟩,
  ⟨37778931862957161709608,7758650599,(-1),0⟩,
  ⟨37778931862957161710598,7758650599,(-1),0⟩,
  ⟨37778931862957161710600,7758650599,(-1),0⟩,
  ⟨37778931862957161710632,7758650599,(-1),0⟩,
  ⟨37778931862957161775112,7758650599,1,0⟩,
  ⟨37778931862957162758150,7758650599,(-1),0⟩,
  ⟨37778931862957162758152,7758650599,(-1),0⟩,
  ⟨37778931862957162759176,7758650599,(-1),0⟩,
  ⟨37778931862991521447942,7758650599,(-2),0⟩,
  ⟨37778931862991521447944,7758650599,(-3),0⟩,
  ⟨37778931862991521447976,7758650599,(-2),0⟩,
  ⟨37778931862991521447978,7758650599,(-1),0⟩,
  ⟨37778931862991521448968,7758650599,(-1),0⟩,
  ⟨37778931862991521448970,7758650599,(-1),0⟩,
  ⟨37778931862991521449002,7758650599,(-1),0⟩,
  ⟨37778931862991521513482,7758650599,1,0⟩,
  ⟨37778931862991522496520,7758650599,(-2),0⟩,
  ⟨37778931862991522496522,7758650599,(-1),0⟩,
  ⟨37778931862991522497546,7758650599,(-1),0⟩,
  ⟨37778967891754180673542,7758650599,(-1),0⟩,
  ⟨37778967891754180673544,7758650599,(-2),0⟩,
  ⟨37778967891754180673576,7758650599,(-1),0⟩,
  ⟨37778967891754180673578,7758650599,(-1),0⟩,
  ⟨37778967891754180674568,7758650599,(-1),0⟩,
  ⟨37778967891754180674570,7758650599,(-1),0⟩,
  ⟨37778967891754180674602,7758650599,(-1),0⟩,
  ⟨37778967891754180739082,7758650599,1,0⟩,
  ⟨37778967891754181722120,7758650599,(-1),0⟩,
  ⟨37778967891754181722122,7758650599,(-1),0⟩,
  ⟨37778967891754181723146,7758650599,(-1),0⟩,
  ⟨37778967891788540411912,7758650599,(-1),0⟩,
  ⟨37778967891788540411914,7758650599,(-1),0⟩,
  ⟨37778967891788540411946,7758650599,(-1),0⟩,
  ⟨37778967891788541460490,7758650599,(-1),0⟩,
  ⟨32774,7758650600,(-1),0⟩,
  ⟨34359771144,7758650600,(-1),0⟩,
  ⟨36028797018996744,7758650600,(-1),0⟩,
  ⟨1152921504606879752,7758650600,(-1),0⟩,
  ⟨1152921538966618122,7758650600,(-1),0⟩,
  ⟨1188950301625843722,7758650600,(-1),0⟩,
  ⟨73786976294838239242,7758650600,(-1),0⟩,
  ⟨37778931862957161742344,7758650600,(-1),0⟩,
  ⟨37778931862991521480714,7758650600,(-1),0⟩,
  ⟨37778967891754180706314,7758650600,(-1),0⟩,
  ⟨36893488148492845064,7792204999,(-1),0⟩,
  ⟨36893488148492846090,7792204999,(-1),0⟩,
  ⟨36893488182852583434,7792204999,(-1),0⟩,
  ⟨36893488148492877834,7792205000,(-1),0⟩,
  ⟨36893488147419136009,7792205030,(-1),0⟩,
  ⟨36893488147419103237,7792205031,(-1),0⟩,
  ⟨36893488147419103239,7792205031,(-2),0⟩,
  ⟨36893488147419103271,7792205031,(-1),0⟩,
  ⟨36893488147419103273,7792205031,(-1),0⟩,
  ⟨36893488147419104263,7792205031,(-1),0⟩,
  ⟨36893488147419104265,7792205031,(-1),0⟩,
  ⟨36893488147419104297,7792205031,(-1),0⟩,
  ⟨36893488147419168777,7792205031,1,0⟩,
  ⟨36893488147420151815,7792205031,(-1),0⟩,
  ⟨36893488147420151817,7792205031,(-1),0⟩,
  ⟨36893488147420152841,7792205031,(-1),0⟩,
  ⟨36893488181778841607,7792205031,(-1),0⟩,
  ⟨36893488181778841609,7792205031,(-1),0⟩,
  ⟨36893488181778841641,7792205031,(-1),0⟩,
  ⟨36893488181779890185,7792205031,(-1),0⟩,
  ⟨36893488147419136009,7792205032,(-1),0⟩,
  ⟨36893488182852583434,7792206023,(-1),0⟩,
  ⟨36893488182852616202,7792206024,1,0⟩],[21, 0, 0, 20, 0, 0, 0],false⟩
def pathASecondSlackPureMemoNode34 : PureFullMemoNode := ⟨[1, 3, 5, 6, 8, 9, 11],[0, 2, 5, 6, 8, 9, 11],[⟨2,7758650599,(-1),0⟩,
  ⟨36,7758650599,(-1),0⟩,
  ⟨1028,7758650599,(-1),0⟩,
  ⟨1062,7758650599,(-1),0⟩,
  ⟨65542,7758650599,1,0⟩,
  ⟨1048580,7758650599,(-1),0⟩,
  ⟨1049606,7758650599,(-1),0⟩,
  ⟨33554436,7758650599,(-1),0⟩,
  ⟨33554470,7758650599,(-1),0⟩,
  ⟨33555462,7758650599,(-1),0⟩,
  ⟨33555496,7758650599,(-1),0⟩,
  ⟨33619976,7758650599,1,0⟩,
  ⟨34603014,7758650599,(-1),0⟩,
  ⟨34604040,7758650599,(-1),0⟩,
  ⟨2147483654,7758650599,(-1),0⟩,
  ⟨2147484680,7758650599,(-1),0⟩,
  ⟨34359738372,7758650599,(-2),0⟩,
  ⟨34359738406,7758650599,(-2),0⟩,
  ⟨34359739398,7758650599,(-1),0⟩,
  ⟨34359739432,7758650599,(-1),0⟩,
  ⟨34359803912,7758650599,1,0⟩,
  ⟨34360786950,7758650599,(-2),0⟩,
  ⟨34360787976,7758650599,(-1),0⟩,
  ⟨34393292806,7758650599,(-2),0⟩,
  ⟨34393292840,7758650599,(-2),0⟩,
  ⟨34393293832,7758650599,(-1),0⟩,
  ⟨34393293866,7758650599,(-1),0⟩,
  ⟨34393358346,7758650599,1,0⟩,
  ⟨34394341384,7758650599,(-2),0⟩,
  ⟨34394342410,7758650599,(-1),0⟩,
  ⟨36507222024,7758650599,(-2),0⟩,
  ⟨36507223050,7758650599,(-1),0⟩,
  ⟨36028797018963972,7758650599,(-1),0⟩,
  ⟨36028797018964006,7758650599,(-1),0⟩,
  ⟨36028797018964998,7758650599,(-1),0⟩,
  ⟨36028797018965032,7758650599,(-1),0⟩,
  ⟨36028797019029512,7758650599,1,0⟩,
  ⟨36028797020012550,7758650599,(-1),0⟩,
  ⟨36028797020013576,7758650599,(-1),0⟩,
  ⟨36028797052518406,7758650599,(-1),0⟩,
  ⟨36028797052518440,7758650599,(-1),0⟩,
  ⟨36028797052519432,7758650599,(-1),0⟩,
  ⟨36028797052519466,7758650599,(-1),0⟩,
  ⟨36028797052583946,7758650599,1,0⟩,
  ⟨36028797053566984,7758650599,(-1),0⟩,
  ⟨36028797053568010,7758650599,(-1),0⟩,
  ⟨36028799166447624,7758650599,(-1),0⟩,
  ⟨36028799166448650,7758650599,(-1),0⟩,
  ⟨36028831378702342,7758650599,(-1),0⟩,
  ⟨36028831378702376,7758650599,(-1),0⟩,
  ⟨36028831379750920,7758650599,(-1),0⟩,
  ⟨36028831412256776,7758650599,(-1),0⟩,
  ⟨36028831412256810,7758650599,(-1),0⟩,
  ⟨36028831413305354,7758650599,(-1),0⟩,
  ⟨36028833526185994,7758650599,(-1),0⟩,
  ⟨1152921504606846980,7758650599,(-1),0⟩,
  ⟨1152921504606847014,7758650599,(-1),0⟩,
  ⟨1152921504606848006,7758650599,(-1),0⟩,
  ⟨1152921504606848040,7758650599,(-1),0⟩,
  ⟨1152921504606912520,7758650599,1,0⟩,
  ⟨1152921504607895558,7758650599,(-1),0⟩,
  ⟨1152921504607896584,7758650599,(-1),0⟩,
  ⟨1152921504640401414,7758650599,(-1),0⟩,
  ⟨1152921504640401448,7758650599,(-1),0⟩,
  ⟨1152921504640402440,7758650599,(-1),0⟩,
  ⟨1152921504640402474,7758650599,(-1),0⟩,
  ⟨1152921504640466954,7758650599,1,0⟩,
  ⟨1152921504641449992,7758650599,(-1),0⟩,
  ⟨1152921504641451018,7758650599,(-1),0⟩,
  ⟨1152921506754330632,7758650599,(-1),0⟩,
  ⟨1152921506754331658,7758650599,(-1),0⟩,
  ⟨1152921538966585350,7758650599,(-2),0⟩,
  ⟨1152921538966585384,7758650599,(-2),0⟩,
  ⟨1152921538966586376,7758650599,(-1),0⟩,
  ⟨1152921538966586410,7758650599,(-1),0⟩,
  ⟨1152921538966650890,7758650599,1,0⟩,
  ⟨1152921538967633928,7758650599,(-2),0⟩,
  ⟨1152921538967634954,7758650599,(-1),0⟩,
  ⟨1152921539000139784,7758650599,(-2),0⟩,
  ⟨1152921539000139818,7758650599,(-2),0⟩,
  ⟨1152921539000140810,7758650599,(-1),0⟩,
  ⟨1152921539000140844,7758650599,(-1),0⟩,
  ⟨1152921539000205324,7758650599,1,0⟩,
  ⟨1152921539001188362,7758650599,(-2),0⟩,
  ⟨1152921539001189388,7758650599,(-1),0⟩,
  ⟨1152921541114069002,7758650599,(-2),0⟩,
  ⟨1152921541114070028,7758650599,(-1),0⟩,
  ⟨1188950301625810950,7758650599,(-1),0⟩,
  ⟨1188950301625810984,7758650599,(-1),0⟩,
  ⟨1188950301625811976,7758650599,(-1),0⟩,
  ⟨1188950301625812010,7758650599,(-1),0⟩,
  ⟨1188950301625876490,7758650599,1,0⟩,
  ⟨1188950301626859528,7758650599,(-1),0⟩,
  ⟨1188950301626860554,7758650599,(-1),0⟩,
  ⟨1188950301659365384,7758650599,(-1),0⟩,
  ⟨1188950301659365418,7758650599,(-1),0⟩,
  ⟨1188950301659366410,7758650599,(-1),0⟩,
  ⟨1188950301659366444,7758650599,(-1),0⟩,
  ⟨1188950301659430924,7758650599,1,0⟩,
  ⟨1188950301660413962,7758650599,(-1),0⟩,
  ⟨1188950301660414988,7758650599,(-1),0⟩,
  ⟨1188950303773294602,7758650599,(-1),0⟩,
  ⟨1188950303773295628,7758650599,(-1),0⟩,
  ⟨1188950335985549320,7758650599,(-1),0⟩,
  ⟨1188950335985549354,7758650599,(-1),0⟩,
  ⟨1188950335986597898,7758650599,(-1),0⟩,
  ⟨1188950336019103754,7758650599,(-1),0⟩,
  ⟨1188950336019103788,7758650599,(-1),0⟩,
  ⟨1188950336020152332,7758650599,(-1),0⟩,
  ⟨1188950338133032972,7758650599,(-1),0⟩,
  ⟨73786976294838206470,7758650599,(-1),0⟩,
  ⟨73786976294838206504,7758650599,(-1),0⟩,
  ⟨73786976294838207496,7758650599,(-1),0⟩,
  ⟨73786976294838207530,7758650599,(-1),0⟩,
  ⟨73786976294838272010,7758650599,1,0⟩,
  ⟨73786976294839255048,7758650599,(-1),0⟩,
  ⟨73786976294839256074,7758650599,(-1),0⟩,
  ⟨73786976294871760904,7758650599,(-1),0⟩,
  ⟨73786976294871760938,7758650599,(-1),0⟩,
  ⟨73786976294871761930,7758650599,(-1),0⟩,
  ⟨73786976294871761964,7758650599,(-1),0⟩,
  ⟨73786976294871826444,7758650599,1,0⟩,
  ⟨73786976294872809482,7758650599,(-1),0⟩,
  ⟨73786976294872810508,7758650599,(-1),0⟩,
  ⟨73786976296985690122,7758650599,(-1),0⟩,
  ⟨73786976296985691148,7758650599,(-1),0⟩,
  ⟨73786976329197944840,7758650599,(-1),0⟩,
  ⟨73786976329197944874,7758650599,(-1),0⟩,
  ⟨73786976329198993418,7758650599,(-1),0⟩,
  ⟨73786976329231499274,7758650599,(-1),0⟩,
  ⟨73786976329231499308,7758650599,(-1),0⟩,
  ⟨73786976329232547852,7758650599,(-1),0⟩,
  ⟨73786976331345428492,7758650599,(-1),0⟩,
  ⟨37778931862957161709572,7758650599,(-1),0⟩,
  ⟨37778931862957161709606,7758650599,(-1),0⟩,
  ⟨37778931862957161710598,7758650599,(-1),0⟩,
  ⟨37778931862957161710632,7758650599,(-1),0⟩,
  ⟨37778931862957161775112,7758650599,1,0⟩,
  ⟨37778931862957162758150,7758650599,(-1),0⟩,
  ⟨37778931862957162759176,7758650599,(-1),0⟩,
  ⟨37778931862957195264006,7758650599,(-1),0⟩,
  ⟨37778931862957195264040,7758650599,(-1),0⟩,
  ⟨37778931862957195265032,7758650599,(-1),0⟩,
  ⟨37778931862957195265066,7758650599,(-1),0⟩,
  ⟨37778931862957195329546,7758650599,1,0⟩,
  ⟨37778931862957196312584,7758650599,(-1),0⟩,
  ⟨37778931862957196313610,7758650599,(-1),0⟩,
  ⟨37778931862959309193224,7758650599,(-1),0⟩,
  ⟨37778931862959309194250,7758650599,(-1),0⟩,
  ⟨37778931862991521447942,7758650599,(-2),0⟩,
  ⟨37778931862991521447976,7758650599,(-2),0⟩,
  ⟨37778931862991521448968,7758650599,(-1),0⟩,
  ⟨37778931862991521449002,7758650599,(-1),0⟩,
  ⟨37778931862991521513482,7758650599,1,0⟩,
  ⟨37778931862991522496520,7758650599,(-2),0⟩,
  ⟨37778931862991522497546,7758650599,(-1),0⟩,
  ⟨37778931862991555002376,7758650599,(-2),0⟩,
  ⟨37778931862991555002410,7758650599,(-2),0⟩,
  ⟨37778931862991555003402,7758650599,(-1),0⟩,
  ⟨37778931862991555003436,7758650599,(-1),0⟩,
  ⟨37778931862991555067916,7758650599,1,0⟩,
  ⟨37778931862991556050954,7758650599,(-2),0⟩,
  ⟨37778931862991556051980,7758650599,(-1),0⟩,
  ⟨37778931862993668931594,7758650599,(-2),0⟩,
  ⟨37778931862993668932620,7758650599,(-1),0⟩,
  ⟨37778967891754180673542,7758650599,(-1),0⟩,
  ⟨37778967891754180673576,7758650599,(-1),0⟩,
  ⟨37778967891754180674568,7758650599,(-1),0⟩,
  ⟨37778967891754180674602,7758650599,(-1),0⟩,
  ⟨37778967891754180739082,7758650599,1,0⟩,
  ⟨37778967891754181722120,7758650599,(-1),0⟩,
  ⟨37778967891754181723146,7758650599,(-1),0⟩,
  ⟨37778967891754214227976,7758650599,(-1),0⟩,
  ⟨37778967891754214228010,7758650599,(-1),0⟩,
  ⟨37778967891754214229002,7758650599,(-1),0⟩,
  ⟨37778967891754214229036,7758650599,(-1),0⟩,
  ⟨37778967891754214293516,7758650599,1,0⟩,
  ⟨37778967891754215276554,7758650599,(-1),0⟩,
  ⟨37778967891754215277580,7758650599,(-1),0⟩,
  ⟨37778967891756328157194,7758650599,(-1),0⟩,
  ⟨37778967891756328158220,7758650599,(-1),0⟩,
  ⟨37778967891788540411912,7758650599,(-1),0⟩,
  ⟨37778967891788540411946,7758650599,(-1),0⟩,
  ⟨37778967891788541460490,7758650599,(-1),0⟩,
  ⟨37778967891788573966346,7758650599,(-1),0⟩,
  ⟨37778967891788573966380,7758650599,(-1),0⟩,
  ⟨37778967891788575014924,7758650599,(-1),0⟩,
  ⟨37778967891790687895564,7758650599,(-1),0⟩,
  ⟨1073774599,7758650630,(-1),0⟩,
  ⟨35433512969,7758650630,(-1),0⟩,
  ⟨36028798092738569,7758650630,(-1),0⟩,
  ⟨1152921505680621577,7758650630,(-1),0⟩,
  ⟨1152921540040359947,7758650630,(-1),0⟩,
  ⟨1188950302699585547,7758650630,(-1),0⟩,
  ⟨73786976295911981067,7758650630,(-1),0⟩,
  ⟨37778931862958235484169,7758650630,(-1),0⟩,
  ⟨37778931862992595222539,7758650630,(-1),0⟩,
  ⟨37778967891755254448139,7758650630,(-1),0⟩,
  ⟨1073741829,7758650631,(-1),0⟩,
  ⟨1073742855,7758650631,(-1),0⟩,
  ⟨35433480199,7758650631,(-2),0⟩,
  ⟨35433481225,7758650631,(-1),0⟩,
  ⟨36028798092705799,7758650631,(-1),0⟩,
  ⟨36028798092706825,7758650631,(-1),0⟩,
  ⟨36028832452444169,7758650631,(-1),0⟩,
  ⟨1152921505680588807,7758650631,(-1),0⟩,
  ⟨1152921505680589833,7758650631,(-1),0⟩,
  ⟨1152921540040327177,7758650631,(-2),0⟩,
  ⟨1152921540040328203,7758650631,(-1),0⟩,
  ⟨1188950302699552777,7758650631,(-1),0⟩,
  ⟨1188950302699553803,7758650631,(-1),0⟩,
  ⟨1188950337059291147,7758650631,(-1),0⟩,
  ⟨73786976295911948297,7758650631,(-1),0⟩,
  ⟨73786976295911949323,7758650631,(-1),0⟩,
  ⟨73786976330271686667,7758650631,(-1),0⟩,
  ⟨37778931862958235451399,7758650631,(-1),0⟩,
  ⟨37778931862958235452425,7758650631,(-1),0⟩,
  ⟨37778931862992595189769,7758650631,(-2),0⟩,
  ⟨37778931862992595190795,7758650631,(-1),0⟩,
  ⟨37778967891755254415369,7758650631,(-1),0⟩,
  ⟨37778967891755254416395,7758650631,(-1),0⟩,
  ⟨37778967891789614153739,7758650631,(-1),0⟩,
  ⟨36893488147419103237,7792205031,(-1),0⟩,
  ⟨36893488147419103271,7792205031,(-1),0⟩,
  ⟨36893488147419104263,7792205031,(-1),0⟩,
  ⟨36893488147419104297,7792205031,(-1),0⟩,
  ⟨36893488147419168777,7792205031,1,0⟩,
  ⟨36893488147420151815,7792205031,(-1),0⟩,
  ⟨36893488147420152841,7792205031,(-1),0⟩,
  ⟨36893488147452657671,7792205031,(-1),0⟩,
  ⟨36893488147452657705,7792205031,(-1),0⟩,
  ⟨36893488147452658697,7792205031,(-1),0⟩,
  ⟨36893488147452658731,7792205031,(-1),0⟩,
  ⟨36893488147452723211,7792205031,1,0⟩,
  ⟨36893488147453706249,7792205031,(-1),0⟩,
  ⟨36893488147453707275,7792205031,(-1),0⟩,
  ⟨36893488149566586889,7792205031,(-1),0⟩,
  ⟨36893488149566587915,7792205031,(-1),0⟩,
  ⟨36893488181778841607,7792205031,(-1),0⟩,
  ⟨36893488181778841641,7792205031,(-1),0⟩,
  ⟨36893488181779890185,7792205031,(-1),0⟩,
  ⟨36893488181812396041,7792205031,(-1),0⟩,
  ⟨36893488181812396075,7792205031,(-1),0⟩,
  ⟨36893488181813444619,7792205031,(-1),0⟩,
  ⟨36893488183926325259,7792205031,(-1),0⟩,
  ⟨36893488148492877834,7792205062,(-1),0⟩,
  ⟨36893488148492845064,7792205063,(-1),0⟩,
  ⟨36893488148492846090,7792205063,(-1),0⟩,
  ⟨36893488182852583434,7792205063,(-1),0⟩,
  ⟨36893488181778841607,7792206055,(-1),0⟩,
  ⟨36893488181778841641,7792206055,(-1),0⟩,
  ⟨36893488181779890185,7792206055,(-1),0⟩,
  ⟨36893488181812396041,7792206055,(-1),0⟩,
  ⟨36893488181812396075,7792206055,(-1),0⟩,
  ⟨36893488181813444619,7792206055,(-1),0⟩,
  ⟨36893488183926325259,7792206055,(-1),0⟩,
  ⟨36893488181778874377,7792206056,(-1),0⟩,
  ⟨36893488181812428811,7792206056,(-1),0⟩],[26, 0, 25, 24, 0, 0, 0],false⟩
def pathASecondSlackPureMemoNode35 : PureFullMemoNode := ⟨[1, 3, 5, 6, 8, 9, 11],[1, 2, 5, 6, 8, 9, 11],[⟨32773,7758650598,0,1⟩,
  ⟨33587207,7758650598,0,1⟩,
  ⟨34359771143,7758650598,0,1⟩,
  ⟨34393325577,7758650598,0,1⟩,
  ⟨36028797018996743,7758650598,0,1⟩,
  ⟨36028797052551177,7758650598,0,1⟩,
  ⟨1152921504606879751,7758650598,0,1⟩,
  ⟨1152921504640434185,7758650598,0,1⟩,
  ⟨1152921538966618121,7758650598,0,1⟩,
  ⟨1152921539000172555,7758650598,0,1⟩,
  ⟨1188950301625843721,7758650598,0,1⟩,
  ⟨1188950301659398155,7758650598,0,1⟩,
  ⟨73786976294838239241,7758650598,0,1⟩,
  ⟨73786976294871793675,7758650598,0,1⟩,
  ⟨37778931862957161742343,7758650598,0,1⟩,
  ⟨37778931862957195296777,7758650598,0,1⟩,
  ⟨37778931862991521480713,7758650598,0,1⟩,
  ⟨37778931862991555035147,7758650598,0,1⟩,
  ⟨37778967891754180706313,7758650598,0,1⟩,
  ⟨37778967891754214260747,7758650598,0,1⟩,
  ⟨1,7758650599,0,1⟩,
  ⟨3,7758650599,0,2⟩,
  ⟨35,7758650599,0,1⟩,
  ⟨37,7758650599,0,1⟩,
  ⟨1027,7758650599,0,1⟩,
  ⟨1029,7758650599,0,1⟩,
  ⟨1061,7758650599,0,1⟩,
  ⟨65541,7758650599,0,(-1)⟩,
  ⟨1048579,7758650599,0,1⟩,
  ⟨1048581,7758650599,0,1⟩,
  ⟨1049605,7758650599,0,1⟩,
  ⟨33554435,7758650599,0,1⟩,
  ⟨33554437,7758650599,0,2⟩,
  ⟨33554469,7758650599,0,1⟩,
  ⟨33554471,7758650599,0,1⟩,
  ⟨33555461,7758650599,0,1⟩,
  ⟨33555463,7758650599,0,1⟩,
  ⟨33555495,7758650599,0,1⟩,
  ⟨33619975,7758650599,0,(-1)⟩,
  ⟨34603013,7758650599,0,1⟩,
  ⟨34603015,7758650599,0,1⟩,
  ⟨34604039,7758650599,0,1⟩,
  ⟨2147483653,7758650599,0,1⟩,
  ⟨2147483655,7758650599,0,1⟩,
  ⟨2147484679,7758650599,0,1⟩,
  ⟨34359738371,7758650599,0,2⟩,
  ⟨34359738373,7758650599,0,3⟩,
  ⟨34359738405,7758650599,0,2⟩,
  ⟨34359738407,7758650599,0,1⟩,
  ⟨34359739397,7758650599,0,1⟩,
  ⟨34359739399,7758650599,0,1⟩,
  ⟨34359739431,7758650599,0,1⟩,
  ⟨34359803911,7758650599,0,(-1)⟩,
  ⟨34360786949,7758650599,0,2⟩,
  ⟨34360786951,7758650599,0,1⟩,
  ⟨34360787975,7758650599,0,1⟩,
  ⟨34393292805,7758650599,0,2⟩,
  ⟨34393292807,7758650599,0,3⟩,
  ⟨34393292839,7758650599,0,2⟩,
  ⟨34393292841,7758650599,0,1⟩,
  ⟨34393293831,7758650599,0,1⟩,
  ⟨34393293833,7758650599,0,1⟩,
  ⟨34393293865,7758650599,0,1⟩,
  ⟨34393358345,7758650599,0,(-1)⟩,
  ⟨34394341383,7758650599,0,2⟩,
  ⟨34394341385,7758650599,0,1⟩,
  ⟨34394342409,7758650599,0,1⟩,
  ⟨36507222023,7758650599,0,2⟩,
  ⟨36507222025,7758650599,0,1⟩,
  ⟨36507223049,7758650599,0,1⟩,
  ⟨36028797018963971,7758650599,0,1⟩,
  ⟨36028797018963973,7758650599,0,2⟩,
  ⟨36028797018964005,7758650599,0,1⟩,
  ⟨36028797018964007,7758650599,0,1⟩,
  ⟨36028797018964997,7758650599,0,1⟩,
  ⟨36028797018964999,7758650599,0,1⟩,
  ⟨36028797018965031,7758650599,0,1⟩,
  ⟨36028797019029511,7758650599,0,(-1)⟩,
  ⟨36028797020012549,7758650599,0,1⟩,
  ⟨36028797020012551,7758650599,0,1⟩,
  ⟨36028797020013575,7758650599,0,1⟩,
  ⟨36028797052518405,7758650599,0,1⟩,
  ⟨36028797052518407,7758650599,0,2⟩,
  ⟨36028797052518439,7758650599,0,1⟩,
  ⟨36028797052518441,7758650599,0,1⟩,
  ⟨36028797052519431,7758650599,0,1⟩,
  ⟨36028797052519433,7758650599,0,1⟩,
  ⟨36028797052519465,7758650599,0,1⟩,
  ⟨36028797052583945,7758650599,0,(-1)⟩,
  ⟨36028797053566983,7758650599,0,1⟩,
  ⟨36028797053566985,7758650599,0,1⟩,
  ⟨36028797053568009,7758650599,0,1⟩,
  ⟨36028799166447623,7758650599,0,1⟩,
  ⟨36028799166447625,7758650599,0,1⟩,
  ⟨36028799166448649,7758650599,0,1⟩,
  ⟨36028831378702341,7758650599,0,1⟩,
  ⟨36028831378702343,7758650599,0,1⟩,
  ⟨36028831378702375,7758650599,0,1⟩,
  ⟨36028831379750919,7758650599,0,1⟩,
  ⟨36028831412256775,7758650599,0,1⟩,
  ⟨36028831412256777,7758650599,0,1⟩,
  ⟨36028831412256809,7758650599,0,1⟩,
  ⟨36028831413305353,7758650599,0,1⟩,
  ⟨36028833526185993,7758650599,0,1⟩,
  ⟨1152921504606846979,7758650599,0,1⟩,
  ⟨1152921504606846981,7758650599,0,2⟩,
  ⟨1152921504606847013,7758650599,0,1⟩,
  ⟨1152921504606847015,7758650599,0,1⟩,
  ⟨1152921504606848005,7758650599,0,1⟩,
  ⟨1152921504606848007,7758650599,0,1⟩,
  ⟨1152921504606848039,7758650599,0,1⟩,
  ⟨1152921504606912519,7758650599,0,(-1)⟩,
  ⟨1152921504607895557,7758650599,0,1⟩,
  ⟨1152921504607895559,7758650599,0,1⟩,
  ⟨1152921504607896583,7758650599,0,1⟩,
  ⟨1152921504640401413,7758650599,0,1⟩,
  ⟨1152921504640401415,7758650599,0,2⟩,
  ⟨1152921504640401447,7758650599,0,1⟩,
  ⟨1152921504640401449,7758650599,0,1⟩,
  ⟨1152921504640402439,7758650599,0,1⟩,
  ⟨1152921504640402441,7758650599,0,1⟩,
  ⟨1152921504640402473,7758650599,0,1⟩,
  ⟨1152921504640466953,7758650599,0,(-1)⟩,
  ⟨1152921504641449991,7758650599,0,1⟩,
  ⟨1152921504641449993,7758650599,0,1⟩,
  ⟨1152921504641451017,7758650599,0,1⟩,
  ⟨1152921506754330631,7758650599,0,1⟩,
  ⟨1152921506754330633,7758650599,0,1⟩,
  ⟨1152921506754331657,7758650599,0,1⟩,
  ⟨1152921538966585349,7758650599,0,2⟩,
  ⟨1152921538966585351,7758650599,0,3⟩,
  ⟨1152921538966585383,7758650599,0,2⟩,
  ⟨1152921538966585385,7758650599,0,1⟩,
  ⟨1152921538966586375,7758650599,0,1⟩,
  ⟨1152921538966586377,7758650599,0,1⟩,
  ⟨1152921538966586409,7758650599,0,1⟩,
  ⟨1152921538966650889,7758650599,0,(-1)⟩,
  ⟨1152921538967633927,7758650599,0,2⟩,
  ⟨1152921538967633929,7758650599,0,1⟩,
  ⟨1152921538967634953,7758650599,0,1⟩,
  ⟨1152921539000139783,7758650599,0,2⟩,
  ⟨1152921539000139785,7758650599,0,3⟩,
  ⟨1152921539000139817,7758650599,0,2⟩,
  ⟨1152921539000139819,7758650599,0,1⟩,
  ⟨1152921539000140809,7758650599,0,1⟩,
  ⟨1152921539000140811,7758650599,0,1⟩,
  ⟨1152921539000140843,7758650599,0,1⟩,
  ⟨1152921539000205323,7758650599,0,(-1)⟩,
  ⟨1152921539001188361,7758650599,0,2⟩,
  ⟨1152921539001188363,7758650599,0,1⟩,
  ⟨1152921539001189387,7758650599,0,1⟩,
  ⟨1152921541114069001,7758650599,0,2⟩,
  ⟨1152921541114069003,7758650599,0,1⟩,
  ⟨1152921541114070027,7758650599,0,1⟩,
  ⟨1188950301625810949,7758650599,0,1⟩,
  ⟨1188950301625810951,7758650599,0,2⟩,
  ⟨1188950301625810983,7758650599,0,1⟩,
  ⟨1188950301625810985,7758650599,0,1⟩,
  ⟨1188950301625811975,7758650599,0,1⟩,
  ⟨1188950301625811977,7758650599,0,1⟩,
  ⟨1188950301625812009,7758650599,0,1⟩,
  ⟨1188950301625876489,7758650599,0,(-1)⟩,
  ⟨1188950301626859527,7758650599,0,1⟩,
  ⟨1188950301626859529,7758650599,0,1⟩,
  ⟨1188950301626860553,7758650599,0,1⟩,
  ⟨1188950301659365383,7758650599,0,1⟩,
  ⟨1188950301659365385,7758650599,0,2⟩,
  ⟨1188950301659365417,7758650599,0,1⟩,
  ⟨1188950301659365419,7758650599,0,1⟩,
  ⟨1188950301659366409,7758650599,0,1⟩,
  ⟨1188950301659366411,7758650599,0,1⟩,
  ⟨1188950301659366443,7758650599,0,1⟩,
  ⟨1188950301659430923,7758650599,0,(-1)⟩,
  ⟨1188950301660413961,7758650599,0,1⟩,
  ⟨1188950301660413963,7758650599,0,1⟩,
  ⟨1188950301660414987,7758650599,0,1⟩,
  ⟨1188950303773294601,7758650599,0,1⟩,
  ⟨1188950303773294603,7758650599,0,1⟩,
  ⟨1188950303773295627,7758650599,0,1⟩,
  ⟨1188950335985549319,7758650599,0,1⟩,
  ⟨1188950335985549321,7758650599,0,1⟩,
  ⟨1188950335985549353,7758650599,0,1⟩,
  ⟨1188950335986597897,7758650599,0,1⟩,
  ⟨1188950336019103753,7758650599,0,1⟩,
  ⟨1188950336019103755,7758650599,0,1⟩,
  ⟨1188950336019103787,7758650599,0,1⟩,
  ⟨1188950336020152331,7758650599,0,1⟩,
  ⟨1188950338133032971,7758650599,0,1⟩,
  ⟨73786976294838206469,7758650599,0,1⟩,
  ⟨73786976294838206471,7758650599,0,2⟩,
  ⟨73786976294838206503,7758650599,0,1⟩,
  ⟨73786976294838206505,7758650599,0,1⟩,
  ⟨73786976294838207495,7758650599,0,1⟩,
  ⟨73786976294838207497,7758650599,0,1⟩,
  ⟨73786976294838207529,7758650599,0,1⟩,
  ⟨73786976294838272009,7758650599,0,(-1)⟩,
  ⟨73786976294839255047,7758650599,0,1⟩,
  ⟨73786976294839255049,7758650599,0,1⟩,
  ⟨73786976294839256073,7758650599,0,1⟩,
  ⟨73786976294871760903,7758650599,0,1⟩,
  ⟨73786976294871760905,7758650599,0,2⟩,
  ⟨73786976294871760937,7758650599,0,1⟩,
  ⟨73786976294871760939,7758650599,0,1⟩,
  ⟨73786976294871761929,7758650599,0,1⟩,
  ⟨73786976294871761931,7758650599,0,1⟩,
  ⟨73786976294871761963,7758650599,0,1⟩,
  ⟨73786976294871826443,7758650599,0,(-1)⟩,
  ⟨73786976294872809481,7758650599,0,1⟩,
  ⟨73786976294872809483,7758650599,0,1⟩,
  ⟨73786976294872810507,7758650599,0,1⟩,
  ⟨73786976296985690121,7758650599,0,1⟩,
  ⟨73786976296985690123,7758650599,0,1⟩,
  ⟨73786976296985691147,7758650599,0,1⟩,
  ⟨73786976329197944839,7758650599,0,1⟩,
  ⟨73786976329197944841,7758650599,0,1⟩,
  ⟨73786976329197944873,7758650599,0,1⟩,
  ⟨73786976329198993417,7758650599,0,1⟩,
  ⟨73786976329231499273,7758650599,0,1⟩,
  ⟨73786976329231499275,7758650599,0,1⟩,
  ⟨73786976329231499307,7758650599,0,1⟩,
  ⟨73786976329232547851,7758650599,0,1⟩,
  ⟨73786976331345428491,7758650599,0,1⟩,
  ⟨37778931862957161709571,7758650599,0,1⟩,
  ⟨37778931862957161709573,7758650599,0,2⟩,
  ⟨37778931862957161709605,7758650599,0,1⟩,
  ⟨37778931862957161709607,7758650599,0,1⟩,
  ⟨37778931862957161710597,7758650599,0,1⟩,
  ⟨37778931862957161710599,7758650599,0,1⟩,
  ⟨37778931862957161710631,7758650599,0,1⟩,
  ⟨37778931862957161775111,7758650599,0,(-1)⟩,
  ⟨37778931862957162758149,7758650599,0,1⟩,
  ⟨37778931862957162758151,7758650599,0,1⟩,
  ⟨37778931862957162759175,7758650599,0,1⟩,
  ⟨37778931862957195264005,7758650599,0,1⟩,
  ⟨37778931862957195264007,7758650599,0,2⟩,
  ⟨37778931862957195264039,7758650599,0,1⟩,
  ⟨37778931862957195264041,7758650599,0,1⟩,
  ⟨37778931862957195265031,7758650599,0,1⟩,
  ⟨37778931862957195265033,7758650599,0,1⟩,
  ⟨37778931862957195265065,7758650599,0,1⟩,
  ⟨37778931862957195329545,7758650599,0,(-1)⟩,
  ⟨37778931862957196312583,7758650599,0,1⟩,
  ⟨37778931862957196312585,7758650599,0,1⟩,
  ⟨37778931862957196313609,7758650599,0,1⟩,
  ⟨37778931862959309193223,7758650599,0,1⟩,
  ⟨37778931862959309193225,7758650599,0,1⟩,
  ⟨37778931862959309194249,7758650599,0,1⟩,
  ⟨37778931862991521447941,7758650599,0,2⟩,
  ⟨37778931862991521447943,7758650599,0,3⟩,
  ⟨37778931862991521447975,7758650599,0,2⟩,
  ⟨37778931862991521447977,7758650599,0,1⟩,
  ⟨37778931862991521448967,7758650599,0,1⟩,
  ⟨37778931862991521448969,7758650599,0,1⟩,
  ⟨37778931862991521449001,7758650599,0,1⟩,
  ⟨37778931862991521513481,7758650599,0,(-1)⟩,
  ⟨37778931862991522496519,7758650599,0,2⟩,
  ⟨37778931862991522496521,7758650599,0,1⟩,
  ⟨37778931862991522497545,7758650599,0,1⟩,
  ⟨37778931862991555002375,7758650599,0,2⟩,
  ⟨37778931862991555002377,7758650599,0,3⟩,
  ⟨37778931862991555002409,7758650599,0,2⟩,
  ⟨37778931862991555002411,7758650599,0,1⟩,
  ⟨37778931862991555003401,7758650599,0,1⟩,
  ⟨37778931862991555003403,7758650599,0,1⟩,
  ⟨37778931862991555003435,7758650599,0,1⟩,
  ⟨37778931862991555067915,7758650599,0,(-1)⟩,
  ⟨37778931862991556050953,7758650599,0,2⟩,
  ⟨37778931862991556050955,7758650599,0,1⟩,
  ⟨37778931862991556051979,7758650599,0,1⟩,
  ⟨37778931862993668931593,7758650599,0,2⟩,
  ⟨37778931862993668931595,7758650599,0,1⟩,
  ⟨37778931862993668932619,7758650599,0,1⟩,
  ⟨37778967891754180673541,7758650599,0,1⟩,
  ⟨37778967891754180673543,7758650599,0,2⟩,
  ⟨37778967891754180673575,7758650599,0,1⟩,
  ⟨37778967891754180673577,7758650599,0,1⟩,
  ⟨37778967891754180674567,7758650599,0,1⟩,
  ⟨37778967891754180674569,7758650599,0,1⟩,
  ⟨37778967891754180674601,7758650599,0,1⟩,
  ⟨37778967891754180739081,7758650599,0,(-1)⟩,
  ⟨37778967891754181722119,7758650599,0,1⟩,
  ⟨37778967891754181722121,7758650599,0,1⟩,
  ⟨37778967891754181723145,7758650599,0,1⟩,
  ⟨37778967891754214227975,7758650599,0,1⟩,
  ⟨37778967891754214227977,7758650599,0,2⟩,
  ⟨37778967891754214228009,7758650599,0,1⟩,
  ⟨37778967891754214228011,7758650599,0,1⟩,
  ⟨37778967891754214229001,7758650599,0,1⟩,
  ⟨37778967891754214229003,7758650599,0,1⟩,
  ⟨37778967891754214229035,7758650599,0,1⟩,
  ⟨37778967891754214293515,7758650599,0,(-1)⟩,
  ⟨37778967891754215276553,7758650599,0,1⟩,
  ⟨37778967891754215276555,7758650599,0,1⟩,
  ⟨37778967891754215277579,7758650599,0,1⟩,
  ⟨37778967891756328157193,7758650599,0,1⟩,
  ⟨37778967891756328157195,7758650599,0,1⟩,
  ⟨37778967891756328158219,7758650599,0,1⟩,
  ⟨37778967891788540411911,7758650599,0,1⟩,
  ⟨37778967891788540411913,7758650599,0,1⟩,
  ⟨37778967891788540411945,7758650599,0,1⟩,
  ⟨37778967891788541460489,7758650599,0,1⟩,
  ⟨37778967891788573966345,7758650599,0,1⟩,
  ⟨37778967891788573966347,7758650599,0,1⟩,
  ⟨37778967891788573966379,7758650599,0,1⟩,
  ⟨37778967891788575014923,7758650599,0,1⟩,
  ⟨37778967891790687895563,7758650599,0,1⟩,
  ⟨32773,7758650600,0,1⟩,
  ⟨33587207,7758650600,0,1⟩,
  ⟨34359771143,7758650600,0,1⟩,
  ⟨34393325577,7758650600,0,1⟩,
  ⟨36028797018996743,7758650600,0,1⟩,
  ⟨36028797052551177,7758650600,0,1⟩,
  ⟨1152921504606879751,7758650600,0,1⟩,
  ⟨1152921504640434185,7758650600,0,1⟩,
  ⟨1152921538966618121,7758650600,0,1⟩,
  ⟨1152921539000172555,7758650600,0,1⟩,
  ⟨1188950301625843721,7758650600,0,1⟩,
  ⟨1188950301659398155,7758650600,0,1⟩,
  ⟨73786976294838239241,7758650600,0,1⟩,
  ⟨73786976294871793675,7758650600,0,1⟩,
  ⟨37778931862957161742343,7758650600,0,1⟩,
  ⟨37778931862957195296777,7758650600,0,1⟩,
  ⟨37778931862991521480713,7758650600,0,1⟩,
  ⟨37778931862991555035147,7758650600,0,1⟩,
  ⟨37778967891754180706313,7758650600,0,1⟩,
  ⟨37778967891754214260747,7758650600,0,1⟩,
  ⟨36893488147419136008,7792205030,0,1⟩,
  ⟨36893488147452690442,7792205030,0,1⟩,
  ⟨36893488147419103236,7792205031,0,1⟩,
  ⟨36893488147419103238,7792205031,0,2⟩,
  ⟨36893488147419103270,7792205031,0,1⟩,
  ⟨36893488147419103272,7792205031,0,1⟩,
  ⟨36893488147419104262,7792205031,0,1⟩,
  ⟨36893488147419104264,7792205031,0,1⟩,
  ⟨36893488147419104296,7792205031,0,1⟩,
  ⟨36893488147419168776,7792205031,0,(-1)⟩,
  ⟨36893488147420151814,7792205031,0,1⟩,
  ⟨36893488147420151816,7792205031,0,1⟩,
  ⟨36893488147420152840,7792205031,0,1⟩,
  ⟨36893488147452657670,7792205031,0,1⟩,
  ⟨36893488147452657672,7792205031,0,2⟩,
  ⟨36893488147452657704,7792205031,0,1⟩,
  ⟨36893488147452657706,7792205031,0,1⟩,
  ⟨36893488147452658696,7792205031,0,1⟩,
  ⟨36893488147452658698,7792205031,0,1⟩,
  ⟨36893488147452658730,7792205031,0,1⟩,
  ⟨36893488147452723210,7792205031,0,(-1)⟩,
  ⟨36893488147453706248,7792205031,0,1⟩,
  ⟨36893488147453706250,7792205031,0,1⟩,
  ⟨36893488147453707274,7792205031,0,1⟩,
  ⟨36893488149566586888,7792205031,0,1⟩,
  ⟨36893488149566586890,7792205031,0,1⟩,
  ⟨36893488149566587914,7792205031,0,1⟩,
  ⟨36893488181778841606,7792205031,0,1⟩,
  ⟨36893488181778841608,7792205031,0,1⟩,
  ⟨36893488181778841640,7792205031,0,1⟩,
  ⟨36893488181779890184,7792205031,0,1⟩,
  ⟨36893488181812396040,7792205031,0,1⟩,
  ⟨36893488181812396042,7792205031,0,1⟩,
  ⟨36893488181812396074,7792205031,0,1⟩,
  ⟨36893488181813444618,7792205031,0,1⟩,
  ⟨36893488183926325258,7792205031,0,1⟩,
  ⟨36893488147419136008,7792205032,0,1⟩,
  ⟨36893488147452690442,7792205032,0,1⟩],[0, 23, 0, 0, 0, 22, 0],false⟩
def pathASecondSlackPureMemoNode36 : PureFullMemoNode := ⟨[0, 1, 2, 3, 5, 6, 8, 9],[0, 1, 3, 4, 5, 6, 8, 9],[⟨34359771145,8867028231,0,(-1)⟩,
  ⟨34393325579,8867028231,0,(-1)⟩,
  ⟨34359738375,8867028232,0,(-1)⟩,
  ⟨34359738409,8867028232,0,(-1)⟩,
  ⟨34360786953,8867028232,0,(-1)⟩,
  ⟨34393292809,8867028232,0,(-1)⟩,
  ⟨34393292843,8867028232,0,(-1)⟩,
  ⟨34394341387,8867028232,0,(-1)⟩,
  ⟨36507222027,8867028232,0,(-1)⟩,
  ⟨35433512970,8867028263,0,1⟩,
  ⟨35433480202,8867028264,0,(-1)⟩,
  ⟨1073741830,8867029224,0,(-1)⟩,
  ⟨1073741832,8867029224,0,(-1)⟩,
  ⟨1073742856,8867029224,0,(-1)⟩,
  ⟨1073742858,8867029224,0,(-1)⟩,
  ⟨35433480200,8867029224,0,(-2)⟩,
  ⟨35433480202,8867029224,0,(-1)⟩,
  ⟨35433481226,8867029224,0,(-1)⟩,
  ⟨36028798092705800,8867029224,0,(-1)⟩,
  ⟨36028798092706826,8867029224,0,(-1)⟩,
  ⟨36028832452444170,8867029224,0,(-1)⟩,
  ⟨1073774600,8867029225,0,(-1)⟩,
  ⟨1073774602,8867029225,0,(-1)⟩,
  ⟨35433512970,8867029225,0,(-1)⟩,
  ⟨36028798092738570,8867029225,0,(-1)⟩,
  ⟨32773,8867029255,0,(-1)⟩,
  ⟨32775,8867029255,0,(-3)⟩,
  ⟨32777,8867029255,0,(-1)⟩,
  ⟨33587207,8867029255,0,(-1)⟩,
  ⟨33587209,8867029255,0,(-2)⟩,
  ⟨34359771143,8867029255,0,(-1)⟩,
  ⟨34359771145,8867029255,0,(-2)⟩,
  ⟨34393325577,8867029255,0,(-1)⟩,
  ⟨34393325579,8867029255,0,(-1)⟩,
  ⟨36028797018996743,8867029255,0,(-1)⟩,
  ⟨36028797018996745,8867029255,0,(-2)⟩,
  ⟨36028797052551177,8867029255,0,(-1)⟩,
  ⟨36028797052551179,8867029255,0,(-1)⟩,
  ⟨1,8867029256,0,(-1)⟩,
  ⟨3,8867029256,0,(-6)⟩,
  ⟨5,8867029256,0,(-8)⟩,
  ⟨7,8867029256,0,(-2)⟩,
  ⟨35,8867029256,0,(-1)⟩,
  ⟨37,8867029256,0,(-5)⟩,
  ⟨39,8867029256,0,(-5)⟩,
  ⟨41,8867029256,0,(-1)⟩,
  ⟨1027,8867029256,0,(-1)⟩,
  ⟨1029,8867029256,0,(-5)⟩,
  ⟨1031,8867029256,0,(-5)⟩,
  ⟨1033,8867029256,0,(-1)⟩,
  ⟨1061,8867029256,0,(-1)⟩,
  ⟨1063,8867029256,0,(-4)⟩,
  ⟨1065,8867029256,0,(-2)⟩,
  ⟨65541,8867029256,0,1⟩,
  ⟨65543,8867029256,0,4⟩,
  ⟨65545,8867029256,0,2⟩,
  ⟨1048579,8867029256,0,(-1)⟩,
  ⟨1048581,8867029256,0,(-5)⟩,
  ⟨1048583,8867029256,0,(-5)⟩,
  ⟨1048585,8867029256,0,(-1)⟩,
  ⟨1049605,8867029256,0,(-1)⟩,
  ⟨1049607,8867029256,0,(-4)⟩,
  ⟨1049609,8867029256,0,(-2)⟩,
  ⟨33554435,8867029256,0,(-1)⟩,
  ⟨33554437,8867029256,0,(-5)⟩,
  ⟨33554439,8867029256,0,(-5)⟩,
  ⟨33554469,8867029256,0,(-1)⟩,
  ⟨33554471,8867029256,0,(-4)⟩,
  ⟨33554473,8867029256,0,(-3)⟩,
  ⟨33555461,8867029256,0,(-1)⟩,
  ⟨33555463,8867029256,0,(-4)⟩,
  ⟨33555465,8867029256,0,(-3)⟩,
  ⟨33555495,8867029256,0,(-1)⟩,
  ⟨33555497,8867029256,0,(-3)⟩,
  ⟨33555499,8867029256,0,(-1)⟩,
  ⟨33619975,8867029256,0,1⟩,
  ⟨33619977,8867029256,0,3⟩,
  ⟨33619979,8867029256,0,1⟩,
  ⟨34603013,8867029256,0,(-1)⟩,
  ⟨34603015,8867029256,0,(-4)⟩,
  ⟨34603017,8867029256,0,(-3)⟩,
  ⟨34604039,8867029256,0,(-1)⟩,
  ⟨34604041,8867029256,0,(-3)⟩,
  ⟨34604043,8867029256,0,(-1)⟩,
  ⟨2147483653,8867029256,0,(-1)⟩,
  ⟨2147483655,8867029256,0,(-4)⟩,
  ⟨2147483657,8867029256,0,(-3)⟩,
  ⟨2147484679,8867029256,0,(-1)⟩,
  ⟨2147484681,8867029256,0,(-3)⟩,
  ⟨2147484683,8867029256,0,(-1)⟩,
  ⟨34359738371,8867029256,0,(-2)⟩,
  ⟨34359738373,8867029256,0,(-10)⟩,
  ⟨34359738375,8867029256,0,(-9)⟩,
  ⟨34359738377,8867029256,0,(-1)⟩,
  ⟨34359738405,8867029256,0,(-2)⟩,
  ⟨34359738407,8867029256,0,(-8)⟩,
  ⟨34359738409,8867029256,0,(-4)⟩,
  ⟨34359739397,8867029256,0,(-1)⟩,
  ⟨34359739399,8867029256,0,(-4)⟩,
  ⟨34359739401,8867029256,0,(-2)⟩,
  ⟨34359739431,8867029256,0,(-1)⟩,
  ⟨34359739433,8867029256,0,(-3)⟩,
  ⟨34359803911,8867029256,0,1⟩,
  ⟨34359803913,8867029256,0,3⟩,
  ⟨34360786949,8867029256,0,(-2)⟩,
  ⟨34360786951,8867029256,0,(-8)⟩,
  ⟨34360786953,8867029256,0,(-4)⟩,
  ⟨34360787975,8867029256,0,(-1)⟩,
  ⟨34360787977,8867029256,0,(-3)⟩,
  ⟨34393292805,8867029256,0,(-2)⟩,
  ⟨34393292807,8867029256,0,(-8)⟩,
  ⟨34393292809,8867029256,0,(-5)⟩,
  ⟨34393292839,8867029256,0,(-2)⟩,
  ⟨34393292841,8867029256,0,(-6)⟩,
  ⟨34393292843,8867029256,0,(-2)⟩,
  ⟨34393293831,8867029256,0,(-1)⟩,
  ⟨34393293833,8867029256,0,(-3)⟩,
  ⟨34393293835,8867029256,0,(-1)⟩,
  ⟨34393293865,8867029256,0,(-1)⟩,
  ⟨34393293867,8867029256,0,(-2)⟩,
  ⟨34393358345,8867029256,0,1⟩,
  ⟨34393358347,8867029256,0,2⟩,
  ⟨34394341383,8867029256,0,(-2)⟩,
  ⟨34394341385,8867029256,0,(-6)⟩,
  ⟨34394341387,8867029256,0,(-2)⟩,
  ⟨34394342409,8867029256,0,(-1)⟩,
  ⟨34394342411,8867029256,0,(-2)⟩,
  ⟨36507222023,8867029256,0,(-2)⟩,
  ⟨36507222025,8867029256,0,(-6)⟩,
  ⟨36507222027,8867029256,0,(-2)⟩,
  ⟨36507223049,8867029256,0,(-1)⟩,
  ⟨36507223051,8867029256,0,(-2)⟩,
  ⟨36028797018963971,8867029256,0,(-1)⟩,
  ⟨36028797018963973,8867029256,0,(-5)⟩,
  ⟨36028797018963975,8867029256,0,(-4)⟩,
  ⟨36028797018964005,8867029256,0,(-1)⟩,
  ⟨36028797018964007,8867029256,0,(-4)⟩,
  ⟨36028797018964009,8867029256,0,(-2)⟩,
  ⟨36028797018964997,8867029256,0,(-1)⟩,
  ⟨36028797018964999,8867029256,0,(-4)⟩,
  ⟨36028797018965001,8867029256,0,(-2)⟩,
  ⟨36028797018965031,8867029256,0,(-1)⟩,
  ⟨36028797018965033,8867029256,0,(-3)⟩,
  ⟨36028797019029511,8867029256,0,1⟩,
  ⟨36028797019029513,8867029256,0,3⟩,
  ⟨36028797020012549,8867029256,0,(-1)⟩,
  ⟨36028797020012551,8867029256,0,(-4)⟩,
  ⟨36028797020012553,8867029256,0,(-2)⟩,
  ⟨36028797020013575,8867029256,0,(-1)⟩,
  ⟨36028797020013577,8867029256,0,(-3)⟩,
  ⟨36028797052518405,8867029256,0,(-1)⟩,
  ⟨36028797052518407,8867029256,0,(-4)⟩,
  ⟨36028797052518409,8867029256,0,(-2)⟩,
  ⟨36028797052518439,8867029256,0,(-1)⟩,
  ⟨36028797052518441,8867029256,0,(-3)⟩,
  ⟨36028797052518443,8867029256,0,(-1)⟩,
  ⟨36028797052519431,8867029256,0,(-1)⟩,
  ⟨36028797052519433,8867029256,0,(-3)⟩,
  ⟨36028797052519435,8867029256,0,(-1)⟩,
  ⟨36028797052519465,8867029256,0,(-1)⟩,
  ⟨36028797052519467,8867029256,0,(-2)⟩,
  ⟨36028797052583945,8867029256,0,1⟩,
  ⟨36028797052583947,8867029256,0,2⟩,
  ⟨36028797053566983,8867029256,0,(-1)⟩,
  ⟨36028797053566985,8867029256,0,(-3)⟩,
  ⟨36028797053566987,8867029256,0,(-1)⟩,
  ⟨36028797053568009,8867029256,0,(-1)⟩,
  ⟨36028797053568011,8867029256,0,(-2)⟩,
  ⟨36028799166447623,8867029256,0,(-1)⟩,
  ⟨36028799166447625,8867029256,0,(-3)⟩,
  ⟨36028799166447627,8867029256,0,(-1)⟩,
  ⟨36028799166448649,8867029256,0,(-1)⟩,
  ⟨36028799166448651,8867029256,0,(-2)⟩,
  ⟨36028831378702341,8867029256,0,(-1)⟩,
  ⟨36028831378702343,8867029256,0,(-4)⟩,
  ⟨36028831378702345,8867029256,0,(-2)⟩,
  ⟨36028831378702375,8867029256,0,(-1)⟩,
  ⟨36028831378702377,8867029256,0,(-3)⟩,
  ⟨36028831379750919,8867029256,0,(-1)⟩,
  ⟨36028831379750921,8867029256,0,(-3)⟩,
  ⟨36028831412256775,8867029256,0,(-1)⟩,
  ⟨36028831412256777,8867029256,0,(-3)⟩,
  ⟨36028831412256779,8867029256,0,(-1)⟩,
  ⟨36028831412256809,8867029256,0,(-1)⟩,
  ⟨36028831412256811,8867029256,0,(-2)⟩,
  ⟨36028831413305353,8867029256,0,(-1)⟩,
  ⟨36028831413305355,8867029256,0,(-2)⟩,
  ⟨36028833526185993,8867029256,0,(-1)⟩,
  ⟨36028833526185995,8867029256,0,(-2)⟩,
  ⟨32773,8867029257,0,(-1)⟩,
  ⟨32775,8867029257,0,(-3)⟩,
  ⟨32777,8867029257,0,(-1)⟩,
  ⟨33587207,8867029257,0,(-1)⟩,
  ⟨33587209,8867029257,0,(-2)⟩,
  ⟨34359771143,8867029257,0,(-1)⟩,
  ⟨34359771145,8867029257,0,(-2)⟩,
  ⟨34393325577,8867029257,0,(-1)⟩,
  ⟨34393325579,8867029257,0,(-1)⟩,
  ⟨36028797018996743,8867029257,0,(-1)⟩,
  ⟨36028797018996745,8867029257,0,(-2)⟩,
  ⟨36028797052551177,8867029257,0,(-1)⟩,
  ⟨36028797052551179,8867029257,0,(-1)⟩,
  ⟨1073774600,8867029287,0,(-1)⟩,
  ⟨1073774602,8867029287,0,(-1)⟩,
  ⟨35433512970,8867029287,0,(-1)⟩,
  ⟨36028798092738570,8867029287,0,(-1)⟩,
  ⟨1073741830,8867029288,0,(-1)⟩,
  ⟨1073741832,8867029288,0,(-1)⟩,
  ⟨1073742856,8867029288,0,(-1)⟩,
  ⟨1073742858,8867029288,0,(-1)⟩,
  ⟨35433480200,8867029288,0,(-2)⟩,
  ⟨35433480202,8867029288,0,(-1)⟩,
  ⟨35433481226,8867029288,0,(-1)⟩,
  ⟨36028798092705800,8867029288,0,(-1)⟩,
  ⟨36028798092706826,8867029288,0,(-1)⟩,
  ⟨36028832452444170,8867029288,0,(-1)⟩,
  ⟨35433480202,8867030248,0,(-1)⟩,
  ⟨35433512970,8867030249,0,1⟩,
  ⟨34359738375,8867030280,0,(-1)⟩,
  ⟨34359738409,8867030280,0,(-1)⟩,
  ⟨34360786953,8867030280,0,(-1)⟩,
  ⟨34393292809,8867030280,0,(-1)⟩,
  ⟨34393292843,8867030280,0,(-1)⟩,
  ⟨34394341387,8867030280,0,(-1)⟩,
  ⟨36507222027,8867030280,0,(-1)⟩,
  ⟨34359771145,8867030281,0,(-1)⟩,
  ⟨34393325579,8867030281,0,(-1)⟩],[0, 0, 32, 30, 0, 0, 0, 0],false⟩
def pathASecondSlackPureMemoNode37 : PureFullMemoNode := ⟨[0, 1, 2, 3, 5, 6, 8, 9],[0, 1, 3, 4, 5, 6, 8, 11],[⟨36893488148492845064,8900583656,(-1),0⟩,
  ⟨36893488148492846090,8900583656,(-1),0⟩,
  ⟨36893488182852583434,8900583656,(-1),0⟩,
  ⟨36893488148492877834,8900583657,(-1),0⟩,
  ⟨36893488147419136007,8900583687,(-1),0⟩,
  ⟨36893488147419136009,8900583687,(-2),0⟩,
  ⟨36893488147452690441,8900583687,(-1),0⟩,
  ⟨36893488147452690443,8900583687,(-1),0⟩,
  ⟨36893488147419103235,8900583688,(-1),0⟩,
  ⟨36893488147419103237,8900583688,(-5),0⟩,
  ⟨36893488147419103239,8900583688,(-4),0⟩,
  ⟨36893488147419103269,8900583688,(-1),0⟩,
  ⟨36893488147419103271,8900583688,(-4),0⟩,
  ⟨36893488147419103273,8900583688,(-2),0⟩,
  ⟨36893488147419104261,8900583688,(-1),0⟩,
  ⟨36893488147419104263,8900583688,(-4),0⟩,
  ⟨36893488147419104265,8900583688,(-2),0⟩,
  ⟨36893488147419104295,8900583688,(-1),0⟩,
  ⟨36893488147419104297,8900583688,(-3),0⟩,
  ⟨36893488147419168775,8900583688,1,0⟩,
  ⟨36893488147419168777,8900583688,3,0⟩,
  ⟨36893488147420151813,8900583688,(-1),0⟩,
  ⟨36893488147420151815,8900583688,(-4),0⟩,
  ⟨36893488147420151817,8900583688,(-2),0⟩,
  ⟨36893488147420152839,8900583688,(-1),0⟩,
  ⟨36893488147420152841,8900583688,(-3),0⟩,
  ⟨36893488147452657669,8900583688,(-1),0⟩,
  ⟨36893488147452657671,8900583688,(-4),0⟩,
  ⟨36893488147452657673,8900583688,(-2),0⟩,
  ⟨36893488147452657703,8900583688,(-1),0⟩,
  ⟨36893488147452657705,8900583688,(-3),0⟩,
  ⟨36893488147452657707,8900583688,(-1),0⟩,
  ⟨36893488147452658695,8900583688,(-1),0⟩,
  ⟨36893488147452658697,8900583688,(-3),0⟩,
  ⟨36893488147452658699,8900583688,(-1),0⟩,
  ⟨36893488147452658729,8900583688,(-1),0⟩,
  ⟨36893488147452658731,8900583688,(-2),0⟩,
  ⟨36893488147452723209,8900583688,1,0⟩,
  ⟨36893488147452723211,8900583688,2,0⟩,
  ⟨36893488147453706247,8900583688,(-1),0⟩,
  ⟨36893488147453706249,8900583688,(-3),0⟩,
  ⟨36893488147453706251,8900583688,(-1),0⟩,
  ⟨36893488147453707273,8900583688,(-1),0⟩,
  ⟨36893488147453707275,8900583688,(-2),0⟩,
  ⟨36893488149566586887,8900583688,(-1),0⟩,
  ⟨36893488149566586889,8900583688,(-3),0⟩,
  ⟨36893488149566586891,8900583688,(-1),0⟩,
  ⟨36893488149566587913,8900583688,(-1),0⟩,
  ⟨36893488149566587915,8900583688,(-2),0⟩,
  ⟨36893488181778841605,8900583688,(-1),0⟩,
  ⟨36893488181778841607,8900583688,(-4),0⟩,
  ⟨36893488181778841609,8900583688,(-2),0⟩,
  ⟨36893488181778841639,8900583688,(-1),0⟩,
  ⟨36893488181778841641,8900583688,(-3),0⟩,
  ⟨36893488181779890183,8900583688,(-1),0⟩,
  ⟨36893488181779890185,8900583688,(-3),0⟩,
  ⟨36893488181812396039,8900583688,(-1),0⟩,
  ⟨36893488181812396041,8900583688,(-3),0⟩,
  ⟨36893488181812396043,8900583688,(-1),0⟩,
  ⟨36893488181812396073,8900583688,(-1),0⟩,
  ⟨36893488181812396075,8900583688,(-2),0⟩,
  ⟨36893488181813444617,8900583688,(-1),0⟩,
  ⟨36893488181813444619,8900583688,(-2),0⟩,
  ⟨36893488183926325257,8900583688,(-1),0⟩,
  ⟨36893488183926325259,8900583688,(-2),0⟩,
  ⟨36893488147419136007,8900583689,(-1),0⟩,
  ⟨36893488147419136009,8900583689,(-2),0⟩,
  ⟨36893488147452690441,8900583689,(-1),0⟩,
  ⟨36893488147452690443,8900583689,(-1),0⟩,
  ⟨36893488148492877834,8900583719,(-1),0⟩,
  ⟨36893488148492845064,8900583720,(-1),0⟩,
  ⟨36893488148492846090,8900583720,(-1),0⟩,
  ⟨36893488182852583434,8900583720,(-1),0⟩],[28, 0, 27, 0, 0, 0, 0, 0],false⟩
def pathASecondSlackPureMemoNode38 : PureFullMemoNode := ⟨[0, 1, 3, 5, 6, 8, 9, 11],[0, 1, 2, 3, 5, 6, 8, 9],[⟨36893488181778874378,8833473799,0,(-1)⟩,
  ⟨36893488181812428812,8833473799,0,(-1)⟩,
  ⟨36893488181778841608,8833473800,0,(-1)⟩,
  ⟨36893488181778841642,8833473800,0,(-1)⟩,
  ⟨36893488181779890186,8833473800,0,(-1)⟩,
  ⟨36893488181812396042,8833473800,0,(-1)⟩,
  ⟨36893488181812396076,8833473800,0,(-1)⟩,
  ⟨36893488181813444620,8833473800,0,(-1)⟩,
  ⟨36893488183926325260,8833473800,0,(-1)⟩,
  ⟨36893488182852616203,8833473831,0,1⟩,
  ⟨36893488182852583435,8833473832,0,(-1)⟩,
  ⟨36893488148492845065,8833474792,0,(-1)⟩,
  ⟨36893488148492846091,8833474792,0,(-1)⟩,
  ⟨36893488182852583435,8833474792,0,(-1)⟩,
  ⟨36893488148492877835,8833474793,0,(-1)⟩,
  ⟨36893488147419136008,8833474823,0,(-1)⟩,
  ⟨36893488147419136010,8833474823,0,(-1)⟩,
  ⟨36893488147452690442,8833474823,0,(-1)⟩,
  ⟨36893488147419103236,8833474824,0,(-1)⟩,
  ⟨36893488147419103238,8833474824,0,(-4)⟩,
  ⟨36893488147419103240,8833474824,0,(-2)⟩,
  ⟨36893488147419103270,8833474824,0,(-1)⟩,
  ⟨36893488147419103272,8833474824,0,(-3)⟩,
  ⟨36893488147419103274,8833474824,0,(-1)⟩,
  ⟨36893488147419104262,8833474824,0,(-1)⟩,
  ⟨36893488147419104264,8833474824,0,(-3)⟩,
  ⟨36893488147419104266,8833474824,0,(-1)⟩,
  ⟨36893488147419104296,8833474824,0,(-1)⟩,
  ⟨36893488147419104298,8833474824,0,(-2)⟩,
  ⟨36893488147419168776,8833474824,0,1⟩,
  ⟨36893488147419168778,8833474824,0,2⟩,
  ⟨36893488147420151814,8833474824,0,(-1)⟩,
  ⟨36893488147420151816,8833474824,0,(-3)⟩,
  ⟨36893488147420151818,8833474824,0,(-1)⟩,
  ⟨36893488147420152840,8833474824,0,(-1)⟩,
  ⟨36893488147420152842,8833474824,0,(-2)⟩,
  ⟨36893488147452657670,8833474824,0,(-1)⟩,
  ⟨36893488147452657672,8833474824,0,(-3)⟩,
  ⟨36893488147452657704,8833474824,0,(-1)⟩,
  ⟨36893488147452657706,8833474824,0,(-2)⟩,
  ⟨36893488147452658696,8833474824,0,(-1)⟩,
  ⟨36893488147452658698,8833474824,0,(-2)⟩,
  ⟨36893488147452658730,8833474824,0,(-1)⟩,
  ⟨36893488147452658732,8833474824,0,(-1)⟩,
  ⟨36893488147452723210,8833474824,0,1⟩,
  ⟨36893488147452723212,8833474824,0,1⟩,
  ⟨36893488147453706248,8833474824,0,(-1)⟩,
  ⟨36893488147453706250,8833474824,0,(-2)⟩,
  ⟨36893488147453707274,8833474824,0,(-1)⟩,
  ⟨36893488147453707276,8833474824,0,(-1)⟩,
  ⟨36893488149566586888,8833474824,0,(-1)⟩,
  ⟨36893488149566586890,8833474824,0,(-2)⟩,
  ⟨36893488149566587914,8833474824,0,(-1)⟩,
  ⟨36893488149566587916,8833474824,0,(-1)⟩,
  ⟨36893488181778841606,8833474824,0,(-1)⟩,
  ⟨36893488181778841608,8833474824,0,(-3)⟩,
  ⟨36893488181778841610,8833474824,0,(-1)⟩,
  ⟨36893488181778841640,8833474824,0,(-1)⟩,
  ⟨36893488181778841642,8833474824,0,(-2)⟩,
  ⟨36893488181779890184,8833474824,0,(-1)⟩,
  ⟨36893488181779890186,8833474824,0,(-2)⟩,
  ⟨36893488181812396040,8833474824,0,(-1)⟩,
  ⟨36893488181812396042,8833474824,0,(-2)⟩,
  ⟨36893488181812396074,8833474824,0,(-1)⟩,
  ⟨36893488181812396076,8833474824,0,(-1)⟩,
  ⟨36893488181813444618,8833474824,0,(-1)⟩,
  ⟨36893488181813444620,8833474824,0,(-1)⟩,
  ⟨36893488183926325258,8833474824,0,(-1)⟩,
  ⟨36893488183926325260,8833474824,0,(-1)⟩,
  ⟨36893488147419136008,8833474825,0,(-1)⟩,
  ⟨36893488147419136010,8833474825,0,(-1)⟩,
  ⟨36893488147452690442,8833474825,0,(-1)⟩,
  ⟨36893488148492877835,8833474855,0,(-1)⟩,
  ⟨36893488148492845065,8833474856,0,(-1)⟩,
  ⟨36893488148492846091,8833474856,0,(-1)⟩,
  ⟨36893488182852583435,8833474856,0,(-1)⟩,
  ⟨34359771145,8867028231,0,(-1)⟩,
  ⟨34393325579,8867028231,0,(-1)⟩,
  ⟨34359738375,8867028232,0,(-1)⟩,
  ⟨34359738409,8867028232,0,(-1)⟩,
  ⟨34360786953,8867028232,0,(-1)⟩,
  ⟨34393292809,8867028232,0,(-1)⟩,
  ⟨34393292843,8867028232,0,(-1)⟩,
  ⟨34394341387,8867028232,0,(-1)⟩,
  ⟨36507222027,8867028232,0,(-1)⟩,
  ⟨35433512970,8867028263,0,1⟩,
  ⟨35433480202,8867028264,0,(-1)⟩,
  ⟨1073741830,8867029224,0,(-1)⟩,
  ⟨1073741832,8867029224,0,(-1)⟩,
  ⟨1073742856,8867029224,0,(-1)⟩,
  ⟨1073742858,8867029224,0,(-1)⟩,
  ⟨35433480200,8867029224,0,(-2)⟩,
  ⟨35433480202,8867029224,0,(-1)⟩,
  ⟨35433481226,8867029224,0,(-1)⟩,
  ⟨36028798092705800,8867029224,0,(-1)⟩,
  ⟨36028798092706826,8867029224,0,(-1)⟩,
  ⟨36028832452444170,8867029224,0,(-1)⟩,
  ⟨1073774600,8867029225,0,(-1)⟩,
  ⟨1073774602,8867029225,0,(-1)⟩,
  ⟨35433512970,8867029225,0,(-1)⟩,
  ⟨36028798092738570,8867029225,0,(-1)⟩,
  ⟨32773,8867029255,0,(-1)⟩,
  ⟨32775,8867029255,0,(-3)⟩,
  ⟨32777,8867029255,0,(-1)⟩,
  ⟨33587207,8867029255,0,(-1)⟩,
  ⟨33587209,8867029255,0,(-2)⟩,
  ⟨34359771143,8867029255,0,(-1)⟩,
  ⟨34359771145,8867029255,0,(-2)⟩,
  ⟨34393325577,8867029255,0,(-1)⟩,
  ⟨34393325579,8867029255,0,(-1)⟩,
  ⟨36028797018996743,8867029255,0,(-1)⟩,
  ⟨36028797018996745,8867029255,0,(-2)⟩,
  ⟨36028797052551177,8867029255,0,(-1)⟩,
  ⟨36028797052551179,8867029255,0,(-1)⟩,
  ⟨1,8867029256,0,(-1)⟩,
  ⟨3,8867029256,0,(-6)⟩,
  ⟨5,8867029256,0,(-8)⟩,
  ⟨7,8867029256,0,(-2)⟩,
  ⟨35,8867029256,0,(-1)⟩,
  ⟨37,8867029256,0,(-5)⟩,
  ⟨39,8867029256,0,(-5)⟩,
  ⟨41,8867029256,0,(-1)⟩,
  ⟨1027,8867029256,0,(-1)⟩,
  ⟨1029,8867029256,0,(-5)⟩,
  ⟨1031,8867029256,0,(-5)⟩,
  ⟨1033,8867029256,0,(-1)⟩,
  ⟨1061,8867029256,0,(-1)⟩,
  ⟨1063,8867029256,0,(-4)⟩,
  ⟨1065,8867029256,0,(-2)⟩,
  ⟨65541,8867029256,0,1⟩,
  ⟨65543,8867029256,0,4⟩,
  ⟨65545,8867029256,0,2⟩,
  ⟨1048579,8867029256,0,(-1)⟩,
  ⟨1048581,8867029256,0,(-5)⟩,
  ⟨1048583,8867029256,0,(-5)⟩,
  ⟨1048585,8867029256,0,(-1)⟩,
  ⟨1049605,8867029256,0,(-1)⟩,
  ⟨1049607,8867029256,0,(-4)⟩,
  ⟨1049609,8867029256,0,(-2)⟩,
  ⟨33554435,8867029256,0,(-1)⟩,
  ⟨33554437,8867029256,0,(-5)⟩,
  ⟨33554439,8867029256,0,(-5)⟩,
  ⟨33554469,8867029256,0,(-1)⟩,
  ⟨33554471,8867029256,0,(-4)⟩,
  ⟨33554473,8867029256,0,(-3)⟩,
  ⟨33555461,8867029256,0,(-1)⟩,
  ⟨33555463,8867029256,0,(-4)⟩,
  ⟨33555465,8867029256,0,(-3)⟩,
  ⟨33555495,8867029256,0,(-1)⟩,
  ⟨33555497,8867029256,0,(-3)⟩,
  ⟨33555499,8867029256,0,(-1)⟩,
  ⟨33619975,8867029256,0,1⟩,
  ⟨33619977,8867029256,0,3⟩,
  ⟨33619979,8867029256,0,1⟩,
  ⟨34603013,8867029256,0,(-1)⟩,
  ⟨34603015,8867029256,0,(-4)⟩,
  ⟨34603017,8867029256,0,(-3)⟩,
  ⟨34604039,8867029256,0,(-1)⟩,
  ⟨34604041,8867029256,0,(-3)⟩,
  ⟨34604043,8867029256,0,(-1)⟩,
  ⟨2147483653,8867029256,0,(-1)⟩,
  ⟨2147483655,8867029256,0,(-4)⟩,
  ⟨2147483657,8867029256,0,(-3)⟩,
  ⟨2147484679,8867029256,0,(-1)⟩,
  ⟨2147484681,8867029256,0,(-3)⟩,
  ⟨2147484683,8867029256,0,(-1)⟩,
  ⟨34359738371,8867029256,0,(-2)⟩,
  ⟨34359738373,8867029256,0,(-10)⟩,
  ⟨34359738375,8867029256,0,(-9)⟩,
  ⟨34359738377,8867029256,0,(-1)⟩,
  ⟨34359738405,8867029256,0,(-2)⟩,
  ⟨34359738407,8867029256,0,(-8)⟩,
  ⟨34359738409,8867029256,0,(-4)⟩,
  ⟨34359739397,8867029256,0,(-1)⟩,
  ⟨34359739399,8867029256,0,(-4)⟩,
  ⟨34359739401,8867029256,0,(-2)⟩,
  ⟨34359739431,8867029256,0,(-1)⟩,
  ⟨34359739433,8867029256,0,(-3)⟩,
  ⟨34359803911,8867029256,0,1⟩,
  ⟨34359803913,8867029256,0,3⟩,
  ⟨34360786949,8867029256,0,(-2)⟩,
  ⟨34360786951,8867029256,0,(-8)⟩,
  ⟨34360786953,8867029256,0,(-4)⟩,
  ⟨34360787975,8867029256,0,(-1)⟩,
  ⟨34360787977,8867029256,0,(-3)⟩,
  ⟨34393292805,8867029256,0,(-2)⟩,
  ⟨34393292807,8867029256,0,(-8)⟩,
  ⟨34393292809,8867029256,0,(-5)⟩,
  ⟨34393292839,8867029256,0,(-2)⟩,
  ⟨34393292841,8867029256,0,(-6)⟩,
  ⟨34393292843,8867029256,0,(-2)⟩,
  ⟨34393293831,8867029256,0,(-1)⟩,
  ⟨34393293833,8867029256,0,(-3)⟩,
  ⟨34393293835,8867029256,0,(-1)⟩,
  ⟨34393293865,8867029256,0,(-1)⟩,
  ⟨34393293867,8867029256,0,(-2)⟩,
  ⟨34393358345,8867029256,0,1⟩,
  ⟨34393358347,8867029256,0,2⟩,
  ⟨34394341383,8867029256,0,(-2)⟩,
  ⟨34394341385,8867029256,0,(-6)⟩,
  ⟨34394341387,8867029256,0,(-2)⟩,
  ⟨34394342409,8867029256,0,(-1)⟩,
  ⟨34394342411,8867029256,0,(-2)⟩,
  ⟨36507222023,8867029256,0,(-2)⟩,
  ⟨36507222025,8867029256,0,(-6)⟩,
  ⟨36507222027,8867029256,0,(-2)⟩,
  ⟨36507223049,8867029256,0,(-1)⟩,
  ⟨36507223051,8867029256,0,(-2)⟩,
  ⟨36028797018963971,8867029256,0,(-1)⟩,
  ⟨36028797018963973,8867029256,0,(-5)⟩,
  ⟨36028797018963975,8867029256,0,(-4)⟩,
  ⟨36028797018964005,8867029256,0,(-1)⟩,
  ⟨36028797018964007,8867029256,0,(-4)⟩,
  ⟨36028797018964009,8867029256,0,(-2)⟩,
  ⟨36028797018964997,8867029256,0,(-1)⟩,
  ⟨36028797018964999,8867029256,0,(-4)⟩,
  ⟨36028797018965001,8867029256,0,(-2)⟩,
  ⟨36028797018965031,8867029256,0,(-1)⟩,
  ⟨36028797018965033,8867029256,0,(-3)⟩,
  ⟨36028797019029511,8867029256,0,1⟩,
  ⟨36028797019029513,8867029256,0,3⟩,
  ⟨36028797020012549,8867029256,0,(-1)⟩,
  ⟨36028797020012551,8867029256,0,(-4)⟩,
  ⟨36028797020012553,8867029256,0,(-2)⟩,
  ⟨36028797020013575,8867029256,0,(-1)⟩,
  ⟨36028797020013577,8867029256,0,(-3)⟩,
  ⟨36028797052518405,8867029256,0,(-1)⟩,
  ⟨36028797052518407,8867029256,0,(-4)⟩,
  ⟨36028797052518409,8867029256,0,(-2)⟩,
  ⟨36028797052518439,8867029256,0,(-1)⟩,
  ⟨36028797052518441,8867029256,0,(-3)⟩,
  ⟨36028797052518443,8867029256,0,(-1)⟩,
  ⟨36028797052519431,8867029256,0,(-1)⟩,
  ⟨36028797052519433,8867029256,0,(-3)⟩,
  ⟨36028797052519435,8867029256,0,(-1)⟩,
  ⟨36028797052519465,8867029256,0,(-1)⟩,
  ⟨36028797052519467,8867029256,0,(-2)⟩,
  ⟨36028797052583945,8867029256,0,1⟩,
  ⟨36028797052583947,8867029256,0,2⟩,
  ⟨36028797053566983,8867029256,0,(-1)⟩,
  ⟨36028797053566985,8867029256,0,(-3)⟩,
  ⟨36028797053566987,8867029256,0,(-1)⟩,
  ⟨36028797053568009,8867029256,0,(-1)⟩,
  ⟨36028797053568011,8867029256,0,(-2)⟩,
  ⟨36028799166447623,8867029256,0,(-1)⟩,
  ⟨36028799166447625,8867029256,0,(-3)⟩,
  ⟨36028799166447627,8867029256,0,(-1)⟩,
  ⟨36028799166448649,8867029256,0,(-1)⟩,
  ⟨36028799166448651,8867029256,0,(-2)⟩,
  ⟨36028831378702341,8867029256,0,(-1)⟩,
  ⟨36028831378702343,8867029256,0,(-4)⟩,
  ⟨36028831378702345,8867029256,0,(-2)⟩,
  ⟨36028831378702375,8867029256,0,(-1)⟩,
  ⟨36028831378702377,8867029256,0,(-3)⟩,
  ⟨36028831379750919,8867029256,0,(-1)⟩,
  ⟨36028831379750921,8867029256,0,(-3)⟩,
  ⟨36028831412256775,8867029256,0,(-1)⟩,
  ⟨36028831412256777,8867029256,0,(-3)⟩,
  ⟨36028831412256779,8867029256,0,(-1)⟩,
  ⟨36028831412256809,8867029256,0,(-1)⟩,
  ⟨36028831412256811,8867029256,0,(-2)⟩,
  ⟨36028831413305353,8867029256,0,(-1)⟩,
  ⟨36028831413305355,8867029256,0,(-2)⟩,
  ⟨36028833526185993,8867029256,0,(-1)⟩,
  ⟨36028833526185995,8867029256,0,(-2)⟩,
  ⟨32773,8867029257,0,(-1)⟩,
  ⟨32775,8867029257,0,(-3)⟩,
  ⟨32777,8867029257,0,(-1)⟩,
  ⟨33587207,8867029257,0,(-1)⟩,
  ⟨33587209,8867029257,0,(-2)⟩,
  ⟨34359771143,8867029257,0,(-1)⟩,
  ⟨34359771145,8867029257,0,(-2)⟩,
  ⟨34393325577,8867029257,0,(-1)⟩,
  ⟨34393325579,8867029257,0,(-1)⟩,
  ⟨36028797018996743,8867029257,0,(-1)⟩,
  ⟨36028797018996745,8867029257,0,(-2)⟩,
  ⟨36028797052551177,8867029257,0,(-1)⟩,
  ⟨36028797052551179,8867029257,0,(-1)⟩,
  ⟨1073774600,8867029287,0,(-1)⟩,
  ⟨1073774602,8867029287,0,(-1)⟩,
  ⟨35433512970,8867029287,0,(-1)⟩,
  ⟨36028798092738570,8867029287,0,(-1)⟩,
  ⟨1073741830,8867029288,0,(-1)⟩,
  ⟨1073741832,8867029288,0,(-1)⟩,
  ⟨1073742856,8867029288,0,(-1)⟩,
  ⟨1073742858,8867029288,0,(-1)⟩,
  ⟨35433480200,8867029288,0,(-2)⟩,
  ⟨35433480202,8867029288,0,(-1)⟩,
  ⟨35433481226,8867029288,0,(-1)⟩,
  ⟨36028798092705800,8867029288,0,(-1)⟩,
  ⟨36028798092706826,8867029288,0,(-1)⟩,
  ⟨36028832452444170,8867029288,0,(-1)⟩,
  ⟨35433480202,8867030248,0,(-1)⟩,
  ⟨35433512970,8867030249,0,1⟩,
  ⟨34359738375,8867030280,0,(-1)⟩,
  ⟨34359738409,8867030280,0,(-1)⟩,
  ⟨34360786953,8867030280,0,(-1)⟩,
  ⟨34393292809,8867030280,0,(-1)⟩,
  ⟨34393292843,8867030280,0,(-1)⟩,
  ⟨34394341387,8867030280,0,(-1)⟩,
  ⟨36507222027,8867030280,0,(-1)⟩,
  ⟨34359771145,8867030281,0,(-1)⟩,
  ⟨34393325579,8867030281,0,(-1)⟩],[0, 0, 30, 0, 0, 0, 0, 29],false⟩
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pathASecondSlackPureMemoNode39 : PureFullMemoNode := ⟨[0, 1, 3, 5, 6, 8, 9, 11],[0, 1, 2, 5, 6, 8, 9, 11],[⟨1073741830,8867029224,0,1⟩,
  ⟨1073742856,8867029224,0,1⟩,
  ⟨35433480200,8867029224,0,2⟩,
  ⟨35433481226,8867029224,0,1⟩,
  ⟨36028798092705800,8867029224,0,1⟩,
  ⟨36028798092706826,8867029224,0,1⟩,
  ⟨36028832452444170,8867029224,0,1⟩,
  ⟨1152921505680588808,8867029224,0,1⟩,
  ⟨1152921505680589834,8867029224,0,1⟩,
  ⟨1152921540040327178,8867029224,0,2⟩,
  ⟨1152921540040328204,8867029224,0,1⟩,
  ⟨1188950302699552778,8867029224,0,1⟩,
  ⟨1188950302699553804,8867029224,0,1⟩,
  ⟨1188950337059291148,8867029224,0,1⟩,
  ⟨73786976295911948298,8867029224,0,1⟩,
  ⟨73786976295911949324,8867029224,0,1⟩,
  ⟨73786976330271686668,8867029224,0,1⟩,
  ⟨37778931862958235451400,8867029224,0,1⟩,
  ⟨37778931862958235452426,8867029224,0,1⟩,
  ⟨37778931862992595189770,8867029224,0,2⟩,
  ⟨37778931862992595190796,8867029224,0,1⟩,
  ⟨37778967891755254415370,8867029224,0,1⟩,
  ⟨37778967891755254416396,8867029224,0,1⟩,
  ⟨37778967891789614153740,8867029224,0,1⟩,
  ⟨1073774600,8867029225,0,1⟩,
  ⟨35433512970,8867029225,0,1⟩,
  ⟨36028798092738570,8867029225,0,1⟩,
  ⟨1152921505680621578,8867029225,0,1⟩,
  ⟨1152921540040359948,8867029225,0,1⟩,
  ⟨1188950302699585548,8867029225,0,1⟩,
  ⟨73786976295911981068,8867029225,0,1⟩,
  ⟨37778931862958235484170,8867029225,0,1⟩,
  ⟨37778931862992595222540,8867029225,0,1⟩,
  ⟨37778967891755254448140,8867029225,0,1⟩,
  ⟨32773,8867029255,0,1⟩,
  ⟨32775,8867029255,0,1⟩,
  ⟨33587207,8867029255,0,1⟩,
  ⟨34359771143,8867029255,0,1⟩,
  ⟨34359771145,8867029255,0,1⟩,
  ⟨34393325577,8867029255,0,1⟩,
  ⟨36028797018996743,8867029255,0,1⟩,
  ⟨36028797018996745,8867029255,0,1⟩,
  ⟨36028797052551177,8867029255,0,1⟩,
  ⟨1152921504606879751,8867029255,0,1⟩,
  ⟨1152921504606879753,8867029255,0,1⟩,
  ⟨1152921504640434185,8867029255,0,1⟩,
  ⟨1152921538966618121,8867029255,0,1⟩,
  ⟨1152921538966618123,8867029255,0,1⟩,
  ⟨1152921539000172555,8867029255,0,1⟩,
  ⟨1188950301625843721,8867029255,0,1⟩,
  ⟨1188950301625843723,8867029255,0,1⟩,
  ⟨1188950301659398155,8867029255,0,1⟩,
  ⟨73786976294838239241,8867029255,0,1⟩,
  ⟨73786976294838239243,8867029255,0,1⟩,
  ⟨73786976294871793675,8867029255,0,1⟩,
  ⟨37778931862957161742343,8867029255,0,1⟩,
  ⟨37778931862957161742345,8867029255,0,1⟩,
  ⟨37778931862957195296777,8867029255,0,1⟩,
  ⟨37778931862991521480713,8867029255,0,1⟩,
  ⟨37778931862991521480715,8867029255,0,1⟩,
  ⟨37778931862991555035147,8867029255,0,1⟩,
  ⟨37778967891754180706313,8867029255,0,1⟩,
  ⟨37778967891754180706315,8867029255,0,1⟩,
  ⟨37778967891754214260747,8867029255,0,1⟩,
  ⟨1,8867029256,0,1⟩,
  ⟨3,8867029256,0,4⟩,
  ⟨5,8867029256,0,2⟩,
  ⟨35,8867029256,0,1⟩,
  ⟨37,8867029256,0,3⟩,
  ⟨39,8867029256,0,1⟩,
  ⟨1027,8867029256,0,1⟩,
  ⟨1029,8867029256,0,3⟩,
  ⟨1031,8867029256,0,1⟩,
  ⟨1061,8867029256,0,1⟩,
  ⟨1063,8867029256,0,2⟩,
  ⟨65541,8867029256,0,(-1)⟩,
  ⟨65543,8867029256,0,(-2)⟩,
  ⟨1048579,8867029256,0,1⟩,
  ⟨1048581,8867029256,0,3⟩,
  ⟨1048583,8867029256,0,1⟩,
  ⟨1049605,8867029256,0,1⟩,
  ⟨1049607,8867029256,0,2⟩,
  ⟨33554435,8867029256,0,1⟩,
  ⟨33554437,8867029256,0,3⟩,
  ⟨33554469,8867029256,0,1⟩,
  ⟨33554471,8867029256,0,2⟩,
  ⟨33555461,8867029256,0,1⟩,
  ⟨33555463,8867029256,0,2⟩,
  ⟨33555495,8867029256,0,1⟩,
  ⟨33555497,8867029256,0,1⟩,
  ⟨33619975,8867029256,0,(-1)⟩,
  ⟨33619977,8867029256,0,(-1)⟩,
  ⟨34603013,8867029256,0,1⟩,
  ⟨34603015,8867029256,0,2⟩,
  ⟨34604039,8867029256,0,1⟩,
  ⟨34604041,8867029256,0,1⟩,
  ⟨2147483653,8867029256,0,1⟩,
  ⟨2147483655,8867029256,0,2⟩,
  ⟨2147484679,8867029256,0,1⟩,
  ⟨2147484681,8867029256,0,1⟩,
  ⟨34359738371,8867029256,0,2⟩,
  ⟨34359738373,8867029256,0,7⟩,
  ⟨34359738375,8867029256,0,3⟩,
  ⟨34359738405,8867029256,0,2⟩,
  ⟨34359738407,8867029256,0,5⟩,
  ⟨34359738409,8867029256,0,1⟩,
  ⟨34359739397,8867029256,0,1⟩,
  ⟨34359739399,8867029256,0,3⟩,
  ⟨34359739401,8867029256,0,1⟩,
  ⟨34359739431,8867029256,0,1⟩,
  ⟨34359739433,8867029256,0,2⟩,
  ⟨34359803911,8867029256,0,(-1)⟩,
  ⟨34359803913,8867029256,0,(-2)⟩,
  ⟨34360786949,8867029256,0,2⟩,
  ⟨34360786951,8867029256,0,5⟩,
  ⟨34360786953,8867029256,0,1⟩,
  ⟨34360787975,8867029256,0,1⟩,
  ⟨34360787977,8867029256,0,2⟩,
  ⟨34393292805,8867029256,0,2⟩,
  ⟨34393292807,8867029256,0,5⟩,
  ⟨34393292839,8867029256,0,2⟩,
  ⟨34393292841,8867029256,0,3⟩,
  ⟨34393293831,8867029256,0,1⟩,
  ⟨34393293833,8867029256,0,2⟩,
  ⟨34393293865,8867029256,0,1⟩,
  ⟨34393293867,8867029256,0,1⟩,
  ⟨34393358345,8867029256,0,(-1)⟩,
  ⟨34393358347,8867029256,0,(-1)⟩,
  ⟨34394341383,8867029256,0,2⟩,
  ⟨34394341385,8867029256,0,3⟩,
  ⟨34394342409,8867029256,0,1⟩,
  ⟨34394342411,8867029256,0,1⟩,
  ⟨36507222023,8867029256,0,2⟩,
  ⟨36507222025,8867029256,0,3⟩,
  ⟨36507223049,8867029256,0,1⟩,
  ⟨36507223051,8867029256,0,1⟩,
  ⟨36028797018963971,8867029256,0,1⟩,
  ⟨36028797018963973,8867029256,0,4⟩,
  ⟨36028797018963975,8867029256,0,2⟩,
  ⟨36028797018964005,8867029256,0,1⟩,
  ⟨36028797018964007,8867029256,0,3⟩,
  ⟨36028797018964009,8867029256,0,1⟩,
  ⟨36028797018964997,8867029256,0,1⟩,
  ⟨36028797018964999,8867029256,0,3⟩,
  ⟨36028797018965001,8867029256,0,1⟩,
  ⟨36028797018965031,8867029256,0,1⟩,
  ⟨36028797018965033,8867029256,0,2⟩,
  ⟨36028797019029511,8867029256,0,(-1)⟩,
  ⟨36028797019029513,8867029256,0,(-2)⟩,
  ⟨36028797020012549,8867029256,0,1⟩,
  ⟨36028797020012551,8867029256,0,3⟩,
  ⟨36028797020012553,8867029256,0,1⟩,
  ⟨36028797020013575,8867029256,0,1⟩,
  ⟨36028797020013577,8867029256,0,2⟩,
  ⟨36028797052518405,8867029256,0,1⟩,
  ⟨36028797052518407,8867029256,0,3⟩,
  ⟨36028797052518439,8867029256,0,1⟩,
  ⟨36028797052518441,8867029256,0,2⟩,
  ⟨36028797052519431,8867029256,0,1⟩,
  ⟨36028797052519433,8867029256,0,2⟩,
  ⟨36028797052519465,8867029256,0,1⟩,
  ⟨36028797052519467,8867029256,0,1⟩,
  ⟨36028797052583945,8867029256,0,(-1)⟩,
  ⟨36028797052583947,8867029256,0,(-1)⟩,
  ⟨36028797053566983,8867029256,0,1⟩,
  ⟨36028797053566985,8867029256,0,2⟩,
  ⟨36028797053568009,8867029256,0,1⟩,
  ⟨36028797053568011,8867029256,0,1⟩,
  ⟨36028799166447623,8867029256,0,1⟩,
  ⟨36028799166447625,8867029256,0,2⟩,
  ⟨36028799166448649,8867029256,0,1⟩,
  ⟨36028799166448651,8867029256,0,1⟩,
  ⟨36028831378702341,8867029256,0,1⟩,
  ⟨36028831378702343,8867029256,0,3⟩,
  ⟨36028831378702345,8867029256,0,1⟩,
  ⟨36028831378702375,8867029256,0,1⟩,
  ⟨36028831378702377,8867029256,0,2⟩,
  ⟨36028831379750919,8867029256,0,1⟩,
  ⟨36028831379750921,8867029256,0,2⟩,
  ⟨36028831412256775,8867029256,0,1⟩,
  ⟨36028831412256777,8867029256,0,2⟩,
  ⟨36028831412256809,8867029256,0,1⟩,
  ⟨36028831412256811,8867029256,0,1⟩,
  ⟨36028831413305353,8867029256,0,1⟩,
  ⟨36028831413305355,8867029256,0,1⟩,
  ⟨36028833526185993,8867029256,0,1⟩,
  ⟨36028833526185995,8867029256,0,1⟩,
  ⟨1152921504606846979,8867029256,0,1⟩,
  ⟨1152921504606846981,8867029256,0,4⟩,
  ⟨1152921504606846983,8867029256,0,2⟩,
  ⟨1152921504606847013,8867029256,0,1⟩,
  ⟨1152921504606847015,8867029256,0,3⟩,
  ⟨1152921504606847017,8867029256,0,1⟩,
  ⟨1152921504606848005,8867029256,0,1⟩,
  ⟨1152921504606848007,8867029256,0,3⟩,
  ⟨1152921504606848009,8867029256,0,1⟩,
  ⟨1152921504606848039,8867029256,0,1⟩,
  ⟨1152921504606848041,8867029256,0,2⟩,
  ⟨1152921504606912519,8867029256,0,(-1)⟩,
  ⟨1152921504606912521,8867029256,0,(-2)⟩,
  ⟨1152921504607895557,8867029256,0,1⟩,
  ⟨1152921504607895559,8867029256,0,3⟩,
  ⟨1152921504607895561,8867029256,0,1⟩,
  ⟨1152921504607896583,8867029256,0,1⟩,
  ⟨1152921504607896585,8867029256,0,2⟩,
  ⟨1152921504640401413,8867029256,0,1⟩,
  ⟨1152921504640401415,8867029256,0,3⟩,
  ⟨1152921504640401447,8867029256,0,1⟩,
  ⟨1152921504640401449,8867029256,0,2⟩,
  ⟨1152921504640402439,8867029256,0,1⟩,
  ⟨1152921504640402441,8867029256,0,2⟩,
  ⟨1152921504640402473,8867029256,0,1⟩,
  ⟨1152921504640402475,8867029256,0,1⟩,
  ⟨1152921504640466953,8867029256,0,(-1)⟩,
  ⟨1152921504640466955,8867029256,0,(-1)⟩,
  ⟨1152921504641449991,8867029256,0,1⟩,
  ⟨1152921504641449993,8867029256,0,2⟩,
  ⟨1152921504641451017,8867029256,0,1⟩,
  ⟨1152921504641451019,8867029256,0,1⟩,
  ⟨1152921506754330631,8867029256,0,1⟩,
  ⟨1152921506754330633,8867029256,0,2⟩,
  ⟨1152921506754331657,8867029256,0,1⟩,
  ⟨1152921506754331659,8867029256,0,1⟩,
  ⟨1152921538966585349,8867029256,0,2⟩,
  ⟨1152921538966585351,8867029256,0,7⟩,
  ⟨1152921538966585353,8867029256,0,3⟩,
  ⟨1152921538966585383,8867029256,0,2⟩,
  ⟨1152921538966585385,8867029256,0,5⟩,
  ⟨1152921538966585387,8867029256,0,1⟩,
  ⟨1152921538966586375,8867029256,0,1⟩,
  ⟨1152921538966586377,8867029256,0,3⟩,
  ⟨1152921538966586379,8867029256,0,1⟩,
  ⟨1152921538966586409,8867029256,0,1⟩,
  ⟨1152921538966586411,8867029256,0,2⟩,
  ⟨1152921538966650889,8867029256,0,(-1)⟩,
  ⟨1152921538966650891,8867029256,0,(-2)⟩,
  ⟨1152921538967633927,8867029256,0,2⟩,
  ⟨1152921538967633929,8867029256,0,5⟩,
  ⟨1152921538967633931,8867029256,0,1⟩,
  ⟨1152921538967634953,8867029256,0,1⟩,
  ⟨1152921538967634955,8867029256,0,2⟩,
  ⟨1152921539000139783,8867029256,0,2⟩,
  ⟨1152921539000139785,8867029256,0,5⟩,
  ⟨1152921539000139817,8867029256,0,2⟩,
  ⟨1152921539000139819,8867029256,0,3⟩,
  ⟨1152921539000140809,8867029256,0,1⟩,
  ⟨1152921539000140811,8867029256,0,2⟩,
  ⟨1152921539000140843,8867029256,0,1⟩,
  ⟨1152921539000140845,8867029256,0,1⟩,
  ⟨1152921539000205323,8867029256,0,(-1)⟩,
  ⟨1152921539000205325,8867029256,0,(-1)⟩,
  ⟨1152921539001188361,8867029256,0,2⟩,
  ⟨1152921539001188363,8867029256,0,3⟩,
  ⟨1152921539001189387,8867029256,0,1⟩,
  ⟨1152921539001189389,8867029256,0,1⟩,
  ⟨1152921541114069001,8867029256,0,2⟩,
  ⟨1152921541114069003,8867029256,0,3⟩,
  ⟨1152921541114070027,8867029256,0,1⟩,
  ⟨1152921541114070029,8867029256,0,1⟩,
  ⟨1188950301625810949,8867029256,0,1⟩,
  ⟨1188950301625810951,8867029256,0,4⟩,
  ⟨1188950301625810953,8867029256,0,2⟩,
  ⟨1188950301625810983,8867029256,0,1⟩,
  ⟨1188950301625810985,8867029256,0,3⟩,
  ⟨1188950301625810987,8867029256,0,1⟩,
  ⟨1188950301625811975,8867029256,0,1⟩,
  ⟨1188950301625811977,8867029256,0,3⟩,
  ⟨1188950301625811979,8867029256,0,1⟩,
  ⟨1188950301625812009,8867029256,0,1⟩,
  ⟨1188950301625812011,8867029256,0,2⟩,
  ⟨1188950301625876489,8867029256,0,(-1)⟩,
  ⟨1188950301625876491,8867029256,0,(-2)⟩,
  ⟨1188950301626859527,8867029256,0,1⟩,
  ⟨1188950301626859529,8867029256,0,3⟩,
  ⟨1188950301626859531,8867029256,0,1⟩,
  ⟨1188950301626860553,8867029256,0,1⟩,
  ⟨1188950301626860555,8867029256,0,2⟩,
  ⟨1188950301659365383,8867029256,0,1⟩,
  ⟨1188950301659365385,8867029256,0,3⟩,
  ⟨1188950301659365417,8867029256,0,1⟩,
  ⟨1188950301659365419,8867029256,0,2⟩,
  ⟨1188950301659366409,8867029256,0,1⟩,
  ⟨1188950301659366411,8867029256,0,2⟩,
  ⟨1188950301659366443,8867029256,0,1⟩,
  ⟨1188950301659366445,8867029256,0,1⟩,
  ⟨1188950301659430923,8867029256,0,(-1)⟩,
  ⟨1188950301659430925,8867029256,0,(-1)⟩,
  ⟨1188950301660413961,8867029256,0,1⟩,
  ⟨1188950301660413963,8867029256,0,2⟩,
  ⟨1188950301660414987,8867029256,0,1⟩,
  ⟨1188950301660414989,8867029256,0,1⟩,
  ⟨1188950303773294601,8867029256,0,1⟩,
  ⟨1188950303773294603,8867029256,0,2⟩,
  ⟨1188950303773295627,8867029256,0,1⟩,
  ⟨1188950303773295629,8867029256,0,1⟩,
  ⟨1188950335985549319,8867029256,0,1⟩,
  ⟨1188950335985549321,8867029256,0,3⟩,
  ⟨1188950335985549323,8867029256,0,1⟩,
  ⟨1188950335985549353,8867029256,0,1⟩,
  ⟨1188950335985549355,8867029256,0,2⟩,
  ⟨1188950335986597897,8867029256,0,1⟩,
  ⟨1188950335986597899,8867029256,0,2⟩,
  ⟨1188950336019103753,8867029256,0,1⟩,
  ⟨1188950336019103755,8867029256,0,2⟩,
  ⟨1188950336019103787,8867029256,0,1⟩,
  ⟨1188950336019103789,8867029256,0,1⟩,
  ⟨1188950336020152331,8867029256,0,1⟩,
  ⟨1188950336020152333,8867029256,0,1⟩,
  ⟨1188950338133032971,8867029256,0,1⟩,
  ⟨1188950338133032973,8867029256,0,1⟩,
  ⟨73786976294838206469,8867029256,0,1⟩,
  ⟨73786976294838206471,8867029256,0,4⟩,
  ⟨73786976294838206473,8867029256,0,2⟩,
  ⟨73786976294838206503,8867029256,0,1⟩,
  ⟨73786976294838206505,8867029256,0,3⟩,
  ⟨73786976294838206507,8867029256,0,1⟩,
  ⟨73786976294838207495,8867029256,0,1⟩,
  ⟨73786976294838207497,8867029256,0,3⟩,
  ⟨73786976294838207499,8867029256,0,1⟩,
  ⟨73786976294838207529,8867029256,0,1⟩,
  ⟨73786976294838207531,8867029256,0,2⟩,
  ⟨73786976294838272009,8867029256,0,(-1)⟩,
  ⟨73786976294838272011,8867029256,0,(-2)⟩,
  ⟨73786976294839255047,8867029256,0,1⟩,
  ⟨73786976294839255049,8867029256,0,3⟩,
  ⟨73786976294839255051,8867029256,0,1⟩,
  ⟨73786976294839256073,8867029256,0,1⟩,
  ⟨73786976294839256075,8867029256,0,2⟩,
  ⟨73786976294871760903,8867029256,0,1⟩,
  ⟨73786976294871760905,8867029256,0,3⟩,
  ⟨73786976294871760937,8867029256,0,1⟩,
  ⟨73786976294871760939,8867029256,0,2⟩,
  ⟨73786976294871761929,8867029256,0,1⟩,
  ⟨73786976294871761931,8867029256,0,2⟩,
  ⟨73786976294871761963,8867029256,0,1⟩,
  ⟨73786976294871761965,8867029256,0,1⟩,
  ⟨73786976294871826443,8867029256,0,(-1)⟩,
  ⟨73786976294871826445,8867029256,0,(-1)⟩,
  ⟨73786976294872809481,8867029256,0,1⟩,
  ⟨73786976294872809483,8867029256,0,2⟩,
  ⟨73786976294872810507,8867029256,0,1⟩,
  ⟨73786976294872810509,8867029256,0,1⟩,
  ⟨73786976296985690121,8867029256,0,1⟩,
  ⟨73786976296985690123,8867029256,0,2⟩,
  ⟨73786976296985691147,8867029256,0,1⟩,
  ⟨73786976296985691149,8867029256,0,1⟩,
  ⟨73786976329197944839,8867029256,0,1⟩,
  ⟨73786976329197944841,8867029256,0,3⟩,
  ⟨73786976329197944843,8867029256,0,1⟩,
  ⟨73786976329197944873,8867029256,0,1⟩,
  ⟨73786976329197944875,8867029256,0,2⟩,
  ⟨73786976329198993417,8867029256,0,1⟩,
  ⟨73786976329198993419,8867029256,0,2⟩,
  ⟨73786976329231499273,8867029256,0,1⟩,
  ⟨73786976329231499275,8867029256,0,2⟩,
  ⟨73786976329231499307,8867029256,0,1⟩,
  ⟨73786976329231499309,8867029256,0,1⟩,
  ⟨73786976329232547851,8867029256,0,1⟩,
  ⟨73786976329232547853,8867029256,0,1⟩,
  ⟨73786976331345428491,8867029256,0,1⟩,
  ⟨73786976331345428493,8867029256,0,1⟩,
  ⟨37778931862957161709571,8867029256,0,1⟩,
  ⟨37778931862957161709573,8867029256,0,4⟩,
  ⟨37778931862957161709575,8867029256,0,2⟩,
  ⟨37778931862957161709605,8867029256,0,1⟩,
  ⟨37778931862957161709607,8867029256,0,3⟩,
  ⟨37778931862957161709609,8867029256,0,1⟩,
  ⟨37778931862957161710597,8867029256,0,1⟩,
  ⟨37778931862957161710599,8867029256,0,3⟩,
  ⟨37778931862957161710601,8867029256,0,1⟩,
  ⟨37778931862957161710631,8867029256,0,1⟩,
  ⟨37778931862957161710633,8867029256,0,2⟩,
  ⟨37778931862957161775111,8867029256,0,(-1)⟩,
  ⟨37778931862957161775113,8867029256,0,(-2)⟩,
  ⟨37778931862957162758149,8867029256,0,1⟩,
  ⟨37778931862957162758151,8867029256,0,3⟩,
  ⟨37778931862957162758153,8867029256,0,1⟩,
  ⟨37778931862957162759175,8867029256,0,1⟩,
  ⟨37778931862957162759177,8867029256,0,2⟩,
  ⟨37778931862957195264005,8867029256,0,1⟩,
  ⟨37778931862957195264007,8867029256,0,3⟩,
  ⟨37778931862957195264039,8867029256,0,1⟩,
  ⟨37778931862957195264041,8867029256,0,2⟩,
  ⟨37778931862957195265031,8867029256,0,1⟩,
  ⟨37778931862957195265033,8867029256,0,2⟩,
  ⟨37778931862957195265065,8867029256,0,1⟩,
  ⟨37778931862957195265067,8867029256,0,1⟩,
  ⟨37778931862957195329545,8867029256,0,(-1)⟩,
  ⟨37778931862957195329547,8867029256,0,(-1)⟩,
  ⟨37778931862957196312583,8867029256,0,1⟩,
  ⟨37778931862957196312585,8867029256,0,2⟩,
  ⟨37778931862957196313609,8867029256,0,1⟩,
  ⟨37778931862957196313611,8867029256,0,1⟩,
  ⟨37778931862959309193223,8867029256,0,1⟩,
  ⟨37778931862959309193225,8867029256,0,2⟩,
  ⟨37778931862959309194249,8867029256,0,1⟩,
  ⟨37778931862959309194251,8867029256,0,1⟩,
  ⟨37778931862991521447941,8867029256,0,2⟩,
  ⟨37778931862991521447943,8867029256,0,7⟩,
  ⟨37778931862991521447945,8867029256,0,3⟩,
  ⟨37778931862991521447975,8867029256,0,2⟩,
  ⟨37778931862991521447977,8867029256,0,5⟩,
  ⟨37778931862991521447979,8867029256,0,1⟩,
  ⟨37778931862991521448967,8867029256,0,1⟩,
  ⟨37778931862991521448969,8867029256,0,3⟩,
  ⟨37778931862991521448971,8867029256,0,1⟩,
  ⟨37778931862991521449001,8867029256,0,1⟩,
  ⟨37778931862991521449003,8867029256,0,2⟩,
  ⟨37778931862991521513481,8867029256,0,(-1)⟩,
  ⟨37778931862991521513483,8867029256,0,(-2)⟩,
  ⟨37778931862991522496519,8867029256,0,2⟩,
  ⟨37778931862991522496521,8867029256,0,5⟩,
  ⟨37778931862991522496523,8867029256,0,1⟩,
  ⟨37778931862991522497545,8867029256,0,1⟩,
  ⟨37778931862991522497547,8867029256,0,2⟩,
  ⟨37778931862991555002375,8867029256,0,2⟩,
  ⟨37778931862991555002377,8867029256,0,5⟩,
  ⟨37778931862991555002409,8867029256,0,2⟩,
  ⟨37778931862991555002411,8867029256,0,3⟩,
  ⟨37778931862991555003401,8867029256,0,1⟩,
  ⟨37778931862991555003403,8867029256,0,2⟩,
  ⟨37778931862991555003435,8867029256,0,1⟩,
  ⟨37778931862991555003437,8867029256,0,1⟩,
  ⟨37778931862991555067915,8867029256,0,(-1)⟩,
  ⟨37778931862991555067917,8867029256,0,(-1)⟩,
  ⟨37778931862991556050953,8867029256,0,2⟩,
  ⟨37778931862991556050955,8867029256,0,3⟩,
  ⟨37778931862991556051979,8867029256,0,1⟩,
  ⟨37778931862991556051981,8867029256,0,1⟩,
  ⟨37778931862993668931593,8867029256,0,2⟩,
  ⟨37778931862993668931595,8867029256,0,3⟩,
  ⟨37778931862993668932619,8867029256,0,1⟩,
  ⟨37778931862993668932621,8867029256,0,1⟩,
  ⟨37778967891754180673541,8867029256,0,1⟩,
  ⟨37778967891754180673543,8867029256,0,4⟩,
  ⟨37778967891754180673545,8867029256,0,2⟩,
  ⟨37778967891754180673575,8867029256,0,1⟩,
  ⟨37778967891754180673577,8867029256,0,3⟩,
  ⟨37778967891754180673579,8867029256,0,1⟩,
  ⟨37778967891754180674567,8867029256,0,1⟩,
  ⟨37778967891754180674569,8867029256,0,3⟩,
  ⟨37778967891754180674571,8867029256,0,1⟩,
  ⟨37778967891754180674601,8867029256,0,1⟩,
  ⟨37778967891754180674603,8867029256,0,2⟩,
  ⟨37778967891754180739081,8867029256,0,(-1)⟩,
  ⟨37778967891754180739083,8867029256,0,(-2)⟩,
  ⟨37778967891754181722119,8867029256,0,1⟩,
  ⟨37778967891754181722121,8867029256,0,3⟩,
  ⟨37778967891754181722123,8867029256,0,1⟩,
  ⟨37778967891754181723145,8867029256,0,1⟩,
  ⟨37778967891754181723147,8867029256,0,2⟩,
  ⟨37778967891754214227975,8867029256,0,1⟩,
  ⟨37778967891754214227977,8867029256,0,3⟩,
  ⟨37778967891754214228009,8867029256,0,1⟩,
  ⟨37778967891754214228011,8867029256,0,2⟩,
  ⟨37778967891754214229001,8867029256,0,1⟩,
  ⟨37778967891754214229003,8867029256,0,2⟩,
  ⟨37778967891754214229035,8867029256,0,1⟩,
  ⟨37778967891754214229037,8867029256,0,1⟩,
  ⟨37778967891754214293515,8867029256,0,(-1)⟩,
  ⟨37778967891754214293517,8867029256,0,(-1)⟩,
  ⟨37778967891754215276553,8867029256,0,1⟩,
  ⟨37778967891754215276555,8867029256,0,2⟩,
  ⟨37778967891754215277579,8867029256,0,1⟩,
  ⟨37778967891754215277581,8867029256,0,1⟩,
  ⟨37778967891756328157193,8867029256,0,1⟩,
  ⟨37778967891756328157195,8867029256,0,2⟩,
  ⟨37778967891756328158219,8867029256,0,1⟩,
  ⟨37778967891756328158221,8867029256,0,1⟩,
  ⟨37778967891788540411911,8867029256,0,1⟩,
  ⟨37778967891788540411913,8867029256,0,3⟩,
  ⟨37778967891788540411915,8867029256,0,1⟩,
  ⟨37778967891788540411945,8867029256,0,1⟩,
  ⟨37778967891788540411947,8867029256,0,2⟩,
  ⟨37778967891788541460489,8867029256,0,1⟩,
  ⟨37778967891788541460491,8867029256,0,2⟩,
  ⟨37778967891788573966345,8867029256,0,1⟩,
  ⟨37778967891788573966347,8867029256,0,2⟩,
  ⟨37778967891788573966379,8867029256,0,1⟩,
  ⟨37778967891788573966381,8867029256,0,1⟩,
  ⟨37778967891788575014923,8867029256,0,1⟩,
  ⟨37778967891788575014925,8867029256,0,1⟩,
  ⟨37778967891790687895563,8867029256,0,1⟩,
  ⟨37778967891790687895565,8867029256,0,1⟩,
  ⟨32773,8867029257,0,1⟩,
  ⟨32775,8867029257,0,1⟩,
  ⟨33587207,8867029257,0,1⟩,
  ⟨34359771143,8867029257,0,1⟩,
  ⟨34359771145,8867029257,0,1⟩,
  ⟨34393325577,8867029257,0,1⟩,
  ⟨36028797018996743,8867029257,0,1⟩,
  ⟨36028797018996745,8867029257,0,1⟩,
  ⟨36028797052551177,8867029257,0,1⟩,
  ⟨1152921504606879751,8867029257,0,1⟩,
  ⟨1152921504606879753,8867029257,0,1⟩,
  ⟨1152921504640434185,8867029257,0,1⟩,
  ⟨1152921538966618121,8867029257,0,1⟩,
  ⟨1152921538966618123,8867029257,0,1⟩,
  ⟨1152921539000172555,8867029257,0,1⟩,
  ⟨1188950301625843721,8867029257,0,1⟩,
  ⟨1188950301625843723,8867029257,0,1⟩,
  ⟨1188950301659398155,8867029257,0,1⟩,
  ⟨73786976294838239241,8867029257,0,1⟩,
  ⟨73786976294838239243,8867029257,0,1⟩,
  ⟨73786976294871793675,8867029257,0,1⟩,
  ⟨37778931862957161742343,8867029257,0,1⟩,
  ⟨37778931862957161742345,8867029257,0,1⟩,
  ⟨37778931862957195296777,8867029257,0,1⟩,
  ⟨37778931862991521480713,8867029257,0,1⟩,
  ⟨37778931862991521480715,8867029257,0,1⟩,
  ⟨37778931862991555035147,8867029257,0,1⟩,
  ⟨37778967891754180706313,8867029257,0,1⟩,
  ⟨37778967891754180706315,8867029257,0,1⟩,
  ⟨37778967891754214260747,8867029257,0,1⟩,
  ⟨1073774600,8867029287,0,1⟩,
  ⟨35433512970,8867029287,0,1⟩,
  ⟨36028798092738570,8867029287,0,1⟩,
  ⟨1152921505680621578,8867029287,0,1⟩,
  ⟨1152921540040359948,8867029287,0,1⟩,
  ⟨1188950302699585548,8867029287,0,1⟩,
  ⟨73786976295911981068,8867029287,0,1⟩,
  ⟨37778931862958235484170,8867029287,0,1⟩,
  ⟨37778931862992595222540,8867029287,0,1⟩,
  ⟨37778967891755254448140,8867029287,0,1⟩,
  ⟨1073741830,8867029288,0,1⟩,
  ⟨1073742856,8867029288,0,1⟩,
  ⟨35433480200,8867029288,0,2⟩,
  ⟨35433481226,8867029288,0,1⟩,
  ⟨36028798092705800,8867029288,0,1⟩,
  ⟨36028798092706826,8867029288,0,1⟩,
  ⟨36028832452444170,8867029288,0,1⟩,
  ⟨1152921505680588808,8867029288,0,1⟩,
  ⟨1152921505680589834,8867029288,0,1⟩,
  ⟨1152921540040327178,8867029288,0,2⟩,
  ⟨1152921540040328204,8867029288,0,1⟩,
  ⟨1188950302699552778,8867029288,0,1⟩,
  ⟨1188950302699553804,8867029288,0,1⟩,
  ⟨1188950337059291148,8867029288,0,1⟩,
  ⟨73786976295911948298,8867029288,0,1⟩,
  ⟨73786976295911949324,8867029288,0,1⟩,
  ⟨73786976330271686668,8867029288,0,1⟩,
  ⟨37778931862958235451400,8867029288,0,1⟩,
  ⟨37778931862958235452426,8867029288,0,1⟩,
  ⟨37778931862992595189770,8867029288,0,2⟩,
  ⟨37778931862992595190796,8867029288,0,1⟩,
  ⟨37778967891755254415370,8867029288,0,1⟩,
  ⟨37778967891755254416396,8867029288,0,1⟩,
  ⟨37778967891789614153740,8867029288,0,1⟩,
  ⟨36893488148492845065,8900583656,0,1⟩,
  ⟨36893488148492846091,8900583656,0,1⟩,
  ⟨36893488182852583435,8900583656,0,1⟩,
  ⟨36893488148492877835,8900583657,0,1⟩,
  ⟨36893488147419136008,8900583687,0,1⟩,
  ⟨36893488147419136010,8900583687,0,1⟩,
  ⟨36893488147452690442,8900583687,0,1⟩,
  ⟨36893488147419103236,8900583688,0,1⟩,
  ⟨36893488147419103238,8900583688,0,4⟩,
  ⟨36893488147419103240,8900583688,0,2⟩,
  ⟨36893488147419103270,8900583688,0,1⟩,
  ⟨36893488147419103272,8900583688,0,3⟩,
  ⟨36893488147419103274,8900583688,0,1⟩,
  ⟨36893488147419104262,8900583688,0,1⟩,
  ⟨36893488147419104264,8900583688,0,3⟩,
  ⟨36893488147419104266,8900583688,0,1⟩,
  ⟨36893488147419104296,8900583688,0,1⟩,
  ⟨36893488147419104298,8900583688,0,2⟩,
  ⟨36893488147419168776,8900583688,0,(-1)⟩,
  ⟨36893488147419168778,8900583688,0,(-2)⟩,
  ⟨36893488147420151814,8900583688,0,1⟩,
  ⟨36893488147420151816,8900583688,0,3⟩,
  ⟨36893488147420151818,8900583688,0,1⟩,
  ⟨36893488147420152840,8900583688,0,1⟩,
  ⟨36893488147420152842,8900583688,0,2⟩,
  ⟨36893488147452657670,8900583688,0,1⟩,
  ⟨36893488147452657672,8900583688,0,3⟩,
  ⟨36893488147452657704,8900583688,0,1⟩,
  ⟨36893488147452657706,8900583688,0,2⟩,
  ⟨36893488147452658696,8900583688,0,1⟩,
  ⟨36893488147452658698,8900583688,0,2⟩,
  ⟨36893488147452658730,8900583688,0,1⟩,
  ⟨36893488147452658732,8900583688,0,1⟩,
  ⟨36893488147452723210,8900583688,0,(-1)⟩,
  ⟨36893488147452723212,8900583688,0,(-1)⟩,
  ⟨36893488147453706248,8900583688,0,1⟩,
  ⟨36893488147453706250,8900583688,0,2⟩,
  ⟨36893488147453707274,8900583688,0,1⟩,
  ⟨36893488147453707276,8900583688,0,1⟩,
  ⟨36893488149566586888,8900583688,0,1⟩,
  ⟨36893488149566586890,8900583688,0,2⟩,
  ⟨36893488149566587914,8900583688,0,1⟩,
  ⟨36893488149566587916,8900583688,0,1⟩,
  ⟨36893488181778841606,8900583688,0,1⟩,
  ⟨36893488181778841608,8900583688,0,3⟩,
  ⟨36893488181778841610,8900583688,0,1⟩,
  ⟨36893488181778841640,8900583688,0,1⟩,
  ⟨36893488181778841642,8900583688,0,2⟩,
  ⟨36893488181779890184,8900583688,0,1⟩,
  ⟨36893488181779890186,8900583688,0,2⟩,
  ⟨36893488181812396040,8900583688,0,1⟩,
  ⟨36893488181812396042,8900583688,0,2⟩,
  ⟨36893488181812396074,8900583688,0,1⟩,
  ⟨36893488181812396076,8900583688,0,1⟩,
  ⟨36893488181813444618,8900583688,0,1⟩,
  ⟨36893488181813444620,8900583688,0,1⟩,
  ⟨36893488183926325258,8900583688,0,1⟩,
  ⟨36893488183926325260,8900583688,0,1⟩,
  ⟨36893488147419136008,8900583689,0,1⟩,
  ⟨36893488147419136010,8900583689,0,1⟩,
  ⟨36893488147452690442,8900583689,0,1⟩,
  ⟨36893488148492877835,8900583719,0,1⟩,
  ⟨36893488148492845065,8900583720,0,1⟩,
  ⟨36893488148492846091,8900583720,0,1⟩,
  ⟨36893488182852583435,8900583720,0,1⟩,
  ⟨36893488182852583435,8900584680,0,1⟩,
  ⟨36893488182852616203,8900584681,0,(-1)⟩,
  ⟨36893488181778841608,8900584712,0,1⟩,
  ⟨36893488181778841642,8900584712,0,1⟩,
  ⟨36893488181779890186,8900584712,0,1⟩,
  ⟨36893488181812396042,8900584712,0,1⟩,
  ⟨36893488181812396076,8900584712,0,1⟩,
  ⟨36893488181813444620,8900584712,0,1⟩,
  ⟨36893488183926325260,8900584712,0,1⟩,
  ⟨36893488181778874378,8900584713,0,1⟩,
  ⟨36893488181812428812,8900584713,0,1⟩],[35, 34, 0, 0, 0, 33, 0, 0],false⟩
def pathASecondSlackPureMemoNode40 : PureFullMemoNode := ⟨[0, 1, 3, 5, 6, 8, 9, 11],[0, 1, 3, 5, 6, 8, 9, 11],[⟨34359771144,8867028231,1,0⟩,
  ⟨34393325578,8867028231,1,0⟩,
  ⟨1152921538966618122,8867028231,1,0⟩,
  ⟨1152921539000172556,8867028231,1,0⟩,
  ⟨37778931862991521480714,8867028231,1,0⟩,
  ⟨37778931862991555035148,8867028231,1,0⟩,
  ⟨34359738374,8867028232,1,0⟩,
  ⟨34359738408,8867028232,1,0⟩,
  ⟨34360786952,8867028232,1,0⟩,
  ⟨34393292808,8867028232,1,0⟩,
  ⟨34393292842,8867028232,1,0⟩,
  ⟨34394341386,8867028232,1,0⟩,
  ⟨36507222026,8867028232,1,0⟩,
  ⟨1152921538966585352,8867028232,1,0⟩,
  ⟨1152921538966585386,8867028232,1,0⟩,
  ⟨1152921538967633930,8867028232,1,0⟩,
  ⟨1152921539000139786,8867028232,1,0⟩,
  ⟨1152921539000139820,8867028232,1,0⟩,
  ⟨1152921539001188364,8867028232,1,0⟩,
  ⟨1152921541114069004,8867028232,1,0⟩,
  ⟨37778931862991521447944,8867028232,1,0⟩,
  ⟨37778931862991521447978,8867028232,1,0⟩,
  ⟨37778931862991522496522,8867028232,1,0⟩,
  ⟨37778931862991555002378,8867028232,1,0⟩,
  ⟨37778931862991555002412,8867028232,1,0⟩,
  ⟨37778931862991556050956,8867028232,1,0⟩,
  ⟨37778931862993668931596,8867028232,1,0⟩,
  ⟨35433512969,8867028263,(-1),0⟩,
  ⟨1152921540040359947,8867028263,(-1),0⟩,
  ⟨37778931862992595222539,8867028263,(-1),0⟩,
  ⟨35433480201,8867028264,1,0⟩,
  ⟨1152921540040327179,8867028264,1,0⟩,
  ⟨37778931862992595189771,8867028264,1,0⟩,
  ⟨1073741829,8867029224,1,0⟩,
  ⟨1073741831,8867029224,1,0⟩,
  ⟨1073742855,8867029224,1,0⟩,
  ⟨1073742857,8867029224,1,0⟩,
  ⟨35433480199,8867029224,2,0⟩,
  ⟨35433480201,8867029224,1,0⟩,
  ⟨35433481225,8867029224,1,0⟩,
  ⟨36028798092705799,8867029224,1,0⟩,
  ⟨36028798092706825,8867029224,1,0⟩,
  ⟨36028832452444169,8867029224,1,0⟩,
  ⟨1152921505680588807,8867029224,1,0⟩,
  ⟨1152921505680588809,8867029224,1,0⟩,
  ⟨1152921505680589833,8867029224,1,0⟩,
  ⟨1152921505680589835,8867029224,1,0⟩,
  ⟨1152921540040327177,8867029224,2,0⟩,
  ⟨1152921540040327179,8867029224,1,0⟩,
  ⟨1152921540040328203,8867029224,1,0⟩,
  ⟨1188950302699552777,8867029224,1,0⟩,
  ⟨1188950302699553803,8867029224,1,0⟩,
  ⟨1188950337059291147,8867029224,1,0⟩,
  ⟨73786976295911948297,8867029224,1,0⟩,
  ⟨73786976295911949323,8867029224,1,0⟩,
  ⟨73786976330271686667,8867029224,1,0⟩,
  ⟨37778931862958235451399,8867029224,1,0⟩,
  ⟨37778931862958235451401,8867029224,1,0⟩,
  ⟨37778931862958235452425,8867029224,1,0⟩,
  ⟨37778931862958235452427,8867029224,1,0⟩,
  ⟨37778931862992595189769,8867029224,2,0⟩,
  ⟨37778931862992595189771,8867029224,1,0⟩,
  ⟨37778931862992595190795,8867029224,1,0⟩,
  ⟨37778967891755254415369,8867029224,1,0⟩,
  ⟨37778967891755254416395,8867029224,1,0⟩,
  ⟨37778967891789614153739,8867029224,1,0⟩,
  ⟨1073774599,8867029225,1,0⟩,
  ⟨1073774601,8867029225,1,0⟩,
  ⟨35433512969,8867029225,1,0⟩,
  ⟨36028798092738569,8867029225,1,0⟩,
  ⟨1152921505680621577,8867029225,1,0⟩,
  ⟨1152921505680621579,8867029225,1,0⟩,
  ⟨1152921540040359947,8867029225,1,0⟩,
  ⟨1188950302699585547,8867029225,1,0⟩,
  ⟨73786976295911981067,8867029225,1,0⟩,
  ⟨37778931862958235484169,8867029225,1,0⟩,
  ⟨37778931862958235484171,8867029225,1,0⟩,
  ⟨37778931862992595222539,8867029225,1,0⟩,
  ⟨37778967891755254448139,8867029225,1,0⟩,
  ⟨32772,8867029255,1,0⟩,
  ⟨32774,8867029255,3,0⟩,
  ⟨32776,8867029255,1,0⟩,
  ⟨33587206,8867029255,1,0⟩,
  ⟨33587208,8867029255,2,0⟩,
  ⟨34359771142,8867029255,1,0⟩,
  ⟨34359771144,8867029255,2,0⟩,
  ⟨34393325576,8867029255,1,0⟩,
  ⟨34393325578,8867029255,1,0⟩,
  ⟨36028797018996742,8867029255,1,0⟩,
  ⟨36028797018996744,8867029255,2,0⟩,
  ⟨36028797052551176,8867029255,1,0⟩,
  ⟨36028797052551178,8867029255,1,0⟩,
  ⟨1152921504606879750,8867029255,1,0⟩,
  ⟨1152921504606879752,8867029255,3,0⟩,
  ⟨1152921504606879754,8867029255,1,0⟩,
  ⟨1152921504640434184,8867029255,1,0⟩,
  ⟨1152921504640434186,8867029255,2,0⟩,
  ⟨1152921538966618120,8867029255,1,0⟩,
  ⟨1152921538966618122,8867029255,2,0⟩,
  ⟨1152921539000172554,8867029255,1,0⟩,
  ⟨1152921539000172556,8867029255,1,0⟩,
  ⟨1188950301625843720,8867029255,1,0⟩,
  ⟨1188950301625843722,8867029255,2,0⟩,
  ⟨1188950301659398154,8867029255,1,0⟩,
  ⟨1188950301659398156,8867029255,1,0⟩,
  ⟨73786976294838239240,8867029255,1,0⟩,
  ⟨73786976294838239242,8867029255,2,0⟩,
  ⟨73786976294871793674,8867029255,1,0⟩,
  ⟨73786976294871793676,8867029255,1,0⟩,
  ⟨37778931862957161742342,8867029255,1,0⟩,
  ⟨37778931862957161742344,8867029255,3,0⟩,
  ⟨37778931862957161742346,8867029255,1,0⟩,
  ⟨37778931862957195296776,8867029255,1,0⟩,
  ⟨37778931862957195296778,8867029255,2,0⟩,
  ⟨37778931862991521480712,8867029255,1,0⟩,
  ⟨37778931862991521480714,8867029255,2,0⟩,
  ⟨37778931862991555035146,8867029255,1,0⟩,
  ⟨37778931862991555035148,8867029255,1,0⟩,
  ⟨37778967891754180706312,8867029255,1,0⟩,
  ⟨37778967891754180706314,8867029255,2,0⟩,
  ⟨37778967891754214260746,8867029255,1,0⟩,
  ⟨37778967891754214260748,8867029255,1,0⟩,
  ⟨0,8867029256,1,0⟩,
  ⟨2,8867029256,6,0⟩,
  ⟨4,8867029256,8,0⟩,
  ⟨6,8867029256,2,0⟩,
  ⟨34,8867029256,1,0⟩,
  ⟨36,8867029256,5,0⟩,
  ⟨38,8867029256,5,0⟩,
  ⟨40,8867029256,1,0⟩,
  ⟨1026,8867029256,1,0⟩,
  ⟨1028,8867029256,5,0⟩,
  ⟨1030,8867029256,5,0⟩,
  ⟨1032,8867029256,1,0⟩,
  ⟨1060,8867029256,1,0⟩,
  ⟨1062,8867029256,4,0⟩,
  ⟨1064,8867029256,2,0⟩,
  ⟨65540,8867029256,(-1),0⟩,
  ⟨65542,8867029256,(-4),0⟩,
  ⟨65544,8867029256,(-2),0⟩,
  ⟨1048578,8867029256,1,0⟩,
  ⟨1048580,8867029256,5,0⟩,
  ⟨1048582,8867029256,5,0⟩,
  ⟨1048584,8867029256,1,0⟩,
  ⟨1049604,8867029256,1,0⟩,
  ⟨1049606,8867029256,4,0⟩,
  ⟨1049608,8867029256,2,0⟩,
  ⟨33554434,8867029256,1,0⟩,
  ⟨33554436,8867029256,5,0⟩,
  ⟨33554438,8867029256,5,0⟩,
  ⟨33554468,8867029256,1,0⟩,
  ⟨33554470,8867029256,4,0⟩,
  ⟨33554472,8867029256,3,0⟩,
  ⟨33555460,8867029256,1,0⟩,
  ⟨33555462,8867029256,4,0⟩,
  ⟨33555464,8867029256,3,0⟩,
  ⟨33555494,8867029256,1,0⟩,
  ⟨33555496,8867029256,3,0⟩,
  ⟨33555498,8867029256,1,0⟩,
  ⟨33619974,8867029256,(-1),0⟩,
  ⟨33619976,8867029256,(-3),0⟩,
  ⟨33619978,8867029256,(-1),0⟩,
  ⟨34603012,8867029256,1,0⟩,
  ⟨34603014,8867029256,4,0⟩,
  ⟨34603016,8867029256,3,0⟩,
  ⟨34604038,8867029256,1,0⟩,
  ⟨34604040,8867029256,3,0⟩,
  ⟨34604042,8867029256,1,0⟩,
  ⟨2147483652,8867029256,1,0⟩,
  ⟨2147483654,8867029256,4,0⟩,
  ⟨2147483656,8867029256,3,0⟩,
  ⟨2147484678,8867029256,1,0⟩,
  ⟨2147484680,8867029256,3,0⟩,
  ⟨2147484682,8867029256,1,0⟩,
  ⟨34359738370,8867029256,2,0⟩,
  ⟨34359738372,8867029256,10,0⟩,
  ⟨34359738374,8867029256,9,0⟩,
  ⟨34359738376,8867029256,1,0⟩,
  ⟨34359738404,8867029256,2,0⟩,
  ⟨34359738406,8867029256,8,0⟩,
  ⟨34359738408,8867029256,4,0⟩,
  ⟨34359739396,8867029256,1,0⟩,
  ⟨34359739398,8867029256,4,0⟩,
  ⟨34359739400,8867029256,2,0⟩,
  ⟨34359739430,8867029256,1,0⟩,
  ⟨34359739432,8867029256,3,0⟩,
  ⟨34359803910,8867029256,(-1),0⟩,
  ⟨34359803912,8867029256,(-3),0⟩,
  ⟨34360786948,8867029256,2,0⟩,
  ⟨34360786950,8867029256,8,0⟩,
  ⟨34360786952,8867029256,4,0⟩,
  ⟨34360787974,8867029256,1,0⟩,
  ⟨34360787976,8867029256,3,0⟩,
  ⟨34393292804,8867029256,2,0⟩,
  ⟨34393292806,8867029256,8,0⟩,
  ⟨34393292808,8867029256,5,0⟩,
  ⟨34393292838,8867029256,2,0⟩,
  ⟨34393292840,8867029256,6,0⟩,
  ⟨34393292842,8867029256,2,0⟩,
  ⟨34393293830,8867029256,1,0⟩,
  ⟨34393293832,8867029256,3,0⟩,
  ⟨34393293834,8867029256,1,0⟩,
  ⟨34393293864,8867029256,1,0⟩,
  ⟨34393293866,8867029256,2,0⟩,
  ⟨34393358344,8867029256,(-1),0⟩,
  ⟨34393358346,8867029256,(-2),0⟩,
  ⟨34394341382,8867029256,2,0⟩,
  ⟨34394341384,8867029256,6,0⟩,
  ⟨34394341386,8867029256,2,0⟩,
  ⟨34394342408,8867029256,1,0⟩,
  ⟨34394342410,8867029256,2,0⟩,
  ⟨36507222022,8867029256,2,0⟩,
  ⟨36507222024,8867029256,6,0⟩,
  ⟨36507222026,8867029256,2,0⟩,
  ⟨36507223048,8867029256,1,0⟩,
  ⟨36507223050,8867029256,2,0⟩,
  ⟨36028797018963970,8867029256,1,0⟩,
  ⟨36028797018963972,8867029256,5,0⟩,
  ⟨36028797018963974,8867029256,4,0⟩,
  ⟨36028797018964004,8867029256,1,0⟩,
  ⟨36028797018964006,8867029256,4,0⟩,
  ⟨36028797018964008,8867029256,2,0⟩,
  ⟨36028797018964996,8867029256,1,0⟩,
  ⟨36028797018964998,8867029256,4,0⟩,
  ⟨36028797018965000,8867029256,2,0⟩,
  ⟨36028797018965030,8867029256,1,0⟩,
  ⟨36028797018965032,8867029256,3,0⟩,
  ⟨36028797019029510,8867029256,(-1),0⟩,
  ⟨36028797019029512,8867029256,(-3),0⟩,
  ⟨36028797020012548,8867029256,1,0⟩,
  ⟨36028797020012550,8867029256,4,0⟩,
  ⟨36028797020012552,8867029256,2,0⟩,
  ⟨36028797020013574,8867029256,1,0⟩,
  ⟨36028797020013576,8867029256,3,0⟩,
  ⟨36028797052518404,8867029256,1,0⟩,
  ⟨36028797052518406,8867029256,4,0⟩,
  ⟨36028797052518408,8867029256,2,0⟩,
  ⟨36028797052518438,8867029256,1,0⟩,
  ⟨36028797052518440,8867029256,3,0⟩,
  ⟨36028797052518442,8867029256,1,0⟩,
  ⟨36028797052519430,8867029256,1,0⟩,
  ⟨36028797052519432,8867029256,3,0⟩,
  ⟨36028797052519434,8867029256,1,0⟩,
  ⟨36028797052519464,8867029256,1,0⟩,
  ⟨36028797052519466,8867029256,2,0⟩,
  ⟨36028797052583944,8867029256,(-1),0⟩,
  ⟨36028797052583946,8867029256,(-2),0⟩,
  ⟨36028797053566982,8867029256,1,0⟩,
  ⟨36028797053566984,8867029256,3,0⟩,
  ⟨36028797053566986,8867029256,1,0⟩,
  ⟨36028797053568008,8867029256,1,0⟩,
  ⟨36028797053568010,8867029256,2,0⟩,
  ⟨36028799166447622,8867029256,1,0⟩,
  ⟨36028799166447624,8867029256,3,0⟩,
  ⟨36028799166447626,8867029256,1,0⟩,
  ⟨36028799166448648,8867029256,1,0⟩,
  ⟨36028799166448650,8867029256,2,0⟩,
  ⟨36028831378702340,8867029256,1,0⟩,
  ⟨36028831378702342,8867029256,4,0⟩,
  ⟨36028831378702344,8867029256,2,0⟩,
  ⟨36028831378702374,8867029256,1,0⟩,
  ⟨36028831378702376,8867029256,3,0⟩,
  ⟨36028831379750918,8867029256,1,0⟩,
  ⟨36028831379750920,8867029256,3,0⟩,
  ⟨36028831412256774,8867029256,1,0⟩,
  ⟨36028831412256776,8867029256,3,0⟩,
  ⟨36028831412256778,8867029256,1,0⟩,
  ⟨36028831412256808,8867029256,1,0⟩,
  ⟨36028831412256810,8867029256,2,0⟩,
  ⟨36028831413305352,8867029256,1,0⟩,
  ⟨36028831413305354,8867029256,2,0⟩,
  ⟨36028833526185992,8867029256,1,0⟩,
  ⟨36028833526185994,8867029256,2,0⟩,
  ⟨1152921504606846978,8867029256,1,0⟩,
  ⟨1152921504606846980,8867029256,6,0⟩,
  ⟨1152921504606846982,8867029256,8,0⟩,
  ⟨1152921504606846984,8867029256,2,0⟩,
  ⟨1152921504606847012,8867029256,1,0⟩,
  ⟨1152921504606847014,8867029256,5,0⟩,
  ⟨1152921504606847016,8867029256,5,0⟩,
  ⟨1152921504606847018,8867029256,1,0⟩,
  ⟨1152921504606848004,8867029256,1,0⟩,
  ⟨1152921504606848006,8867029256,5,0⟩,
  ⟨1152921504606848008,8867029256,5,0⟩,
  ⟨1152921504606848010,8867029256,1,0⟩,
  ⟨1152921504606848038,8867029256,1,0⟩,
  ⟨1152921504606848040,8867029256,4,0⟩,
  ⟨1152921504606848042,8867029256,2,0⟩,
  ⟨1152921504606912518,8867029256,(-1),0⟩,
  ⟨1152921504606912520,8867029256,(-4),0⟩,
  ⟨1152921504606912522,8867029256,(-2),0⟩,
  ⟨1152921504607895556,8867029256,1,0⟩,
  ⟨1152921504607895558,8867029256,5,0⟩,
  ⟨1152921504607895560,8867029256,5,0⟩,
  ⟨1152921504607895562,8867029256,1,0⟩,
  ⟨1152921504607896582,8867029256,1,0⟩,
  ⟨1152921504607896584,8867029256,4,0⟩,
  ⟨1152921504607896586,8867029256,2,0⟩,
  ⟨1152921504640401412,8867029256,1,0⟩,
  ⟨1152921504640401414,8867029256,5,0⟩,
  ⟨1152921504640401416,8867029256,5,0⟩,
  ⟨1152921504640401446,8867029256,1,0⟩,
  ⟨1152921504640401448,8867029256,4,0⟩,
  ⟨1152921504640401450,8867029256,3,0⟩,
  ⟨1152921504640402438,8867029256,1,0⟩,
  ⟨1152921504640402440,8867029256,4,0⟩,
  ⟨1152921504640402442,8867029256,3,0⟩,
  ⟨1152921504640402472,8867029256,1,0⟩,
  ⟨1152921504640402474,8867029256,3,0⟩,
  ⟨1152921504640402476,8867029256,1,0⟩,
  ⟨1152921504640466952,8867029256,(-1),0⟩,
  ⟨1152921504640466954,8867029256,(-3),0⟩,
  ⟨1152921504640466956,8867029256,(-1),0⟩,
  ⟨1152921504641449990,8867029256,1,0⟩,
  ⟨1152921504641449992,8867029256,4,0⟩,
  ⟨1152921504641449994,8867029256,3,0⟩,
  ⟨1152921504641451016,8867029256,1,0⟩,
  ⟨1152921504641451018,8867029256,3,0⟩,
  ⟨1152921504641451020,8867029256,1,0⟩,
  ⟨1152921506754330630,8867029256,1,0⟩,
  ⟨1152921506754330632,8867029256,4,0⟩,
  ⟨1152921506754330634,8867029256,3,0⟩,
  ⟨1152921506754331656,8867029256,1,0⟩,
  ⟨1152921506754331658,8867029256,3,0⟩,
  ⟨1152921506754331660,8867029256,1,0⟩,
  ⟨1152921538966585348,8867029256,2,0⟩,
  ⟨1152921538966585350,8867029256,10,0⟩,
  ⟨1152921538966585352,8867029256,9,0⟩,
  ⟨1152921538966585354,8867029256,1,0⟩,
  ⟨1152921538966585382,8867029256,2,0⟩,
  ⟨1152921538966585384,8867029256,8,0⟩,
  ⟨1152921538966585386,8867029256,4,0⟩,
  ⟨1152921538966586374,8867029256,1,0⟩,
  ⟨1152921538966586376,8867029256,4,0⟩,
  ⟨1152921538966586378,8867029256,2,0⟩,
  ⟨1152921538966586408,8867029256,1,0⟩,
  ⟨1152921538966586410,8867029256,3,0⟩,
  ⟨1152921538966650888,8867029256,(-1),0⟩,
  ⟨1152921538966650890,8867029256,(-3),0⟩,
  ⟨1152921538967633926,8867029256,2,0⟩,
  ⟨1152921538967633928,8867029256,8,0⟩,
  ⟨1152921538967633930,8867029256,4,0⟩,
  ⟨1152921538967634952,8867029256,1,0⟩,
  ⟨1152921538967634954,8867029256,3,0⟩,
  ⟨1152921539000139782,8867029256,2,0⟩,
  ⟨1152921539000139784,8867029256,8,0⟩,
  ⟨1152921539000139786,8867029256,5,0⟩,
  ⟨1152921539000139816,8867029256,2,0⟩,
  ⟨1152921539000139818,8867029256,6,0⟩,
  ⟨1152921539000139820,8867029256,2,0⟩,
  ⟨1152921539000140808,8867029256,1,0⟩,
  ⟨1152921539000140810,8867029256,3,0⟩,
  ⟨1152921539000140812,8867029256,1,0⟩,
  ⟨1152921539000140842,8867029256,1,0⟩,
  ⟨1152921539000140844,8867029256,2,0⟩,
  ⟨1152921539000205322,8867029256,(-1),0⟩,
  ⟨1152921539000205324,8867029256,(-2),0⟩,
  ⟨1152921539001188360,8867029256,2,0⟩,
  ⟨1152921539001188362,8867029256,6,0⟩,
  ⟨1152921539001188364,8867029256,2,0⟩,
  ⟨1152921539001189386,8867029256,1,0⟩,
  ⟨1152921539001189388,8867029256,2,0⟩,
  ⟨1152921541114069000,8867029256,2,0⟩,
  ⟨1152921541114069002,8867029256,6,0⟩,
  ⟨1152921541114069004,8867029256,2,0⟩,
  ⟨1152921541114070026,8867029256,1,0⟩,
  ⟨1152921541114070028,8867029256,2,0⟩,
  ⟨1188950301625810948,8867029256,1,0⟩,
  ⟨1188950301625810950,8867029256,5,0⟩,
  ⟨1188950301625810952,8867029256,4,0⟩,
  ⟨1188950301625810982,8867029256,1,0⟩,
  ⟨1188950301625810984,8867029256,4,0⟩,
  ⟨1188950301625810986,8867029256,2,0⟩,
  ⟨1188950301625811974,8867029256,1,0⟩,
  ⟨1188950301625811976,8867029256,4,0⟩,
  ⟨1188950301625811978,8867029256,2,0⟩,
  ⟨1188950301625812008,8867029256,1,0⟩,
  ⟨1188950301625812010,8867029256,3,0⟩,
  ⟨1188950301625876488,8867029256,(-1),0⟩,
  ⟨1188950301625876490,8867029256,(-3),0⟩,
  ⟨1188950301626859526,8867029256,1,0⟩,
  ⟨1188950301626859528,8867029256,4,0⟩,
  ⟨1188950301626859530,8867029256,2,0⟩,
  ⟨1188950301626860552,8867029256,1,0⟩,
  ⟨1188950301626860554,8867029256,3,0⟩,
  ⟨1188950301659365382,8867029256,1,0⟩,
  ⟨1188950301659365384,8867029256,4,0⟩,
  ⟨1188950301659365386,8867029256,2,0⟩,
  ⟨1188950301659365416,8867029256,1,0⟩,
  ⟨1188950301659365418,8867029256,3,0⟩,
  ⟨1188950301659365420,8867029256,1,0⟩,
  ⟨1188950301659366408,8867029256,1,0⟩,
  ⟨1188950301659366410,8867029256,3,0⟩,
  ⟨1188950301659366412,8867029256,1,0⟩,
  ⟨1188950301659366442,8867029256,1,0⟩,
  ⟨1188950301659366444,8867029256,2,0⟩,
  ⟨1188950301659430922,8867029256,(-1),0⟩,
  ⟨1188950301659430924,8867029256,(-2),0⟩,
  ⟨1188950301660413960,8867029256,1,0⟩,
  ⟨1188950301660413962,8867029256,3,0⟩,
  ⟨1188950301660413964,8867029256,1,0⟩,
  ⟨1188950301660414986,8867029256,1,0⟩,
  ⟨1188950301660414988,8867029256,2,0⟩,
  ⟨1188950303773294600,8867029256,1,0⟩,
  ⟨1188950303773294602,8867029256,3,0⟩,
  ⟨1188950303773294604,8867029256,1,0⟩,
  ⟨1188950303773295626,8867029256,1,0⟩,
  ⟨1188950303773295628,8867029256,2,0⟩,
  ⟨1188950335985549318,8867029256,1,0⟩,
  ⟨1188950335985549320,8867029256,4,0⟩,
  ⟨1188950335985549322,8867029256,2,0⟩,
  ⟨1188950335985549352,8867029256,1,0⟩,
  ⟨1188950335985549354,8867029256,3,0⟩,
  ⟨1188950335986597896,8867029256,1,0⟩,
  ⟨1188950335986597898,8867029256,3,0⟩,
  ⟨1188950336019103752,8867029256,1,0⟩,
  ⟨1188950336019103754,8867029256,3,0⟩,
  ⟨1188950336019103756,8867029256,1,0⟩,
  ⟨1188950336019103786,8867029256,1,0⟩,
  ⟨1188950336019103788,8867029256,2,0⟩,
  ⟨1188950336020152330,8867029256,1,0⟩,
  ⟨1188950336020152332,8867029256,2,0⟩,
  ⟨1188950338133032970,8867029256,1,0⟩,
  ⟨1188950338133032972,8867029256,2,0⟩,
  ⟨73786976294838206468,8867029256,1,0⟩,
  ⟨73786976294838206470,8867029256,5,0⟩,
  ⟨73786976294838206472,8867029256,4,0⟩,
  ⟨73786976294838206502,8867029256,1,0⟩,
  ⟨73786976294838206504,8867029256,4,0⟩,
  ⟨73786976294838206506,8867029256,2,0⟩,
  ⟨73786976294838207494,8867029256,1,0⟩,
  ⟨73786976294838207496,8867029256,4,0⟩,
  ⟨73786976294838207498,8867029256,2,0⟩,
  ⟨73786976294838207528,8867029256,1,0⟩,
  ⟨73786976294838207530,8867029256,3,0⟩,
  ⟨73786976294838272008,8867029256,(-1),0⟩,
  ⟨73786976294838272010,8867029256,(-3),0⟩,
  ⟨73786976294839255046,8867029256,1,0⟩,
  ⟨73786976294839255048,8867029256,4,0⟩,
  ⟨73786976294839255050,8867029256,2,0⟩,
  ⟨73786976294839256072,8867029256,1,0⟩,
  ⟨73786976294839256074,8867029256,3,0⟩,
  ⟨73786976294871760902,8867029256,1,0⟩,
  ⟨73786976294871760904,8867029256,4,0⟩,
  ⟨73786976294871760906,8867029256,2,0⟩,
  ⟨73786976294871760936,8867029256,1,0⟩,
  ⟨73786976294871760938,8867029256,3,0⟩,
  ⟨73786976294871760940,8867029256,1,0⟩,
  ⟨73786976294871761928,8867029256,1,0⟩,
  ⟨73786976294871761930,8867029256,3,0⟩,
  ⟨73786976294871761932,8867029256,1,0⟩,
  ⟨73786976294871761962,8867029256,1,0⟩,
  ⟨73786976294871761964,8867029256,2,0⟩,
  ⟨73786976294871826442,8867029256,(-1),0⟩,
  ⟨73786976294871826444,8867029256,(-2),0⟩,
  ⟨73786976294872809480,8867029256,1,0⟩,
  ⟨73786976294872809482,8867029256,3,0⟩,
  ⟨73786976294872809484,8867029256,1,0⟩,
  ⟨73786976294872810506,8867029256,1,0⟩,
  ⟨73786976294872810508,8867029256,2,0⟩,
  ⟨73786976296985690120,8867029256,1,0⟩,
  ⟨73786976296985690122,8867029256,3,0⟩,
  ⟨73786976296985690124,8867029256,1,0⟩,
  ⟨73786976296985691146,8867029256,1,0⟩,
  ⟨73786976296985691148,8867029256,2,0⟩,
  ⟨73786976329197944838,8867029256,1,0⟩,
  ⟨73786976329197944840,8867029256,4,0⟩,
  ⟨73786976329197944842,8867029256,2,0⟩,
  ⟨73786976329197944872,8867029256,1,0⟩,
  ⟨73786976329197944874,8867029256,3,0⟩,
  ⟨73786976329198993416,8867029256,1,0⟩,
  ⟨73786976329198993418,8867029256,3,0⟩,
  ⟨73786976329231499272,8867029256,1,0⟩,
  ⟨73786976329231499274,8867029256,3,0⟩,
  ⟨73786976329231499276,8867029256,1,0⟩,
  ⟨73786976329231499306,8867029256,1,0⟩,
  ⟨73786976329231499308,8867029256,2,0⟩,
  ⟨73786976329232547850,8867029256,1,0⟩,
  ⟨73786976329232547852,8867029256,2,0⟩,
  ⟨73786976331345428490,8867029256,1,0⟩,
  ⟨73786976331345428492,8867029256,2,0⟩,
  ⟨37778931862957161709570,8867029256,1,0⟩,
  ⟨37778931862957161709572,8867029256,6,0⟩,
  ⟨37778931862957161709574,8867029256,8,0⟩,
  ⟨37778931862957161709576,8867029256,2,0⟩,
  ⟨37778931862957161709604,8867029256,1,0⟩,
  ⟨37778931862957161709606,8867029256,5,0⟩,
  ⟨37778931862957161709608,8867029256,5,0⟩,
  ⟨37778931862957161709610,8867029256,1,0⟩,
  ⟨37778931862957161710596,8867029256,1,0⟩,
  ⟨37778931862957161710598,8867029256,5,0⟩,
  ⟨37778931862957161710600,8867029256,5,0⟩,
  ⟨37778931862957161710602,8867029256,1,0⟩,
  ⟨37778931862957161710630,8867029256,1,0⟩,
  ⟨37778931862957161710632,8867029256,4,0⟩,
  ⟨37778931862957161710634,8867029256,2,0⟩,
  ⟨37778931862957161775110,8867029256,(-1),0⟩,
  ⟨37778931862957161775112,8867029256,(-4),0⟩,
  ⟨37778931862957161775114,8867029256,(-2),0⟩,
  ⟨37778931862957162758148,8867029256,1,0⟩,
  ⟨37778931862957162758150,8867029256,5,0⟩,
  ⟨37778931862957162758152,8867029256,5,0⟩,
  ⟨37778931862957162758154,8867029256,1,0⟩,
  ⟨37778931862957162759174,8867029256,1,0⟩,
  ⟨37778931862957162759176,8867029256,4,0⟩,
  ⟨37778931862957162759178,8867029256,2,0⟩,
  ⟨37778931862957195264004,8867029256,1,0⟩,
  ⟨37778931862957195264006,8867029256,5,0⟩,
  ⟨37778931862957195264008,8867029256,5,0⟩,
  ⟨37778931862957195264038,8867029256,1,0⟩,
  ⟨37778931862957195264040,8867029256,4,0⟩,
  ⟨37778931862957195264042,8867029256,3,0⟩,
  ⟨37778931862957195265030,8867029256,1,0⟩,
  ⟨37778931862957195265032,8867029256,4,0⟩,
  ⟨37778931862957195265034,8867029256,3,0⟩,
  ⟨37778931862957195265064,8867029256,1,0⟩,
  ⟨37778931862957195265066,8867029256,3,0⟩,
  ⟨37778931862957195265068,8867029256,1,0⟩,
  ⟨37778931862957195329544,8867029256,(-1),0⟩,
  ⟨37778931862957195329546,8867029256,(-3),0⟩,
  ⟨37778931862957195329548,8867029256,(-1),0⟩,
  ⟨37778931862957196312582,8867029256,1,0⟩,
  ⟨37778931862957196312584,8867029256,4,0⟩,
  ⟨37778931862957196312586,8867029256,3,0⟩,
  ⟨37778931862957196313608,8867029256,1,0⟩,
  ⟨37778931862957196313610,8867029256,3,0⟩,
  ⟨37778931862957196313612,8867029256,1,0⟩,
  ⟨37778931862959309193222,8867029256,1,0⟩,
  ⟨37778931862959309193224,8867029256,4,0⟩,
  ⟨37778931862959309193226,8867029256,3,0⟩,
  ⟨37778931862959309194248,8867029256,1,0⟩,
  ⟨37778931862959309194250,8867029256,3,0⟩,
  ⟨37778931862959309194252,8867029256,1,0⟩,
  ⟨37778931862991521447940,8867029256,2,0⟩,
  ⟨37778931862991521447942,8867029256,10,0⟩,
  ⟨37778931862991521447944,8867029256,9,0⟩,
  ⟨37778931862991521447946,8867029256,1,0⟩,
  ⟨37778931862991521447974,8867029256,2,0⟩,
  ⟨37778931862991521447976,8867029256,8,0⟩,
  ⟨37778931862991521447978,8867029256,4,0⟩,
  ⟨37778931862991521448966,8867029256,1,0⟩,
  ⟨37778931862991521448968,8867029256,4,0⟩,
  ⟨37778931862991521448970,8867029256,2,0⟩,
  ⟨37778931862991521449000,8867029256,1,0⟩,
  ⟨37778931862991521449002,8867029256,3,0⟩,
  ⟨37778931862991521513480,8867029256,(-1),0⟩,
  ⟨37778931862991521513482,8867029256,(-3),0⟩,
  ⟨37778931862991522496518,8867029256,2,0⟩,
  ⟨37778931862991522496520,8867029256,8,0⟩,
  ⟨37778931862991522496522,8867029256,4,0⟩,
  ⟨37778931862991522497544,8867029256,1,0⟩,
  ⟨37778931862991522497546,8867029256,3,0⟩,
  ⟨37778931862991555002374,8867029256,2,0⟩,
  ⟨37778931862991555002376,8867029256,8,0⟩,
  ⟨37778931862991555002378,8867029256,5,0⟩,
  ⟨37778931862991555002408,8867029256,2,0⟩,
  ⟨37778931862991555002410,8867029256,6,0⟩,
  ⟨37778931862991555002412,8867029256,2,0⟩,
  ⟨37778931862991555003400,8867029256,1,0⟩,
  ⟨37778931862991555003402,8867029256,3,0⟩,
  ⟨37778931862991555003404,8867029256,1,0⟩,
  ⟨37778931862991555003434,8867029256,1,0⟩,
  ⟨37778931862991555003436,8867029256,2,0⟩,
  ⟨37778931862991555067914,8867029256,(-1),0⟩,
  ⟨37778931862991555067916,8867029256,(-2),0⟩,
  ⟨37778931862991556050952,8867029256,2,0⟩,
  ⟨37778931862991556050954,8867029256,6,0⟩,
  ⟨37778931862991556050956,8867029256,2,0⟩,
  ⟨37778931862991556051978,8867029256,1,0⟩,
  ⟨37778931862991556051980,8867029256,2,0⟩,
  ⟨37778931862993668931592,8867029256,2,0⟩,
  ⟨37778931862993668931594,8867029256,6,0⟩,
  ⟨37778931862993668931596,8867029256,2,0⟩,
  ⟨37778931862993668932618,8867029256,1,0⟩,
  ⟨37778931862993668932620,8867029256,2,0⟩,
  ⟨37778967891754180673540,8867029256,1,0⟩,
  ⟨37778967891754180673542,8867029256,5,0⟩,
  ⟨37778967891754180673544,8867029256,4,0⟩,
  ⟨37778967891754180673574,8867029256,1,0⟩,
  ⟨37778967891754180673576,8867029256,4,0⟩,
  ⟨37778967891754180673578,8867029256,2,0⟩,
  ⟨37778967891754180674566,8867029256,1,0⟩,
  ⟨37778967891754180674568,8867029256,4,0⟩,
  ⟨37778967891754180674570,8867029256,2,0⟩,
  ⟨37778967891754180674600,8867029256,1,0⟩,
  ⟨37778967891754180674602,8867029256,3,0⟩,
  ⟨37778967891754180739080,8867029256,(-1),0⟩,
  ⟨37778967891754180739082,8867029256,(-3),0⟩,
  ⟨37778967891754181722118,8867029256,1,0⟩,
  ⟨37778967891754181722120,8867029256,4,0⟩,
  ⟨37778967891754181722122,8867029256,2,0⟩,
  ⟨37778967891754181723144,8867029256,1,0⟩,
  ⟨37778967891754181723146,8867029256,3,0⟩,
  ⟨37778967891754214227974,8867029256,1,0⟩,
  ⟨37778967891754214227976,8867029256,4,0⟩,
  ⟨37778967891754214227978,8867029256,2,0⟩,
  ⟨37778967891754214228008,8867029256,1,0⟩,
  ⟨37778967891754214228010,8867029256,3,0⟩,
  ⟨37778967891754214228012,8867029256,1,0⟩,
  ⟨37778967891754214229000,8867029256,1,0⟩,
  ⟨37778967891754214229002,8867029256,3,0⟩,
  ⟨37778967891754214229004,8867029256,1,0⟩,
  ⟨37778967891754214229034,8867029256,1,0⟩,
  ⟨37778967891754214229036,8867029256,2,0⟩,
  ⟨37778967891754214293514,8867029256,(-1),0⟩,
  ⟨37778967891754214293516,8867029256,(-2),0⟩,
  ⟨37778967891754215276552,8867029256,1,0⟩,
  ⟨37778967891754215276554,8867029256,3,0⟩,
  ⟨37778967891754215276556,8867029256,1,0⟩,
  ⟨37778967891754215277578,8867029256,1,0⟩,
  ⟨37778967891754215277580,8867029256,2,0⟩,
  ⟨37778967891756328157192,8867029256,1,0⟩,
  ⟨37778967891756328157194,8867029256,3,0⟩,
  ⟨37778967891756328157196,8867029256,1,0⟩,
  ⟨37778967891756328158218,8867029256,1,0⟩,
  ⟨37778967891756328158220,8867029256,2,0⟩,
  ⟨37778967891788540411910,8867029256,1,0⟩,
  ⟨37778967891788540411912,8867029256,4,0⟩,
  ⟨37778967891788540411914,8867029256,2,0⟩,
  ⟨37778967891788540411944,8867029256,1,0⟩,
  ⟨37778967891788540411946,8867029256,3,0⟩,
  ⟨37778967891788541460488,8867029256,1,0⟩,
  ⟨37778967891788541460490,8867029256,3,0⟩,
  ⟨37778967891788573966344,8867029256,1,0⟩,
  ⟨37778967891788573966346,8867029256,3,0⟩,
  ⟨37778967891788573966348,8867029256,1,0⟩,
  ⟨37778967891788573966378,8867029256,1,0⟩,
  ⟨37778967891788573966380,8867029256,2,0⟩,
  ⟨37778967891788575014922,8867029256,1,0⟩,
  ⟨37778967891788575014924,8867029256,2,0⟩,
  ⟨37778967891790687895562,8867029256,1,0⟩,
  ⟨37778967891790687895564,8867029256,2,0⟩,
  ⟨32772,8867029257,1,0⟩,
  ⟨32774,8867029257,3,0⟩,
  ⟨32776,8867029257,1,0⟩,
  ⟨33587206,8867029257,1,0⟩,
  ⟨33587208,8867029257,2,0⟩,
  ⟨34359771142,8867029257,1,0⟩,
  ⟨34359771144,8867029257,2,0⟩,
  ⟨34393325576,8867029257,1,0⟩,
  ⟨34393325578,8867029257,1,0⟩,
  ⟨36028797018996742,8867029257,1,0⟩,
  ⟨36028797018996744,8867029257,2,0⟩,
  ⟨36028797052551176,8867029257,1,0⟩,
  ⟨36028797052551178,8867029257,1,0⟩,
  ⟨1152921504606879750,8867029257,1,0⟩,
  ⟨1152921504606879752,8867029257,3,0⟩,
  ⟨1152921504606879754,8867029257,1,0⟩,
  ⟨1152921504640434184,8867029257,1,0⟩,
  ⟨1152921504640434186,8867029257,2,0⟩,
  ⟨1152921538966618120,8867029257,1,0⟩,
  ⟨1152921538966618122,8867029257,2,0⟩,
  ⟨1152921539000172554,8867029257,1,0⟩,
  ⟨1152921539000172556,8867029257,1,0⟩,
  ⟨1188950301625843720,8867029257,1,0⟩,
  ⟨1188950301625843722,8867029257,2,0⟩,
  ⟨1188950301659398154,8867029257,1,0⟩,
  ⟨1188950301659398156,8867029257,1,0⟩,
  ⟨73786976294838239240,8867029257,1,0⟩,
  ⟨73786976294838239242,8867029257,2,0⟩,
  ⟨73786976294871793674,8867029257,1,0⟩,
  ⟨73786976294871793676,8867029257,1,0⟩,
  ⟨37778931862957161742342,8867029257,1,0⟩,
  ⟨37778931862957161742344,8867029257,3,0⟩,
  ⟨37778931862957161742346,8867029257,1,0⟩,
  ⟨37778931862957195296776,8867029257,1,0⟩,
  ⟨37778931862957195296778,8867029257,2,0⟩,
  ⟨37778931862991521480712,8867029257,1,0⟩,
  ⟨37778931862991521480714,8867029257,2,0⟩,
  ⟨37778931862991555035146,8867029257,1,0⟩,
  ⟨37778931862991555035148,8867029257,1,0⟩,
  ⟨37778967891754180706312,8867029257,1,0⟩,
  ⟨37778967891754180706314,8867029257,2,0⟩,
  ⟨37778967891754214260746,8867029257,1,0⟩,
  ⟨37778967891754214260748,8867029257,1,0⟩,
  ⟨1073774599,8867029287,1,0⟩,
  ⟨1073774601,8867029287,1,0⟩,
  ⟨35433512969,8867029287,1,0⟩,
  ⟨36028798092738569,8867029287,1,0⟩,
  ⟨1152921505680621577,8867029287,1,0⟩,
  ⟨1152921505680621579,8867029287,1,0⟩,
  ⟨1152921540040359947,8867029287,1,0⟩,
  ⟨1188950302699585547,8867029287,1,0⟩,
  ⟨73786976295911981067,8867029287,1,0⟩,
  ⟨37778931862958235484169,8867029287,1,0⟩,
  ⟨37778931862958235484171,8867029287,1,0⟩,
  ⟨37778931862992595222539,8867029287,1,0⟩,
  ⟨37778967891755254448139,8867029287,1,0⟩,
  ⟨1073741829,8867029288,1,0⟩,
  ⟨1073741831,8867029288,1,0⟩,
  ⟨1073742855,8867029288,1,0⟩,
  ⟨1073742857,8867029288,1,0⟩,
  ⟨35433480199,8867029288,2,0⟩,
  ⟨35433480201,8867029288,1,0⟩,
  ⟨35433481225,8867029288,1,0⟩,
  ⟨36028798092705799,8867029288,1,0⟩,
  ⟨36028798092706825,8867029288,1,0⟩,
  ⟨36028832452444169,8867029288,1,0⟩,
  ⟨1152921505680588807,8867029288,1,0⟩,
  ⟨1152921505680588809,8867029288,1,0⟩,
  ⟨1152921505680589833,8867029288,1,0⟩,
  ⟨1152921505680589835,8867029288,1,0⟩,
  ⟨1152921540040327177,8867029288,2,0⟩,
  ⟨1152921540040327179,8867029288,1,0⟩,
  ⟨1152921540040328203,8867029288,1,0⟩,
  ⟨1188950302699552777,8867029288,1,0⟩,
  ⟨1188950302699553803,8867029288,1,0⟩,
  ⟨1188950337059291147,8867029288,1,0⟩,
  ⟨73786976295911948297,8867029288,1,0⟩,
  ⟨73786976295911949323,8867029288,1,0⟩,
  ⟨73786976330271686667,8867029288,1,0⟩,
  ⟨37778931862958235451399,8867029288,1,0⟩,
  ⟨37778931862958235451401,8867029288,1,0⟩,
  ⟨37778931862958235452425,8867029288,1,0⟩,
  ⟨37778931862958235452427,8867029288,1,0⟩,
  ⟨37778931862992595189769,8867029288,2,0⟩,
  ⟨37778931862992595189771,8867029288,1,0⟩,
  ⟨37778931862992595190795,8867029288,1,0⟩,
  ⟨37778967891755254415369,8867029288,1,0⟩,
  ⟨37778967891755254416395,8867029288,1,0⟩,
  ⟨37778967891789614153739,8867029288,1,0⟩,
  ⟨35433480201,8867030248,1,0⟩,
  ⟨1152921540040327179,8867030248,1,0⟩,
  ⟨37778931862992595189771,8867030248,1,0⟩,
  ⟨35433512969,8867030249,(-1),0⟩,
  ⟨1152921540040359947,8867030249,(-1),0⟩,
  ⟨37778931862992595222539,8867030249,(-1),0⟩,
  ⟨34359738374,8867030280,1,0⟩,
  ⟨34359738408,8867030280,1,0⟩,
  ⟨34360786952,8867030280,1,0⟩,
  ⟨34393292808,8867030280,1,0⟩,
  ⟨34393292842,8867030280,1,0⟩,
  ⟨34394341386,8867030280,1,0⟩,
  ⟨36507222026,8867030280,1,0⟩,
  ⟨1152921538966585352,8867030280,1,0⟩,
  ⟨1152921538966585386,8867030280,1,0⟩,
  ⟨1152921538967633930,8867030280,1,0⟩,
  ⟨1152921539000139786,8867030280,1,0⟩,
  ⟨1152921539000139820,8867030280,1,0⟩,
  ⟨1152921539001188364,8867030280,1,0⟩,
  ⟨1152921541114069004,8867030280,1,0⟩,
  ⟨37778931862991521447944,8867030280,1,0⟩,
  ⟨37778931862991521447978,8867030280,1,0⟩,
  ⟨37778931862991522496522,8867030280,1,0⟩,
  ⟨37778931862991555002378,8867030280,1,0⟩,
  ⟨37778931862991555002412,8867030280,1,0⟩,
  ⟨37778931862991556050956,8867030280,1,0⟩,
  ⟨37778931862993668931596,8867030280,1,0⟩,
  ⟨34359771144,8867030281,1,0⟩,
  ⟨34393325578,8867030281,1,0⟩,
  ⟨1152921538966618122,8867030281,1,0⟩,
  ⟨1152921539000172556,8867030281,1,0⟩,
  ⟨37778931862991521480714,8867030281,1,0⟩,
  ⟨37778931862991555035148,8867030281,1,0⟩],[0, 0, 0, 0, 0, 0, 31, 30],false⟩
def pathASecondSlackPureMemoNode41 : PureFullMemoNode := ⟨[0, 1, 2, 3, 5, 6, 8, 9, 11],[0, 1, 2, 3, 5, 6, 8, 9, 11],[⟨36893488181778874379,9941852456,1,0⟩,
  ⟨36893488181812428813,9941852456,1,0⟩,
  ⟨36893488181778841609,9941852457,1,0⟩,
  ⟨36893488181778841643,9941852457,1,0⟩,
  ⟨36893488181779890187,9941852457,1,0⟩,
  ⟨36893488181812396043,9941852457,1,0⟩,
  ⟨36893488181812396077,9941852457,1,0⟩,
  ⟨36893488181813444621,9941852457,1,0⟩,
  ⟨36893488183926325261,9941852457,1,0⟩,
  ⟨36893488182852616204,9941852488,(-1),0⟩,
  ⟨36893488182852583436,9941852489,1,0⟩,
  ⟨36893488148492845066,9941853449,1,0⟩,
  ⟨36893488148492846092,9941853449,1,0⟩,
  ⟨36893488182852583436,9941853449,1,0⟩,
  ⟨36893488148492877836,9941853450,1,0⟩,
  ⟨36893488147419136009,9941853480,1,0⟩,
  ⟨36893488147419136011,9941853480,1,0⟩,
  ⟨36893488147452690443,9941853480,1,0⟩,
  ⟨36893488147419103237,9941853481,1,0⟩,
  ⟨36893488147419103239,9941853481,4,0⟩,
  ⟨36893488147419103241,9941853481,2,0⟩,
  ⟨36893488147419103271,9941853481,1,0⟩,
  ⟨36893488147419103273,9941853481,3,0⟩,
  ⟨36893488147419103275,9941853481,1,0⟩,
  ⟨36893488147419104263,9941853481,1,0⟩,
  ⟨36893488147419104265,9941853481,3,0⟩,
  ⟨36893488147419104267,9941853481,1,0⟩,
  ⟨36893488147419104297,9941853481,1,0⟩,
  ⟨36893488147419104299,9941853481,2,0⟩,
  ⟨36893488147419168777,9941853481,(-1),0⟩,
  ⟨36893488147419168779,9941853481,(-2),0⟩,
  ⟨36893488147420151815,9941853481,1,0⟩,
  ⟨36893488147420151817,9941853481,3,0⟩,
  ⟨36893488147420151819,9941853481,1,0⟩,
  ⟨36893488147420152841,9941853481,1,0⟩,
  ⟨36893488147420152843,9941853481,2,0⟩,
  ⟨36893488147452657671,9941853481,1,0⟩,
  ⟨36893488147452657673,9941853481,3,0⟩,
  ⟨36893488147452657705,9941853481,1,0⟩,
  ⟨36893488147452657707,9941853481,2,0⟩,
  ⟨36893488147452658697,9941853481,1,0⟩,
  ⟨36893488147452658699,9941853481,2,0⟩,
  ⟨36893488147452658731,9941853481,1,0⟩,
  ⟨36893488147452658733,9941853481,1,0⟩,
  ⟨36893488147452723211,9941853481,(-1),0⟩,
  ⟨36893488147452723213,9941853481,(-1),0⟩,
  ⟨36893488147453706249,9941853481,1,0⟩,
  ⟨36893488147453706251,9941853481,2,0⟩,
  ⟨36893488147453707275,9941853481,1,0⟩,
  ⟨36893488147453707277,9941853481,1,0⟩,
  ⟨36893488149566586889,9941853481,1,0⟩,
  ⟨36893488149566586891,9941853481,2,0⟩,
  ⟨36893488149566587915,9941853481,1,0⟩,
  ⟨36893488149566587917,9941853481,1,0⟩,
  ⟨36893488181778841607,9941853481,1,0⟩,
  ⟨36893488181778841609,9941853481,3,0⟩,
  ⟨36893488181778841611,9941853481,1,0⟩,
  ⟨36893488181778841641,9941853481,1,0⟩,
  ⟨36893488181778841643,9941853481,2,0⟩,
  ⟨36893488181779890185,9941853481,1,0⟩,
  ⟨36893488181779890187,9941853481,2,0⟩,
  ⟨36893488181812396041,9941853481,1,0⟩,
  ⟨36893488181812396043,9941853481,2,0⟩,
  ⟨36893488181812396075,9941853481,1,0⟩,
  ⟨36893488181812396077,9941853481,1,0⟩,
  ⟨36893488181813444619,9941853481,1,0⟩,
  ⟨36893488181813444621,9941853481,1,0⟩,
  ⟨36893488183926325259,9941853481,1,0⟩,
  ⟨36893488183926325261,9941853481,1,0⟩,
  ⟨36893488147419136009,9941853482,1,0⟩,
  ⟨36893488147419136011,9941853482,1,0⟩,
  ⟨36893488147452690443,9941853482,1,0⟩,
  ⟨36893488148492877836,9941853512,1,0⟩,
  ⟨36893488148492845066,9941853513,1,0⟩,
  ⟨36893488148492846092,9941853513,1,0⟩,
  ⟨36893488182852583436,9941853513,1,0⟩,
  ⟨34359771144,9975406888,1,0⟩,
  ⟨34359771146,9975406888,1,0⟩,
  ⟨34393325578,9975406888,1,0⟩,
  ⟨34393325580,9975406888,1,0⟩,
  ⟨1152921538966618122,9975406888,1,0⟩,
  ⟨1152921539000172556,9975406888,1,0⟩,
  ⟨37778931862991521480714,9975406888,1,0⟩,
  ⟨37778931862991555035148,9975406888,1,0⟩,
  ⟨34359738374,9975406889,1,0⟩,
  ⟨34359738376,9975406889,1,0⟩,
  ⟨34359738408,9975406889,1,0⟩,
  ⟨34359738410,9975406889,1,0⟩,
  ⟨34360786952,9975406889,1,0⟩,
  ⟨34360786954,9975406889,1,0⟩,
  ⟨34393292808,9975406889,1,0⟩,
  ⟨34393292810,9975406889,1,0⟩,
  ⟨34393292842,9975406889,1,0⟩,
  ⟨34393292844,9975406889,1,0⟩,
  ⟨34394341386,9975406889,1,0⟩,
  ⟨34394341388,9975406889,1,0⟩,
  ⟨36507222026,9975406889,1,0⟩,
  ⟨36507222028,9975406889,1,0⟩,
  ⟨1152921538966585352,9975406889,1,0⟩,
  ⟨1152921538966585386,9975406889,1,0⟩,
  ⟨1152921538967633930,9975406889,1,0⟩,
  ⟨1152921539000139786,9975406889,1,0⟩,
  ⟨1152921539000139820,9975406889,1,0⟩,
  ⟨1152921539001188364,9975406889,1,0⟩,
  ⟨1152921541114069004,9975406889,1,0⟩,
  ⟨37778931862991521447944,9975406889,1,0⟩,
  ⟨37778931862991521447978,9975406889,1,0⟩,
  ⟨37778931862991522496522,9975406889,1,0⟩,
  ⟨37778931862991555002378,9975406889,1,0⟩,
  ⟨37778931862991555002412,9975406889,1,0⟩,
  ⟨37778931862991556050956,9975406889,1,0⟩,
  ⟨37778931862993668931596,9975406889,1,0⟩,
  ⟨35433512969,9975406920,(-1),0⟩,
  ⟨35433512971,9975406920,(-1),0⟩,
  ⟨1152921540040359947,9975406920,(-1),0⟩,
  ⟨37778931862992595222539,9975406920,(-1),0⟩,
  ⟨35433480201,9975406921,1,0⟩,
  ⟨35433480203,9975406921,1,0⟩,
  ⟨1152921540040327179,9975406921,1,0⟩,
  ⟨37778931862992595189771,9975406921,1,0⟩,
  ⟨1073741829,9975407881,1,0⟩,
  ⟨1073741831,9975407881,3,0⟩,
  ⟨1073741833,9975407881,1,0⟩,
  ⟨1073742855,9975407881,1,0⟩,
  ⟨1073742857,9975407881,3,0⟩,
  ⟨1073742859,9975407881,1,0⟩,
  ⟨35433480199,9975407881,2,0⟩,
  ⟨35433480201,9975407881,5,0⟩,
  ⟨35433480203,9975407881,1,0⟩,
  ⟨35433481225,9975407881,1,0⟩,
  ⟨35433481227,9975407881,2,0⟩,
  ⟨36028798092705799,9975407881,1,0⟩,
  ⟨36028798092705801,9975407881,2,0⟩,
  ⟨36028798092706825,9975407881,1,0⟩,
  ⟨36028798092706827,9975407881,2,0⟩,
  ⟨36028832452444169,9975407881,1,0⟩,
  ⟨36028832452444171,9975407881,2,0⟩,
  ⟨1152921505680588807,9975407881,1,0⟩,
  ⟨1152921505680588809,9975407881,2,0⟩,
  ⟨1152921505680589833,9975407881,1,0⟩,
  ⟨1152921505680589835,9975407881,2,0⟩,
  ⟨1152921540040327177,9975407881,2,0⟩,
  ⟨1152921540040327179,9975407881,3,0⟩,
  ⟨1152921540040328203,9975407881,1,0⟩,
  ⟨1152921540040328205,9975407881,1,0⟩,
  ⟨1188950302699552777,9975407881,1,0⟩,
  ⟨1188950302699552779,9975407881,1,0⟩,
  ⟨1188950302699553803,9975407881,1,0⟩,
  ⟨1188950302699553805,9975407881,1,0⟩,
  ⟨1188950337059291147,9975407881,1,0⟩,
  ⟨1188950337059291149,9975407881,1,0⟩,
  ⟨73786976295911948297,9975407881,1,0⟩,
  ⟨73786976295911948299,9975407881,1,0⟩,
  ⟨73786976295911949323,9975407881,1,0⟩,
  ⟨73786976295911949325,9975407881,1,0⟩,
  ⟨73786976330271686667,9975407881,1,0⟩,
  ⟨73786976330271686669,9975407881,1,0⟩,
  ⟨37778931862958235451399,9975407881,1,0⟩,
  ⟨37778931862958235451401,9975407881,2,0⟩,
  ⟨37778931862958235452425,9975407881,1,0⟩,
  ⟨37778931862958235452427,9975407881,2,0⟩,
  ⟨37778931862992595189769,9975407881,2,0⟩,
  ⟨37778931862992595189771,9975407881,3,0⟩,
  ⟨37778931862992595190795,9975407881,1,0⟩,
  ⟨37778931862992595190797,9975407881,1,0⟩,
  ⟨37778967891755254415369,9975407881,1,0⟩,
  ⟨37778967891755254415371,9975407881,1,0⟩,
  ⟨37778967891755254416395,9975407881,1,0⟩,
  ⟨37778967891755254416397,9975407881,1,0⟩,
  ⟨37778967891789614153739,9975407881,1,0⟩,
  ⟨37778967891789614153741,9975407881,1,0⟩,
  ⟨1073774599,9975407882,1,0⟩,
  ⟨1073774601,9975407882,3,0⟩,
  ⟨1073774603,9975407882,1,0⟩,
  ⟨35433512969,9975407882,1,0⟩,
  ⟨35433512971,9975407882,2,0⟩,
  ⟨36028798092738569,9975407882,1,0⟩,
  ⟨36028798092738571,9975407882,2,0⟩,
  ⟨1152921505680621577,9975407882,1,0⟩,
  ⟨1152921505680621579,9975407882,2,0⟩,
  ⟨1152921540040359947,9975407882,1,0⟩,
  ⟨1152921540040359949,9975407882,1,0⟩,
  ⟨1188950302699585547,9975407882,1,0⟩,
  ⟨1188950302699585549,9975407882,1,0⟩,
  ⟨73786976295911981067,9975407882,1,0⟩,
  ⟨73786976295911981069,9975407882,1,0⟩,
  ⟨37778931862958235484169,9975407882,1,0⟩,
  ⟨37778931862958235484171,9975407882,2,0⟩,
  ⟨37778931862992595222539,9975407882,1,0⟩,
  ⟨37778931862992595222541,9975407882,1,0⟩,
  ⟨37778967891755254448139,9975407882,1,0⟩,
  ⟨37778967891755254448141,9975407882,1,0⟩,
  ⟨32772,9975407912,1,0⟩,
  ⟨32774,9975407912,5,0⟩,
  ⟨32776,9975407912,5,0⟩,
  ⟨32778,9975407912,1,0⟩,
  ⟨33587206,9975407912,1,0⟩,
  ⟨33587208,9975407912,4,0⟩,
  ⟨33587210,9975407912,2,0⟩,
  ⟨34359771142,9975407912,1,0⟩,
  ⟨34359771144,9975407912,4,0⟩,
  ⟨34359771146,9975407912,3,0⟩,
  ⟨34393325576,9975407912,1,0⟩,
  ⟨34393325578,9975407912,3,0⟩,
  ⟨34393325580,9975407912,1,0⟩,
  ⟨36028797018996742,9975407912,1,0⟩,
  ⟨36028797018996744,9975407912,4,0⟩,
  ⟨36028797018996746,9975407912,3,0⟩,
  ⟨36028797052551176,9975407912,1,0⟩,
  ⟨36028797052551178,9975407912,3,0⟩,
  ⟨36028797052551180,9975407912,1,0⟩,
  ⟨1152921504606879750,9975407912,1,0⟩,
  ⟨1152921504606879752,9975407912,4,0⟩,
  ⟨1152921504606879754,9975407912,2,0⟩,
  ⟨1152921504640434184,9975407912,1,0⟩,
  ⟨1152921504640434186,9975407912,3,0⟩,
  ⟨1152921538966618120,9975407912,1,0⟩,
  ⟨1152921538966618122,9975407912,3,0⟩,
  ⟨1152921538966618124,9975407912,1,0⟩,
  ⟨1152921539000172554,9975407912,1,0⟩,
  ⟨1152921539000172556,9975407912,2,0⟩,
  ⟨1188950301625843720,9975407912,1,0⟩,
  ⟨1188950301625843722,9975407912,3,0⟩,
  ⟨1188950301625843724,9975407912,1,0⟩,
  ⟨1188950301659398154,9975407912,1,0⟩,
  ⟨1188950301659398156,9975407912,2,0⟩,
  ⟨73786976294838239240,9975407912,1,0⟩,
  ⟨73786976294838239242,9975407912,3,0⟩,
  ⟨73786976294838239244,9975407912,1,0⟩,
  ⟨73786976294871793674,9975407912,1,0⟩,
  ⟨73786976294871793676,9975407912,2,0⟩,
  ⟨37778931862957161742342,9975407912,1,0⟩,
  ⟨37778931862957161742344,9975407912,4,0⟩,
  ⟨37778931862957161742346,9975407912,2,0⟩,
  ⟨37778931862957195296776,9975407912,1,0⟩,
  ⟨37778931862957195296778,9975407912,3,0⟩,
  ⟨37778931862991521480712,9975407912,1,0⟩,
  ⟨37778931862991521480714,9975407912,3,0⟩,
  ⟨37778931862991521480716,9975407912,1,0⟩,
  ⟨37778931862991555035146,9975407912,1,0⟩,
  ⟨37778931862991555035148,9975407912,2,0⟩,
  ⟨37778967891754180706312,9975407912,1,0⟩,
  ⟨37778967891754180706314,9975407912,3,0⟩,
  ⟨37778967891754180706316,9975407912,1,0⟩,
  ⟨37778967891754214260746,9975407912,1,0⟩,
  ⟨37778967891754214260748,9975407912,2,0⟩,
  ⟨0,9975407913,1,0⟩,
  ⟨2,9975407913,8,0⟩,
  ⟨4,9975407913,18,0⟩,
  ⟨6,9975407913,12,0⟩,
  ⟨8,9975407913,2,0⟩,
  ⟨34,9975407913,1,0⟩,
  ⟨36,9975407913,7,0⟩,
  ⟨38,9975407913,13,0⟩,
  ⟨40,9975407913,7,0⟩,
  ⟨42,9975407913,1,0⟩,
  ⟨1026,9975407913,1,0⟩,
  ⟨1028,9975407913,7,0⟩,
  ⟨1030,9975407913,13,0⟩,
  ⟨1032,9975407913,7,0⟩,
  ⟨1034,9975407913,1,0⟩,
  ⟨1060,9975407913,1,0⟩,
  ⟨1062,9975407913,6,0⟩,
  ⟨1064,9975407913,8,0⟩,
  ⟨1066,9975407913,2,0⟩,
  ⟨65540,9975407913,(-1),0⟩,
  ⟨65542,9975407913,(-6),0⟩,
  ⟨65544,9975407913,(-8),0⟩,
  ⟨65546,9975407913,(-2),0⟩,
  ⟨1048578,9975407913,1,0⟩,
  ⟨1048580,9975407913,7,0⟩,
  ⟨1048582,9975407913,13,0⟩,
  ⟨1048584,9975407913,7,0⟩,
  ⟨1048586,9975407913,1,0⟩,
  ⟨1049604,9975407913,1,0⟩,
  ⟨1049606,9975407913,6,0⟩,
  ⟨1049608,9975407913,8,0⟩,
  ⟨1049610,9975407913,2,0⟩,
  ⟨33554434,9975407913,1,0⟩,
  ⟨33554436,9975407913,7,0⟩,
  ⟨33554438,9975407913,13,0⟩,
  ⟨33554440,9975407913,5,0⟩,
  ⟨33554468,9975407913,1,0⟩,
  ⟨33554470,9975407913,6,0⟩,
  ⟨33554472,9975407913,9,0⟩,
  ⟨33554474,9975407913,3,0⟩,
  ⟨33555460,9975407913,1,0⟩,
  ⟨33555462,9975407913,6,0⟩,
  ⟨33555464,9975407913,9,0⟩,
  ⟨33555466,9975407913,3,0⟩,
  ⟨33555494,9975407913,1,0⟩,
  ⟨33555496,9975407913,5,0⟩,
  ⟨33555498,9975407913,5,0⟩,
  ⟨33555500,9975407913,1,0⟩,
  ⟨33619974,9975407913,(-1),0⟩,
  ⟨33619976,9975407913,(-5),0⟩,
  ⟨33619978,9975407913,(-5),0⟩,
  ⟨33619980,9975407913,(-1),0⟩,
  ⟨34603012,9975407913,1,0⟩,
  ⟨34603014,9975407913,6,0⟩,
  ⟨34603016,9975407913,9,0⟩,
  ⟨34603018,9975407913,3,0⟩,
  ⟨34604038,9975407913,1,0⟩,
  ⟨34604040,9975407913,5,0⟩,
  ⟨34604042,9975407913,5,0⟩,
  ⟨34604044,9975407913,1,0⟩,
  ⟨2147483652,9975407913,1,0⟩,
  ⟨2147483654,9975407913,6,0⟩,
  ⟨2147483656,9975407913,9,0⟩,
  ⟨2147483658,9975407913,3,0⟩,
  ⟨2147484678,9975407913,1,0⟩,
  ⟨2147484680,9975407913,5,0⟩,
  ⟨2147484682,9975407913,5,0⟩,
  ⟨2147484684,9975407913,1,0⟩,
  ⟨34359738370,9975407913,2,0⟩,
  ⟨34359738372,9975407913,14,0⟩,
  ⟨34359738374,9975407913,26,0⟩,
  ⟨34359738376,9975407913,13,0⟩,
  ⟨34359738378,9975407913,1,0⟩,
  ⟨34359738404,9975407913,2,0⟩,
  ⟨34359738406,9975407913,12,0⟩,
  ⟨34359738408,9975407913,17,0⟩,
  ⟨34359738410,9975407913,5,0⟩,
  ⟨34359739396,9975407913,1,0⟩,
  ⟨34359739398,9975407913,6,0⟩,
  ⟨34359739400,9975407913,9,0⟩,
  ⟨34359739402,9975407913,3,0⟩,
  ⟨34359739430,9975407913,1,0⟩,
  ⟨34359739432,9975407913,5,0⟩,
  ⟨34359739434,9975407913,5,0⟩,
  ⟨34359803910,9975407913,(-1),0⟩,
  ⟨34359803912,9975407913,(-5),0⟩,
  ⟨34359803914,9975407913,(-5),0⟩,
  ⟨34360786948,9975407913,2,0⟩,
  ⟨34360786950,9975407913,12,0⟩,
  ⟨34360786952,9975407913,17,0⟩,
  ⟨34360786954,9975407913,5,0⟩,
  ⟨34360787974,9975407913,1,0⟩,
  ⟨34360787976,9975407913,5,0⟩,
  ⟨34360787978,9975407913,5,0⟩,
  ⟨34393292804,9975407913,2,0⟩,
  ⟨34393292806,9975407913,12,0⟩,
  ⟨34393292808,9975407913,18,0⟩,
  ⟨34393292810,9975407913,5,0⟩,
  ⟨34393292838,9975407913,2,0⟩,
  ⟨34393292840,9975407913,10,0⟩,
  ⟨34393292842,9975407913,11,0⟩,
  ⟨34393292844,9975407913,2,0⟩,
  ⟨34393293830,9975407913,1,0⟩,
  ⟨34393293832,9975407913,5,0⟩,
  ⟨34393293834,9975407913,6,0⟩,
  ⟨34393293836,9975407913,1,0⟩,
  ⟨34393293864,9975407913,1,0⟩,
  ⟨34393293866,9975407913,4,0⟩,
  ⟨34393293868,9975407913,3,0⟩,
  ⟨34393358344,9975407913,(-1),0⟩,
  ⟨34393358346,9975407913,(-4),0⟩,
  ⟨34393358348,9975407913,(-3),0⟩,
  ⟨34394341382,9975407913,2,0⟩,
  ⟨34394341384,9975407913,10,0⟩,
  ⟨34394341386,9975407913,11,0⟩,
  ⟨34394341388,9975407913,2,0⟩,
  ⟨34394342408,9975407913,1,0⟩,
  ⟨34394342410,9975407913,4,0⟩,
  ⟨34394342412,9975407913,3,0⟩,
  ⟨36507222022,9975407913,2,0⟩,
  ⟨36507222024,9975407913,10,0⟩,
  ⟨36507222026,9975407913,11,0⟩,
  ⟨36507222028,9975407913,2,0⟩,
  ⟨36507223048,9975407913,1,0⟩,
  ⟨36507223050,9975407913,4,0⟩,
  ⟨36507223052,9975407913,3,0⟩,
  ⟨36028797018963970,9975407913,1,0⟩,
  ⟨36028797018963972,9975407913,7,0⟩,
  ⟨36028797018963974,9975407913,13,0⟩,
  ⟨36028797018963976,9975407913,6,0⟩,
  ⟨36028797018964004,9975407913,1,0⟩,
  ⟨36028797018964006,9975407913,6,0⟩,
  ⟨36028797018964008,9975407913,9,0⟩,
  ⟨36028797018964010,9975407913,3,0⟩,
  ⟨36028797018964996,9975407913,1,0⟩,
  ⟨36028797018964998,9975407913,6,0⟩,
  ⟨36028797018965000,9975407913,9,0⟩,
  ⟨36028797018965002,9975407913,3,0⟩,
  ⟨36028797018965030,9975407913,1,0⟩,
  ⟨36028797018965032,9975407913,5,0⟩,
  ⟨36028797018965034,9975407913,5,0⟩,
  ⟨36028797019029510,9975407913,(-1),0⟩,
  ⟨36028797019029512,9975407913,(-5),0⟩,
  ⟨36028797019029514,9975407913,(-5),0⟩,
  ⟨36028797020012548,9975407913,1,0⟩,
  ⟨36028797020012550,9975407913,6,0⟩,
  ⟨36028797020012552,9975407913,9,0⟩,
  ⟨36028797020012554,9975407913,3,0⟩,
  ⟨36028797020013574,9975407913,1,0⟩,
  ⟨36028797020013576,9975407913,5,0⟩,
  ⟨36028797020013578,9975407913,5,0⟩,
  ⟨36028797052518404,9975407913,1,0⟩,
  ⟨36028797052518406,9975407913,6,0⟩,
  ⟨36028797052518408,9975407913,9,0⟩,
  ⟨36028797052518410,9975407913,2,0⟩,
  ⟨36028797052518438,9975407913,1,0⟩,
  ⟨36028797052518440,9975407913,5,0⟩,
  ⟨36028797052518442,9975407913,6,0⟩,
  ⟨36028797052518444,9975407913,1,0⟩,
  ⟨36028797052519430,9975407913,1,0⟩,
  ⟨36028797052519432,9975407913,5,0⟩,
  ⟨36028797052519434,9975407913,6,0⟩,
  ⟨36028797052519436,9975407913,1,0⟩,
  ⟨36028797052519464,9975407913,1,0⟩,
  ⟨36028797052519466,9975407913,4,0⟩,
  ⟨36028797052519468,9975407913,3,0⟩,
  ⟨36028797052583944,9975407913,(-1),0⟩,
  ⟨36028797052583946,9975407913,(-4),0⟩,
  ⟨36028797052583948,9975407913,(-3),0⟩,
  ⟨36028797053566982,9975407913,1,0⟩,
  ⟨36028797053566984,9975407913,5,0⟩,
  ⟨36028797053566986,9975407913,6,0⟩,
  ⟨36028797053566988,9975407913,1,0⟩,
  ⟨36028797053568008,9975407913,1,0⟩,
  ⟨36028797053568010,9975407913,4,0⟩,
  ⟨36028797053568012,9975407913,3,0⟩,
  ⟨36028799166447622,9975407913,1,0⟩,
  ⟨36028799166447624,9975407913,5,0⟩,
  ⟨36028799166447626,9975407913,6,0⟩,
  ⟨36028799166447628,9975407913,1,0⟩,
  ⟨36028799166448648,9975407913,1,0⟩,
  ⟨36028799166448650,9975407913,4,0⟩,
  ⟨36028799166448652,9975407913,3,0⟩,
  ⟨36028831378702340,9975407913,1,0⟩,
  ⟨36028831378702342,9975407913,6,0⟩,
  ⟨36028831378702344,9975407913,9,0⟩,
  ⟨36028831378702346,9975407913,3,0⟩,
  ⟨36028831378702374,9975407913,1,0⟩,
  ⟨36028831378702376,9975407913,5,0⟩,
  ⟨36028831378702378,9975407913,5,0⟩,
  ⟨36028831379750918,9975407913,1,0⟩,
  ⟨36028831379750920,9975407913,5,0⟩,
  ⟨36028831379750922,9975407913,5,0⟩,
  ⟨36028831412256774,9975407913,1,0⟩,
  ⟨36028831412256776,9975407913,5,0⟩,
  ⟨36028831412256778,9975407913,6,0⟩,
  ⟨36028831412256780,9975407913,1,0⟩,
  ⟨36028831412256808,9975407913,1,0⟩,
  ⟨36028831412256810,9975407913,4,0⟩,
  ⟨36028831412256812,9975407913,3,0⟩,
  ⟨36028831413305352,9975407913,1,0⟩,
  ⟨36028831413305354,9975407913,4,0⟩,
  ⟨36028831413305356,9975407913,3,0⟩,
  ⟨36028833526185992,9975407913,1,0⟩,
  ⟨36028833526185994,9975407913,4,0⟩,
  ⟨36028833526185996,9975407913,3,0⟩,
  ⟨1152921504606846978,9975407913,1,0⟩,
  ⟨1152921504606846980,9975407913,7,0⟩,
  ⟨1152921504606846982,9975407913,12,0⟩,
  ⟨1152921504606846984,9975407913,4,0⟩,
  ⟨1152921504606847012,9975407913,1,0⟩,
  ⟨1152921504606847014,9975407913,6,0⟩,
  ⟨1152921504606847016,9975407913,8,0⟩,
  ⟨1152921504606847018,9975407913,2,0⟩,
  ⟨1152921504606848004,9975407913,1,0⟩,
  ⟨1152921504606848006,9975407913,6,0⟩,
  ⟨1152921504606848008,9975407913,8,0⟩,
  ⟨1152921504606848010,9975407913,2,0⟩,
  ⟨1152921504606848038,9975407913,1,0⟩,
  ⟨1152921504606848040,9975407913,5,0⟩,
  ⟨1152921504606848042,9975407913,4,0⟩,
  ⟨1152921504606912518,9975407913,(-1),0⟩,
  ⟨1152921504606912520,9975407913,(-5),0⟩,
  ⟨1152921504606912522,9975407913,(-4),0⟩,
  ⟨1152921504607895556,9975407913,1,0⟩,
  ⟨1152921504607895558,9975407913,6,0⟩,
  ⟨1152921504607895560,9975407913,8,0⟩,
  ⟨1152921504607895562,9975407913,2,0⟩,
  ⟨1152921504607896582,9975407913,1,0⟩,
  ⟨1152921504607896584,9975407913,5,0⟩,
  ⟨1152921504607896586,9975407913,4,0⟩,
  ⟨1152921504640401412,9975407913,1,0⟩,
  ⟨1152921504640401414,9975407913,6,0⟩,
  ⟨1152921504640401416,9975407913,8,0⟩,
  ⟨1152921504640401446,9975407913,1,0⟩,
  ⟨1152921504640401448,9975407913,5,0⟩,
  ⟨1152921504640401450,9975407913,5,0⟩,
  ⟨1152921504640402438,9975407913,1,0⟩,
  ⟨1152921504640402440,9975407913,5,0⟩,
  ⟨1152921504640402442,9975407913,5,0⟩,
  ⟨1152921504640402472,9975407913,1,0⟩,
  ⟨1152921504640402474,9975407913,4,0⟩,
  ⟨1152921504640402476,9975407913,2,0⟩,
  ⟨1152921504640466952,9975407913,(-1),0⟩,
  ⟨1152921504640466954,9975407913,(-4),0⟩,
  ⟨1152921504640466956,9975407913,(-2),0⟩,
  ⟨1152921504641449990,9975407913,1,0⟩,
  ⟨1152921504641449992,9975407913,5,0⟩,
  ⟨1152921504641449994,9975407913,5,0⟩,
  ⟨1152921504641451016,9975407913,1,0⟩,
  ⟨1152921504641451018,9975407913,4,0⟩,
  ⟨1152921504641451020,9975407913,2,0⟩,
  ⟨1152921506754330630,9975407913,1,0⟩,
  ⟨1152921506754330632,9975407913,5,0⟩,
  ⟨1152921506754330634,9975407913,5,0⟩,
  ⟨1152921506754331656,9975407913,1,0⟩,
  ⟨1152921506754331658,9975407913,4,0⟩,
  ⟨1152921506754331660,9975407913,2,0⟩,
  ⟨1152921538966585348,9975407913,2,0⟩,
  ⟨1152921538966585350,9975407913,12,0⟩,
  ⟨1152921538966585352,9975407913,16,0⟩,
  ⟨1152921538966585354,9975407913,4,0⟩,
  ⟨1152921538966585382,9975407913,2,0⟩,
  ⟨1152921538966585384,9975407913,10,0⟩,
  ⟨1152921538966585386,9975407913,9,0⟩,
  ⟨1152921538966585388,9975407913,1,0⟩,
  ⟨1152921538966586374,9975407913,1,0⟩,
  ⟨1152921538966586376,9975407913,5,0⟩,
  ⟨1152921538966586378,9975407913,5,0⟩,
  ⟨1152921538966586380,9975407913,1,0⟩,
  ⟨1152921538966586408,9975407913,1,0⟩,
  ⟨1152921538966586410,9975407913,4,0⟩,
  ⟨1152921538966586412,9975407913,2,0⟩,
  ⟨1152921538966650888,9975407913,(-1),0⟩,
  ⟨1152921538966650890,9975407913,(-4),0⟩,
  ⟨1152921538966650892,9975407913,(-2),0⟩,
  ⟨1152921538967633926,9975407913,2,0⟩,
  ⟨1152921538967633928,9975407913,10,0⟩,
  ⟨1152921538967633930,9975407913,9,0⟩,
  ⟨1152921538967633932,9975407913,1,0⟩,
  ⟨1152921538967634952,9975407913,1,0⟩,
  ⟨1152921538967634954,9975407913,4,0⟩,
  ⟨1152921538967634956,9975407913,2,0⟩,
  ⟨1152921539000139782,9975407913,2,0⟩,
  ⟨1152921539000139784,9975407913,10,0⟩,
  ⟨1152921539000139786,9975407913,10,0⟩,
  ⟨1152921539000139816,9975407913,2,0⟩,
  ⟨1152921539000139818,9975407913,8,0⟩,
  ⟨1152921539000139820,9975407913,5,0⟩,
  ⟨1152921539000140808,9975407913,1,0⟩,
  ⟨1152921539000140810,9975407913,4,0⟩,
  ⟨1152921539000140812,9975407913,3,0⟩,
  ⟨1152921539000140842,9975407913,1,0⟩,
  ⟨1152921539000140844,9975407913,3,0⟩,
  ⟨1152921539000140846,9975407913,1,0⟩,
  ⟨1152921539000205322,9975407913,(-1),0⟩,
  ⟨1152921539000205324,9975407913,(-3),0⟩,
  ⟨1152921539000205326,9975407913,(-1),0⟩,
  ⟨1152921539001188360,9975407913,2,0⟩,
  ⟨1152921539001188362,9975407913,8,0⟩,
  ⟨1152921539001188364,9975407913,5,0⟩,
  ⟨1152921539001189386,9975407913,1,0⟩,
  ⟨1152921539001189388,9975407913,3,0⟩,
  ⟨1152921539001189390,9975407913,1,0⟩,
  ⟨1152921541114069000,9975407913,2,0⟩,
  ⟨1152921541114069002,9975407913,8,0⟩,
  ⟨1152921541114069004,9975407913,5,0⟩,
  ⟨1152921541114070026,9975407913,1,0⟩,
  ⟨1152921541114070028,9975407913,3,0⟩,
  ⟨1152921541114070030,9975407913,1,0⟩,
  ⟨1188950301625810948,9975407913,1,0⟩,
  ⟨1188950301625810950,9975407913,6,0⟩,
  ⟨1188950301625810952,9975407913,8,0⟩,
  ⟨1188950301625810954,9975407913,2,0⟩,
  ⟨1188950301625810982,9975407913,1,0⟩,
  ⟨1188950301625810984,9975407913,5,0⟩,
  ⟨1188950301625810986,9975407913,5,0⟩,
  ⟨1188950301625810988,9975407913,1,0⟩,
  ⟨1188950301625811974,9975407913,1,0⟩,
  ⟨1188950301625811976,9975407913,5,0⟩,
  ⟨1188950301625811978,9975407913,5,0⟩,
  ⟨1188950301625811980,9975407913,1,0⟩,
  ⟨1188950301625812008,9975407913,1,0⟩,
  ⟨1188950301625812010,9975407913,4,0⟩,
  ⟨1188950301625812012,9975407913,2,0⟩,
  ⟨1188950301625876488,9975407913,(-1),0⟩,
  ⟨1188950301625876490,9975407913,(-4),0⟩,
  ⟨1188950301625876492,9975407913,(-2),0⟩,
  ⟨1188950301626859526,9975407913,1,0⟩,
  ⟨1188950301626859528,9975407913,5,0⟩,
  ⟨1188950301626859530,9975407913,5,0⟩,
  ⟨1188950301626859532,9975407913,1,0⟩,
  ⟨1188950301626860552,9975407913,1,0⟩,
  ⟨1188950301626860554,9975407913,4,0⟩,
  ⟨1188950301626860556,9975407913,2,0⟩,
  ⟨1188950301659365382,9975407913,1,0⟩,
  ⟨1188950301659365384,9975407913,5,0⟩,
  ⟨1188950301659365386,9975407913,5,0⟩,
  ⟨1188950301659365416,9975407913,1,0⟩,
  ⟨1188950301659365418,9975407913,4,0⟩,
  ⟨1188950301659365420,9975407913,3,0⟩,
  ⟨1188950301659366408,9975407913,1,0⟩,
  ⟨1188950301659366410,9975407913,4,0⟩,
  ⟨1188950301659366412,9975407913,3,0⟩,
  ⟨1188950301659366442,9975407913,1,0⟩,
  ⟨1188950301659366444,9975407913,3,0⟩,
  ⟨1188950301659366446,9975407913,1,0⟩,
  ⟨1188950301659430922,9975407913,(-1),0⟩,
  ⟨1188950301659430924,9975407913,(-3),0⟩,
  ⟨1188950301659430926,9975407913,(-1),0⟩,
  ⟨1188950301660413960,9975407913,1,0⟩,
  ⟨1188950301660413962,9975407913,4,0⟩,
  ⟨1188950301660413964,9975407913,3,0⟩,
  ⟨1188950301660414986,9975407913,1,0⟩,
  ⟨1188950301660414988,9975407913,3,0⟩,
  ⟨1188950301660414990,9975407913,1,0⟩,
  ⟨1188950303773294600,9975407913,1,0⟩,
  ⟨1188950303773294602,9975407913,4,0⟩,
  ⟨1188950303773294604,9975407913,3,0⟩,
  ⟨1188950303773295626,9975407913,1,0⟩,
  ⟨1188950303773295628,9975407913,3,0⟩,
  ⟨1188950303773295630,9975407913,1,0⟩,
  ⟨1188950335985549318,9975407913,1,0⟩,
  ⟨1188950335985549320,9975407913,5,0⟩,
  ⟨1188950335985549322,9975407913,5,0⟩,
  ⟨1188950335985549324,9975407913,1,0⟩,
  ⟨1188950335985549352,9975407913,1,0⟩,
  ⟨1188950335985549354,9975407913,4,0⟩,
  ⟨1188950335985549356,9975407913,2,0⟩,
  ⟨1188950335986597896,9975407913,1,0⟩,
  ⟨1188950335986597898,9975407913,4,0⟩,
  ⟨1188950335986597900,9975407913,2,0⟩,
  ⟨1188950336019103752,9975407913,1,0⟩,
  ⟨1188950336019103754,9975407913,4,0⟩,
  ⟨1188950336019103756,9975407913,3,0⟩,
  ⟨1188950336019103786,9975407913,1,0⟩,
  ⟨1188950336019103788,9975407913,3,0⟩,
  ⟨1188950336019103790,9975407913,1,0⟩,
  ⟨1188950336020152330,9975407913,1,0⟩,
  ⟨1188950336020152332,9975407913,3,0⟩,
  ⟨1188950336020152334,9975407913,1,0⟩,
  ⟨1188950338133032970,9975407913,1,0⟩,
  ⟨1188950338133032972,9975407913,3,0⟩,
  ⟨1188950338133032974,9975407913,1,0⟩,
  ⟨73786976294838206468,9975407913,1,0⟩,
  ⟨73786976294838206470,9975407913,6,0⟩,
  ⟨73786976294838206472,9975407913,8,0⟩,
  ⟨73786976294838206474,9975407913,2,0⟩,
  ⟨73786976294838206502,9975407913,1,0⟩,
  ⟨73786976294838206504,9975407913,5,0⟩,
  ⟨73786976294838206506,9975407913,5,0⟩,
  ⟨73786976294838206508,9975407913,1,0⟩,
  ⟨73786976294838207494,9975407913,1,0⟩,
  ⟨73786976294838207496,9975407913,5,0⟩,
  ⟨73786976294838207498,9975407913,5,0⟩,
  ⟨73786976294838207500,9975407913,1,0⟩,
  ⟨73786976294838207528,9975407913,1,0⟩,
  ⟨73786976294838207530,9975407913,4,0⟩,
  ⟨73786976294838207532,9975407913,2,0⟩,
  ⟨73786976294838272008,9975407913,(-1),0⟩,
  ⟨73786976294838272010,9975407913,(-4),0⟩,
  ⟨73786976294838272012,9975407913,(-2),0⟩,
  ⟨73786976294839255046,9975407913,1,0⟩,
  ⟨73786976294839255048,9975407913,5,0⟩,
  ⟨73786976294839255050,9975407913,5,0⟩,
  ⟨73786976294839255052,9975407913,1,0⟩,
  ⟨73786976294839256072,9975407913,1,0⟩,
  ⟨73786976294839256074,9975407913,4,0⟩,
  ⟨73786976294839256076,9975407913,2,0⟩,
  ⟨73786976294871760902,9975407913,1,0⟩,
  ⟨73786976294871760904,9975407913,5,0⟩,
  ⟨73786976294871760906,9975407913,5,0⟩,
  ⟨73786976294871760936,9975407913,1,0⟩,
  ⟨73786976294871760938,9975407913,4,0⟩,
  ⟨73786976294871760940,9975407913,3,0⟩,
  ⟨73786976294871761928,9975407913,1,0⟩,
  ⟨73786976294871761930,9975407913,4,0⟩,
  ⟨73786976294871761932,9975407913,3,0⟩,
  ⟨73786976294871761962,9975407913,1,0⟩,
  ⟨73786976294871761964,9975407913,3,0⟩,
  ⟨73786976294871761966,9975407913,1,0⟩,
  ⟨73786976294871826442,9975407913,(-1),0⟩,
  ⟨73786976294871826444,9975407913,(-3),0⟩,
  ⟨73786976294871826446,9975407913,(-1),0⟩,
  ⟨73786976294872809480,9975407913,1,0⟩,
  ⟨73786976294872809482,9975407913,4,0⟩,
  ⟨73786976294872809484,9975407913,3,0⟩,
  ⟨73786976294872810506,9975407913,1,0⟩,
  ⟨73786976294872810508,9975407913,3,0⟩,
  ⟨73786976294872810510,9975407913,1,0⟩,
  ⟨73786976296985690120,9975407913,1,0⟩,
  ⟨73786976296985690122,9975407913,4,0⟩,
  ⟨73786976296985690124,9975407913,3,0⟩,
  ⟨73786976296985691146,9975407913,1,0⟩,
  ⟨73786976296985691148,9975407913,3,0⟩,
  ⟨73786976296985691150,9975407913,1,0⟩,
  ⟨73786976329197944838,9975407913,1,0⟩,
  ⟨73786976329197944840,9975407913,5,0⟩,
  ⟨73786976329197944842,9975407913,5,0⟩,
  ⟨73786976329197944844,9975407913,1,0⟩,
  ⟨73786976329197944872,9975407913,1,0⟩,
  ⟨73786976329197944874,9975407913,4,0⟩,
  ⟨73786976329197944876,9975407913,2,0⟩,
  ⟨73786976329198993416,9975407913,1,0⟩,
  ⟨73786976329198993418,9975407913,4,0⟩,
  ⟨73786976329198993420,9975407913,2,0⟩,
  ⟨73786976329231499272,9975407913,1,0⟩,
  ⟨73786976329231499274,9975407913,4,0⟩,
  ⟨73786976329231499276,9975407913,3,0⟩,
  ⟨73786976329231499306,9975407913,1,0⟩,
  ⟨73786976329231499308,9975407913,3,0⟩,
  ⟨73786976329231499310,9975407913,1,0⟩,
  ⟨73786976329232547850,9975407913,1,0⟩,
  ⟨73786976329232547852,9975407913,3,0⟩,
  ⟨73786976329232547854,9975407913,1,0⟩,
  ⟨73786976331345428490,9975407913,1,0⟩,
  ⟨73786976331345428492,9975407913,3,0⟩,
  ⟨73786976331345428494,9975407913,1,0⟩,
  ⟨37778931862957161709570,9975407913,1,0⟩,
  ⟨37778931862957161709572,9975407913,7,0⟩,
  ⟨37778931862957161709574,9975407913,12,0⟩,
  ⟨37778931862957161709576,9975407913,4,0⟩,
  ⟨37778931862957161709604,9975407913,1,0⟩,
  ⟨37778931862957161709606,9975407913,6,0⟩,
  ⟨37778931862957161709608,9975407913,8,0⟩,
  ⟨37778931862957161709610,9975407913,2,0⟩,
  ⟨37778931862957161710596,9975407913,1,0⟩,
  ⟨37778931862957161710598,9975407913,6,0⟩,
  ⟨37778931862957161710600,9975407913,8,0⟩,
  ⟨37778931862957161710602,9975407913,2,0⟩,
  ⟨37778931862957161710630,9975407913,1,0⟩,
  ⟨37778931862957161710632,9975407913,5,0⟩,
  ⟨37778931862957161710634,9975407913,4,0⟩,
  ⟨37778931862957161775110,9975407913,(-1),0⟩,
  ⟨37778931862957161775112,9975407913,(-5),0⟩,
  ⟨37778931862957161775114,9975407913,(-4),0⟩,
  ⟨37778931862957162758148,9975407913,1,0⟩,
  ⟨37778931862957162758150,9975407913,6,0⟩,
  ⟨37778931862957162758152,9975407913,8,0⟩,
  ⟨37778931862957162758154,9975407913,2,0⟩,
  ⟨37778931862957162759174,9975407913,1,0⟩,
  ⟨37778931862957162759176,9975407913,5,0⟩,
  ⟨37778931862957162759178,9975407913,4,0⟩,
  ⟨37778931862957195264004,9975407913,1,0⟩,
  ⟨37778931862957195264006,9975407913,6,0⟩,
  ⟨37778931862957195264008,9975407913,8,0⟩,
  ⟨37778931862957195264038,9975407913,1,0⟩,
  ⟨37778931862957195264040,9975407913,5,0⟩,
  ⟨37778931862957195264042,9975407913,5,0⟩,
  ⟨37778931862957195265030,9975407913,1,0⟩,
  ⟨37778931862957195265032,9975407913,5,0⟩,
  ⟨37778931862957195265034,9975407913,5,0⟩,
  ⟨37778931862957195265064,9975407913,1,0⟩,
  ⟨37778931862957195265066,9975407913,4,0⟩,
  ⟨37778931862957195265068,9975407913,2,0⟩,
  ⟨37778931862957195329544,9975407913,(-1),0⟩,
  ⟨37778931862957195329546,9975407913,(-4),0⟩,
  ⟨37778931862957195329548,9975407913,(-2),0⟩,
  ⟨37778931862957196312582,9975407913,1,0⟩,
  ⟨37778931862957196312584,9975407913,5,0⟩,
  ⟨37778931862957196312586,9975407913,5,0⟩,
  ⟨37778931862957196313608,9975407913,1,0⟩,
  ⟨37778931862957196313610,9975407913,4,0⟩,
  ⟨37778931862957196313612,9975407913,2,0⟩,
  ⟨37778931862959309193222,9975407913,1,0⟩,
  ⟨37778931862959309193224,9975407913,5,0⟩,
  ⟨37778931862959309193226,9975407913,5,0⟩,
  ⟨37778931862959309194248,9975407913,1,0⟩,
  ⟨37778931862959309194250,9975407913,4,0⟩,
  ⟨37778931862959309194252,9975407913,2,0⟩,
  ⟨37778931862991521447940,9975407913,2,0⟩,
  ⟨37778931862991521447942,9975407913,12,0⟩,
  ⟨37778931862991521447944,9975407913,16,0⟩,
  ⟨37778931862991521447946,9975407913,4,0⟩,
  ⟨37778931862991521447974,9975407913,2,0⟩,
  ⟨37778931862991521447976,9975407913,10,0⟩,
  ⟨37778931862991521447978,9975407913,9,0⟩,
  ⟨37778931862991521447980,9975407913,1,0⟩,
  ⟨37778931862991521448966,9975407913,1,0⟩,
  ⟨37778931862991521448968,9975407913,5,0⟩,
  ⟨37778931862991521448970,9975407913,5,0⟩,
  ⟨37778931862991521448972,9975407913,1,0⟩,
  ⟨37778931862991521449000,9975407913,1,0⟩,
  ⟨37778931862991521449002,9975407913,4,0⟩,
  ⟨37778931862991521449004,9975407913,2,0⟩,
  ⟨37778931862991521513480,9975407913,(-1),0⟩,
  ⟨37778931862991521513482,9975407913,(-4),0⟩,
  ⟨37778931862991521513484,9975407913,(-2),0⟩,
  ⟨37778931862991522496518,9975407913,2,0⟩,
  ⟨37778931862991522496520,9975407913,10,0⟩,
  ⟨37778931862991522496522,9975407913,9,0⟩,
  ⟨37778931862991522496524,9975407913,1,0⟩,
  ⟨37778931862991522497544,9975407913,1,0⟩,
  ⟨37778931862991522497546,9975407913,4,0⟩,
  ⟨37778931862991522497548,9975407913,2,0⟩,
  ⟨37778931862991555002374,9975407913,2,0⟩,
  ⟨37778931862991555002376,9975407913,10,0⟩,
  ⟨37778931862991555002378,9975407913,10,0⟩,
  ⟨37778931862991555002408,9975407913,2,0⟩,
  ⟨37778931862991555002410,9975407913,8,0⟩,
  ⟨37778931862991555002412,9975407913,5,0⟩,
  ⟨37778931862991555003400,9975407913,1,0⟩,
  ⟨37778931862991555003402,9975407913,4,0⟩,
  ⟨37778931862991555003404,9975407913,3,0⟩,
  ⟨37778931862991555003434,9975407913,1,0⟩,
  ⟨37778931862991555003436,9975407913,3,0⟩,
  ⟨37778931862991555003438,9975407913,1,0⟩,
  ⟨37778931862991555067914,9975407913,(-1),0⟩,
  ⟨37778931862991555067916,9975407913,(-3),0⟩,
  ⟨37778931862991555067918,9975407913,(-1),0⟩,
  ⟨37778931862991556050952,9975407913,2,0⟩,
  ⟨37778931862991556050954,9975407913,8,0⟩,
  ⟨37778931862991556050956,9975407913,5,0⟩,
  ⟨37778931862991556051978,9975407913,1,0⟩,
  ⟨37778931862991556051980,9975407913,3,0⟩,
  ⟨37778931862991556051982,9975407913,1,0⟩,
  ⟨37778931862993668931592,9975407913,2,0⟩,
  ⟨37778931862993668931594,9975407913,8,0⟩,
  ⟨37778931862993668931596,9975407913,5,0⟩,
  ⟨37778931862993668932618,9975407913,1,0⟩,
  ⟨37778931862993668932620,9975407913,3,0⟩,
  ⟨37778931862993668932622,9975407913,1,0⟩,
  ⟨37778967891754180673540,9975407913,1,0⟩,
  ⟨37778967891754180673542,9975407913,6,0⟩,
  ⟨37778967891754180673544,9975407913,8,0⟩,
  ⟨37778967891754180673546,9975407913,2,0⟩,
  ⟨37778967891754180673574,9975407913,1,0⟩,
  ⟨37778967891754180673576,9975407913,5,0⟩,
  ⟨37778967891754180673578,9975407913,5,0⟩,
  ⟨37778967891754180673580,9975407913,1,0⟩,
  ⟨37778967891754180674566,9975407913,1,0⟩,
  ⟨37778967891754180674568,9975407913,5,0⟩,
  ⟨37778967891754180674570,9975407913,5,0⟩,
  ⟨37778967891754180674572,9975407913,1,0⟩,
  ⟨37778967891754180674600,9975407913,1,0⟩,
  ⟨37778967891754180674602,9975407913,4,0⟩,
  ⟨37778967891754180674604,9975407913,2,0⟩,
  ⟨37778967891754180739080,9975407913,(-1),0⟩,
  ⟨37778967891754180739082,9975407913,(-4),0⟩,
  ⟨37778967891754180739084,9975407913,(-2),0⟩,
  ⟨37778967891754181722118,9975407913,1,0⟩,
  ⟨37778967891754181722120,9975407913,5,0⟩,
  ⟨37778967891754181722122,9975407913,5,0⟩,
  ⟨37778967891754181722124,9975407913,1,0⟩,
  ⟨37778967891754181723144,9975407913,1,0⟩,
  ⟨37778967891754181723146,9975407913,4,0⟩,
  ⟨37778967891754181723148,9975407913,2,0⟩,
  ⟨37778967891754214227974,9975407913,1,0⟩,
  ⟨37778967891754214227976,9975407913,5,0⟩,
  ⟨37778967891754214227978,9975407913,5,0⟩,
  ⟨37778967891754214228008,9975407913,1,0⟩,
  ⟨37778967891754214228010,9975407913,4,0⟩,
  ⟨37778967891754214228012,9975407913,3,0⟩,
  ⟨37778967891754214229000,9975407913,1,0⟩,
  ⟨37778967891754214229002,9975407913,4,0⟩,
  ⟨37778967891754214229004,9975407913,3,0⟩,
  ⟨37778967891754214229034,9975407913,1,0⟩,
  ⟨37778967891754214229036,9975407913,3,0⟩,
  ⟨37778967891754214229038,9975407913,1,0⟩,
  ⟨37778967891754214293514,9975407913,(-1),0⟩,
  ⟨37778967891754214293516,9975407913,(-3),0⟩,
  ⟨37778967891754214293518,9975407913,(-1),0⟩,
  ⟨37778967891754215276552,9975407913,1,0⟩,
  ⟨37778967891754215276554,9975407913,4,0⟩,
  ⟨37778967891754215276556,9975407913,3,0⟩,
  ⟨37778967891754215277578,9975407913,1,0⟩,
  ⟨37778967891754215277580,9975407913,3,0⟩,
  ⟨37778967891754215277582,9975407913,1,0⟩,
  ⟨37778967891756328157192,9975407913,1,0⟩,
  ⟨37778967891756328157194,9975407913,4,0⟩,
  ⟨37778967891756328157196,9975407913,3,0⟩,
  ⟨37778967891756328158218,9975407913,1,0⟩,
  ⟨37778967891756328158220,9975407913,3,0⟩,
  ⟨37778967891756328158222,9975407913,1,0⟩,
  ⟨37778967891788540411910,9975407913,1,0⟩,
  ⟨37778967891788540411912,9975407913,5,0⟩,
  ⟨37778967891788540411914,9975407913,5,0⟩,
  ⟨37778967891788540411916,9975407913,1,0⟩,
  ⟨37778967891788540411944,9975407913,1,0⟩,
  ⟨37778967891788540411946,9975407913,4,0⟩,
  ⟨37778967891788540411948,9975407913,2,0⟩,
  ⟨37778967891788541460488,9975407913,1,0⟩,
  ⟨37778967891788541460490,9975407913,4,0⟩,
  ⟨37778967891788541460492,9975407913,2,0⟩,
  ⟨37778967891788573966344,9975407913,1,0⟩,
  ⟨37778967891788573966346,9975407913,4,0⟩,
  ⟨37778967891788573966348,9975407913,3,0⟩,
  ⟨37778967891788573966378,9975407913,1,0⟩,
  ⟨37778967891788573966380,9975407913,3,0⟩,
  ⟨37778967891788573966382,9975407913,1,0⟩,
  ⟨37778967891788575014922,9975407913,1,0⟩,
  ⟨37778967891788575014924,9975407913,3,0⟩,
  ⟨37778967891788575014926,9975407913,1,0⟩,
  ⟨37778967891790687895562,9975407913,1,0⟩,
  ⟨37778967891790687895564,9975407913,3,0⟩,
  ⟨37778967891790687895566,9975407913,1,0⟩,
  ⟨32772,9975407914,1,0⟩,
  ⟨32774,9975407914,5,0⟩,
  ⟨32776,9975407914,5,0⟩,
  ⟨32778,9975407914,1,0⟩,
  ⟨33587206,9975407914,1,0⟩,
  ⟨33587208,9975407914,4,0⟩,
  ⟨33587210,9975407914,2,0⟩,
  ⟨34359771142,9975407914,1,0⟩,
  ⟨34359771144,9975407914,4,0⟩,
  ⟨34359771146,9975407914,3,0⟩,
  ⟨34393325576,9975407914,1,0⟩,
  ⟨34393325578,9975407914,3,0⟩,
  ⟨34393325580,9975407914,1,0⟩,
  ⟨36028797018996742,9975407914,1,0⟩,
  ⟨36028797018996744,9975407914,4,0⟩,
  ⟨36028797018996746,9975407914,3,0⟩,
  ⟨36028797052551176,9975407914,1,0⟩,
  ⟨36028797052551178,9975407914,3,0⟩,
  ⟨36028797052551180,9975407914,1,0⟩,
  ⟨1152921504606879750,9975407914,1,0⟩,
  ⟨1152921504606879752,9975407914,4,0⟩,
  ⟨1152921504606879754,9975407914,2,0⟩,
  ⟨1152921504640434184,9975407914,1,0⟩,
  ⟨1152921504640434186,9975407914,3,0⟩,
  ⟨1152921538966618120,9975407914,1,0⟩,
  ⟨1152921538966618122,9975407914,3,0⟩,
  ⟨1152921538966618124,9975407914,1,0⟩,
  ⟨1152921539000172554,9975407914,1,0⟩,
  ⟨1152921539000172556,9975407914,2,0⟩,
  ⟨1188950301625843720,9975407914,1,0⟩,
  ⟨1188950301625843722,9975407914,3,0⟩,
  ⟨1188950301625843724,9975407914,1,0⟩,
  ⟨1188950301659398154,9975407914,1,0⟩,
  ⟨1188950301659398156,9975407914,2,0⟩,
  ⟨73786976294838239240,9975407914,1,0⟩,
  ⟨73786976294838239242,9975407914,3,0⟩,
  ⟨73786976294838239244,9975407914,1,0⟩,
  ⟨73786976294871793674,9975407914,1,0⟩,
  ⟨73786976294871793676,9975407914,2,0⟩,
  ⟨37778931862957161742342,9975407914,1,0⟩,
  ⟨37778931862957161742344,9975407914,4,0⟩,
  ⟨37778931862957161742346,9975407914,2,0⟩,
  ⟨37778931862957195296776,9975407914,1,0⟩,
  ⟨37778931862957195296778,9975407914,3,0⟩,
  ⟨37778931862991521480712,9975407914,1,0⟩,
  ⟨37778931862991521480714,9975407914,3,0⟩,
  ⟨37778931862991521480716,9975407914,1,0⟩,
  ⟨37778931862991555035146,9975407914,1,0⟩,
  ⟨37778931862991555035148,9975407914,2,0⟩,
  ⟨37778967891754180706312,9975407914,1,0⟩,
  ⟨37778967891754180706314,9975407914,3,0⟩,
  ⟨37778967891754180706316,9975407914,1,0⟩,
  ⟨37778967891754214260746,9975407914,1,0⟩,
  ⟨37778967891754214260748,9975407914,2,0⟩,
  ⟨1073774599,9975407944,1,0⟩,
  ⟨1073774601,9975407944,3,0⟩,
  ⟨1073774603,9975407944,1,0⟩,
  ⟨35433512969,9975407944,1,0⟩,
  ⟨35433512971,9975407944,2,0⟩,
  ⟨36028798092738569,9975407944,1,0⟩,
  ⟨36028798092738571,9975407944,2,0⟩,
  ⟨1152921505680621577,9975407944,1,0⟩,
  ⟨1152921505680621579,9975407944,2,0⟩,
  ⟨1152921540040359947,9975407944,1,0⟩,
  ⟨1152921540040359949,9975407944,1,0⟩,
  ⟨1188950302699585547,9975407944,1,0⟩,
  ⟨1188950302699585549,9975407944,1,0⟩,
  ⟨73786976295911981067,9975407944,1,0⟩,
  ⟨73786976295911981069,9975407944,1,0⟩,
  ⟨37778931862958235484169,9975407944,1,0⟩,
  ⟨37778931862958235484171,9975407944,2,0⟩,
  ⟨37778931862992595222539,9975407944,1,0⟩,
  ⟨37778931862992595222541,9975407944,1,0⟩,
  ⟨37778967891755254448139,9975407944,1,0⟩,
  ⟨37778967891755254448141,9975407944,1,0⟩,
  ⟨1073741829,9975407945,1,0⟩,
  ⟨1073741831,9975407945,3,0⟩,
  ⟨1073741833,9975407945,1,0⟩,
  ⟨1073742855,9975407945,1,0⟩,
  ⟨1073742857,9975407945,3,0⟩,
  ⟨1073742859,9975407945,1,0⟩,
  ⟨35433480199,9975407945,2,0⟩,
  ⟨35433480201,9975407945,5,0⟩,
  ⟨35433480203,9975407945,1,0⟩,
  ⟨35433481225,9975407945,1,0⟩,
  ⟨35433481227,9975407945,2,0⟩,
  ⟨36028798092705799,9975407945,1,0⟩,
  ⟨36028798092705801,9975407945,2,0⟩,
  ⟨36028798092706825,9975407945,1,0⟩,
  ⟨36028798092706827,9975407945,2,0⟩,
  ⟨36028832452444169,9975407945,1,0⟩,
  ⟨36028832452444171,9975407945,2,0⟩,
  ⟨1152921505680588807,9975407945,1,0⟩,
  ⟨1152921505680588809,9975407945,2,0⟩,
  ⟨1152921505680589833,9975407945,1,0⟩,
  ⟨1152921505680589835,9975407945,2,0⟩,
  ⟨1152921540040327177,9975407945,2,0⟩,
  ⟨1152921540040327179,9975407945,3,0⟩,
  ⟨1152921540040328203,9975407945,1,0⟩,
  ⟨1152921540040328205,9975407945,1,0⟩,
  ⟨1188950302699552777,9975407945,1,0⟩,
  ⟨1188950302699552779,9975407945,1,0⟩,
  ⟨1188950302699553803,9975407945,1,0⟩,
  ⟨1188950302699553805,9975407945,1,0⟩,
  ⟨1188950337059291147,9975407945,1,0⟩,
  ⟨1188950337059291149,9975407945,1,0⟩,
  ⟨73786976295911948297,9975407945,1,0⟩,
  ⟨73786976295911948299,9975407945,1,0⟩,
  ⟨73786976295911949323,9975407945,1,0⟩,
  ⟨73786976295911949325,9975407945,1,0⟩,
  ⟨73786976330271686667,9975407945,1,0⟩,
  ⟨73786976330271686669,9975407945,1,0⟩,
  ⟨37778931862958235451399,9975407945,1,0⟩,
  ⟨37778931862958235451401,9975407945,2,0⟩,
  ⟨37778931862958235452425,9975407945,1,0⟩,
  ⟨37778931862958235452427,9975407945,2,0⟩,
  ⟨37778931862992595189769,9975407945,2,0⟩,
  ⟨37778931862992595189771,9975407945,3,0⟩,
  ⟨37778931862992595190795,9975407945,1,0⟩,
  ⟨37778931862992595190797,9975407945,1,0⟩,
  ⟨37778967891755254415369,9975407945,1,0⟩,
  ⟨37778967891755254415371,9975407945,1,0⟩,
  ⟨37778967891755254416395,9975407945,1,0⟩,
  ⟨37778967891755254416397,9975407945,1,0⟩,
  ⟨37778967891789614153739,9975407945,1,0⟩,
  ⟨37778967891789614153741,9975407945,1,0⟩,
  ⟨35433480201,9975408905,1,0⟩,
  ⟨35433480203,9975408905,1,0⟩,
  ⟨1152921540040327179,9975408905,1,0⟩,
  ⟨37778931862992595189771,9975408905,1,0⟩,
  ⟨35433512969,9975408906,(-1),0⟩,
  ⟨35433512971,9975408906,(-1),0⟩,
  ⟨1152921540040359947,9975408906,(-1),0⟩,
  ⟨37778931862992595222539,9975408906,(-1),0⟩,
  ⟨34359738374,9975408937,1,0⟩,
  ⟨34359738376,9975408937,1,0⟩,
  ⟨34359738408,9975408937,1,0⟩,
  ⟨34359738410,9975408937,1,0⟩,
  ⟨34360786952,9975408937,1,0⟩,
  ⟨34360786954,9975408937,1,0⟩,
  ⟨34393292808,9975408937,1,0⟩,
  ⟨34393292810,9975408937,1,0⟩,
  ⟨34393292842,9975408937,1,0⟩,
  ⟨34393292844,9975408937,1,0⟩,
  ⟨34394341386,9975408937,1,0⟩,
  ⟨34394341388,9975408937,1,0⟩,
  ⟨36507222026,9975408937,1,0⟩,
  ⟨36507222028,9975408937,1,0⟩,
  ⟨1152921538966585352,9975408937,1,0⟩,
  ⟨1152921538966585386,9975408937,1,0⟩,
  ⟨1152921538967633930,9975408937,1,0⟩,
  ⟨1152921539000139786,9975408937,1,0⟩,
  ⟨1152921539000139820,9975408937,1,0⟩,
  ⟨1152921539001188364,9975408937,1,0⟩,
  ⟨1152921541114069004,9975408937,1,0⟩,
  ⟨37778931862991521447944,9975408937,1,0⟩,
  ⟨37778931862991521447978,9975408937,1,0⟩,
  ⟨37778931862991522496522,9975408937,1,0⟩,
  ⟨37778931862991555002378,9975408937,1,0⟩,
  ⟨37778931862991555002412,9975408937,1,0⟩,
  ⟨37778931862991556050956,9975408937,1,0⟩,
  ⟨37778931862993668931596,9975408937,1,0⟩,
  ⟨34359771144,9975408938,1,0⟩,
  ⟨34359771146,9975408938,1,0⟩,
  ⟨34393325578,9975408938,1,0⟩,
  ⟨34393325580,9975408938,1,0⟩,
  ⟨1152921538966618122,9975408938,1,0⟩,
  ⟨1152921539000172556,9975408938,1,0⟩,
  ⟨37778931862991521480714,9975408938,1,0⟩,
  ⟨37778931862991555035148,9975408938,1,0⟩,
  ⟨36893488148492845066,10008962313,1,0⟩,
  ⟨36893488148492846092,10008962313,1,0⟩,
  ⟨36893488182852583436,10008962313,1,0⟩,
  ⟨36893488148492877836,10008962314,1,0⟩,
  ⟨36893488147419136009,10008962344,1,0⟩,
  ⟨36893488147419136011,10008962344,1,0⟩,
  ⟨36893488147452690443,10008962344,1,0⟩,
  ⟨36893488147419103237,10008962345,1,0⟩,
  ⟨36893488147419103239,10008962345,4,0⟩,
  ⟨36893488147419103241,10008962345,2,0⟩,
  ⟨36893488147419103271,10008962345,1,0⟩,
  ⟨36893488147419103273,10008962345,3,0⟩,
  ⟨36893488147419103275,10008962345,1,0⟩,
  ⟨36893488147419104263,10008962345,1,0⟩,
  ⟨36893488147419104265,10008962345,3,0⟩,
  ⟨36893488147419104267,10008962345,1,0⟩,
  ⟨36893488147419104297,10008962345,1,0⟩,
  ⟨36893488147419104299,10008962345,2,0⟩,
  ⟨36893488147419168777,10008962345,(-1),0⟩,
  ⟨36893488147419168779,10008962345,(-2),0⟩,
  ⟨36893488147420151815,10008962345,1,0⟩,
  ⟨36893488147420151817,10008962345,3,0⟩,
  ⟨36893488147420151819,10008962345,1,0⟩,
  ⟨36893488147420152841,10008962345,1,0⟩,
  ⟨36893488147420152843,10008962345,2,0⟩,
  ⟨36893488147452657671,10008962345,1,0⟩,
  ⟨36893488147452657673,10008962345,3,0⟩,
  ⟨36893488147452657705,10008962345,1,0⟩,
  ⟨36893488147452657707,10008962345,2,0⟩,
  ⟨36893488147452658697,10008962345,1,0⟩,
  ⟨36893488147452658699,10008962345,2,0⟩,
  ⟨36893488147452658731,10008962345,1,0⟩,
  ⟨36893488147452658733,10008962345,1,0⟩,
  ⟨36893488147452723211,10008962345,(-1),0⟩,
  ⟨36893488147452723213,10008962345,(-1),0⟩,
  ⟨36893488147453706249,10008962345,1,0⟩,
  ⟨36893488147453706251,10008962345,2,0⟩,
  ⟨36893488147453707275,10008962345,1,0⟩,
  ⟨36893488147453707277,10008962345,1,0⟩,
  ⟨36893488149566586889,10008962345,1,0⟩,
  ⟨36893488149566586891,10008962345,2,0⟩,
  ⟨36893488149566587915,10008962345,1,0⟩,
  ⟨36893488149566587917,10008962345,1,0⟩,
  ⟨36893488181778841607,10008962345,1,0⟩,
  ⟨36893488181778841609,10008962345,3,0⟩,
  ⟨36893488181778841611,10008962345,1,0⟩,
  ⟨36893488181778841641,10008962345,1,0⟩,
  ⟨36893488181778841643,10008962345,2,0⟩,
  ⟨36893488181779890185,10008962345,1,0⟩,
  ⟨36893488181779890187,10008962345,2,0⟩,
  ⟨36893488181812396041,10008962345,1,0⟩,
  ⟨36893488181812396043,10008962345,2,0⟩,
  ⟨36893488181812396075,10008962345,1,0⟩,
  ⟨36893488181812396077,10008962345,1,0⟩,
  ⟨36893488181813444619,10008962345,1,0⟩,
  ⟨36893488181813444621,10008962345,1,0⟩,
  ⟨36893488183926325259,10008962345,1,0⟩,
  ⟨36893488183926325261,10008962345,1,0⟩,
  ⟨36893488147419136009,10008962346,1,0⟩,
  ⟨36893488147419136011,10008962346,1,0⟩,
  ⟨36893488147452690443,10008962346,1,0⟩,
  ⟨36893488148492877836,10008962376,1,0⟩,
  ⟨36893488148492845066,10008962377,1,0⟩,
  ⟨36893488148492846092,10008962377,1,0⟩,
  ⟨36893488182852583436,10008962377,1,0⟩,
  ⟨36893488182852583436,10008963337,1,0⟩,
  ⟨36893488182852616204,10008963338,(-1),0⟩,
  ⟨36893488181778841609,10008963369,1,0⟩,
  ⟨36893488181778841643,10008963369,1,0⟩,
  ⟨36893488181779890187,10008963369,1,0⟩,
  ⟨36893488181812396043,10008963369,1,0⟩,
  ⟨36893488181812396077,10008963369,1,0⟩,
  ⟨36893488181813444621,10008963369,1,0⟩,
  ⟨36893488183926325261,10008963369,1,0⟩,
  ⟨36893488181778874379,10008963370,1,0⟩,
  ⟨36893488181812428813,10008963370,1,0⟩],[0, 0, 40, 39, 0, 0, 0, 0, 38],false⟩
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pathASecondSlackPureMemoNode42 : PureFullMemoNode := ⟨[0, 1, 2, 3, 5, 6, 8, 9, 11],[0, 1, 3, 4, 5, 6, 8, 9, 11],[⟨34359771145,9975406888,0,(-1)⟩,
  ⟨34393325579,9975406888,0,(-1)⟩,
  ⟨1152921538966618123,9975406888,0,(-1)⟩,
  ⟨1152921539000172557,9975406888,0,(-1)⟩,
  ⟨37778931862991521480715,9975406888,0,(-1)⟩,
  ⟨37778931862991555035149,9975406888,0,(-1)⟩,
  ⟨34359738375,9975406889,0,(-1)⟩,
  ⟨34359738409,9975406889,0,(-1)⟩,
  ⟨34360786953,9975406889,0,(-1)⟩,
  ⟨34393292809,9975406889,0,(-1)⟩,
  ⟨34393292843,9975406889,0,(-1)⟩,
  ⟨34394341387,9975406889,0,(-1)⟩,
  ⟨36507222027,9975406889,0,(-1)⟩,
  ⟨1152921538966585353,9975406889,0,(-1)⟩,
  ⟨1152921538966585387,9975406889,0,(-1)⟩,
  ⟨1152921538967633931,9975406889,0,(-1)⟩,
  ⟨1152921539000139787,9975406889,0,(-1)⟩,
  ⟨1152921539000139821,9975406889,0,(-1)⟩,
  ⟨1152921539001188365,9975406889,0,(-1)⟩,
  ⟨1152921541114069005,9975406889,0,(-1)⟩,
  ⟨37778931862991521447945,9975406889,0,(-1)⟩,
  ⟨37778931862991521447979,9975406889,0,(-1)⟩,
  ⟨37778931862991522496523,9975406889,0,(-1)⟩,
  ⟨37778931862991555002379,9975406889,0,(-1)⟩,
  ⟨37778931862991555002413,9975406889,0,(-1)⟩,
  ⟨37778931862991556050957,9975406889,0,(-1)⟩,
  ⟨37778931862993668931597,9975406889,0,(-1)⟩,
  ⟨35433512970,9975406920,0,1⟩,
  ⟨1152921540040359948,9975406920,0,1⟩,
  ⟨37778931862992595222540,9975406920,0,1⟩,
  ⟨35433480202,9975406921,0,(-1)⟩,
  ⟨1152921540040327180,9975406921,0,(-1)⟩,
  ⟨37778931862992595189772,9975406921,0,(-1)⟩,
  ⟨1073741830,9975407881,0,(-1)⟩,
  ⟨1073741832,9975407881,0,(-1)⟩,
  ⟨1073742856,9975407881,0,(-1)⟩,
  ⟨1073742858,9975407881,0,(-1)⟩,
  ⟨35433480200,9975407881,0,(-2)⟩,
  ⟨35433480202,9975407881,0,(-1)⟩,
  ⟨35433481226,9975407881,0,(-1)⟩,
  ⟨36028798092705800,9975407881,0,(-1)⟩,
  ⟨36028798092706826,9975407881,0,(-1)⟩,
  ⟨36028832452444170,9975407881,0,(-1)⟩,
  ⟨1152921505680588808,9975407881,0,(-1)⟩,
  ⟨1152921505680588810,9975407881,0,(-1)⟩,
  ⟨1152921505680589834,9975407881,0,(-1)⟩,
  ⟨1152921505680589836,9975407881,0,(-1)⟩,
  ⟨1152921540040327178,9975407881,0,(-2)⟩,
  ⟨1152921540040327180,9975407881,0,(-1)⟩,
  ⟨1152921540040328204,9975407881,0,(-1)⟩,
  ⟨1188950302699552778,9975407881,0,(-1)⟩,
  ⟨1188950302699553804,9975407881,0,(-1)⟩,
  ⟨1188950337059291148,9975407881,0,(-1)⟩,
  ⟨73786976295911948298,9975407881,0,(-1)⟩,
  ⟨73786976295911949324,9975407881,0,(-1)⟩,
  ⟨73786976330271686668,9975407881,0,(-1)⟩,
  ⟨37778931862958235451400,9975407881,0,(-1)⟩,
  ⟨37778931862958235451402,9975407881,0,(-1)⟩,
  ⟨37778931862958235452426,9975407881,0,(-1)⟩,
  ⟨37778931862958235452428,9975407881,0,(-1)⟩,
  ⟨37778931862992595189770,9975407881,0,(-2)⟩,
  ⟨37778931862992595189772,9975407881,0,(-1)⟩,
  ⟨37778931862992595190796,9975407881,0,(-1)⟩,
  ⟨37778967891755254415370,9975407881,0,(-1)⟩,
  ⟨37778967891755254416396,9975407881,0,(-1)⟩,
  ⟨37778967891789614153740,9975407881,0,(-1)⟩,
  ⟨1073774600,9975407882,0,(-1)⟩,
  ⟨1073774602,9975407882,0,(-1)⟩,
  ⟨35433512970,9975407882,0,(-1)⟩,
  ⟨36028798092738570,9975407882,0,(-1)⟩,
  ⟨1152921505680621578,9975407882,0,(-1)⟩,
  ⟨1152921505680621580,9975407882,0,(-1)⟩,
  ⟨1152921540040359948,9975407882,0,(-1)⟩,
  ⟨1188950302699585548,9975407882,0,(-1)⟩,
  ⟨73786976295911981068,9975407882,0,(-1)⟩,
  ⟨37778931862958235484170,9975407882,0,(-1)⟩,
  ⟨37778931862958235484172,9975407882,0,(-1)⟩,
  ⟨37778931862992595222540,9975407882,0,(-1)⟩,
  ⟨37778967891755254448140,9975407882,0,(-1)⟩,
  ⟨32773,9975407912,0,(-1)⟩,
  ⟨32775,9975407912,0,(-3)⟩,
  ⟨32777,9975407912,0,(-1)⟩,
  ⟨33587207,9975407912,0,(-1)⟩,
  ⟨33587209,9975407912,0,(-2)⟩,
  ⟨34359771143,9975407912,0,(-1)⟩,
  ⟨34359771145,9975407912,0,(-2)⟩,
  ⟨34393325577,9975407912,0,(-1)⟩,
  ⟨34393325579,9975407912,0,(-1)⟩,
  ⟨36028797018996743,9975407912,0,(-1)⟩,
  ⟨36028797018996745,9975407912,0,(-2)⟩,
  ⟨36028797052551177,9975407912,0,(-1)⟩,
  ⟨36028797052551179,9975407912,0,(-1)⟩,
  ⟨1152921504606879751,9975407912,0,(-1)⟩,
  ⟨1152921504606879753,9975407912,0,(-3)⟩,
  ⟨1152921504606879755,9975407912,0,(-1)⟩,
  ⟨1152921504640434185,9975407912,0,(-1)⟩,
  ⟨1152921504640434187,9975407912,0,(-2)⟩,
  ⟨1152921538966618121,9975407912,0,(-1)⟩,
  ⟨1152921538966618123,9975407912,0,(-2)⟩,
  ⟨1152921539000172555,9975407912,0,(-1)⟩,
  ⟨1152921539000172557,9975407912,0,(-1)⟩,
  ⟨1188950301625843721,9975407912,0,(-1)⟩,
  ⟨1188950301625843723,9975407912,0,(-2)⟩,
  ⟨1188950301659398155,9975407912,0,(-1)⟩,
  ⟨1188950301659398157,9975407912,0,(-1)⟩,
  ⟨73786976294838239241,9975407912,0,(-1)⟩,
  ⟨73786976294838239243,9975407912,0,(-2)⟩,
  ⟨73786976294871793675,9975407912,0,(-1)⟩,
  ⟨73786976294871793677,9975407912,0,(-1)⟩,
  ⟨37778931862957161742343,9975407912,0,(-1)⟩,
  ⟨37778931862957161742345,9975407912,0,(-3)⟩,
  ⟨37778931862957161742347,9975407912,0,(-1)⟩,
  ⟨37778931862957195296777,9975407912,0,(-1)⟩,
  ⟨37778931862957195296779,9975407912,0,(-2)⟩,
  ⟨37778931862991521480713,9975407912,0,(-1)⟩,
  ⟨37778931862991521480715,9975407912,0,(-2)⟩,
  ⟨37778931862991555035147,9975407912,0,(-1)⟩,
  ⟨37778931862991555035149,9975407912,0,(-1)⟩,
  ⟨37778967891754180706313,9975407912,0,(-1)⟩,
  ⟨37778967891754180706315,9975407912,0,(-2)⟩,
  ⟨37778967891754214260747,9975407912,0,(-1)⟩,
  ⟨37778967891754214260749,9975407912,0,(-1)⟩,
  ⟨1,9975407913,0,(-1)⟩,
  ⟨3,9975407913,0,(-6)⟩,
  ⟨5,9975407913,0,(-8)⟩,
  ⟨7,9975407913,0,(-2)⟩,
  ⟨35,9975407913,0,(-1)⟩,
  ⟨37,9975407913,0,(-5)⟩,
  ⟨39,9975407913,0,(-5)⟩,
  ⟨41,9975407913,0,(-1)⟩,
  ⟨1027,9975407913,0,(-1)⟩,
  ⟨1029,9975407913,0,(-5)⟩,
  ⟨1031,9975407913,0,(-5)⟩,
  ⟨1033,9975407913,0,(-1)⟩,
  ⟨1061,9975407913,0,(-1)⟩,
  ⟨1063,9975407913,0,(-4)⟩,
  ⟨1065,9975407913,0,(-2)⟩,
  ⟨65541,9975407913,0,1⟩,
  ⟨65543,9975407913,0,4⟩,
  ⟨65545,9975407913,0,2⟩,
  ⟨1048579,9975407913,0,(-1)⟩,
  ⟨1048581,9975407913,0,(-5)⟩,
  ⟨1048583,9975407913,0,(-5)⟩,
  ⟨1048585,9975407913,0,(-1)⟩,
  ⟨1049605,9975407913,0,(-1)⟩,
  ⟨1049607,9975407913,0,(-4)⟩,
  ⟨1049609,9975407913,0,(-2)⟩,
  ⟨33554435,9975407913,0,(-1)⟩,
  ⟨33554437,9975407913,0,(-5)⟩,
  ⟨33554439,9975407913,0,(-5)⟩,
  ⟨33554469,9975407913,0,(-1)⟩,
  ⟨33554471,9975407913,0,(-4)⟩,
  ⟨33554473,9975407913,0,(-3)⟩,
  ⟨33555461,9975407913,0,(-1)⟩,
  ⟨33555463,9975407913,0,(-4)⟩,
  ⟨33555465,9975407913,0,(-3)⟩,
  ⟨33555495,9975407913,0,(-1)⟩,
  ⟨33555497,9975407913,0,(-3)⟩,
  ⟨33555499,9975407913,0,(-1)⟩,
  ⟨33619975,9975407913,0,1⟩,
  ⟨33619977,9975407913,0,3⟩,
  ⟨33619979,9975407913,0,1⟩,
  ⟨34603013,9975407913,0,(-1)⟩,
  ⟨34603015,9975407913,0,(-4)⟩,
  ⟨34603017,9975407913,0,(-3)⟩,
  ⟨34604039,9975407913,0,(-1)⟩,
  ⟨34604041,9975407913,0,(-3)⟩,
  ⟨34604043,9975407913,0,(-1)⟩,
  ⟨2147483653,9975407913,0,(-1)⟩,
  ⟨2147483655,9975407913,0,(-4)⟩,
  ⟨2147483657,9975407913,0,(-3)⟩,
  ⟨2147484679,9975407913,0,(-1)⟩,
  ⟨2147484681,9975407913,0,(-3)⟩,
  ⟨2147484683,9975407913,0,(-1)⟩,
  ⟨34359738371,9975407913,0,(-2)⟩,
  ⟨34359738373,9975407913,0,(-10)⟩,
  ⟨34359738375,9975407913,0,(-9)⟩,
  ⟨34359738377,9975407913,0,(-1)⟩,
  ⟨34359738405,9975407913,0,(-2)⟩,
  ⟨34359738407,9975407913,0,(-8)⟩,
  ⟨34359738409,9975407913,0,(-4)⟩,
  ⟨34359739397,9975407913,0,(-1)⟩,
  ⟨34359739399,9975407913,0,(-4)⟩,
  ⟨34359739401,9975407913,0,(-2)⟩,
  ⟨34359739431,9975407913,0,(-1)⟩,
  ⟨34359739433,9975407913,0,(-3)⟩,
  ⟨34359803911,9975407913,0,1⟩,
  ⟨34359803913,9975407913,0,3⟩,
  ⟨34360786949,9975407913,0,(-2)⟩,
  ⟨34360786951,9975407913,0,(-8)⟩,
  ⟨34360786953,9975407913,0,(-4)⟩,
  ⟨34360787975,9975407913,0,(-1)⟩,
  ⟨34360787977,9975407913,0,(-3)⟩,
  ⟨34393292805,9975407913,0,(-2)⟩,
  ⟨34393292807,9975407913,0,(-8)⟩,
  ⟨34393292809,9975407913,0,(-5)⟩,
  ⟨34393292839,9975407913,0,(-2)⟩,
  ⟨34393292841,9975407913,0,(-6)⟩,
  ⟨34393292843,9975407913,0,(-2)⟩,
  ⟨34393293831,9975407913,0,(-1)⟩,
  ⟨34393293833,9975407913,0,(-3)⟩,
  ⟨34393293835,9975407913,0,(-1)⟩,
  ⟨34393293865,9975407913,0,(-1)⟩,
  ⟨34393293867,9975407913,0,(-2)⟩,
  ⟨34393358345,9975407913,0,1⟩,
  ⟨34393358347,9975407913,0,2⟩,
  ⟨34394341383,9975407913,0,(-2)⟩,
  ⟨34394341385,9975407913,0,(-6)⟩,
  ⟨34394341387,9975407913,0,(-2)⟩,
  ⟨34394342409,9975407913,0,(-1)⟩,
  ⟨34394342411,9975407913,0,(-2)⟩,
  ⟨36507222023,9975407913,0,(-2)⟩,
  ⟨36507222025,9975407913,0,(-6)⟩,
  ⟨36507222027,9975407913,0,(-2)⟩,
  ⟨36507223049,9975407913,0,(-1)⟩,
  ⟨36507223051,9975407913,0,(-2)⟩,
  ⟨36028797018963971,9975407913,0,(-1)⟩,
  ⟨36028797018963973,9975407913,0,(-5)⟩,
  ⟨36028797018963975,9975407913,0,(-4)⟩,
  ⟨36028797018964005,9975407913,0,(-1)⟩,
  ⟨36028797018964007,9975407913,0,(-4)⟩,
  ⟨36028797018964009,9975407913,0,(-2)⟩,
  ⟨36028797018964997,9975407913,0,(-1)⟩,
  ⟨36028797018964999,9975407913,0,(-4)⟩,
  ⟨36028797018965001,9975407913,0,(-2)⟩,
  ⟨36028797018965031,9975407913,0,(-1)⟩,
  ⟨36028797018965033,9975407913,0,(-3)⟩,
  ⟨36028797019029511,9975407913,0,1⟩,
  ⟨36028797019029513,9975407913,0,3⟩,
  ⟨36028797020012549,9975407913,0,(-1)⟩,
  ⟨36028797020012551,9975407913,0,(-4)⟩,
  ⟨36028797020012553,9975407913,0,(-2)⟩,
  ⟨36028797020013575,9975407913,0,(-1)⟩,
  ⟨36028797020013577,9975407913,0,(-3)⟩,
  ⟨36028797052518405,9975407913,0,(-1)⟩,
  ⟨36028797052518407,9975407913,0,(-4)⟩,
  ⟨36028797052518409,9975407913,0,(-2)⟩,
  ⟨36028797052518439,9975407913,0,(-1)⟩,
  ⟨36028797052518441,9975407913,0,(-3)⟩,
  ⟨36028797052518443,9975407913,0,(-1)⟩,
  ⟨36028797052519431,9975407913,0,(-1)⟩,
  ⟨36028797052519433,9975407913,0,(-3)⟩,
  ⟨36028797052519435,9975407913,0,(-1)⟩,
  ⟨36028797052519465,9975407913,0,(-1)⟩,
  ⟨36028797052519467,9975407913,0,(-2)⟩,
  ⟨36028797052583945,9975407913,0,1⟩,
  ⟨36028797052583947,9975407913,0,2⟩,
  ⟨36028797053566983,9975407913,0,(-1)⟩,
  ⟨36028797053566985,9975407913,0,(-3)⟩,
  ⟨36028797053566987,9975407913,0,(-1)⟩,
  ⟨36028797053568009,9975407913,0,(-1)⟩,
  ⟨36028797053568011,9975407913,0,(-2)⟩,
  ⟨36028799166447623,9975407913,0,(-1)⟩,
  ⟨36028799166447625,9975407913,0,(-3)⟩,
  ⟨36028799166447627,9975407913,0,(-1)⟩,
  ⟨36028799166448649,9975407913,0,(-1)⟩,
  ⟨36028799166448651,9975407913,0,(-2)⟩,
  ⟨36028831378702341,9975407913,0,(-1)⟩,
  ⟨36028831378702343,9975407913,0,(-4)⟩,
  ⟨36028831378702345,9975407913,0,(-2)⟩,
  ⟨36028831378702375,9975407913,0,(-1)⟩,
  ⟨36028831378702377,9975407913,0,(-3)⟩,
  ⟨36028831379750919,9975407913,0,(-1)⟩,
  ⟨36028831379750921,9975407913,0,(-3)⟩,
  ⟨36028831412256775,9975407913,0,(-1)⟩,
  ⟨36028831412256777,9975407913,0,(-3)⟩,
  ⟨36028831412256779,9975407913,0,(-1)⟩,
  ⟨36028831412256809,9975407913,0,(-1)⟩,
  ⟨36028831412256811,9975407913,0,(-2)⟩,
  ⟨36028831413305353,9975407913,0,(-1)⟩,
  ⟨36028831413305355,9975407913,0,(-2)⟩,
  ⟨36028833526185993,9975407913,0,(-1)⟩,
  ⟨36028833526185995,9975407913,0,(-2)⟩,
  ⟨1152921504606846979,9975407913,0,(-1)⟩,
  ⟨1152921504606846981,9975407913,0,(-6)⟩,
  ⟨1152921504606846983,9975407913,0,(-8)⟩,
  ⟨1152921504606846985,9975407913,0,(-2)⟩,
  ⟨1152921504606847013,9975407913,0,(-1)⟩,
  ⟨1152921504606847015,9975407913,0,(-5)⟩,
  ⟨1152921504606847017,9975407913,0,(-5)⟩,
  ⟨1152921504606847019,9975407913,0,(-1)⟩,
  ⟨1152921504606848005,9975407913,0,(-1)⟩,
  ⟨1152921504606848007,9975407913,0,(-5)⟩,
  ⟨1152921504606848009,9975407913,0,(-5)⟩,
  ⟨1152921504606848011,9975407913,0,(-1)⟩,
  ⟨1152921504606848039,9975407913,0,(-1)⟩,
  ⟨1152921504606848041,9975407913,0,(-4)⟩,
  ⟨1152921504606848043,9975407913,0,(-2)⟩,
  ⟨1152921504606912519,9975407913,0,1⟩,
  ⟨1152921504606912521,9975407913,0,4⟩,
  ⟨1152921504606912523,9975407913,0,2⟩,
  ⟨1152921504607895557,9975407913,0,(-1)⟩,
  ⟨1152921504607895559,9975407913,0,(-5)⟩,
  ⟨1152921504607895561,9975407913,0,(-5)⟩,
  ⟨1152921504607895563,9975407913,0,(-1)⟩,
  ⟨1152921504607896583,9975407913,0,(-1)⟩,
  ⟨1152921504607896585,9975407913,0,(-4)⟩,
  ⟨1152921504607896587,9975407913,0,(-2)⟩,
  ⟨1152921504640401413,9975407913,0,(-1)⟩,
  ⟨1152921504640401415,9975407913,0,(-5)⟩,
  ⟨1152921504640401417,9975407913,0,(-5)⟩,
  ⟨1152921504640401447,9975407913,0,(-1)⟩,
  ⟨1152921504640401449,9975407913,0,(-4)⟩,
  ⟨1152921504640401451,9975407913,0,(-3)⟩,
  ⟨1152921504640402439,9975407913,0,(-1)⟩,
  ⟨1152921504640402441,9975407913,0,(-4)⟩,
  ⟨1152921504640402443,9975407913,0,(-3)⟩,
  ⟨1152921504640402473,9975407913,0,(-1)⟩,
  ⟨1152921504640402475,9975407913,0,(-3)⟩,
  ⟨1152921504640402477,9975407913,0,(-1)⟩,
  ⟨1152921504640466953,9975407913,0,1⟩,
  ⟨1152921504640466955,9975407913,0,3⟩,
  ⟨1152921504640466957,9975407913,0,1⟩,
  ⟨1152921504641449991,9975407913,0,(-1)⟩,
  ⟨1152921504641449993,9975407913,0,(-4)⟩,
  ⟨1152921504641449995,9975407913,0,(-3)⟩,
  ⟨1152921504641451017,9975407913,0,(-1)⟩,
  ⟨1152921504641451019,9975407913,0,(-3)⟩,
  ⟨1152921504641451021,9975407913,0,(-1)⟩,
  ⟨1152921506754330631,9975407913,0,(-1)⟩,
  ⟨1152921506754330633,9975407913,0,(-4)⟩,
  ⟨1152921506754330635,9975407913,0,(-3)⟩,
  ⟨1152921506754331657,9975407913,0,(-1)⟩,
  ⟨1152921506754331659,9975407913,0,(-3)⟩,
  ⟨1152921506754331661,9975407913,0,(-1)⟩,
  ⟨1152921538966585349,9975407913,0,(-2)⟩,
  ⟨1152921538966585351,9975407913,0,(-10)⟩,
  ⟨1152921538966585353,9975407913,0,(-9)⟩,
  ⟨1152921538966585355,9975407913,0,(-1)⟩,
  ⟨1152921538966585383,9975407913,0,(-2)⟩,
  ⟨1152921538966585385,9975407913,0,(-8)⟩,
  ⟨1152921538966585387,9975407913,0,(-4)⟩,
  ⟨1152921538966586375,9975407913,0,(-1)⟩,
  ⟨1152921538966586377,9975407913,0,(-4)⟩,
  ⟨1152921538966586379,9975407913,0,(-2)⟩,
  ⟨1152921538966586409,9975407913,0,(-1)⟩,
  ⟨1152921538966586411,9975407913,0,(-3)⟩,
  ⟨1152921538966650889,9975407913,0,1⟩,
  ⟨1152921538966650891,9975407913,0,3⟩,
  ⟨1152921538967633927,9975407913,0,(-2)⟩,
  ⟨1152921538967633929,9975407913,0,(-8)⟩,
  ⟨1152921538967633931,9975407913,0,(-4)⟩,
  ⟨1152921538967634953,9975407913,0,(-1)⟩,
  ⟨1152921538967634955,9975407913,0,(-3)⟩,
  ⟨1152921539000139783,9975407913,0,(-2)⟩,
  ⟨1152921539000139785,9975407913,0,(-8)⟩,
  ⟨1152921539000139787,9975407913,0,(-5)⟩,
  ⟨1152921539000139817,9975407913,0,(-2)⟩,
  ⟨1152921539000139819,9975407913,0,(-6)⟩,
  ⟨1152921539000139821,9975407913,0,(-2)⟩,
  ⟨1152921539000140809,9975407913,0,(-1)⟩,
  ⟨1152921539000140811,9975407913,0,(-3)⟩,
  ⟨1152921539000140813,9975407913,0,(-1)⟩,
  ⟨1152921539000140843,9975407913,0,(-1)⟩,
  ⟨1152921539000140845,9975407913,0,(-2)⟩,
  ⟨1152921539000205323,9975407913,0,1⟩,
  ⟨1152921539000205325,9975407913,0,2⟩,
  ⟨1152921539001188361,9975407913,0,(-2)⟩,
  ⟨1152921539001188363,9975407913,0,(-6)⟩,
  ⟨1152921539001188365,9975407913,0,(-2)⟩,
  ⟨1152921539001189387,9975407913,0,(-1)⟩,
  ⟨1152921539001189389,9975407913,0,(-2)⟩,
  ⟨1152921541114069001,9975407913,0,(-2)⟩,
  ⟨1152921541114069003,9975407913,0,(-6)⟩,
  ⟨1152921541114069005,9975407913,0,(-2)⟩,
  ⟨1152921541114070027,9975407913,0,(-1)⟩,
  ⟨1152921541114070029,9975407913,0,(-2)⟩,
  ⟨1188950301625810949,9975407913,0,(-1)⟩,
  ⟨1188950301625810951,9975407913,0,(-5)⟩,
  ⟨1188950301625810953,9975407913,0,(-4)⟩,
  ⟨1188950301625810983,9975407913,0,(-1)⟩,
  ⟨1188950301625810985,9975407913,0,(-4)⟩,
  ⟨1188950301625810987,9975407913,0,(-2)⟩,
  ⟨1188950301625811975,9975407913,0,(-1)⟩,
  ⟨1188950301625811977,9975407913,0,(-4)⟩,
  ⟨1188950301625811979,9975407913,0,(-2)⟩,
  ⟨1188950301625812009,9975407913,0,(-1)⟩,
  ⟨1188950301625812011,9975407913,0,(-3)⟩,
  ⟨1188950301625876489,9975407913,0,1⟩,
  ⟨1188950301625876491,9975407913,0,3⟩,
  ⟨1188950301626859527,9975407913,0,(-1)⟩,
  ⟨1188950301626859529,9975407913,0,(-4)⟩,
  ⟨1188950301626859531,9975407913,0,(-2)⟩,
  ⟨1188950301626860553,9975407913,0,(-1)⟩,
  ⟨1188950301626860555,9975407913,0,(-3)⟩,
  ⟨1188950301659365383,9975407913,0,(-1)⟩,
  ⟨1188950301659365385,9975407913,0,(-4)⟩,
  ⟨1188950301659365387,9975407913,0,(-2)⟩,
  ⟨1188950301659365417,9975407913,0,(-1)⟩,
  ⟨1188950301659365419,9975407913,0,(-3)⟩,
  ⟨1188950301659365421,9975407913,0,(-1)⟩,
  ⟨1188950301659366409,9975407913,0,(-1)⟩,
  ⟨1188950301659366411,9975407913,0,(-3)⟩,
  ⟨1188950301659366413,9975407913,0,(-1)⟩,
  ⟨1188950301659366443,9975407913,0,(-1)⟩,
  ⟨1188950301659366445,9975407913,0,(-2)⟩,
  ⟨1188950301659430923,9975407913,0,1⟩,
  ⟨1188950301659430925,9975407913,0,2⟩,
  ⟨1188950301660413961,9975407913,0,(-1)⟩,
  ⟨1188950301660413963,9975407913,0,(-3)⟩,
  ⟨1188950301660413965,9975407913,0,(-1)⟩,
  ⟨1188950301660414987,9975407913,0,(-1)⟩,
  ⟨1188950301660414989,9975407913,0,(-2)⟩,
  ⟨1188950303773294601,9975407913,0,(-1)⟩,
  ⟨1188950303773294603,9975407913,0,(-3)⟩,
  ⟨1188950303773294605,9975407913,0,(-1)⟩,
  ⟨1188950303773295627,9975407913,0,(-1)⟩,
  ⟨1188950303773295629,9975407913,0,(-2)⟩,
  ⟨1188950335985549319,9975407913,0,(-1)⟩,
  ⟨1188950335985549321,9975407913,0,(-4)⟩,
  ⟨1188950335985549323,9975407913,0,(-2)⟩,
  ⟨1188950335985549353,9975407913,0,(-1)⟩,
  ⟨1188950335985549355,9975407913,0,(-3)⟩,
  ⟨1188950335986597897,9975407913,0,(-1)⟩,
  ⟨1188950335986597899,9975407913,0,(-3)⟩,
  ⟨1188950336019103753,9975407913,0,(-1)⟩,
  ⟨1188950336019103755,9975407913,0,(-3)⟩,
  ⟨1188950336019103757,9975407913,0,(-1)⟩,
  ⟨1188950336019103787,9975407913,0,(-1)⟩,
  ⟨1188950336019103789,9975407913,0,(-2)⟩,
  ⟨1188950336020152331,9975407913,0,(-1)⟩,
  ⟨1188950336020152333,9975407913,0,(-2)⟩,
  ⟨1188950338133032971,9975407913,0,(-1)⟩,
  ⟨1188950338133032973,9975407913,0,(-2)⟩,
  ⟨73786976294838206469,9975407913,0,(-1)⟩,
  ⟨73786976294838206471,9975407913,0,(-5)⟩,
  ⟨73786976294838206473,9975407913,0,(-4)⟩,
  ⟨73786976294838206503,9975407913,0,(-1)⟩,
  ⟨73786976294838206505,9975407913,0,(-4)⟩,
  ⟨73786976294838206507,9975407913,0,(-2)⟩,
  ⟨73786976294838207495,9975407913,0,(-1)⟩,
  ⟨73786976294838207497,9975407913,0,(-4)⟩,
  ⟨73786976294838207499,9975407913,0,(-2)⟩,
  ⟨73786976294838207529,9975407913,0,(-1)⟩,
  ⟨73786976294838207531,9975407913,0,(-3)⟩,
  ⟨73786976294838272009,9975407913,0,1⟩,
  ⟨73786976294838272011,9975407913,0,3⟩,
  ⟨73786976294839255047,9975407913,0,(-1)⟩,
  ⟨73786976294839255049,9975407913,0,(-4)⟩,
  ⟨73786976294839255051,9975407913,0,(-2)⟩,
  ⟨73786976294839256073,9975407913,0,(-1)⟩,
  ⟨73786976294839256075,9975407913,0,(-3)⟩,
  ⟨73786976294871760903,9975407913,0,(-1)⟩,
  ⟨73786976294871760905,9975407913,0,(-4)⟩,
  ⟨73786976294871760907,9975407913,0,(-2)⟩,
  ⟨73786976294871760937,9975407913,0,(-1)⟩,
  ⟨73786976294871760939,9975407913,0,(-3)⟩,
  ⟨73786976294871760941,9975407913,0,(-1)⟩,
  ⟨73786976294871761929,9975407913,0,(-1)⟩,
  ⟨73786976294871761931,9975407913,0,(-3)⟩,
  ⟨73786976294871761933,9975407913,0,(-1)⟩,
  ⟨73786976294871761963,9975407913,0,(-1)⟩,
  ⟨73786976294871761965,9975407913,0,(-2)⟩,
  ⟨73786976294871826443,9975407913,0,1⟩,
  ⟨73786976294871826445,9975407913,0,2⟩,
  ⟨73786976294872809481,9975407913,0,(-1)⟩,
  ⟨73786976294872809483,9975407913,0,(-3)⟩,
  ⟨73786976294872809485,9975407913,0,(-1)⟩,
  ⟨73786976294872810507,9975407913,0,(-1)⟩,
  ⟨73786976294872810509,9975407913,0,(-2)⟩,
  ⟨73786976296985690121,9975407913,0,(-1)⟩,
  ⟨73786976296985690123,9975407913,0,(-3)⟩,
  ⟨73786976296985690125,9975407913,0,(-1)⟩,
  ⟨73786976296985691147,9975407913,0,(-1)⟩,
  ⟨73786976296985691149,9975407913,0,(-2)⟩,
  ⟨73786976329197944839,9975407913,0,(-1)⟩,
  ⟨73786976329197944841,9975407913,0,(-4)⟩,
  ⟨73786976329197944843,9975407913,0,(-2)⟩,
  ⟨73786976329197944873,9975407913,0,(-1)⟩,
  ⟨73786976329197944875,9975407913,0,(-3)⟩,
  ⟨73786976329198993417,9975407913,0,(-1)⟩,
  ⟨73786976329198993419,9975407913,0,(-3)⟩,
  ⟨73786976329231499273,9975407913,0,(-1)⟩,
  ⟨73786976329231499275,9975407913,0,(-3)⟩,
  ⟨73786976329231499277,9975407913,0,(-1)⟩,
  ⟨73786976329231499307,9975407913,0,(-1)⟩,
  ⟨73786976329231499309,9975407913,0,(-2)⟩,
  ⟨73786976329232547851,9975407913,0,(-1)⟩,
  ⟨73786976329232547853,9975407913,0,(-2)⟩,
  ⟨73786976331345428491,9975407913,0,(-1)⟩,
  ⟨73786976331345428493,9975407913,0,(-2)⟩,
  ⟨37778931862957161709571,9975407913,0,(-1)⟩,
  ⟨37778931862957161709573,9975407913,0,(-6)⟩,
  ⟨37778931862957161709575,9975407913,0,(-8)⟩,
  ⟨37778931862957161709577,9975407913,0,(-2)⟩,
  ⟨37778931862957161709605,9975407913,0,(-1)⟩,
  ⟨37778931862957161709607,9975407913,0,(-5)⟩,
  ⟨37778931862957161709609,9975407913,0,(-5)⟩,
  ⟨37778931862957161709611,9975407913,0,(-1)⟩,
  ⟨37778931862957161710597,9975407913,0,(-1)⟩,
  ⟨37778931862957161710599,9975407913,0,(-5)⟩,
  ⟨37778931862957161710601,9975407913,0,(-5)⟩,
  ⟨37778931862957161710603,9975407913,0,(-1)⟩,
  ⟨37778931862957161710631,9975407913,0,(-1)⟩,
  ⟨37778931862957161710633,9975407913,0,(-4)⟩,
  ⟨37778931862957161710635,9975407913,0,(-2)⟩,
  ⟨37778931862957161775111,9975407913,0,1⟩,
  ⟨37778931862957161775113,9975407913,0,4⟩,
  ⟨37778931862957161775115,9975407913,0,2⟩,
  ⟨37778931862957162758149,9975407913,0,(-1)⟩,
  ⟨37778931862957162758151,9975407913,0,(-5)⟩,
  ⟨37778931862957162758153,9975407913,0,(-5)⟩,
  ⟨37778931862957162758155,9975407913,0,(-1)⟩,
  ⟨37778931862957162759175,9975407913,0,(-1)⟩,
  ⟨37778931862957162759177,9975407913,0,(-4)⟩,
  ⟨37778931862957162759179,9975407913,0,(-2)⟩,
  ⟨37778931862957195264005,9975407913,0,(-1)⟩,
  ⟨37778931862957195264007,9975407913,0,(-5)⟩,
  ⟨37778931862957195264009,9975407913,0,(-5)⟩,
  ⟨37778931862957195264039,9975407913,0,(-1)⟩,
  ⟨37778931862957195264041,9975407913,0,(-4)⟩,
  ⟨37778931862957195264043,9975407913,0,(-3)⟩,
  ⟨37778931862957195265031,9975407913,0,(-1)⟩,
  ⟨37778931862957195265033,9975407913,0,(-4)⟩,
  ⟨37778931862957195265035,9975407913,0,(-3)⟩,
  ⟨37778931862957195265065,9975407913,0,(-1)⟩,
  ⟨37778931862957195265067,9975407913,0,(-3)⟩,
  ⟨37778931862957195265069,9975407913,0,(-1)⟩,
  ⟨37778931862957195329545,9975407913,0,1⟩,
  ⟨37778931862957195329547,9975407913,0,3⟩,
  ⟨37778931862957195329549,9975407913,0,1⟩,
  ⟨37778931862957196312583,9975407913,0,(-1)⟩,
  ⟨37778931862957196312585,9975407913,0,(-4)⟩,
  ⟨37778931862957196312587,9975407913,0,(-3)⟩,
  ⟨37778931862957196313609,9975407913,0,(-1)⟩,
  ⟨37778931862957196313611,9975407913,0,(-3)⟩,
  ⟨37778931862957196313613,9975407913,0,(-1)⟩,
  ⟨37778931862959309193223,9975407913,0,(-1)⟩,
  ⟨37778931862959309193225,9975407913,0,(-4)⟩,
  ⟨37778931862959309193227,9975407913,0,(-3)⟩,
  ⟨37778931862959309194249,9975407913,0,(-1)⟩,
  ⟨37778931862959309194251,9975407913,0,(-3)⟩,
  ⟨37778931862959309194253,9975407913,0,(-1)⟩,
  ⟨37778931862991521447941,9975407913,0,(-2)⟩,
  ⟨37778931862991521447943,9975407913,0,(-10)⟩,
  ⟨37778931862991521447945,9975407913,0,(-9)⟩,
  ⟨37778931862991521447947,9975407913,0,(-1)⟩,
  ⟨37778931862991521447975,9975407913,0,(-2)⟩,
  ⟨37778931862991521447977,9975407913,0,(-8)⟩,
  ⟨37778931862991521447979,9975407913,0,(-4)⟩,
  ⟨37778931862991521448967,9975407913,0,(-1)⟩,
  ⟨37778931862991521448969,9975407913,0,(-4)⟩,
  ⟨37778931862991521448971,9975407913,0,(-2)⟩,
  ⟨37778931862991521449001,9975407913,0,(-1)⟩,
  ⟨37778931862991521449003,9975407913,0,(-3)⟩,
  ⟨37778931862991521513481,9975407913,0,1⟩,
  ⟨37778931862991521513483,9975407913,0,3⟩,
  ⟨37778931862991522496519,9975407913,0,(-2)⟩,
  ⟨37778931862991522496521,9975407913,0,(-8)⟩,
  ⟨37778931862991522496523,9975407913,0,(-4)⟩,
  ⟨37778931862991522497545,9975407913,0,(-1)⟩,
  ⟨37778931862991522497547,9975407913,0,(-3)⟩,
  ⟨37778931862991555002375,9975407913,0,(-2)⟩,
  ⟨37778931862991555002377,9975407913,0,(-8)⟩,
  ⟨37778931862991555002379,9975407913,0,(-5)⟩,
  ⟨37778931862991555002409,9975407913,0,(-2)⟩,
  ⟨37778931862991555002411,9975407913,0,(-6)⟩,
  ⟨37778931862991555002413,9975407913,0,(-2)⟩,
  ⟨37778931862991555003401,9975407913,0,(-1)⟩,
  ⟨37778931862991555003403,9975407913,0,(-3)⟩,
  ⟨37778931862991555003405,9975407913,0,(-1)⟩,
  ⟨37778931862991555003435,9975407913,0,(-1)⟩,
  ⟨37778931862991555003437,9975407913,0,(-2)⟩,
  ⟨37778931862991555067915,9975407913,0,1⟩,
  ⟨37778931862991555067917,9975407913,0,2⟩,
  ⟨37778931862991556050953,9975407913,0,(-2)⟩,
  ⟨37778931862991556050955,9975407913,0,(-6)⟩,
  ⟨37778931862991556050957,9975407913,0,(-2)⟩,
  ⟨37778931862991556051979,9975407913,0,(-1)⟩,
  ⟨37778931862991556051981,9975407913,0,(-2)⟩,
  ⟨37778931862993668931593,9975407913,0,(-2)⟩,
  ⟨37778931862993668931595,9975407913,0,(-6)⟩,
  ⟨37778931862993668931597,9975407913,0,(-2)⟩,
  ⟨37778931862993668932619,9975407913,0,(-1)⟩,
  ⟨37778931862993668932621,9975407913,0,(-2)⟩,
  ⟨37778967891754180673541,9975407913,0,(-1)⟩,
  ⟨37778967891754180673543,9975407913,0,(-5)⟩,
  ⟨37778967891754180673545,9975407913,0,(-4)⟩,
  ⟨37778967891754180673575,9975407913,0,(-1)⟩,
  ⟨37778967891754180673577,9975407913,0,(-4)⟩,
  ⟨37778967891754180673579,9975407913,0,(-2)⟩,
  ⟨37778967891754180674567,9975407913,0,(-1)⟩,
  ⟨37778967891754180674569,9975407913,0,(-4)⟩,
  ⟨37778967891754180674571,9975407913,0,(-2)⟩,
  ⟨37778967891754180674601,9975407913,0,(-1)⟩,
  ⟨37778967891754180674603,9975407913,0,(-3)⟩,
  ⟨37778967891754180739081,9975407913,0,1⟩,
  ⟨37778967891754180739083,9975407913,0,3⟩,
  ⟨37778967891754181722119,9975407913,0,(-1)⟩,
  ⟨37778967891754181722121,9975407913,0,(-4)⟩,
  ⟨37778967891754181722123,9975407913,0,(-2)⟩,
  ⟨37778967891754181723145,9975407913,0,(-1)⟩,
  ⟨37778967891754181723147,9975407913,0,(-3)⟩,
  ⟨37778967891754214227975,9975407913,0,(-1)⟩,
  ⟨37778967891754214227977,9975407913,0,(-4)⟩,
  ⟨37778967891754214227979,9975407913,0,(-2)⟩,
  ⟨37778967891754214228009,9975407913,0,(-1)⟩,
  ⟨37778967891754214228011,9975407913,0,(-3)⟩,
  ⟨37778967891754214228013,9975407913,0,(-1)⟩,
  ⟨37778967891754214229001,9975407913,0,(-1)⟩,
  ⟨37778967891754214229003,9975407913,0,(-3)⟩,
  ⟨37778967891754214229005,9975407913,0,(-1)⟩,
  ⟨37778967891754214229035,9975407913,0,(-1)⟩,
  ⟨37778967891754214229037,9975407913,0,(-2)⟩,
  ⟨37778967891754214293515,9975407913,0,1⟩,
  ⟨37778967891754214293517,9975407913,0,2⟩,
  ⟨37778967891754215276553,9975407913,0,(-1)⟩,
  ⟨37778967891754215276555,9975407913,0,(-3)⟩,
  ⟨37778967891754215276557,9975407913,0,(-1)⟩,
  ⟨37778967891754215277579,9975407913,0,(-1)⟩,
  ⟨37778967891754215277581,9975407913,0,(-2)⟩,
  ⟨37778967891756328157193,9975407913,0,(-1)⟩,
  ⟨37778967891756328157195,9975407913,0,(-3)⟩,
  ⟨37778967891756328157197,9975407913,0,(-1)⟩,
  ⟨37778967891756328158219,9975407913,0,(-1)⟩,
  ⟨37778967891756328158221,9975407913,0,(-2)⟩,
  ⟨37778967891788540411911,9975407913,0,(-1)⟩,
  ⟨37778967891788540411913,9975407913,0,(-4)⟩,
  ⟨37778967891788540411915,9975407913,0,(-2)⟩,
  ⟨37778967891788540411945,9975407913,0,(-1)⟩,
  ⟨37778967891788540411947,9975407913,0,(-3)⟩,
  ⟨37778967891788541460489,9975407913,0,(-1)⟩,
  ⟨37778967891788541460491,9975407913,0,(-3)⟩,
  ⟨37778967891788573966345,9975407913,0,(-1)⟩,
  ⟨37778967891788573966347,9975407913,0,(-3)⟩,
  ⟨37778967891788573966349,9975407913,0,(-1)⟩,
  ⟨37778967891788573966379,9975407913,0,(-1)⟩,
  ⟨37778967891788573966381,9975407913,0,(-2)⟩,
  ⟨37778967891788575014923,9975407913,0,(-1)⟩,
  ⟨37778967891788575014925,9975407913,0,(-2)⟩,
  ⟨37778967891790687895563,9975407913,0,(-1)⟩,
  ⟨37778967891790687895565,9975407913,0,(-2)⟩,
  ⟨32773,9975407914,0,(-1)⟩,
  ⟨32775,9975407914,0,(-3)⟩,
  ⟨32777,9975407914,0,(-1)⟩,
  ⟨33587207,9975407914,0,(-1)⟩,
  ⟨33587209,9975407914,0,(-2)⟩,
  ⟨34359771143,9975407914,0,(-1)⟩,
  ⟨34359771145,9975407914,0,(-2)⟩,
  ⟨34393325577,9975407914,0,(-1)⟩,
  ⟨34393325579,9975407914,0,(-1)⟩,
  ⟨36028797018996743,9975407914,0,(-1)⟩,
  ⟨36028797018996745,9975407914,0,(-2)⟩,
  ⟨36028797052551177,9975407914,0,(-1)⟩,
  ⟨36028797052551179,9975407914,0,(-1)⟩,
  ⟨1152921504606879751,9975407914,0,(-1)⟩,
  ⟨1152921504606879753,9975407914,0,(-3)⟩,
  ⟨1152921504606879755,9975407914,0,(-1)⟩,
  ⟨1152921504640434185,9975407914,0,(-1)⟩,
  ⟨1152921504640434187,9975407914,0,(-2)⟩,
  ⟨1152921538966618121,9975407914,0,(-1)⟩,
  ⟨1152921538966618123,9975407914,0,(-2)⟩,
  ⟨1152921539000172555,9975407914,0,(-1)⟩,
  ⟨1152921539000172557,9975407914,0,(-1)⟩,
  ⟨1188950301625843721,9975407914,0,(-1)⟩,
  ⟨1188950301625843723,9975407914,0,(-2)⟩,
  ⟨1188950301659398155,9975407914,0,(-1)⟩,
  ⟨1188950301659398157,9975407914,0,(-1)⟩,
  ⟨73786976294838239241,9975407914,0,(-1)⟩,
  ⟨73786976294838239243,9975407914,0,(-2)⟩,
  ⟨73786976294871793675,9975407914,0,(-1)⟩,
  ⟨73786976294871793677,9975407914,0,(-1)⟩,
  ⟨37778931862957161742343,9975407914,0,(-1)⟩,
  ⟨37778931862957161742345,9975407914,0,(-3)⟩,
  ⟨37778931862957161742347,9975407914,0,(-1)⟩,
  ⟨37778931862957195296777,9975407914,0,(-1)⟩,
  ⟨37778931862957195296779,9975407914,0,(-2)⟩,
  ⟨37778931862991521480713,9975407914,0,(-1)⟩,
  ⟨37778931862991521480715,9975407914,0,(-2)⟩,
  ⟨37778931862991555035147,9975407914,0,(-1)⟩,
  ⟨37778931862991555035149,9975407914,0,(-1)⟩,
  ⟨37778967891754180706313,9975407914,0,(-1)⟩,
  ⟨37778967891754180706315,9975407914,0,(-2)⟩,
  ⟨37778967891754214260747,9975407914,0,(-1)⟩,
  ⟨37778967891754214260749,9975407914,0,(-1)⟩,
  ⟨1073774600,9975407944,0,(-1)⟩,
  ⟨1073774602,9975407944,0,(-1)⟩,
  ⟨35433512970,9975407944,0,(-1)⟩,
  ⟨36028798092738570,9975407944,0,(-1)⟩,
  ⟨1152921505680621578,9975407944,0,(-1)⟩,
  ⟨1152921505680621580,9975407944,0,(-1)⟩,
  ⟨1152921540040359948,9975407944,0,(-1)⟩,
  ⟨1188950302699585548,9975407944,0,(-1)⟩,
  ⟨73786976295911981068,9975407944,0,(-1)⟩,
  ⟨37778931862958235484170,9975407944,0,(-1)⟩,
  ⟨37778931862958235484172,9975407944,0,(-1)⟩,
  ⟨37778931862992595222540,9975407944,0,(-1)⟩,
  ⟨37778967891755254448140,9975407944,0,(-1)⟩,
  ⟨1073741830,9975407945,0,(-1)⟩,
  ⟨1073741832,9975407945,0,(-1)⟩,
  ⟨1073742856,9975407945,0,(-1)⟩,
  ⟨1073742858,9975407945,0,(-1)⟩,
  ⟨35433480200,9975407945,0,(-2)⟩,
  ⟨35433480202,9975407945,0,(-1)⟩,
  ⟨35433481226,9975407945,0,(-1)⟩,
  ⟨36028798092705800,9975407945,0,(-1)⟩,
  ⟨36028798092706826,9975407945,0,(-1)⟩,
  ⟨36028832452444170,9975407945,0,(-1)⟩,
  ⟨1152921505680588808,9975407945,0,(-1)⟩,
  ⟨1152921505680588810,9975407945,0,(-1)⟩,
  ⟨1152921505680589834,9975407945,0,(-1)⟩,
  ⟨1152921505680589836,9975407945,0,(-1)⟩,
  ⟨1152921540040327178,9975407945,0,(-2)⟩,
  ⟨1152921540040327180,9975407945,0,(-1)⟩,
  ⟨1152921540040328204,9975407945,0,(-1)⟩,
  ⟨1188950302699552778,9975407945,0,(-1)⟩,
  ⟨1188950302699553804,9975407945,0,(-1)⟩,
  ⟨1188950337059291148,9975407945,0,(-1)⟩,
  ⟨73786976295911948298,9975407945,0,(-1)⟩,
  ⟨73786976295911949324,9975407945,0,(-1)⟩,
  ⟨73786976330271686668,9975407945,0,(-1)⟩,
  ⟨37778931862958235451400,9975407945,0,(-1)⟩,
  ⟨37778931862958235451402,9975407945,0,(-1)⟩,
  ⟨37778931862958235452426,9975407945,0,(-1)⟩,
  ⟨37778931862958235452428,9975407945,0,(-1)⟩,
  ⟨37778931862992595189770,9975407945,0,(-2)⟩,
  ⟨37778931862992595189772,9975407945,0,(-1)⟩,
  ⟨37778931862992595190796,9975407945,0,(-1)⟩,
  ⟨37778967891755254415370,9975407945,0,(-1)⟩,
  ⟨37778967891755254416396,9975407945,0,(-1)⟩,
  ⟨37778967891789614153740,9975407945,0,(-1)⟩,
  ⟨35433480202,9975408905,0,(-1)⟩,
  ⟨1152921540040327180,9975408905,0,(-1)⟩,
  ⟨37778931862992595189772,9975408905,0,(-1)⟩,
  ⟨35433512970,9975408906,0,1⟩,
  ⟨1152921540040359948,9975408906,0,1⟩,
  ⟨37778931862992595222540,9975408906,0,1⟩,
  ⟨34359738375,9975408937,0,(-1)⟩,
  ⟨34359738409,9975408937,0,(-1)⟩,
  ⟨34360786953,9975408937,0,(-1)⟩,
  ⟨34393292809,9975408937,0,(-1)⟩,
  ⟨34393292843,9975408937,0,(-1)⟩,
  ⟨34394341387,9975408937,0,(-1)⟩,
  ⟨36507222027,9975408937,0,(-1)⟩,
  ⟨1152921538966585353,9975408937,0,(-1)⟩,
  ⟨1152921538966585387,9975408937,0,(-1)⟩,
  ⟨1152921538967633931,9975408937,0,(-1)⟩,
  ⟨1152921539000139787,9975408937,0,(-1)⟩,
  ⟨1152921539000139821,9975408937,0,(-1)⟩,
  ⟨1152921539001188365,9975408937,0,(-1)⟩,
  ⟨1152921541114069005,9975408937,0,(-1)⟩,
  ⟨37778931862991521447945,9975408937,0,(-1)⟩,
  ⟨37778931862991521447979,9975408937,0,(-1)⟩,
  ⟨37778931862991522496523,9975408937,0,(-1)⟩,
  ⟨37778931862991555002379,9975408937,0,(-1)⟩,
  ⟨37778931862991555002413,9975408937,0,(-1)⟩,
  ⟨37778931862991556050957,9975408937,0,(-1)⟩,
  ⟨37778931862993668931597,9975408937,0,(-1)⟩,
  ⟨34359771145,9975408938,0,(-1)⟩,
  ⟨34393325579,9975408938,0,(-1)⟩,
  ⟨1152921538966618123,9975408938,0,(-1)⟩,
  ⟨1152921539000172557,9975408938,0,(-1)⟩,
  ⟨37778931862991521480715,9975408938,0,(-1)⟩,
  ⟨37778931862991555035149,9975408938,0,(-1)⟩],[0, 0, 0, 0, 0, 0, 0, 37, 36],false⟩
def pathASecondSlackPureMemoNode43 : PureFullMemoNode := ⟨[0, 1, 2, 3, 4, 5, 6, 8, 9, 11],[0, 1, 2, 3, 4, 5, 6, 8, 9, 11],[⟨36893488181778874379,11050231113,1,0⟩,
  ⟨36893488181812428813,11050231113,1,0⟩,
  ⟨36893488181778841609,11050231114,1,0⟩,
  ⟨36893488181778841643,11050231114,1,0⟩,
  ⟨36893488181779890187,11050231114,1,0⟩,
  ⟨36893488181812396043,11050231114,1,0⟩,
  ⟨36893488181812396077,11050231114,1,0⟩,
  ⟨36893488181813444621,11050231114,1,0⟩,
  ⟨36893488183926325261,11050231114,1,0⟩,
  ⟨36893488182852616204,11050231145,(-1),0⟩,
  ⟨36893488182852583436,11050231146,1,0⟩,
  ⟨36893488148492845066,11050232106,1,0⟩,
  ⟨36893488148492846092,11050232106,1,0⟩,
  ⟨36893488182852583436,11050232106,1,0⟩,
  ⟨36893488148492877836,11050232107,1,0⟩,
  ⟨36893488147419136009,11050232137,1,0⟩,
  ⟨36893488147419136011,11050232137,1,0⟩,
  ⟨36893488147452690443,11050232137,1,0⟩,
  ⟨36893488147419103237,11050232138,1,0⟩,
  ⟨36893488147419103239,11050232138,4,0⟩,
  ⟨36893488147419103241,11050232138,2,0⟩,
  ⟨36893488147419103271,11050232138,1,0⟩,
  ⟨36893488147419103273,11050232138,3,0⟩,
  ⟨36893488147419103275,11050232138,1,0⟩,
  ⟨36893488147419104263,11050232138,1,0⟩,
  ⟨36893488147419104265,11050232138,3,0⟩,
  ⟨36893488147419104267,11050232138,1,0⟩,
  ⟨36893488147419104297,11050232138,1,0⟩,
  ⟨36893488147419104299,11050232138,2,0⟩,
  ⟨36893488147419168777,11050232138,(-1),0⟩,
  ⟨36893488147419168779,11050232138,(-2),0⟩,
  ⟨36893488147420151815,11050232138,1,0⟩,
  ⟨36893488147420151817,11050232138,3,0⟩,
  ⟨36893488147420151819,11050232138,1,0⟩,
  ⟨36893488147420152841,11050232138,1,0⟩,
  ⟨36893488147420152843,11050232138,2,0⟩,
  ⟨36893488147452657671,11050232138,1,0⟩,
  ⟨36893488147452657673,11050232138,3,0⟩,
  ⟨36893488147452657705,11050232138,1,0⟩,
  ⟨36893488147452657707,11050232138,2,0⟩,
  ⟨36893488147452658697,11050232138,1,0⟩,
  ⟨36893488147452658699,11050232138,2,0⟩,
  ⟨36893488147452658731,11050232138,1,0⟩,
  ⟨36893488147452658733,11050232138,1,0⟩,
  ⟨36893488147452723211,11050232138,(-1),0⟩,
  ⟨36893488147452723213,11050232138,(-1),0⟩,
  ⟨36893488147453706249,11050232138,1,0⟩,
  ⟨36893488147453706251,11050232138,2,0⟩,
  ⟨36893488147453707275,11050232138,1,0⟩,
  ⟨36893488147453707277,11050232138,1,0⟩,
  ⟨36893488149566586889,11050232138,1,0⟩,
  ⟨36893488149566586891,11050232138,2,0⟩,
  ⟨36893488149566587915,11050232138,1,0⟩,
  ⟨36893488149566587917,11050232138,1,0⟩,
  ⟨36893488181778841607,11050232138,1,0⟩,
  ⟨36893488181778841609,11050232138,3,0⟩,
  ⟨36893488181778841611,11050232138,1,0⟩,
  ⟨36893488181778841641,11050232138,1,0⟩,
  ⟨36893488181778841643,11050232138,2,0⟩,
  ⟨36893488181779890185,11050232138,1,0⟩,
  ⟨36893488181779890187,11050232138,2,0⟩,
  ⟨36893488181812396041,11050232138,1,0⟩,
  ⟨36893488181812396043,11050232138,2,0⟩,
  ⟨36893488181812396075,11050232138,1,0⟩,
  ⟨36893488181812396077,11050232138,1,0⟩,
  ⟨36893488181813444619,11050232138,1,0⟩,
  ⟨36893488181813444621,11050232138,1,0⟩,
  ⟨36893488183926325259,11050232138,1,0⟩,
  ⟨36893488183926325261,11050232138,1,0⟩,
  ⟨36893488147419136009,11050232139,1,0⟩,
  ⟨36893488147419136011,11050232139,1,0⟩,
  ⟨36893488147452690443,11050232139,1,0⟩,
  ⟨36893488148492877836,11050232169,1,0⟩,
  ⟨36893488148492845066,11050232170,1,0⟩,
  ⟨36893488148492846092,11050232170,1,0⟩,
  ⟨36893488182852583436,11050232170,1,0⟩,
  ⟨34359771144,11083785545,1,0⟩,
  ⟨34359771146,11083785545,2,0⟩,
  ⟨34393325578,11083785545,1,0⟩,
  ⟨34393325580,11083785545,2,0⟩,
  ⟨1152921538966618122,11083785545,1,0⟩,
  ⟨1152921538966618124,11083785545,1,0⟩,
  ⟨1152921539000172556,11083785545,1,0⟩,
  ⟨1152921539000172558,11083785545,1,0⟩,
  ⟨37778931862991521480714,11083785545,1,0⟩,
  ⟨37778931862991521480716,11083785545,1,0⟩,
  ⟨37778931862991555035148,11083785545,1,0⟩,
  ⟨37778931862991555035150,11083785545,1,0⟩,
  ⟨34359738374,11083785546,1,0⟩,
  ⟨34359738376,11083785546,2,0⟩,
  ⟨34359738408,11083785546,1,0⟩,
  ⟨34359738410,11083785546,2,0⟩,
  ⟨34360786952,11083785546,1,0⟩,
  ⟨34360786954,11083785546,2,0⟩,
  ⟨34393292808,11083785546,1,0⟩,
  ⟨34393292810,11083785546,2,0⟩,
  ⟨34393292842,11083785546,1,0⟩,
  ⟨34393292844,11083785546,2,0⟩,
  ⟨34394341386,11083785546,1,0⟩,
  ⟨34394341388,11083785546,2,0⟩,
  ⟨36507222026,11083785546,1,0⟩,
  ⟨36507222028,11083785546,2,0⟩,
  ⟨1152921538966585352,11083785546,1,0⟩,
  ⟨1152921538966585354,11083785546,1,0⟩,
  ⟨1152921538966585386,11083785546,1,0⟩,
  ⟨1152921538966585388,11083785546,1,0⟩,
  ⟨1152921538967633930,11083785546,1,0⟩,
  ⟨1152921538967633932,11083785546,1,0⟩,
  ⟨1152921539000139786,11083785546,1,0⟩,
  ⟨1152921539000139788,11083785546,1,0⟩,
  ⟨1152921539000139820,11083785546,1,0⟩,
  ⟨1152921539000139822,11083785546,1,0⟩,
  ⟨1152921539001188364,11083785546,1,0⟩,
  ⟨1152921539001188366,11083785546,1,0⟩,
  ⟨1152921541114069004,11083785546,1,0⟩,
  ⟨1152921541114069006,11083785546,1,0⟩,
  ⟨37778931862991521447944,11083785546,1,0⟩,
  ⟨37778931862991521447946,11083785546,1,0⟩,
  ⟨37778931862991521447978,11083785546,1,0⟩,
  ⟨37778931862991521447980,11083785546,1,0⟩,
  ⟨37778931862991522496522,11083785546,1,0⟩,
  ⟨37778931862991522496524,11083785546,1,0⟩,
  ⟨37778931862991555002378,11083785546,1,0⟩,
  ⟨37778931862991555002380,11083785546,1,0⟩,
  ⟨37778931862991555002412,11083785546,1,0⟩,
  ⟨37778931862991555002414,11083785546,1,0⟩,
  ⟨37778931862991556050956,11083785546,1,0⟩,
  ⟨37778931862991556050958,11083785546,1,0⟩,
  ⟨37778931862993668931596,11083785546,1,0⟩,
  ⟨37778931862993668931598,11083785546,1,0⟩,
  ⟨35433512969,11083785577,(-1),0⟩,
  ⟨35433512971,11083785577,(-2),0⟩,
  ⟨1152921540040359947,11083785577,(-1),0⟩,
  ⟨1152921540040359949,11083785577,(-1),0⟩,
  ⟨37778931862992595222539,11083785577,(-1),0⟩,
  ⟨37778931862992595222541,11083785577,(-1),0⟩,
  ⟨35433480201,11083785578,1,0⟩,
  ⟨35433480203,11083785578,2,0⟩,
  ⟨1152921540040327179,11083785578,1,0⟩,
  ⟨1152921540040327181,11083785578,1,0⟩,
  ⟨37778931862992595189771,11083785578,1,0⟩,
  ⟨37778931862992595189773,11083785578,1,0⟩,
  ⟨1073741829,11083786538,1,0⟩,
  ⟨1073741831,11083786538,4,0⟩,
  ⟨1073741833,11083786538,2,0⟩,
  ⟨1073742855,11083786538,1,0⟩,
  ⟨1073742857,11083786538,4,0⟩,
  ⟨1073742859,11083786538,2,0⟩,
  ⟨35433480199,11083786538,2,0⟩,
  ⟨35433480201,11083786538,7,0⟩,
  ⟨35433480203,11083786538,2,0⟩,
  ⟨35433481225,11083786538,1,0⟩,
  ⟨35433481227,11083786538,3,0⟩,
  ⟨36028798092705799,11083786538,1,0⟩,
  ⟨36028798092705801,11083786538,3,0⟩,
  ⟨36028798092706825,11083786538,1,0⟩,
  ⟨36028798092706827,11083786538,3,0⟩,
  ⟨36028832452444169,11083786538,1,0⟩,
  ⟨36028832452444171,11083786538,3,0⟩,
  ⟨1152921505680588807,11083786538,1,0⟩,
  ⟨1152921505680588809,11083786538,3,0⟩,
  ⟨1152921505680588811,11083786538,1,0⟩,
  ⟨1152921505680589833,11083786538,1,0⟩,
  ⟨1152921505680589835,11083786538,3,0⟩,
  ⟨1152921505680589837,11083786538,1,0⟩,
  ⟨1152921540040327177,11083786538,2,0⟩,
  ⟨1152921540040327179,11083786538,5,0⟩,
  ⟨1152921540040327181,11083786538,1,0⟩,
  ⟨1152921540040328203,11083786538,1,0⟩,
  ⟨1152921540040328205,11083786538,2,0⟩,
  ⟨1188950302699552777,11083786538,1,0⟩,
  ⟨1188950302699552779,11083786538,2,0⟩,
  ⟨1188950302699553803,11083786538,1,0⟩,
  ⟨1188950302699553805,11083786538,2,0⟩,
  ⟨1188950337059291147,11083786538,1,0⟩,
  ⟨1188950337059291149,11083786538,2,0⟩,
  ⟨73786976295911948297,11083786538,1,0⟩,
  ⟨73786976295911948299,11083786538,2,0⟩,
  ⟨73786976295911949323,11083786538,1,0⟩,
  ⟨73786976295911949325,11083786538,2,0⟩,
  ⟨73786976330271686667,11083786538,1,0⟩,
  ⟨73786976330271686669,11083786538,2,0⟩,
  ⟨37778931862958235451399,11083786538,1,0⟩,
  ⟨37778931862958235451401,11083786538,3,0⟩,
  ⟨37778931862958235451403,11083786538,1,0⟩,
  ⟨37778931862958235452425,11083786538,1,0⟩,
  ⟨37778931862958235452427,11083786538,3,0⟩,
  ⟨37778931862958235452429,11083786538,1,0⟩,
  ⟨37778931862992595189769,11083786538,2,0⟩,
  ⟨37778931862992595189771,11083786538,5,0⟩,
  ⟨37778931862992595189773,11083786538,1,0⟩,
  ⟨37778931862992595190795,11083786538,1,0⟩,
  ⟨37778931862992595190797,11083786538,2,0⟩,
  ⟨37778967891755254415369,11083786538,1,0⟩,
  ⟨37778967891755254415371,11083786538,2,0⟩,
  ⟨37778967891755254416395,11083786538,1,0⟩,
  ⟨37778967891755254416397,11083786538,2,0⟩,
  ⟨37778967891789614153739,11083786538,1,0⟩,
  ⟨37778967891789614153741,11083786538,2,0⟩,
  ⟨1073774599,11083786539,1,0⟩,
  ⟨1073774601,11083786539,4,0⟩,
  ⟨1073774603,11083786539,2,0⟩,
  ⟨35433512969,11083786539,1,0⟩,
  ⟨35433512971,11083786539,3,0⟩,
  ⟨36028798092738569,11083786539,1,0⟩,
  ⟨36028798092738571,11083786539,3,0⟩,
  ⟨1152921505680621577,11083786539,1,0⟩,
  ⟨1152921505680621579,11083786539,3,0⟩,
  ⟨1152921505680621581,11083786539,1,0⟩,
  ⟨1152921540040359947,11083786539,1,0⟩,
  ⟨1152921540040359949,11083786539,2,0⟩,
  ⟨1188950302699585547,11083786539,1,0⟩,
  ⟨1188950302699585549,11083786539,2,0⟩,
  ⟨73786976295911981067,11083786539,1,0⟩,
  ⟨73786976295911981069,11083786539,2,0⟩,
  ⟨37778931862958235484169,11083786539,1,0⟩,
  ⟨37778931862958235484171,11083786539,3,0⟩,
  ⟨37778931862958235484173,11083786539,1,0⟩,
  ⟨37778931862992595222539,11083786539,1,0⟩,
  ⟨37778931862992595222541,11083786539,2,0⟩,
  ⟨37778967891755254448139,11083786539,1,0⟩,
  ⟨37778967891755254448141,11083786539,2,0⟩,
  ⟨32772,11083786569,1,0⟩,
  ⟨32774,11083786569,6,0⟩,
  ⟨32776,11083786569,8,0⟩,
  ⟨32778,11083786569,2,0⟩,
  ⟨33587206,11083786569,1,0⟩,
  ⟨33587208,11083786569,5,0⟩,
  ⟨33587210,11083786569,4,0⟩,
  ⟨34359771142,11083786569,1,0⟩,
  ⟨34359771144,11083786569,5,0⟩,
  ⟨34359771146,11083786569,5,0⟩,
  ⟨34393325576,11083786569,1,0⟩,
  ⟨34393325578,11083786569,4,0⟩,
  ⟨34393325580,11083786569,2,0⟩,
  ⟨36028797018996742,11083786569,1,0⟩,
  ⟨36028797018996744,11083786569,5,0⟩,
  ⟨36028797018996746,11083786569,5,0⟩,
  ⟨36028797052551176,11083786569,1,0⟩,
  ⟨36028797052551178,11083786569,4,0⟩,
  ⟨36028797052551180,11083786569,2,0⟩,
  ⟨1152921504606879750,11083786569,1,0⟩,
  ⟨1152921504606879752,11083786569,5,0⟩,
  ⟨1152921504606879754,11083786569,5,0⟩,
  ⟨1152921504606879756,11083786569,1,0⟩,
  ⟨1152921504640434184,11083786569,1,0⟩,
  ⟨1152921504640434186,11083786569,4,0⟩,
  ⟨1152921504640434188,11083786569,2,0⟩,
  ⟨1152921538966618120,11083786569,1,0⟩,
  ⟨1152921538966618122,11083786569,4,0⟩,
  ⟨1152921538966618124,11083786569,3,0⟩,
  ⟨1152921539000172554,11083786569,1,0⟩,
  ⟨1152921539000172556,11083786569,3,0⟩,
  ⟨1152921539000172558,11083786569,1,0⟩,
  ⟨1188950301625843720,11083786569,1,0⟩,
  ⟨1188950301625843722,11083786569,4,0⟩,
  ⟨1188950301625843724,11083786569,3,0⟩,
  ⟨1188950301659398154,11083786569,1,0⟩,
  ⟨1188950301659398156,11083786569,3,0⟩,
  ⟨1188950301659398158,11083786569,1,0⟩,
  ⟨73786976294838239240,11083786569,1,0⟩,
  ⟨73786976294838239242,11083786569,4,0⟩,
  ⟨73786976294838239244,11083786569,3,0⟩,
  ⟨73786976294871793674,11083786569,1,0⟩,
  ⟨73786976294871793676,11083786569,3,0⟩,
  ⟨73786976294871793678,11083786569,1,0⟩,
  ⟨37778931862957161742342,11083786569,1,0⟩,
  ⟨37778931862957161742344,11083786569,5,0⟩,
  ⟨37778931862957161742346,11083786569,5,0⟩,
  ⟨37778931862957161742348,11083786569,1,0⟩,
  ⟨37778931862957195296776,11083786569,1,0⟩,
  ⟨37778931862957195296778,11083786569,4,0⟩,
  ⟨37778931862957195296780,11083786569,2,0⟩,
  ⟨37778931862991521480712,11083786569,1,0⟩,
  ⟨37778931862991521480714,11083786569,4,0⟩,
  ⟨37778931862991521480716,11083786569,3,0⟩,
  ⟨37778931862991555035146,11083786569,1,0⟩,
  ⟨37778931862991555035148,11083786569,3,0⟩,
  ⟨37778931862991555035150,11083786569,1,0⟩,
  ⟨37778967891754180706312,11083786569,1,0⟩,
  ⟨37778967891754180706314,11083786569,4,0⟩,
  ⟨37778967891754180706316,11083786569,3,0⟩,
  ⟨37778967891754214260746,11083786569,1,0⟩,
  ⟨37778967891754214260748,11083786569,3,0⟩,
  ⟨37778967891754214260750,11083786569,1,0⟩,
  ⟨0,11083786570,1,0⟩,
  ⟨2,11083786570,9,0⟩,
  ⟨4,11083786570,24,0⟩,
  ⟨6,11083786570,20,0⟩,
  ⟨8,11083786570,4,0⟩,
  ⟨34,11083786570,1,0⟩,
  ⟨36,11083786570,8,0⟩,
  ⟨38,11083786570,18,0⟩,
  ⟨40,11083786570,12,0⟩,
  ⟨42,11083786570,2,0⟩,
  ⟨1026,11083786570,1,0⟩,
  ⟨1028,11083786570,8,0⟩,
  ⟨1030,11083786570,18,0⟩,
  ⟨1032,11083786570,12,0⟩,
  ⟨1034,11083786570,2,0⟩,
  ⟨1060,11083786570,1,0⟩,
  ⟨1062,11083786570,7,0⟩,
  ⟨1064,11083786570,12,0⟩,
  ⟨1066,11083786570,4,0⟩,
  ⟨65540,11083786570,(-1),0⟩,
  ⟨65542,11083786570,(-7),0⟩,
  ⟨65544,11083786570,(-12),0⟩,
  ⟨65546,11083786570,(-4),0⟩,
  ⟨1048578,11083786570,1,0⟩,
  ⟨1048580,11083786570,8,0⟩,
  ⟨1048582,11083786570,18,0⟩,
  ⟨1048584,11083786570,12,0⟩,
  ⟨1048586,11083786570,2,0⟩,
  ⟨1049604,11083786570,1,0⟩,
  ⟨1049606,11083786570,7,0⟩,
  ⟨1049608,11083786570,12,0⟩,
  ⟨1049610,11083786570,4,0⟩,
  ⟨33554434,11083786570,1,0⟩,
  ⟨33554436,11083786570,8,0⟩,
  ⟨33554438,11083786570,18,0⟩,
  ⟨33554440,11083786570,10,0⟩,
  ⟨33554468,11083786570,1,0⟩,
  ⟨33554470,11083786570,7,0⟩,
  ⟨33554472,11083786570,13,0⟩,
  ⟨33554474,11083786570,6,0⟩,
  ⟨33555460,11083786570,1,0⟩,
  ⟨33555462,11083786570,7,0⟩,
  ⟨33555464,11083786570,13,0⟩,
  ⟨33555466,11083786570,6,0⟩,
  ⟨33555494,11083786570,1,0⟩,
  ⟨33555496,11083786570,6,0⟩,
  ⟨33555498,11083786570,8,0⟩,
  ⟨33555500,11083786570,2,0⟩,
  ⟨33619974,11083786570,(-1),0⟩,
  ⟨33619976,11083786570,(-6),0⟩,
  ⟨33619978,11083786570,(-8),0⟩,
  ⟨33619980,11083786570,(-2),0⟩,
  ⟨34603012,11083786570,1,0⟩,
  ⟨34603014,11083786570,7,0⟩,
  ⟨34603016,11083786570,13,0⟩,
  ⟨34603018,11083786570,6,0⟩,
  ⟨34604038,11083786570,1,0⟩,
  ⟨34604040,11083786570,6,0⟩,
  ⟨34604042,11083786570,8,0⟩,
  ⟨34604044,11083786570,2,0⟩,
  ⟨2147483652,11083786570,1,0⟩,
  ⟨2147483654,11083786570,7,0⟩,
  ⟨2147483656,11083786570,13,0⟩,
  ⟨2147483658,11083786570,6,0⟩,
  ⟨2147484678,11083786570,1,0⟩,
  ⟨2147484680,11083786570,6,0⟩,
  ⟨2147484682,11083786570,8,0⟩,
  ⟨2147484684,11083786570,2,0⟩,
  ⟨34359738370,11083786570,2,0⟩,
  ⟨34359738372,11083786570,16,0⟩,
  ⟨34359738374,11083786570,36,0⟩,
  ⟨34359738376,11083786570,22,0⟩,
  ⟨34359738378,11083786570,2,0⟩,
  ⟨34359738404,11083786570,2,0⟩,
  ⟨34359738406,11083786570,14,0⟩,
  ⟨34359738408,11083786570,25,0⟩,
  ⟨34359738410,11083786570,9,0⟩,
  ⟨34359739396,11083786570,1,0⟩,
  ⟨34359739398,11083786570,7,0⟩,
  ⟨34359739400,11083786570,13,0⟩,
  ⟨34359739402,11083786570,5,0⟩,
  ⟨34359739430,11083786570,1,0⟩,
  ⟨34359739432,11083786570,6,0⟩,
  ⟨34359739434,11083786570,8,0⟩,
  ⟨34359803910,11083786570,(-1),0⟩,
  ⟨34359803912,11083786570,(-6),0⟩,
  ⟨34359803914,11083786570,(-8),0⟩,
  ⟨34360786948,11083786570,2,0⟩,
  ⟨34360786950,11083786570,14,0⟩,
  ⟨34360786952,11083786570,25,0⟩,
  ⟨34360786954,11083786570,9,0⟩,
  ⟨34360787974,11083786570,1,0⟩,
  ⟨34360787976,11083786570,6,0⟩,
  ⟨34360787978,11083786570,8,0⟩,
  ⟨34393292804,11083786570,2,0⟩,
  ⟨34393292806,11083786570,14,0⟩,
  ⟨34393292808,11083786570,26,0⟩,
  ⟨34393292810,11083786570,10,0⟩,
  ⟨34393292838,11083786570,2,0⟩,
  ⟨34393292840,11083786570,12,0⟩,
  ⟨34393292842,11083786570,17,0⟩,
  ⟨34393292844,11083786570,4,0⟩,
  ⟨34393293830,11083786570,1,0⟩,
  ⟨34393293832,11083786570,6,0⟩,
  ⟨34393293834,11083786570,9,0⟩,
  ⟨34393293836,11083786570,2,0⟩,
  ⟨34393293864,11083786570,1,0⟩,
  ⟨34393293866,11083786570,5,0⟩,
  ⟨34393293868,11083786570,5,0⟩,
  ⟨34393358344,11083786570,(-1),0⟩,
  ⟨34393358346,11083786570,(-5),0⟩,
  ⟨34393358348,11083786570,(-5),0⟩,
  ⟨34394341382,11083786570,2,0⟩,
  ⟨34394341384,11083786570,12,0⟩,
  ⟨34394341386,11083786570,17,0⟩,
  ⟨34394341388,11083786570,4,0⟩,
  ⟨34394342408,11083786570,1,0⟩,
  ⟨34394342410,11083786570,5,0⟩,
  ⟨34394342412,11083786570,5,0⟩,
  ⟨36507222022,11083786570,2,0⟩,
  ⟨36507222024,11083786570,12,0⟩,
  ⟨36507222026,11083786570,17,0⟩,
  ⟨36507222028,11083786570,4,0⟩,
  ⟨36507223048,11083786570,1,0⟩,
  ⟨36507223050,11083786570,5,0⟩,
  ⟨36507223052,11083786570,5,0⟩,
  ⟨36028797018963970,11083786570,1,0⟩,
  ⟨36028797018963972,11083786570,8,0⟩,
  ⟨36028797018963974,11083786570,18,0⟩,
  ⟨36028797018963976,11083786570,10,0⟩,
  ⟨36028797018964004,11083786570,1,0⟩,
  ⟨36028797018964006,11083786570,7,0⟩,
  ⟨36028797018964008,11083786570,13,0⟩,
  ⟨36028797018964010,11083786570,5,0⟩,
  ⟨36028797018964996,11083786570,1,0⟩,
  ⟨36028797018964998,11083786570,7,0⟩,
  ⟨36028797018965000,11083786570,13,0⟩,
  ⟨36028797018965002,11083786570,5,0⟩,
  ⟨36028797018965030,11083786570,1,0⟩,
  ⟨36028797018965032,11083786570,6,0⟩,
  ⟨36028797018965034,11083786570,8,0⟩,
  ⟨36028797019029510,11083786570,(-1),0⟩,
  ⟨36028797019029512,11083786570,(-6),0⟩,
  ⟨36028797019029514,11083786570,(-8),0⟩,
  ⟨36028797020012548,11083786570,1,0⟩,
  ⟨36028797020012550,11083786570,7,0⟩,
  ⟨36028797020012552,11083786570,13,0⟩,
  ⟨36028797020012554,11083786570,5,0⟩,
  ⟨36028797020013574,11083786570,1,0⟩,
  ⟨36028797020013576,11083786570,6,0⟩,
  ⟨36028797020013578,11083786570,8,0⟩,
  ⟨36028797052518404,11083786570,1,0⟩,
  ⟨36028797052518406,11083786570,7,0⟩,
  ⟨36028797052518408,11083786570,13,0⟩,
  ⟨36028797052518410,11083786570,4,0⟩,
  ⟨36028797052518438,11083786570,1,0⟩,
  ⟨36028797052518440,11083786570,6,0⟩,
  ⟨36028797052518442,11083786570,9,0⟩,
  ⟨36028797052518444,11083786570,2,0⟩,
  ⟨36028797052519430,11083786570,1,0⟩,
  ⟨36028797052519432,11083786570,6,0⟩,
  ⟨36028797052519434,11083786570,9,0⟩,
  ⟨36028797052519436,11083786570,2,0⟩,
  ⟨36028797052519464,11083786570,1,0⟩,
  ⟨36028797052519466,11083786570,5,0⟩,
  ⟨36028797052519468,11083786570,5,0⟩,
  ⟨36028797052583944,11083786570,(-1),0⟩,
  ⟨36028797052583946,11083786570,(-5),0⟩,
  ⟨36028797052583948,11083786570,(-5),0⟩,
  ⟨36028797053566982,11083786570,1,0⟩,
  ⟨36028797053566984,11083786570,6,0⟩,
  ⟨36028797053566986,11083786570,9,0⟩,
  ⟨36028797053566988,11083786570,2,0⟩,
  ⟨36028797053568008,11083786570,1,0⟩,
  ⟨36028797053568010,11083786570,5,0⟩,
  ⟨36028797053568012,11083786570,5,0⟩,
  ⟨36028799166447622,11083786570,1,0⟩,
  ⟨36028799166447624,11083786570,6,0⟩,
  ⟨36028799166447626,11083786570,9,0⟩,
  ⟨36028799166447628,11083786570,2,0⟩,
  ⟨36028799166448648,11083786570,1,0⟩,
  ⟨36028799166448650,11083786570,5,0⟩,
  ⟨36028799166448652,11083786570,5,0⟩,
  ⟨36028831378702340,11083786570,1,0⟩,
  ⟨36028831378702342,11083786570,7,0⟩,
  ⟨36028831378702344,11083786570,13,0⟩,
  ⟨36028831378702346,11083786570,5,0⟩,
  ⟨36028831378702374,11083786570,1,0⟩,
  ⟨36028831378702376,11083786570,6,0⟩,
  ⟨36028831378702378,11083786570,8,0⟩,
  ⟨36028831379750918,11083786570,1,0⟩,
  ⟨36028831379750920,11083786570,6,0⟩,
  ⟨36028831379750922,11083786570,8,0⟩,
  ⟨36028831412256774,11083786570,1,0⟩,
  ⟨36028831412256776,11083786570,6,0⟩,
  ⟨36028831412256778,11083786570,9,0⟩,
  ⟨36028831412256780,11083786570,2,0⟩,
  ⟨36028831412256808,11083786570,1,0⟩,
  ⟨36028831412256810,11083786570,5,0⟩,
  ⟨36028831412256812,11083786570,5,0⟩,
  ⟨36028831413305352,11083786570,1,0⟩,
  ⟨36028831413305354,11083786570,5,0⟩,
  ⟨36028831413305356,11083786570,5,0⟩,
  ⟨36028833526185992,11083786570,1,0⟩,
  ⟨36028833526185994,11083786570,5,0⟩,
  ⟨36028833526185996,11083786570,5,0⟩,
  ⟨1152921504606846978,11083786570,1,0⟩,
  ⟨1152921504606846980,11083786570,8,0⟩,
  ⟨1152921504606846982,11083786570,18,0⟩,
  ⟨1152921504606846984,11083786570,12,0⟩,
  ⟨1152921504606846986,11083786570,2,0⟩,
  ⟨1152921504606847012,11083786570,1,0⟩,
  ⟨1152921504606847014,11083786570,7,0⟩,
  ⟨1152921504606847016,11083786570,13,0⟩,
  ⟨1152921504606847018,11083786570,7,0⟩,
  ⟨1152921504606847020,11083786570,1,0⟩,
  ⟨1152921504606848004,11083786570,1,0⟩,
  ⟨1152921504606848006,11083786570,7,0⟩,
  ⟨1152921504606848008,11083786570,13,0⟩,
  ⟨1152921504606848010,11083786570,7,0⟩,
  ⟨1152921504606848012,11083786570,1,0⟩,
  ⟨1152921504606848038,11083786570,1,0⟩,
  ⟨1152921504606848040,11083786570,6,0⟩,
  ⟨1152921504606848042,11083786570,8,0⟩,
  ⟨1152921504606848044,11083786570,2,0⟩,
  ⟨1152921504606912518,11083786570,(-1),0⟩,
  ⟨1152921504606912520,11083786570,(-6),0⟩,
  ⟨1152921504606912522,11083786570,(-8),0⟩,
  ⟨1152921504606912524,11083786570,(-2),0⟩,
  ⟨1152921504607895556,11083786570,1,0⟩,
  ⟨1152921504607895558,11083786570,7,0⟩,
  ⟨1152921504607895560,11083786570,13,0⟩,
  ⟨1152921504607895562,11083786570,7,0⟩,
  ⟨1152921504607895564,11083786570,1,0⟩,
  ⟨1152921504607896582,11083786570,1,0⟩,
  ⟨1152921504607896584,11083786570,6,0⟩,
  ⟨1152921504607896586,11083786570,8,0⟩,
  ⟨1152921504607896588,11083786570,2,0⟩,
  ⟨1152921504640401412,11083786570,1,0⟩,
  ⟨1152921504640401414,11083786570,7,0⟩,
  ⟨1152921504640401416,11083786570,13,0⟩,
  ⟨1152921504640401418,11083786570,5,0⟩,
  ⟨1152921504640401446,11083786570,1,0⟩,
  ⟨1152921504640401448,11083786570,6,0⟩,
  ⟨1152921504640401450,11083786570,9,0⟩,
  ⟨1152921504640401452,11083786570,3,0⟩,
  ⟨1152921504640402438,11083786570,1,0⟩,
  ⟨1152921504640402440,11083786570,6,0⟩,
  ⟨1152921504640402442,11083786570,9,0⟩,
  ⟨1152921504640402444,11083786570,3,0⟩,
  ⟨1152921504640402472,11083786570,1,0⟩,
  ⟨1152921504640402474,11083786570,5,0⟩,
  ⟨1152921504640402476,11083786570,5,0⟩,
  ⟨1152921504640402478,11083786570,1,0⟩,
  ⟨1152921504640466952,11083786570,(-1),0⟩,
  ⟨1152921504640466954,11083786570,(-5),0⟩,
  ⟨1152921504640466956,11083786570,(-5),0⟩,
  ⟨1152921504640466958,11083786570,(-1),0⟩,
  ⟨1152921504641449990,11083786570,1,0⟩,
  ⟨1152921504641449992,11083786570,6,0⟩,
  ⟨1152921504641449994,11083786570,9,0⟩,
  ⟨1152921504641449996,11083786570,3,0⟩,
  ⟨1152921504641451016,11083786570,1,0⟩,
  ⟨1152921504641451018,11083786570,5,0⟩,
  ⟨1152921504641451020,11083786570,5,0⟩,
  ⟨1152921504641451022,11083786570,1,0⟩,
  ⟨1152921506754330630,11083786570,1,0⟩,
  ⟨1152921506754330632,11083786570,6,0⟩,
  ⟨1152921506754330634,11083786570,9,0⟩,
  ⟨1152921506754330636,11083786570,3,0⟩,
  ⟨1152921506754331656,11083786570,1,0⟩,
  ⟨1152921506754331658,11083786570,5,0⟩,
  ⟨1152921506754331660,11083786570,5,0⟩,
  ⟨1152921506754331662,11083786570,1,0⟩,
  ⟨1152921538966585348,11083786570,2,0⟩,
  ⟨1152921538966585350,11083786570,14,0⟩,
  ⟨1152921538966585352,11083786570,26,0⟩,
  ⟨1152921538966585354,11083786570,13,0⟩,
  ⟨1152921538966585356,11083786570,1,0⟩,
  ⟨1152921538966585382,11083786570,2,0⟩,
  ⟨1152921538966585384,11083786570,12,0⟩,
  ⟨1152921538966585386,11083786570,17,0⟩,
  ⟨1152921538966585388,11083786570,5,0⟩,
  ⟨1152921538966586374,11083786570,1,0⟩,
  ⟨1152921538966586376,11083786570,6,0⟩,
  ⟨1152921538966586378,11083786570,9,0⟩,
  ⟨1152921538966586380,11083786570,3,0⟩,
  ⟨1152921538966586408,11083786570,1,0⟩,
  ⟨1152921538966586410,11083786570,5,0⟩,
  ⟨1152921538966586412,11083786570,5,0⟩,
  ⟨1152921538966650888,11083786570,(-1),0⟩,
  ⟨1152921538966650890,11083786570,(-5),0⟩,
  ⟨1152921538966650892,11083786570,(-5),0⟩,
  ⟨1152921538967633926,11083786570,2,0⟩,
  ⟨1152921538967633928,11083786570,12,0⟩,
  ⟨1152921538967633930,11083786570,17,0⟩,
  ⟨1152921538967633932,11083786570,5,0⟩,
  ⟨1152921538967634952,11083786570,1,0⟩,
  ⟨1152921538967634954,11083786570,5,0⟩,
  ⟨1152921538967634956,11083786570,5,0⟩,
  ⟨1152921539000139782,11083786570,2,0⟩,
  ⟨1152921539000139784,11083786570,12,0⟩,
  ⟨1152921539000139786,11083786570,18,0⟩,
  ⟨1152921539000139788,11083786570,5,0⟩,
  ⟨1152921539000139816,11083786570,2,0⟩,
  ⟨1152921539000139818,11083786570,10,0⟩,
  ⟨1152921539000139820,11083786570,11,0⟩,
  ⟨1152921539000139822,11083786570,2,0⟩,
  ⟨1152921539000140808,11083786570,1,0⟩,
  ⟨1152921539000140810,11083786570,5,0⟩,
  ⟨1152921539000140812,11083786570,6,0⟩,
  ⟨1152921539000140814,11083786570,1,0⟩,
  ⟨1152921539000140842,11083786570,1,0⟩,
  ⟨1152921539000140844,11083786570,4,0⟩,
  ⟨1152921539000140846,11083786570,3,0⟩,
  ⟨1152921539000205322,11083786570,(-1),0⟩,
  ⟨1152921539000205324,11083786570,(-4),0⟩,
  ⟨1152921539000205326,11083786570,(-3),0⟩,
  ⟨1152921539001188360,11083786570,2,0⟩,
  ⟨1152921539001188362,11083786570,10,0⟩,
  ⟨1152921539001188364,11083786570,11,0⟩,
  ⟨1152921539001188366,11083786570,2,0⟩,
  ⟨1152921539001189386,11083786570,1,0⟩,
  ⟨1152921539001189388,11083786570,4,0⟩,
  ⟨1152921539001189390,11083786570,3,0⟩,
  ⟨1152921541114069000,11083786570,2,0⟩,
  ⟨1152921541114069002,11083786570,10,0⟩,
  ⟨1152921541114069004,11083786570,11,0⟩,
  ⟨1152921541114069006,11083786570,2,0⟩,
  ⟨1152921541114070026,11083786570,1,0⟩,
  ⟨1152921541114070028,11083786570,4,0⟩,
  ⟨1152921541114070030,11083786570,3,0⟩,
  ⟨1188950301625810948,11083786570,1,0⟩,
  ⟨1188950301625810950,11083786570,7,0⟩,
  ⟨1188950301625810952,11083786570,13,0⟩,
  ⟨1188950301625810954,11083786570,6,0⟩,
  ⟨1188950301625810982,11083786570,1,0⟩,
  ⟨1188950301625810984,11083786570,6,0⟩,
  ⟨1188950301625810986,11083786570,9,0⟩,
  ⟨1188950301625810988,11083786570,3,0⟩,
  ⟨1188950301625811974,11083786570,1,0⟩,
  ⟨1188950301625811976,11083786570,6,0⟩,
  ⟨1188950301625811978,11083786570,9,0⟩,
  ⟨1188950301625811980,11083786570,3,0⟩,
  ⟨1188950301625812008,11083786570,1,0⟩,
  ⟨1188950301625812010,11083786570,5,0⟩,
  ⟨1188950301625812012,11083786570,5,0⟩,
  ⟨1188950301625876488,11083786570,(-1),0⟩,
  ⟨1188950301625876490,11083786570,(-5),0⟩,
  ⟨1188950301625876492,11083786570,(-5),0⟩,
  ⟨1188950301626859526,11083786570,1,0⟩,
  ⟨1188950301626859528,11083786570,6,0⟩,
  ⟨1188950301626859530,11083786570,9,0⟩,
  ⟨1188950301626859532,11083786570,3,0⟩,
  ⟨1188950301626860552,11083786570,1,0⟩,
  ⟨1188950301626860554,11083786570,5,0⟩,
  ⟨1188950301626860556,11083786570,5,0⟩,
  ⟨1188950301659365382,11083786570,1,0⟩,
  ⟨1188950301659365384,11083786570,6,0⟩,
  ⟨1188950301659365386,11083786570,9,0⟩,
  ⟨1188950301659365388,11083786570,2,0⟩,
  ⟨1188950301659365416,11083786570,1,0⟩,
  ⟨1188950301659365418,11083786570,5,0⟩,
  ⟨1188950301659365420,11083786570,6,0⟩,
  ⟨1188950301659365422,11083786570,1,0⟩,
  ⟨1188950301659366408,11083786570,1,0⟩,
  ⟨1188950301659366410,11083786570,5,0⟩,
  ⟨1188950301659366412,11083786570,6,0⟩,
  ⟨1188950301659366414,11083786570,1,0⟩,
  ⟨1188950301659366442,11083786570,1,0⟩,
  ⟨1188950301659366444,11083786570,4,0⟩,
  ⟨1188950301659366446,11083786570,3,0⟩,
  ⟨1188950301659430922,11083786570,(-1),0⟩,
  ⟨1188950301659430924,11083786570,(-4),0⟩,
  ⟨1188950301659430926,11083786570,(-3),0⟩,
  ⟨1188950301660413960,11083786570,1,0⟩,
  ⟨1188950301660413962,11083786570,5,0⟩,
  ⟨1188950301660413964,11083786570,6,0⟩,
  ⟨1188950301660413966,11083786570,1,0⟩,
  ⟨1188950301660414986,11083786570,1,0⟩,
  ⟨1188950301660414988,11083786570,4,0⟩,
  ⟨1188950301660414990,11083786570,3,0⟩,
  ⟨1188950303773294600,11083786570,1,0⟩,
  ⟨1188950303773294602,11083786570,5,0⟩,
  ⟨1188950303773294604,11083786570,6,0⟩,
  ⟨1188950303773294606,11083786570,1,0⟩,
  ⟨1188950303773295626,11083786570,1,0⟩,
  ⟨1188950303773295628,11083786570,4,0⟩,
  ⟨1188950303773295630,11083786570,3,0⟩,
  ⟨1188950335985549318,11083786570,1,0⟩,
  ⟨1188950335985549320,11083786570,6,0⟩,
  ⟨1188950335985549322,11083786570,9,0⟩,
  ⟨1188950335985549324,11083786570,3,0⟩,
  ⟨1188950335985549352,11083786570,1,0⟩,
  ⟨1188950335985549354,11083786570,5,0⟩,
  ⟨1188950335985549356,11083786570,5,0⟩,
  ⟨1188950335986597896,11083786570,1,0⟩,
  ⟨1188950335986597898,11083786570,5,0⟩,
  ⟨1188950335986597900,11083786570,5,0⟩,
  ⟨1188950336019103752,11083786570,1,0⟩,
  ⟨1188950336019103754,11083786570,5,0⟩,
  ⟨1188950336019103756,11083786570,6,0⟩,
  ⟨1188950336019103758,11083786570,1,0⟩,
  ⟨1188950336019103786,11083786570,1,0⟩,
  ⟨1188950336019103788,11083786570,4,0⟩,
  ⟨1188950336019103790,11083786570,3,0⟩,
  ⟨1188950336020152330,11083786570,1,0⟩,
  ⟨1188950336020152332,11083786570,4,0⟩,
  ⟨1188950336020152334,11083786570,3,0⟩,
  ⟨1188950338133032970,11083786570,1,0⟩,
  ⟨1188950338133032972,11083786570,4,0⟩,
  ⟨1188950338133032974,11083786570,3,0⟩,
  ⟨73786976294838206468,11083786570,1,0⟩,
  ⟨73786976294838206470,11083786570,7,0⟩,
  ⟨73786976294838206472,11083786570,13,0⟩,
  ⟨73786976294838206474,11083786570,6,0⟩,
  ⟨73786976294838206502,11083786570,1,0⟩,
  ⟨73786976294838206504,11083786570,6,0⟩,
  ⟨73786976294838206506,11083786570,9,0⟩,
  ⟨73786976294838206508,11083786570,3,0⟩,
  ⟨73786976294838207494,11083786570,1,0⟩,
  ⟨73786976294838207496,11083786570,6,0⟩,
  ⟨73786976294838207498,11083786570,9,0⟩,
  ⟨73786976294838207500,11083786570,3,0⟩,
  ⟨73786976294838207528,11083786570,1,0⟩,
  ⟨73786976294838207530,11083786570,5,0⟩,
  ⟨73786976294838207532,11083786570,5,0⟩,
  ⟨73786976294838272008,11083786570,(-1),0⟩,
  ⟨73786976294838272010,11083786570,(-5),0⟩,
  ⟨73786976294838272012,11083786570,(-5),0⟩,
  ⟨73786976294839255046,11083786570,1,0⟩,
  ⟨73786976294839255048,11083786570,6,0⟩,
  ⟨73786976294839255050,11083786570,9,0⟩,
  ⟨73786976294839255052,11083786570,3,0⟩,
  ⟨73786976294839256072,11083786570,1,0⟩,
  ⟨73786976294839256074,11083786570,5,0⟩,
  ⟨73786976294839256076,11083786570,5,0⟩,
  ⟨73786976294871760902,11083786570,1,0⟩,
  ⟨73786976294871760904,11083786570,6,0⟩,
  ⟨73786976294871760906,11083786570,9,0⟩,
  ⟨73786976294871760908,11083786570,2,0⟩,
  ⟨73786976294871760936,11083786570,1,0⟩,
  ⟨73786976294871760938,11083786570,5,0⟩,
  ⟨73786976294871760940,11083786570,6,0⟩,
  ⟨73786976294871760942,11083786570,1,0⟩,
  ⟨73786976294871761928,11083786570,1,0⟩,
  ⟨73786976294871761930,11083786570,5,0⟩,
  ⟨73786976294871761932,11083786570,6,0⟩,
  ⟨73786976294871761934,11083786570,1,0⟩,
  ⟨73786976294871761962,11083786570,1,0⟩,
  ⟨73786976294871761964,11083786570,4,0⟩,
  ⟨73786976294871761966,11083786570,3,0⟩,
  ⟨73786976294871826442,11083786570,(-1),0⟩,
  ⟨73786976294871826444,11083786570,(-4),0⟩,
  ⟨73786976294871826446,11083786570,(-3),0⟩,
  ⟨73786976294872809480,11083786570,1,0⟩,
  ⟨73786976294872809482,11083786570,5,0⟩,
  ⟨73786976294872809484,11083786570,6,0⟩,
  ⟨73786976294872809486,11083786570,1,0⟩,
  ⟨73786976294872810506,11083786570,1,0⟩,
  ⟨73786976294872810508,11083786570,4,0⟩,
  ⟨73786976294872810510,11083786570,3,0⟩,
  ⟨73786976296985690120,11083786570,1,0⟩,
  ⟨73786976296985690122,11083786570,5,0⟩,
  ⟨73786976296985690124,11083786570,6,0⟩,
  ⟨73786976296985690126,11083786570,1,0⟩,
  ⟨73786976296985691146,11083786570,1,0⟩,
  ⟨73786976296985691148,11083786570,4,0⟩,
  ⟨73786976296985691150,11083786570,3,0⟩,
  ⟨73786976329197944838,11083786570,1,0⟩,
  ⟨73786976329197944840,11083786570,6,0⟩,
  ⟨73786976329197944842,11083786570,9,0⟩,
  ⟨73786976329197944844,11083786570,3,0⟩,
  ⟨73786976329197944872,11083786570,1,0⟩,
  ⟨73786976329197944874,11083786570,5,0⟩,
  ⟨73786976329197944876,11083786570,5,0⟩,
  ⟨73786976329198993416,11083786570,1,0⟩,
  ⟨73786976329198993418,11083786570,5,0⟩,
  ⟨73786976329198993420,11083786570,5,0⟩,
  ⟨73786976329231499272,11083786570,1,0⟩,
  ⟨73786976329231499274,11083786570,5,0⟩,
  ⟨73786976329231499276,11083786570,6,0⟩,
  ⟨73786976329231499278,11083786570,1,0⟩,
  ⟨73786976329231499306,11083786570,1,0⟩,
  ⟨73786976329231499308,11083786570,4,0⟩,
  ⟨73786976329231499310,11083786570,3,0⟩,
  ⟨73786976329232547850,11083786570,1,0⟩,
  ⟨73786976329232547852,11083786570,4,0⟩,
  ⟨73786976329232547854,11083786570,3,0⟩,
  ⟨73786976331345428490,11083786570,1,0⟩,
  ⟨73786976331345428492,11083786570,4,0⟩,
  ⟨73786976331345428494,11083786570,3,0⟩,
  ⟨37778931862957161709570,11083786570,1,0⟩,
  ⟨37778931862957161709572,11083786570,8,0⟩,
  ⟨37778931862957161709574,11083786570,18,0⟩,
  ⟨37778931862957161709576,11083786570,12,0⟩,
  ⟨37778931862957161709578,11083786570,2,0⟩,
  ⟨37778931862957161709604,11083786570,1,0⟩,
  ⟨37778931862957161709606,11083786570,7,0⟩,
  ⟨37778931862957161709608,11083786570,13,0⟩,
  ⟨37778931862957161709610,11083786570,7,0⟩,
  ⟨37778931862957161709612,11083786570,1,0⟩,
  ⟨37778931862957161710596,11083786570,1,0⟩,
  ⟨37778931862957161710598,11083786570,7,0⟩,
  ⟨37778931862957161710600,11083786570,13,0⟩,
  ⟨37778931862957161710602,11083786570,7,0⟩,
  ⟨37778931862957161710604,11083786570,1,0⟩,
  ⟨37778931862957161710630,11083786570,1,0⟩,
  ⟨37778931862957161710632,11083786570,6,0⟩,
  ⟨37778931862957161710634,11083786570,8,0⟩,
  ⟨37778931862957161710636,11083786570,2,0⟩,
  ⟨37778931862957161775110,11083786570,(-1),0⟩,
  ⟨37778931862957161775112,11083786570,(-6),0⟩,
  ⟨37778931862957161775114,11083786570,(-8),0⟩,
  ⟨37778931862957161775116,11083786570,(-2),0⟩,
  ⟨37778931862957162758148,11083786570,1,0⟩,
  ⟨37778931862957162758150,11083786570,7,0⟩,
  ⟨37778931862957162758152,11083786570,13,0⟩,
  ⟨37778931862957162758154,11083786570,7,0⟩,
  ⟨37778931862957162758156,11083786570,1,0⟩,
  ⟨37778931862957162759174,11083786570,1,0⟩,
  ⟨37778931862957162759176,11083786570,6,0⟩,
  ⟨37778931862957162759178,11083786570,8,0⟩,
  ⟨37778931862957162759180,11083786570,2,0⟩,
  ⟨37778931862957195264004,11083786570,1,0⟩,
  ⟨37778931862957195264006,11083786570,7,0⟩,
  ⟨37778931862957195264008,11083786570,13,0⟩,
  ⟨37778931862957195264010,11083786570,5,0⟩,
  ⟨37778931862957195264038,11083786570,1,0⟩,
  ⟨37778931862957195264040,11083786570,6,0⟩,
  ⟨37778931862957195264042,11083786570,9,0⟩,
  ⟨37778931862957195264044,11083786570,3,0⟩,
  ⟨37778931862957195265030,11083786570,1,0⟩,
  ⟨37778931862957195265032,11083786570,6,0⟩,
  ⟨37778931862957195265034,11083786570,9,0⟩,
  ⟨37778931862957195265036,11083786570,3,0⟩,
  ⟨37778931862957195265064,11083786570,1,0⟩,
  ⟨37778931862957195265066,11083786570,5,0⟩,
  ⟨37778931862957195265068,11083786570,5,0⟩,
  ⟨37778931862957195265070,11083786570,1,0⟩,
  ⟨37778931862957195329544,11083786570,(-1),0⟩,
  ⟨37778931862957195329546,11083786570,(-5),0⟩,
  ⟨37778931862957195329548,11083786570,(-5),0⟩,
  ⟨37778931862957195329550,11083786570,(-1),0⟩,
  ⟨37778931862957196312582,11083786570,1,0⟩,
  ⟨37778931862957196312584,11083786570,6,0⟩,
  ⟨37778931862957196312586,11083786570,9,0⟩,
  ⟨37778931862957196312588,11083786570,3,0⟩,
  ⟨37778931862957196313608,11083786570,1,0⟩,
  ⟨37778931862957196313610,11083786570,5,0⟩,
  ⟨37778931862957196313612,11083786570,5,0⟩,
  ⟨37778931862957196313614,11083786570,1,0⟩,
  ⟨37778931862959309193222,11083786570,1,0⟩,
  ⟨37778931862959309193224,11083786570,6,0⟩,
  ⟨37778931862959309193226,11083786570,9,0⟩,
  ⟨37778931862959309193228,11083786570,3,0⟩,
  ⟨37778931862959309194248,11083786570,1,0⟩,
  ⟨37778931862959309194250,11083786570,5,0⟩,
  ⟨37778931862959309194252,11083786570,5,0⟩,
  ⟨37778931862959309194254,11083786570,1,0⟩,
  ⟨37778931862991521447940,11083786570,2,0⟩,
  ⟨37778931862991521447942,11083786570,14,0⟩,
  ⟨37778931862991521447944,11083786570,26,0⟩,
  ⟨37778931862991521447946,11083786570,13,0⟩,
  ⟨37778931862991521447948,11083786570,1,0⟩,
  ⟨37778931862991521447974,11083786570,2,0⟩,
  ⟨37778931862991521447976,11083786570,12,0⟩,
  ⟨37778931862991521447978,11083786570,17,0⟩,
  ⟨37778931862991521447980,11083786570,5,0⟩,
  ⟨37778931862991521448966,11083786570,1,0⟩,
  ⟨37778931862991521448968,11083786570,6,0⟩,
  ⟨37778931862991521448970,11083786570,9,0⟩,
  ⟨37778931862991521448972,11083786570,3,0⟩,
  ⟨37778931862991521449000,11083786570,1,0⟩,
  ⟨37778931862991521449002,11083786570,5,0⟩,
  ⟨37778931862991521449004,11083786570,5,0⟩,
  ⟨37778931862991521513480,11083786570,(-1),0⟩,
  ⟨37778931862991521513482,11083786570,(-5),0⟩,
  ⟨37778931862991521513484,11083786570,(-5),0⟩,
  ⟨37778931862991522496518,11083786570,2,0⟩,
  ⟨37778931862991522496520,11083786570,12,0⟩,
  ⟨37778931862991522496522,11083786570,17,0⟩,
  ⟨37778931862991522496524,11083786570,5,0⟩,
  ⟨37778931862991522497544,11083786570,1,0⟩,
  ⟨37778931862991522497546,11083786570,5,0⟩,
  ⟨37778931862991522497548,11083786570,5,0⟩,
  ⟨37778931862991555002374,11083786570,2,0⟩,
  ⟨37778931862991555002376,11083786570,12,0⟩,
  ⟨37778931862991555002378,11083786570,18,0⟩,
  ⟨37778931862991555002380,11083786570,5,0⟩,
  ⟨37778931862991555002408,11083786570,2,0⟩,
  ⟨37778931862991555002410,11083786570,10,0⟩,
  ⟨37778931862991555002412,11083786570,11,0⟩,
  ⟨37778931862991555002414,11083786570,2,0⟩,
  ⟨37778931862991555003400,11083786570,1,0⟩,
  ⟨37778931862991555003402,11083786570,5,0⟩,
  ⟨37778931862991555003404,11083786570,6,0⟩,
  ⟨37778931862991555003406,11083786570,1,0⟩,
  ⟨37778931862991555003434,11083786570,1,0⟩,
  ⟨37778931862991555003436,11083786570,4,0⟩,
  ⟨37778931862991555003438,11083786570,3,0⟩,
  ⟨37778931862991555067914,11083786570,(-1),0⟩,
  ⟨37778931862991555067916,11083786570,(-4),0⟩,
  ⟨37778931862991555067918,11083786570,(-3),0⟩,
  ⟨37778931862991556050952,11083786570,2,0⟩,
  ⟨37778931862991556050954,11083786570,10,0⟩,
  ⟨37778931862991556050956,11083786570,11,0⟩,
  ⟨37778931862991556050958,11083786570,2,0⟩,
  ⟨37778931862991556051978,11083786570,1,0⟩,
  ⟨37778931862991556051980,11083786570,4,0⟩,
  ⟨37778931862991556051982,11083786570,3,0⟩,
  ⟨37778931862993668931592,11083786570,2,0⟩,
  ⟨37778931862993668931594,11083786570,10,0⟩,
  ⟨37778931862993668931596,11083786570,11,0⟩,
  ⟨37778931862993668931598,11083786570,2,0⟩,
  ⟨37778931862993668932618,11083786570,1,0⟩,
  ⟨37778931862993668932620,11083786570,4,0⟩,
  ⟨37778931862993668932622,11083786570,3,0⟩,
  ⟨37778967891754180673540,11083786570,1,0⟩,
  ⟨37778967891754180673542,11083786570,7,0⟩,
  ⟨37778967891754180673544,11083786570,13,0⟩,
  ⟨37778967891754180673546,11083786570,6,0⟩,
  ⟨37778967891754180673574,11083786570,1,0⟩,
  ⟨37778967891754180673576,11083786570,6,0⟩,
  ⟨37778967891754180673578,11083786570,9,0⟩,
  ⟨37778967891754180673580,11083786570,3,0⟩,
  ⟨37778967891754180674566,11083786570,1,0⟩,
  ⟨37778967891754180674568,11083786570,6,0⟩,
  ⟨37778967891754180674570,11083786570,9,0⟩,
  ⟨37778967891754180674572,11083786570,3,0⟩,
  ⟨37778967891754180674600,11083786570,1,0⟩,
  ⟨37778967891754180674602,11083786570,5,0⟩,
  ⟨37778967891754180674604,11083786570,5,0⟩,
  ⟨37778967891754180739080,11083786570,(-1),0⟩,
  ⟨37778967891754180739082,11083786570,(-5),0⟩,
  ⟨37778967891754180739084,11083786570,(-5),0⟩,
  ⟨37778967891754181722118,11083786570,1,0⟩,
  ⟨37778967891754181722120,11083786570,6,0⟩,
  ⟨37778967891754181722122,11083786570,9,0⟩,
  ⟨37778967891754181722124,11083786570,3,0⟩,
  ⟨37778967891754181723144,11083786570,1,0⟩,
  ⟨37778967891754181723146,11083786570,5,0⟩,
  ⟨37778967891754181723148,11083786570,5,0⟩,
  ⟨37778967891754214227974,11083786570,1,0⟩,
  ⟨37778967891754214227976,11083786570,6,0⟩,
  ⟨37778967891754214227978,11083786570,9,0⟩,
  ⟨37778967891754214227980,11083786570,2,0⟩,
  ⟨37778967891754214228008,11083786570,1,0⟩,
  ⟨37778967891754214228010,11083786570,5,0⟩,
  ⟨37778967891754214228012,11083786570,6,0⟩,
  ⟨37778967891754214228014,11083786570,1,0⟩,
  ⟨37778967891754214229000,11083786570,1,0⟩,
  ⟨37778967891754214229002,11083786570,5,0⟩,
  ⟨37778967891754214229004,11083786570,6,0⟩,
  ⟨37778967891754214229006,11083786570,1,0⟩,
  ⟨37778967891754214229034,11083786570,1,0⟩,
  ⟨37778967891754214229036,11083786570,4,0⟩,
  ⟨37778967891754214229038,11083786570,3,0⟩,
  ⟨37778967891754214293514,11083786570,(-1),0⟩,
  ⟨37778967891754214293516,11083786570,(-4),0⟩,
  ⟨37778967891754214293518,11083786570,(-3),0⟩,
  ⟨37778967891754215276552,11083786570,1,0⟩,
  ⟨37778967891754215276554,11083786570,5,0⟩,
  ⟨37778967891754215276556,11083786570,6,0⟩,
  ⟨37778967891754215276558,11083786570,1,0⟩,
  ⟨37778967891754215277578,11083786570,1,0⟩,
  ⟨37778967891754215277580,11083786570,4,0⟩,
  ⟨37778967891754215277582,11083786570,3,0⟩,
  ⟨37778967891756328157192,11083786570,1,0⟩,
  ⟨37778967891756328157194,11083786570,5,0⟩,
  ⟨37778967891756328157196,11083786570,6,0⟩,
  ⟨37778967891756328157198,11083786570,1,0⟩,
  ⟨37778967891756328158218,11083786570,1,0⟩,
  ⟨37778967891756328158220,11083786570,4,0⟩,
  ⟨37778967891756328158222,11083786570,3,0⟩,
  ⟨37778967891788540411910,11083786570,1,0⟩,
  ⟨37778967891788540411912,11083786570,6,0⟩,
  ⟨37778967891788540411914,11083786570,9,0⟩,
  ⟨37778967891788540411916,11083786570,3,0⟩,
  ⟨37778967891788540411944,11083786570,1,0⟩,
  ⟨37778967891788540411946,11083786570,5,0⟩,
  ⟨37778967891788540411948,11083786570,5,0⟩,
  ⟨37778967891788541460488,11083786570,1,0⟩,
  ⟨37778967891788541460490,11083786570,5,0⟩,
  ⟨37778967891788541460492,11083786570,5,0⟩,
  ⟨37778967891788573966344,11083786570,1,0⟩,
  ⟨37778967891788573966346,11083786570,5,0⟩,
  ⟨37778967891788573966348,11083786570,6,0⟩,
  ⟨37778967891788573966350,11083786570,1,0⟩,
  ⟨37778967891788573966378,11083786570,1,0⟩,
  ⟨37778967891788573966380,11083786570,4,0⟩,
  ⟨37778967891788573966382,11083786570,3,0⟩,
  ⟨37778967891788575014922,11083786570,1,0⟩,
  ⟨37778967891788575014924,11083786570,4,0⟩,
  ⟨37778967891788575014926,11083786570,3,0⟩,
  ⟨37778967891790687895562,11083786570,1,0⟩,
  ⟨37778967891790687895564,11083786570,4,0⟩,
  ⟨37778967891790687895566,11083786570,3,0⟩,
  ⟨32772,11083786571,1,0⟩,
  ⟨32774,11083786571,6,0⟩,
  ⟨32776,11083786571,8,0⟩,
  ⟨32778,11083786571,2,0⟩,
  ⟨33587206,11083786571,1,0⟩,
  ⟨33587208,11083786571,5,0⟩,
  ⟨33587210,11083786571,4,0⟩,
  ⟨34359771142,11083786571,1,0⟩,
  ⟨34359771144,11083786571,5,0⟩,
  ⟨34359771146,11083786571,5,0⟩,
  ⟨34393325576,11083786571,1,0⟩,
  ⟨34393325578,11083786571,4,0⟩,
  ⟨34393325580,11083786571,2,0⟩,
  ⟨36028797018996742,11083786571,1,0⟩,
  ⟨36028797018996744,11083786571,5,0⟩,
  ⟨36028797018996746,11083786571,5,0⟩,
  ⟨36028797052551176,11083786571,1,0⟩,
  ⟨36028797052551178,11083786571,4,0⟩,
  ⟨36028797052551180,11083786571,2,0⟩,
  ⟨1152921504606879750,11083786571,1,0⟩,
  ⟨1152921504606879752,11083786571,5,0⟩,
  ⟨1152921504606879754,11083786571,5,0⟩,
  ⟨1152921504606879756,11083786571,1,0⟩,
  ⟨1152921504640434184,11083786571,1,0⟩,
  ⟨1152921504640434186,11083786571,4,0⟩,
  ⟨1152921504640434188,11083786571,2,0⟩,
  ⟨1152921538966618120,11083786571,1,0⟩,
  ⟨1152921538966618122,11083786571,4,0⟩,
  ⟨1152921538966618124,11083786571,3,0⟩,
  ⟨1152921539000172554,11083786571,1,0⟩,
  ⟨1152921539000172556,11083786571,3,0⟩,
  ⟨1152921539000172558,11083786571,1,0⟩,
  ⟨1188950301625843720,11083786571,1,0⟩,
  ⟨1188950301625843722,11083786571,4,0⟩,
  ⟨1188950301625843724,11083786571,3,0⟩,
  ⟨1188950301659398154,11083786571,1,0⟩,
  ⟨1188950301659398156,11083786571,3,0⟩,
  ⟨1188950301659398158,11083786571,1,0⟩,
  ⟨73786976294838239240,11083786571,1,0⟩,
  ⟨73786976294838239242,11083786571,4,0⟩,
  ⟨73786976294838239244,11083786571,3,0⟩,
  ⟨73786976294871793674,11083786571,1,0⟩,
  ⟨73786976294871793676,11083786571,3,0⟩,
  ⟨73786976294871793678,11083786571,1,0⟩,
  ⟨37778931862957161742342,11083786571,1,0⟩,
  ⟨37778931862957161742344,11083786571,5,0⟩,
  ⟨37778931862957161742346,11083786571,5,0⟩,
  ⟨37778931862957161742348,11083786571,1,0⟩,
  ⟨37778931862957195296776,11083786571,1,0⟩,
  ⟨37778931862957195296778,11083786571,4,0⟩,
  ⟨37778931862957195296780,11083786571,2,0⟩,
  ⟨37778931862991521480712,11083786571,1,0⟩,
  ⟨37778931862991521480714,11083786571,4,0⟩,
  ⟨37778931862991521480716,11083786571,3,0⟩,
  ⟨37778931862991555035146,11083786571,1,0⟩,
  ⟨37778931862991555035148,11083786571,3,0⟩,
  ⟨37778931862991555035150,11083786571,1,0⟩,
  ⟨37778967891754180706312,11083786571,1,0⟩,
  ⟨37778967891754180706314,11083786571,4,0⟩,
  ⟨37778967891754180706316,11083786571,3,0⟩,
  ⟨37778967891754214260746,11083786571,1,0⟩,
  ⟨37778967891754214260748,11083786571,3,0⟩,
  ⟨37778967891754214260750,11083786571,1,0⟩,
  ⟨1073774599,11083786601,1,0⟩,
  ⟨1073774601,11083786601,4,0⟩,
  ⟨1073774603,11083786601,2,0⟩,
  ⟨35433512969,11083786601,1,0⟩,
  ⟨35433512971,11083786601,3,0⟩,
  ⟨36028798092738569,11083786601,1,0⟩,
  ⟨36028798092738571,11083786601,3,0⟩,
  ⟨1152921505680621577,11083786601,1,0⟩,
  ⟨1152921505680621579,11083786601,3,0⟩,
  ⟨1152921505680621581,11083786601,1,0⟩,
  ⟨1152921540040359947,11083786601,1,0⟩,
  ⟨1152921540040359949,11083786601,2,0⟩,
  ⟨1188950302699585547,11083786601,1,0⟩,
  ⟨1188950302699585549,11083786601,2,0⟩,
  ⟨73786976295911981067,11083786601,1,0⟩,
  ⟨73786976295911981069,11083786601,2,0⟩,
  ⟨37778931862958235484169,11083786601,1,0⟩,
  ⟨37778931862958235484171,11083786601,3,0⟩,
  ⟨37778931862958235484173,11083786601,1,0⟩,
  ⟨37778931862992595222539,11083786601,1,0⟩,
  ⟨37778931862992595222541,11083786601,2,0⟩,
  ⟨37778967891755254448139,11083786601,1,0⟩,
  ⟨37778967891755254448141,11083786601,2,0⟩,
  ⟨1073741829,11083786602,1,0⟩,
  ⟨1073741831,11083786602,4,0⟩,
  ⟨1073741833,11083786602,2,0⟩,
  ⟨1073742855,11083786602,1,0⟩,
  ⟨1073742857,11083786602,4,0⟩,
  ⟨1073742859,11083786602,2,0⟩,
  ⟨35433480199,11083786602,2,0⟩,
  ⟨35433480201,11083786602,7,0⟩,
  ⟨35433480203,11083786602,2,0⟩,
  ⟨35433481225,11083786602,1,0⟩,
  ⟨35433481227,11083786602,3,0⟩,
  ⟨36028798092705799,11083786602,1,0⟩,
  ⟨36028798092705801,11083786602,3,0⟩,
  ⟨36028798092706825,11083786602,1,0⟩,
  ⟨36028798092706827,11083786602,3,0⟩,
  ⟨36028832452444169,11083786602,1,0⟩,
  ⟨36028832452444171,11083786602,3,0⟩,
  ⟨1152921505680588807,11083786602,1,0⟩,
  ⟨1152921505680588809,11083786602,3,0⟩,
  ⟨1152921505680588811,11083786602,1,0⟩,
  ⟨1152921505680589833,11083786602,1,0⟩,
  ⟨1152921505680589835,11083786602,3,0⟩,
  ⟨1152921505680589837,11083786602,1,0⟩,
  ⟨1152921540040327177,11083786602,2,0⟩,
  ⟨1152921540040327179,11083786602,5,0⟩,
  ⟨1152921540040327181,11083786602,1,0⟩,
  ⟨1152921540040328203,11083786602,1,0⟩,
  ⟨1152921540040328205,11083786602,2,0⟩,
  ⟨1188950302699552777,11083786602,1,0⟩,
  ⟨1188950302699552779,11083786602,2,0⟩,
  ⟨1188950302699553803,11083786602,1,0⟩,
  ⟨1188950302699553805,11083786602,2,0⟩,
  ⟨1188950337059291147,11083786602,1,0⟩,
  ⟨1188950337059291149,11083786602,2,0⟩,
  ⟨73786976295911948297,11083786602,1,0⟩,
  ⟨73786976295911948299,11083786602,2,0⟩,
  ⟨73786976295911949323,11083786602,1,0⟩,
  ⟨73786976295911949325,11083786602,2,0⟩,
  ⟨73786976330271686667,11083786602,1,0⟩,
  ⟨73786976330271686669,11083786602,2,0⟩,
  ⟨37778931862958235451399,11083786602,1,0⟩,
  ⟨37778931862958235451401,11083786602,3,0⟩,
  ⟨37778931862958235451403,11083786602,1,0⟩,
  ⟨37778931862958235452425,11083786602,1,0⟩,
  ⟨37778931862958235452427,11083786602,3,0⟩,
  ⟨37778931862958235452429,11083786602,1,0⟩,
  ⟨37778931862992595189769,11083786602,2,0⟩,
  ⟨37778931862992595189771,11083786602,5,0⟩,
  ⟨37778931862992595189773,11083786602,1,0⟩,
  ⟨37778931862992595190795,11083786602,1,0⟩,
  ⟨37778931862992595190797,11083786602,2,0⟩,
  ⟨37778967891755254415369,11083786602,1,0⟩,
  ⟨37778967891755254415371,11083786602,2,0⟩,
  ⟨37778967891755254416395,11083786602,1,0⟩,
  ⟨37778967891755254416397,11083786602,2,0⟩,
  ⟨37778967891789614153739,11083786602,1,0⟩,
  ⟨37778967891789614153741,11083786602,2,0⟩,
  ⟨35433480201,11083787562,1,0⟩,
  ⟨35433480203,11083787562,2,0⟩,
  ⟨1152921540040327179,11083787562,1,0⟩,
  ⟨1152921540040327181,11083787562,1,0⟩,
  ⟨37778931862992595189771,11083787562,1,0⟩,
  ⟨37778931862992595189773,11083787562,1,0⟩,
  ⟨35433512969,11083787563,(-1),0⟩,
  ⟨35433512971,11083787563,(-2),0⟩,
  ⟨1152921540040359947,11083787563,(-1),0⟩,
  ⟨1152921540040359949,11083787563,(-1),0⟩,
  ⟨37778931862992595222539,11083787563,(-1),0⟩,
  ⟨37778931862992595222541,11083787563,(-1),0⟩,
  ⟨34359738374,11083787594,1,0⟩,
  ⟨34359738376,11083787594,2,0⟩,
  ⟨34359738408,11083787594,1,0⟩,
  ⟨34359738410,11083787594,2,0⟩,
  ⟨34360786952,11083787594,1,0⟩,
  ⟨34360786954,11083787594,2,0⟩,
  ⟨34393292808,11083787594,1,0⟩,
  ⟨34393292810,11083787594,2,0⟩,
  ⟨34393292842,11083787594,1,0⟩,
  ⟨34393292844,11083787594,2,0⟩,
  ⟨34394341386,11083787594,1,0⟩,
  ⟨34394341388,11083787594,2,0⟩,
  ⟨36507222026,11083787594,1,0⟩,
  ⟨36507222028,11083787594,2,0⟩,
  ⟨1152921538966585352,11083787594,1,0⟩,
  ⟨1152921538966585354,11083787594,1,0⟩,
  ⟨1152921538966585386,11083787594,1,0⟩,
  ⟨1152921538966585388,11083787594,1,0⟩,
  ⟨1152921538967633930,11083787594,1,0⟩,
  ⟨1152921538967633932,11083787594,1,0⟩,
  ⟨1152921539000139786,11083787594,1,0⟩,
  ⟨1152921539000139788,11083787594,1,0⟩,
  ⟨1152921539000139820,11083787594,1,0⟩,
  ⟨1152921539000139822,11083787594,1,0⟩,
  ⟨1152921539001188364,11083787594,1,0⟩,
  ⟨1152921539001188366,11083787594,1,0⟩,
  ⟨1152921541114069004,11083787594,1,0⟩,
  ⟨1152921541114069006,11083787594,1,0⟩,
  ⟨37778931862991521447944,11083787594,1,0⟩,
  ⟨37778931862991521447946,11083787594,1,0⟩,
  ⟨37778931862991521447978,11083787594,1,0⟩,
  ⟨37778931862991521447980,11083787594,1,0⟩,
  ⟨37778931862991522496522,11083787594,1,0⟩,
  ⟨37778931862991522496524,11083787594,1,0⟩,
  ⟨37778931862991555002378,11083787594,1,0⟩,
  ⟨37778931862991555002380,11083787594,1,0⟩,
  ⟨37778931862991555002412,11083787594,1,0⟩,
  ⟨37778931862991555002414,11083787594,1,0⟩,
  ⟨37778931862991556050956,11083787594,1,0⟩,
  ⟨37778931862991556050958,11083787594,1,0⟩,
  ⟨37778931862993668931596,11083787594,1,0⟩,
  ⟨37778931862993668931598,11083787594,1,0⟩,
  ⟨34359771144,11083787595,1,0⟩,
  ⟨34359771146,11083787595,2,0⟩,
  ⟨34393325578,11083787595,1,0⟩,
  ⟨34393325580,11083787595,2,0⟩,
  ⟨1152921538966618122,11083787595,1,0⟩,
  ⟨1152921538966618124,11083787595,1,0⟩,
  ⟨1152921539000172556,11083787595,1,0⟩,
  ⟨1152921539000172558,11083787595,1,0⟩,
  ⟨37778931862991521480714,11083787595,1,0⟩,
  ⟨37778931862991521480716,11083787595,1,0⟩,
  ⟨37778931862991555035148,11083787595,1,0⟩,
  ⟨37778931862991555035150,11083787595,1,0⟩,
  ⟨36893488148492845066,11117340970,1,0⟩,
  ⟨36893488148492846092,11117340970,1,0⟩,
  ⟨36893488182852583436,11117340970,1,0⟩,
  ⟨36893488148492877836,11117340971,1,0⟩,
  ⟨36893488147419136009,11117341001,1,0⟩,
  ⟨36893488147419136011,11117341001,1,0⟩,
  ⟨36893488147452690443,11117341001,1,0⟩,
  ⟨36893488147419103237,11117341002,1,0⟩,
  ⟨36893488147419103239,11117341002,4,0⟩,
  ⟨36893488147419103241,11117341002,2,0⟩,
  ⟨36893488147419103271,11117341002,1,0⟩,
  ⟨36893488147419103273,11117341002,3,0⟩,
  ⟨36893488147419103275,11117341002,1,0⟩,
  ⟨36893488147419104263,11117341002,1,0⟩,
  ⟨36893488147419104265,11117341002,3,0⟩,
  ⟨36893488147419104267,11117341002,1,0⟩,
  ⟨36893488147419104297,11117341002,1,0⟩,
  ⟨36893488147419104299,11117341002,2,0⟩,
  ⟨36893488147419168777,11117341002,(-1),0⟩,
  ⟨36893488147419168779,11117341002,(-2),0⟩,
  ⟨36893488147420151815,11117341002,1,0⟩,
  ⟨36893488147420151817,11117341002,3,0⟩,
  ⟨36893488147420151819,11117341002,1,0⟩,
  ⟨36893488147420152841,11117341002,1,0⟩,
  ⟨36893488147420152843,11117341002,2,0⟩,
  ⟨36893488147452657671,11117341002,1,0⟩,
  ⟨36893488147452657673,11117341002,3,0⟩,
  ⟨36893488147452657705,11117341002,1,0⟩,
  ⟨36893488147452657707,11117341002,2,0⟩,
  ⟨36893488147452658697,11117341002,1,0⟩,
  ⟨36893488147452658699,11117341002,2,0⟩,
  ⟨36893488147452658731,11117341002,1,0⟩,
  ⟨36893488147452658733,11117341002,1,0⟩,
  ⟨36893488147452723211,11117341002,(-1),0⟩,
  ⟨36893488147452723213,11117341002,(-1),0⟩,
  ⟨36893488147453706249,11117341002,1,0⟩,
  ⟨36893488147453706251,11117341002,2,0⟩,
  ⟨36893488147453707275,11117341002,1,0⟩,
  ⟨36893488147453707277,11117341002,1,0⟩,
  ⟨36893488149566586889,11117341002,1,0⟩,
  ⟨36893488149566586891,11117341002,2,0⟩,
  ⟨36893488149566587915,11117341002,1,0⟩,
  ⟨36893488149566587917,11117341002,1,0⟩,
  ⟨36893488181778841607,11117341002,1,0⟩,
  ⟨36893488181778841609,11117341002,3,0⟩,
  ⟨36893488181778841611,11117341002,1,0⟩,
  ⟨36893488181778841641,11117341002,1,0⟩,
  ⟨36893488181778841643,11117341002,2,0⟩,
  ⟨36893488181779890185,11117341002,1,0⟩,
  ⟨36893488181779890187,11117341002,2,0⟩,
  ⟨36893488181812396041,11117341002,1,0⟩,
  ⟨36893488181812396043,11117341002,2,0⟩,
  ⟨36893488181812396075,11117341002,1,0⟩,
  ⟨36893488181812396077,11117341002,1,0⟩,
  ⟨36893488181813444619,11117341002,1,0⟩,
  ⟨36893488181813444621,11117341002,1,0⟩,
  ⟨36893488183926325259,11117341002,1,0⟩,
  ⟨36893488183926325261,11117341002,1,0⟩,
  ⟨36893488147419136009,11117341003,1,0⟩,
  ⟨36893488147419136011,11117341003,1,0⟩,
  ⟨36893488147452690443,11117341003,1,0⟩,
  ⟨36893488148492877836,11117341033,1,0⟩,
  ⟨36893488148492845066,11117341034,1,0⟩,
  ⟨36893488148492846092,11117341034,1,0⟩,
  ⟨36893488182852583436,11117341034,1,0⟩,
  ⟨36893488182852583436,11117341994,1,0⟩,
  ⟨36893488182852616204,11117341995,(-1),0⟩,
  ⟨36893488181778841609,11117342026,1,0⟩,
  ⟨36893488181778841643,11117342026,1,0⟩,
  ⟨36893488181779890187,11117342026,1,0⟩,
  ⟨36893488181812396043,11117342026,1,0⟩,
  ⟨36893488181812396077,11117342026,1,0⟩,
  ⟨36893488181813444621,11117342026,1,0⟩,
  ⟨36893488183926325261,11117342026,1,0⟩,
  ⟨36893488181778874379,11117342027,1,0⟩,
  ⟨36893488181812428813,11117342027,1,0⟩],[0, 0, 42, 0, 41, 0, 0, 0, 0, 0],false⟩
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pathAFirstSlackPureOriginal : PureRadixMatrix 12 := fun i j=>match i.val,j.val with
  | 0,0=>[⟨0,1108378657,1,0⟩]
  | 0,1=>[⟨1,1108378657,0,1⟩]
  | 0,3=>[⟨1,1108378657,0,1⟩]
  | 0,8=>[⟨1,1108378657,0,1⟩]
  | 1,0=>[⟨1,1108378657,0,1⟩]
  | 1,1=>[⟨0,1108378657,1,0⟩]
  | 1,5=>[⟨1,1108378657,0,1⟩]
  | 1,6=>[⟨1,1108378657,0,1⟩]
  | 2,2=>[⟨0,1108378657,1,0⟩]
  | 2,3=>[⟨1,1108378657,0,1⟩]
  | 2,4=>[⟨1,1108378657,0,1⟩]
  | 2,11=>[⟨1,1108378657,0,1⟩]
  | 3,0=>[⟨1,1108378657,0,1⟩]
  | 3,2=>[⟨1,1108378657,0,1⟩]
  | 3,3=>[⟨0,1108378657,1,0⟩]
  | 3,9=>[⟨1,1108378657,0,1⟩]
  | 4,2=>[⟨1,1108378657,0,1⟩]
  | 4,4=>[⟨0,1108378657,1,0⟩]
  | 4,7=>[⟨1,1108378657,0,1⟩]
  | 4,10=>[⟨1,1108378657,0,1⟩]
  | 5,1=>[⟨1,1108378657,0,1⟩]
  | 5,5=>[⟨0,1108378657,1,0⟩,
  ⟨34,1108378657,1,0⟩,
  ⟨1048578,1108378657,1,0⟩]
  | 5,6=>[⟨32770,1108378658,(-1),0⟩]
  | 5,8=>[⟨1073741826,1108378689,0,(-1)⟩]
  | 6,1=>[⟨1,1108378657,0,1⟩]
  | 6,5=>[⟨32770,1108378656,(-1),0⟩]
  | 6,6=>[⟨0,1108378657,1,0⟩,
  ⟨1026,1108378657,1,0⟩,
  ⟨34359738370,1108378657,1,0⟩]
  | 6,9=>[⟨34359738370,1108379681,1,0⟩]
  | 7,4=>[⟨1,1108378657,0,1⟩]
  | 7,7=>[⟨0,1108378657,1,0⟩,
  ⟨1099511627778,1108378657,1,0⟩]
  | 7,8=>[⟨1,1108411425,0,1⟩]
  | 7,10=>[⟨1125899906842626,1109427233,(-1),0⟩]
  | 8,0=>[⟨1,1108378657,0,1⟩]
  | 8,5=>[⟨1073741826,1108378625,0,(-1)⟩]
  | 8,7=>[⟨1,1108345889,0,1⟩]
  | 8,8=>[⟨0,1108378657,1,0⟩,
  ⟨33554434,1108378657,1,0⟩]
  | 9,3=>[⟨1,1108378657,0,1⟩]
  | 9,6=>[⟨34359738370,1108377633,1,0⟩]
  | 9,9=>[⟨0,1108378657,1,0⟩,
  ⟨34359738370,1108378657,1,0⟩,
  ⟨36028797018963970,1108378657,1,0⟩]
  | 9,11=>[⟨36893488147419103234,1141933089,0,(-1)⟩]
  | 10,4=>[⟨1,1108378657,0,1⟩]
  | 10,7=>[⟨1125899906842626,1107330081,(-1),0⟩]
  | 10,10=>[⟨0,1108378657,1,0⟩,
  ⟨35184372088834,1108378657,1,0⟩,
  ⟨1180591620717411303426,1108378657,1,0⟩]
  | 10,11=>[⟨1208925819614629174706178,2182120481,0,(-1)⟩]
  | 11,2=>[⟨1,1108378657,0,1⟩]
  | 11,9=>[⟨36893488147419103234,1074824225,0,(-1)⟩]
  | 11,10=>[⟨1208925819614629174706178,34636833,0,(-1)⟩]
  | 11,11=>[⟨0,1108378657,1,0⟩,
  ⟨1152921504606846978,1108378657,1,0⟩,
  ⟨37778931862957161709570,1108378657,1,0⟩]
  | _,_=>[]
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pathASecondSlackPureMemoTable : ℕ→PureFullMemoNode
  | 0=>pathASecondSlackPureMemoNode00
  | 1=>pathASecondSlackPureMemoNode01
  | 2=>pathASecondSlackPureMemoNode02
  | 3=>pathASecondSlackPureMemoNode03
  | 4=>pathASecondSlackPureMemoNode04
  | 5=>pathASecondSlackPureMemoNode05
  | 6=>pathASecondSlackPureMemoNode06
  | 7=>pathASecondSlackPureMemoNode07
  | 8=>pathASecondSlackPureMemoNode08
  | 9=>pathASecondSlackPureMemoNode09
  | 10=>pathASecondSlackPureMemoNode10
  | 11=>pathASecondSlackPureMemoNode11
  | 12=>pathASecondSlackPureMemoNode12
  | 13=>pathASecondSlackPureMemoNode13
  | 14=>pathASecondSlackPureMemoNode14
  | 15=>pathASecondSlackPureMemoNode15
  | 16=>pathASecondSlackPureMemoNode16
  | 17=>pathASecondSlackPureMemoNode17
  | 18=>pathASecondSlackPureMemoNode18
  | 19=>pathASecondSlackPureMemoNode19
  | 20=>pathASecondSlackPureMemoNode20
  | 21=>pathASecondSlackPureMemoNode21
  | 22=>pathASecondSlackPureMemoNode22
  | 23=>pathASecondSlackPureMemoNode23
  | 24=>pathASecondSlackPureMemoNode24
  | 25=>pathASecondSlackPureMemoNode25
  | 26=>pathASecondSlackPureMemoNode26
  | 27=>pathASecondSlackPureMemoNode27
  | 28=>pathASecondSlackPureMemoNode28
  | 29=>pathASecondSlackPureMemoNode29
  | 30=>pathASecondSlackPureMemoNode30
  | 31=>pathASecondSlackPureMemoNode31
  | 32=>pathASecondSlackPureMemoNode32
  | 33=>pathASecondSlackPureMemoNode33
  | 34=>pathASecondSlackPureMemoNode34
  | 35=>pathASecondSlackPureMemoNode35
  | 36=>pathASecondSlackPureMemoNode36
  | 37=>pathASecondSlackPureMemoNode37
  | 38=>pathASecondSlackPureMemoNode38
  | 39=>pathASecondSlackPureMemoNode39
  | 40=>pathASecondSlackPureMemoNode40
  | 41=>pathASecondSlackPureMemoNode41
  | 42=>pathASecondSlackPureMemoNode42
  | 43=>pathASecondSlackPureMemoNode43
  | _=>default
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathASecondSlackPureMemoCheck00 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 0=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck01 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 1=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck02 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 2=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck03 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 3=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck04 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 4=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck05 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 5=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck06 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 6=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck07 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 7=true := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathASecondSlackPureMemoCheck08 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 8=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck09 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 9=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck10 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 10=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck11 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 11=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck12 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 12=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck13 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 13=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck14 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 14=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck15 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 15=true := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathASecondSlackPureMemoCheck16 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 16=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck17 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 17=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck18 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 18=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck19 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 19=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck20 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 20=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck21 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 21=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck22 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 22=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck23 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 23=true := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathASecondSlackPureMemoCheck24 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 24=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck25 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 25=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck26 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 26=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck27 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 27=true := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathASecondSlackPureMemoCheck28 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 28=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck29 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 29=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck30 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 30=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck31 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 31=true := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathASecondSlackPureMemoCheck32 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 32=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck33 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 33=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck34 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 34=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck35 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 35=true := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathASecondSlackPureMemoCheck36 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 36=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck37 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 37=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck38 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 38=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck39 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 39=true := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathASecondSlackPureMemoCheck40 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 40=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck41 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 41=true := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathASecondSlackPureMemoCheck42 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 42=true := by
  decide +kernel
theorem pathASecondSlackPureMemoCheck43 : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 43=true := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathASecondSlackPureMemo_all : ∀ i,i<44→pureFullMemoNodeCorrect pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 i := by
  intro i hi
  have E : pureFullMemoNodeCheck pathAFirstSlackPureOriginal pathASecondSlackPureMemoTable 44 i=true := by
    by_cases h0:i=0
    · subst i; exact pathASecondSlackPureMemoCheck00
    by_cases h1:i=1
    · subst i; exact pathASecondSlackPureMemoCheck01
    by_cases h2:i=2
    · subst i; exact pathASecondSlackPureMemoCheck02
    by_cases h3:i=3
    · subst i; exact pathASecondSlackPureMemoCheck03
    by_cases h4:i=4
    · subst i; exact pathASecondSlackPureMemoCheck04
    by_cases h5:i=5
    · subst i; exact pathASecondSlackPureMemoCheck05
    by_cases h6:i=6
    · subst i; exact pathASecondSlackPureMemoCheck06
    by_cases h7:i=7
    · subst i; exact pathASecondSlackPureMemoCheck07
    by_cases h8:i=8
    · subst i; exact pathASecondSlackPureMemoCheck08
    by_cases h9:i=9
    · subst i; exact pathASecondSlackPureMemoCheck09
    by_cases h10:i=10
    · subst i; exact pathASecondSlackPureMemoCheck10
    by_cases h11:i=11
    · subst i; exact pathASecondSlackPureMemoCheck11
    by_cases h12:i=12
    · subst i; exact pathASecondSlackPureMemoCheck12
    by_cases h13:i=13
    · subst i; exact pathASecondSlackPureMemoCheck13
    by_cases h14:i=14
    · subst i; exact pathASecondSlackPureMemoCheck14
    by_cases h15:i=15
    · subst i; exact pathASecondSlackPureMemoCheck15
    by_cases h16:i=16
    · subst i; exact pathASecondSlackPureMemoCheck16
    by_cases h17:i=17
    · subst i; exact pathASecondSlackPureMemoCheck17
    by_cases h18:i=18
    · subst i; exact pathASecondSlackPureMemoCheck18
    by_cases h19:i=19
    · subst i; exact pathASecondSlackPureMemoCheck19
    by_cases h20:i=20
    · subst i; exact pathASecondSlackPureMemoCheck20
    by_cases h21:i=21
    · subst i; exact pathASecondSlackPureMemoCheck21
    by_cases h22:i=22
    · subst i; exact pathASecondSlackPureMemoCheck22
    by_cases h23:i=23
    · subst i; exact pathASecondSlackPureMemoCheck23
    by_cases h24:i=24
    · subst i; exact pathASecondSlackPureMemoCheck24
    by_cases h25:i=25
    · subst i; exact pathASecondSlackPureMemoCheck25
    by_cases h26:i=26
    · subst i; exact pathASecondSlackPureMemoCheck26
    by_cases h27:i=27
    · subst i; exact pathASecondSlackPureMemoCheck27
    by_cases h28:i=28
    · subst i; exact pathASecondSlackPureMemoCheck28
    by_cases h29:i=29
    · subst i; exact pathASecondSlackPureMemoCheck29
    by_cases h30:i=30
    · subst i; exact pathASecondSlackPureMemoCheck30
    by_cases h31:i=31
    · subst i; exact pathASecondSlackPureMemoCheck31
    by_cases h32:i=32
    · subst i; exact pathASecondSlackPureMemoCheck32
    by_cases h33:i=33
    · subst i; exact pathASecondSlackPureMemoCheck33
    by_cases h34:i=34
    · subst i; exact pathASecondSlackPureMemoCheck34
    by_cases h35:i=35
    · subst i; exact pathASecondSlackPureMemoCheck35
    by_cases h36:i=36
    · subst i; exact pathASecondSlackPureMemoCheck36
    by_cases h37:i=37
    · subst i; exact pathASecondSlackPureMemoCheck37
    by_cases h38:i=38
    · subst i; exact pathASecondSlackPureMemoCheck38
    by_cases h39:i=39
    · subst i; exact pathASecondSlackPureMemoCheck39
    by_cases h40:i=40
    · subst i; exact pathASecondSlackPureMemoCheck40
    by_cases h41:i=41
    · subst i; exact pathASecondSlackPureMemoCheck41
    by_cases h42:i=42
    · subst i; exact pathASecondSlackPureMemoCheck42
    have h:i=43:=by omega
    subst i; exact pathASecondSlackPureMemoCheck43
  exact pureFullMemoNodeCheck_sound _ _ _ _ E
theorem pathASecondSlackPureMemo_root : pureRadixSparseDet 10 (pureMemoMinor pathAFirstSlackPureOriginal 10 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11] [0, 1, 2, 3, 4, 5, 6, 8, 9, 11])=pathASecondSlackPureMemoNode43.value := by
  exact pureFullMemoNodeSound _ _ _ pathASecondSlackPureMemo_all 10 43 (by decide) (by decide)
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Matrix Astra2.BenzenoidFourAdjacent

/-- The narrow implementation is a lossless change of record layout,
with the same numeric keys and Gaussian integer coefficients. -/
def expRadixToPure (a : ExpRadixTerm) : PureRadixTerm :=
  ⟨a.powerCode,a.angleCode,a.coeff.re,a.coeff.im⟩
def pureRadixToExp (a : PureRadixTerm) : ExpRadixTerm :=
  ⟨a.powerCode,a.angleCode,⟨a.re,a.im⟩⟩

@[simp] lemma pureRadixToExp_toPure (a : ExpRadixTerm) : pureRadixToExp (expRadixToPure a)=a := by
  cases a with
  | mk p q c=>cases c;rfl

lemma expRadixToPure_list_injective : Function.Injective (List.map expRadixToPure) := by
  intro a b h
  have E := congrArg (List.map pureRadixToExp) h
  simpa [List.map_map,Function.comp_def] using E

lemma expRadixToPure_mul (a b : ExpRadixTerm) :
    expRadixToPure (expRadixMul a b)=pureRadixMul (expRadixToPure a) (expRadixToPure b) := rfl
lemma expRadixToPure_scale (c : ℤ) (a : ExpRadixTerm) :
    expRadixToPure (expRadixScale c a)=pureRadixScale c (expRadixToPure a) := rfl
lemma expRadixToPure_key (a : ExpRadixTerm) : pureRadixKey (expRadixToPure a)=expRadixKey a := rfl
lemma expRadixToPure_keyLE (a b : ExpRadixTerm) :
    pureRadixKeyLE (expRadixToPure a) (expRadixToPure b)=expRadixKeyLE a b := rfl

lemma pureRadixMerge_map {α β : Type*} (f : α→β) (ca : α→α→Bool) (cb : β→β→Bool)
    (h : ∀ a b,cb (f a) (f b)=ca a b) (n : ℕ) (l r : List α) :
    (starMergeFuel ca n l r).map f=pureRadixMergeFuel cb n (l.map f) (r.map f) := by
  induction n generalizing l r with
  | zero=>simp [starMergeFuel,pureRadixMergeFuel]
  | succ n ih=>
    cases l with
    | nil=>simp [starMergeFuel,pureRadixMergeFuel]
    | cons a l=>
      cases r with
      | nil=>simp [starMergeFuel,pureRadixMergeFuel]
      | cons b r=>
        by_cases H : ca a b
        · simp only [starMergeFuel,pureRadixMergeFuel,List.map_cons,h,H,if_pos,ih]
        · simp [starMergeFuel,pureRadixMergeFuel,h,H,ih]

lemma pureRadixSort_map {α β : Type*} (f : α→β) (ca : α→α→Bool) (cb : β→β→Bool)
    (h : ∀ a b,cb (f a) (f b)=ca a b) (n : ℕ) (l : List α) :
    (starSortFuel ca n l).map f=pureRadixSortFuel cb n (l.map f) := by
  induction n generalizing l with
  | zero=>rfl
  | succ n ih=>
    by_cases H : l.length≤1
    · simp [starSortFuel,pureRadixSortFuel,H]
    · simp only [starSortFuel,pureRadixSortFuel,List.length_map,if_neg H]
      rw [pureRadixMerge_map f ca cb h,ih,ih]
      simp [List.map_take,List.map_drop]

lemma expRadixCollect_map (p : ExpRadixPoly) :
    (expRadixCollect p).map expRadixToPure=pureRadixCollect (p.map expRadixToPure) := by
  induction p with
  | nil=>rfl
  | cons a p ih=>
    simp only [expRadixCollect,List.map_cons,pureRadixCollect,←ih]
    cases hp : expRadixCollect p with
    | nil=>rfl
    | cons b q=>
      by_cases h : expRadixKey a=expRadixKey b
      · have H : pureRadixKey (expRadixToPure a)=pureRadixKey (expRadixToPure b) := h
        simp only [if_pos h,if_pos H,List.map_cons]
        rfl
      · have H : pureRadixKey (expRadixToPure a)≠pureRadixKey (expRadixToPure b) := h
        simp only [if_neg h,if_neg H,List.map_cons]

lemma expRadixToPure_nonzero (a : ExpRadixTerm) :
    a.coeff≠expGZero ↔ (expRadixToPure a).re≠0∨(expRadixToPure a).im≠0 := by
  cases a with
  | mk p q c=>
    cases c with
    | mk r i=>simp [expRadixToPure,expGZero,ExpGaussian.mk.injEq] <;> tauto

lemma expRadixToPure_filter (p : ExpRadixPoly) :
    (p.filter (fun a=>a.coeff≠expGZero)).map expRadixToPure=
      (p.map expRadixToPure).filter (fun a=>a.re≠0∨a.im≠0) := by
  induction p with
  | nil=>rfl
  | cons a p ih=>
    by_cases h : a.coeff≠expGZero
    · have h' := (expRadixToPure_nonzero a).mp h
      simp [h,h'] at ih ⊢ <;> exact ih
    · have h' : ¬((expRadixToPure a).re≠0∨(expRadixToPure a).im≠0) := fun H=>h ((expRadixToPure_nonzero a).mpr H)
      simp [h,h'] at ih ⊢ <;> exact ih

theorem expRadixNormalize_map (p : ExpRadixPoly) :
    (expRadixNormalize p).map expRadixToPure=pureRadixNormalize (p.map expRadixToPure) := by
  unfold expRadixNormalize pureRadixNormalize
  rw [expRadixToPure_filter,expRadixCollect_map,pureRadixSort_map expRadixToPure expRadixKeyLE pureRadixKeyLE expRadixToPure_keyLE,
    List.length_map]

lemma expRadixPolyMul_map (a b : ExpRadixPoly) :
    (expRadixPolyMul a b).map expRadixToPure=pureRadixPolyMul (a.map expRadixToPure) (b.map expRadixToPure) := by
  induction a with
  | nil=>rfl
  | cons p a ih=>
    change ((b.map (expRadixMul p)++expRadixPolyMul a b).map expRadixToPure)=
      (b.map expRadixToPure).map (pureRadixMul (expRadixToPure p))++pureRadixPolyMul (a.map expRadixToPure) (b.map expRadixToPure)
    simp only [List.map_append,ih,List.map_map,Function.comp_def,expRadixToPure_mul]

lemma expRadixPolyScale_map (c : ℤ) (p : ExpRadixPoly) :
    (p.map (expRadixScale c)).map expRadixToPure=(p.map expRadixToPure).map (pureRadixScale c) := by
  simp [List.map_map,Function.comp_def,expRadixToPure_scale]

def expRadixMatrixToPure {k : ℕ} (A : Matrix (Fin k) (Fin k) ExpRadixPoly) : PureRadixMatrix k :=
  fun i j=>(A i j).map expRadixToPure

lemma expRadixMatrixToPure_submatrix {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly)
    (i j : Fin (k+1)) (u v : Fin k) :
    expRadixMatrixToPure (A.submatrix i.succAbove j.succAbove) u v=
      expRadixMatrixToPure A (i.succAbove u) (j.succAbove v) := rfl

lemma expRadixMap_nil (p : ExpRadixPoly) : p.map expRadixToPure=[]↔p=[] := by simp

lemma expRadixPure_rowScore {k : ℕ} (A : Matrix (Fin k) (Fin k) ExpRadixPoly) (i : Fin k) :
    pureRadixRowScore (expRadixMatrixToPure A) i=expRadixRowScore A i := by
  unfold pureRadixRowScore expRadixRowScore expRadixMatrixToPure
  have E : List.ofFn (fun j=>(A i j).map expRadixToPure)=(List.ofFn (A i)).map (fun p=>p.map expRadixToPure) := by
    simp [List.map_ofFn,Function.comp_def]
  rw [E]
  dsimp only
  apply Prod.ext
  · have H (p : List ExpRadixPoly) : ((p.map (fun q=>q.map expRadixToPure)).filter (fun r=>r≠[])).length=
        (p.filter (fun r=>r≠[])).length := by
      induction p with
      | nil=>rfl
      | cons a p ih=>
        by_cases h : a=[]
        · simp [h] at ih ⊢ <;> exact ih
        · simp [h,expRadixMap_nil] at ih ⊢ <;> exact ih
    exact H _
  · simp [List.map_map,Function.comp_def]

lemma expRadixPure_pickRow {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly) :
    pureRadixPickRow (expRadixMatrixToPure A)=expRadixPickRow A := by
  simp only [pureRadixPickRow,expRadixPickRow,expRadixPure_rowScore]

lemma expRadixExpand_map {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly)
    (i : Fin (k+1)) (C : Fin (k+1)→ExpRadixPoly) :
    (expRadixExpand A i C).map expRadixToPure=
      pureRadixExpand (expRadixMatrixToPure A) i (fun j=>(C j).map expRadixToPure) := by
  unfold expRadixExpand pureRadixExpand
  rw [expRadixNormalize_map,List.map_flatten,List.map_ofFn]
  congr 2
  congr 1
  funext j
  dsimp only [Function.comp_apply]
  by_cases h : A i j=[]
  · simp [h,expRadixMatrixToPure]
  · have H : expRadixMatrixToPure A i j≠[] := fun H=>h ((expRadixMap_nil _).mp H)
    rw [if_neg h,if_neg H,expRadixPolyScale_map,expRadixPolyMul_map]
    rfl

theorem expRadixSparseDet_map (k : ℕ) (A : Matrix (Fin k) (Fin k) ExpRadixPoly) :
    (expRadixSparseDet k A).map expRadixToPure=pureRadixSparseDet k (expRadixMatrixToPure A) := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    unfold expRadixSparseDet pureRadixSparseDet
    dsimp only
    rw [expRadixPure_pickRow,expRadixExpand_map]
    congr 1
    funext j
    by_cases h : A (expRadixPickRow A) j=[]
    · simp [h,expRadixMatrixToPure]
    · have H : expRadixMatrixToPure A (expRadixPickRow A) j≠[] := fun H=>h ((expRadixMap_nil _).mp H)
      rw [if_neg h,if_neg H,ih]
      rfl

lemma pureRadixZeroPhase_eq (m d : ℕ) : pureRadixZeroPhase d m=expRadixZeroPhase m d := by
  unfold expRadixZeroPhase
  induction m with
  | zero=>rfl
  | succ m ih=>simp [pureRadixZeroPhase,expRadixEncode,ih]

lemma expRadixNonconstant_map (m d : ℕ) (p : ExpRadixPoly) :
    (expRadixNonconstant m d p).map expRadixToPure=pureRadixNonconstant m d (p.map expRadixToPure) := by
  induction p with
  | nil=>rfl
  | cons a p ih=>
    by_cases H : a.angleCode=expRadixZeroPhase m d
    · simp [expRadixNonconstant,pureRadixNonconstant,pureRadixZeroPhase_eq,expRadixToPure,H] at ih ⊢ <;> exact ih
    · simp [expRadixNonconstant,pureRadixNonconstant,pureRadixZeroPhase_eq,expRadixToPure,H] at ih ⊢ <;> exact ih

lemma expRadixExpandGap_map (m : ℕ) {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly)
    (i : Fin (k+1)) (C : Fin (k+1)→ExpRadixPoly) :
    (expRadixExpandGap m A i C).map expRadixToPure=
      pureRadixExpandGap m (expRadixMatrixToPure A) i (fun j=>(C j).map expRadixToPure) := by
  unfold expRadixExpandGap pureRadixExpandGap
  rw [expRadixNormalize_map,expRadixNonconstant_map,List.map_flatten,List.map_ofFn]
  congr 3
  congr 1
  funext j
  dsimp only [Function.comp_apply]
  by_cases h : A i j=[]
  · simp [h,expRadixMatrixToPure]
  · have H : expRadixMatrixToPure A i j≠[] := fun H=>h ((expRadixMap_nil _).mp H)
    rw [if_neg h,if_neg H,expRadixPolyScale_map,expRadixPolyMul_map]
    rfl

theorem expRadixRootGapPoly_map (m : ℕ) {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) ExpRadixPoly) :
    (expRadixRootGapPoly m A).map expRadixToPure=pureRadixRootGapPoly m (expRadixMatrixToPure A) := by
  unfold expRadixRootGapPoly pureRadixRootGapPoly
  dsimp only
  rw [expRadixPure_pickRow,expRadixExpandGap_map]
  congr 1
  funext j
  by_cases h : A (expRadixPickRow A) j=[]
  · simp [h,expRadixMatrixToPure]
  · have H : expRadixMatrixToPure A (expRadixPickRow A) j≠[] := fun H=>h ((expRadixMap_nil _).mp H)
    rw [if_neg h,if_neg H,expRadixSparseDet_map]
    rfl

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Matrix
open scoped Matrix BigOperators
def fivePathAUnpack (k q : ℕ) : ExpTerm 19 7 :=
  ⟨fun i=>k / 32^i.val % 32, fun i=>(Int.ofNat (q / 3^i.val % 3))-1⟩
def fivePathARawPacked (k q : ℕ) (a b : ℤ) : ExpRawTerm 19 7 :=
  ⟨⟨a,b⟩,fivePathAUnpack k q⟩
def fivePathAOriginalRaw (i j : Fin 12) : ExpRawPoly 19 7 :=
  match i.val,j.val with
  | 0,0 => [expRawOne 19 7]
  | 0,1 => [fivePathARawPacked 1 1093 (0) (1)]
  | 0,3 => [fivePathARawPacked 1 1093 (0) (1)]
  | 0,8 => [fivePathARawPacked 1 1093 (0) (1)]
  | 1,0 => [fivePathARawPacked 1 1093 (0) (1)]
  | 1,1 => [expRawOne 19 7]
  | 1,5 => [fivePathARawPacked 1 1093 (0) (1)]
  | 1,6 => [fivePathARawPacked 1 1093 (0) (1)]
  | 2,2 => [expRawOne 19 7]
  | 2,3 => [fivePathARawPacked 1 1093 (0) (1)]
  | 2,4 => [fivePathARawPacked 1 1093 (0) (1)]
  | 2,11 => [fivePathARawPacked 1 1093 (0) (1)]
  | 3,0 => [fivePathARawPacked 1 1093 (0) (1)]
  | 3,2 => [fivePathARawPacked 1 1093 (0) (1)]
  | 3,3 => [expRawOne 19 7]
  | 3,9 => [fivePathARawPacked 1 1093 (0) (1)]
  | 4,2 => [fivePathARawPacked 1 1093 (0) (1)]
  | 4,4 => [expRawOne 19 7]
  | 4,7 => [fivePathARawPacked 1 1093 (0) (1)]
  | 4,10 => [fivePathARawPacked 1 1093 (0) (1)]
  | 5,1 => [fivePathARawPacked 1 1093 (0) (1)]
  | 5,5 => [expRawOne 19 7, fivePathARawPacked 34 1093 (1) (0), fivePathARawPacked 1048578 1093 (1) (0)]
  | 5,6 => [fivePathARawPacked 32770 1094 (-1) (0)]
  | 5,8 => [fivePathARawPacked 1073741826 1096 (0) (-1)]
  | 6,1 => [fivePathARawPacked 1 1093 (0) (1)]
  | 6,5 => [fivePathARawPacked 32770 1092 (-1) (0)]
  | 6,6 => [expRawOne 19 7, fivePathARawPacked 1026 1093 (1) (0), fivePathARawPacked 34359738370 1093 (1) (0)]
  | 6,9 => [fivePathARawPacked 34359738370 1102 (1) (0)]
  | 7,4 => [fivePathARawPacked 1 1093 (0) (1)]
  | 7,7 => [expRawOne 19 7, fivePathARawPacked 1099511627778 1093 (1) (0)]
  | 7,8 => [fivePathARawPacked 1 1120 (0) (1)]
  | 7,10 => [fivePathARawPacked 1125899906842626 1174 (-1) (0)]
  | 8,0 => [fivePathARawPacked 1 1093 (0) (1)]
  | 8,5 => [fivePathARawPacked 1073741826 1090 (0) (-1)]
  | 8,7 => [fivePathARawPacked 1 1066 (0) (1)]
  | 8,8 => [expRawOne 19 7, fivePathARawPacked 33554434 1093 (1) (0)]
  | 9,3 => [fivePathARawPacked 1 1093 (0) (1)]
  | 9,6 => [fivePathARawPacked 34359738370 1084 (1) (0)]
  | 9,9 => [expRawOne 19 7, fivePathARawPacked 34359738370 1093 (1) (0), fivePathARawPacked 36028797018963970 1093 (1) (0)]
  | 9,11 => [fivePathARawPacked 36893488147419103234 1336 (0) (-1)]
  | 10,4 => [fivePathARawPacked 1 1093 (0) (1)]
  | 10,7 => [fivePathARawPacked 1125899906842626 1012 (-1) (0)]
  | 10,10 => [expRawOne 19 7, fivePathARawPacked 35184372088834 1093 (1) (0), fivePathARawPacked 1180591620717411303426 1093 (1) (0)]
  | 10,11 => [fivePathARawPacked 1208925819614629174706178 1822 (0) (-1)]
  | 11,2 => [fivePathARawPacked 1 1093 (0) (1)]
  | 11,9 => [fivePathARawPacked 36893488147419103234 850 (0) (-1)]
  | 11,10 => [fivePathARawPacked 1208925819614629174706178 364 (0) (-1)]
  | 11,11 => [expRawOne 19 7, fivePathARawPacked 1152921504606846978 1093 (1) (0), fivePathARawPacked 37778931862957161709570 1093 (1) (0)]
  | _,_ => []

def fivePathASchurCenter9 : Fin 3→Fin 12 := ![1,3,4]
def fivePathASchurRetained9 : Fin 9→Fin 12 := ![0,5,6,8,2,7,9,10,11]
noncomputable def fivePathASchurCenterRetained9 : Fin 3 ⊕ Fin 9 ≃ Fin 12 :=
  Equiv.ofBijective (Sum.elim fivePathASchurCenter9 fivePathASchurRetained9) (by decide +kernel)
def fivePathASchurSourceRaw9 (i j : Fin 9) : ExpRawPoly 19 7 :=
  expRawNormalize (fivePathAOriginalRaw (fivePathASchurRetained9 i) (fivePathASchurRetained9 j) ++
    (expRawPolyMul (fivePathAOriginalRaw (fivePathASchurRetained9 i) (fivePathASchurCenter9 0))
      (fivePathAOriginalRaw (fivePathASchurCenter9 0) (fivePathASchurRetained9 j))).map (expRawScale (-1)) ++
    (expRawPolyMul (fivePathAOriginalRaw (fivePathASchurRetained9 i) (fivePathASchurCenter9 1))
      (fivePathAOriginalRaw (fivePathASchurCenter9 1) (fivePathASchurRetained9 j))).map (expRawScale (-1)) ++
    (expRawPolyMul (fivePathAOriginalRaw (fivePathASchurRetained9 i) (fivePathASchurCenter9 2))
      (fivePathAOriginalRaw (fivePathASchurCenter9 2) (fivePathASchurRetained9 j))).map (expRawScale (-1)))
def fivePathASchurRaw9 (i j : Fin 9) : ExpRawPoly 19 7 :=
  match i.val,j.val with
  | 0,0 => [expRawOne 19 7, fivePathARawPacked 2 1093 (2) (0)]
  | 0,1 => [fivePathARawPacked 2 1093 (1) (0)]
  | 0,2 => [fivePathARawPacked 2 1093 (1) (0)]
  | 0,3 => [fivePathARawPacked 1 1093 (0) (1)]
  | 0,4 => [fivePathARawPacked 2 1093 (1) (0)]
  | 0,6 => [fivePathARawPacked 2 1093 (1) (0)]
  | 1,0 => [fivePathARawPacked 2 1093 (1) (0)]
  | 1,1 => [expRawOne 19 7, fivePathARawPacked 2 1093 (1) (0), fivePathARawPacked 1048578 1093 (1) (0), fivePathARawPacked 34 1093 (1) (0)]
  | 1,2 => [fivePathARawPacked 2 1093 (1) (0), fivePathARawPacked 32770 1094 (-1) (0)]
  | 1,3 => [fivePathARawPacked 1073741826 1096 (0) (-1)]
  | 2,0 => [fivePathARawPacked 2 1093 (1) (0)]
  | 2,1 => [fivePathARawPacked 2 1093 (1) (0), fivePathARawPacked 32770 1092 (-1) (0)]
  | 2,2 => [expRawOne 19 7, fivePathARawPacked 2 1093 (1) (0), fivePathARawPacked 34359738370 1093 (1) (0), fivePathARawPacked 1026 1093 (1) (0)]
  | 2,6 => [fivePathARawPacked 34359738370 1102 (1) (0)]
  | 3,0 => [fivePathARawPacked 1 1093 (0) (1)]
  | 3,1 => [fivePathARawPacked 1073741826 1090 (0) (-1)]
  | 3,3 => [expRawOne 19 7, fivePathARawPacked 33554434 1093 (1) (0)]
  | 3,5 => [fivePathARawPacked 1 1066 (0) (1)]
  | 4,0 => [fivePathARawPacked 2 1093 (1) (0)]
  | 4,4 => [expRawOne 19 7, fivePathARawPacked 2 1093 (2) (0)]
  | 4,5 => [fivePathARawPacked 2 1093 (1) (0)]
  | 4,6 => [fivePathARawPacked 2 1093 (1) (0)]
  | 4,7 => [fivePathARawPacked 2 1093 (1) (0)]
  | 4,8 => [fivePathARawPacked 1 1093 (0) (1)]
  | 5,3 => [fivePathARawPacked 1 1120 (0) (1)]
  | 5,4 => [fivePathARawPacked 2 1093 (1) (0)]
  | 5,5 => [expRawOne 19 7, fivePathARawPacked 2 1093 (1) (0), fivePathARawPacked 1099511627778 1093 (1) (0)]
  | 5,7 => [fivePathARawPacked 2 1093 (1) (0), fivePathARawPacked 1125899906842626 1174 (-1) (0)]
  | 6,0 => [fivePathARawPacked 2 1093 (1) (0)]
  | 6,2 => [fivePathARawPacked 34359738370 1084 (1) (0)]
  | 6,4 => [fivePathARawPacked 2 1093 (1) (0)]
  | 6,6 => [expRawOne 19 7, fivePathARawPacked 2 1093 (1) (0), fivePathARawPacked 36028797018963970 1093 (1) (0), fivePathARawPacked 34359738370 1093 (1) (0)]
  | 6,8 => [fivePathARawPacked 36893488147419103234 1336 (0) (-1)]
  | 7,4 => [fivePathARawPacked 2 1093 (1) (0)]
  | 7,5 => [fivePathARawPacked 2 1093 (1) (0), fivePathARawPacked 1125899906842626 1012 (-1) (0)]
  | 7,7 => [expRawOne 19 7, fivePathARawPacked 2 1093 (1) (0), fivePathARawPacked 1180591620717411303426 1093 (1) (0), fivePathARawPacked 35184372088834 1093 (1) (0)]
  | 7,8 => [fivePathARawPacked 1208925819614629174706178 1822 (0) (-1)]
  | 8,4 => [fivePathARawPacked 1 1093 (0) (1)]
  | 8,6 => [fivePathARawPacked 36893488147419103234 850 (0) (-1)]
  | 8,7 => [fivePathARawPacked 1208925819614629174706178 364 (0) (-1)]
  | 8,8 => [expRawOne 19 7, fivePathARawPacked 37778931862957161709570 1093 (1) (0), fivePathARawPacked 1152921504606846978 1093 (1) (0)]
  | _,_ => []

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Matrix
local instance (n m d:ℕ)(a:ExpRadixTerm):Decidable (expRadixGood n m d a) := by
  unfold expRadixGood expRadixFits
  infer_instance
def pathAFirstSlackOriginalRadix : Matrix (Fin 12) (Fin 12) ExpRadixPoly :=
  fun i j=>(pathAFirstSlackPureOriginal i j).map pureRadixToExp
theorem pathAFirstSlackOriginalRadix_good : expRadixMatrixGood 19 7 12 pathAFirstSlackOriginalRadix := by
  have H : ∀ i j:Fin 12,(pathAFirstSlackOriginalRadix i j).all (fun a=>decide (expRadixGood 19 7 1 a))=true := by
    decide +kernel
  intro i j a ha
  exact of_decide_eq_true (List.all_eq_true.mp (H i j) a ha)
lemma pathAFirstSlackRadixDigit_div_pow (a i:ℕ): expRadixDigit a i=a/32^i%32 := by
  induction i generalizing a with
  | zero=>simp [expRadixDigit]
  | succ i ih=>
    rw [expRadixDigit,ih,Nat.div_div_eq_div_mul,pow_succ]
    rw [Nat.mul_comm 32]
lemma pathAFirstSlackRadixTerm_raw (p q r:ℕ)(a b:ℤ)
    (h:∀ i:Fin 7,(expRadixDecode 7 r i:ℤ)-1=((q/3^i.val%3:ℕ):ℤ)-1):
    expRadixRaw 19 7 1 ⟨p,r,⟨a,b⟩⟩=fivePathARawPacked p q a b := by
  unfold expRadixRaw fivePathARawPacked fivePathAUnpack
  congr 1
  apply ExpTerm.ext
  · intro i
    exact pathAFirstSlackRadixDigit_div_pow p i.val
  · exact h
lemma pathAFirstSlackRawOne : expRawOne 19 7=fivePathARawPacked 0 1093 1 0 := by
  unfold expRawOne expKeyZero fivePathARawPacked fivePathAUnpack
  congr 1
  apply ExpTerm.ext
  · intro i; simp
  · intro i; fin_cases i <;> rfl
lemma pathAFirstSlackOriginalRadixTerm00_raw : expRadixRaw 19 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩=fivePathARawPacked 0 1093 (1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm01_raw : expRadixRaw 19 7 1 ⟨1,1108345889,⟨(0),(1)⟩⟩=fivePathARawPacked 1 1066 (0) (1) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm02_raw : expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩=fivePathARawPacked 1 1093 (0) (1) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm03_raw : expRadixRaw 19 7 1 ⟨1,1108411425,⟨(0),(1)⟩⟩=fivePathARawPacked 1 1120 (0) (1) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm04_raw : expRadixRaw 19 7 1 ⟨34,1108378657,⟨(1),(0)⟩⟩=fivePathARawPacked 34 1093 (1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm05_raw : expRadixRaw 19 7 1 ⟨1026,1108378657,⟨(1),(0)⟩⟩=fivePathARawPacked 1026 1093 (1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm06_raw : expRadixRaw 19 7 1 ⟨32770,1108378656,⟨(-1),(0)⟩⟩=fivePathARawPacked 32770 1092 (-1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm07_raw : expRadixRaw 19 7 1 ⟨32770,1108378658,⟨(-1),(0)⟩⟩=fivePathARawPacked 32770 1094 (-1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm08_raw : expRadixRaw 19 7 1 ⟨1048578,1108378657,⟨(1),(0)⟩⟩=fivePathARawPacked 1048578 1093 (1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm09_raw : expRadixRaw 19 7 1 ⟨33554434,1108378657,⟨(1),(0)⟩⟩=fivePathARawPacked 33554434 1093 (1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm10_raw : expRadixRaw 19 7 1 ⟨1073741826,1108378625,⟨(0),(-1)⟩⟩=fivePathARawPacked 1073741826 1090 (0) (-1) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm11_raw : expRadixRaw 19 7 1 ⟨1073741826,1108378689,⟨(0),(-1)⟩⟩=fivePathARawPacked 1073741826 1096 (0) (-1) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm12_raw : expRadixRaw 19 7 1 ⟨34359738370,1108377633,⟨(1),(0)⟩⟩=fivePathARawPacked 34359738370 1084 (1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm13_raw : expRadixRaw 19 7 1 ⟨34359738370,1108378657,⟨(1),(0)⟩⟩=fivePathARawPacked 34359738370 1093 (1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm14_raw : expRadixRaw 19 7 1 ⟨34359738370,1108379681,⟨(1),(0)⟩⟩=fivePathARawPacked 34359738370 1102 (1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm15_raw : expRadixRaw 19 7 1 ⟨1099511627778,1108378657,⟨(1),(0)⟩⟩=fivePathARawPacked 1099511627778 1093 (1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm16_raw : expRadixRaw 19 7 1 ⟨35184372088834,1108378657,⟨(1),(0)⟩⟩=fivePathARawPacked 35184372088834 1093 (1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm17_raw : expRadixRaw 19 7 1 ⟨1125899906842626,1107330081,⟨(-1),(0)⟩⟩=fivePathARawPacked 1125899906842626 1012 (-1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm18_raw : expRadixRaw 19 7 1 ⟨1125899906842626,1109427233,⟨(-1),(0)⟩⟩=fivePathARawPacked 1125899906842626 1174 (-1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm19_raw : expRadixRaw 19 7 1 ⟨36028797018963970,1108378657,⟨(1),(0)⟩⟩=fivePathARawPacked 36028797018963970 1093 (1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm20_raw : expRadixRaw 19 7 1 ⟨1152921504606846978,1108378657,⟨(1),(0)⟩⟩=fivePathARawPacked 1152921504606846978 1093 (1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm21_raw : expRadixRaw 19 7 1 ⟨36893488147419103234,1074824225,⟨(0),(-1)⟩⟩=fivePathARawPacked 36893488147419103234 850 (0) (-1) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm22_raw : expRadixRaw 19 7 1 ⟨36893488147419103234,1141933089,⟨(0),(-1)⟩⟩=fivePathARawPacked 36893488147419103234 1336 (0) (-1) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm23_raw : expRadixRaw 19 7 1 ⟨1180591620717411303426,1108378657,⟨(1),(0)⟩⟩=fivePathARawPacked 1180591620717411303426 1093 (1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm24_raw : expRadixRaw 19 7 1 ⟨37778931862957161709570,1108378657,⟨(1),(0)⟩⟩=fivePathARawPacked 37778931862957161709570 1093 (1) (0) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm25_raw : expRadixRaw 19 7 1 ⟨1208925819614629174706178,34636833,⟨(0),(-1)⟩⟩=fivePathARawPacked 1208925819614629174706178 364 (0) (-1) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
lemma pathAFirstSlackOriginalRadixTerm26_raw : expRadixRaw 19 7 1 ⟨1208925819614629174706178,2182120481,⟨(0),(-1)⟩⟩=fivePathARawPacked 1208925819614629174706178 1822 (0) (-1) :=
  pathAFirstSlackRadixTerm_raw _ _ _ _ _ (by decide +kernel)
theorem pathAFirstSlackOriginalRadix_erase (i j:Fin 12) :
    (pathAFirstSlackOriginalRadix i j).map (expRadixRaw 19 7 1)=fivePathAOriginalRaw i j := by
  fin_cases i
  · fin_cases j
    · change [expRadixRaw 19 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 19 7]
      simp only [pathAFirstSlackOriginalRadixTerm00_raw,pathAFirstSlackRawOne]
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · rfl
  · fin_cases j
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · change [expRadixRaw 19 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 19 7]
      simp only [pathAFirstSlackOriginalRadixTerm00_raw,pathAFirstSlackRawOne]
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · fin_cases j
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 19 7]
      simp only [pathAFirstSlackOriginalRadixTerm00_raw,pathAFirstSlackRawOne]
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
  · fin_cases j
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · change [expRadixRaw 19 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 19 7]
      simp only [pathAFirstSlackOriginalRadixTerm00_raw,pathAFirstSlackRawOne]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · rfl
    · rfl
  · fin_cases j
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · rfl
    · change [expRadixRaw 19 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 19 7]
      simp only [pathAFirstSlackOriginalRadixTerm00_raw,pathAFirstSlackRawOne]
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · rfl
  · fin_cases j
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 19 7 1 ⟨34,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 19 7 1 ⟨1048578,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 19 7, fivePathARawPacked 34 1093 (1) (0), fivePathARawPacked 1048578 1093 (1) (0)]
      simp only [pathAFirstSlackOriginalRadixTerm00_raw,pathAFirstSlackOriginalRadixTerm04_raw,pathAFirstSlackOriginalRadixTerm08_raw,pathAFirstSlackRawOne]
    · change [expRadixRaw 19 7 1 ⟨32770,1108378658,⟨(-1),(0)⟩⟩] = [fivePathARawPacked 32770 1094 (-1) (0)]
      simp only [pathAFirstSlackOriginalRadixTerm07_raw]
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1073741826,1108378689,⟨(0),(-1)⟩⟩] = [fivePathARawPacked 1073741826 1096 (0) (-1)]
      simp only [pathAFirstSlackOriginalRadixTerm11_raw]
    · rfl
    · rfl
    · rfl
  · fin_cases j
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨32770,1108378656,⟨(-1),(0)⟩⟩] = [fivePathARawPacked 32770 1092 (-1) (0)]
      simp only [pathAFirstSlackOriginalRadixTerm06_raw]
    · change [expRadixRaw 19 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 19 7 1 ⟨1026,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 19 7 1 ⟨34359738370,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 19 7, fivePathARawPacked 1026 1093 (1) (0), fivePathARawPacked 34359738370 1093 (1) (0)]
      simp only [pathAFirstSlackOriginalRadixTerm00_raw,pathAFirstSlackOriginalRadixTerm05_raw,pathAFirstSlackOriginalRadixTerm13_raw,pathAFirstSlackRawOne]
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨34359738370,1108379681,⟨(1),(0)⟩⟩] = [fivePathARawPacked 34359738370 1102 (1) (0)]
      simp only [pathAFirstSlackOriginalRadixTerm14_raw]
    · rfl
    · rfl
  · fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 19 7 1 ⟨1099511627778,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 19 7, fivePathARawPacked 1099511627778 1093 (1) (0)]
      simp only [pathAFirstSlackOriginalRadixTerm00_raw,pathAFirstSlackOriginalRadixTerm15_raw,pathAFirstSlackRawOne]
    · change [expRadixRaw 19 7 1 ⟨1,1108411425,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1120 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm03_raw]
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1125899906842626,1109427233,⟨(-1),(0)⟩⟩] = [fivePathARawPacked 1125899906842626 1174 (-1) (0)]
      simp only [pathAFirstSlackOriginalRadixTerm18_raw]
    · rfl
  · fin_cases j
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1073741826,1108378625,⟨(0),(-1)⟩⟩] = [fivePathARawPacked 1073741826 1090 (0) (-1)]
      simp only [pathAFirstSlackOriginalRadixTerm10_raw]
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1,1108345889,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1066 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm01_raw]
    · change [expRadixRaw 19 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 19 7 1 ⟨33554434,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 19 7, fivePathARawPacked 33554434 1093 (1) (0)]
      simp only [pathAFirstSlackOriginalRadixTerm00_raw,pathAFirstSlackOriginalRadixTerm09_raw,pathAFirstSlackRawOne]
    · rfl
    · rfl
    · rfl
  · fin_cases j
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨34359738370,1108377633,⟨(1),(0)⟩⟩] = [fivePathARawPacked 34359738370 1084 (1) (0)]
      simp only [pathAFirstSlackOriginalRadixTerm12_raw]
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 19 7 1 ⟨34359738370,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 19 7 1 ⟨36028797018963970,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 19 7, fivePathARawPacked 34359738370 1093 (1) (0), fivePathARawPacked 36028797018963970 1093 (1) (0)]
      simp only [pathAFirstSlackOriginalRadixTerm00_raw,pathAFirstSlackOriginalRadixTerm13_raw,pathAFirstSlackOriginalRadixTerm19_raw,pathAFirstSlackRawOne]
    · rfl
    · change [expRadixRaw 19 7 1 ⟨36893488147419103234,1141933089,⟨(0),(-1)⟩⟩] = [fivePathARawPacked 36893488147419103234 1336 (0) (-1)]
      simp only [pathAFirstSlackOriginalRadixTerm22_raw]
  · fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1125899906842626,1107330081,⟨(-1),(0)⟩⟩] = [fivePathARawPacked 1125899906842626 1012 (-1) (0)]
      simp only [pathAFirstSlackOriginalRadixTerm17_raw]
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 19 7 1 ⟨35184372088834,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 19 7 1 ⟨1180591620717411303426,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 19 7, fivePathARawPacked 35184372088834 1093 (1) (0), fivePathARawPacked 1180591620717411303426 1093 (1) (0)]
      simp only [pathAFirstSlackOriginalRadixTerm00_raw,pathAFirstSlackOriginalRadixTerm16_raw,pathAFirstSlackOriginalRadixTerm23_raw,pathAFirstSlackRawOne]
    · change [expRadixRaw 19 7 1 ⟨1208925819614629174706178,2182120481,⟨(0),(-1)⟩⟩] = [fivePathARawPacked 1208925819614629174706178 1822 (0) (-1)]
      simp only [pathAFirstSlackOriginalRadixTerm26_raw]
  · fin_cases j
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨1,1108378657,⟨(0),(1)⟩⟩] = [fivePathARawPacked 1 1093 (0) (1)]
      simp only [pathAFirstSlackOriginalRadixTerm02_raw]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change [expRadixRaw 19 7 1 ⟨36893488147419103234,1074824225,⟨(0),(-1)⟩⟩] = [fivePathARawPacked 36893488147419103234 850 (0) (-1)]
      simp only [pathAFirstSlackOriginalRadixTerm21_raw]
    · change [expRadixRaw 19 7 1 ⟨1208925819614629174706178,34636833,⟨(0),(-1)⟩⟩] = [fivePathARawPacked 1208925819614629174706178 364 (0) (-1)]
      simp only [pathAFirstSlackOriginalRadixTerm25_raw]
    · change [expRadixRaw 19 7 1 ⟨0,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 19 7 1 ⟨1152921504606846978,1108378657,⟨(1),(0)⟩⟩, expRadixRaw 19 7 1 ⟨37778931862957161709570,1108378657,⟨(1),(0)⟩⟩] = [expRawOne 19 7, fivePathARawPacked 1152921504606846978 1093 (1) (0), fivePathARawPacked 37778931862957161709570 1093 (1) (0)]
      simp only [pathAFirstSlackOriginalRadixTerm00_raw,pathAFirstSlackOriginalRadixTerm20_raw,pathAFirstSlackOriginalRadixTerm24_raw,pathAFirstSlackRawOne]
theorem pathAFirstSlackOriginalRadix_eval (v:Fin 19→ℝ)(φ:Fin 7→ℝ):
    expRadixMatrixEval v φ pathAFirstSlackOriginalRadix=expRawMatrixEval v φ fivePathAOriginalRaw := by
  ext i j
  change expRadixSum 1 v φ (pathAFirstSlackOriginalRadix i j)=expRawSum v φ (fivePathAOriginalRaw i j)
  rw [expRadixSum_erase,pathAFirstSlackOriginalRadix_erase]
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Matrix
def pathASecondSlackCofactorMatrix : Matrix (Fin 10) (Fin 10) ExpRadixPoly :=
  pathAFirstSlackOriginalRadix.submatrix ![0,1,2,3,4,5,6,8,9,11] ![0,1,2,3,4,5,6,8,9,11]
def pathASecondSlackCofactorPoly : ExpRadixPoly :=
  pathASecondSlackPureMemoNode43.value.map pureRadixToExp
lemma pathASecondSlackPureExpInverse (p:PureRadixTerm) : expRadixToPure (pureRadixToExp p)=p := by
  cases p
  rfl
theorem pathASecondSlackCofactorRadix_exact :
    expRadixSparseDet 10 pathASecondSlackCofactorMatrix=pathASecondSlackCofactorPoly := by
  apply expRadixToPure_list_injective
  rw [expRadixSparseDet_map]
  have H : expRadixMatrixToPure pathASecondSlackCofactorMatrix=pureMemoMinor pathAFirstSlackPureOriginal 10 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11] [0, 1, 2, 3, 4, 5, 6, 8, 9, 11] := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [H,pathASecondSlackPureMemo_root]
  simp [pathASecondSlackCofactorPoly,List.map_map,Function.comp_def,pathASecondSlackPureExpInverse]
theorem pathASecondSlackCofactorRadix_eval (v:Fin 19→ℝ)(φ:Fin 7→ℝ):
    expRadixSum 10 v φ pathASecondSlackCofactorPoly=(expRadixMatrixEval v φ pathASecondSlackCofactorMatrix).det := by
  rw [←pathASecondSlackCofactorRadix_exact]
  exact (expRadixSparseDet_correct v φ 10 _ (fun i j=>pathAFirstSlackOriginalRadix_good (![0,1,2,3,4,5,6,8,9,11] i) (![0,1,2,3,4,5,6,8,9,11] j)) (by decide)).2
theorem pathASecondSlackCofactorRaw_eval (v:Fin 19→ℝ)(φ:Fin 7→ℝ):
    expRadixSum 10 v φ pathASecondSlackCofactorPoly=((expRawMatrixEval v φ fivePathAOriginalRaw).submatrix ![0,1,2,3,4,5,6,8,9,11] ![0,1,2,3,4,5,6,8,9,11]).det := by
  rw [pathASecondSlackCofactorRadix_eval]
  have E : expRadixMatrixEval v φ pathASecondSlackCofactorMatrix=
      (expRadixMatrixEval v φ pathAFirstSlackOriginalRadix).submatrix ![0,1,2,3,4,5,6,8,9,11] ![0,1,2,3,4,5,6,8,9,11] := rfl
  rw [E,pathAFirstSlackOriginalRadix_eval]
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidFourAdjacent

/-- Kernel-transparent exact sort for the real finite rational budget;
the optimized library well-founded sort is not kernel-computable. -/
def expCostsTransparentCompact (a : ExpCosts) : ExpCosts :=
  expCostsCollapse (starSortFuel (fun p q=>decide (p.1≤q.1)) a.length a)

lemma expCostsTransparentCompact_sound (v : ℕ→ℝ) (a : ExpCosts) :
    expCostsValue v (expCostsTransparentCompact a)=expCostsValue v a := by
  rw [expCostsTransparentCompact,expCostsCollapse_sound]
  exact expCostsValue_perm v (starSortFuel_perm _ _ _)

theorem expCostsBudget_transparent (v : ℕ→ℝ) (pay spare capacity : ExpCosts)
    (hv : ∀ i,0≤v i) (hs : ∀ p∈spare,0≤p.2)
    (h : expCostsTransparentCompact (pay++spare)=capacity) :
    expCostsValue v pay≤expCostsValue v capacity := by
  have H := expCostsTransparentCompact_sound v (pay++spare)
  rw [h,expCostsValue_append] at H
  rw [H]
  exact le_add_of_nonneg_right (expCostsValue_nonneg v spare hv hs)
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pathASector18PosTable : List (ℕ×PathAPackedTerm) := [
  (399,(1237940076178868422318227465,1336,1)),
  (434,(1237940076178868422318227467,1336,4)),
  (444,(1237940076178868456677965835,1336,1)),
  (455,(1237940076178868422351781899,1336,1)),
  (466,(1237940076178868422319276043,1336,1)),
  (481,(1237940076178868422318228491,1336,1)),
  (497,(1237940076178868422318227499,1336,1)),
  (511,(1237940076178868422318227469,1336,2)),
  (523,(1237940076178868456677965837,1336,3)),
  (529,(1237940076178868424465711117,1336,1)),
  (538,(1237940076178868422351781901,1336,3)),
  (548,(1237940076178868456711520269,1336,1)),
  (554,(1237940076178868422319276045,1336,3)),
  (560,(1237940076178868456679014413,1336,1)),
  (566,(1237940076178868422352830477,1336,1)),
  (576,(1237940076178868422318228493,1336,3)),
  (586,(1237940076178868422351782925,1336,1)),
  (592,(1237940076178868422319277069,1336,1)),
  (602,(1237940076178868422318227501,1336,3)),
  (608,(1237940076178868456677965869,1336,1)),
  (614,(1237940076178868422351781933,1336,1)),
  (629,(1237940076178868456677965839,1336,1)),
  (634,(1237940076178868424465711119,1336,2)),
  (640,(1237940076178868458825449487,1336,1)),
  (651,(1237940076178868456711520271,1336,2)),
  (656,(1237940076178868422319276047,1336,1)),
  (662,(1237940076178868456679014415,1336,2)),
  (667,(1237940076178868422352830479,1336,2)),
  (673,(1237940076178868456712568847,1336,1)),
  (678,(1237940076178868422318228495,1336,1)),
  (684,(1237940076178868424465712143,1336,1)),
  (689,(1237940076178868422351782927,1336,2)),
  (695,(1237940076178868422319277071,1336,2)),
  (701,(1237940076178868422352831503,1336,1)),
  (706,(1237940076178868422318227503,1336,1)),
  (712,(1237940076178868456677965871,1336,2)),
  (717,(1237940076178868422351781935,1336,2)),
  (723,(1237940076178868456711520303,1336,1)),
  (728,(1237940076178868458825449489,1336,1)),
  (738,(1237940076178868456712568849,1336,1)),
  (743,(1237940076178868424465712145,1336,1)),
  (748,(1237940076178868422352831505,1336,1)),
  (753,(1237940076178868456711520305,1336,1)),
  (2298,(1237940039285380309258862602,1102,1)),
  (2334,(1237940039285380309258862604,1102,2)),
  (2337,(1237977818217243266420572172,1102,1)),
  (2341,(1237940040438301813865709580,1102,1)),
  (2360,(1237940039285380309292417036,1102,1)),
  (2375,(1237940039285380309259911180,1102,1)),
  (2396,(1237940039285380309258862636,1102,1)),
  (2417,(1237977818217243266420572174,1102,1)),
  (2419,(1237940040438301813865709582,1102,1)),
  (2427,(1237940039285380311406346254,1102,1)),
  (2441,(1237940039285380309292417038,1102,2)),
  (2443,(1237977818217243266454126606,1102,1)),
  (2446,(1237940040438301813899264014,1102,1)),
  (2459,(1237940039285380309259911182,1102,2)),
  (2462,(1237977818217243266421620750,1102,1)),
  (2466,(1237940040438301813866758158,1102,1)),
  (2479,(1237940039285380309293465614,1102,1)),
  (2494,(1237940039285380309258862638,1102,2)),
  (2497,(1237977818217243266420572206,1102,1)),
  (2501,(1237940040438301813865709614,1102,1)),
  (2514,(1237940039285380309292417070,1102,1)),
  (2528,(1237940039285380311406346256,1102,2)),
  (2530,(1237977818217243268568055824,1102,1)),
  (2533,(1237940040438301816013193232,1102,1)),
  (2545,(1237977818217243266454126608,1102,1)),
  (2546,(1237940040438301813899264016,1102,1)),
  (2551,(1237977818217243266421620752,1102,1)),
  (2553,(1237940040438301813866758160,1102,1)),
  (2560,(1237940039285380309293465616,1102,2)),
  (2562,(1237977818217243266455175184,1102,1)),
  (2565,(1237940040438301813900312592,1102,1)),
  (2578,(1237977818217243266420572208,1102,1)),
  (2580,(1237940040438301813865709616,1102,1)),
  (2587,(1237940039285380309292417072,1102,2)),
  (2589,(1237977818217243266454126640,1102,1)),
  (2592,(1237940040438301813899264048,1102,1)),
  (2604,(1237977818217243268568055826,1102,1)),
  (2605,(1237940040438301816013193234,1102,1)),
  (2609,(1237977818217243266455175186,1102,1)),
  (2610,(1237940040438301813900312594,1102,1)),
  (2614,(1237977818217243266454126642,1102,1)),
  (2615,(1237940040438301813899264050,1102,1)),
  (2662,(1237940076178868456677965837,1345,1)),
  (2686,(1237940076178868456711520271,1345,1)),
  (2692,(1237940076178868456679014415,1345,1)),
  (2702,(1237940076178868456677965871,1345,1)),
  (2711,(1237940076178868458825449489,1345,1)),
  (2716,(1237940076178868456712568849,1345,1)),
  (2721,(1237940076178868456711520305,1345,1)),
  (2839,(1237940076178868457751707664,844,1)),
  (2856,(1237940039285380310332604429,1087,1)),
  (2870,(1237940039285380310332604431,1087,2)),
  (2872,(1237977818217243267494313999,1087,1)),
  (2875,(1237940040438301814939451407,1087,1)),
  (2887,(1237977818217243267494314001,1087,1)),
  (2888,(1237940040438301814939451409,1087,1)),
  (3106,(1237940076178868423391969294,853,1)),
  (3119,(1237940076178868457751707664,853,1)),
  (3124,(1237940076178868423391970320,853,1)),
  (3166,(1237940039285380275972866057,1096,1)),
  (3203,(1237940039285380275972866059,1096,4)),
  (3206,(1237977818217243233134575627,1096,1)),
  (3212,(1237940040438301780579713035,1096,1)),
  (3215,(1237940039321409072991830027,1096,1)),
  (3242,(1237940039285380310332604427,1096,2)),
  (3264,(1237940039285380275972867083,1096,1)),
  (3291,(1237940039285380275972866061,1096,2)),
  (3293,(1237977818217243233134575629,1096,3)),
  (3297,(1237940113072356570811072525,1096,1)),
  (3299,(1237940040438301780579713037,1096,3)),
  (3301,(1237940039321409072991830029,1096,3)),
  (3304,(1237977818253272030153539597,1096,1)),
  (3308,(1237940040474330577598677005,1096,1)),
  (3334,(1237940039285380310332604429,1096,7)),
  (3337,(1237977818217243267494313997,1096,2)),
  (3343,(1237940040438301814939451405,1096,2)),
  (3346,(1237940039321409107351568397,1096,1)),
  (3373,(1237940039285380275972867085,1096,4)),
  (3376,(1237977818217243233134576653,1096,1)),
  (3382,(1237940040438301780579714061,1096,1)),
  (3385,(1237940039321409072991831053,1096,1)),
  (3412,(1237940039285380310332605453,1096,1)),
  (3426,(1237977818217243233134575631,1096,1)),
  (3427,(1237940113072356570811072527,1096,2)),
  (3429,(1237940040438301780579713039,1096,1)),
  (3431,(1237977818253272030153539599,1096,2)),
  (3433,(1237940040474330577598677007,1096,2)),
  (3448,(1237940039285380310332604431,1096,2)),
  (3450,(1237977818217243267494313999,1096,5)),
  (3454,(1237940113072356605170810895,1096,1)),
  (3456,(1237940040438301814939451407,1096,5)),
  (3458,(1237940039321409107351568399,1096,3)),
  (3461,(1237977818253272064513277967,1096,1)),
  (3465,(1237940040474330611958415375,1096,1)),
  (3490,(1237940039285380275972867087,1096,2)),
  (3492,(1237977818217243233134576655,1096,3)),
  (3496,(1237940113072356570811073551,1096,1)),
  (3498,(1237940040438301780579714063,1096,3)),
  (3500,(1237940039321409072991831055,1096,3)),
  (3503,(1237977818253272030153540623,1096,1)),
  (3507,(1237940040474330577598678031,1096,1)),
  (3532,(1237940039285380310332605455,1096,3)),
  (3535,(1237977818217243267494315023,1096,1)),
  (3539,(1237940040438301814939452431,1096,1)),
  (3551,(1237977818217243267494314001,1096,1)),
  (3552,(1237940113072356605170810897,1096,2)),
  (3554,(1237940040438301814939451409,1096,1)),
  (3556,(1237977818253272064513277969,1096,2)),
  (3558,(1237940040474330611958415377,1096,2)),
  (3573,(1237977818217243233134576657,1096,1)),
  (3574,(1237940113072356570811073553,1096,2)),
  (3576,(1237940040438301780579714065,1096,1)),
  (3578,(1237977818253272030153540625,1096,2)),
  (3580,(1237940040474330577598678033,1096,2)),
  (3596,(1237977818217243267494315025,1096,2)),
  (3598,(1237940040438301814939452433,1096,2)),
  (3640,(1237940076178868423391969294,1339,1)),
  (3653,(1237940076178868457751707664,1339,1)),
  (3658,(1237940076178868423391970320,1339,1)),
  (3766,(1237940076178868423392002064,848,1)),
  (3791,(1237940039285380275972898827,1091,1)),
  (3819,(1237940039285380275972898829,1091,4)),
  (3822,(1237977818217243233134608397,1091,1)),
  (3828,(1237940040438301780579745805,1091,1)),
  (3831,(1237940039321409072991862797,1091,1)),
  (3858,(1237940039285380310332637197,1091,1)),
  (3872,(1237940039285380275972898831,1091,2)),
  (3874,(1237977818217243233134608399,1091,3)),
  (3878,(1237940113072356570811105295,1091,1)),
  (3880,(1237940040438301780579745807,1091,3)),
  (3882,(1237940039321409072991862799,1091,3)),
  (3885,(1237977818253272030153572367,1091,1)),
  (3889,(1237940040474330577598709775,1091,1)),
  (3914,(1237940039285380310332637199,1091,3)),
  (3917,(1237977818217243267494346767,1091,1)),
  (3921,(1237940040438301814939484175,1091,1)),
  (3933,(1237977818217243233134608401,1091,1)),
  (3934,(1237940113072356570811105297,1091,2)),
  (3936,(1237940040438301780579745809,1091,1)),
  (3938,(1237977818253272030153572369,1091,2)),
  (3940,(1237940040474330577598709777,1091,2)),
  (3956,(1237977818217243267494346769,1091,2)),
  (3958,(1237940040438301814939484177,1091,2)),
  (3982,(1237940076178868423392002064,1334,1)),
  (4233,(1237940076178868422318260237,851,1)),
  (4242,(1237940076178868422318260239,851,1)),
  (4247,(1237940076178868422351814671,851,1)),
  (4297,(1237940039285380274899157000,1094,1)),
  (4333,(1237940039285380274899157002,1094,6)),
  (4336,(1237977818217243232060866570,1094,1)),
  (4342,(1237940040438301779506003978,1094,1)),
  (4345,(1237940039321409071918120970,1094,1)),
  (4372,(1237940039285380309258895370,1094,1)),
  (4387,(1237940039285380274932711434,1094,1)),
  (4415,(1237940039285380274899157004,1094,8)),
  (4418,(1237977818217243232060866572,1094,5)),
  (4422,(1237940113072356569737363468,1094,1)),
  (4425,(1237940040438301779506003980,1094,5)),
  (4428,(1237940039321409071918120972,1094,5)),
  (4431,(1237977818253272029079830540,1094,1)),
  (4435,(1237940040474330576524967948,1094,1)),
  (4461,(1237940039285380309258895372,1094,5)),
  (4464,(1237977818217243266420604940,1094,1)),
  (4468,(1237940040438301813865742348,1094,1)),
  (4481,(1237940039285380274932711436,1094,5)),
  (4484,(1237977818217243232094421004,1094,1)),
  (4490,(1237940040438301779539558412,1094,1)),
  (4493,(1237940039321409071951675404,1094,1)),
  (4520,(1237940039285380309292449804,1094,1)),
  (4534,(1237940039285380274899157006,1094,2)),
  (4536,(1237977818217243232060866574,1094,5)),
  (4540,(1237940113072356569737363470,1094,4)),
  (4542,(1237940040438301779506003982,1094,5)),
  (4545,(1237940039321409071918120974,1094,5)),
  (4548,(1237977818253272029079830542,1094,4)),
  (4552,(1237940040474330576524967950,1094,4)),
  (4578,(1237940039285380309258895374,1094,5)),
  (4581,(1237977818217243266420604942,1094,4)),
  (4585,(1237940040438301813865742350,1094,4)),
  (4597,(1237940039285380274932711438,1094,4)),
  (4599,(1237977818217243232094421006,1094,4)),
  (4603,(1237940113072356569770917902,1094,1)),
  (4605,(1237940040438301779539558414,1094,4)),
  (4608,(1237940039321409071951675406,1094,4)),
  (4611,(1237977818253272029113384974,1094,1)),
  (4615,(1237940040474330576558522382,1094,1)),
  (4641,(1237940039285380309292449806,1094,4)),
  (4644,(1237977818217243266454159374,1094,1)),
  (4648,(1237940040438301813899296782,1094,1)),
  (4660,(1237977818217243232060866576,1094,1)),
  (4661,(1237940113072356569737363472,1094,3)),
  (4663,(1237940040438301779506003984,1094,1)),
  (4665,(1237977818253272029079830544,1094,3)),
  (4667,(1237940040474330576524967952,1094,3)),
  (4683,(1237977818217243266420604944,1094,3)),
  (4685,(1237940040438301813865742352,1094,3)),
  (4694,(1237977818217243232094421008,1094,2)),
  (4695,(1237940113072356569770917904,1094,3)),
  (4697,(1237940040438301779539558416,1094,2)),
  (4698,(1237940039321409071951675408,1094,2)),
  (4700,(1237977818253272029113384976,1094,3)),
  (4703,(1237940040474330576558522384,1094,3)),
  (4721,(1237940039285380309292449808,1094,2)),
  (4723,(1237977818217243266454159376,1094,3)),
  (4726,(1237940040438301813899296784,1094,3)),
  (4738,(1237940113072356569770917906,1094,1)),
  (4739,(1237977818253272029113384978,1094,1)),
  (4740,(1237940040474330576558522386,1094,1)),
  (4745,(1237977818217243266454159378,1094,1)),
  (4746,(1237940040438301813899296786,1094,1)),
  (4791,(1237940076178868422318260237,1337,1)),
  (4800,(1237940076178868422318260239,1337,1)),
  (4805,(1237940076178868422351814671,1337,1)),
  (4966,(1237940039285380309258895372,1103,1)),
  (4987,(1237940039285380309258895374,1103,2)),
  (4990,(1237977818217243266420604942,1103,1)),
  (4994,(1237940040438301813865742350,1103,1)),
  (5007,(1237940039285380309292449806,1103,1)),
  (5022,(1237977818217243266420604944,1103,1)),
  (5024,(1237940040438301813865742352,1103,1)),
  (5031,(1237940039285380309292449808,1103,2)),
  (5033,(1237977818217243266454159376,1103,1)),
  (5036,(1237940040438301813899296784,1103,1)),
  (5048,(1237977818217243266454159378,1103,1)),
  (5049,(1237940040438301813899296786,1103,1)),
  (5070,(1237940076178868456677998607,1346,1)),
  (5079,(1237940076178868456711553041,1346,1))
]
def pathASector18PosPacked (i:ℕ):PathAPackedTerm := ((pathASector18PosTable.find? fun p=>p.1==i).map Prod.snd).getD (0,0,0)
def pathASector18PosTerm (i:ℕ):ExpTerm 19 7 := pathAUnpack (pathASector18PosPacked i)
def pathASector18PosCapacity : ExpCosts := [(399,1), (434,4), (444,1), (455,1), (466,1), (481,1), (497,1), (511,2), (523,3), (529,1), (538,3), (548,1), (554,3), (560,1), (566,1), (576,3), (586,1), (592,1), (602,3), (608,1), (614,1), (629,1), (634,2), (640,1), (651,2), (656,1), (662,2), (667,2), (673,1), (678,1), (684,1), (689,2), (695,2), (701,1), (706,1), (712,2), (717,2), (723,1), (728,1), (738,1), (743,1), (748,1), (753,1), (2298,1), (2334,2), (2337,1), (2341,1), (2360,1), (2375,1), (2396,1), (2417,1), (2419,1), (2427,1), (2441,2), (2443,1), (2446,1), (2459,2), (2462,1), (2466,1), (2479,1), (2494,2), (2497,1), (2501,1), (2514,1), (2528,2), (2530,1), (2533,1), (2545,1), (2546,1), (2551,1), (2553,1), (2560,2), (2562,1), (2565,1), (2578,1), (2580,1), (2587,2), (2589,1), (2592,1), (2604,1), (2605,1), (2609,1), (2610,1), (2614,1), (2615,1), (2662,1), (2686,1), (2692,1), (2702,1), (2711,1), (2716,1), (2721,1), (2839,1), (2856,1), (2870,2), (2872,1), (2875,1), (2887,1), (2888,1), (3106,1), (3119,1), (3124,1), (3166,1), (3203,4), (3206,1), (3212,1), (3215,1), (3242,2), (3264,1), (3291,2), (3293,3), (3297,1), (3299,3), (3301,3), (3304,1), (3308,1), (3334,7), (3337,2), (3343,2), (3346,1), (3373,4), (3376,1), (3382,1), (3385,1), (3412,1), (3426,1), (3427,2), (3429,1), (3431,2), (3433,2), (3448,2), (3450,5), (3454,1), (3456,5), (3458,3), (3461,1), (3465,1), (3490,2), (3492,3), (3496,1), (3498,3), (3500,3), (3503,1), (3507,1), (3532,3), (3535,1), (3539,1), (3551,1), (3552,2), (3554,1), (3556,2), (3558,2), (3573,1), (3574,2), (3576,1), (3578,2), (3580,2), (3596,2), (3598,2), (3640,1), (3653,1), (3658,1), (3766,1), (3791,1), (3819,4), (3822,1), (3828,1), (3831,1), (3858,1), (3872,2), (3874,3), (3878,1), (3880,3), (3882,3), (3885,1), (3889,1), (3914,3), (3917,1), (3921,1), (3933,1), (3934,2), (3936,1), (3938,2), (3940,2), (3956,2), (3958,2), (3982,1), (4233,1), (4242,1), (4247,1), (4297,1), (4333,6), (4336,1), (4342,1), (4345,1), (4372,1), (4387,1), (4415,8), (4418,5), (4422,1), (4425,5), (4428,5), (4431,1), (4435,1), (4461,5), (4464,1), (4468,1), (4481,5), (4484,1), (4490,1), (4493,1), (4520,1), (4534,2), (4536,5), (4540,4), (4542,5), (4545,5), (4548,4), (4552,4), (4578,5), (4581,4), (4585,4), (4597,4), (4599,4), (4603,1), (4605,4), (4608,4), (4611,1), (4615,1), (4641,4), (4644,1), (4648,1), (4660,1), (4661,3), (4663,1), (4665,3), (4667,3), (4683,3), (4685,3), (4694,2), (4695,3), (4697,2), (4698,2), (4700,3), (4703,3), (4721,2), (4723,3), (4726,3), (4738,1), (4739,1), (4740,1), (4745,1), (4746,1), (4791,1), (4800,1), (4805,1), (4966,1), (4987,2), (4990,1), (4994,1), (5007,1), (5022,1), (5024,1), (5031,2), (5033,1), (5036,1), (5048,1), (5049,1), (5070,1), (5079,1)]
def pathASector18NegTable : List (ℕ×PathAPackedTerm) := [
  (116,(1237940039285380310332637197,1100,1)),
  (130,(1237940039285380310332637199,1100,2)),
  (132,(1237977818217243267494346767,1100,1)),
  (135,(1237940040438301814939484175,1100,1)),
  (147,(1237977818217243267494346769,1100,1)),
  (148,(1237940040438301814939484177,1100,1)),
  (161,(1237940076178868457751740432,1343,1))
]
def pathASector18NegPacked (i:ℕ):PathAPackedTerm := ((pathASector18NegTable.find? fun p=>p.1==i).map Prod.snd).getD (0,0,0)
def pathASector18NegTerm (i:ℕ):ExpTerm 19 7 := pathAUnpack (pathASector18NegPacked i)
def pathASector18NegCapacity : ExpCosts := [(116,1), (130,2), (132,1), (135,1), (147,1), (148,1), (161,1)]
def pathASector18Debt116 : ExpDebt := ⟨116,[.two 1 (1) (1) (.amgm 2334 2441 (1/4) (1/2)) (.direct 3819 1)]⟩
def pathASector18Debt130 : ExpDebt := ⟨130,[.two 2 (-1) (1) (.direct 2870 (1/2)) (.amgm 4578 4721 1 2)]⟩
def pathASector18Debt132 : ExpDebt := ⟨132,[.two 1 (-1) (1) (.direct 3450 (1/2)) (.amgm 4987 5031 1 1)]⟩
def pathASector18Debt135 : ExpDebt := ⟨135,[.two 1 (-1) (1) (.direct 3456 (1/2)) (.amgm 4987 5031 1 1)]⟩
def pathASector18Debt147 : ExpDebt := ⟨147,[.two 1 (-1) (1) (.direct 2887 (1/2)) (.amgm 4683 4745 1 2)]⟩
def pathASector18Debt148 : ExpDebt := ⟨148,[.two 1 (-1) (1) (.direct 2888 (1/2)) (.amgm 4685 4746 1 2)]⟩
def pathASector18Debt161 : ExpDebt := ⟨161,[.two 1 (-1) (1) (.direct 2839 (1/2)) (.amgm 4685 4721 1 1)]⟩
def pathASector18DebtBook : List ExpDebt := [pathASector18Debt116, pathASector18Debt130, pathASector18Debt132, pathASector18Debt135, pathASector18Debt147, pathASector18Debt148, pathASector18Debt161]
def pathASector18Pay : ExpCosts := [(2334,(1/2)), (2441,(1/2)), (2839,1), (2870,2), (2887,1), (2888,1), (3450,1), (3456,1), (3819,2), (4578,4), (4683,2), (4685,3), (4721,2), (4745,(1/2)), (4746,(1/2)), (4987,2), (5031,2)]
def pathASector18Spare : ExpCosts := [(399,1), (434,4), (444,1), (455,1), (466,1), (481,1), (497,1), (511,2), (523,3), (529,1), (538,3), (548,1), (554,3), (560,1), (566,1), (576,3), (586,1), (592,1), (602,3), (608,1), (614,1), (629,1), (634,2), (640,1), (651,2), (656,1), (662,2), (667,2), (673,1), (678,1), (684,1), (689,2), (695,2), (701,1), (706,1), (712,2), (717,2), (723,1), (728,1), (738,1), (743,1), (748,1), (753,1), (2298,1), (2334,(3/2)), (2337,1), (2341,1), (2360,1), (2375,1), (2396,1), (2417,1), (2419,1), (2427,1), (2441,(3/2)), (2443,1), (2446,1), (2459,2), (2462,1), (2466,1), (2479,1), (2494,2), (2497,1), (2501,1), (2514,1), (2528,2), (2530,1), (2533,1), (2545,1), (2546,1), (2551,1), (2553,1), (2560,2), (2562,1), (2565,1), (2578,1), (2580,1), (2587,2), (2589,1), (2592,1), (2604,1), (2605,1), (2609,1), (2610,1), (2614,1), (2615,1), (2662,1), (2686,1), (2692,1), (2702,1), (2711,1), (2716,1), (2721,1), (2856,1), (2872,1), (2875,1), (3106,1), (3119,1), (3124,1), (3166,1), (3203,4), (3206,1), (3212,1), (3215,1), (3242,2), (3264,1), (3291,2), (3293,3), (3297,1), (3299,3), (3301,3), (3304,1), (3308,1), (3334,7), (3337,2), (3343,2), (3346,1), (3373,4), (3376,1), (3382,1), (3385,1), (3412,1), (3426,1), (3427,2), (3429,1), (3431,2), (3433,2), (3448,2), (3450,4), (3454,1), (3456,4), (3458,3), (3461,1), (3465,1), (3490,2), (3492,3), (3496,1), (3498,3), (3500,3), (3503,1), (3507,1), (3532,3), (3535,1), (3539,1), (3551,1), (3552,2), (3554,1), (3556,2), (3558,2), (3573,1), (3574,2), (3576,1), (3578,2), (3580,2), (3596,2), (3598,2), (3640,1), (3653,1), (3658,1), (3766,1), (3791,1), (3819,2), (3822,1), (3828,1), (3831,1), (3858,1), (3872,2), (3874,3), (3878,1), (3880,3), (3882,3), (3885,1), (3889,1), (3914,3), (3917,1), (3921,1), (3933,1), (3934,2), (3936,1), (3938,2), (3940,2), (3956,2), (3958,2), (3982,1), (4233,1), (4242,1), (4247,1), (4297,1), (4333,6), (4336,1), (4342,1), (4345,1), (4372,1), (4387,1), (4415,8), (4418,5), (4422,1), (4425,5), (4428,5), (4431,1), (4435,1), (4461,5), (4464,1), (4468,1), (4481,5), (4484,1), (4490,1), (4493,1), (4520,1), (4534,2), (4536,5), (4540,4), (4542,5), (4545,5), (4548,4), (4552,4), (4578,1), (4581,4), (4585,4), (4597,4), (4599,4), (4603,1), (4605,4), (4608,4), (4611,1), (4615,1), (4641,4), (4644,1), (4648,1), (4660,1), (4661,3), (4663,1), (4665,3), (4667,3), (4683,1), (4694,2), (4695,3), (4697,2), (4698,2), (4700,3), (4703,3), (4723,3), (4726,3), (4738,1), (4739,1), (4740,1), (4745,(1/2)), (4746,(1/2)), (4791,1), (4800,1), (4805,1), (4966,1), (4990,1), (4994,1), (5007,1), (5022,1), (5024,1), (5033,1), (5036,1), (5048,1), (5049,1), (5070,1), (5079,1)]
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathASector18Debt116_valid : ∀ a∈pathASector18Debt116.charges, expChargeValid pathASector18PosTerm pathALower pathACap pathAUnbounded (pathASector18NegTerm 116) a := by
  decide +kernel
theorem pathASector18Debt130_valid : ∀ a∈pathASector18Debt130.charges, expChargeValid pathASector18PosTerm pathALower pathACap pathAUnbounded (pathASector18NegTerm 130) a := by
  decide +kernel
theorem pathASector18Debt132_valid : ∀ a∈pathASector18Debt132.charges, expChargeValid pathASector18PosTerm pathALower pathACap pathAUnbounded (pathASector18NegTerm 132) a := by
  decide +kernel
theorem pathASector18Debt135_valid : ∀ a∈pathASector18Debt135.charges, expChargeValid pathASector18PosTerm pathALower pathACap pathAUnbounded (pathASector18NegTerm 135) a := by
  decide +kernel
theorem pathASector18Debt147_valid : ∀ a∈pathASector18Debt147.charges, expChargeValid pathASector18PosTerm pathALower pathACap pathAUnbounded (pathASector18NegTerm 147) a := by
  decide +kernel
theorem pathASector18Debt148_valid : ∀ a∈pathASector18Debt148.charges, expChargeValid pathASector18PosTerm pathALower pathACap pathAUnbounded (pathASector18NegTerm 148) a := by
  decide +kernel
theorem pathASector18Debt161_valid : ∀ a∈pathASector18Debt161.charges, expChargeValid pathASector18PosTerm pathALower pathACap pathAUnbounded (pathASector18NegTerm 161) a := by
  decide +kernel
theorem pathASector18DebtBook_valid : ∀ e∈pathASector18DebtBook,∀ a∈e.charges,
    expChargeValid pathASector18PosTerm pathALower pathACap pathAUnbounded (pathASector18NegTerm e.index) a := by
  intro e he
  simp only [pathASector18DebtBook,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pathASector18Debt116_valid
  · exact pathASector18Debt130_valid
  · exact pathASector18Debt132_valid
  · exact pathASector18Debt135_valid
  · exact pathASector18Debt147_valid
  · exact pathASector18Debt148_valid
  · exact pathASector18Debt161_valid
theorem pathASector18DebtBook_debt :
    pathASector18DebtBook.map (fun e=>(e.index,expDebtAmount e))=pathASector18NegCapacity := by
  decide +kernel
theorem pathASector18DebtBook_pay :
    expCostsTransparentCompact (pathASector18DebtBook.flatMap expDebtCosts)=pathASector18Pay := by
  decide +kernel
theorem pathASector18DebtBook_budget :
    expCostsTransparentCompact (pathASector18Pay++pathASector18Spare)=pathASector18PosCapacity := by
  decide +kernel
theorem pathASector18Spare_nonneg : ∀ p∈pathASector18Spare,0≤p.2 := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
/-- Only the selected actual nonzero-sector negative angular terms and their
selected donor capacities are required in the smaller cofactor proof. -/
theorem pathA_selected18_angular_budget (v : Fin 19→ℝ) (θ : Fin 7→ℝ)
    (hn : ∀ i,0≤v i)
    (hl : ∀ p∈pathALower,(v p.2)^2≤v p.1)
    (hc : ∀ i,i≠pathAUnbounded→v i≤(pathACap i:ℝ)) :
    expCostsValue (fun i=>expTermValue v θ (pathASector18NegTerm i)) pathASector18NegCapacity≤
      expCostsValue (fun i=>expTermValue v θ (pathASector18PosTerm i)) pathASector18PosCapacity := by
  have H := expDebtBook_sound (pathACone v hn hl hc) θ pathASector18PosTerm pathASector18NegTerm
    pathASector18DebtBook pathASector18DebtBook_valid
  change expCostsValue (fun i=>expTermValue v θ (pathASector18NegTerm i))
      (pathASector18DebtBook.map (fun e=>(e.index,expDebtAmount e)))≤
    expCostsValue (fun i=>expTermValue v θ (pathASector18PosTerm i))
      (pathASector18DebtBook.flatMap expDebtCosts) at H
  rw [pathASector18DebtBook_debt] at H
  have G := expCostsTransparentCompact_sound (fun i=>expTermValue v θ (pathASector18PosTerm i))
    (pathASector18DebtBook.flatMap expDebtCosts)
  rw [pathASector18DebtBook_pay] at G
  rw [← G] at H
  exact H.trans (expCostsBudget_transparent _ _ _ _
    (fun i=>expTermValue_nonneg v θ hn _) pathASector18Spare_nonneg pathASector18DebtBook_budget)
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior

/-- An in-range word is the exact numerical encoding of its decoded digits. -/
lemma expRadixFits_of_lt (n a : ℕ) (h : a<32^n) : expRadixFits n a := by
  induction n generalizing a with
  | zero =>
    simp [expRadixFits,expRadixEncode] at ⊢
    norm_num at h
    omega
  | succ n ih =>
    have H : a/32<32^n := by rw [pow_succ] at h;omega
    have I:=ih (a/32) H
    unfold expRadixFits at I ⊢
    change a%32+32*expRadixEncode n (expRadixDecode n (a/32))=a
    rw [I]
    omega

lemma expRadixDigit_lt (a i : ℕ) : expRadixDigit a i<32 := by
  induction i generalizing a with
  | zero=>exact Nat.mod_lt _ (by decide)
  | succ i ih=>exact ih (a/32)

lemma expRadixEncode_single (n : ℕ) (i : Fin n) (k : ℕ) :
    expRadixEncode n (expSingle i k)=k*32^i.val := by
  induction n with
  | zero=>exact Fin.elim0 i
  | succ n ih=>
    refine Fin.cases ?_ (fun j=>?_) i
    · change k+32*expRadixEncode n (fun j=>expSingle (0:Fin (n+1)) k j.succ)=k*32^0
      have E : (fun j : Fin n=>expSingle (0:Fin (n+1)) k j.succ)=(fun _=>0) := by
        funext j
        simp [expSingle]
      rw [E,expRadixEncode_zero]
      simp
    · change expSingle j.succ k 0+32*expRadixEncode n (fun v=>expSingle j.succ k v.succ)=k*32^(j.val+1)
      have E : (fun v : Fin n=>expSingle j.succ k v.succ)=expSingle j k := by
        funext v
        simp [expSingle]
      rw [E,ih]
      have nz : (0:Fin (n+1))≠j.succ := by
        intro h
        have hh:=congrArg Fin.val h
        change (0:ℕ)=j.val+1 at hh
        omega
      simp [expSingle,nz,pow_succ] <;> ring

/-- Radix subtraction of two distinct present exponents followed by
two bounded replacements. No vector encoding occurs in the numeric
algorithm. Outside the tested range the original monomial is kept. -/
def expRadixFastPSDStep (a b s p : ℕ) (r : ExpRadixTerm) : ExpRadixPoly :=
  if r.powerCode<32^18 ∧ 0<expRadixDigit r.powerCode a ∧ 0<expRadixDigit r.powerCode b ∧
      expRadixDigit r.powerCode s+2<32 ∧ expRadixDigit r.powerCode p+1<32 then
    let x := r.powerCode-32^a-32^b
    [⟨x+32^p,r.angleCode,r.coeff⟩,⟨x+2*32^s,r.angleCode,r.coeff⟩]
  else [r]

theorem expRadixFastPSDStep_eval {m : ℕ} (d : ℕ) (v : Fin 18→ℝ) (θ : Fin m→ℝ)
    (a b s p : Fin 18) (hab : a≠b) (hsa : s≠a) (hsb : s≠b)
    (hpa : p≠a) (hpb : p≠b)
    (h : v a*v b=v p+(v s)^2) (r : ExpRadixTerm) :
    expRadixSum d v θ (expRadixFastPSDStep a.val b.val s.val p.val r)=expRadixEval d v θ r := by
  let k := expRadixDecode 18 r.powerCode
  let base := expPSDBase k a b
  let u := fun i=>base i+expSingle p 1 i
  let w := fun i=>base i+expSingle s 2 i
  by_cases H : r.powerCode<32^18 ∧ 0<k a ∧ 0<k b ∧ k s+2<32 ∧ k p+1<32
  · have K:=expRadixFits_of_lt 18 _ H.1
    have X:=congrArg (expRadixEncode 18) (expPSDBase_eq k a b hab H.2.1 H.2.2.1)
    rw [expRadixEncode_add,expRadixEncode_add,expRadixEncode_single,expRadixEncode_single] at X
    change expRadixEncode 18 k=expRadixEncode 18 base+1*32^a.val+1*32^b.val at X
    have K' : expRadixEncode 18 k=r.powerCode := K
    rw [K'] at X
    have B : expRadixEncode 18 base=r.powerCode-32^a.val-32^b.val := by omega
    have U : expRadixEncode 18 u=expRadixEncode 18 base+32^p.val := by
      unfold u
      rw [expRadixEncode_add,expRadixEncode_single,one_mul]
    have W : expRadixEncode 18 w=expRadixEncode 18 base+2*32^s.val := by
      unfold w
      rw [expRadixEncode_add,expRadixEncode_single]
    have hu : ∀ i,u i<32 := by
      intro i
      have hk : k i<32 := expRadixDigit_lt _ _
      by_cases hp : i=p
      · subst i; simpa [u,base,expPSDBase,expSingle,hpa,hpb] using H.2.2.2.2
      · simp only [u,base,expPSDBase,expSingle,if_neg hp,add_zero]
        split <;> split <;> omega
    have hw : ∀ i,w i<32 := by
      intro i
      have hk : k i<32 := expRadixDigit_lt _ _
      by_cases hs : i=s
      · subst i; simpa [w,base,expPSDBase,expSingle,hsa,hsb] using H.2.2.2.1
      · simp only [w,base,expPSDBase,expSingle,if_neg hs,add_zero]
        split <;> split <;> omega
    have E : (expRadixFastPSDStep a.val b.val s.val p.val r).map (expRadixRaw 18 m d)=
        expPSDStep a b s p (expRadixRaw 18 m d r) := by
      unfold expRadixFastPSDStep
      have HH : r.powerCode<32^18 ∧ 0<expRadixDigit r.powerCode a.val ∧
          0<expRadixDigit r.powerCode b.val ∧ expRadixDigit r.powerCode s.val+2<32 ∧
          expRadixDigit r.powerCode p.val+1<32 := H
      rw [if_pos HH]
      rw [←B]
      dsimp only
      rw [←U,←W]
      simp only [List.map_cons,List.map_nil,expRadixRaw,expRadixDecode_encode 18 u hu,expRadixDecode_encode 18 w hw]
      change _=(if 0<k a ∧ 0<k b then _ else _)
      rw [if_pos ⟨H.2.1,H.2.2.1⟩]
    rw [expRadixSum_erase,E,expPSDStep_eval v θ a b s p hab h]
    rfl
  · have E : ¬(r.powerCode<32^18 ∧ 0<expRadixDigit r.powerCode a.val ∧
      0<expRadixDigit r.powerCode b.val ∧ expRadixDigit r.powerCode s.val+2<32 ∧
      expRadixDigit r.powerCode p.val+1<32) := H
    unfold expRadixFastPSDStep
    rw [if_neg E]
    simp [expRadixSum]

def expRadixFastPSDPolyStep (a b s p : ℕ) (r : ExpRadixPoly) : ExpRadixPoly :=
  r.flatMap (expRadixFastPSDStep a b s p)

theorem expRadixFastPSDPolyStep_eval {m : ℕ} (d : ℕ) (v : Fin 18→ℝ) (θ : Fin m→ℝ)
    (a b s p : Fin 18) (hab : a≠b) (hsa : s≠a) (hsb : s≠b) (hpa : p≠a) (hpb : p≠b)
    (h : v a*v b=v p+(v s)^2) (r : ExpRadixPoly) :
    expRadixSum d v θ (expRadixFastPSDPolyStep a.val b.val s.val p.val r)=expRadixSum d v θ r := by
  induction r with
  | nil=>rfl
  | cons t r ih=>
    change expRadixSum d v θ (expRadixFastPSDStep a.val b.val s.val p.val t++expRadixFastPSDPolyStep a.val b.val s.val p.val r)=_
    rw [expRadixSum_append,expRadixFastPSDStep_eval d v θ a b s p hab hsa hsb hpa hpb h,ih]
    rfl

def forkARadixFastPSDNormalize (r : ExpRadixPoly) : ExpRadixPoly :=
  expRadixNormalize (expRadixFastPSDPolyStep 12 13 14 17
    (expRadixFastPSDPolyStep 5 6 7 16 (expRadixFastPSDPolyStep 1 2 3 15 r)))

theorem forkARadixFastPSDNormalize_eval (d : ℕ) (v : Fin 18→ℝ) {m : ℕ} (θ : Fin m→ℝ) (r : ExpRadixPoly)
    (h0 : v 1*v 2=v 15+(v 3)^2)
    (h2 : v 5*v 6=v 16+(v 7)^2)
    (h6 : v 12*v 13=v 17+(v 14)^2) :
    expRadixSum d v θ (forkARadixFastPSDNormalize r)=expRadixSum d v θ r := by
  rw [forkARadixFastPSDNormalize,expRadixNormalize_eval]
  exact (expRadixFastPSDPolyStep_eval d v θ 12 13 14 17 (by decide) (by decide) (by decide) (by decide) (by decide) h6
      (expRadixFastPSDPolyStep 5 6 7 16 (expRadixFastPSDPolyStep 1 2 3 15 r))).trans
    ((expRadixFastPSDPolyStep_eval d v θ 5 6 7 16 (by decide) (by decide) (by decide) (by decide) (by decide) h2
      (expRadixFastPSDPolyStep 1 2 3 15 r)).trans
      (expRadixFastPSDPolyStep_eval d v θ 1 2 3 15 (by decide) (by decide) (by decide) (by decide) (by decide) h0 r))
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior
def sepRadixFastPSDStepN (n a b s p : ℕ) (r : ExpRadixTerm) : ExpRadixPoly :=
  if r.powerCode<32^n ∧ 0<expRadixDigit r.powerCode a ∧ 0<expRadixDigit r.powerCode b ∧
      expRadixDigit r.powerCode s+2<32 ∧ expRadixDigit r.powerCode p+1<32 then
    let x := r.powerCode-32^a-32^b
    [⟨x+32^p,r.angleCode,r.coeff⟩,⟨x+2*32^s,r.angleCode,r.coeff⟩]
  else [r]

theorem sepRadixFastPSDStepN_eval {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (a b s p : Fin n) (hab : a≠b) (hsa : s≠a) (hsb : s≠b)
    (hpa : p≠a) (hpb : p≠b)
    (h : v a*v b=v p+(v s)^2) (r : ExpRadixTerm) :
    expRadixSum d v θ (sepRadixFastPSDStepN n a.val b.val s.val p.val r)=expRadixEval d v θ r := by
  let k := expRadixDecode n r.powerCode
  let base := expPSDBase k a b
  let u := fun i=>base i+expSingle p 1 i
  let w := fun i=>base i+expSingle s 2 i
  by_cases H : r.powerCode<32^n ∧ 0<k a ∧ 0<k b ∧ k s+2<32 ∧ k p+1<32
  · have K:=expRadixFits_of_lt n _ H.1
    have X:=congrArg (expRadixEncode n) (expPSDBase_eq k a b hab H.2.1 H.2.2.1)
    rw [expRadixEncode_add,expRadixEncode_add,expRadixEncode_single,expRadixEncode_single] at X
    change expRadixEncode n k=expRadixEncode n base+1*32^a.val+1*32^b.val at X
    have K' : expRadixEncode n k=r.powerCode := K
    rw [K'] at X
    have B : expRadixEncode n base=r.powerCode-32^a.val-32^b.val := by omega
    have U : expRadixEncode n u=expRadixEncode n base+32^p.val := by
      unfold u
      rw [expRadixEncode_add,expRadixEncode_single,one_mul]
    have W : expRadixEncode n w=expRadixEncode n base+2*32^s.val := by
      unfold w
      rw [expRadixEncode_add,expRadixEncode_single]
    have hu : ∀ i,u i<32 := by
      intro i
      have hk : k i<32 := expRadixDigit_lt _ _
      by_cases hp : i=p
      · subst i; simpa [u,base,expPSDBase,expSingle,hpa,hpb] using H.2.2.2.2
      · simp only [u,base,expPSDBase,expSingle,if_neg hp,add_zero]
        split <;> split <;> omega
    have hw : ∀ i,w i<32 := by
      intro i
      have hk : k i<32 := expRadixDigit_lt _ _
      by_cases hs : i=s
      · subst i; simpa [w,base,expPSDBase,expSingle,hsa,hsb] using H.2.2.2.1
      · simp only [w,base,expPSDBase,expSingle,if_neg hs,add_zero]
        split <;> split <;> omega
    have E : (sepRadixFastPSDStepN n a.val b.val s.val p.val r).map (expRadixRaw n m d)=
        expPSDStep a b s p (expRadixRaw n m d r) := by
      unfold sepRadixFastPSDStepN
      have HH : r.powerCode<32^n ∧ 0<expRadixDigit r.powerCode a.val ∧
          0<expRadixDigit r.powerCode b.val ∧ expRadixDigit r.powerCode s.val+2<32 ∧
          expRadixDigit r.powerCode p.val+1<32 := H
      rw [if_pos HH]
      rw [←B]
      dsimp only
      rw [←U,←W]
      simp only [List.map_cons,List.map_nil,expRadixRaw,expRadixDecode_encode n u hu,expRadixDecode_encode n w hw]
      change _=(if 0<k a ∧ 0<k b then _ else _)
      rw [if_pos ⟨H.2.1,H.2.2.1⟩]
    rw [expRadixSum_erase,E,expPSDStep_eval v θ a b s p hab h]
    rfl
  · have E : ¬(r.powerCode<32^n ∧ 0<expRadixDigit r.powerCode a.val ∧
      0<expRadixDigit r.powerCode b.val ∧ expRadixDigit r.powerCode s.val+2<32 ∧
      expRadixDigit r.powerCode p.val+1<32) := H
    unfold sepRadixFastPSDStepN
    rw [if_neg E]
    simp [expRadixSum]

def sepRadixFastPSDPolyStepN (n a b s p : ℕ) (r : ExpRadixPoly) : ExpRadixPoly :=
  r.flatMap (sepRadixFastPSDStepN n a b s p)

theorem sepRadixFastPSDPolyStepN_eval {n m : ℕ} (d : ℕ) (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (a b s p : Fin n) (hab : a≠b) (hsa : s≠a) (hsb : s≠b) (hpa : p≠a) (hpb : p≠b)
    (h : v a*v b=v p+(v s)^2) (r : ExpRadixPoly) :
    expRadixSum d v θ (sepRadixFastPSDPolyStepN n a.val b.val s.val p.val r)=expRadixSum d v θ r := by
  induction r with
  | nil=>rfl
  | cons t r ih=>
    change expRadixSum d v θ (sepRadixFastPSDStepN n a.val b.val s.val p.val t++sepRadixFastPSDPolyStepN n a.val b.val s.val p.val r)=_
    rw [expRadixSum_append,sepRadixFastPSDStepN_eval d v θ a b s p hab hsa hsb hpa hpb h,ih]
    rfl

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def sepPureFastPSDStepN (n a b s p : ℕ) (r : PureRadixTerm) : PureRadixPoly :=
  if r.powerCode<32^n ∧ 0<pureRadixWordDigit r.powerCode a ∧ 0<pureRadixWordDigit r.powerCode b ∧
      pureRadixWordDigit r.powerCode s+2<32 ∧ pureRadixWordDigit r.powerCode p+1<32 then
    let x := r.powerCode-32^a-32^b
    [⟨x+32^p,r.angleCode,r.re,r.im⟩,⟨x+2*32^s,r.angleCode,r.re,r.im⟩]
  else [r]
def sepPureFastPSDPolyStepN (n a b s p : ℕ) (r : PureRadixPoly) : PureRadixPoly :=
  r.flatMap (sepPureFastPSDStepN n a b s p)
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pureRadixFastPSDStep (a b s p : ℕ) (r : PureRadixTerm) : PureRadixPoly :=
  if r.powerCode<32^18 ∧ 0<pureRadixWordDigit r.powerCode a ∧ 0<pureRadixWordDigit r.powerCode b ∧
      pureRadixWordDigit r.powerCode s+2<32 ∧ pureRadixWordDigit r.powerCode p+1<32 then
    let x := r.powerCode-32^a-32^b
    [⟨x+32^p,r.angleCode,r.re,r.im⟩,⟨x+2*32^s,r.angleCode,r.re,r.im⟩]
  else [r]
def pureRadixFastPSDPolyStep (a b s p : ℕ) (r : PureRadixPoly) : PureRadixPoly :=
  r.flatMap (pureRadixFastPSDStep a b s p)
def pureForkARadixFastPSDNormalize (r : PureRadixPoly) : PureRadixPoly :=
  pureRadixNormalize (pureRadixFastPSDPolyStep 12 13 14 17
    (pureRadixFastPSDPolyStep 5 6 7 16 (pureRadixFastPSDPolyStep 1 2 3 15 r)))
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
lemma pureRadixFastPSDDigit_eq (a i : ℕ) : pureRadixWordDigit a i=expRadixDigit a i := by
  induction i generalizing a with
  | zero=>rfl
  | succ i ih=>exact ih (a/32)
lemma expRadixFastPSDStep_map (a b s p : ℕ) (r : ExpRadixTerm) :
    (expRadixFastPSDStep a b s p r).map expRadixToPure=
      pureRadixFastPSDStep a b s p (expRadixToPure r) := by
  unfold expRadixFastPSDStep pureRadixFastPSDStep
  simp only [expRadixToPure,pureRadixFastPSDDigit_eq]
  split <;> rfl
lemma expRadixFastPSDPolyStep_map (a b s p : ℕ) (r : ExpRadixPoly) :
    (expRadixFastPSDPolyStep a b s p r).map expRadixToPure=
      pureRadixFastPSDPolyStep a b s p (r.map expRadixToPure) := by
  unfold expRadixFastPSDPolyStep pureRadixFastPSDPolyStep
  rw [List.map_flatMap,List.flatMap_map]
  apply List.flatMap_congr
  intro t ht
  exact expRadixFastPSDStep_map a b s p t
theorem forkARadixFastPSDNormalize_map (r : ExpRadixPoly) :
    (forkARadixFastPSDNormalize r).map expRadixToPure=
      pureForkARadixFastPSDNormalize (r.map expRadixToPure) := by
  simp only [forkARadixFastPSDNormalize,pureForkARadixFastPSDNormalize,
    expRadixNormalize_map,expRadixFastPSDPolyStep_map]
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
lemma sepRadixFastPSDStepN_map (n a b s p : ℕ) (r : ExpRadixTerm) :
    (sepRadixFastPSDStepN n a b s p r).map expRadixToPure=
      sepPureFastPSDStepN n a b s p (expRadixToPure r) := by
  unfold sepRadixFastPSDStepN sepPureFastPSDStepN
  simp only [expRadixToPure,pureRadixFastPSDDigit_eq]
  split <;> rfl
lemma sepRadixFastPSDPolyStepN_map (n a b s p : ℕ) (r : ExpRadixPoly) :
    (sepRadixFastPSDPolyStepN n a b s p r).map expRadixToPure=
      sepPureFastPSDPolyStepN n a b s p (r.map expRadixToPure) := by
  unfold sepRadixFastPSDPolyStepN sepPureFastPSDPolyStepN
  rw [List.map_flatMap,List.flatMap_map]
  apply List.flatMap_congr
  intro t ht
  exact sepRadixFastPSDStepN_map n a b s p t
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior
def pathASecondSlackCofactorFullNormPhases : ExpRadixPoly := expRadixNonconstant 7 10 (expRadixNormalize (sepRadixFastPSDPolyStepN 19 1 2 3 17 pathASecondSlackCofactorPoly))
def pathASecondSlackCofactorFullSelectedRadix : ExpRadixPoly :=
  (pathASector18PosCapacity.flatMap fun p=>pathACofactor10PairRadix 0 18 1 p.2.num (pathASector18PosTerm p.1))++
  (pathASector18NegCapacity.flatMap fun p=>pathACofactor10PairRadix 0 18 (-1) p.2.num (pathASector18NegTerm p.1))++
  (pathASecondSlackRemainingPos.flatMap fun p=>pathACofactor10PairRadix 0 18 1 p.2.2 (pathAUnpack p))
theorem pathASecondSlackCofactorFullPos_valid : ∀ p∈pathASector18PosCapacity,p.2.den=1∧pathACofactor10ValidTerm (0:Fin 19) 18 (pathASector18PosTerm p.1) := by
  decide +kernel
theorem pathASecondSlackCofactorFullNeg_valid : ∀ p∈pathASector18NegCapacity,p.2.den=1∧pathACofactor10ValidTerm (0:Fin 19) 18 (pathASector18NegTerm p.1) := by
  decide +kernel
theorem pathASecondSlackCofactorRemaining_valid : ∀ p∈pathASecondSlackRemainingPos,pathACofactor10ValidTerm (0:Fin 19) 18 (pathAUnpack p) := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
def pathASecondSlackSelectedPure : PureRadixPoly := [
  ⟨36893488147419103237,11117341002,1,0⟩,
  ⟨36893488147419103237,11050232138,1,0⟩,
  ⟨36893488147419103239,11117341002,4,0⟩,
  ⟨36893488147419103239,11050232138,4,0⟩,
  ⟨36893488181778841607,11117341002,1,0⟩,
  ⟨36893488181778841607,11050232138,1,0⟩,
  ⟨36893488147452657671,11117341002,1,0⟩,
  ⟨36893488147452657671,11050232138,1,0⟩,
  ⟨36893488147420151815,11117341002,1,0⟩,
  ⟨36893488147420151815,11050232138,1,0⟩,
  ⟨36893488147419104263,11117341002,1,0⟩,
  ⟨36893488147419104263,11050232138,1,0⟩,
  ⟨36893488147419103271,11117341002,1,0⟩,
  ⟨36893488147419103271,11050232138,1,0⟩,
  ⟨36893488147419103241,11117341002,2,0⟩,
  ⟨36893488147419103241,11050232138,2,0⟩,
  ⟨36893488181778841609,11117341002,3,0⟩,
  ⟨36893488181778841609,11050232138,3,0⟩,
  ⟨36893488149566586889,11117341002,1,0⟩,
  ⟨36893488149566586889,11050232138,1,0⟩,
  ⟨36893488147452657673,11117341002,3,0⟩,
  ⟨36893488147452657673,11050232138,3,0⟩,
  ⟨36893488181812396041,11117341002,1,0⟩,
  ⟨36893488181812396041,11050232138,1,0⟩,
  ⟨36893488147420151817,11117341002,3,0⟩,
  ⟨36893488147420151817,11050232138,3,0⟩,
  ⟨36893488181779890185,11117341002,1,0⟩,
  ⟨36893488181779890185,11050232138,1,0⟩,
  ⟨36893488147453706249,11117341002,1,0⟩,
  ⟨36893488147453706249,11050232138,1,0⟩,
  ⟨36893488147419104265,11117341002,3,0⟩,
  ⟨36893488147419104265,11050232138,3,0⟩,
  ⟨36893488147452658697,11117341002,1,0⟩,
  ⟨36893488147452658697,11050232138,1,0⟩,
  ⟨36893488147420152841,11117341002,1,0⟩,
  ⟨36893488147420152841,11050232138,1,0⟩,
  ⟨36893488147419103273,11117341002,3,0⟩,
  ⟨36893488147419103273,11050232138,3,0⟩,
  ⟨36893488181778841641,11117341002,1,0⟩,
  ⟨36893488181778841641,11050232138,1,0⟩,
  ⟨36893488147452657705,11117341002,1,0⟩,
  ⟨36893488147452657705,11050232138,1,0⟩,
  ⟨36893488181778841611,11117341002,1,0⟩,
  ⟨36893488181778841611,11050232138,1,0⟩,
  ⟨36893488149566586891,11117341002,2,0⟩,
  ⟨36893488149566586891,11050232138,2,0⟩,
  ⟨36893488183926325259,11117341002,1,0⟩,
  ⟨36893488183926325259,11050232138,1,0⟩,
  ⟨36893488181812396043,11117341002,2,0⟩,
  ⟨36893488181812396043,11050232138,2,0⟩,
  ⟨36893488147420151819,11117341002,1,0⟩,
  ⟨36893488147420151819,11050232138,1,0⟩,
  ⟨36893488181779890187,11117341002,2,0⟩,
  ⟨36893488181779890187,11050232138,2,0⟩,
  ⟨36893488147453706251,11117341002,2,0⟩,
  ⟨36893488147453706251,11050232138,2,0⟩,
  ⟨36893488181813444619,11117341002,1,0⟩,
  ⟨36893488181813444619,11050232138,1,0⟩,
  ⟨36893488147419104267,11117341002,1,0⟩,
  ⟨36893488147419104267,11050232138,1,0⟩,
  ⟨36893488149566587915,11117341002,1,0⟩,
  ⟨36893488149566587915,11050232138,1,0⟩,
  ⟨36893488147452658699,11117341002,2,0⟩,
  ⟨36893488147452658699,11050232138,2,0⟩,
  ⟨36893488147420152843,11117341002,2,0⟩,
  ⟨36893488147420152843,11050232138,2,0⟩,
  ⟨36893488147453707275,11117341002,1,0⟩,
  ⟨36893488147453707275,11050232138,1,0⟩,
  ⟨36893488147419103275,11117341002,1,0⟩,
  ⟨36893488147419103275,11050232138,1,0⟩,
  ⟨36893488181778841643,11117341002,2,0⟩,
  ⟨36893488181778841643,11050232138,2,0⟩,
  ⟨36893488147452657707,11117341002,2,0⟩,
  ⟨36893488147452657707,11050232138,2,0⟩,
  ⟨36893488181812396075,11117341002,1,0⟩,
  ⟨36893488181812396075,11050232138,1,0⟩,
  ⟨36893488183926325261,11117341002,1,0⟩,
  ⟨36893488183926325261,11050232138,1,0⟩,
  ⟨36893488181813444621,11117341002,1,0⟩,
  ⟨36893488181813444621,11050232138,1,0⟩,
  ⟨36893488149566587917,11117341002,1,0⟩,
  ⟨36893488149566587917,11050232138,1,0⟩,
  ⟨36893488147453707277,11117341002,1,0⟩,
  ⟨36893488147453707277,11050232138,1,0⟩,
  ⟨36893488181812396077,11117341002,1,0⟩,
  ⟨36893488181812396077,11050232138,1,0⟩,
  ⟨34359738374,11083787594,1,0⟩,
  ⟨34359738374,11083785546,1,0⟩,
  ⟨34359738376,11083787594,2,0⟩,
  ⟨34359738376,11083785546,2,0⟩,
  ⟨37778931862991521447944,11083787594,1,0⟩,
  ⟨37778931862991521447944,11083785546,1,0⟩,
  ⟨1152921538966585352,11083787594,1,0⟩,
  ⟨1152921538966585352,11083785546,1,0⟩,
  ⟨34393292808,11083787594,1,0⟩,
  ⟨34393292808,11083785546,1,0⟩,
  ⟨34360786952,11083787594,1,0⟩,
  ⟨34360786952,11083785546,1,0⟩,
  ⟨34359738408,11083787594,1,0⟩,
  ⟨34359738408,11083785546,1,0⟩,
  ⟨37778931862991521447946,11083787594,1,0⟩,
  ⟨37778931862991521447946,11083785546,1,0⟩,
  ⟨1152921538966585354,11083787594,1,0⟩,
  ⟨1152921538966585354,11083785546,1,0⟩,
  ⟨36507222026,11083787594,1,0⟩,
  ⟨36507222026,11083785546,1,0⟩,
  ⟨34393292810,11083787594,2,0⟩,
  ⟨34393292810,11083785546,2,0⟩,
  ⟨37778931862991555002378,11083787594,1,0⟩,
  ⟨37778931862991555002378,11083785546,1,0⟩,
  ⟨1152921539000139786,11083787594,1,0⟩,
  ⟨1152921539000139786,11083785546,1,0⟩,
  ⟨34360786954,11083787594,2,0⟩,
  ⟨34360786954,11083785546,2,0⟩,
  ⟨37778931862991522496522,11083787594,1,0⟩,
  ⟨37778931862991522496522,11083785546,1,0⟩,
  ⟨1152921538967633930,11083787594,1,0⟩,
  ⟨1152921538967633930,11083785546,1,0⟩,
  ⟨34394341386,11083787594,1,0⟩,
  ⟨34394341386,11083785546,1,0⟩,
  ⟨34359738410,11083787594,2,0⟩,
  ⟨34359738410,11083785546,2,0⟩,
  ⟨37778931862991521447978,11083787594,1,0⟩,
  ⟨37778931862991521447978,11083785546,1,0⟩,
  ⟨1152921538966585386,11083787594,1,0⟩,
  ⟨1152921538966585386,11083785546,1,0⟩,
  ⟨34393292842,11083787594,1,0⟩,
  ⟨34393292842,11083785546,1,0⟩,
  ⟨36507222028,11083787594,2,0⟩,
  ⟨36507222028,11083785546,2,0⟩,
  ⟨37778931862993668931596,11083787594,1,0⟩,
  ⟨37778931862993668931596,11083785546,1,0⟩,
  ⟨1152921541114069004,11083787594,1,0⟩,
  ⟨1152921541114069004,11083785546,1,0⟩,
  ⟨37778931862991555002380,11083787594,1,0⟩,
  ⟨37778931862991555002380,11083785546,1,0⟩,
  ⟨1152921539000139788,11083787594,1,0⟩,
  ⟨1152921539000139788,11083785546,1,0⟩,
  ⟨37778931862991522496524,11083787594,1,0⟩,
  ⟨37778931862991522496524,11083785546,1,0⟩,
  ⟨1152921538967633932,11083787594,1,0⟩,
  ⟨1152921538967633932,11083785546,1,0⟩,
  ⟨34394341388,11083787594,2,0⟩,
  ⟨34394341388,11083785546,2,0⟩,
  ⟨37778931862991556050956,11083787594,1,0⟩,
  ⟨37778931862991556050956,11083785546,1,0⟩,
  ⟨1152921539001188364,11083787594,1,0⟩,
  ⟨1152921539001188364,11083785546,1,0⟩,
  ⟨37778931862991521447980,11083787594,1,0⟩,
  ⟨37778931862991521447980,11083785546,1,0⟩,
  ⟨1152921538966585388,11083787594,1,0⟩,
  ⟨1152921538966585388,11083785546,1,0⟩,
  ⟨34393292844,11083787594,2,0⟩,
  ⟨34393292844,11083785546,2,0⟩,
  ⟨37778931862991555002412,11083787594,1,0⟩,
  ⟨37778931862991555002412,11083785546,1,0⟩,
  ⟨1152921539000139820,11083787594,1,0⟩,
  ⟨1152921539000139820,11083785546,1,0⟩,
  ⟨37778931862993668931598,11083787594,1,0⟩,
  ⟨37778931862993668931598,11083785546,1,0⟩,
  ⟨1152921541114069006,11083787594,1,0⟩,
  ⟨1152921541114069006,11083785546,1,0⟩,
  ⟨37778931862991556050958,11083787594,1,0⟩,
  ⟨37778931862991556050958,11083785546,1,0⟩,
  ⟨1152921539001188366,11083787594,1,0⟩,
  ⟨1152921539001188366,11083785546,1,0⟩,
  ⟨37778931862991555002414,11083787594,1,0⟩,
  ⟨37778931862991555002414,11083785546,1,0⟩,
  ⟨1152921539000139822,11083787594,1,0⟩,
  ⟨1152921539000139822,11083785546,1,0⟩,
  ⟨36893488181778841609,11117342026,1,0⟩,
  ⟨36893488181778841609,11050231114,1,0⟩,
  ⟨36893488181812396043,11117342026,1,0⟩,
  ⟨36893488181812396043,11050231114,1,0⟩,
  ⟨36893488181779890187,11117342026,1,0⟩,
  ⟨36893488181779890187,11050231114,1,0⟩,
  ⟨36893488181778841643,11117342026,1,0⟩,
  ⟨36893488181778841643,11050231114,1,0⟩,
  ⟨36893488183926325261,11117342026,1,0⟩,
  ⟨36893488183926325261,11050231114,1,0⟩,
  ⟨36893488181813444621,11117342026,1,0⟩,
  ⟨36893488181813444621,11050231114,1,0⟩,
  ⟨36893488181812396077,11117342026,1,0⟩,
  ⟨36893488181812396077,11050231114,1,0⟩,
  ⟨36893488182852583436,11050231146,1,0⟩,
  ⟨36893488182852583436,11117341994,1,0⟩,
  ⟨35433480201,11083785578,1,0⟩,
  ⟨35433480201,11083787562,1,0⟩,
  ⟨35433480203,11083785578,2,0⟩,
  ⟨35433480203,11083787562,2,0⟩,
  ⟨37778931862992595189771,11083785578,1,0⟩,
  ⟨37778931862992595189771,11083787562,1,0⟩,
  ⟨1152921540040327179,11083785578,1,0⟩,
  ⟨1152921540040327179,11083787562,1,0⟩,
  ⟨37778931862992595189773,11083785578,1,0⟩,
  ⟨37778931862992595189773,11083787562,1,0⟩,
  ⟨1152921540040327181,11083785578,1,0⟩,
  ⟨1152921540040327181,11083787562,1,0⟩,
  ⟨36893488148492845066,11050232170,1,0⟩,
  ⟨36893488148492845066,11117340970,1,0⟩,
  ⟨36893488182852583436,11050232170,1,0⟩,
  ⟨36893488182852583436,11117340970,1,0⟩,
  ⟨36893488148492846092,11050232170,1,0⟩,
  ⟨36893488148492846092,11117340970,1,0⟩,
  ⟨1073741829,11083786602,1,0⟩,
  ⟨1073741829,11083786538,1,0⟩,
  ⟨1073741831,11083786602,4,0⟩,
  ⟨1073741831,11083786538,4,0⟩,
  ⟨37778931862958235451399,11083786602,1,0⟩,
  ⟨37778931862958235451399,11083786538,1,0⟩,
  ⟨1152921505680588807,11083786602,1,0⟩,
  ⟨1152921505680588807,11083786538,1,0⟩,
  ⟨36028798092705799,11083786602,1,0⟩,
  ⟨36028798092705799,11083786538,1,0⟩,
  ⟨35433480199,11083786602,2,0⟩,
  ⟨35433480199,11083786538,2,0⟩,
  ⟨1073742855,11083786602,1,0⟩,
  ⟨1073742855,11083786538,1,0⟩,
  ⟨1073741833,11083786602,2,0⟩,
  ⟨1073741833,11083786538,2,0⟩,
  ⟨37778931862958235451401,11083786602,3,0⟩,
  ⟨37778931862958235451401,11083786538,3,0⟩,
  ⟨73786976295911948297,11083786602,1,0⟩,
  ⟨73786976295911948297,11083786538,1,0⟩,
  ⟨1152921505680588809,11083786602,3,0⟩,
  ⟨1152921505680588809,11083786538,3,0⟩,
  ⟨36028798092705801,11083786602,3,0⟩,
  ⟨36028798092705801,11083786538,3,0⟩,
  ⟨37778967891755254415369,11083786602,1,0⟩,
  ⟨37778967891755254415369,11083786538,1,0⟩,
  ⟨1188950302699552777,11083786602,1,0⟩,
  ⟨1188950302699552777,11083786538,1,0⟩,
  ⟨35433480201,11083786602,7,0⟩,
  ⟨35433480201,11083786538,7,0⟩,
  ⟨37778931862992595189769,11083786602,2,0⟩,
  ⟨37778931862992595189769,11083786538,2,0⟩,
  ⟨1152921540040327177,11083786602,2,0⟩,
  ⟨1152921540040327177,11083786538,2,0⟩,
  ⟨36028832452444169,11083786602,1,0⟩,
  ⟨36028832452444169,11083786538,1,0⟩,
  ⟨1073742857,11083786602,4,0⟩,
  ⟨1073742857,11083786538,4,0⟩,
  ⟨37778931862958235452425,11083786602,1,0⟩,
  ⟨37778931862958235452425,11083786538,1,0⟩,
  ⟨1152921505680589833,11083786602,1,0⟩,
  ⟨1152921505680589833,11083786538,1,0⟩,
  ⟨36028798092706825,11083786602,1,0⟩,
  ⟨36028798092706825,11083786538,1,0⟩,
  ⟨35433481225,11083786602,1,0⟩,
  ⟨35433481225,11083786538,1,0⟩,
  ⟨37778931862958235451403,11083786602,1,0⟩,
  ⟨37778931862958235451403,11083786538,1,0⟩,
  ⟨73786976295911948299,11083786602,2,0⟩,
  ⟨73786976295911948299,11083786538,2,0⟩,
  ⟨1152921505680588811,11083786602,1,0⟩,
  ⟨1152921505680588811,11083786538,1,0⟩,
  ⟨37778967891755254415371,11083786602,2,0⟩,
  ⟨37778967891755254415371,11083786538,2,0⟩,
  ⟨1188950302699552779,11083786602,2,0⟩,
  ⟨1188950302699552779,11083786538,2,0⟩,
  ⟨35433480203,11083786602,2,0⟩,
  ⟨35433480203,11083786538,2,0⟩,
  ⟨37778931862992595189771,11083786602,5,0⟩,
  ⟨37778931862992595189771,11083786538,5,0⟩,
  ⟨73786976330271686667,11083786602,1,0⟩,
  ⟨73786976330271686667,11083786538,1,0⟩,
  ⟨1152921540040327179,11083786602,5,0⟩,
  ⟨1152921540040327179,11083786538,5,0⟩,
  ⟨36028832452444171,11083786602,3,0⟩,
  ⟨36028832452444171,11083786538,3,0⟩,
  ⟨37778967891789614153739,11083786602,1,0⟩,
  ⟨37778967891789614153739,11083786538,1,0⟩,
  ⟨1188950337059291147,11083786602,1,0⟩,
  ⟨1188950337059291147,11083786538,1,0⟩,
  ⟨1073742859,11083786602,2,0⟩,
  ⟨1073742859,11083786538,2,0⟩,
  ⟨37778931862958235452427,11083786602,3,0⟩,
  ⟨37778931862958235452427,11083786538,3,0⟩,
  ⟨73786976295911949323,11083786602,1,0⟩,
  ⟨73786976295911949323,11083786538,1,0⟩,
  ⟨1152921505680589835,11083786602,3,0⟩,
  ⟨1152921505680589835,11083786538,3,0⟩,
  ⟨36028798092706827,11083786602,3,0⟩,
  ⟨36028798092706827,11083786538,3,0⟩,
  ⟨37778967891755254416395,11083786602,1,0⟩,
  ⟨37778967891755254416395,11083786538,1,0⟩,
  ⟨1188950302699553803,11083786602,1,0⟩,
  ⟨1188950302699553803,11083786538,1,0⟩,
  ⟨35433481227,11083786602,3,0⟩,
  ⟨35433481227,11083786538,3,0⟩,
  ⟨37778931862992595190795,11083786602,1,0⟩,
  ⟨37778931862992595190795,11083786538,1,0⟩,
  ⟨1152921540040328203,11083786602,1,0⟩,
  ⟨1152921540040328203,11083786538,1,0⟩,
  ⟨37778931862992595189773,11083786602,1,0⟩,
  ⟨37778931862992595189773,11083786538,1,0⟩,
  ⟨73786976330271686669,11083786602,2,0⟩,
  ⟨73786976330271686669,11083786538,2,0⟩,
  ⟨1152921540040327181,11083786602,1,0⟩,
  ⟨1152921540040327181,11083786538,1,0⟩,
  ⟨37778967891789614153741,11083786602,2,0⟩,
  ⟨37778967891789614153741,11083786538,2,0⟩,
  ⟨1188950337059291149,11083786602,2,0⟩,
  ⟨1188950337059291149,11083786538,2,0⟩,
  ⟨37778931862958235452429,11083786602,1,0⟩,
  ⟨37778931862958235452429,11083786538,1,0⟩,
  ⟨73786976295911949325,11083786602,2,0⟩,
  ⟨73786976295911949325,11083786538,2,0⟩,
  ⟨1152921505680589837,11083786602,1,0⟩,
  ⟨1152921505680589837,11083786538,1,0⟩,
  ⟨37778967891755254416397,11083786602,2,0⟩,
  ⟨37778967891755254416397,11083786538,2,0⟩,
  ⟨1188950302699553805,11083786602,2,0⟩,
  ⟨1188950302699553805,11083786538,2,0⟩,
  ⟨37778931862992595190797,11083786602,2,0⟩,
  ⟨37778931862992595190797,11083786538,2,0⟩,
  ⟨1152921540040328205,11083786602,2,0⟩,
  ⟨1152921540040328205,11083786538,2,0⟩,
  ⟨36893488148492845066,11117341034,1,0⟩,
  ⟨36893488148492845066,11050232106,1,0⟩,
  ⟨36893488182852583436,11117341034,1,0⟩,
  ⟨36893488182852583436,11050232106,1,0⟩,
  ⟨36893488148492846092,11117341034,1,0⟩,
  ⟨36893488148492846092,11050232106,1,0⟩,
  ⟨36893488148492877836,11050232107,1,0⟩,
  ⟨36893488148492877836,11117341033,1,0⟩,
  ⟨1073774599,11083786539,1,0⟩,
  ⟨1073774599,11083786601,1,0⟩,
  ⟨1073774601,11083786539,4,0⟩,
  ⟨1073774601,11083786601,4,0⟩,
  ⟨37778931862958235484169,11083786539,1,0⟩,
  ⟨37778931862958235484169,11083786601,1,0⟩,
  ⟨1152921505680621577,11083786539,1,0⟩,
  ⟨1152921505680621577,11083786601,1,0⟩,
  ⟨36028798092738569,11083786539,1,0⟩,
  ⟨36028798092738569,11083786601,1,0⟩,
  ⟨35433512969,11083786539,1,0⟩,
  ⟨35433512969,11083786601,1,0⟩,
  ⟨1073774603,11083786539,2,0⟩,
  ⟨1073774603,11083786601,2,0⟩,
  ⟨37778931862958235484171,11083786539,3,0⟩,
  ⟨37778931862958235484171,11083786601,3,0⟩,
  ⟨73786976295911981067,11083786539,1,0⟩,
  ⟨73786976295911981067,11083786601,1,0⟩,
  ⟨1152921505680621579,11083786539,3,0⟩,
  ⟨1152921505680621579,11083786601,3,0⟩,
  ⟨36028798092738571,11083786539,3,0⟩,
  ⟨36028798092738571,11083786601,3,0⟩,
  ⟨37778967891755254448139,11083786539,1,0⟩,
  ⟨37778967891755254448139,11083786601,1,0⟩,
  ⟨1188950302699585547,11083786539,1,0⟩,
  ⟨1188950302699585547,11083786601,1,0⟩,
  ⟨35433512971,11083786539,3,0⟩,
  ⟨35433512971,11083786601,3,0⟩,
  ⟨37778931862992595222539,11083786539,1,0⟩,
  ⟨37778931862992595222539,11083786601,1,0⟩,
  ⟨1152921540040359947,11083786539,1,0⟩,
  ⟨1152921540040359947,11083786601,1,0⟩,
  ⟨37778931862958235484173,11083786539,1,0⟩,
  ⟨37778931862958235484173,11083786601,1,0⟩,
  ⟨73786976295911981069,11083786539,2,0⟩,
  ⟨73786976295911981069,11083786601,2,0⟩,
  ⟨1152921505680621581,11083786539,1,0⟩,
  ⟨1152921505680621581,11083786601,1,0⟩,
  ⟨37778967891755254448141,11083786539,2,0⟩,
  ⟨37778967891755254448141,11083786601,2,0⟩,
  ⟨1188950302699585549,11083786539,2,0⟩,
  ⟨1188950302699585549,11083786601,2,0⟩,
  ⟨37778931862992595222541,11083786539,2,0⟩,
  ⟨37778931862992595222541,11083786601,2,0⟩,
  ⟨1152921540040359949,11083786539,2,0⟩,
  ⟨1152921540040359949,11083786601,2,0⟩,
  ⟨36893488148492877836,11117340971,1,0⟩,
  ⟨36893488148492877836,11050232169,1,0⟩,
  ⟨36893488147419136009,11050232139,1,0⟩,
  ⟨36893488147419136009,11117341001,1,0⟩,
  ⟨36893488147419136011,11050232139,1,0⟩,
  ⟨36893488147419136011,11117341001,1,0⟩,
  ⟨36893488147452690443,11050232139,1,0⟩,
  ⟨36893488147452690443,11117341001,1,0⟩,
  ⟨32772,11083786571,1,0⟩,
  ⟨32772,11083786569,1,0⟩,
  ⟨32774,11083786571,6,0⟩,
  ⟨32774,11083786569,6,0⟩,
  ⟨37778931862957161742342,11083786571,1,0⟩,
  ⟨37778931862957161742342,11083786569,1,0⟩,
  ⟨1152921504606879750,11083786571,1,0⟩,
  ⟨1152921504606879750,11083786569,1,0⟩,
  ⟨36028797018996742,11083786571,1,0⟩,
  ⟨36028797018996742,11083786569,1,0⟩,
  ⟨34359771142,11083786571,1,0⟩,
  ⟨34359771142,11083786569,1,0⟩,
  ⟨33587206,11083786571,1,0⟩,
  ⟨33587206,11083786569,1,0⟩,
  ⟨32776,11083786571,8,0⟩,
  ⟨32776,11083786569,8,0⟩,
  ⟨37778931862957161742344,11083786571,5,0⟩,
  ⟨37778931862957161742344,11083786569,5,0⟩,
  ⟨73786976294838239240,11083786571,1,0⟩,
  ⟨73786976294838239240,11083786569,1,0⟩,
  ⟨1152921504606879752,11083786571,5,0⟩,
  ⟨1152921504606879752,11083786569,5,0⟩,
  ⟨36028797018996744,11083786571,5,0⟩,
  ⟨36028797018996744,11083786569,5,0⟩,
  ⟨37778967891754180706312,11083786571,1,0⟩,
  ⟨37778967891754180706312,11083786569,1,0⟩,
  ⟨1188950301625843720,11083786571,1,0⟩,
  ⟨1188950301625843720,11083786569,1,0⟩,
  ⟨34359771144,11083786571,5,0⟩,
  ⟨34359771144,11083786569,5,0⟩,
  ⟨37778931862991521480712,11083786571,1,0⟩,
  ⟨37778931862991521480712,11083786569,1,0⟩,
  ⟨1152921538966618120,11083786571,1,0⟩,
  ⟨1152921538966618120,11083786569,1,0⟩,
  ⟨33587208,11083786571,5,0⟩,
  ⟨33587208,11083786569,5,0⟩,
  ⟨37778931862957195296776,11083786571,1,0⟩,
  ⟨37778931862957195296776,11083786569,1,0⟩,
  ⟨1152921504640434184,11083786571,1,0⟩,
  ⟨1152921504640434184,11083786569,1,0⟩,
  ⟨36028797052551176,11083786571,1,0⟩,
  ⟨36028797052551176,11083786569,1,0⟩,
  ⟨34393325576,11083786571,1,0⟩,
  ⟨34393325576,11083786569,1,0⟩,
  ⟨32778,11083786571,2,0⟩,
  ⟨32778,11083786569,2,0⟩,
  ⟨37778931862957161742346,11083786571,5,0⟩,
  ⟨37778931862957161742346,11083786569,5,0⟩,
  ⟨73786976294838239242,11083786571,4,0⟩,
  ⟨73786976294838239242,11083786569,4,0⟩,
  ⟨1152921504606879754,11083786571,5,0⟩,
  ⟨1152921504606879754,11083786569,5,0⟩,
  ⟨36028797018996746,11083786571,5,0⟩,
  ⟨36028797018996746,11083786569,5,0⟩,
  ⟨37778967891754180706314,11083786571,4,0⟩,
  ⟨37778967891754180706314,11083786569,4,0⟩,
  ⟨1188950301625843722,11083786571,4,0⟩,
  ⟨1188950301625843722,11083786569,4,0⟩,
  ⟨34359771146,11083786571,5,0⟩,
  ⟨34359771146,11083786569,5,0⟩,
  ⟨37778931862991521480714,11083786571,4,0⟩,
  ⟨37778931862991521480714,11083786569,4,0⟩,
  ⟨1152921538966618122,11083786571,4,0⟩,
  ⟨1152921538966618122,11083786569,4,0⟩,
  ⟨33587210,11083786571,4,0⟩,
  ⟨33587210,11083786569,4,0⟩,
  ⟨37778931862957195296778,11083786571,4,0⟩,
  ⟨37778931862957195296778,11083786569,4,0⟩,
  ⟨73786976294871793674,11083786571,1,0⟩,
  ⟨73786976294871793674,11083786569,1,0⟩,
  ⟨1152921504640434186,11083786571,4,0⟩,
  ⟨1152921504640434186,11083786569,4,0⟩,
  ⟨36028797052551178,11083786571,4,0⟩,
  ⟨36028797052551178,11083786569,4,0⟩,
  ⟨37778967891754214260746,11083786571,1,0⟩,
  ⟨37778967891754214260746,11083786569,1,0⟩,
  ⟨1188950301659398154,11083786571,1,0⟩,
  ⟨1188950301659398154,11083786569,1,0⟩,
  ⟨34393325578,11083786571,4,0⟩,
  ⟨34393325578,11083786569,4,0⟩,
  ⟨37778931862991555035146,11083786571,1,0⟩,
  ⟨37778931862991555035146,11083786569,1,0⟩,
  ⟨1152921539000172554,11083786571,1,0⟩,
  ⟨1152921539000172554,11083786569,1,0⟩,
  ⟨37778931862957161742348,11083786571,1,0⟩,
  ⟨37778931862957161742348,11083786569,1,0⟩,
  ⟨73786976294838239244,11083786571,3,0⟩,
  ⟨73786976294838239244,11083786569,3,0⟩,
  ⟨1152921504606879756,11083786571,1,0⟩,
  ⟨1152921504606879756,11083786569,1,0⟩,
  ⟨37778967891754180706316,11083786571,3,0⟩,
  ⟨37778967891754180706316,11083786569,3,0⟩,
  ⟨1188950301625843724,11083786571,3,0⟩,
  ⟨1188950301625843724,11083786569,3,0⟩,
  ⟨37778931862991521480716,11083786571,3,0⟩,
  ⟨37778931862991521480716,11083786569,3,0⟩,
  ⟨1152921538966618124,11083786571,3,0⟩,
  ⟨1152921538966618124,11083786569,3,0⟩,
  ⟨37778931862957195296780,11083786571,2,0⟩,
  ⟨37778931862957195296780,11083786569,2,0⟩,
  ⟨73786976294871793676,11083786571,3,0⟩,
  ⟨73786976294871793676,11083786569,3,0⟩,
  ⟨1152921504640434188,11083786571,2,0⟩,
  ⟨1152921504640434188,11083786569,2,0⟩,
  ⟨36028797052551180,11083786571,2,0⟩,
  ⟨36028797052551180,11083786569,2,0⟩,
  ⟨37778967891754214260748,11083786571,3,0⟩,
  ⟨37778967891754214260748,11083786569,3,0⟩,
  ⟨1188950301659398156,11083786571,3,0⟩,
  ⟨1188950301659398156,11083786569,3,0⟩,
  ⟨34393325580,11083786571,2,0⟩,
  ⟨34393325580,11083786569,2,0⟩,
  ⟨37778931862991555035148,11083786571,3,0⟩,
  ⟨37778931862991555035148,11083786569,3,0⟩,
  ⟨1152921539000172556,11083786571,3,0⟩,
  ⟨1152921539000172556,11083786569,3,0⟩,
  ⟨73786976294871793678,11083786571,1,0⟩,
  ⟨73786976294871793678,11083786569,1,0⟩,
  ⟨37778967891754214260750,11083786571,1,0⟩,
  ⟨37778967891754214260750,11083786569,1,0⟩,
  ⟨1188950301659398158,11083786571,1,0⟩,
  ⟨1188950301659398158,11083786569,1,0⟩,
  ⟨37778931862991555035150,11083786571,1,0⟩,
  ⟨37778931862991555035150,11083786569,1,0⟩,
  ⟨1152921539000172558,11083786571,1,0⟩,
  ⟨1152921539000172558,11083786569,1,0⟩,
  ⟨36893488147419136009,11117341003,1,0⟩,
  ⟨36893488147419136009,11050232137,1,0⟩,
  ⟨36893488147419136011,11117341003,1,0⟩,
  ⟨36893488147419136011,11050232137,1,0⟩,
  ⟨36893488147452690443,11117341003,1,0⟩,
  ⟨36893488147452690443,11050232137,1,0⟩,
  ⟨34359771144,11083787595,1,0⟩,
  ⟨34359771144,11083785545,1,0⟩,
  ⟨34359771146,11083787595,2,0⟩,
  ⟨34359771146,11083785545,2,0⟩,
  ⟨37778931862991521480714,11083787595,1,0⟩,
  ⟨37778931862991521480714,11083785545,1,0⟩,
  ⟨1152921538966618122,11083787595,1,0⟩,
  ⟨1152921538966618122,11083785545,1,0⟩,
  ⟨34393325578,11083787595,1,0⟩,
  ⟨34393325578,11083785545,1,0⟩,
  ⟨37778931862991521480716,11083787595,1,0⟩,
  ⟨37778931862991521480716,11083785545,1,0⟩,
  ⟨1152921538966618124,11083787595,1,0⟩,
  ⟨1152921538966618124,11083785545,1,0⟩,
  ⟨34393325580,11083787595,2,0⟩,
  ⟨34393325580,11083785545,2,0⟩,
  ⟨37778931862991555035148,11083787595,1,0⟩,
  ⟨37778931862991555035148,11083785545,1,0⟩,
  ⟨1152921539000172556,11083787595,1,0⟩,
  ⟨1152921539000172556,11083785545,1,0⟩,
  ⟨37778931862991555035150,11083787595,1,0⟩,
  ⟨37778931862991555035150,11083785545,1,0⟩,
  ⟨1152921539000172558,11083787595,1,0⟩,
  ⟨1152921539000172558,11083785545,1,0⟩,
  ⟨36893488181778874379,11117342027,1,0⟩,
  ⟨36893488181778874379,11050231113,1,0⟩,
  ⟨36893488181812428813,11117342027,1,0⟩,
  ⟨36893488181812428813,11050231113,1,0⟩,
  ⟨35433512969,11083787563,(-1),0⟩,
  ⟨35433512969,11083785577,(-1),0⟩,
  ⟨35433512971,11083787563,(-2),0⟩,
  ⟨35433512971,11083785577,(-2),0⟩,
  ⟨37778931862992595222539,11083787563,(-1),0⟩,
  ⟨37778931862992595222539,11083785577,(-1),0⟩,
  ⟨1152921540040359947,11083787563,(-1),0⟩,
  ⟨1152921540040359947,11083785577,(-1),0⟩,
  ⟨37778931862992595222541,11083787563,(-1),0⟩,
  ⟨37778931862992595222541,11083785577,(-1),0⟩,
  ⟨1152921540040359949,11083787563,(-1),0⟩,
  ⟨1152921540040359949,11083785577,(-1),0⟩,
  ⟨36893488182852616204,11117341995,(-1),0⟩,
  ⟨36893488182852616204,11050231145,(-1),0⟩,
  ⟨38685663121156281009700873,11117341002,1,0⟩,
  ⟨38685663121156281009700873,11050232138,1,0⟩,
  ⟨38685663121156281009700875,11117341002,2,0⟩,
  ⟨38685663121156281009700875,11050232138,2,0⟩,
  ⟨38685663121156281043255307,11117341002,1,0⟩,
  ⟨38685663121156281043255307,11050232138,1,0⟩,
  ⟨38685663121156281043255309,11117341002,1,0⟩,
  ⟨38685663121156281043255309,11050232138,1,0⟩]
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathASecondSlackSelectedPure_map : pathASecondSlackCofactorFullSelectedRadix.map expRadixToPure=pathASecondSlackSelectedPure := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathASecondSlackCofactorPureSelected_exact : pureRadixNormalize pathASecondSlackSelectedPure=
    pureRadixNormalize (pureRadixNonconstant 7 10 (pureRadixNormalize (sepPureFastPSDPolyStepN 19 1 2 3 17 pathASecondSlackPureMemoNode43.value))) := by
  decide +kernel
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
theorem pathASecondSlackCofactorFullSelected_exact : expRadixNormalize pathASecondSlackCofactorFullSelectedRadix=expRadixNormalize pathASecondSlackCofactorFullNormPhases := by
  apply expRadixToPure_list_injective
  have F : (expRadixToPure ∘ pureRadixToExp) = (id : PureRadixTerm→PureRadixTerm) := by
    funext p
    exact pathASecondSlackPureExpInverse p
  have E : (pathASecondSlackCofactorPoly).map expRadixToPure=pathASecondSlackPureMemoNode43.value := by
    unfold pathASecondSlackCofactorPoly
    rw [List.map_map,F,List.map_id]
  rw [expRadixNormalize_map,expRadixNormalize_map,pathASecondSlackSelectedPure_map]
  unfold pathASecondSlackCofactorFullNormPhases
  rw [expRadixNonconstant_map,expRadixNormalize_map,sepRadixFastPSDPolyStepN_map,E]
  exact pathASecondSlackCofactorPureSelected_exact
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.FivePathAOriginalNormalizedPolynomialV1.SecondSlack
open Matrix MvPolynomial Astra2.FivePathAOriginalNormalizedPolynomialV1 Astra2.BenzenoidScalarCertificate
open scoped BigOperators
lemma normalizedGap_on_psd (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(h:v 1*v 2=v 17+(v 3)^2):
    expRadixGap 10 v θ pathASecondSlackCofactorFullNormPhases=expRadixGap 10 v θ pathASecondSlackCofactorPoly := by
  rw [pathASecondSlackCofactorFullNormPhases,expRadixNonconstant_gap _ _ _ _ (by decide)]
  unfold expRadixGap
  rw [expRadixNormalize_eval,expRadixNormalize_eval]
  have E (φ:Fin 7→ℝ):
      expRadixSum 10 v φ (sepRadixFastPSDPolyStepN 19 1 2 3 17 pathASecondSlackCofactorPoly)=
      expRadixSum 10 v φ pathASecondSlackCofactorPoly := by
    exact sepRadixFastPSDPolyStepN_eval 10 v φ (1:Fin 19) 2 3 17
      (by decide) (by decide) (by decide) (by decide) (by decide) h pathASecondSlackCofactorPoly
  rw [E,E]
lemma selectedRadix_real : ∀ r∈pathASecondSlackCofactorFullSelectedRadix,
    (expRadixRaw 19 7 10 r).coeff.im=0 := by
  decide +kernel
lemma selectedRadix_clean : ∀ r∈pathASecondSlackCofactorFullSelectedRadix,
    cleanTerm (expRadixRaw 19 7 10 r).key := by
  decide +kernel
noncomputable def expectedReducedPoly (θ:Fin 7→ℝ):MvPolynomial (Fin 19) ℝ :=
  (pathASecondSlackCofactorFullSelectedRadix.map fun r=>
    let a:=expRadixRaw 19 7 10 r;expectedTerm θ ((a.coeff.re:ℤ):ℚ) a.key).sum
lemma expectedReducedPoly_eval (v:Fin 19→ℝ)(θ:Fin 7→ℝ):
    MvPolynomial.eval v (expectedReducedPoly θ)=(expRadixGap 10 v θ pathASecondSlackCofactorFullNormPhases).re := by
  rw [←pathACofactor10RadixGap_normalize v θ pathASecondSlackCofactorFullNormPhases,
    ←pathASecondSlackCofactorFullSelected_exact,pathACofactor10RadixGap_normalize,pathACofactor10RadixRawGap]
  rw [expRawGap_re_eq _ _ _ (by
    intro a ha
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp ha
    exact selectedRadix_real r hr)]
  unfold expectedReducedPoly expRawGapSum
  simp only [map_list_sum,List.map_map]
  congr 1
  apply List.map_congr_left
  intro r hr
  rw [Function.comp_apply,Function.comp_apply,expectedTerm_eval,expRawGapTerm,Rat.cast_intCast]
lemma expectedReducedPoly_norm (v:Fin 19→ℝ)(θ:Fin 7→ℝ):
    normLinear v (expectedReducedPoly θ)=MvPolynomial.eval v (expectedReducedPoly θ) := by
  unfold expectedReducedPoly
  simp only [map_list_sum,List.map_map]
  congr 1
  apply List.map_congr_left
  intro r hr
  rw [Function.comp_apply,Function.comp_apply,
    normLinear_expectedTerm_of_clean v θ _ _ (selectedRadix_clean r hr),expectedTerm_eval]
end Astra2.FivePathAOriginalNormalizedPolynomialV1.SecondSlack
end

section
namespace Astra2.FivePathAOriginalNormalizedPolynomialV1
open Matrix MvPolynomial
open scoped BigOperators
noncomputable def polyRealPart (P:MvPolynomial (Fin 19) ℂ):MvPolynomial (Fin 19) ℝ :=
  ∑ e∈P.support,monomial e (P.coeff e).re
theorem eval_polyRealPart (v:Fin 19→ℝ)(P:MvPolynomial (Fin 19) ℂ):
    MvPolynomial.eval v (polyRealPart P)=(MvPolynomial.eval (fun i=>(v i:ℂ)) P).re := by
  classical
  rw [polyRealPart,map_sum,MvPolynomial.eval_eq' (fun i=>(v i:ℂ)) P,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [eval_monomial,Finsupp.prod_fintype e (fun i n=>v i^n) (fun _=>pow_zero _)]
  have H : (∏ i,(v i:ℂ)^e i)=((∏ i,v i^e i:ℝ):ℂ) := by
    push_cast
    rfl
  rw [Complex.mul_re,H]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
lemma polyRealPart_add (P Q:MvPolynomial (Fin 19) ℂ):
    polyRealPart (P+Q)=polyRealPart P+polyRealPart Q := by
  apply MvPolynomial.funext
  intro v
  rw [map_add,eval_polyRealPart,eval_polyRealPart,eval_polyRealPart,map_add,Complex.add_re]
lemma polyRealPart_sub (P Q:MvPolynomial (Fin 19) ℂ):
    polyRealPart (P-Q)=polyRealPart P-polyRealPart Q := by
  apply MvPolynomial.funext
  intro v
  rw [map_sub,eval_polyRealPart,eval_polyRealPart,eval_polyRealPart,map_sub,Complex.sub_re]
lemma polyRealPart_mul_X (P:MvPolynomial (Fin 19) ℂ)(i:Fin 19):
    polyRealPart (P*X i)=polyRealPart P*X i := by
  apply MvPolynomial.funext
  intro v
  rw [map_mul,eval_polyRealPart,eval_polyRealPart,map_mul,MvPolynomial.eval_X,
    MvPolynomial.eval_X,Complex.mul_re]
  simp
lemma polyRealPart_mul_Xpow (P:MvPolynomial (Fin 19) ℂ)(i:Fin 19)(n:ℕ):
    polyRealPart (P*(X i)^n)=polyRealPart P*(X i)^n := by
  induction n with
  | zero=>simp
  | succ n ih=>rw [pow_succ,←mul_assoc,polyRealPart_mul_X,ih,mul_assoc,pow_succ]

noncomputable def polyMatrix (φ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 19) ℂ):=
  fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 19);let d (k:Fin 19):MvPolynomial (Fin 19) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 19) ℂ:=C (Complex.exp ((((s:ℝ)*φ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1+d 8|8=>1+d 5|9=>1+d 7+d 11|10=>1+d 9+d 14|11=>1+d 12+d 15|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,8),(1,5),(1,6),(2,3),(2,4),(2,11),(3,9),(4,7),(4,10)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,8=>-(I*(d 6*e 1))|6,9=>d 7*e 2|7,8=>x*e 3|7,10=>-(d 10*e 4)|9,11=>-(I*(d 13*e 5))|10,11=>-(I*(d 16*e 6))|_,_=>0
lemma polyMatrix_eval (v:Fin 19→ℝ)(φ:Fin 7→ℝ):
    (polyMatrix φ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))=Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2.compactMatrix v φ := by
  ext i j
  simp only [Matrix.map_apply,polyMatrix,Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2.compactMatrix]
  split <;> simp_all
  all_goals split <;> simp_all
  all_goals split <;> simp_all
noncomputable def gap (φ:Fin 7→ℝ):MvPolynomial (Fin 19) ℂ:=(polyMatrix 0).det-(polyMatrix φ).det
noncomputable def realGap (φ:Fin 7→ℝ):MvPolynomial (Fin 19) ℝ := polyRealPart (gap φ)
lemma gap_eval (v:Fin 19→ℝ)(φ:Fin 7→ℝ):
    (MvPolynomial.eval (fun i=>(v i:ℂ)) (gap φ)).re=
    (Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2.compactMatrix v 0).det.re-(Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2.compactMatrix v φ).det.re := by
  rw [gap,map_sub,RingHom.map_det,RingHom.map_det]
  change (((polyMatrix 0).map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det-
    ((polyMatrix φ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det).re=_
  rw [polyMatrix_eval,polyMatrix_eval,Complex.sub_re]
lemma normLinear_realGap_sum (v:Fin 19→ℝ)(φ:Fin 7→ℝ):
    normLinear v (realGap φ)=∑ e∈(gap φ).support,((gap φ).coeff e).re*normWeight v e := by
  rw [realGap,polyRealPart,map_sum]
  simp only [normLinear_monomial]
def NormalizedGapClaim : Prop :=
  ∀ (v:Fin 19→ℝ)(φ:Fin 7→ℝ),(∀ i,0≤v i)→
    (∀ p∈([(1,3),(2,3),(4,6),(5,6),(8,10),(9,10),(11,13),(12,13),(14,16),(15,16)]:List (Fin 19×Fin 19)),(v p.2)^2≤v p.1)→
    (∀ i,i≠0→v i≤((((if i=3∨i=10 then (1:ℚ)/2 else 1):ℚ)):ℝ))→
    0≤normLinear v (realGap φ)
theorem original_scalar_of_normalized_gap (h:NormalizedGapClaim) : Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2.H1 := by
  intro v φ hn hl hc h0 h1
  change (Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2.compactMatrix v φ).det.re≤(Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2.compactMatrix v 0).det.re
  have E := normalized_eval_eq (gap φ) v h0 h1
  rw [gap_eval,←normLinear_realGap_sum] at E
  have G:=h v φ hn hl hc
  linarith only [E,G]
end Astra2.FivePathAOriginalNormalizedPolynomialV1
end

section
namespace Astra2.BenzenoidTwoDiagonalCofactor
open Matrix
variable {R : Type*} [CommRing R] {n : ℕ}
def diagUnit (i:Fin n) : Fin n→R := fun j=>if j=i then 1 else 0
def diagonalBump (A:Matrix (Fin n) (Fin n) R)(i:Fin n)(x:R) : Matrix (Fin n) (Fin n) R :=
  A.updateRow i (A i + x • diagUnit i)
def unitRow (A:Matrix (Fin n) (Fin n) R)(i:Fin n) : Matrix (Fin n) (Fin n) R :=
  A.updateRow i (diagUnit i)
lemma det_diagonalBump (A:Matrix (Fin n) (Fin n) R)(i:Fin n)(x:R) :
    (diagonalBump A i x).det=A.det+x*(unitRow A i).det := by
  rw [diagonalBump,Matrix.det_updateRow_add,Matrix.updateRow_eq_self,Matrix.det_updateRow_smul]
  rfl
lemma unitRow_diagonalBump_comm (A:Matrix (Fin n) (Fin n) R)(i j:Fin n)(h:i≠j)(x:R) :
    unitRow (diagonalBump A i x) j=diagonalBump (unitRow A j) i x := by
  ext r c
  by_cases hr:r=i
  · subst r
    simp [unitRow,diagonalBump,Matrix.updateRow_apply,h,Ne.symm h]
  · by_cases hrj:r=j
    · subst r
      simp [unitRow,diagonalBump,Matrix.updateRow_apply,h,Ne.symm h]
    · simp [unitRow,diagonalBump,Matrix.updateRow_apply,hr,hrj]
/-- Exact two-diagonal perturbation: the mixed coefficient is the
determinant with the two corresponding rows replaced by unit rows. -/
theorem det_two_diagonal_bumps (A:Matrix (Fin n) (Fin n) R)(i j:Fin n)(h:i≠j)(x y:R) :
    (diagonalBump (diagonalBump A i x) j y).det=
      A.det+x*(unitRow A i).det+y*(unitRow A j).det+x*y*(unitRow (unitRow A j) i).det := by
  rw [det_diagonalBump,det_diagonalBump,unitRow_diagonalBump_comm A i j h x,det_diagonalBump]
  ring
end Astra2.BenzenoidTwoDiagonalCofactor
end

section
namespace Astra2.FivePathAOriginalNormalizedPolynomialV1.SecondSlack
open Matrix MvPolynomial Astra2.FivePathAOriginalNormalizedPolynomialV1 Astra2.BenzenoidTwoDiagonalCofactor
/-- Removing the two exact original diagonal magnitude summands at
rows seven and ten leaves all other physical entries unchanged. -/
noncomputable def baseMatrix (φ:Fin 7→ℝ):Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 19) ℂ) :=
  fun i j=>let I:=C Complex.I;let x:=I*X (0:Fin 19);let d (k:Fin 19):MvPolynomial (Fin 19) ℂ:=X 0^2*X k;let s:ℤ:=if i<j then 1 else -1;let e (k:Fin 7):MvPolynomial (Fin 19) ℂ:=C (Complex.exp ((((s:ℝ)*φ k:ℝ):ℂ)*Complex.I));if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 2+d 7|7=>1|8=>1+d 5|9=>1+d 7+d 11|10=>1+d 14|11=>1+d 12+d 15|_=>1) else if (min i j,max i j)∈([(0,1),(0,3),(0,8),(1,5),(1,6),(2,3),(2,4),(2,11),(3,9),(4,7),(4,10)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>-(d 3*e 0)|5,8=>-(I*(d 6*e 1))|6,9=>d 7*e 2|7,8=>x*e 3|7,10=>-(d 10*e 4)|9,11=>-(I*(d 13*e 5))|10,11=>-(I*(d 16*e 6))|_,_=>0
theorem polyMatrix_secondSlack_bumps (φ:Fin 7→ℝ):
    polyMatrix φ=diagonalBump (diagonalBump (baseMatrix φ) 7 (X 0^2*X 8)) 10 (X 0^2*X 9) := by
  apply Matrix.ext
  intro i j
  by_cases a:i=7
  · subst i
    by_cases b:j=7
    · subst j
      simp [polyMatrix,baseMatrix,diagonalBump,diagUnit,Matrix.updateRow_apply]
      all_goals ring
    · simp [polyMatrix,baseMatrix,diagonalBump,diagUnit,Matrix.updateRow_apply,b,Ne.symm b] <;> rfl
  · by_cases c:i=10
    · subst i
      by_cases d:j=10
      · subst j
        simp [polyMatrix,baseMatrix,diagonalBump,diagUnit,Matrix.updateRow_apply]
        all_goals ring
      · simp [polyMatrix,baseMatrix,diagonalBump,diagUnit,Matrix.updateRow_apply,d,Ne.symm d] <;> rfl
    · have h5 : i.val≠7 := fun h=>a (Fin.ext h)
      have h6 : i.val≠10 := fun h=>c (Fin.ext h)
      have E : polyMatrix φ i j=baseMatrix φ i j := by
        simp only [polyMatrix,baseMatrix]
        split
        · split <;> simp_all
        · rfl
      simpa [diagonalBump,Matrix.updateRow_apply,a,c] using E
theorem polyMatrix_det (φ:Fin 7→ℝ):
    (polyMatrix φ).det=(baseMatrix φ).det+
      (X 0^2*X 8)*(unitRow (baseMatrix φ) 7).det+
      (X 0^2*X 9)*(unitRow (baseMatrix φ) 10).det+
      (X 0^2*X 8)*(X 0^2*X 9)*(unitRow (unitRow (baseMatrix φ) 10) 7).det := by
  rw [polyMatrix_secondSlack_bumps,det_two_diagonal_bumps _ 7 10 (by decide)]
end Astra2.FivePathAOriginalNormalizedPolynomialV1.SecondSlack
end

section
namespace Astra2.FivePathAOriginalNormalizedPolynomialV1.SecondSlack
open Matrix MvPolynomial Astra2.FivePathAOriginalNormalizedPolynomialV1 Astra2.BenzenoidTwoDiagonalCofactor
noncomputable def minor (θ:Fin 7→ℝ):
    Matrix (Fin 10) (Fin 10) (MvPolynomial (Fin 19) ℂ) :=
  (polyMatrix θ).submatrix ![0,1,2,3,4,5,6,8,9,11] ![0,1,2,3,4,5,6,8,9,11]
lemma base_minor (θ:Fin 7→ℝ):
    (baseMatrix θ).submatrix ![0,1,2,3,4,5,6,8,9,11] ![0,1,2,3,4,5,6,8,9,11]=
    minor θ := by
  unfold minor
  rw [polyMatrix_secondSlack_bumps]
  ext i j
  have ha : (![0,1,2,3,4,5,6,8,9,11]:Fin 10→Fin 12) i≠7 := by fin_cases i <;> decide
  have hb : (![0,1,2,3,4,5,6,8,9,11]:Fin 10→Fin 12) i≠10 := by fin_cases i <;> decide
  simp [Matrix.submatrix_apply,diagonalBump,Matrix.updateRow_apply,ha,hb]
end Astra2.FivePathAOriginalNormalizedPolynomialV1.SecondSlack
end

section
namespace Astra2.FivePathAOriginalNormalizedPolynomialV1.SecondSlack
open MvPolynomial Astra2.FivePathAOriginalNormalizedPolynomialV1
open scoped BigOperators
def zeroSlack (v:Fin 19→ℝ)(i:Fin 19):ℝ := if i=18 then 0 else v i
noncomputable def zeroPairSub (i:Fin 19):MvPolynomial (Fin 19) ℝ :=
  if i=8∨i=9∨i=18 then 0 else X i
noncomputable def zeroPairSpecialize : MvPolynomial (Fin 19) ℝ→+*MvPolynomial (Fin 19) ℝ :=
  MvPolynomial.eval₂Hom C zeroPairSub
lemma zeroPairSpecialize_monomial_clean (e:Fin 19→₀ℕ)(c:ℝ)
    (h1:e 8=0)(h2:e 9=0)(h15:e 18=0) :
    zeroPairSpecialize (monomial e c)=monomial e c := by
  change MvPolynomial.eval₂ C zeroPairSub (monomial e c)=_
  rw [MvPolynomial.eval₂_monomial,monomial_eq]
  rw [Finsupp.prod_fintype e (fun i n=>(zeroPairSub i)^n) (fun _=>pow_zero _),
      Finsupp.prod_fintype e (fun i n=>(X i:MvPolynomial (Fin 19) ℝ)^n) (fun _=>pow_zero _)]
  refine congrArg (fun z : MvPolynomial (Fin 19) ℝ => C c * z) ?_
  apply Finset.prod_congr rfl
  intro i hi
  by_cases a:i=8
  · subst i; simp [h1]
  by_cases b:i=9
  · subst i; simp [h2]
  by_cases c:i=18
  · subst i; simp [h15]
  · simp [zeroPairSub,a,b,c]
lemma zeroPairSpecialize_monomial_dirty (e:Fin 19→₀ℕ)(c:ℝ)
    (i:Fin 19)(hi:i=8∨i=9∨i=18)(he:e i≠0) :
    zeroPairSpecialize (monomial e c)=0 := by
  change MvPolynomial.eval₂ C zeroPairSub (monomial e c)=0
  rw [MvPolynomial.eval₂_monomial,Finsupp.prod_fintype e (fun j n=>(zeroPairSub j)^n) (fun _=>pow_zero _)]
  have Z : (∏ j, (zeroPairSub j)^e j)=0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zeroPairSub,hi,zero_pow he])
  rw [Z,mul_zero]
lemma zeroPairSpecialize_monomial (e:Fin 19→₀ℕ)(c:ℝ):
    zeroPairSpecialize (monomial e c)=if e 8=0∧e 9=0∧e 18=0 then monomial e c else 0 := by
  by_cases h1:e 8=0
  · by_cases h2:e 9=0
    · by_cases h15:e 18=0
      · simp [h1,h2,h15,zeroPairSpecialize_monomial_clean e c h1 h2 h15]
      · simp [h1,h2,h15,zeroPairSpecialize_monomial_dirty e c 18 (by decide) h15]
    · simp [h1,h2,zeroPairSpecialize_monomial_dirty e c 9 (by decide) h2]
  · simp [h1,zeroPairSpecialize_monomial_dirty e c 8 (by decide) h1]
lemma normWeight_zeroSlack_invariant (v:Fin 19→ℝ)(e:Fin 19→₀ℕ)
    (h15:e 18=0)(h12:min (e 8) (e 9)=0) :
    normWeight (zeroSlack v) e=normWeight v e := by
  have E : (∏ i,(zeroSlack v i)^(e i-take e i))=
      ∏ i,v i^(e i-take e i) := by
    apply Finset.prod_congr rfl
    intro i hi
    by_cases h:i=18
    · subst i; simp [h15]
    · simp [zeroSlack,h]
  unfold normWeight
  rw [E]
  simp [zeroSlack,h12]
theorem normLinear_zeroPair_zeroSlack (v:Fin 19→ℝ)(P:MvPolynomial (Fin 19) ℝ):
    normLinear (zeroSlack v) (zeroPairSpecialize P)=normLinear v (zeroPairSpecialize P) := by
  conv_lhs=>rw [P.as_sum]
  conv_rhs=>rw [P.as_sum]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [zeroPairSpecialize_monomial]
  by_cases h:e 8=0∧e 9=0∧e 18=0
  · rw [if_pos h,normLinear_monomial,normLinear_monomial,
      normWeight_zeroSlack_invariant v e h.2.2 (by simp [h.1,h.2.1])]
  · simp [h]
lemma normLinear_zeroPair_single_zeroSlack (v:Fin 19→ℝ)(P:MvPolynomial (Fin 19) ℝ)
    (j:Fin 19)(hj:j=8∨j=9):
    normLinear (zeroSlack v) (zeroPairSpecialize P*X j)=
      normLinear v (zeroPairSpecialize P*X j) := by
  conv_lhs=>rw [P.as_sum]
  conv_rhs=>rw [P.as_sum]
  simp only [map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e he
  rw [zeroPairSpecialize_monomial]
  by_cases h:e 8=0∧e 9=0∧e 18=0
  · rw [if_pos h]
    unfold X
    rw [monomial_mul,mul_one,normLinear_monomial,normLinear_monomial]
    congr 1
    apply normWeight_zeroSlack_invariant
    · rcases hj with rfl|rfl <;> simp [Finsupp.add_apply,Finsupp.single_apply,h.2.2]
    · rcases hj with rfl|rfl <;> simp [Finsupp.add_apply,Finsupp.single_apply,h.1,h.2.1]
  · simp [h]
lemma normLinear_mul_X0pow (v:Fin 19→ℝ)(P:MvPolynomial (Fin 19) ℝ)(n:ℕ) :
    normLinear v (P*(X 0)^n)=normLinear v P*(v 0)^n := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [pow_succ,←mul_assoc,normLinear_mul_free v _ 0 (by decide) (by decide)
      (by decide) (by decide),ih,pow_succ,mul_assoc]
/-- Exact normalized residual for a mixed diagonal cofactor, whenever the
four entries of the bilinear expansion are free of the selected pair. -/
theorem normLinear_bilinear_cofactor_diffSlack (v:Fin 19→ℝ)(A B C D:MvPolynomial (Fin 19) ℝ) :
    let Q:=zeroPairSpecialize A+
      (zeroPairSpecialize B*X 8)*(X 0)^2+
      (zeroPairSpecialize C*X 9)*(X 0)^2+
      ((zeroPairSpecialize D*(X 0)^4)*X 8)*X 9
    normLinear v Q-normLinear (zeroSlack v) Q=
      normLinear v (zeroPairSpecialize D)*(v 0)^4*v 18 := by
  dsimp only
  simp only [map_add,normLinear_mul_X0pow,normLinear_mul_pair_8_9,
    normLinear_zeroPair_zeroSlack,normLinear_zeroPair_single_zeroSlack _ _ 8 (by decide),
    normLinear_zeroPair_single_zeroSlack _ _ 9 (by decide)]
  have Z0 : zeroSlack v 0=v 0 := rfl
  have Z3 : zeroSlack v 10=v 10 := rfl
  have Z15 : zeroSlack v 18=0 := rfl
  rw [Z0,Z3,Z15]
  ring
def zeroPairVals (v:Fin 19→ℝ)(i:Fin 19):ℝ := if i=8∨i=9∨i=18 then 0 else v i
theorem eval_zeroPairSpecialize (v:Fin 19→ℝ)(P:MvPolynomial (Fin 19) ℝ):
    MvPolynomial.eval v (zeroPairSpecialize P)=MvPolynomial.eval (zeroPairVals v) P := by
  rw [zeroPairSpecialize,MvPolynomial.map_eval₂Hom]
  have C0 : (MvPolynomial.eval v).comp (C : ℝ→+* MvPolynomial (Fin 19) ℝ)=RingHom.id ℝ := by
    ext x; simp
  rw [C0]
  change MvPolynomial.eval (fun i=>MvPolynomial.eval v (zeroPairSub i)) P=_
  have E : (fun i=>MvPolynomial.eval v (zeroPairSub i))=zeroPairVals v := by
    funext i
    by_cases h : i=8∨i=9∨i=18 <;> simp [zeroPairSub,zeroPairVals,h]
  rw [E]
end Astra2.FivePathAOriginalNormalizedPolynomialV1.SecondSlack
end

section
namespace Astra2.FivePathAOriginalNormalizedPolynomialV1.SecondSlack
open Matrix MvPolynomial Astra2.FivePathAOriginalNormalizedPolynomialV1 Astra2.BenzenoidTwoDiagonalCofactor
/-- Removing the two selected diagonal summands produces a matrix
independent of the two paired magnitudes and selected determinant sector. -/
theorem baseMatrix_eval_zeroPair (v:Fin 19→ℝ)(θ:Fin 7→ℝ):
    (baseMatrix θ).map (MvPolynomial.eval (fun i=>(zeroPairVals v i:ℂ)))=
      (baseMatrix θ).map (MvPolynomial.eval (fun i=>(v i:ℂ))) := by
  ext i j
  change MvPolynomial.eval (fun k=>(zeroPairVals v k:ℂ)) (baseMatrix θ i j)=
    MvPolynomial.eval (fun k=>(v k:ℂ)) (baseMatrix θ i j)
  simp only [baseMatrix]
  split <;> simp_all [zeroPairVals]
  all_goals split <;> simp_all [zeroPairVals]
  all_goals split <;> simp_all [zeroPairVals]
lemma map_unitRow_cofactor {R S:Type*} [CommRing R] [CommRing S]
    (f:R→+*S){n:ℕ}(A:Matrix (Fin n) (Fin n) R)(i:Fin n):
    (unitRow A i).map f=unitRow (A.map f) i := by
  ext r c
  by_cases hr:r=i
  · subst r
    simp [unitRow,diagUnit,Matrix.map_apply,Matrix.updateRow_apply]
  · simp [unitRow,Matrix.map_apply,Matrix.updateRow_apply,hr]
lemma eval_polyRealPart_det_gap (v:Fin 19→ℝ)
    (A B:Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 19) ℂ)):
    MvPolynomial.eval v (polyRealPart (A.det-B.det))=
      ((A.map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det -
        (B.map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det).re := by
  rw [eval_polyRealPart,map_sub,RingHom.map_det,RingHom.map_det]
  rfl
lemma zeroPairSpecialize_realDetGap (A B:Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 19) ℂ))
    (hA:∀v:Fin 19→ℝ,(A.map (MvPolynomial.eval (fun i=>(zeroPairVals v i:ℂ))))=
      A.map (MvPolynomial.eval (fun i=>(v i:ℂ))))
    (hB:∀v:Fin 19→ℝ,(B.map (MvPolynomial.eval (fun i=>(zeroPairVals v i:ℂ))))=
      B.map (MvPolynomial.eval (fun i=>(v i:ℂ)))) :
    zeroPairSpecialize (polyRealPart (A.det-B.det))=polyRealPart (A.det-B.det) := by
  apply MvPolynomial.funext
  intro v
  rw [eval_zeroPairSpecialize,eval_polyRealPart_det_gap,eval_polyRealPart_det_gap,hA v,hB v]
end Astra2.FivePathAOriginalNormalizedPolynomialV1.SecondSlack
end

section
namespace Astra2.FivePathAOriginalNormalizedPolynomialV1.SecondSlack
open Matrix MvPolynomial Astra2.FivePathAOriginalNormalizedPolynomialV1 Astra2.BenzenoidTwoDiagonalCofactor
noncomputable def rowChoice (j:Fin 4)
    (A:Matrix (Fin 12) (Fin 12) (MvPolynomial (Fin 19) ℂ)) :=
  if j=0 then A else if j=1 then unitRow A 7 else if j=2 then unitRow A 10
    else unitRow (unitRow A 10) 7
noncomputable def coefficient (θ:Fin 7→ℝ)(j:Fin 4) :
    MvPolynomial (Fin 19) ℝ :=
  polyRealPart ((rowChoice j (baseMatrix 0)).det-
    (rowChoice j (baseMatrix θ)).det)
lemma rowChoice_map_zeroPair (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(j:Fin 4):
    (rowChoice j (baseMatrix θ)).map (MvPolynomial.eval (fun i=>(zeroPairVals v i:ℂ)))=
    (rowChoice j (baseMatrix θ)).map (MvPolynomial.eval (fun i=>(v i:ℂ))) := by
  unfold rowChoice
  split
  · exact baseMatrix_eval_zeroPair v θ
  · split
    · simp only [map_unitRow_cofactor,baseMatrix_eval_zeroPair]
    · split <;> simp only [map_unitRow_cofactor,baseMatrix_eval_zeroPair]
lemma coefficient_specialize (θ:Fin 7→ℝ)(j:Fin 4):
    zeroPairSpecialize (coefficient θ j)=coefficient θ j := by
  exact zeroPairSpecialize_realDetGap _ _ (fun v=>rowChoice_map_zeroPair v 0 j)
    (fun v=>rowChoice_map_zeroPair v θ j)
end Astra2.FivePathAOriginalNormalizedPolynomialV1.SecondSlack
end

section
namespace Astra2.BenzenoidTwoDiagonalCofactor
open Matrix
open scoped BigOperators
variable {R : Type*} [CommRing R]
lemma det_unitRow_minor {n:ℕ}(A:Matrix (Fin (n+1)) (Fin (n+1)) R)(i:Fin (n+1)):
    (unitRow A i).det=(A.submatrix i.succAbove i.succAbove).det := by
  have E : (unitRow A i).submatrix i.succAbove i.succAbove=
      A.submatrix i.succAbove i.succAbove := by
    ext r c
    simp [unitRow,Matrix.submatrix_apply,Matrix.updateRow_apply,Fin.succAbove_ne]
  rw [Matrix.det_succ_row _ i,Finset.sum_eq_single i]
  · have S : (-1:R)^(i.val+i.val)=1 := by
      rw [←two_mul,pow_mul]
      norm_num
    simp [unitRow,diagUnit,S,E]
  · intro j hj hji
    simp [unitRow,diagUnit,hji]
  · simp
theorem det_sector15_unitRows_minor (A:Matrix (Fin 12) (Fin 12) R):
    (unitRow (unitRow A 7) 5).det=
      (A.submatrix ![0,1,2,3,4,6,8,9,10,11] ![0,1,2,3,4,6,8,9,10,11]).det := by
  rw [det_unitRow_minor]
  have E : (unitRow A 7).submatrix (5:Fin 12).succAbove (5:Fin 12).succAbove=
    unitRow (A.submatrix (5:Fin 12).succAbove (5:Fin 12).succAbove) (6:Fin 11) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [E,det_unitRow_minor]
  have F : (A.submatrix (5:Fin 12).succAbove (5:Fin 12).succAbove).submatrix
      (6:Fin 11).succAbove (6:Fin 11).succAbove=
      A.submatrix ![0,1,2,3,4,6,8,9,10,11] ![0,1,2,3,4,6,8,9,10,11] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [F]
end Astra2.BenzenoidTwoDiagonalCofactor
end

section
namespace Astra2.BenzenoidTwoDiagonalCofactor
open Matrix
open scoped BigOperators
variable {R : Type*} [CommRing R]

theorem det_five_paths_first_slack_unitRows_minor (A:Matrix (Fin 12) (Fin 12) R):
    (unitRow (unitRow A 6) 5).det=(A.submatrix ![0,1,2,3,4,7,8,9,10,11] ![0,1,2,3,4,7,8,9,10,11]).det := by
  rw [det_unitRow_minor]
  have E : (unitRow A 6).submatrix (5:Fin 12).succAbove (5:Fin 12).succAbove=
    unitRow (A.submatrix (5:Fin 12).succAbove (5:Fin 12).succAbove) (5:Fin 11) := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  rw [E,det_unitRow_minor]
  have F : (A.submatrix (5:Fin 12).succAbove (5:Fin 12).succAbove).submatrix
      (5:Fin 11).succAbove (5:Fin 11).succAbove=A.submatrix ![0,1,2,3,4,7,8,9,10,11] ![0,1,2,3,4,7,8,9,10,11] := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  rw [F]

theorem det_five_pathA_second_slack_unitRows_minor (A:Matrix (Fin 12) (Fin 12) R):
    (unitRow (unitRow A 10) 7).det=(A.submatrix ![0,1,2,3,4,5,6,8,9,11] ![0,1,2,3,4,5,6,8,9,11]).det := by
  rw [det_unitRow_minor]
  have E : (unitRow A 10).submatrix (7:Fin 12).succAbove (7:Fin 12).succAbove=
    unitRow (A.submatrix (7:Fin 12).succAbove (7:Fin 12).succAbove) (9:Fin 11) := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  rw [E,det_unitRow_minor]
  have F : (A.submatrix (7:Fin 12).succAbove (7:Fin 12).succAbove).submatrix
      (9:Fin 11).succAbove (9:Fin 11).succAbove=A.submatrix ![0,1,2,3,4,5,6,8,9,11] ![0,1,2,3,4,5,6,8,9,11] := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  rw [F]

theorem det_five_pathB_second_slack_unitRows_minor (A:Matrix (Fin 12) (Fin 12) R):
    (unitRow (unitRow A 11) 10).det=(A.submatrix ![0,1,2,3,4,5,6,7,8,9] ![0,1,2,3,4,5,6,7,8,9]).det := by
  rw [det_unitRow_minor]
  have E : (unitRow A 11).submatrix (10:Fin 12).succAbove (10:Fin 12).succAbove=
    unitRow (A.submatrix (10:Fin 12).succAbove (10:Fin 12).succAbove) (10:Fin 11) := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  rw [E,det_unitRow_minor]
  have F : (A.submatrix (10:Fin 12).succAbove (10:Fin 12).succAbove).submatrix
      (10:Fin 11).succAbove (10:Fin 11).succAbove=A.submatrix ![0,1,2,3,4,5,6,7,8,9] ![0,1,2,3,4,5,6,7,8,9] := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  rw [F]

end Astra2.BenzenoidTwoDiagonalCofactor
end

section
namespace Astra2.FivePathAOriginalNormalizedPolynomialV1.SecondSlack
open Matrix MvPolynomial Astra2.FivePathAOriginalNormalizedPolynomialV1 Astra2.BenzenoidTwoDiagonalCofactor
theorem coefficient_three_minor (θ:Fin 7→ℝ):
    coefficient θ 3=polyRealPart ((minor 0).det-(minor θ).det) := by
  change polyRealPart ((unitRow (unitRow (baseMatrix 0) 10) 7).det-
    (unitRow (unitRow (baseMatrix θ) 10) 7).det)=_
  rw [det_five_pathA_second_slack_unitRows_minor,det_five_pathA_second_slack_unitRows_minor,base_minor,base_minor]
end Astra2.FivePathAOriginalNormalizedPolynomialV1.SecondSlack
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators
lemma fivePathAOriginalRawAnalyticTerm00 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 1 1066 (0) (1))=((0:ℂ)+(1:ℂ)*Complex.I)*((v 0:ℝ):ℂ)*phase (-φ 3) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm01 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 1 1093 (0) (1))=((0:ℂ)+(1:ℂ)*Complex.I)*((v 0:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm02 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 1 1120 (0) (1))=((0:ℂ)+(1:ℂ)*Complex.I)*((v 0:ℝ):ℂ)*phase (φ 3) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm03 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 34 1093 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 1:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm04 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 1026 1093 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 2:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm05 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 32770 1092 (-1) (0))=((-1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 3:ℝ):ℂ)*phase (-φ 0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators
lemma fivePathAOriginalRawAnalyticTerm06 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 32770 1094 (-1) (0))=((-1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 3:ℝ):ℂ)*phase (φ 0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm07 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 1048578 1093 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 4:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm08 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 33554434 1093 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 5:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm09 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 1073741826 1090 (0) (-1))=((0:ℂ)+(-1:ℂ)*Complex.I)*((v 0^2*v 6:ℝ):ℂ)*phase (-φ 1) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm10 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 1073741826 1096 (0) (-1))=((0:ℂ)+(-1:ℂ)*Complex.I)*((v 0^2*v 6:ℝ):ℂ)*phase (φ 1) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm11 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 34359738370 1084 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 7:ℝ):ℂ)*phase (-φ 2) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators
lemma fivePathAOriginalRawAnalyticTerm12 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 34359738370 1093 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 7:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm13 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 34359738370 1102 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 7:ℝ):ℂ)*phase (φ 2) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm14 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 1099511627778 1093 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 8:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm15 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 35184372088834 1093 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 9:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm16 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 1125899906842626 1012 (-1) (0))=((-1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 10:ℝ):ℂ)*phase (-φ 4) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm17 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 1125899906842626 1174 (-1) (0))=((-1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 10:ℝ):ℂ)*phase (φ 4) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators
lemma fivePathAOriginalRawAnalyticTerm18 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 36028797018963970 1093 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 11:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm19 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 1152921504606846978 1093 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 12:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm20 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 36893488147419103234 850 (0) (-1))=((0:ℂ)+(-1:ℂ)*Complex.I)*((v 0^2*v 13:ℝ):ℂ)*phase (-φ 5) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm21 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 36893488147419103234 1336 (0) (-1))=((0:ℂ)+(-1:ℂ)*Complex.I)*((v 0^2*v 13:ℝ):ℂ)*phase (φ 5) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm22 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 1180591620717411303426 1093 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 14:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm23 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 37778931862957161709570 1093 (1) (0))=((1:ℂ)+(0:ℂ)*Complex.I)*((v 0^2*v 15:ℝ):ℂ)*phase (0) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators
lemma fivePathAOriginalRawAnalyticTerm24 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 1208925819614629174706178 364 (0) (-1))=((0:ℂ)+(-1:ℂ)*Complex.I)*((v 0^2*v 16:ℝ):ℂ)*phase (-φ 6) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
lemma fivePathAOriginalRawAnalyticTerm25 (v : Fin 19→ℝ) (φ : Fin 7→ℝ) :
    expRawEval v φ (fivePathARawPacked 1208925819614629174706178 1822 (0) (-1))=((0:ℂ)+(-1:ℂ)*Complex.I)*((v 0^2*v 16:ℝ):ℂ)*phase (φ 6) := by
  norm_num [expRawEval,expGEval,expMono,expAngle,fivePathARawPacked,fivePathAUnpack,Fin.prod_univ_succ,Fin.sum_univ_succ,phase_zero] <;> push_cast <;> simp <;> ring
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder BigOperators
theorem compact_raw_row_0 (v:Fin 19→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 0 j=expRawMatrixEval v φ fivePathAOriginalRaw 0 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathAOriginalRaw,expRawSum,expRawOne_eval,fivePathAOriginalRawAnalyticTerm01,phase] <;> push_cast <;> simp_all <;> ring
theorem compact_raw_row_1 (v:Fin 19→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 1 j=expRawMatrixEval v φ fivePathAOriginalRaw 1 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathAOriginalRaw,expRawSum,expRawOne_eval,fivePathAOriginalRawAnalyticTerm01,phase] <;> push_cast <;> simp_all <;> ring
theorem compact_raw_row_2 (v:Fin 19→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 2 j=expRawMatrixEval v φ fivePathAOriginalRaw 2 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathAOriginalRaw,expRawSum,expRawOne_eval,fivePathAOriginalRawAnalyticTerm01,phase] <;> push_cast <;> simp_all <;> ring
end Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder BigOperators
theorem compact_raw_row_3 (v:Fin 19→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 3 j=expRawMatrixEval v φ fivePathAOriginalRaw 3 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathAOriginalRaw,expRawSum,expRawOne_eval,fivePathAOriginalRawAnalyticTerm01,phase] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder BigOperators
theorem compact_raw_row_4 (v:Fin 19→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 4 j=expRawMatrixEval v φ fivePathAOriginalRaw 4 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathAOriginalRaw,expRawSum,expRawOne_eval,fivePathAOriginalRawAnalyticTerm01,phase] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder BigOperators
theorem compact_raw_row_5 (v:Fin 19→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 5 j=expRawMatrixEval v φ fivePathAOriginalRaw 5 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathAOriginalRaw,expRawSum,expRawOne_eval,fivePathAOriginalRawAnalyticTerm01,fivePathAOriginalRawAnalyticTerm03,fivePathAOriginalRawAnalyticTerm06,fivePathAOriginalRawAnalyticTerm07,fivePathAOriginalRawAnalyticTerm10,phase] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder BigOperators
theorem compact_raw_row_6 (v:Fin 19→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 6 j=expRawMatrixEval v φ fivePathAOriginalRaw 6 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathAOriginalRaw,expRawSum,expRawOne_eval,fivePathAOriginalRawAnalyticTerm01,fivePathAOriginalRawAnalyticTerm04,fivePathAOriginalRawAnalyticTerm05,fivePathAOriginalRawAnalyticTerm12,fivePathAOriginalRawAnalyticTerm13,phase] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder BigOperators
theorem compact_raw_row_7 (v:Fin 19→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 7 j=expRawMatrixEval v φ fivePathAOriginalRaw 7 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathAOriginalRaw,expRawSum,expRawOne_eval,fivePathAOriginalRawAnalyticTerm01,fivePathAOriginalRawAnalyticTerm02,fivePathAOriginalRawAnalyticTerm14,fivePathAOriginalRawAnalyticTerm17,phase] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder BigOperators
theorem compact_raw_row_8 (v:Fin 19→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 8 j=expRawMatrixEval v φ fivePathAOriginalRaw 8 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathAOriginalRaw,expRawSum,expRawOne_eval,fivePathAOriginalRawAnalyticTerm00,fivePathAOriginalRawAnalyticTerm01,fivePathAOriginalRawAnalyticTerm08,fivePathAOriginalRawAnalyticTerm09,phase] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder BigOperators
theorem compact_raw_row_9 (v:Fin 19→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 9 j=expRawMatrixEval v φ fivePathAOriginalRaw 9 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathAOriginalRaw,expRawSum,expRawOne_eval,fivePathAOriginalRawAnalyticTerm01,fivePathAOriginalRawAnalyticTerm11,fivePathAOriginalRawAnalyticTerm12,fivePathAOriginalRawAnalyticTerm18,fivePathAOriginalRawAnalyticTerm21,phase] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder BigOperators
theorem compact_raw_row_10 (v:Fin 19→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 10 j=expRawMatrixEval v φ fivePathAOriginalRaw 10 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathAOriginalRaw,expRawSum,expRawOne_eval,fivePathAOriginalRawAnalyticTerm01,fivePathAOriginalRawAnalyticTerm15,fivePathAOriginalRawAnalyticTerm16,fivePathAOriginalRawAnalyticTerm22,fivePathAOriginalRawAnalyticTerm25,phase] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
open Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder BigOperators
theorem compact_raw_row_11 (v:Fin 19→ℝ) (φ:Fin 7→ℝ) (j:Fin 12) :
    compactMatrix v φ 11 j=expRawMatrixEval v φ fivePathAOriginalRaw 11 j := by
  fin_cases j <;> norm_num [min_def,max_def,Fin.lt_def,Fin.le_def,compactMatrix,expRawMatrixEval,fivePathAOriginalRaw,expRawSum,expRawOne_eval,fivePathAOriginalRawAnalyticTerm01,fivePathAOriginalRawAnalyticTerm19,fivePathAOriginalRawAnalyticTerm20,fivePathAOriginalRawAnalyticTerm23,fivePathAOriginalRawAnalyticTerm24,phase] <;> push_cast <;> (try simp_all) <;> ring
end Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
end

section
namespace Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
open Astra2.BenzenoidScalarCertificate
open Matrix
theorem compact_raw_matrix_eq (v:Fin 19→ℝ)(φ:Fin 7→ℝ):
    compactMatrix v φ=expRawMatrixEval v φ fivePathAOriginalRaw := by
  ext i j
  fin_cases i
  · exact compact_raw_row_0 v φ j
  · exact compact_raw_row_1 v φ j
  · exact compact_raw_row_2 v φ j
  · exact compact_raw_row_3 v φ j
  · exact compact_raw_row_4 v φ j
  · exact compact_raw_row_5 v φ j
  · exact compact_raw_row_6 v φ j
  · exact compact_raw_row_7 v φ j
  · exact compact_raw_row_8 v φ j
  · exact compact_raw_row_9 v φ j
  · exact compact_raw_row_10 v φ j
  · exact compact_raw_row_11 v φ j
end Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2
end

section
namespace Astra2.FivePathAOriginalNormalizedPolynomialV1.SecondSlack
open Matrix MvPolynomial Astra2.FivePathAOriginalNormalizedPolynomialV1 Astra2.BenzenoidScalarCertificate
open scoped BigOperators
lemma coefficient_eval_on_psd (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(h0:v 1*v 2=v 17+(v 3)^2)(h1:v 8*v 9=v 18+(v 10)^2):
    MvPolynomial.eval v (coefficient θ 3)=MvPolynomial.eval v (expectedReducedPoly θ) := by
  rw [coefficient_three_minor,eval_polyRealPart,map_sub,RingHom.map_det,RingHom.map_det]
  have E (φ:Fin 7→ℝ):((minor φ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det=expRadixSum 10 v φ pathASecondSlackCofactorPoly := by
    change (((polyMatrix φ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))).submatrix ![0,1,2,3,4,5,6,8,9,11] ![0,1,2,3,4,5,6,8,9,11]).det=_
    rw [polyMatrix_eval,Astra2.ExtendedClosedFivePathACompactScalarPhysicalSplitV2.compact_raw_matrix_eq,←pathASecondSlackCofactorRaw_eval]
  change (((minor 0).map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det-
    ((minor θ).map (MvPolynomial.eval (fun i=>(v i:ℂ)))).det).re=_
  rw [E,E,←expRadixGap,←normalizedGap_on_psd v θ h0,expectedReducedPoly_eval]
end Astra2.FivePathAOriginalNormalizedPolynomialV1.SecondSlack
end

section
namespace Astra2.FivePathAOriginalNormalizedPolynomialV1.SecondSlack
open Matrix MvPolynomial Astra2.FivePathAOriginalNormalizedPolynomialV1 Astra2.BenzenoidTwoDiagonalCofactor
theorem realGap_bilinear (θ:Fin 7→ℝ):
    realGap θ=zeroPairSpecialize (coefficient θ 0)+
      (zeroPairSpecialize (coefficient θ 1)*X 8)*(X 0)^2+
      (zeroPairSpecialize (coefficient θ 2)*X 9)*(X 0)^2+
      ((zeroPairSpecialize (coefficient θ 3)*(X 0)^4)*X 8)*X 9 := by
  simp only [coefficient_specialize]
  change polyRealPart (gap θ)=_
  rw [gap,polyMatrix_det 0,polyMatrix_det θ]
  have E : (baseMatrix 0).det+X 0^2*X 8*(unitRow (baseMatrix 0) 7).det+
      X 0^2*X 9*(unitRow (baseMatrix 0) 10).det+
      X 0^2*X 8*(X 0^2*X 9)*(unitRow (unitRow (baseMatrix 0) 10) 7).det-
      ((baseMatrix θ).det+X 0^2*X 8*(unitRow (baseMatrix θ) 7).det+
      X 0^2*X 9*(unitRow (baseMatrix θ) 10).det+
      X 0^2*X 8*(X 0^2*X 9)*(unitRow (unitRow (baseMatrix θ) 10) 7).det)=
    (baseMatrix 0).det-(baseMatrix θ).det+
      (((unitRow (baseMatrix 0) 7).det-(unitRow (baseMatrix θ) 7).det)*X 8)*(X 0)^2+
      (((unitRow (baseMatrix 0) 10).det-(unitRow (baseMatrix θ) 10).det)*X 9)*(X 0)^2+
      ((((unitRow (unitRow (baseMatrix 0) 10) 7).det-
      (unitRow (unitRow (baseMatrix θ) 10) 7).det)*(X 0)^4)*X 8)*X 9 := by ring
  rw [E]
  simp only [polyRealPart_add,polyRealPart_mul_X,polyRealPart_mul_Xpow]
  rfl
theorem normalized_actual_cofactor (v:Fin 19→ℝ)(θ:Fin 7→ℝ):
    normLinear v (realGap θ)-normLinear (zeroSlack v) (realGap θ)=
      normLinear v (coefficient θ 3)*(v 0)^4*v 18 := by
  rw [realGap_bilinear]
  exact (normLinear_bilinear_cofactor_diffSlack v (coefficient θ 0)
    (coefficient θ 1) (coefficient θ 2) (coefficient θ 3)).trans
      (by rw [coefficient_specialize])
end Astra2.FivePathAOriginalNormalizedPolynomialV1.SecondSlack
end

section
namespace Astra2.FivePathAOriginalNormalizedPolynomialV1
open MvPolynomial
/-- The actual relation variety is parametrized by arbitrary real
assignments with the two slack coordinates overwritten. -/
noncomputable def subValues (v:Fin 19→ℝ) (i:Fin 19):ℝ :=
  if i=17 then v 1*v 2-(v 3)^2 else if i=18 then v 8*v 9-(v 10)^2 else v i
lemma eval_psdSpecialize (v:Fin 19→ℝ) (P:MvPolynomial (Fin 19) ℝ) :
    MvPolynomial.eval v (psdSpecialize P)=MvPolynomial.eval (subValues v) P := by
  rw [psdSpecialize,MvPolynomial.map_eval₂Hom]
  have C0 : (MvPolynomial.eval v).comp (C : ℝ→+* MvPolynomial (Fin 19) ℝ)=RingHom.id ℝ := by
    ext x
    simp
  rw [C0]
  change MvPolynomial.eval (fun i=>MvPolynomial.eval v (psdSub i)) P=_
  have E : (fun i=>MvPolynomial.eval v (psdSub i))=subValues v := by
    funext i
    by_cases h15:i=17
    · simp [psdSub,subValues,h15]
    by_cases h16:i=18
    · simp [psdSub,subValues,h15,h16]
    · simp [psdSub,subValues,h15,h16]
  rw [E]
lemma subValues_eq0 (v:Fin 19→ℝ) :
    subValues v 1*subValues v 2=subValues v 17+(subValues v 3)^2 := by
  simp [subValues] <;> ring
lemma subValues_eq2 (v:Fin 19→ℝ) :
    subValues v 8*subValues v 9=subValues v 18+(subValues v 10)^2 := by
  simp [subValues] <;> ring
/-- Equality on the entire actual two-PSD relation variety suffices
for equality of the normalized linear evaluation on arbitrary magnitudes.
The normalized functional necessarily annihilates the relation ideal. -/
theorem normLinear_eq_of_psd_eval_eq (v:Fin 19→ℝ) (P Q:MvPolynomial (Fin 19) ℝ)
    (h:∀ w:Fin 19→ℝ,
      w 1*w 2=w 17+(w 3)^2→w 8*w 9=w 18+(w 10)^2→
      MvPolynomial.eval w P=MvPolynomial.eval w Q) :
    normLinear v P=normLinear v Q := by
  have E : psdSpecialize P=psdSpecialize Q := by
    apply MvPolynomial.funext
    intro w
    rw [eval_psdSpecialize,eval_psdSpecialize]
    exact h (subValues w) (subValues_eq0 w) (subValues_eq2 w)
  rw [← normLinear_psdSpecialize v P,← normLinear_psdSpecialize v Q,E]
end Astra2.FivePathAOriginalNormalizedPolynomialV1
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior
noncomputable def pathASecondSlackExtraValue (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(l:List PathAPackedTerm):ℝ :=
  (l.map fun p=>(p.2.2:ℝ)*expTermValue v θ (pathACofactor10ReducedTerm 0 18 (pathAUnpack p))).sum
lemma pathASecondSlackExtraValue_nonneg (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(hn:∀ i,0≤v i)
    (l:List PathAPackedTerm):0≤pathASecondSlackExtraValue v θ l := by
  unfold pathASecondSlackExtraValue
  apply List.sum_nonneg
  intro a ha
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp ha
  exact mul_nonneg (Nat.cast_nonneg _) (expTermValue_nonneg v θ hn _)
lemma pathASecondSlackExtraRadix_gap (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(l:List PathAPackedTerm)
    (h:∀ p∈l,pathACofactor10ValidTerm (0:Fin 19) 18 (pathAUnpack p)):
    (expRadixGap 10 v θ (l.flatMap fun p=>pathACofactor10PairRadix 0 18 1 p.2.2 (pathAUnpack p))).re=
      2*pathASecondSlackExtraValue v θ l := by
  induction l with
  | nil=>simp [expRadixGap,expRadixSum,pathASecondSlackExtraValue]
  | cons p l ih=>
    have H:=h p (by simp)
    have G:=ih (fun q hp=>h q (List.mem_cons_of_mem _ hp))
    rw [List.flatMap_cons,pathACofactor10RadixGap_append,Complex.add_re,
      pathACofactor10PairRadix_gap v θ 0 18 1 p.2.2 _ H.2.2.1 H.2.2.2,G]
    simp only [pathASecondSlackExtraValue,List.map_cons,List.sum_cons,Int.cast_one,Int.cast_natCast]
    ring
theorem pathASecondSlackCofactorFullSelected_gap (v:Fin 19→ℝ)(θ:Fin 7→ℝ):
    (expRadixGap 10 v θ pathASecondSlackCofactorFullNormPhases).re=
      2*expCostsValue (fun i=>expTermValue v θ (pathACofactor10ReducedTerm 0 18 (pathASector18PosTerm i))) pathASector18PosCapacity-
      2*expCostsValue (fun i=>expTermValue v θ (pathACofactor10ReducedTerm 0 18 (pathASector18NegTerm i))) pathASector18NegCapacity+
      2*pathASecondSlackExtraValue v θ pathASecondSlackRemainingPos := by
  rw [←pathACofactor10RadixGap_normalize v θ pathASecondSlackCofactorFullNormPhases,
    ←pathASecondSlackCofactorFullSelected_exact,pathACofactor10RadixGap_normalize]
  rw [pathASecondSlackCofactorFullSelectedRadix,pathACofactor10RadixGap_append,Complex.add_re,
    pathACofactor10RadixGap_append,Complex.add_re,
    pathACofactor10PairRadix_flatMap_gap _ _ _ _ _ _ _ pathASecondSlackCofactorFullPos_valid,
    pathACofactor10PairRadix_flatMap_gap _ _ _ _ _ _ _ pathASecondSlackCofactorFullNeg_valid,
    pathASecondSlackExtraRadix_gap _ _ _ pathASecondSlackCofactorRemaining_valid]
  push_cast
  ring
theorem pathASecondSlackCofactorFullGroundBudget (v:Fin 19→ℝ)(θ:Fin 7→ℝ)
    (hn:∀ i,0≤v i)(hl:∀ p∈pathALower,(v p.2)^2≤v p.1)
    (hc:∀ i,i≠pathAUnbounded→v i≤(pathACap i:ℝ)):
    0≤(v 0)^4*v 18*(expRadixGap 10 v θ pathASecondSlackCofactorFullNormPhases).re := by
  rw [pathASecondSlackCofactorFullSelected_gap,mul_add,mul_sub]
  have P:=pathACofactor10ReducedCosts_scale v θ 0 18 (by decide)
    pathASector18PosCapacity pathASector18PosTerm (fun p hp=>(pathASecondSlackCofactorFullPos_valid p hp).2)
  have N:=pathACofactor10ReducedCosts_scale v θ 0 18 (by decide)
    pathASector18NegCapacity pathASector18NegTerm (fun p hp=>(pathASecondSlackCofactorFullNeg_valid p hp).2)
  have H := pathA_selected18_angular_budget v θ hn hl hc
  have E := mul_nonneg (mul_nonneg (pow_nonneg (hn 0) 4) (hn 18))
    (mul_nonneg (by norm_num : (0:ℝ)≤2) (pathASecondSlackExtraValue_nonneg v θ hn pathASecondSlackRemainingPos))
  have P2 : (v 0)^4*v 18*(2*expCostsValue
      (fun i=>expTermValue v θ (pathACofactor10ReducedTerm 0 18 (pathASector18PosTerm i))) pathASector18PosCapacity)=
      2*expCostsValue (fun i=>expTermValue v θ (pathASector18PosTerm i)) pathASector18PosCapacity := by
    linear_combination 2*P
  have N2 : (v 0)^4*v 18*(2*expCostsValue
      (fun i=>expTermValue v θ (pathACofactor10ReducedTerm 0 18 (pathASector18NegTerm i))) pathASector18NegCapacity)=
      2*expCostsValue (fun i=>expTermValue v θ (pathASector18NegTerm i)) pathASector18NegCapacity := by
    linear_combination 2*N
  rw [P2,N2]
  exact add_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left H (by norm_num))) E
end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.FivePathAOriginalNormalizedPolynomialV1.SecondSlack
open Matrix MvPolynomial Astra2.FivePathAOriginalNormalizedPolynomialV1 Astra2.BenzenoidScalarCertificate
open scoped BigOperators
theorem normalized_gap_zeroSlack_le (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(hn:∀ i,0≤v i)
    (hl:∀ p∈pathALower,(v p.2)^2≤v p.1)
    (hc:∀ i,i≠pathAUnbounded→v i≤(pathACap i:ℝ)):
    normLinear (zeroSlack v) (realGap θ)≤normLinear v (realGap θ) := by
  apply sub_nonneg.mp
  rw [normalized_actual_cofactor,normLinear_eq_of_psd_eval_eq v _ _
    (fun w h0 h1=>coefficient_eval_on_psd w θ h0 h1),expectedReducedPoly_norm,expectedReducedPoly_eval]
  have H := pathASecondSlackCofactorFullGroundBudget v θ hn hl hc
  simpa only [mul_comm,mul_left_comm,mul_assoc] using H
theorem normalized_gap_zeroSlack_sum_le (v:Fin 19→ℝ)(θ:Fin 7→ℝ)(hn:∀ i,0≤v i)
    (hl:∀ p∈pathALower,(v p.2)^2≤v p.1)
    (hc:∀ i,i≠pathAUnbounded→v i≤(pathACap i:ℝ)):
    (∑ e∈(gap θ).support,((gap θ).coeff e).re*normWeight (zeroSlack v) e)≤
      (∑ e∈(gap θ).support,((gap θ).coeff e).re*normWeight v e) := by
  rw [←normLinear_realGap_sum,←normLinear_realGap_sum]
  exact normalized_gap_zeroSlack_le v θ hn hl hc
end Astra2.FivePathAOriginalNormalizedPolynomialV1.SecondSlack
end

section
namespace Astra2.ExtendedClosedFivePathACompactNormalizedFourPartSplitV4
open Astra2.FivePathAOriginalNormalizedPolynomialV1 Astra2.BenzenoidScalarCertificate
theorem literal_h4 : H4 := by
  intro v φ hn hl hc
  apply SecondSlack.normalized_gap_zeroSlack_sum_le v φ hn hl
  intro i hi
  by_cases h : i=3∨i=10 <;> simpa [pathACap,pathAUnbounded,h] using hc i hi
end Astra2.ExtendedClosedFivePathACompactNormalizedFourPartSplitV4
end

theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := Astra2.ExtendedClosedFivePathACompactNormalizedFourPartSplitV4.literal_h4
