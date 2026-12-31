import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R2.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1` (`D_b = 5` Wave `nonkonig`: Zero-`eD0` + Case-2 `z*` + Exact `DC-Hall` + Two-Phase Hall-First):
Splits `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R2.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2` on the non-Konig-bump regime (`H1`) eliminating `e ≤ #D`, `D0_or`, and `b_0 ≤ #D + 1`,
upgrading stage Hall to exact degree-sum double counting, and adding Two-Phase Hall-First + Galvin-Second (`H2` residual). -/

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀(n:ℕ)(L:Finset (Finset (Fin n))),
 let m x y:=(x∩y).Nonempty;let f {α} (T:Finset α) p:=#(T.filter p)
 20≤n→(∀a∈L,2≤#a)→(∀a∈L,∀b∈L,a≠b→#(a∩b)≤1)→(∀i j:Fin n,i≠j→∃e∈L,i∈e∧j∈e)→
 (∃b∈L,let O:=L.erase b;let U:=univ \ b;let u:=#U;let E:=O.filter fun e=>2≤#(e∩U)
 let d x:=f E (x∈·);let h y:=f E fun a=>y∈a∧m a b;let D:=U.filter (h ·=0)
 n≤2*#b∧10≤u∧#D+10≤u∧(∀x∈b,d x≤5)∧(∃x∈b,d x=5)∧(let F k:=f b (k≤d ·);let g k:=#b-u+f U (k≤h ·);let e:=#b-F 2;let c:=f D (d ·=u-1);(∃t,let L:=#b-g t;(u-#D)/2+2*L+5≤#b+2∧5+L≤t∧∀x∈b,u+5+L≤#b+#D+2*d x)∨(∀k∈Icc 3 5,F k≤g k∧(2*k≤#D+2∨∀S∈Icc 1 (#b-g k),#b-F k+2≤S+k→∑ x∈b.filter (k≤d ·),min S (u-2*d x)<S*(#b-k+2-S)))∧(c≤e∨3*u+c+15≤2*n+4*e+5∧∃k,4*k≤u-c+15∧2*k≤#D+4∧c-e≤∑ j∈Ico 3 k,(g j-F j)∧(k≤5∨∀j∈Ico 3 (k-1),2*j≤g j-F j))))→
 ∃c:L→Fin n,∀A B:L,A≠B→m A.1 B.1→c A≠c B

def H2 : Prop := ∀n (L:Finset (Finset (Fin n))),let m x y:=(x∩y).Nonempty;let f {α} (T:Finset α) p:=#(T.filter p);let j T x:=f (T.erase x) (m x);(∀a∈L,2≤#a)→(∀a∈L,∀b∈L,a≠b→#(a∩b)≤1)→(∀i j:Fin n,i≠j→∃e∈L,i∈e∧j∈e)→(∃S⊆L,n<#S∧(∀a∈L,3≤#a→a∈S)∧∀a∈S,n≤j S a)→(¬∃b∈L,n≤#b+6)→(∃b∈L,let O:=L.erase b;let U:=univ \ b;let u:=#U;let E:=O.filter fun e=>2≤#(e∩U);let d x:=f E (x∈·);let h y:=f E fun a=>y∈a∧m a b;let D:=U.filter (h ·=0);n≤2*#b∧#D+10≤u∧(∀x∈b,d x≤5)∧(∃x∈b,d x=5)∧#b+1<(3*u+9)/2∧(∀a∈E,#(a∩U)+3≤u)∧#b<#E∧¬(let F k:=f b (k≤d ·);let g k:=#b-u+f U (k≤h ·);let e:=#b-F 2;let c:=f D (d ·=u-1);(∃t,let L:=#b-g t;(u-#D)/2+2*L+5≤#b+2∧5+L≤t∧∀x∈b,u+5+L≤#b+#D+2*d x)∨(∀k∈Icc 3 5,F k≤g k∧(2*k≤#D+2∨∀S∈Icc 1 (#b-g k),#b-F k+2≤S+k→∑ x∈b.filter (k≤d ·),min S (u-2*d x)<S*(#b-k+2-S)))∧(c≤e∨3*u+c+15≤2*n+4*e+5∧∃k,4*k≤u-c+15∧2*k≤#D+4∧c-e≤∑ j∈Ico 3 k,(g j-F j)∧(k≤5∨∀j∈Ico 3 (k-1),2*j≤g j-F j)))∧¬(∃g:Fin n,∃c R P M Q,R⊆O∧(∀a∈R,m a b→c a≠g)∧(∀a∈R,∀d∈R,a≠d→m a d→c a≠c d)∧let W:=O \ R;P⊆W∧M⊆P∧Q⊆M∧(let C e:=(R.filter (m e)).image c∪if m e b then {g} else ∅;let k T e:=f T (m e)+#(C e);let i I:=∀x∈I,∀y∈I,x≠y→¬m x y;let s T:=∀X⊆T,X≠∅→T \ X≠∅→∃x∈X,∃y∈T \ X,m x y;let r K:=(∃B⊆K,s B∧∃u∈B,∃v∈B,∃w∈B,m u v∧m v w∧¬m u w∧s ((B.erase u).erase w)∧s (B.erase v))∨(∃B⊆K,4≤#B∧Even #B∧s B∧∀x∈B,j B x=2);let a B T:=∃A⊆B×ˢB,((∀x∈B,∀y∈B,x≠y→m x y→(x,y)∈A∨(y,x)∈A)∧(let F:=A.powerset.filter fun H=>∀v∈B,f H (·.1=v)=f H (·.2=v);f F (Even #·)≠f F (Odd #·))∨∀H⊆B,∃I⊆H,i I∧∀x∈H \ I,∃y∈I,(x,y)∈A)∧∀e∈B,f A (·.1=e)+k T e<n;let o T K:=∀e∈K,j K e+k T e≤n;let l T K:=∃F:Finset _,K⊆F.biUnion id∧(∀I∈F,i I)∧∀S⊆F,#S+f T (∃I∈S,∃x∈I,m x ·)≤#(S.biUnion (univ \ ·.biUnion C));let z T K:=(∀e∈K,#e=2)∧∀x,f K (x∈·)+1+#(K.biUnion C)+f T (∃e∈K,m e ·)≤n;let t T K:=l T K∨a K T∨z T K∨o T K∧((∃y∈K,j K y+k T y<n)∨r K);(∀S⊆W \ P,S≠∅→∃e∈S,j (P∪S) e+#(C e)<n)∧(let p Z K:=K⊆Z∧K≠∅∧s K∧∀x∈K,∀y∈Z \ K,¬m x y;(∀K,p Q K→t ∅ K∨o ∅ K∧∃x∈K,∃y∈K,m x y∧C y \ C x≠∅∧s (K.erase x))∧(∀K,p (M \ Q) K→t Q K)∧∀K,p (P \ M) K→t M K))))→∃c:L→Fin n,∀A B:L,A≠B→m A.1 B.1→c A≠c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n L
  dsimp only
  intro hsize hlin hcov hcore hnobig hbex
  rcases hbex with ⟨b, hbL, hn2b, hD0, hdle, hdeq, hbbig, hspan, hLUge, _hnot_old, hnot_cond⟩
  have hUn : #((Finset.univ : Finset (Fin n)) \ b) + #b = n := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b); rw [Finset.card_univ, Fintype.card_fin] at h; exact h
  have hu : 10 ≤ #((Finset.univ : Finset (Fin n)) \ b) := by omega
  have hn : 20 ≤ n := by omega
  let m (x y : Finset (Fin n)) := (x ∩ y).Nonempty
  let f {α} (T : Finset α) p := #(T.filter p)
  let j (T : Finset _) x := f (T.erase x) (m x)
  let O := L.erase b
  let U := (Finset.univ : Finset (Fin n)) \ b
  let u := #U
  let E := O.filter fun e => 2 ≤ #(e ∩ U)
  let d x := f E (x ∈ ·)
  let h y := f E fun a => y ∈ a ∧ m a b
  let D := U.filter (h · = 0)
  by_cases hstr : let F k:=f b (k≤d ·);let g k:=#b-u+f U (k≤h ·);let e:=#b-F 2;let c:=f D (d ·=u-1);(∃t,let L:=#b-g t;(u-#D)/2+2*L+5≤#b+2∧5+L≤t∧∀x∈b,u+5+L≤#b+#D+2*d x)∨(∀k∈Icc 3 5,F k≤g k∧(2*k≤#D+2∨∀S∈Icc 1 (#b-g k),#b-F k+2≤S+k→∑ x∈b.filter (k≤d ·),min S (u-2*d x)<S*(#b-k+2-S)))∧(c≤e∨3*u+c+15≤2*n+4*e+5∧∃k,4*k≤u-c+15∧2*k≤#D+4∧c-e≤∑ j∈Ico 3 k,(g j-F j)∧(k≤5∨∀j∈Ico 3 (k-1),2*j≤g j-F j))
  · exact h1 n L hn hsize hlin hcov ⟨b, hbL, hn2b, hu, by try dsimp only at hD0 ⊢; convert hD0,
      by try dsimp only at hdle ⊢; convert hdle, by try dsimp only at hdeq ⊢; convert hdeq, hstr⟩
  · exact h2 n L hsize hlin hcov (by obtain ⟨S, hSL, hS1, hS3, hSd⟩ := hcore; exact ⟨S, hSL, by omega, hS3, by try dsimp only at hSd ⊢; convert hSd⟩) hnobig
      ⟨b, hbL, hn2b, by try dsimp only at hD0 ⊢; convert hD0,
        by try dsimp only at hdle ⊢; convert hdle, by try dsimp only at hdeq ⊢; convert hdeq,
        hbbig, hspan, by omega, hstr, hnot_cond⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
