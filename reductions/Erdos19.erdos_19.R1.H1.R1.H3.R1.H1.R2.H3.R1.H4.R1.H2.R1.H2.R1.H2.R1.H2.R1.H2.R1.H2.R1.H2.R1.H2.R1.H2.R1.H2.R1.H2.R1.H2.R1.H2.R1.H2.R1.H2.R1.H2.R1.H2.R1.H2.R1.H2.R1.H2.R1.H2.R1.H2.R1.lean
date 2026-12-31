import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1` (`6 ≤ D_b`, `q_CL ≤ n - 1` Wave `mdG2m`: Exact Double-Counting Hall `W4_DC_v3` + Upgraded `Gp_v3`):
Splits `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2` on the unified `W4_DC_v3 ∨ Gp_v3` regime (`H1`) and tightens the residual (`H2`). -/

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀(n:ℕ)(L:Finset (Finset (Fin n))),
 let m x y:=(x∩y).Nonempty;let f {α} (T:Finset α) p:=#(T.filter p)
 24≤n→(∀a∈L,2≤#a)→(∀a∈L,∀b∈L,a≠b→#(a∩b)≤1)→(∀i j:Fin n,i≠j→∃e∈L,i∈e∧j∈e)→
 (∃b∈L,∃K,let O:=L.erase b;let U:=univ \ b;let u:=#U;let E:=O.filter fun e=>2≤#(e∩U)
 let d x:=f E (x∈·);let h y:=f E fun a=>y∈a∧m a b;let D:=U.filter (h ·=0);let q:=(3*u+3*K-6)/2
 n≤2*#b∧12≤u∧6≤K∧#D+2*K≤u∧q<n∧(∀x∈b,d x≤K)∧(∃x∈b,d x=K)∧(let F k:=f b (k≤d ·);let g k:=f U (h ·<k);let c:=f D (d ·=u-1);(∃t,K≤t∧(t≤u→∀x∈b,d x+min (g t) (u-2*d x-1)≤t)∧∀y∈U,h y<t→let C:=y∈D∧d y=u-1;let k:=min (g t-1) (if C then c else g (h y+1));let B:=#b+if y∈D∧¬C then 2 else if h y<K then 1 else 0;∀s≤#b-h y,0<s→s≤(u-#D-min 1 (h y))/2+k→s≤f b (fun x=>B-d x-min k (u-2*d x-1)<s)→∑ i∈Icc 1 K,min s (f b (i≤d ·))<(B+1-s)*(s-k))∨(∃p≤K,(∀S⊆range p,S≠∅→(if 2≤#S then c+1+∑ m∈Ico 2 #S,g m else min c (u%2))≤∑ i∈S,(let R:=#b-F (i+1);let a:=F 1-F (i+1)+i;if R ≤ min (p-1) a then 0 else R-min (p-2) a))∧∀k∈Ioc p K,let C:=if k=1 then min c (u%2) else if k=2 then min (g 2) (c+1) else min (g k) (g (k-1)+1);F k+C≤#b∧∀S∈Icc 1 C,#b-F k+2≤S+k→∑ x∈b with k≤d x,min S (u-2*d x)<S*(#b-k+2-S))))→
 ∃c:L→Fin n,∀A B:L,A≠B→m A.1 B.1→c A≠c B

def H2 : Prop := ∀n (L:Finset (Finset (Fin n))),let m x y:=(x∩y).Nonempty;let f {α} (T:Finset α) p:=#(T.filter p);let j T x:=f (T.erase x) (m x);(∀a∈L,2≤#a)→(∀a∈L,∀b∈L,a≠b→#(a∩b)≤1)→(∀i j:Fin n,i≠j→∃e∈L,i∈e∧j∈e)→(∃S⊆L,n<#S∧(∀a∈L,3≤#a→a∈S)∧∀a∈S,n≤j S a)→(¬∃b∈L,n≤#b+6)→(∃b∈L,∃K,let O:=L.erase b;let U:=univ \ b;let u:=#U;let E:=O.filter fun e=>2≤#(e∩U);let d x:=f E (x∈·);let h y:=f E fun a=>y∈a∧m a b;let D:=U.filter (h ·=0);let q:=(3*u+3*K-6)/2;n≤2*#b∧6≤K∧#D+2*K≤u∧q<n∧(∀x∈b,d x≤K)∧(∃x∈b,d x=K)∧#b+1<q∧(∀a∈E,#(a∩U)+3≤u)∧#b<#E∧¬(let g k:=f U (h ·<k);let c:=f D (d ·=u-1);∃t,K≤t∧(t≤u→∀x∈b,d x+min (g t) (u-2*d x-1)≤t)∧∀y∈U,h y<t→let C:=y∈D∧d y=u-1;let k:=min (g t-1) (if C then c else g (h y+1));let B:=#b+if y∈D∧¬C then 2 else if h y<K then 1 else 0;∀s≤#b-h y,0<s→s≤(u-#D-min 1 (h y))/2+k→s≤f b (fun x=>B-d x-min k (u-2*d x-1)<s)→∑ i∈Icc 1 K,min s (f b (i≤d ·))<(B+1-s)*(s-k))∧¬(∃g:Fin n,∃c R P M Q,R⊆O∧(∀a∈R,m a b→c a≠g)∧(∀a∈R,∀d∈R,a≠d→m a d→c a≠c d)∧let W:=O \ R;P⊆W∧M⊆P∧Q⊆M∧(let C e:=(R.filter (m e)).image c∪if m e b then {g} else ∅;let k T e:=f T (m e)+#(C e);let i I:=∀x∈I,∀y∈I,x≠y→¬m x y;let s T:=∀X⊆T,X≠∅→T \ X≠∅→∃x∈X,∃y∈T \ X,m x y;let r K:=(∃B⊆K,s B∧∃u∈B,∃v∈B,∃w∈B,m u v∧m v w∧¬m u w∧s ((B.erase u).erase w)∧s (B.erase v))∨(∃B⊆K,4≤#B∧Even #B∧s B∧∀x∈B,j B x=2);let a B T:=∃A⊆B×ˢB,((∀x∈B,∀y∈B,x≠y→m x y→(x,y)∈A∨(y,x)∈A)∧(let F:=A.powerset.filter fun H=>∀v∈B,f H (·.1=v)=f H (·.2=v);f F (Even #·)≠f F (Odd #·))∨∀H⊆B,∃I⊆H,i I∧∀x∈H \ I,∃y∈I,(x,y)∈A)∧∀e∈B,f A (·.1=e)+k T e<n;let o T K:=∀e∈K,j K e+k T e≤n;let l T K:=∃F:Finset _,K⊆F.biUnion id∧(∀I∈F,i I)∧∀S⊆F,#S+f T (∃I∈S,∃x∈I,m x ·)≤#(S.biUnion (univ \ ·.biUnion C));let z T K:=(∀e∈K,#e=2)∧∀x,f K (x∈·)+1+#(K.biUnion C)+f T (∃e∈K,m e ·)≤n;let t T K:=l T K∨a K T∨z T K∨o T K∧((∃y∈K,j K y+k T y<n)∨r K);(∀S⊆W \ P,S≠∅→∃e∈S,j (P∪S) e+#(C e)<n)∧(let p Z K:=K⊆Z∧K≠∅∧s K∧∀x∈K,∀y∈Z \ K,¬m x y;(∀K,p Q K→t ∅ K∨o ∅ K∧∃x∈K,∃y∈K,m x y∧C y \ C x≠∅∧s (K.erase x))∧(∀K,p (M \ Q) K→t Q K)∧∀K,p (P \ M) K→t M K))))→∃c:L→Fin n,∀A B:L,A≠B→m A.1 B.1→c A≠c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n L
  dsimp only
  intro hsize hlin hcov hcore hnobig hbex
  rcases hbex with ⟨b, hbL, K, hn2b, hK, hD0, hqlt, hdle, hdeq, hbbig, hspan, hLUge, _hnot_old, hnot_cond⟩
  have hUn : #((Finset.univ : Finset (Fin n)) \ b) + #b = n := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b); rw [Finset.card_univ, Fintype.card_fin] at h; exact h
  have hu : 12 ≤ #((Finset.univ : Finset (Fin n)) \ b) := by omega
  have hn : 24 ≤ n := by omega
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
  by_cases hstr : let F k:=f b (k≤d ·);let g k:=f U (h ·<k);let c:=f D (d ·=u-1);(∃t,K≤t∧(t≤u→∀x∈b,d x+min (g t) (u-2*d x-1)≤t)∧∀y∈U,h y<t→let C:=y∈D∧d y=u-1;let k:=min (g t-1) (if C then c else g (h y+1));let B:=#b+if y∈D∧¬C then 2 else if h y<K then 1 else 0;∀s≤#b-h y,0<s→s≤(u-#D-min 1 (h y))/2+k→s≤f b (fun x=>B-d x-min k (u-2*d x-1)<s)→∑ i∈Icc 1 K,min s (f b (i≤d ·))<(B+1-s)*(s-k))∨(∃p≤K,(∀S⊆range p,S≠∅→(if 2≤#S then c+1+∑ m∈Ico 2 #S,g m else min c (u%2))≤∑ i∈S,(let R:=#b-F (i+1);let a:=F 1-F (i+1)+i;if R ≤ min (p-1) a then 0 else R-min (p-2) a))∧∀k∈Ioc p K,let C:=if k=1 then min c (u%2) else if k=2 then min (g 2) (c+1) else min (g k) (g (k-1)+1);F k+C≤#b∧∀S∈Icc 1 C,#b-F k+2≤S+k→∑ x∈b with k≤d x,min S (u-2*d x)<S*(#b-k+2-S))
  · exact h1 n L hn hsize hlin hcov ⟨b, hbL, K, hn2b, hu, hK, by try dsimp only at hD0 ⊢; convert hD0,
      hqlt, by try dsimp only at hdle ⊢; convert hdle, by try dsimp only at hdeq ⊢; convert hdeq, hstr⟩
  · exact h2 n L hsize hlin hcov (by obtain ⟨S, hSL, hS1, hS3, hSd⟩ := hcore; exact ⟨S, hSL, by omega, hS3, by try dsimp only at hSd ⊢; convert hSd⟩) hnobig
      ⟨b, hbL, K, hn2b, hK, by try dsimp only at hD0 ⊢; convert hD0,
        hqlt, by try dsimp only at hdle ⊢; convert hdle, by try dsimp only at hdeq ⊢; convert hdeq,
        hbbig, hspan, by omega, fun hw => hstr (Or.inl hw), hnot_cond⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
