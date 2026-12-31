import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1` (`6 ≤ D_b`, `q_CL ≤ n - 1` Structural Stratified `m`-Stage Konig + 2-Shared-Color):
Splits `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2` on the unconditional all-`n` `m`-stage top-color Konig + 2-shared-color regime (`H1`)
and strictly tightened residual (`H2`). -/

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ (n:ℕ) (L:Finset (Finset (Fin n))),
 let mt x y:=(x∩y).Nonempty;let fc {α} (T:Finset α) p:=#(T.filter p);let dv (T:Finset (Finset (Fin n))) v:=fc T (v∈·)
 24≤n→(∀ a∈L,2≤#a)→(∀ a∈L,∀ b∈L,a≠b→#(a∩b)≤1)→(∀ i j:Fin n,i≠j→∃ e∈L,i∈e∧j∈e)→
 (∃ b∈L,∃ Db,let U:=univ \ b;let u:=#U;let LU:=(L.erase b).filter fun e=>2≤#(e∩U)
 let d:=dv LU;let h y:=fc LU fun a=>y∈a∧mt a b;let D0:=U.filter (h ·=0)
 n≤2*#b∧12≤u∧6≤Db∧#D0+2*Db≤u∧(∀ x∈b,d x≤Db)∧(∃ x∈b,d x=Db)∧(let t:=#b-u;let f:=fc b;let g:=fc U;let c:=fc D0 (d ·=u-1);u+Db≤#b+4∧f (d ·≤1)<#D0∧f (d ·=0)+2*Db≤#D0+2∧c+f (3≤d ·)≤#b∧(∀ k∈Icc 3 Db,f (k≤d ·)≤t+g (k≤h ·))∧c-f (d ·≤1)+f (3≤d ·)+f (4≤d ·)≤2*t+g (3≤h ·)+g (4≤h ·)))→
 ∃ c:L→Fin n,∀ A B:L,A≠B→mt A.1 B.1→c A≠c B

def H2 : Prop := ∀ (n:ℕ) (L:Finset (Finset (Fin n))),let mt x y:=(x∩y).Nonempty;let fc {α} (T:Finset α) p:=#(T.filter p);let dg T x:=fc (T.erase x) (mt x);let dv T v:=fc T (v∈·);24≤n→(∀ a∈L,2≤#a)→(∀ a∈L,∀ b∈L,a≠b→#(a∩b)≤1)→(∀ i j:Fin n,i≠j→∃ e∈L,i∈e∧j∈e)→(∃ S⊆L,n+1≤#S∧(∀ a∈L,3≤#a→a∈S)∧∀ a∈S,n≤dg S a)→(¬∃ b∈L,n≤#b+6)→(∃ b∈L,∃ Db,let U:=univ \ b;let u:=#U;let LU:=(L.erase b).filter fun e=>2≤#(e∩U);let d:=dv LU;let h y:=fc LU fun a=>y∈a∧mt a b;let D0:=U.filter (h ·=0);let q:=(3*u-5+3*(Db-1))/2+1;n≤2*#b∧12≤u∧6≤Db∧#D0+2*Db≤u∧q≤n-1∧(∀ x∈b,d x≤Db)∧(∃ x∈b,d x=Db)∧#b+1<q∧(∀ a∈LU,#(a∩U)+3≤u)∧#b+1≤#LU∧¬(let t:=#b-u;let f:=fc b;let g:=fc U;let c:=fc D0 (d ·=u-1);u+Db≤#b+4∧f (d ·≤1)<#D0∧f (d ·=0)+2*Db≤#D0+2∧c+f (3≤d ·)≤#b∧(∀ k∈Icc 3 Db,f (k≤d ·)≤t+g (k≤h ·))∧c-f (d ·≤1)+f (3≤d ·)+f (4≤d ·)≤2*t+g (3≤h ·)+g (4≤h ·))∧¬(∃g:Fin n,∃c R P M Q,R⊆L.erase b∧(∀a∈R,mt a b→c a≠g)∧(∀a∈R,∀d∈R,a≠d→mt a d→c a≠c d)∧let W:=L.erase b \ R;P⊆W∧M⊆P∧Q⊆M∧(let C e:=(R.filter (mt e)).image c∪if mt e b then {g} else ∅;let k T e:=fc T (mt e)+#(C e);let i I:=∀x∈I,∀y∈I,x≠y→¬mt x y;let s T:=∀X⊆T,X≠∅→T \ X≠∅→∃x∈X,∃y∈T \ X,mt x y;let r K:=(∃B⊆K,s B∧∃u∈B,∃v∈B,∃w∈B,mt u v∧mt v w∧¬mt u w∧s ((B.erase u).erase w)∧s (B.erase v))∨(∃B⊆K,4≤#B∧Even #B∧s B∧∀x∈B,dg B x=2);let a B T:=∃A⊆B×ˢB,(((∀x∈B,∀y∈B,x≠y→mt x y→(x,y)∈A∨(y,x)∈A)∧(let F:=A.powerset.filter fun H=>∀v∈B,fc H (·.1=v)=fc H (·.2=v);fc F (Even #·)≠fc F (Odd #·)))∨∀H⊆B,∃I⊆H,i I∧∀x∈H \ I,∃y∈I,(x,y)∈A)∧∀e∈B,fc A (·.1=e)+k T e<n;let o T K:=∀e∈K,dg K e+k T e≤n;let l T K:=∃F:Finset _,K⊆F.biUnion id∧(∀I∈F,i I)∧∀S⊆F,#S+fc T (fun q=>∃I∈S,∃v∈I,mt v q)≤#(S.biUnion fun I=>univ \ I.biUnion C);let z T K:=(∀e∈K,#e=2)∧∀v,dv K v+1+#(K.biUnion C)+fc T (fun q=>∃e∈K,mt e q)≤n;let t T K:=l T K∨a K T∨z T K∨(o T K∧((∃y∈K,dg K y+k T y<n)∨r K));(∀S⊆W \ P,S≠∅→∃e∈S,dg (P∪S) e+#(C e)<n)∧(let p Z K:=K⊆Z∧K≠∅∧s K∧∀x∈K,∀y∈Z \ K,¬mt x y;(∀K,p Q K→t ∅ K∨(o ∅ K∧∃x∈K,∃y∈K,mt x y∧C y \ C x≠∅∧s (K.erase x)))∧(∀K,p (M \ Q) K→t Q K)∧∀K,p (P \ M) K→t M K))))→∃ c:L→Fin n,∀ A B:L,A≠B→mt A.1 B.1→c A≠c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n L
  dsimp only
  intro hn hsize hlin hcov hcore hnobig hbex
  rcases hbex with ⟨b, hbL, Db, hn2b, hu, hDb, hD0, hqle, hdle, hdeq, hbbig, hspan, hLUge, hnot⟩
  let mt (x y : Finset (Fin n)) := (x ∩ y).Nonempty
  let fc {α} (T : Finset α) p := #(T.filter p)
  let dg (T : Finset _) x := fc (T.erase x) (mt x)
  let dv (T : Finset (Finset (Fin n))) v := fc T (v ∈ ·)
  let U := (Finset.univ : Finset (Fin n)) \ b
  let u := #U
  let LU := (L.erase b).filter fun e => 2 ≤ #(e ∩ U)
  let d := dv LU
  let h y := fc LU fun a => y ∈ a ∧ mt a b
  let D0 := U.filter (h · = 0)
  have hmin : min (Db - 1) ((#(univ \ b) - 2) / 2) = Db - 1 := Nat.min_eq_left (by omega)
  by_cases hstr : let t:=#b-u;let f:=fc b;let g:=fc U;let c:=fc D0 (d ·=u-1);u+Db≤#b+4∧f (d ·≤1)<#D0∧f (d ·=0)+2*Db≤#D0+2∧c+f (3≤d ·)≤#b∧(∀ k∈Icc 3 Db,f (k≤d ·)≤t+g (k≤h ·))∧c-f (d ·≤1)+f (3≤d ·)+f (4≤d ·)≤2*t+g (3≤h ·)+g (4≤h ·)
  · exact h1 n L hn hsize hlin hcov ⟨b, hbL, Db, hn2b, hu, hDb, by try dsimp only at hD0 ⊢; convert hD0,
      by try dsimp only at hdle ⊢; convert hdle, by try dsimp only at hdeq ⊢; convert hdeq, hstr⟩
  · exact h2 n L hn hsize hlin hcov (by try dsimp only at hcore ⊢; convert hcore) hnobig
      ⟨b, hbL, Db, hn2b, hu, hDb, by try dsimp only at hD0 ⊢; convert hD0,
        by rw [← hmin]; exact hqle,
        by try dsimp only at hdle ⊢; convert hdle, by try dsimp only at hdeq ⊢; convert hdeq,
        by rw [← hmin]; exact hbbig, hspan, hLUge, hstr, hnot⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
