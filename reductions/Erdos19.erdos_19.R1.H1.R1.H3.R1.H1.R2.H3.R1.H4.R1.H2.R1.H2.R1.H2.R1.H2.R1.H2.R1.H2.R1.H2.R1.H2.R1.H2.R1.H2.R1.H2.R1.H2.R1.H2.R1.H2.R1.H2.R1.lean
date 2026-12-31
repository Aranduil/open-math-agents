import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1` (`6 ≤ D_b`, `q_CL ≤ n - 1` Wave 19):
Splits `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2` on Per-Component Galvin List Edge Coloring (`gv T K`) + Unbounded Precoloring `U0 ⊆ L.erase b`
+ Misra-Gries Vizing (`vz T K`) + Exact-`c` Peeling + Bidir Q-Deficit Unbounded Hall SDR + Local AT + Full ERT. -/

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- H1: `6 ≤ D_b` regime closed by Galvin + Vizing + Unbounded Precoloring + Bidir Hall SDR + Local AT + Full ERT. -/
def H1 : Prop := ∀ (n:ℕ) (L:Finset (Finset (Fin n))),
  24≤n →
  (∃ b∈L, let mt x y:=(x∩y).Nonempty; let fc {α} (T:Finset α) p:=#(T.filter p); let dg (T:Finset _) x:=fc (T.erase x) (mt x)
    let dv (T:Finset (Finset (Fin n))) v:=fc T (v∈·)
    ∃ g:Fin n,∃ c U0 P Q,U0⊆L.erase b∧(∀ a∈U0,mt a b→c a≠g)∧(∀ a∈U0,∀ d∈U0,a≠d→mt a d→c a≠c d)∧let W:=L.erase b \ U0;P⊆W∧Q⊆P∧(let C e:=(U0.filter (mt e)).image c∪if mt e b then {g} else ∅;let R:=P \ Q;let dC T e:=fc T (mt e)+#(C e);let cn T:=∀ X⊆T,X≠∅→T \ X≠∅→∃ x∈X,∃ y∈T \ X,mt x y;let ng K:=(∃ B⊆K,cn B∧∃ u∈B,∃ v∈B,∃ w∈B,mt u v∧mt v w∧¬mt u w∧cn ((B.erase u).erase w)∧cn (B.erase v))∨(∃ B⊆K,4≤#B∧Even #B∧cn B∧∀ x∈B,dg B x=2);let aT B T:=∃ A⊆B×ˢB,(∀ x∈B,∀ y∈B,x≠y→mt x y→(x,y)∈A∨(y,x)∈A)∧(let F:=A.powerset.filter fun H=>∀ v∈B,fc H (·.1=v)=fc H (·.2=v);fc F (Even #·)≠fc F (Odd #·))∧∀ e∈B,fc A (·.1=e)+dC T e<n;let eO T K:=∀ e∈K,dg K e+dC T e≤n;let hl T K:=∃ F:Finset _,K⊆F.biUnion id∧(∀ I∈F,∀ x∈I,∀ y∈I,x≠y→¬mt x y)∧∀ S⊆F,#S+fc T (fun q=>∃ I∈S,∃ v∈I,mt v q)≤#(S.biUnion fun I=>univ \ I.biUnion C);let vz T K:=(∀ e∈K,#e=2)∧∀ v,dv K v+1+#(K.biUnion C)+fc T (fun q=>∃ e∈K,mt e q)≤n;let gv T K:=(∃ X,∀ e∈K,#(e∩X)=1∧#e=2)∧∀ e∈K,∀ v,dv K v+dC T e≤n;let mT T K:=hl T K∨aT K T∨vz T K∨gv T K∨(eO T K∧((∃ y∈K,dg K y+dC T y<n)∨ng K));(∀ S⊆W \ P,S≠∅→∃ e∈S,dg (P∪S) e+#(C e)<n)∧(let cp K:=K⊆R∧K≠∅∧cn K∧∀ x∈K,∀ y∈R \ K,¬mt x y;(aT Q ∅∧∀ K,cp K→mT Q K)∨((∀ K,cp K→mT ∅ K∨(eO ∅ K∧∃ x∈K,∃ y∈K,mt x y∧C y \ C x≠∅∧cn (K.erase x)))∧aT Q R)))) →
  ∃ c:L→Fin n, ∀ A B:L, A≠B → (A.1∩B.1).Nonempty → c A≠c B

/-- H2: `6 ≤ D_b` residual failing Galvin + Vizing + Unbounded Precoloring + Bidir Hall SDR + Local AT + Full ERT. -/
def H2 : Prop := ∀ (n:ℕ) (L:Finset (Finset (Fin n))),
 let mt x y:=(x∩y).Nonempty;let fc {α} (T:Finset α) p:=#(T.filter p);let dg (T:Finset _) x:=fc (T.erase x) (mt x)
 let dv (T:Finset (Finset (Fin n))) v:=fc T (v∈·)
 24≤n→(∀ a∈L,2≤#a)→(∀ a∈L,∀ b∈L,a≠b→#(a∩b)≤1)→(∀ i j:Fin n,i≠j→∃ e∈L,i∈e∧j∈e)→
 (∃ S⊆L,n+1≤#S∧(∀ a∈L,3≤#a→a∈S)∧∀ a∈S,n≤dg S a)→(¬∃ b∈L,n≤#b+6)→
 (∃ b∈L,∃ Db,let U:=univ \ b;let u:=#U;let LU:=(L.erase b).filter fun e=>2≤#(e∩U)
 let D0:=U.filter fun y=>fc LU (fun e=>y∈e∧mt e b)=0;let q:=(3*u-5+3*min (Db-1) ((u-2)/2))/2+1
 n≤2*#b∧12≤u∧6≤Db∧#D0+2*Db≤u∧q≤n-1∧(∀ x∈b,dv LU x≤Db)∧(∃ x∈b,dv LU x=Db)∧#b+1<q∧
 (∀ a∈LU,#(a∩U)+3≤u)∧#b+1≤#LU∧¬(∃ g:Fin n,∃ c U0 P Q,U0⊆L.erase b∧(∀ a∈U0,mt a b→c a≠g)∧(∀ a∈U0,∀ d∈U0,a≠d→mt a d→c a≠c d)∧let W:=L.erase b \ U0;P⊆W∧Q⊆P∧(let C e:=(U0.filter (mt e)).image c∪if mt e b then {g} else ∅;let R:=P \ Q;let dC T e:=fc T (mt e)+#(C e);let cn T:=∀ X⊆T,X≠∅→T \ X≠∅→∃ x∈X,∃ y∈T \ X,mt x y;let ng K:=(∃ B⊆K,cn B∧∃ u∈B,∃ v∈B,∃ w∈B,mt u v∧mt v w∧¬mt u w∧cn ((B.erase u).erase w)∧cn (B.erase v))∨(∃ B⊆K,4≤#B∧Even #B∧cn B∧∀ x∈B,dg B x=2);let aT B T:=∃ A⊆B×ˢB,(∀ x∈B,∀ y∈B,x≠y→mt x y→(x,y)∈A∨(y,x)∈A)∧(let F:=A.powerset.filter fun H=>∀ v∈B,fc H (·.1=v)=fc H (·.2=v);fc F (Even #·)≠fc F (Odd #·))∧∀ e∈B,fc A (·.1=e)+dC T e<n;let eO T K:=∀ e∈K,dg K e+dC T e≤n;let hl T K:=∃ F:Finset _,K⊆F.biUnion id∧(∀ I∈F,∀ x∈I,∀ y∈I,x≠y→¬mt x y)∧∀ S⊆F,#S+fc T (fun q=>∃ I∈S,∃ v∈I,mt v q)≤#(S.biUnion fun I=>univ \ I.biUnion C);let vz T K:=(∀ e∈K,#e=2)∧∀ v,dv K v+1+#(K.biUnion C)+fc T (fun q=>∃ e∈K,mt e q)≤n;let gv T K:=(∃ X,∀ e∈K,#(e∩X)=1∧#e=2)∧∀ e∈K,∀ v,dv K v+dC T e≤n;let mT T K:=hl T K∨aT K T∨vz T K∨gv T K∨(eO T K∧((∃ y∈K,dg K y+dC T y<n)∨ng K));(∀ S⊆W \ P,S≠∅→∃ e∈S,dg (P∪S) e+#(C e)<n)∧(let cp K:=K⊆R∧K≠∅∧cn K∧∀ x∈K,∀ y∈R \ K,¬mt x y;(aT Q ∅∧∀ K,cp K→mT Q K)∨((∀ K,cp K→mT ∅ K∨(eO ∅ K∧∃ x∈K,∃ y∈K,mt x y∧C y \ C x≠∅∧cn (K.erase x)))∧aT Q R)))))→
 ∃ c:L→Fin n,∀ A B:L,A≠B→mt A.1 B.1→c A≠c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n L
  dsimp only
  intro hn hsize hlin hcov hcore hnobig hbex
  rcases hbex with ⟨b, hbL, Db, hn2b, hu, hDb, hD0, hqle, hdle, hdeq, hbbig, hspan, hLUge, _⟩
  let mt (x y : Finset (Fin n)) := (x ∩ y).Nonempty
  let fc {α} (T : Finset α) p := #(T.filter p)
  let dg (T : Finset _) x := fc (T.erase x) (mt x)
  let dv (T : Finset (Finset (Fin n))) v := fc T (v ∈ ·)
  by_cases hcond : ∃ g:Fin n,∃ c U0 P Q,U0⊆L.erase b∧(∀ a∈U0,mt a b→c a≠g)∧(∀ a∈U0,∀ d∈U0,a≠d→mt a d→c a≠c d)∧let W:=L.erase b \ U0;P⊆W∧Q⊆P∧(let C e:=(U0.filter (mt e)).image c∪if mt e b then {g} else ∅;let R:=P \ Q;let dC T e:=fc T (mt e)+#(C e);let cn T:=∀ X⊆T,X≠∅→T \ X≠∅→∃ x∈X,∃ y∈T \ X,mt x y;let ng K:=(∃ B⊆K,cn B∧∃ u∈B,∃ v∈B,∃ w∈B,mt u v∧mt v w∧¬mt u w∧cn ((B.erase u).erase w)∧cn (B.erase v))∨(∃ B⊆K,4≤#B∧Even #B∧cn B∧∀ x∈B,dg B x=2);let aT B T:=∃ A⊆B×ˢB,(∀ x∈B,∀ y∈B,x≠y→mt x y→(x,y)∈A∨(y,x)∈A)∧(let F:=A.powerset.filter fun H=>∀ v∈B,fc H (·.1=v)=fc H (·.2=v);fc F (Even #·)≠fc F (Odd #·))∧∀ e∈B,fc A (·.1=e)+dC T e<n;let eO T K:=∀ e∈K,dg K e+dC T e≤n;let hl T K:=∃ F:Finset _,K⊆F.biUnion id∧(∀ I∈F,∀ x∈I,∀ y∈I,x≠y→¬mt x y)∧∀ S⊆F,#S+fc T (fun q=>∃ I∈S,∃ v∈I,mt v q)≤#(S.biUnion fun I=>univ \ I.biUnion C);let vz T K:=(∀ e∈K,#e=2)∧∀ v,dv K v+1+#(K.biUnion C)+fc T (fun q=>∃ e∈K,mt e q)≤n;let gv T K:=(∃ X,∀ e∈K,#(e∩X)=1∧#e=2)∧∀ e∈K,∀ v,dv K v+dC T e≤n;let mT T K:=hl T K∨aT K T∨vz T K∨gv T K∨(eO T K∧((∃ y∈K,dg K y+dC T y<n)∨ng K));(∀ S⊆W \ P,S≠∅→∃ e∈S,dg (P∪S) e+#(C e)<n)∧(let cp K:=K⊆R∧K≠∅∧cn K∧∀ x∈K,∀ y∈R \ K,¬mt x y;(aT Q ∅∧∀ K,cp K→mT Q K)∨((∀ K,cp K→mT ∅ K∨(eO ∅ K∧∃ x∈K,∃ y∈K,mt x y∧C y \ C x≠∅∧cn (K.erase x)))∧aT Q R)))
  · exact h1 n L hn ⟨b, hbL, hcond⟩
  · exact h2 n L hn hsize hlin hcov (by try dsimp only at hcore ⊢; convert hcore) hnobig
      ⟨b, hbL, Db, hn2b, hu, hDb, by try dsimp only at hD0 ⊢; convert hD0, hqle,
        by try dsimp only at hdle ⊢; convert hdle, by try dsimp only at hdeq ⊢; convert hdeq, hbbig, hspan, hLUge, hcond⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
