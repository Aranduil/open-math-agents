import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1` (A3 Wave 17):
Upgrades `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2` with Per-Component Vizing Edge-Coloring (`vz T K` via Misra-Gries fan + Kempe chain)
alongside 12-Color Ext-`L3` + Exact-`c` Peel + Bidir Unbounded Hall SDR + Local AT + Full ERT + Alon-Tarsi. -/

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- H1: Closed by 12-Color Ext-`L3` + Exact-`c` Peel + Per-Component Vizing + Bidir Hall SDR + Local AT + Full ERT + Alon-Tarsi. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
  13 ≤ n →
  (let mt x y := (x∩y).Nonempty; let fc {α} (T : Finset α) p := #(T.filter p); let dg (T : Finset _) x := fc (T.erase x) (mt x)
   let L3 := L.filter fun a => 3≤#a; let dv (T : Finset (Finset (Fin n))) v := fc T (v∈·)
   ∃ (c:_→Fin n) (U0 P Q:Finset _), U0⊆L∧#((U0 \ L3).image c)≤12∧(∀ a∈U0,∀ d∈U0,a≠d→mt a d→c a≠c d)∧let W:=L \ U0; P⊆W∧Q⊆P∧(let C e:=(U0.filter (mt e)).image c; let R:=P \ Q; let cn T:=∀ X⊆T,X≠∅→T \ X≠∅→∃ x∈X,∃ y∈T \ X,mt x y; let ng K:=(∃ B⊆K,cn B∧∃ u∈B,∃ v∈B,∃ w∈B,mt u v∧mt v w∧¬mt u w∧cn ((B.erase u).erase w)∧cn (B.erase v))∨(∃ B⊆K,4≤#B∧Even #B∧cn B∧∀ x∈B,dg B x=2); let sl T K:=∃ y∈K,dg K y+fc T (mt y)+#(C y)<n; let aT B T:=∃ A⊆B×ˢB,(∀ x∈B,∀ y∈B,x≠y→mt x y→(x,y)∈A∨(y,x)∈A)∧(let F:=A.powerset.filter fun H=>∀ v∈B,fc H (·.1=v)=fc H (·.2=v); fc F (Even #·)≠fc F (Odd #·))∧∀ e∈B,fc A (·.1=e)+fc T (mt e)+#(C e)<n; let eO T K:=∀ e∈K,dg K e+fc T (mt e)+#(C e)≤n; let hl T K:=∃ F:Finset _,K⊆F.biUnion id∧(∀ I∈F,∀ x∈I,∀ y∈I,x≠y→¬mt x y)∧∀ S⊆F,#S+fc T (fun q=>∃ I∈S,∃ v∈I,mt v q)≤#(S.biUnion fun I=>univ \ I.biUnion fun v=>C v); let vz T K:=(∀ e∈K,#e=2)∧∀ v,dv K v+1+#(K.biUnion C)+fc T (fun q=>∃ e∈K,mt e q)≤n; (∀ S⊆W \ P,S≠∅→∃ e∈S,dg (P∪S) e+#(C e)<n)∧(let cp K:=K⊆R∧K≠∅∧cn K∧∀ x∈K,∀ y∈R \ K,¬mt x y; (aT Q ∅∧∀ K,cp K→vz Q K∨hl Q K∨aT K Q∨(eO Q K∧(sl Q K∨ng K)))∨((∀ K,cp K→vz ∅ K∨hl ∅ K∨aT K ∅∨(eO ∅ K∧(sl ∅ K∨ng K∨∃ x∈K,∃ y∈K,mt x y∧C y \ C x≠∅∧cn (K.erase x))))∧aT Q R)))) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

/-- H2: Residual `(n-1)`-degenerate `L_3` core failing 12-Color Ext-`L3` + Per-Component Vizing + Bidir Hall SDR + Local AT + Full ERT + Alon-Tarsi. -/
def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
 let mt (x y : Finset (Fin n)) := (x∩y).Nonempty; let fc {α} (T : Finset α) p := #(T.filter p); let dg (T : Finset _) x := fc (T.erase x) (mt x)
 let L3:=L.filter fun a => 3≤#a; let L2:=L.filter fun a => #a=2; let dv T v:=fc T (v∈·)
 13≤n → (∀ a∈L, 2≤#a) → (∀ a∈L, ∀ b∈L, a≠b → #(a∩b)≤1) → (∀ i j : Fin n, i≠j → ∃ e∈L, i∈e ∧ j∈e) →
 (∃ S⊆L, n+1≤#S ∧ (∀ a∈L, 3≤#a → a∈S) ∧ ∀ a∈S, n≤dg S a) → (∀ b∈L, 2*#b<n) →
 n<#L3 → (∀ S⊆L3, S.Nonempty → ∃ a∈S, dg S a<n) →
 (∃ E0⊆L2, E0.Nonempty ∧ (∀ e∈E0, ∀ u∈e, ∀ v∈e, u≠v → n+2≤dv E0 u+dv E0 v+dv L3 u+dv L3 v) ∧ (∃ v, 4≤dv E0 v)) →
 ¬(∃ (c:_→Fin n) (U0 P Q:Finset _), U0⊆L∧#((U0 \ L3).image c)≤12∧(∀ a∈U0,∀ d∈U0,a≠d→mt a d→c a≠c d)∧let W:=L \ U0; P⊆W∧Q⊆P∧(let C e:=(U0.filter (mt e)).image c; let R:=P \ Q; let cn T:=∀ X⊆T,X≠∅→T \ X≠∅→∃ x∈X,∃ y∈T \ X,mt x y; let ng K:=(∃ B⊆K,cn B∧∃ u∈B,∃ v∈B,∃ w∈B,mt u v∧mt v w∧¬mt u w∧cn ((B.erase u).erase w)∧cn (B.erase v))∨(∃ B⊆K,4≤#B∧Even #B∧cn B∧∀ x∈B,dg B x=2); let sl T K:=∃ y∈K,dg K y+fc T (mt y)+#(C y)<n; let aT B T:=∃ A⊆B×ˢB,(∀ x∈B,∀ y∈B,x≠y→mt x y→(x,y)∈A∨(y,x)∈A)∧(let F:=A.powerset.filter fun H=>∀ v∈B,fc H (·.1=v)=fc H (·.2=v); fc F (Even #·)≠fc F (Odd #·))∧∀ e∈B,fc A (·.1=e)+fc T (mt e)+#(C e)<n; let eO T K:=∀ e∈K,dg K e+fc T (mt e)+#(C e)≤n; let hl T K:=∃ F:Finset _,K⊆F.biUnion id∧(∀ I∈F,∀ x∈I,∀ y∈I,x≠y→¬mt x y)∧∀ S⊆F,#S+fc T (fun q=>∃ I∈S,∃ v∈I,mt v q)≤#(S.biUnion fun I=>univ \ I.biUnion fun v=>C v); let vz T K:=(∀ e∈K,#e=2)∧∀ v,dv K v+1+#(K.biUnion C)+fc T (fun q=>∃ e∈K,mt e q)≤n; (∀ S⊆W \ P,S≠∅→∃ e∈S,dg (P∪S) e+#(C e)<n)∧(let cp K:=K⊆R∧K≠∅∧cn K∧∀ x∈K,∀ y∈R \ K,¬mt x y; (aT Q ∅∧∀ K,cp K→vz Q K∨hl Q K∨aT K Q∨(eO Q K∧(sl Q K∨ng K)))∨((∀ K,cp K→vz ∅ K∨hl ∅ K∨aT K ∅∨(eO ∅ K∧(sl ∅ K∨ng K∨∃ x∈K,∃ y∈K,mt x y∧C y \ C x≠∅∧cn (K.erase x))))∧aT Q R)))) → ∃ c : L → Fin n, ∀ A B : L, A≠B → mt A.1 B.1 → c A≠c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n L
  dsimp only
  intro hn13 hsize hlin hcov hcore hsmall hL3big hdeg3 hE0 _
  let mt (x y : Finset (Fin n)) := (x∩y).Nonempty
  let fc {α} (T : Finset α) p := #(T.filter p)
  let dg (T : Finset _) x := fc (T.erase x) (mt x)
  let L3 := L.filter fun a => 3≤#a
  let dv (T : Finset (Finset (Fin n))) v := fc T (v∈·)
  by_cases hcond : ∃ (c:_→Fin n) (U0 P Q:Finset _), U0⊆L∧#((U0 \ L3).image c)≤12∧(∀ a∈U0,∀ d∈U0,a≠d→mt a d→c a≠c d)∧let W:=L \ U0; P⊆W∧Q⊆P∧(let C e:=(U0.filter (mt e)).image c; let R:=P \ Q; let cn T:=∀ X⊆T,X≠∅→T \ X≠∅→∃ x∈X,∃ y∈T \ X,mt x y; let ng K:=(∃ B⊆K,cn B∧∃ u∈B,∃ v∈B,∃ w∈B,mt u v∧mt v w∧¬mt u w∧cn ((B.erase u).erase w)∧cn (B.erase v))∨(∃ B⊆K,4≤#B∧Even #B∧cn B∧∀ x∈B,dg B x=2); let sl T K:=∃ y∈K,dg K y+fc T (mt y)+#(C y)<n; let aT B T:=∃ A⊆B×ˢB,(∀ x∈B,∀ y∈B,x≠y→mt x y→(x,y)∈A∨(y,x)∈A)∧(let F:=A.powerset.filter fun H=>∀ v∈B,fc H (·.1=v)=fc H (·.2=v); fc F (Even #·)≠fc F (Odd #·))∧∀ e∈B,fc A (·.1=e)+fc T (mt e)+#(C e)<n; let eO T K:=∀ e∈K,dg K e+fc T (mt e)+#(C e)≤n; let hl T K:=∃ F:Finset _,K⊆F.biUnion id∧(∀ I∈F,∀ x∈I,∀ y∈I,x≠y→¬mt x y)∧∀ S⊆F,#S+fc T (fun q=>∃ I∈S,∃ v∈I,mt v q)≤#(S.biUnion fun I=>univ \ I.biUnion fun v=>C v); let vz T K:=(∀ e∈K,#e=2)∧∀ v,dv K v+1+#(K.biUnion C)+fc T (fun q=>∃ e∈K,mt e q)≤n; (∀ S⊆W \ P,S≠∅→∃ e∈S,dg (P∪S) e+#(C e)<n)∧(let cp K:=K⊆R∧K≠∅∧cn K∧∀ x∈K,∀ y∈R \ K,¬mt x y; (aT Q ∅∧∀ K,cp K→vz Q K∨hl Q K∨aT K Q∨(eO Q K∧(sl Q K∨ng K)))∨((∀ K,cp K→vz ∅ K∨hl ∅ K∨aT K ∅∨(eO ∅ K∧(sl ∅ K∨ng K∨∃ x∈K,∃ y∈K,mt x y∧C y \ C x≠∅∧cn (K.erase x))))∧aT Q R)))
  · exact h1 n L hn13 hcond
  · exact h2 n L hn13 hsize hlin hcov (by try dsimp only at hcore ⊢; convert hcore) hsmall hL3big
      (by try dsimp only at hdeg3 ⊢; convert hdeg3) (by try dsimp only at hE0 ⊢; convert hE0) hcond

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
