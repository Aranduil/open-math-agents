import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H1_R1

-- Reduction Erdos128.erdos_128.R3.H1.R1.H2.R1.H1.R1.H2.R1 of step Erdos128.erdos_128.R3.H1.R1.H2.R1.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H1_R1_H2_R1

open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (V:Type) [Fintype V] (G:SimpleGraph V), Nonempty V → let n:=Fintype.card V
  G.CliqueFree 3 → 4∣n → G.Colorable 3 →
  (¬∃φ:V→Fin 5,∀u v,G.Adj u v→φ u+1=φ v ∨ φ v+1=φ u) →
  (¬∃φ:V→Fin 8,∀u v,G.Adj u v→φ v-φ u=3 ∨ φ v-φ u=4 ∨ φ v-φ u=5) →
  (∃v,3*(G.neighborSet v).ncard≤n) → 2*n^2<25*G.edgeSet.ncard →
  (∀I:Finset V,G.IsIndepSet (I:Set V)→n≤4*I.card→n^2<25*I.card*(n-2*I.card)) →
  (∀I:Finset V,I.Nonempty→G.IsIndepSet (I:Set V)→23*I.card+2*n<25*({x:V|∃y∈I,G.Adj y x}:Set V).ncard) →
  (∃τ:Equiv.Perm V,(∀v,τ (τ v)=v) ∧ ∀v,G.Adj v (τ v)) →
  (∀D:Finset V,24*D.card≤n→∃σ:Equiv.Perm {v:V//v∉D},∀v,G.Adj v.val (σ v).val) →
  (∃x y:V,x≠y ∧ n≤2*(G.neighborSet x∪G.neighborSet y).ncard) →
  ¬((∃(H:SimpleGraph V)(l:List ℕ)(F:V→ℕ)(B:V→Fin 6),
    (∀x,F x<l.length) ∧ (∀i:Fin l.length,∀a:Fin 6,((univ:Finset V).filter fun x=>F x=i.val ∧ B x=a).card=l[i]) ∧
    (∀x y,H.Adj x y↔(if F x=F y then decide ((B x).val/2≠(B y).val/2 ∧ (B x).val%2≠(B y).val%2) else if F x<F y then decide ((B y).val/2=((B x).val/2+1)%3) else decide ((B x).val/2=((B y).val/2+1)%3))=true) ∧
    800*(G.edgeSet\H.edgeSet).ncard≤n^2) ∨ (∃(H:SimpleGraph V)(c:H.Coloring (Fin 3))(t:Equiv.Perm V),H.CliqueFree 3 ∧
    (∀x,H.Adj x (t x)) ∧ (∀x,c (t x)=c x+1) ∧ (∀x,n≤3*(H.neighborSet x).ncard) ∧
    800*(G.edgeSet\H.edgeSet).ncard≤n^2)) →
  (∀v,n≤3*(G.neighborSet v).ncard) → ∃S:Set V,2*S.ncard+1≥n ∧ 50*(G.induce S).edgeSet.ncard≤n^2

/-- Second half. -/
def H2 : Prop :=
  ∀ (V:Type) [Fintype V] (G:SimpleGraph V), ¬ Nonempty V → let n:=Fintype.card V
  G.CliqueFree 3 → 4∣n → G.Colorable 3 →
  (¬∃φ:V→Fin 5,∀u v,G.Adj u v→φ u+1=φ v ∨ φ v+1=φ u) →
  (¬∃φ:V→Fin 8,∀u v,G.Adj u v→φ v-φ u=3 ∨ φ v-φ u=4 ∨ φ v-φ u=5) →
  (∃v,3*(G.neighborSet v).ncard≤n) → 2*n^2<25*G.edgeSet.ncard →
  (∀I:Finset V,G.IsIndepSet (I:Set V)→n≤4*I.card→n^2<25*I.card*(n-2*I.card)) →
  (∀I:Finset V,I.Nonempty→G.IsIndepSet (I:Set V)→23*I.card+2*n<25*({x:V|∃y∈I,G.Adj y x}:Set V).ncard) →
  (∃τ:Equiv.Perm V,(∀v,τ (τ v)=v) ∧ ∀v,G.Adj v (τ v)) →
  (∀D:Finset V,24*D.card≤n→∃σ:Equiv.Perm {v:V//v∉D},∀v,G.Adj v.val (σ v).val) →
  (∃x y:V,x≠y ∧ n≤2*(G.neighborSet x∪G.neighborSet y).ncard) →
  ¬((∃(H:SimpleGraph V)(l:List ℕ)(F:V→ℕ)(B:V→Fin 6),
    (∀x,F x<l.length) ∧ (∀i:Fin l.length,∀a:Fin 6,((univ:Finset V).filter fun x=>F x=i.val ∧ B x=a).card=l[i]) ∧
    (∀x y,H.Adj x y↔(if F x=F y then decide ((B x).val/2≠(B y).val/2 ∧ (B x).val%2≠(B y).val%2) else if F x<F y then decide ((B y).val/2=((B x).val/2+1)%3) else decide ((B x).val/2=((B y).val/2+1)%3))=true) ∧
    800*(G.edgeSet\H.edgeSet).ncard≤n^2) ∨ (∃(H:SimpleGraph V)(c:H.Coloring (Fin 3))(t:Equiv.Perm V),H.CliqueFree 3 ∧
    (∀x,H.Adj x (t x)) ∧ (∀x,c (t x)=c x+1) ∧ (∀x,n≤3*(H.neighborSet x).ncard) ∧
    800*(G.edgeSet\H.edgeSet).ncard≤n^2)) →
  (∀v,n≤3*(G.neighborSet v).ncard) → ∃S:Set V,2*S.ncard+1≥n ∧ 50*(G.induce S).edgeSet.ncard≤n^2

theorem main : H1 → H2 →
    OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 G
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 G hc
  · exact @h2 V _inst1 G hc

end OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H1_R1_H2_R1
