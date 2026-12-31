import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R1_H2_R2

-- Reduction Erdos128.erdos_128.R1.H2.R1.H1.R1.H2.R2.H2.R1 of step Erdos128.erdos_128.R1.H2.R1.H1.R1.H2.R2.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R1_H2_R2_H2_R1

open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R1_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj], Nonempty V → G.CliqueFree 3 → Fintype.card V^2<12*G.edgeSet.ncard → 20*G.edgeSet.ncard≤3*Fintype.card V^2 →
    (∀I:Set V,G.IsIndepSet I → 5*I.ncard<2*Fintype.card V) →
    (∃ c:V→Fin 5,∀u v,G.Adj u v → c u≠c v) → Fintype.card V^2<10*G.edgeSet.ncard → (∀ (b:V→Fin 5)(t:ℚ)(m:ℕ), 0≤t → t≤1 →
       (∀j:Fin 5,m≤(univ.filter (fun v=>b v=j)).card) →
       (Fintype.card V:ℚ)≤2*t*(Fintype.card V:ℚ)+5*(1-t)*(m:ℚ) →
       20*(Fintype.card V:ℚ)^2 <25*(∑u:V,∑v:V,if G.Adj u v then
           (1-t)^2*(if b u=b v then 9 else if b u+1=b v ∨ b v+1=b u then 6 else 2)+20*t else 0)) → ∃ S:Set V,2*S.ncard+1≥Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤Fintype.card V^2

/-- Second half. -/
def H2 : Prop :=
  ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj], ¬ Nonempty V → G.CliqueFree 3 → Fintype.card V^2<12*G.edgeSet.ncard → 20*G.edgeSet.ncard≤3*Fintype.card V^2 →
    (∀I:Set V,G.IsIndepSet I → 5*I.ncard<2*Fintype.card V) →
    (∃ c:V→Fin 5,∀u v,G.Adj u v → c u≠c v) → Fintype.card V^2<10*G.edgeSet.ncard → (∀ (b:V→Fin 5)(t:ℚ)(m:ℕ), 0≤t → t≤1 →
       (∀j:Fin 5,m≤(univ.filter (fun v=>b v=j)).card) →
       (Fintype.card V:ℚ)≤2*t*(Fintype.card V:ℚ)+5*(1-t)*(m:ℚ) →
       20*(Fintype.card V:ℚ)^2 <25*(∑u:V,∑v:V,if G.Adj u v then
           (1-t)^2*(if b u=b v then 9 else if b u+1=b v ∨ b v+1=b u then 6 else 2)+20*t else 0)) → ∃ S:Set V,2*S.ncard+1≥Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤Fintype.card V^2

theorem main : H1 → H2 →
    OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R1_H2_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 _inst2 G _inst4
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 _inst2 G _inst4 hc
  · exact @h2 V _inst1 _inst2 G _inst4 hc

end OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R1_H2_R2_H2_R1
