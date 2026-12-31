import OMAReductions.R_Erdos128_erdos_128_R2_H3_R1_H2_R1_H2_R1

-- Reduction Erdos128.erdos_128.R2.H3.R1.H2.R1.H2.R1.H1.R1 of step Erdos128.erdos_128.R2.H3.R1.H2.R1.H2.R1.H1
-- Credit: @adavidzh


namespace OMA.R_Erdos128_erdos_128_R2_H3_R1_H2_R1_H2_R1_H1_R1

open Finset
open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R2_H3_R1_H2_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (V:Type) [Fintype V] (G:SimpleGraph V), Nonempty V → let n:=Fintype.card V
  12≤n → 58*n^2<625*G.edgeSet.ncard → 500000*G.edgeSet.ncard<99999*n^2 →
  (∀I:Set V,G.IsIndepSet I→5*I.ncard<2*n) →
  (∃a b c d:V,a≠c ∧ b≠d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
  (∃a b c d e:V,a≠b ∧ a≠c ∧ a≠d ∧ a≠e ∧ b≠c ∧ b≠d ∧ b≠e ∧ c≠d ∧ c≠e ∧ d≠e ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
  (∃a b c d:V,a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ G.Adj a b ∧ G.Adj c d ∧ ¬G.Adj a c ∧ ¬G.Adj a d ∧ ¬G.Adj b c ∧ ¬G.Adj b d) →
  ¬G.Colorable 3 →
  (∀A:Set V,37*n^2<1250*((G.induce A).edgeSet.ncard+(G.induce Aᶜ).edgeSet.ncard)) →
  (∀x y:V,x≠y→¬G.Adj x y→∃z,G.Adj x z∧G.Adj y z) →
  (∃v:V,3*(G.neighborSet v).ncard≤n) →
  (∃I:Set V,G.IsIndepSet I ∧ n<3*I.ncard) →
  (∀d:ℕ, (d=43656308973125890960463311013818493338752056208263319583500750649426997961600 ∨ d=46166953008265949755005633367302109648359220050843359791310472320144469166304 ∨ d=20043204996196105491053955636351157292944872361378418153177914209917690971104) → ∀f:V→Fin 16,
    (∀u v,G.Adj u v → d.testBit (16*(f u).val+(f v).val)) →
    ∃i:Fin 16,n<3*(∑j:Fin 16,if d.testBit (16*i.val+j.val) then ((Finset.univ:Finset V).filter (fun v=>f v=j)).card else 0)) →
  (∀S:Set V,2*S.ncard+1≥n →50*(G.induce S).edgeSet.ncard>n^2) → ¬G.CliqueFree 3

/-- Second half. -/
def H2 : Prop :=
  ∀ (V:Type) [Fintype V] (G:SimpleGraph V), ¬ Nonempty V → let n:=Fintype.card V
  12≤n → 58*n^2<625*G.edgeSet.ncard → 500000*G.edgeSet.ncard<99999*n^2 →
  (∀I:Set V,G.IsIndepSet I→5*I.ncard<2*n) →
  (∃a b c d:V,a≠c ∧ b≠d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
  (∃a b c d e:V,a≠b ∧ a≠c ∧ a≠d ∧ a≠e ∧ b≠c ∧ b≠d ∧ b≠e ∧ c≠d ∧ c≠e ∧ d≠e ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
  (∃a b c d:V,a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ G.Adj a b ∧ G.Adj c d ∧ ¬G.Adj a c ∧ ¬G.Adj a d ∧ ¬G.Adj b c ∧ ¬G.Adj b d) →
  ¬G.Colorable 3 →
  (∀A:Set V,37*n^2<1250*((G.induce A).edgeSet.ncard+(G.induce Aᶜ).edgeSet.ncard)) →
  (∀x y:V,x≠y→¬G.Adj x y→∃z,G.Adj x z∧G.Adj y z) →
  (∃v:V,3*(G.neighborSet v).ncard≤n) →
  (∃I:Set V,G.IsIndepSet I ∧ n<3*I.ncard) →
  (∀d:ℕ, (d=43656308973125890960463311013818493338752056208263319583500750649426997961600 ∨ d=46166953008265949755005633367302109648359220050843359791310472320144469166304 ∨ d=20043204996196105491053955636351157292944872361378418153177914209917690971104) → ∀f:V→Fin 16,
    (∀u v,G.Adj u v → d.testBit (16*(f u).val+(f v).val)) →
    ∃i:Fin 16,n<3*(∑j:Fin 16,if d.testBit (16*i.val+j.val) then ((Finset.univ:Finset V).filter (fun v=>f v=j)).card else 0)) →
  (∀S:Set V,2*S.ncard+1≥n →50*(G.induce S).edgeSet.ncard>n^2) → ¬G.CliqueFree 3

theorem main : H1 → H2 →
    OMA.R_Erdos128_erdos_128_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 G
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 G hc
  · exact @h2 V _inst1 G hc

end OMA.R_Erdos128_erdos_128_R2_H3_R1_H2_R1_H2_R1_H1_R1
