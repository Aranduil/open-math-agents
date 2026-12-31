import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Two cutoff thresholds combine losses on nested sets of rows. -/

open scoped BigOperators Classical
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (A B C : Finset V) (r T s t a b c δ : ℕ),
    let w x := (A.filter (G.Adj x)).card
    let q x := (C.filter (G.Adj x)).card
    let L a := B.card-(r*s-T)/a
    let K b := c+(C.card-(r*t-T)/b)-C.card
    G.CliqueFree 3 →
    T+(∑ x ∈ B, (s-w x)) ≤ r*s → T+(∑ y ∈ C, (t-w y)) ≤ r*t →
    0 < a → 0 < b → a+b ≤ s+t-A.card+1 → δ < b → (∀ x ∈ B, q x ≤ c) →
    (∑ x ∈ B, q x)+L (a+δ)*K (b-δ)+L a*(K b-K (b-δ)) ≤ B.card*c

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
  let g:=G.Adj
  let n:=Fintype.card V
  let E S:=(G.induce S).edgeSet.ncard
  let e:=G.edgeSet.ncard
  let N:=G.neighborSet
  let d v:=(N v).ncard
  let D:=∑ v, d v^2
  let Z:={v | N v = ∅}
  let z:=Z.ncard
  0 < z → G.CliqueFree 3 → 25*e < 4*n^2 → n*e ≤ 2*D →
  11240*D+931*n^3 < 14163*n*e →
  (∀ I, G.IsIndepSet I → 5*I.ncard < 2*n) → 3*n^2 < 25*e →
  (∃ col : G.Coloring (Fin 3),
    let c i:=({w : V | col w = i}).ncard
    c 2 ≤ c 1 ∧ c 1 ≤ c 0 ∧
    n < 5*c 2 ∧ 3*n < 10*c 1) →
  (¬ ∃ φ : V → Fin 5, ∀ u v, g u v → φ u+1 = φ v ∨ φ v+1 = φ u) →
  (∀ u w, ¬ g u w → 2*(N u ∪ N w).ncard < n) →
  10*n*e < 6*D+n^3 →
  3*n*D+8*e^2 < 2*n^2*e+6*(∑ v, d v^3) →
  (∀ v, 4*E (Set.univ \ N v) <
    (n-1-d v)*(n-2*d v)) → 14*z < n →
  (∀ x, 0 < d x → 23*n < 200*d x) →
  (∃ x, 0 < d x ∧ 200*d x < 63*n) →
  (∀ u v, g u v → n ≤ 2*(d u+d v) ∧ 500*(d u+d v) < 363*n) →
  (∃ u v, g u v ∧
    (∀ x y, g x y → d x+d y ≤ d u+d v) ∧
    1000*E (Set.univ \ (N u ∪ N v)) < 43*n^2) →
  (∃ a b c, ¬ g a b ∧ ¬ g a c ∧ ¬ g b c ∧
    n ≤ 2*(N a ∪ N b ∪ N c).ncard) →
  (∃ a b c d, a ≠ c ∧ b ≠ d ∧ g a b ∧ g b c ∧ g c d ∧ g d a) →
  3*n^2*(n-z)<25*e*(n-4*z) →
  let T:=n^2/50+1
  (∀ f : V → Fin 3, (∀ x y, g x y → f x≠f y) →
    ∀ i,
    let B k:=univ.filter (fun x => x∉Z ∧ f x=k)
    let b j:=(B j).card
    let r:=n/2-z-b i
    let w j x:=((B j).filter (g x)).card
    let p j k:=∑ x ∈ B j, w k x
    let m j k:=(B j).sup (w k)
    0 < r → ∃ s : Fin 3 → ℕ,
    let L j a:=b j-(r*s j-T)/a
    (∀ j, i ≠ j → r ≤ b j → s j ≤ b i ∧ T+(∑ x ∈ B j, (s j-w i x)) ≤ r*s j) ∧
    (∀ j k, i ≠ j → i ≠ k → j ≠ k → r ≤ min (b j) (b k) →
      (s j+s k-b i)*p j k+(m j k+m k j)*T ≤ r*(m j k*s j+m k j*s k) ∧
      (∀ a l, 0 < a → 0 < l → a+l ≤ s j+s k-b i+1 →
        5*(z+L j a+L k l)<2*n ∧ ∀ c, m j k≤c → ∀ d<l,
          let K t:=c+L k t-b k
          p j k+L j (a+d)*K (l-d)+L j a*(K l-K (l-d))≤b j*c))) →
  ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro rectangle finish V _ G
  dsimp only
  intro hz hTF hhi hD hmom hα h3density hcol hnot5 hpair hquad hcub hcomp hzcap
    hmin hlow hheavy hmax htri hcycle hdensity hquota
  refine finish V G hz hTF hhi hD hmom hα h3density hcol hnot5 hpair hquad hcub hcomp hzcap
    hmin hlow hheavy hmax htri hcycle hdensity ?_
  intro f hf i
  dsimp only
  intro hr
  obtain ⟨s, hs, hp⟩ := hquota f hf i hr
  refine ⟨s, hs, ?_⟩
  intro j k hij hik hjk hrjk
  obtain ⟨hw, hrect⟩ := hp j k hij hik hjk hrjk
  refine ⟨hw, ?_⟩
  intro a b ha hb hab
  refine ⟨(hrect a b ha hb hab).1, ?_⟩
  intro c hc δ hδ
  let B l : Finset V := univ.filter (fun x => G.neighborSet x ≠ ∅ ∧ f x = l)
  let r := Fintype.card V / 2 - ({v | G.neighborSet v = ∅} : Set V).ncard - (B i).card
  let T := Fintype.card V ^ 2 / 50 + 1
  apply rectangle V G (B i) (B j) (B k) r T (s j) (s k) a b c δ hTF
    (hs j hij (le_min_iff.mp hrjk).1).2 (hs k hik (le_min_iff.mp hrjk).2).2 ha hb hab hδ
  intro x hx
  exact (Finset.le_sup (f := fun y => ((B k).filter (G.Adj y)).card) hx).trans hc

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
