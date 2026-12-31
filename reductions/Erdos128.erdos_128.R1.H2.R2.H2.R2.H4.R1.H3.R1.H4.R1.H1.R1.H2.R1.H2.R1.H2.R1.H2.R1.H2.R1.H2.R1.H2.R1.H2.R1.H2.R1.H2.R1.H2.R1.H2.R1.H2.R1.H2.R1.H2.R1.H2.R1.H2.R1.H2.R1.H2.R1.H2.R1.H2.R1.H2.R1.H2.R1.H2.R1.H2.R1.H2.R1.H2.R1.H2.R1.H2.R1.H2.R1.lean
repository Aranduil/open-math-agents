import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Extend two independent cutoff tails by isolates and the base class vertices with no neighbors in either tail. -/

open scoped BigOperators Classical
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (f : V → Fin 3)
    (i j k : Fin 3) (s t a l P Q : ℕ),
    let Z := {v | G.neighborSet v = ∅}
    let B h := univ.filter (fun x => x ∉ Z ∧ f x = h)
    let q (D : Finset V) x := (D.filter (G.Adj x)).card
    let X := (B j).filter (fun x => s - q (B i) x < a)
    let Y := (B k).filter (fun y => t - q (B i) y < l)
    let W := (B i).filter (fun w => q (X ∪ Y) w = 0)
    G.CliqueFree 3 → (∀ x y, G.Adj x y → f x ≠ f y) →
    i ≠ j → i ≠ k → j ≠ k → 0 < a → 0 < l → a + l ≤ s + t - (B i).card + 1 →
    (∑ x ∈ B j, (s - q (B i) x)) ≤ P → (∑ y ∈ B k, (t - q (B i) y)) ≤ Q →
    let S : Set V := Z ∪ (↑X ∪ ↑Y) ∪ ↑W
    G.IsIndepSet S ∧ S.ncard = Z.ncard + X.card + Y.card + W.card ∧
      (B j).card - P / a ≤ X.card ∧ (B k).card - Q / l ≤ Y.card

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
 let n:=Fintype.card V; let g:=G.Adj
 let k (S:Set V):=S.ncard
 let E S:=(G.induce S).edgeSet.ncard
 let e:=G.edgeSet.ncard
 let N:=G.neighborSet
 let d v:=k (N v)
 let D:=∑ v, d v^2
 let Z:={v | N v=∅}; let z:=k Z
 0<z→G.CliqueFree 3→25*e<4*n^2→n*e≤2*D→
 11240*D+931*n^3<14163*n*e→
 (∀ I, G.IsIndepSet I→5*k I<2*n)→3*n^2<25*e→
 (∃ col : G.Coloring (Fin 3),
  let c i:=k {w | col w=i}
  c 2≤c 1∧c 1≤c 0∧n<5*c 2∧3*n<10*c 1)→
 (¬ ∃ φ : V→Fin 5, ∀ u v, g u v→φ u+1=φ v ∨ φ v+1=φ u)→
 (∀ u w, ¬ g u w→2*k (N u∪N w)<n)→
 10*n*e<6*D+n^3→
 3*n*D+8*e^2<2*n^2*e+6*(∑ v, d v^3)→
 (∀ v, 4*E (Set.univ\N v)<(n-1-d v)*(n-2*d v))→14*z<n→
 (∀ x, 0<d x→23*n<200*d x)→
 (∃ x, 0<d x∧200*d x<63*n)→
 (∀ u v, g u v→n≤2*(d u+d v)∧500*(d u+d v)<363*n)→
 (∃ u v, g u v∧
  (∀ x y, g x y→d x+d y≤d u+d v)∧
  1000*E (Set.univ\(N u ∪ N v))<43*n^2)→
 (∃ a b c, ¬ g a b∧¬ g a c∧¬ g b c∧
  n≤2*k (N a∪N b∪N c))→
 (∃ a b c d, a≠c∧b≠d∧g a b∧g b c∧g c d∧g d a)→
 3*n^2*(n-z)<25*e*(n-4*z)→
 let T:=n^2/50+1
 (∀ f:V→Fin 3, (∀ x y, g x y→f x≠f y)→∀ i,
  let B k:=univ.filter (fun x=> x∉Z∧f x=k)
  let b j:=(B j).card; let r:=n/2-z-b i
  let q (A:Finset V) x:=(A.filter (g x)).card
  let w j:=q (B j)
  let m j k:=(B j).sup (w k)
  0<r→∃ s:Fin 3→ℕ,
  let U j a:=(B j).filter (fun x=>s j-w i x<a)
  (∀ j, i≠j→ r≤b j→ s j≤b i∧T+(∑ x∈B j,(s j-w i x))≤r*s j)∧
  (∀ j k, i≠j→i≠k→j≠k→ r≤ min (b j) (b k)→
   let c:=s j+s k-b i
   (∀ a l,0<a→0<l→a+l≤c+1→
    let X:=U j a;let Y:=U k l
    5*(z+X.card+Y.card+((B i).filter (fun x=>q (X∪Y) x=0)).card)<2*n)∧
   ∀ X⊆B j,∀ Y⊆B k,
    let u l h x:=min (m l h) ((2*n-1)/5-z-w i x)
    let v (D:Finset V) x:=(D.filter (fun y=>¬∃a∈B i,g x a∧g y a)).card
    let K S U:=min (∑ x∈S,min (u j k x) (v U x)) (∑ y∈U,min (u k j y) (v S y))
    c*(∑ x∈X,q Y x)≤(∑ x∈X,q Y x*min c (s j-w i x))+
     (∑ y∈Y,q X y*min c (s k-w i y))∧
    (∑ x∈B j,w k x)≤K (B j\X) (B k)+K X (B k\Y)+K X Y))→
 ∃ S:Set V, n≤2*k S+1∧50*E S≤n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro extend finish V _ G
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
  intro j k hij hik hjk hjkQuota
  refine ⟨?_, (hp j k hij hik hjk hjkQuota).2⟩
  intro a l ha hl hgap
  obtain ⟨_, hjBudget⟩ := hs j hij ((min_le_left _ _).trans' hjkQuota)
  obtain ⟨_, hkBudget⟩ := hs k hik ((min_le_right _ _).trans' hjkQuota)
  obtain ⟨hInd, hCard, _, _⟩ :=
    extend V G f i j k (s j) (s k) a l _ _ hTF hf hij hik hjk ha hl hgap
      (Nat.le_sub_of_add_le' hjBudget) (Nat.le_sub_of_add_le' hkBudget)
  have bound := hα _ hInd
  rw [hCard] at bound
  exact bound

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
