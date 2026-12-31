import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Bound the edge count using the complement of each independent neighborhood and the maximum edge degree sum. -/

open scoped BigOperators Finset
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (x : V),
    let d y := (G.neighborSet y).ncard
    G.CliqueFree 3 → (∀ a b, G.Adj a b → d a + d b ≤ m) →
    G.edgeSet.ncard ≤ (G.induce (Set.univ \ G.neighborSet x)).edgeSet.ncard + d x*(m-d x)

def H2 : Prop :=
 ∀ (V:Type)[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (c:G.Coloring (Fin 3)) (u v:V),
 let g:=G.Adj;let n:=Fintype.card V;let e:=G.edgeSet.ncard;let N:=G.neighborSet;let d x:=(N x).ncard
 let E S:=(G.induce S).edgeSet.ncard;let C i:=({x | c x=i}:Set V).ncard
 let B:=n^2;let k:=n/2;let F i:=k-C i
 let S (i:Fin 3×Fin 3):=univ.filter fun x=>c x=i.1∧(if g u x then 0 else if g v x then 1 else 2)=i.2
 let A i:=#(S i);let a T:=∑ i∈T,A i
 let p i j:=∑ z∈S j,#((S i).filter fun x=>g x z)
 let w T R:=∑ j∈R,∑ i∈T,(p i j+p j i)
 let b j:=univ.filter fun i:Fin 3×Fin 3=>i.1=j
 let q i j:=w (b i) (b j)/2
 let t T:=∑ x∈T,d x;let L:=23*n/200+1
 let M:=d u+d v
 let U (i:Fin 3×Fin 3):=
   if i.2=0 then d v else if i.2=1 then d u else min ((2*n-1)/5) (M-L)
 let D:=∑ x,d x^2;let P:=3*B*(n+3*C 0);let K:=25*(3*k-n)
 G.CliqueFree 3→12≤n→(n%2=0∨21≤n)→B<8*e→25*e<4*B→P<4*K*e→
 C 2≤C 1→C 1≤C 0→n<5*C 2→3*n<10*C 1→
 (∀ I,G.IsIndepSet I→5*I.ncard<2*n)→
 (¬∃ f:V→Fin 5,∀ x y,g x y→f x+1=f y∨f y+1=f x)→
 (∀ x y,¬g x y→2*(N x∪N y).ncard<n)→
 (∀ x,23*n<200*d x)→(∃ x,1000*d x<313*n)→
 (∀ x y,g x y→n≤2*(d x+d y))→
 n*e≤2*D→10*n*e<6*D+n^3→
 3*n*D+8*e^2<2*B*e+6*(∑ x,d x^3)→
 11240*D+931*n^3<14163*n*e→
 (∀ x,let b:=(n-1-d x)*(n-2*d x)
   let p:=4*d x*(M-d x)+b
   4*E (Set.univ\N x)<b∧4*e<p∧P<K*p)→
 g u v→c u=0→c v=2→500*M<361*n→
 (∀ x y,g x y→d x+d y≤M)→
 1000*E (Set.univ\(N u∪N v))<43*B→
 (∃ a b z,¬g a b∧¬g a z∧¬g b z∧n≤2*(N a∪N b∪N z).ncard)→
 (16≤n→∃ a b c d,a≠c∧b≠d∧g a b∧g b c∧g c d∧g d a)→
 (∀ i j,
   let a:=A i;let b:=A j;let p₀:=p j i;let r:=#(S i∩S j)+p₀;
   let W i j:=min (U i*p j i) (A j*t (S i)-L*(A i*A j-p j i))
   a*b*(k+1)+n*r+b*t (S i)+a*t (S j)≤n*(a*b)+r*(k+1)+t (S i∩S j)+W i j+W j i+
     (∑ l,min (A l*(a*b-p₀)) (min (b*p i l) (a*p j l))))→
 (∀ i j l,A l*p i j+A i*p j l+A j*p l i≤2*(A i*A j*A l))→
 (∀ T R r,Disjoint T R→(∀ i∈R,∀ j∈R,p i j=0)→0<a R → r≤a R → a T+r=k→
 a R*B<25*(a R*(∑ i∈T,∑ j∈T,p i j)+r*w T R))→
 q 0 1+q 0 2+q 1 2=e→(∀ i j,i≠j→C j*B<50*F i*q i j)→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ G _ c u v
  dsimp only
  intro htf hn hOdd hLo hHi hDensity h21 h10 h2small h1mid hα hC5 hpair hdeg hmin hsum
    hD hquad hcub hmom hcomp huv hu hv huvSum hmax hR htriple hC4 hbound
    htriangle hcut hTotal hLower _
  let n := Fintype.card V
  let C (i : Fin 3) := ({x | c x=i} : Set V).ncard
  let d (x : V) := (G.neighborSet x).ncard
  let M := d u+d v
  refine h2 V G c u v htf hn hOdd hLo hHi ?_ h21 h10 h2small h1mid hα hC5 hpair hdeg hmin hsum
    hD hquad hcub hmom ?_ huv hu hv huvSum hmax hR htriple hC4 hbound htriangle hcut hTotal hLower
  · convert hDensity using 1; ring
  intro x
  dsimp only
  let b := (n-1-d x)*(n-2*d x)
  let p := 4*d x*(M-d x)+b
  have hc : 4*(G.induce (Set.univ \ G.neighborSet x)).edgeSet.ncard < b := hcomp x
  have he := h1 V G M x htf hmax
  have hp : 4*G.edgeSet.ncard < p := by
    change G.edgeSet.ncard ≤ (G.induce (Set.univ \ G.neighborSet x)).edgeSet.ncard+d x*(M-d x) at he
    calc
      _ ≤ 4*((G.induce (Set.univ \ G.neighborSet x)).edgeSet.ncard+d x*(M-d x)) :=
        Nat.mul_le_mul_left 4 he
      _ = 4*(G.induce (Set.univ \ G.neighborSet x)).edgeSet.ncard+4*(d x*(M-d x)) := by ring
      _ < p := by
        dsimp only [p]
        rw [mul_assoc, Nat.add_comm _ b]
        exact Nat.add_lt_add_right hc _
  change 3*n^2*(n+3*C 0)<100*(3*(n/2)-n)*G.edgeSet.ncard at hDensity
  refine ⟨hc,hp,?_⟩
  change 3*n^2*(n+3*C 0)<25*(3*(n/2)-n)*p
  calc
    _ < 100*(3*(n/2)-n)*G.edgeSet.ncard := hDensity
    _ = 25*(3*(n/2)-n)*(4*G.edgeSet.ncard) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hp.le

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
