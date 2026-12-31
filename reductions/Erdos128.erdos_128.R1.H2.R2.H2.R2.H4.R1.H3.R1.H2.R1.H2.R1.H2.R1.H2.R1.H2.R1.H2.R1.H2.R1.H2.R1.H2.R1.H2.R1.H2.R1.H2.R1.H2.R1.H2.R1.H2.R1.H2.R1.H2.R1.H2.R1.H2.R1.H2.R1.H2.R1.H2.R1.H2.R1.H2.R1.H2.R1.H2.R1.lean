import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Use affine lower bounds for the quadratic block moment. Express each block
degree sum as the sum of the incident edge counts in the partition. -/

open scoped BigOperators Finset
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (I : Type) [Fintype I] (A T : I → ℕ) (L Z : ℕ),
    (∀ i, A i = 0 → T i = 0) →
    (∀ b : I → ℚ,
      (∑ i, (3*b i^2*T i-2*b i^3*A i+(2*b i+L)*(T i-b i*A i)^2/A i)) ≤ (Z : ℚ)) →
    ∀ b r : I → ℚ, 0 ≤ b →
      (∑ i, (3*b i^2*T i-2*b i^3*A i+(2*b i+L)*r i*(2*T i-(2*b i+r i)*A i))) ≤ (Z : ℚ)

def H2 : Prop :=
 ∀(V:Type)[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (c:G.Coloring (Fin 3))(u v:V),
 let g:=G.Adj;let n:=Fintype.card V;let e:=G.edgeSet.ncard;let N:=G.neighborSet;let d:=Set.ncard∘N;let E S:=(G.induce S).edgeSet.ncard;let C i:=({x|c x=i}:Set V).ncard;let B:=n^2;let k:=n/2
 let I:=Fin 3×Fin 3;let S (i:I):=univ.filter fun x=>c x=i.1∧(if g u x then 0 else if g v x then 1 else 2)=i.2
 let A:=card∘S;let a T:=∑i∈T,A i;let p i j:=∑z∈S j,#((S i).filter fun x=>g x z)
 let w T R:=∑j∈R,∑i∈T,(p i j+p j i);let b j:=univ.filter fun i:I=>i.1=j
 let q i j:=w (b i) (b j)/2;let t T:=∑x∈T,d x;let T i:=∑j,p j i;let L:=23*n/200+1
 let M:=d u+d v;let U (i:I):=if i.2=0 then d v else if i.2=1 then d u else min ((2*n-1)/5) (M-L)
 let D:=∑x,d x^2;let Z:=(2*B*e+(4*M+2)*D-(8*e^2+3*n*D+2*(n+1)*e+4*k*(M*e-D)))/2
 G.CliqueFree 3→12≤n→(n%2=0∨21≤n)→B<8*e→25*e<4*B→3*B*(n+3*C 0)<100*(3*k-n)*e→
 C 2≤C 1→C 1≤C 0→n<5*C 2→3*n<10*C 1→(∀I,G.IsIndepSet I→5*I.ncard<2*n)→
 (¬∃f:V→Fin 5,∀x y,g x y→f x+1=f y∨f y+1=f x)→
 (∀x y,¬g x y→2*(N x∪N y).ncard<n)→
 (∀x,23*n<200*d x)→(∃x,1000*d x<313*n)→
 (∀x y,g x y→n≤2*(d x+d y)∧d x+d y≤M)→n*e≤2*D→10*n*e<6*D+n^3→
 3*n*D+8*e^2<2*B*e+6*Z→11240*D+931*n^3<14163*n*e→
 (∀b r:I→ℚ,0≤b→(∑i,(3*b i^2*T i-2*b i^3*A i+(2*b i+L)*r i*(2*T i-(2*b i+r i)*A i)))≤(Z:ℚ))→
 (∀x,let z:=d x;let b:=(n-1-z)*(n-2*z);4*E (Set.univ\N x)<b∧4*e<4*z*(M-z)+b)→
 g u v→c u=0→c v=2→500*M<361*n→1000*E (Set.univ\(N u∪N v))<43*B→(∃a b z,¬g a b∧¬g a z∧¬g b z∧n≤2*(N a∪N b∪N z).ncard)→(16≤n→∃a b c d,a≠c∧b≠d∧g a b∧g b c∧g c d∧g d a)→
 (∀i j,let a:=A i;let b:=A j;let r:=#(S i∩S j)+p j i;let W i j:=min (U i*p j i) (A j*T i-L*(A i*A j-p j i))
 a*b*(k+1)+n*r+b*T i+a*T j≤n*(a*b)+r*(k+1)+t (S i∩S j)+W i j+W j i+
 (∑l,min (A l*(a*b-p j i)) (min (b*p i l) (a*p j l))))→
 (∀i j l,A l*p i j+A i*p j l+A j*p l i≤2*(A i*A j*A l))→
 (∀T R r,Disjoint T R→(∀i∈R,∀j∈R,p i j=0)→0<a R→ r≤a R→a T+r=k→
 a R*B<25*(a R*(∑i∈T,∑j∈T,p i j)+r*w T R))→
 q 0 1+q 0 2+q 1 2=e→(∀i j,i≠j→C j*B<50*(k-C i)*q i j)→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ G _ c u v
  dsimp only
  intro htf hn hOdd hLo hHi hDensity h21 h10 h2small h1mid hα hC5 hpair hdeg hmin hsum
    hD hquad hcub hmom hCurved hcomp huv hu hv huvSum hR htriple hC4 hbound
    htriangle hcut hTotal hLower
  let I := Fin 3 × Fin 3
  let f : V → I := fun x => (c x, if G.Adj u x then 0 else if G.Adj v x then 1 else 2)
  let S (i : I) := univ.filter fun x => c x = i.1 ∧ (f x).2 = i.2
  let A (i : I) := #(S i)
  let T (i : I) := ∑ x ∈ S i, (G.neighborSet x).ncard
  let p (i j : I) := ∑ z ∈ S j, #((S i).filter fun x => G.Adj x z)
  have hEmpty (i : I) (h : A i = 0) : T i = 0 := by
    have hS : S i = ∅ := Finset.card_eq_zero.mp h
    simp [T, hS]
  have hDegree (i : I) : (∑ j, p j i) = T i := by
    dsimp only [p, T]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hCard (j : I) : #((S j).filter fun x => G.Adj x z) =
        #((univ.filter fun x => G.Adj x z).filter fun x => f x = j) := by
      congr 1
      ext x
      simp only [S, mem_filter, mem_univ, true_and]
      rw [show (f x = j) ↔ (c x = j.1 ∧ (f x).2 = j.2) from Prod.ext_iff]
      exact and_comm
    simp_rw [hCard]
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    rw [Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _)]
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext x
    simp [G.adj_comm]
  let L := 23*Fintype.card V/200+1
  let d (x : V) := (G.neighborSet x).ncard
  let n := Fintype.card V
  let k := n/2
  let M := d u+d v
  let U (i : I) := if i.2=0 then d v else if i.2=1 then d u else min ((2*n-1)/5) (M-L)
  let t (R : Finset V) := ∑ x∈R,d x
  refine h2 V G c u v htf hn hOdd hLo hHi hDensity h21 h10 h2small h1mid hα hC5 hpair hdeg
    hmin hsum hD hquad hcub hmom ?_ hcomp huv hu hv huvSum hR htriple hC4 ?_ htriangle hcut hTotal hLower
  · intro b r hb
    change (∑ i, (3*b i^2*(∑ j,p j i)-2*b i^3*A i+
      (2*b i+L)*r i*(2*(∑ j,p j i)-(2*b i+r i)*A i))) ≤ (_ : ℚ)
    simp only [hDegree]
    exact h1 I A T L _ hEmpty hCurved b r hb
  · intro i j
    let a := A i
    let b := A j
    let r := #(S i∩S j)+p j i
    change a*b*(k+1)+n*r+b*(∑ l,p l i)+a*(∑ l,p l j) ≤
      n*(a*b)+r*(k+1)+t (S i∩S j)+
        min (U i*p j i) (A j*(∑ l,p l i)-L*(A i*A j-p j i))+
        min (U j*p i j) (A i*(∑ l,p l j)-L*(A j*A i-p i j))+
        (∑ l,min (A l*(a*b-p j i)) (min (b*p i l) (a*p j l)))
    simp only [hDegree]
    exact hbound i j

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
