import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Use a cubic lower bound on each block to express the moment bound in block degree sums. -/

open scoped BigOperators Finset
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V I : Type) [Fintype V] [Fintype I] [DecidableEq I]
    (f : V → I) (d : V → ℕ) (Z : ℕ),
    (∑ x,d x^3)≤Z →
    ∀ (r : ℕ) (b : I → ℕ),
      let S i := univ.filter fun x => f x = i
      6*r*(∑ i,b i^2*(∑ x∈S i,d x))≤2*r^3*Z+4*(∑ i,b i^3*#(S i))

def H2 : Prop :=
 ∀(V:Type)[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (c:G.Coloring (Fin 3))(u v:V),
 let g:=G.Adj;let n:=Fintype.card V;let e:=G.edgeSet.ncard;let N:=G.neighborSet;let d x:=(N x).ncard;let E S:=(G.induce S).edgeSet.ncard;let C i:=({x|c x=i}:Set V).ncard;let F:=Set.univ;let B:=n^2;let k:=n/2
 let I:=Fin 3×Fin 3;let S (i:I):=univ.filter fun x=>c x=i.1∧(if g u x then 0 else if g v x then 1 else 2)=i.2
 let A i:=#(S i);let a T:=∑ i∈T,A i;let p i j:=∑ z∈S j,#((S i).filter fun x=>g x z)
 let w T R:=∑ j∈R,∑ i∈T,(p i j+p j i);let b j:=univ.filter fun i:I=>i.1=j
 let q i j:=w (b i) (b j)/2;let t T:=∑ x∈T,d x;let L:=23*n/200+1
 let M:=d u+d v;let U (i:I):=if i.2=0 then d v else if i.2=1 then d u else min ((2*n-1)/5) (M-L)
 let D:=∑ x,d x^2;let Z:=(2*B*e+(4*M+2)*D-(8*e^2+3*n*D+2*(n+1)*e+4*k*(M*e-D)))/2
 G.CliqueFree 3→12≤n→(n%2=0∨21≤n)→B<8*e→25*e<4*B→3*B*(n+3*C 0)<100*(3*k-n)*e→
 C 2≤C 1→C 1≤C 0→n<5*C 2→3*n<10*C 1→(∀ I,G.IsIndepSet I→5*I.ncard<2*n)→
 (¬∃ f:V→Fin 5,∀ x y,g x y→f x+1=f y∨f y+1=f x)→
 (∀ x y,¬g x y→2*(N x∪N y).ncard<n)→
 (∀ x,23*n<200*d x)→(∃ x,1000*d x<313*n)→
 (∀ x y,g x y→n≤2*(d x+d y)∧d x+d y≤M)→n*e≤2*D→10*n*e<6*D+n^3→
 3*n*D+8*e^2<2*B*e+6*Z→11240*D+931*n^3<14163*n*e→
 (∀(r:ℕ)(b:I→ℕ),6*r*(∑ i,b i^2*t (S i))≤2*r^3*Z+4*(∑ i,b i^3*A i))→
 (∀ x,let z:=d x;let b:=(n-1-z)*(n-2*z);4*E (F\N x)<b∧4*e<4*z*(M-z)+b)→
 g u v→c u=0→c v=2→500*M<361*n→1000*E (F\(N u∪N v))<43*B→
 (∃ a b z,¬g a b∧¬g a z∧¬g b z∧n≤2*(N a∪N b∪N z).ncard)→(16≤n→∃ a b c d,a≠c∧b≠d∧g a b∧g b c∧g c d∧g d a)→
 (∀ i j,
 let a:=A i;let b:=A j;let r:=#(S i∩S j)+p j i;let W i j:=min (U i*p j i) (A j*t (S i)-L*(A i*A j-p j i))
 a*b*(k+1)+n*r+b*t (S i)+a*t (S j)≤n*(a*b)+r*(k+1)+t (S i∩S j)+W i j+W j i+
 (∑ l,min (A l*(a*b-p j i)) (min (b*p i l) (a*p j l))))→
 (∀ i j l,A l*p i j+A i*p j l+A j*p l i≤2*(A i*A j*A l))→
 (∀ T R r,Disjoint T R→(∀ i∈R,∀ j∈R,p i j=0)→0<a R→ r≤a R→a T+r=k→
 a R*B<25*(a R*(∑ i∈T,∑ j∈T,p i j)+r*w T R))→
 q 0 1+q 0 2+q 1 2=e→(∀ i j,i≠j→C j*B<50*(k-C i)*q i j)→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ G _ c u v
  dsimp only
  intro htf hn hOdd hLo hHi hDensity h21 h10 h2small h1mid hα hC5 hpair hdeg hmin hsum
    hD hquad hcub hmom hMoment hcomp huv hu hv huvSum hmax hR htriple hC4 hbound
    htriangle hcut hTotal hLower
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let d (x : V) := (G.neighborSet x).ncard
  let M := d u+d v
  let D := ∑ x, d x^2
  let J := ∑ x, d x^3
  let X := 8*e^2+3*n*D+2*(n+1)*e+4*(n/2)*(M*e-D)
  let Y := 2*n^2*e+(4*M+2)*D
  let f (x : V) : Fin 3 × Fin 3 := (c x, if G.Adj u x then 0 else if G.Adj v x then 1 else 2)
  change 8*e^2+3*n*D+2*J+2*(n+1)*e+4*(n/2)*(M*e-D)≤Y at hMoment
  have hUpper : X+2*J≤Y := by
    dsimp only [X]
    linarith only [hMoment]
  let Z := (Y-X)/2
  have hJ : J≤Z := by
    dsimp only [Z]
    omega
  have hCubicUpper : 3*n*D+8*e^2<2*n^2*e+6*Z := by
    calc
      _ < 2*n^2*e+6*J := hcub
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left 6 hJ) _
  have hBlocks := h1 V (Fin 3 × Fin 3) f d Z hJ
  dsimp only at hBlocks
  have hFilter (i : Fin 3 × Fin 3) :
      (univ.filter fun x => f x = i) =
        univ.filter (fun x => c x=i.1 ∧ (if G.Adj u x then 0 else if G.Adj v x then 1 else 2)=i.2) := by
    rcases i with ⟨i,j⟩
    ext x
    simp only [mem_filter, f, Prod.mk.injEq]
  simp_rw [hFilter] at hBlocks
  exact h2 V G c u v htf hn hOdd hLo hHi hDensity h21 h10 h2small h1mid hα hC5 hpair hdeg hmin
    (fun x y hxy => ⟨hsum x y hxy, hmax x y hxy⟩) hD hquad hCubicUpper hmom hBlocks hcomp huv hu hv huvSum hR htriple hC4 hbound
    htriangle hcut hTotal hLower

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
