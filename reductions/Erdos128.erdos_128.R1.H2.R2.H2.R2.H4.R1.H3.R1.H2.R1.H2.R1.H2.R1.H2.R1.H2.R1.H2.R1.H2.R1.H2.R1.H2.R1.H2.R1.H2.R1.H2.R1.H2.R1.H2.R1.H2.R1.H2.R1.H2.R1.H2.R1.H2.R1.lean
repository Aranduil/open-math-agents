import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Strengthen the density bound in terms of the largest color class. -/

open scoped BigOperators Finset
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (n k A B C x y z : ℚ),
    0<n → 2*k≤n → A<k → B<k → C≤B → B≤A → A+B+C=n →
    B*n^2<50*(k-A)*x → C*n^2<50*(k-A)*y → C*n^2<50*(k-B)*z →
    3*n^2*(n+3*A)<100*(3*k-n)*(x+y+z)

def H2 : Prop :=
 ∀ (V:Type)[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (c:G.Coloring (Fin 3)) (u v:V),
 let g:=G.Adj;let n:=Fintype.card V;let e:=G.edgeSet.ncard;let N:=G.neighborSet;let d x:=(N x).ncard
 let E (S:Set V):=(G.induce S).edgeSet.ncard;let C i:=({x | c x=i}:Set V).ncard
 let B:=n^2;let k:=n/2;let F i:=k-C i
 let S (i:Fin 3×Fin 3):=
   univ.filter fun x=>c x=i.1∧(if g u x then 0 else if g v x then 1 else 2)=i.2
 let A i:=#(S i);let a T:=∑ i∈T,A i
 let p i j:=∑ z∈S j,#((S i).filter fun x=>g x z)
 let w T R:=∑ j∈R,∑ i∈T,(p i j+p j i)
 let b j:=univ.filter fun i:Fin 3×Fin 3=>i.1=j
 let q i j:=w (b i) (b j)/2
 let t T:=∑ x∈T,d x;let L:=23*n/200+1
 let M:=d u+d v
 let U (i:Fin 3×Fin 3):=
   if i.2=0 then d v else if i.2=1 then d u else min ((2*n-1)/5) (M-L)
 let D:=∑ x,d x^2
 G.CliqueFree 3→12≤n→(n%2=0∨21≤n)→B<8*e→25*e<4*B→3*B*(n+3*C 0)<100*(3*k-n)*e→
 C 2≤C 1→C 1≤C 0→n<5*C 2→3*n<10*C 1→
 (∀ I,G.IsIndepSet I→5*I.ncard<2*n)→
 (¬∃ f:V→Fin 5,∀ x y,g x y→f x+1=f y∨f y+1=f x)→
 (∀ x y,¬g x y→2*(N x∪N y).ncard<n)→
 (∀ x,23*n<200*d x)→(∃ x,1000*d x<313*n)→
 (∀ x y,g x y→n≤2*(d x+d y))→
 n*e≤2*D→10*n*e<6*D+n^3→
 3*n*D+8*e^2<2*B*e+6*(∑ x,d x^3)→
 11240*D+931*n^3<14163*n*e→
 (∀ x,4*E (Set.univ\N x)<(n-1-d x)*(n-2*d x))→
 g u v→c u=0→c v=2→500*M<361*n→
 (∀ x y,g x y→ d x+d y ≤ M)→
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
 q 0 1+q 0 2+q 1 2=e→(∀ i j,i≠j→C j*B<50*F i*q i j)→
 (C 1+C 2)*F 1+C 2*F 0<8*(F 0*F 1)→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ G _ c u v
  dsimp only
  intro htf hn hOdd hLo hHi _ h21 h10 h2small h1mid hα hC5 hpair hdeg hmin hsum
    hD hquad hcub hmom hcomp huv hu hv huvSum hmax hR htriple hC4 hbound
    htriangle hcut hTotal hLower hSizes
  let n := Fintype.card V
  let k := n/2
  let C (i : Fin 3) := ({x | c x = i} : Set V).ncard
  let T (i : Fin 3) := univ.filter fun x : V => c x = i
  have hT (i : Fin 3) : #(T i) = C i := by
    have hset : (↑(T i) : Set V) = {x | c x = i} := by ext x; simp [T]
    rw [← Set.ncard_coe_finset, hset]
  have hCard : (∑ i, #(T i)) = n := by
    simpa only [T, Finset.card_univ, n] using
      (Finset.card_eq_sum_card_fiberwise
        (f := fun x : V => c x) (s := univ) (t := univ) (by simp)).symm
  have hC : C 0 + C 1 + C 2 = n := by
    simpa only [Fin.sum_univ_three, hT] using hCard
  have hA : 5 * C 0 < 2 * n := by
    apply hα
    intro x hx y hy _ hxy
    exact c.valid hxy (hx.trans hy.symm)
  change 12 ≤ n at hn
  change C 2 ≤ C 1 at h21
  change C 1 ≤ C 0 at h10
  have hk : 2*k ≤ n := by dsimp [k]; omega
  have hAk : C 0 < k := by dsimp [k]; omega
  have hBk : C 1 < k := h10.trans_lt hAk
  have hkn : n ≤ 3*k := by dsimp [k]; omega
  have hnq : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have hAcast : ((k-C 0 : ℕ) : ℚ) = k-(C 0 : ℕ) := Nat.cast_sub hAk.le
  have hBcast : ((k-C 1 : ℕ) : ℚ) = k-(C 1 : ℕ) := Nat.cast_sub hBk.le
  have density (x y z : ℕ) (hx : C 1*n^2<50*(k-C 0)*x)
      (hy : C 2*n^2<50*(k-C 0)*y) (hz : C 2*n^2<50*(k-C 1)*z) :
      3*n^2*(n+3*C 0)<100*(3*k-n)*(x+y+z) := by
    have hxq : (C 1 : ℚ)*(n : ℚ)^2<50*((k-C 0 : ℕ) : ℚ)*x := by exact_mod_cast hx
    have hyq : (C 2 : ℚ)*(n : ℚ)^2<50*((k-C 0 : ℕ) : ℚ)*y := by exact_mod_cast hy
    have hzq : (C 2 : ℚ)*(n : ℚ)^2<50*((k-C 1 : ℕ) : ℚ)*z := by exact_mod_cast hz
    rw [hAcast] at hxq hyq
    rw [hBcast] at hzq
    have h := h1 n k (C 0) (C 1) (C 2) x y z hnq
      (by exact_mod_cast hk) (by exact_mod_cast hAk) (by exact_mod_cast hBk)
      (by exact_mod_cast h21) (by exact_mod_cast h10) (by exact_mod_cast hC) hxq hyq hzq
    have hcast : ((3*k-n : ℕ) : ℚ) = 3*k-(n : ℚ) := by simp [Nat.cast_sub hkn]
    rw [← hcast] at h
    exact_mod_cast h
  refine h2 V G c u v htf hn hOdd hLo hHi ?_ h21 h10 h2small h1mid hα hC5 hpair hdeg hmin
    hsum hD hquad hcub hmom hcomp huv hu hv huvSum hmax hR htriple hC4 hbound
    htriangle hcut hTotal hLower hSizes
  rw [← hTotal]
  exact density _ _ _ (hLower 0 1 (by decide)) (hLower 0 2 (by decide)) (hLower 1 2 (by decide))

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
