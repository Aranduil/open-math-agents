import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Recover the scalar parameters from the block data and specialize both moment bounds. -/

open scoped BigOperators Finset
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
 ∀ (a t : Fin 3 × Fin 3 → ℚ),
 let x i := t i / a i
 (∑ i, (2*x i*t i-(x i)^2*a i)) = ∑ i, a i*(x i)^2 ∧
 (∑ i, (3*(x i)^2*t i-2*(x i)^3*a i)) = ∑ i, a i*(x i)^3

def H2 : Prop :=
 ∀(A:Fin 3×Fin 3 → ℕ)(p:Fin 3×Fin 3 → Fin 3×Fin 3 → ℕ),
 let I:=Fin 3×Fin 3;let a R:=∑i∈R,A i;let F j:=univ.filter fun i:I=>i.1=j;let K j:=univ.filter fun i:I=>i.2=j
 let n:=a univ;let u:=a (K 0);let v:=a (K 1);let C j:=a (F j)
 let w T R:=∑j∈R,∑i∈T,(p i j+p j i);let q i j:=w (F i) (F j)/2;let T i:=∑j,p j i
 let e:=q 0 1+q 0 2+q 1 2;let B:=n^2;let k:=n/2;let L:=23*n/200+1;let M:=u+v
 let U (i:I):=if i.2=0 then v else if i.2=1 then u else min ((2*n-1)/5) (M-L)
 let D:=(14163*n*e-931*n^3-1)/11240;let C':=min D (M*e)
 let Z:=(2*B*e+(4*M+2)*C'-(8*e^2+3*n*C'+2*(n+1)*e+4*k*(M*e-C')))/2
 12≤n → (n%2=0∨21≤n) → B<8*e → 25*e<4*B → 3*B*(n+3*C 0)<100*(3*k-n)*e →
 C 2≤C 1 → C 1≤C 0 → n<5*C 2 → 3*n<10*C 1 → 5*C 0<2*n →
 0<A (0,1) → 0<A (2,0) →
 n≤2*M → 500*M<361*n → 1000*L<313*n →
 (∀z∈({u,v,L}:Finset ℕ),4*e<4*z*(M-z)+(n-1-z)*(n-2*z)) →
 n*e≤2*D → 10*n*e<6*D+n^3 → 3*n*C'+8*e^2<2*B*e+6*Z →
 (∑i,T i)=2*e → (∀i,L*A i≤T i∧T i≤U i*A i) →
 (∀i j,p i j=p j i∧p i j≤A i*A j∧(i.1=j.1∨(i.2=j.2∧i.2≠2) → p i j=0)) →
 500*(∑i∈K 2,∑j∈K 2,p i j)<43*B →
 (∀R, (∀i∈R,∀j∈R,p i j=0) → 5*a R<2*n) →
 2*(∑i∈(K 0)ᶜ,∑j∈(K 0)ᶜ,p i j)<(n-1-u)*(n-2*u) →
 2*(∑i∈(K 1)ᶜ,∑j∈(K 1)ᶜ,p i j)<(n-1-v)*(n-2*v) →
 (∑i,(A i:ℚ)*((T i:ℚ)/A i)^2)≤(D:ℚ) → (∑i,(A i:ℚ)*((T i:ℚ)/A i)^3)≤(Z:ℚ) →
 (∀i j,let a:=A i;let b:=A j;let r:=(if i=j then a else 0)+p j i
 let W i j:=min (U i*p j i) (A j*T i-L*(A i*A j-p j i))
 a*b*(k+1)+n*r+b*T i+a*T j≤n*(a*b)+r*(k+1)+(if i=j then T i else 0)+W i j+W j i+
 (∑l,min (A l*(a*b-p j i)) (min (b*p i l) (a*p j l)))) →
 (∀i j l,A l*p i j+A i*p j l+A j*p l i≤2*(A i*A j*A l)) →
 (∀T R r,Disjoint T R → (∀i∈R,∀j∈R,p i j=0) → 0<a R → r≤a R → a T+r=k →
 a R*B<25*(a R*(∑i∈T,∑j∈T,p i j)+r*w T R)) →
 (∀i j,i≠j → C j*B<50*(k-C i)*q i j) → False

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n e u v A p
  dsimp only
  intro hn ho hlo hhi hdens h21 h10 hsmall hmid hbig hmass hu hv ha hb hhalf hM
    hLm hE hd1 hd2 hd3 hsum hdeg hp hK hind hK0 hK1 hsq hcubic hpair htri hcut hq hqcut
  classical
  let I := Fin 3 × Fin 3
  let T (i : I) := ∑ j, p j i
  let x (i : I) : ℚ := (T i : ℚ) / (A i : ℚ)
  have hx (i : I) : 0 ≤ x i := by
    exact div_nonneg (Nat.cast_nonneg (T i)) (Nat.cast_nonneg (A i))
  obtain ⟨hs, hc⟩ := h1 (fun i => (A i : ℚ)) (fun i => (T i : ℚ))
  have hs' := hsq x
  change (∑ i, (2*x i*(T i:ℚ)-(x i)^2*(A i:ℚ))) ≤ _ at hs'
  rw [show (∑ i, (2*x i*(T i:ℚ)-(x i)^2*(A i:ℚ))) =
    ∑ i, (A i:ℚ)*(x i)^2 from hs] at hs'
  have hc' := hcubic x (fun _ => 0) hx
  simp only [mul_zero, zero_mul, add_zero] at hc'
  change (∑ i, (3*(x i)^2*(T i:ℚ)-2*(x i)^3*(A i:ℚ))) ≤ _ at hc'
  rw [show (∑ i, (3*(x i)^2*(T i:ℚ)-2*(x i)^3*(A i:ℚ))) =
    ∑ i, (A i:ℚ)*(x i)^3 from hc] at hc'
  subst n
  subst u
  subst v
  subst e
  exact h2 A p hn ho hlo hhi hdens h21 h10 hsmall hmid hbig ha hb hhalf hM
    hLm hE hd1 hd2 hd3 hsum hdeg hp hK hind hK0 hK1 hs' hc' hpair htri hcut hqcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
