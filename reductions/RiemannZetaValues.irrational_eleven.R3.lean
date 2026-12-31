import FormalConjectures.Wikipedia.RiemannZetaValues
import Mathlib

open Function Filter
open scoped Classical
namespace OMA.R_RiemannZetaValues_irrational_eleven_R3

def H1 : Prop :=
  ∀ k : ℕ, 1 < k → riemannZeta k = ((∑' n : ℕ, 1 / (n : ℝ) ^ k : ℝ) : ℂ)

def H2 : Prop :=
  ∀ (I X Y Z:Type) [Fintype I] [Fintype X] [Fintype Y] [Fintype Z] [Nonempty I] [Nonempty X] [Nonempty Y] (a:X→ X→ Z) (g v t c r l:ℝ),
  let b (T:Type) [Fintype T] := Real.logb 2 (Fintype.card T)
  let m:=b X+b Y
  let n:=b I+m
  (∀ w,Injective fun x=>a x w)→ (∀ x,Injective (a x))→ b Z≤b X+c→ 0<g→ g≤1/10→ 0≤v→ 0≤t→ 10≤c→ 1000*c≤g * (b X+2*b Y-v-2*t)→ c≤r→ g * m≤r→ r≤l→ n≤l→ 
  let A:=I×X×Y
  let B:=Z×Y
  let W:=X×Y
  let D:=A×B
  let E:=A×W
  let h:=fun (d:D) (e:E)=>let ((i,w,j),x,y):=e;if d=((i,w,y),a x w,j) then (1:ℤ) else 0
  ∃ k:ℕ,0<k∧ ∃ f:(Fin k→ D×E)→ ℤ,(∀ i,|(f i:ℝ)|≤(2:ℝ)^(r^20*l*k))∧ 
  (∑ i, f i*∏ j,h (i j).1 (i j).2)≠0∧ 
  ∀ (K:Type) [Field K] [CharZero K] (S:Type) [Fintype S] (P U V:S→ Type) [∀ i,Fintype (P i)] [∀ i,Fintype (U i)] [∀ i,Fintype (V i)] (M:S→ Matrix D E K) (N T:Matrix D E K),
  (Fintype.card S:ℝ)≤2^v→ (∀ i,(Fintype.card (U i):ℝ)≤2^t∧ 2*√g * b (V i)≤c∧ b (V i)≤l)→ 
  (∑ i, (Fintype.card (P i):ℝ)*Fintype.card (U i))≤2^(n+c)→ 
  (∀ i,∃(p q:A→ P i→ U i→ K) (d:P i→ P i→ V i→ K) (e:B→ W→ U i→ U i→ V i→ K),∀ z w x y,M i (z,w) (x,y)= ∑ a,∑ b,∑ j,∑ u,∑ v,p x a j*q z b u*d a b v*e w y j u v)→ 
  (N.rank:ℝ)≤2^(n+m-1000*r)→ ∀ j:ℕ,(j:ℝ)≤1/r^5*k→ 
  ∑ i, (f i:K)*(∏ u,let x:=i u;Polynomial.C (((∑ s,M s)+N) x.1 x.2)+Polynomial.X*Polynomial.C (T x.1 x.2)).coeff j=0

def H3 : Prop :=
  (∀ (I X Y Z:Type) [Fintype I] [Fintype X] [Fintype Y] [Fintype Z] [Nonempty I] [Nonempty X] [Nonempty Y] (a:X→ X→ Z) (g v t c r l:ℝ),
  let b (T:Type) [Fintype T] := Real.logb 2 (Fintype.card T)
  let m:=b X+b Y
  let n:=b I+m
  (∀ w,Injective fun x=>a x w)→ (∀ x,Injective (a x))→ b Z≤b X+c→ 0<g→ g≤1/10→ 0≤v→ 0≤t→ 10≤c→ 1000*c≤g * (b X+2*b Y-v-2*t)→ c≤r→ g * m≤r→ r≤l→ n≤l→ 
  let A:=I×X×Y
  let B:=Z×Y
  let W:=X×Y
  let D:=A×B
  let E:=A×W
  let h:=fun (d:D) (e:E)=>let ((i,w,j),x,y):=e;if d=((i,w,y),a x w,j) then (1:ℤ) else 0
  ∃ k:ℕ,0<k∧ ∃ f:(Fin k→ D×E)→ ℤ,(∀ i,|(f i:ℝ)|≤(2:ℝ)^(r^20*l*k))∧ 
  (∑ i, f i*∏ j,h (i j).1 (i j).2)≠0∧ 
  ∀ (K:Type) [Field K] [CharZero K] (S:Type) [Fintype S] (P U V:S→ Type) [∀ i,Fintype (P i)] [∀ i,Fintype (U i)] [∀ i,Fintype (V i)] (M:S→ Matrix D E K) (N T:Matrix D E K),
  (Fintype.card S:ℝ)≤2^v→ (∀ i,(Fintype.card (U i):ℝ)≤2^t∧ 2*√g * b (V i)≤c∧ b (V i)≤l)→ 
  (∑ i, (Fintype.card (P i):ℝ)*Fintype.card (U i))≤2^(n+c)→ 
  (∀ i,∃(p q:A→ P i→ U i→ K) (d:P i→ P i→ V i→ K) (e:B→ W→ U i→ U i→ V i→ K),∀ z w x y,M i (z,w) (x,y)= ∑ a,∑ b,∑ j,∑ u,∑ v,p x a j*q z b u*d a b v*e w y j u v)→ 
  (N.rank:ℝ)≤2^(n+m-1000*r)→ ∀ j:ℕ,(j:ℝ)≤1/r^5*k→ 
  ∑ i, (f i:K)*(∏ u,let x:=i u;Polynomial.C (((∑ s,M s)+N) x.1 x.2)+Polynomial.X*Polynomial.C (T x.1 x.2)).coeff j=0) →
  AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun
    | (none : Option ℕ) => (Real.pi : ℂ)
    | some n => riemannZeta (2 * n + 3))

theorem main : H1 → H2 → H3 → type_of% @RiemannZetaValues.irrational_eleven := by
  intro hseries hcore htransfer
  have hfamily := htransfer hcore
  have ht := hfamily.transcendental (some 4)
  change Transcendental (algebraicClosure ℚ ℂ) (riemannZeta (2 * ((4 : ℕ) : ℂ) + 3)) at ht
  norm_num at ht
  have h : Transcendental ℚ (riemannZeta 11) :=
    ht.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective
  have h11 := hseries 11 (by decide)
  norm_num only [Nat.cast_ofNat] at h11
  refine ⟨_, ?_, h11⟩
  apply Transcendental.irrational
  apply (transcendental_algebraMap_iff (algebraMap ℝ ℂ).injective).mp
  rw [h11] at h
  exact h

end OMA.R_RiemannZetaValues_irrational_eleven_R3
