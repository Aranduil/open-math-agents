import OMAReductions.R_RiemannZetaValues_irrational_eleven_R3
import Mathlib

open Function Filter
open scoped Classical
namespace OMA.R_RiemannZetaValues_irrational_eleven_R3_H2_R1

def H1 : Prop :=
  ¬ ∀ A D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in atTop,
      let F := fun b : ℕ => Fin (2 ^ b)
      ∃ (r : ℕ) (u v : Fin r → ℕ) (e : Fin r → ℤ)
        (a b c d : ∀ i, F w → F (u i) → F (v i) → ℤ),
        r ≤ 2 ^ (w / D) ∧ (∀ i, u i + v i ≤ w) ∧
        (∀ i, |e i| ≤ (C * w : ℕ) ∧
          (∀ x j k, |a i x j k| ≤ 2 ^ (C * w)) ∧
          (∀ x j k, |b i x j k| ≤ 2 ^ (C * w)) ∧
          (∀ x j k, |c i x j k| ≤ 2 ^ (C * w)) ∧
          (∀ x j k, |d i x j k| ≤ 2 ^ (C * w))) ∧
        ∀ x y z t : F w, ∃ q : ℤ,
          |(if x = z ∧ y = t then (1 : ℝ) else 0) -
            (∑ i, (2 : ℝ) ^ (e i) * ↑(∑ j, ∑ k, ∑ l, ∑ m,
              a i x j m * b i y j l * c i z k l * d i t k m : ℤ)) -
            2 ^ (A * w) * q| ≤ (2 ^ (A * w))⁻¹

def H2 : Prop :=
  (¬ ∀ A D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in atTop, let F := fun b : ℕ => Fin (2 ^ b); ∃ (r : ℕ) (u v : Fin r → ℕ) (e : Fin r → ℤ) (a b c d : ∀ i, F w → F (u i) → F (v i) → ℤ), r ≤ 2 ^ (w / D) ∧ (∀ i, u i + v i ≤ w) ∧ (∀ i, |e i| ≤ (C * w : ℕ) ∧ (∀ x j k, |a i x j k| ≤ 2 ^ (C * w)) ∧ (∀ x j k, |b i x j k| ≤ 2 ^ (C * w)) ∧ (∀ x j k, |c i x j k| ≤ 2 ^ (C * w)) ∧ (∀ x j k, |d i x j k| ≤ 2 ^ (C * w))) ∧ ∀ x y z t : F w, ∃ q : ℤ, |(if x = z ∧ y = t then (1 : ℝ) else 0) - (∑ i, (2 : ℝ) ^ (e i) * ↑(∑ j, ∑ k, ∑ l, ∑ m, a i x j m * b i y j l * c i z k l * d i t k m : ℤ)) - 2 ^ (A * w) * q| ≤ (2 ^ (A * w))⁻¹) →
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

theorem main : H1 → H2 → OMA.R_RiemannZetaValues_irrational_eleven_R3.H2 := by
  intro h g
  exact g h

end OMA.R_RiemannZetaValues_irrational_eleven_R3_H2_R1
