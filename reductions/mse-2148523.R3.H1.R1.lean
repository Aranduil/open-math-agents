import OMAReductions.R_mse_2148523_R3
namespace OMA.R_mse_2148523_R3_H1_R1
open Real Filter OMA.R_mse_2148523_R3
open scoped Classical

def H1 : Prop :=
  ¬ ∀ A D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in atTop,
    let L := Fin (2 ^ w)
    ∃ (r : ℕ) (u v : Fin r → ℕ) (e : Fin r → ℤ)
      (f g h k : ∀ i, L → Fin (2 ^ u i) → Fin (2 ^ v i) → ℤ),
      r ≤ 2 ^ (w / D) ∧
      (∀ i, u i + v i ≤ w ∧ |e i| ≤ (C * w : ℕ) ∧
        (∀ x a b, |f i x a b| ≤ 2 ^ (C * w)) ∧
        (∀ x a b, |g i x a b| ≤ 2 ^ (C * w)) ∧
        (∀ x a b, |h i x a b| ≤ 2 ^ (C * w)) ∧
        (∀ x a b, |k i x a b| ≤ 2 ^ (C * w))) ∧
      ∀ x y z t : L, ∃ p : ℤ,
        |(if x = z ∧ y = t then (1 : ℝ) else 0)
         - (∑ i, (2 : ℝ) ^ (e i) *
           ↑(∑ a, ∑ b, ∑ c, ∑ d, f i x a d * g i y a c * h i z b c * k i t b d))
         - 2 ^ (A * w) * p| ≤ (2 ^ (A * w))⁻¹

def H2 : Prop :=
  (¬∀A D:ℕ,0<D→∃C:ℕ,∀ᶠ w:ℕ in atTop,
 let L:=Fin (2^w);
 ∃(r:ℕ)(u v:Fin r→ℕ)(e:Fin r→ℤ)(f:∀i,Fin 4→L→Fin (2^u i)→Fin (2^v i)→ℤ),r≤2^(w/D)∧
 (∀i,u i+v i≤w∧|e i|≤(C*w:ℕ)∧∀j x a b,|f i j x a b|≤2^(C*w))∧
 ∀x y z t:L,∃p:ℤ,|(if x=z∧y=t then (1:ℝ) else 0)-(∑i,(2:ℝ)^e i*↑(∑a,∑b,∑c,∑d,f i 0 x a d*f i 1 y a c*f i 2 z b c*f i 3 t b d))-2^(A*w)*p|≤(2^(A*w))⁻¹) → ∀(K:Subfield ℂ)[NumberField K],Complex.I∈K→
  let P:=EuclideanSpace ℝ (Fin 2)
  let R:=fun (A X:Type)=>A→X→X→Prop
  let L:=fun {A X}(r:R A X)=>(∀a,Equivalence (r a))∧(∀x y,(∀a,r a x y)→x=y)∧∀ _:X,∀f:A→X,∃x,∀a,r a x (f a)
  let D:=fun {A X}(r:R A X)=>Finite X∧Nonempty X∧L r
  ∃v:∀{X},R P X→(X→ℂ)→ℝ,
  (∀{X}(r:R P X),D r→v r 0=0∧∀t,0≤v r t)∧
  (∀{X Y}(r:R P X)(s:R P Y),D r→D s→∀(t:X→ℂ)(a:Finset P)(c:ℂ)(f:P→X→Y→ℂ),
  (∀i x y z w,r i x y→s i z w→f i x z=f i y w)→v s (fun y=>∑ᶠ x,t x*(c*∏i∈a,f i x y))≤v r t)∧
  (∀{I}[Fintype I]{X:I→Type}(r:∀i,R P (X i)),(∀i,D (r i))→∀t:(∀i,X i→ℂ),v (X:=∀i,X i) (fun p x y=>∀i,r i p (x i) (y i)) (fun x=>∏i,t i (x i))=∏i,v (r i) (t i))∧
  (∀s:Finset P,∃c:ℝ,0≤c∧∀{X}(r:R P X),D r→(∀a x y,¬r a x y→a∈s)→∀{I:Type}[Fintype I][Nonempty I](t:I→X→ℂ),∃i,v r (∑i,t i)≤v r (t i)*2^(c*logb 2 (Nat.card I)))∧
  (∀a b:P,let S:Finset P:={a,b};logb 2 (v (X:=S→Bool) (fun p x y=>∀i,p=i.val→x i=y i) (fun x=>if ∀i j,x i=x j then 1 else 0))=dist a b)∧
  (∀{A X}(r:R A X),D r→∀t:X→ℂ,let f:=fun p:A→P=>logb 2 (v (fun i x y=>∀j,p j=i→ r j x y) t);
  ∀p q(a b:ℝ),0≤a→0≤b→f (a•p+b•q)≤a*f p+b*f q)∧
  ∀{X}[Fintype X](r:R P X),D r→∀t:X→K,t≠0→(∀x,IsIntegral ℤ (t x))→∀(a:(K→+*ℂ)→ℝ)(b d:ℝ),0<d→(∑i,(a i+b))<0→
   ¬∀ᶠ n:ℕ in atTop,
  let F:=Fin n→X;let C:=fun E:F→K=>v (X:=F) (fun i x y=>∀j,r i (x j) (y j)) (fun x=>↑((∏j,t (x j))-E x))≤exp (n*(log (v r (K.subtype∘t))-d));
  (∀i:K→+*ℂ,∃E,C E∧‖WithLp.toLp 2 (i∘E)‖≤exp (n*a i))∧∃E,C E∧∃(k:ℤ)(m:ℕ),Odd m∧(2:ℝ)^(-k)≤exp (n*b)∧∀x,IsIntegral ℤ (E x*2^(-k)*m)

def H3 : Prop :=
  (∃c:ℝ,0<c∧∀ᶠ x:ℝ in atTop, |(∑ p∈(finite_log_le x).toFinset,log p.val)-exp x|≤exp (x-c*√x))∧ (∃c:ℝ,0<c∧∀ᶠ x:ℝ in atTop, ∀y:ℝ,x≤y→∀s:Finset Nat.Primes, (∀p:Nat.Primes,x<log p.val→log p.val<y→p∈s)→ (∀p∈s,x≤log p.val∧log p.val≤y)→ |(∑ p∈s,log p.val/p.val)-(y-x)|≤exp (-c*√x))∧ (∃c:ℝ,0<c∧∀ᶠ x:ℝ in atTop, ∃p:Nat.Primes,x<log p.val∧log p.val<x+exp (-c*√x))

theorem main : H1 → H2 → H3 → OMA.R_mse_2148523_R3.H1 := by
  intro hc hh hp
  refine ⟨hh ?_, hp⟩
  intro hx
  apply hc
  intro A D hD
  obtain ⟨C,hC⟩ := hx A D hD
  refine ⟨C, ?_⟩
  filter_upwards [hC] with w hw
  obtain ⟨r,u,v,e,f,hr,hs,he⟩ := hw
  exact ⟨r,u,v,e,fun i => f i 0,fun i => f i 1,fun i => f i 2,fun i => f i 3,
    hr,fun i => ⟨(hs i).1,(hs i).2.1,(hs i).2.2 0,(hs i).2.2 1,(hs i).2.2 2,(hs i).2.2 3⟩,he⟩
end OMA.R_mse_2148523_R3_H1_R1
