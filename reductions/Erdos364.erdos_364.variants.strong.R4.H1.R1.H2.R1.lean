import OMAReductions.R_Erdos364_erdos_364_variants_strong_R4_H1_R1
/-!
Reduction R1 of `Erdos364.erdos_364.variants.strong.R4.H1.R1.H2`: split the implication
from `¬ CrossingRule` to the uniform effective Granville radical inequality at the
rational arithmetic price interface `HasPrice ℚ` (`OAI.NumberTheory.ABC.HeightPrice.Close`).

Isolating the `ℚ` cold price (with menu and finite-place product-formula comparison)
using canonical finitely supported product formats `∀ p, Fin (d p + 1)` avoids defining
custom structures in the reduction and keeps both step proofs under the 1,850 KiB
default proof limit without `tools/large_proofs.txt`.

Attribution:
- Adapted from `saasom/effective-granville-ridout-roth` and
  `PalomarArchive/saasom--erdos-364-strong--e734fdb2ded1`, Copyright Sigurd Høystad
  and collaborators, licensed under Apache-2.0.
- Transitively adapts Apache-2.0 modules from `openai/math`
  (`0a7d702ba75db81ba09de7600adeefcd637588c1`).
- Problem definitions and statement adapted from `google-deepmind/formal-conjectures`,
  Copyright 2025 The Formal Conjectures Authors, licensed under Apache-2.0.
- Credit: @wojcik-kacper
-/

namespace OMA.R_Erdos364_erdos_364_variants_strong_R4_H1_R1_H2_R1

open Filter Finset Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

/-- From `¬ CrossingRule` to existence of a homogeneous cold price over `ℚ`
satisfying the menu inequality and finite-place product-formula comparison. -/
def H1 : Prop :=
  (¬∀ A D:ℕ,0<D→∃ C:ℕ,∀ᶠ w in atTop,∃(r:ℕ)(u v:Fin r→ℕ)
(t:Fin 4→∀ i,Fin (2^w)→Fin (2^(u i))→Fin (2^(v i))→ℤ)(e:Fin r→ℤ),
r≤2^(w/D)∧(∀ i,u i+v i≤w∧|e i|≤(C*w:ℕ)∧∀ l x j a,|t l i x j a|≤2^(C*w))∧
∀ x₁ x₂ x₃ x₄,∃ z:ℤ,|(if x₁=x₃∧x₂=x₄ then (1:ℝ) else 0)-
∑ i,(2:ℝ)^(e i)*↑(∑ j,∑ k,∑ a,∑ b,t 0 i x₁ j b*t 1 i x₂ j a*t 2 i x₃ k a*t 3 i x₄ k b)-
2^(A*w)*z|≤(2^(A*w))⁻¹)→
(let P:=EuclideanSpace ℝ (Fin 2);
let I:=fun d:P→₀ℕ=>∀ p,Fin (d p+1);
let W:=fun s:Finset P=>if h:s.Nonempty then √(2*π)*∫ g,s.sup' h (⟪g,·⟫) ∂stdGaussian P else 0;
let lb:=fun x:ℝ=>if x=0 then (⊥:WithBot ℝ) else log x;
let A:=fun(v:Option Nat.Primes)(x:ℚ)=>v.elim |(x:ℝ)| fun q=>padicNorm q.1 x;
let Pr:=fun(v:ℚ→ℝ)(f:(d:P→₀ℕ)→(I d→ℚ)→WithBot ℝ)=>
(∀ d T,f d T=⊥↔T=0)∧
(∀ d e c T U(φ:∀ p,Fin (c p+1)≃Fin (d p+1)×Fin (e p+1)),
f c (fun x=>T (fun p=>(φ p (x p)).1)*U (fun p=>(φ p (x p)).2))=f d T+f e U)∧
(∀ d c T,f d (c•T)=lb (v c)+f d T)∧
(∀ d e T U c(g:∀ p,Fin (d p+1)→Fin (e p+1)→ℚ),
let k:=fun x y=>c*∏ p∈d.support∪e.support,g p (x p) (y p);
(∀ x y,v (k x y)≤1)→(∀ y,U y=∑ᶠ x,T x*k x y)→f e U≤f d T)∧
(∀ d s n(T:Fin n→I d→ℚ),s.Nonempty→d.support⊆s→
(∀ p∈s,∀ i j x y,x p=y p→T i x≠0→T j y≠0→i=j)→
f d (∑ i,T i)=if W s=0 then univ.sup fun i=>f d (T i)
else (lb (∑ i,WithBot.recBotCoe 0 exp ((f d (T i)).map ((W s)⁻¹*·)))).map (W s*·));
∃ f,Pr (fun x=>if x=0 then 0 else 1) f∧
(∀ d e T{a:ℝ}(ψ:I e≃I d),0<a→(∀ p,e (a•p)=d p)→(∀ p x,(ψ x p).1=(x (a•p)).1)→
f e (T∘ψ)=(f d T).map (a*·))∧
(∀ d s T{ζ h p:ℝ}(a:Option Nat.Primes→ℝ),s.Nonempty→d.support⊆s→0<ζ→ζ≤1→16≤ζ*h→
log (∏ q∈d.support,(d q+1:ℕ))≤ζ*h/8→a.HasFiniteSupport→(∑ᶠ v,a v)≤-ζ*h/2→
(∀ v x,A v (T x)≤exp (v.elim (10*h) fun _=>0))→
(∀ v,∃ Y,f d Y≤↑p∧∀ x,A v (T x-Y x)≤exp (a v))→f d T≤↑(p+(W s+1)*300/ζ))∧
(∀ d(T:I d→ℤ),T≠0→∀(s:Finset Nat.Primes){t:ℝ},0<t→
∃ g:s→_,(∀ v,Pr (fun x=>A (some v.1) x^t) (g v)∧
(∀ e U,(∀ y,A (some v.1) (U y)^t≤1)→ g v e U≤f e U))∧
0≤(∑ v:s,((g v d (Int.cast∘T)).unbotD 0-(f d (Int.cast∘T)).unbotD 0))+
t*log (√(∑ᶠ x,(T x:ℝ)^2))))

/-- From the `ℚ` cold price interface to the uniform effective Granville radical inequality. -/
def H2 : Prop :=
  (let P:=EuclideanSpace ℝ (Fin 2);
let I:=fun d:P→₀ℕ=>∀ p,Fin (d p+1);
let W:=fun s:Finset P=>if h:s.Nonempty then √(2*π)*∫ g,s.sup' h (⟪g,·⟫) ∂stdGaussian P else 0;
let lb:=fun x:ℝ=>if x=0 then (⊥:WithBot ℝ) else log x;
let A:=fun(v:Option Nat.Primes)(x:ℚ)=>v.elim |(x:ℝ)| fun q=>padicNorm q.1 x;
let Pr:=fun(v:ℚ→ℝ)(f:(d:P→₀ℕ)→(I d→ℚ)→WithBot ℝ)=>
(∀ d T,f d T=⊥↔T=0)∧
(∀ d e c T U(φ:∀ p,Fin (c p+1)≃Fin (d p+1)×Fin (e p+1)),
f c (fun x=>T (fun p=>(φ p (x p)).1)*U (fun p=>(φ p (x p)).2))=f d T+f e U)∧
(∀ d c T,f d (c•T)=lb (v c)+f d T)∧
(∀ d e T U c(g:∀ p,Fin (d p+1)→Fin (e p+1)→ℚ),
let k:=fun x y=>c*∏ p∈d.support∪e.support,g p (x p) (y p);
(∀ x y,v (k x y)≤1)→(∀ y,U y=∑ᶠ x,T x*k x y)→f e U≤f d T)∧
(∀ d s n(T:Fin n→I d→ℚ),s.Nonempty→d.support⊆s→
(∀ p∈s,∀ i j x y,x p=y p→T i x≠0→T j y≠0→i=j)→
f d (∑ i,T i)=if W s=0 then univ.sup fun i=>f d (T i)
else (lb (∑ i,WithBot.recBotCoe 0 exp ((f d (T i)).map ((W s)⁻¹*·)))).map (W s*·));
∃ f,Pr (fun x=>if x=0 then 0 else 1) f∧
(∀ d e T{a:ℝ}(ψ:I e≃I d),0<a→(∀ p,e (a•p)=d p)→(∀ p x,(ψ x p).1=(x (a•p)).1)→
f e (T∘ψ)=(f d T).map (a*·))∧
(∀ d s T{ζ h p:ℝ}(a:Option Nat.Primes→ℝ),s.Nonempty→d.support⊆s→0<ζ→ζ≤1→16≤ζ*h→
log (∏ q∈d.support,(d q+1:ℕ))≤ζ*h/8→a.HasFiniteSupport→(∑ᶠ v,a v)≤-ζ*h/2→
(∀ v x,A v (T x)≤exp (v.elim (10*h) fun _=>0))→
(∀ v,∃ Y,f d Y≤↑p∧∀ x,A v (T x-Y x)≤exp (a v))→f d T≤↑(p+(W s+1)*300/ζ))∧
(∀ d(T:I d→ℤ),T≠0→∀(s:Finset Nat.Primes){t:ℝ},0<t→
∃ g:s→_,(∀ v,Pr (fun x=>A (some v.1) x^t) (g v)∧
(∀ e U,(∀ y,A (some v.1) (U y)^t≤1)→ g v e U≤f e U))∧
0≤(∑ v:s,((g v d (Int.cast∘T)).unbotD 0-(f d (Int.cast∘T)).unbotD 0))+
t*log (√(∑ᶠ x,(T x:ℝ)^2))))→
(∃ G:ℕ→ℕ→ℝ,(∀ d m,1<G d m)∧∀(f:Polynomial ℤ)d,f.IsPrimitive→
(f.map (Int.castRingHom ℚ)).Separable→f.natDegree ≤ d → d ≤ f.natDegree + 1→ 2 ≤ d →
∀ m, 1 ≤ m → ∀ a q:ℤ,IsCoprime a q→(let E:=∑ i∈f.support,f.coeff i*a^i*q^(d-i);
let M:=log (max |(a:ℝ)| |(q:ℝ)|);E≠0→(1+log (∑ i∈f.support,|(f.coeff i:ℝ)|))*G d m<M→
d*M-log (∏ p∈E.natAbs.primeFactors,(p:ℝ))<(2+1/(m:ℝ)/2)*M))

theorem main : H1 → H2 → OMA.R_Erdos364_erdos_364_variants_strong_R4_H1_R1.H2 := by
  intro h1 h2 hnc
  have hnc' : ¬∀ A D:ℕ,0<D→∃ C:ℕ,∀ᶠ w in atTop,∃(r:ℕ)(u v:Fin r→ℕ)
(t:Fin 4→∀ i,Fin (2^w)→Fin (2^(u i))→Fin (2^(v i))→ℤ)(e:Fin r→ℤ),
r≤2^(w/D)∧(∀ i,u i+v i≤w∧|e i|≤(C*w:ℕ)∧∀ l x j a,|t l i x j a|≤2^(C*w))∧
∀ x₁ x₂ x₃ x₄,∃ z:ℤ,|(if x₁=x₃∧x₂=x₄ then (1:ℝ) else 0)-
∑ i,(2:ℝ)^(e i)*↑(∑ j,∑ k,∑ a,∑ b,t 0 i x₁ j b*t 1 i x₂ j a*t 2 i x₃ k a*t 3 i x₄ k b)-
2^(A*w)*z|≤(2^(A*w))⁻¹ := by
    intro hall
    apply hnc
    intro A D hD
    obtain ⟨C, hC⟩ := hall A D hD
    refine ⟨C, hC.mono ?_⟩
    rintro w ⟨r, u, v, t, e, hr, hb, hacc⟩
    refine ⟨r, u, v, t 0, t 1, t 2, t 3, e, hr, ?_, hacc⟩
    intro i
    obtain ⟨huv, he, ht⟩ := hb i
    exact ⟨huv, he, ht 0, ht 1, ht 2, ht 3⟩
  exact h2 (h1 hnc')

end OMA.R_Erdos364_erdos_364_variants_strong_R4_H1_R1_H2_R1
