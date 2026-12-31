import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

open Real renaming eulerMascheroniConstant → γ
open Finset renaming Icc → I, Ioc → J
open Real renaming log → ℓ
open Real renaming exp → ξ
open ArithmeticFunction renaming vonMangoldt → ψ
open _root_.Nat renaming Prime → P
open _root_.Nat renaming Coprime → O
open _root_.Nat renaming primeFactors → pf
open _root_.Nat renaming totient → φ
open _root_.Nat renaming divisors → dv
open Filter Finset Real
open ArithmeticFunction (vonMangoldt)
open scoped Classical Topology BigOperators Interval



open scoped Classical
open InversePhase renaming rowCost → ρ, taylorCost → σ
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  (∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)≤N)→
  (∀ t<(1/2:ℝ),∀ A ≥ (1:ℝ),∃ C>(0:ℝ),∀{x:ℝ},3 ≤ x → (∑q∈I 1 ⌊x^t⌋₊,⨆ a:(ZMod q)ˣ,⨆ y:Fin (⌊x⌋₊+1),|(∑n∈I 1 y.val,if (a:ZMod q)=n then ψ n else 0)-(∑n∈I 1 y.val,ψ n)/↑(φ q)|) ≤ C*(x/(ℓ x)^A)) → let θ:ℝ:=44/75-2/1000000;let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p=>P p ∧ 2<p ∧ ↑p<z;∀ a b:ℝ,1/3 ≤ a → a<b → b ≤ 2/5-1/100000000 → b-a ≤ 1/100000000 → let L(U:List (ℝ×ℝ)):=(2-4*a)/3-1/1000000-(U.map Prod.snd).sum;∀ T:List (ℝ×ℝ),T.length ≤ 160 → 1/(8*2^T.length) ≤ L T → (∀ p∈T,1/2^170 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2-p.1 ≤ 1/2^200) → (∀ S p R,T=S++(p::R) → 2*p.2 ≤ L S) → ∀ s S:ℝ,9/4 ≤ s → s ≤ S → S ≤ 4 → let Z(x:ℝ):=J ⌊x⌋₊ ⌊2*x⌋₊;let K(x:ℝ)(V:Finset ℕ):=let R:=B (x^(L T/s))\B (x^(L T/S));let Q:=(I 0 ⌊2*x+2⌋₊).filter fun q:ℕ=>let v:ℝ:=q;let t:=ℓ v/ℓ x;P q ∧ x<v^3 ∧ v^5 ≤ (2*x)^2 ∧ 2*x<v^3 ∧ v^5 ≤ x^2 ∧ a<t ∧ t ≤ b;∑q∈Q,T.foldr (fun p g n=>∑r∈B (x^p.2)\B (x^p.1),g (n*r)) (fun n=>((({n}×ˢ(R×ˢ(R×ˢ(R×ˢI 1 (⌊2*x⌋₊+2))))).filter fun ⟨m,i,j,k,v⟩=>i<j ∧ j<k ∧ (∀ p∈pf v,j ≤ p) ∧ m*(i*j*k*v)-2∈V).card:ℝ)) q;∀ e d:ℝ,0<e → e<1/8 → 0<d → ∀ᶠ x:ℝ in atTop,let Q:=x^θ;let A(W:ArithmeticFunction ℝ)(y:ℝ):=(∀ n,|W n| ≤ 1) ∧ ∀ n,W n≠0 → ↑n ≤ y;∀ W,A W Q → (∀ l r:ℝ,1 ≤ r → r ≤ l → l*r=Q → ∃ f g,A f l ∧ A g r ∧ W=f*g ∧ ∀ n,g n≠0 → ∀ p∈pf n,(Q^((1+e+e^9)⁻¹))^(e^2) ≤ ↑p) → |∑v∈dv ((B (x^(θ/3))).prod id),W v*(K x ((Z x).filter fun n=>n+2≡2 [MOD v])-K x ((Z x).filter fun n=>O (n+2) v)/↑(φ v))| ≤ d*(x/(ℓ x)^2)

def H2 : Prop :=
  let C:ℝ:=(∏' p:ℕ,if P p∧2<p then (1:ℝ)-1/(↑p-1)^2 else 1);let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p=>P p∧2<p∧↑p<z;let θ:ℝ:=44/75-2/1000000;(let D:=ℕ×ℕ×ℕ×ℕ×ℕ;let A(W:ArithmeticFunction ℝ)(q:ℝ):=(∀n,|W n|≤1)∧∀n,W n≠0→↑n≤q;∀t>(0:ℝ),∀b>(0:ℝ),∃e>(0:ℝ),e<1/8∧e<b∧∀ᶠ x:ℝ in atTop,let Q:=x^θ;let P:=B (x^(θ/3));let E:=ξ (8*(e⁻¹)^3);∃T:Finset (List ℕ),∃w:List ℕ→ArithmeticFunction ℝ,↑T.card<E∧(∀u∈T,let W:=w u;A W Q∧∀L M:ℝ,1≤L→1≤M→L*M=Q→∃g h:ArithmeticFunction ℝ,A g L∧A h M∧W=g*h∧(M≤L→∀n,h n≠0→∀p∈pf n,(Q^((1+e+e^9)⁻¹))^(e^2)≤↑p))∧∀I:Finset D,∀n:D→ℕ,(∀i∈I,2≤n i)→∀Y H:ℝ,1<Y→0≤H→(∀a∈I,(∀p∈pf (n a),Y≤↑p)∧↑(pf (n a)).card≤H)→(∑i∈I,if O (n i-2) (P.prod id) then (1:ℝ) else 0)≤I.card*((4*C+t)/(θ*ℓ x))+(∑u∈T,∑d∈dv (P.prod id),w u d*((∑i∈I,if n i≡2 [MOD d] then (1:ℝ) else 0)-((I.filter fun a=>O (n a) d).card:ℝ)/↑(φ d)))+E*(I.card*(H*((1+ℓ ↑⌊Q⌋₊)^2/(Y-1)))))→∀a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→let L(U:List (ℝ×ℝ)):=(2-4*a)/3-1/1000000-(U.map Prod.snd).sum;∀T:List (ℝ×ℝ),T.length≤160→1/(8*2^T.length)≤L T→(∀p∈T,1/2^170≤p.1∧p.1≤p.2∧p.2-p.1≤1/2^200)→(∀S p R,T=S++(p::R)→2*p.2≤L S)→∀s S:ℝ,9/4≤ s→s≤S→S≤4→let Z(x:ℝ):=J ⌊x⌋₊ ⌊2*x⌋₊;let K(x:ℝ)(V:Finset ℕ):=let R:=B (x^(L T/s))\B (x^(L T/S));let Q:=(I 0 ⌊2*x+2⌋₊).filter fun q:ℕ=>let v:ℝ:=q;let t:=ℓ v/ℓ x;P q∧x<v^3∧v^5≤(2*x)^2∧2*x<v^3∧v^5≤x^2∧a<t∧t≤b;∑q∈Q,T.foldr (fun p g n=>∑r∈B (x^p.2)\B (x^p.1),g (n*r)) (fun n=>((({n}×ˢ(R×ˢ(R×ˢ(R×ˢI 1 (⌊2*x⌋₊+2))))).filter fun ⟨m,i,j,k,v⟩=>i<j∧j<k∧(∀p∈pf v,j≤p)∧m*(i*j*k*v)-2∈V).card:ℝ)) q;(∀e d:ℝ,0<e→e<1/8→0<d→∀ᶠ x:ℝ in atTop,let Q:=x^θ;let A(W:ArithmeticFunction ℝ)(y:ℝ):=(∀n,|W n|≤1)∧∀n,W n≠0→↑n≤y;∀W,A W Q→(∀l r:ℝ,1≤r→ r≤l→l*r=Q→∃f g,A f l∧A g r∧W=f*g∧∀n,g n≠0→∀p∈pf n,(Q^((1+e+e^9)⁻¹))^(e^2)≤↑p)→|∑v∈dv ((B (x^(θ/3))).prod id),W v*(K x ((Z x).filter fun n=>n+2≡2 [MOD v])-K x ((Z x).filter fun n=>O (n+2) v)/↑(φ v))|≤d*(x/(ℓ x)^2))→∀t>(0:ℝ),∀e>(0:ℝ),∀ᶠ x:ℝ in atTop,K x ((Z x).filter P)≤K x (Z x)*((4*C+t)/(θ*ℓ x))+e*(x/(ℓ x)^2)

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro dispersion sieve hRows
  specialize dispersion hRows
  try dsimp only
  intro cert bv a b ha hab hb hw
  try dsimp only
  intro T hT s S hs hss h4
  obtain ⟨hk,hm,hbxs,hsq⟩:=hT
  exact sieve cert a b ha hab hb hw T hk hm hbxs hsq s S hs hss h4
    (dispersion bv a b ha hab hb hw T hk hm hbxs hsq s S hs hss h4)

end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
