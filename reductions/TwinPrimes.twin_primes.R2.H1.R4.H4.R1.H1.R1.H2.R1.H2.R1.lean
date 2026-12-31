import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H2_R1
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
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  (let A(b:Bool):ℝ:=if b then 0 else 2*ξ γ;let U:ℕ → Bool → ℝ → ℝ:=Nat.rec (fun b _=>A b) (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1));let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s;(∀ b s,1 ≤ s → 0 ≤ G b s) ∧ ∃ C>0,∀ S:BoundingSieve, let P : Finset ℕ := pf S.prodPrimes;∀ K:ℝ,2 ≤ K → (∀ x y:ℝ,2 ≤ x → x ≤ y → (∏p∈P.filter (fun p : ℕ => x ≤ (p : ℝ) ∧ (p : ℝ) < y),(1-S.nu p)⁻¹) ≤ ℓ y/ℓ x*(1+K/ℓ x)) → ∀ D z:ℝ,1<D → 1<z → z ≤ D → (∀ p ∈ P, (p : ℝ) < z) → let t:=ℓ ↑⌈D⌉₊;let s:=t/ℓ z;2 ≤ s → s^13 ≤ t → ξ 1 ≤ t → ∀ b:Bool, let V:=∏p∈P,(1-S.nu p);let E:=ξ (sqrt K)*t^(-(1/3:ℝ));|(∑u∈P.powerset, (if ↑(u.prod id)<D ∧ (∀ p∈u,let v:=u.filter (p ≤ ·); v.card%2=(if b then 1 else 0) → ↑(v.prod id)*(p:ℝ)^2<D) then (-1:ℝ)^u.card else 0)*∏p∈u,S.nu p)-V| ≤ V*min (G b s+C*ξ (-s)*E) (C*ξ (-s)*(1+E))) → (∃ M K:ℝ,0<K ∧ ∀ n:ℕ,2 ≤ n → let P:=(J 0 n).filter P;|(∑p∈P,(1:ℝ)/p)-(ℓ (ℓ n)+M)| ≤ K/ℓ n ∧ ∃ E:ℝ,|E| ≤ K/ℓ n ∧ (∏p∈P,(1-(1:ℝ)/p))=ξ (-γ)*ξ E/ℓ n) → let C:ℝ:=(∏' p:ℕ,if P p ∧ 2<p then (1:ℝ)-1/(↑p-1)^2 else 1);let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p=>P p ∧ 2<p ∧ ↑p<z;let θ:ℝ:=44/75-2/1000000;let D:=ℕ×ℕ×ℕ×ℕ×ℕ;let A(W:ArithmeticFunction ℝ)(q:ℝ):=(∀ n,|W n| ≤ 1) ∧ ∀ n,W n≠0 → ↑n ≤ q;∀ t>(0:ℝ),∀ b>(0:ℝ),∃ e>(0:ℝ),e<1/8 ∧ e<b ∧ ∀ᶠ x:ℝ in atTop,let Q:=x^θ;let P:=B (x^(θ/3));let E:=ξ (8*(e⁻¹)^3);∃ T:Finset (List ℕ),∃ w:List ℕ → ArithmeticFunction ℝ,↑T.card<E ∧ (∀ u∈T,let W:=w u;A W Q ∧ ∀ L M:ℝ,1 ≤ L → 1 ≤ M → L*M=Q → ∃ g h:ArithmeticFunction ℝ,A g L ∧ A h M ∧ W=g*h ∧ (M ≤ L → ∀ n,h n≠0 → ∀ p∈pf n,(Q^((1+e+e^9)⁻¹))^(e^2) ≤ ↑p)) ∧ ∀ I:Finset D,∀ n:D → ℕ,(∀ i∈I,2 ≤ n i) → ∀ Y H:ℝ,1<Y → 0 ≤ H → (∀ a∈I,(∀ p∈pf (n a),Y ≤ ↑p) ∧ ↑(pf (n a)).card ≤ H) → (∑i∈I,if O (n i-2) (P.prod id) then (1:ℝ) else 0) ≤ I.card*((4*C+t)/(θ*ℓ x))+(∑u∈T,∑d∈dv (P.prod id),w u d*((∑i∈I,if n i≡2 [MOD d] then (1:ℝ) else 0)-((I.filter fun a=>O (n a) d).card:ℝ)/↑(φ d)))+E*(I.card*(H*((1+ℓ ↑⌊Q⌋₊)^2/(Y-1))))

def H2 : Prop :=
  (∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)≤N)→
  let C:ℝ:=(∏' p:ℕ,if P p∧2<p then (1:ℝ)-1/(↑p-1)^2 else 1);let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p=>P p∧2<p∧↑p<z;let θ:ℝ:=44/75-2/1000000;(let 𝒜:=ArithmeticFunction ℝ;let D:=ℕ×ℕ×ℕ×ℕ×ℕ;let A(W:𝒜)(q:ℝ):=(∀n,|W n|≤1)∧∀n,W n≠0→↑n≤q;∀t>(0:ℝ),∀b>(0:ℝ),∃e>(0:ℝ),e<1/8∧e<b∧∀ᶠ x:ℝ in atTop,let Q:=x^θ;let P:=B (x^(θ/3));let E:=ξ (8*(e⁻¹)^3);∃T:Finset (List ℕ),∃w:List ℕ→𝒜,↑T.card<E∧(∀u∈T,let W:=w u;A W Q∧∀L M:ℝ,1≤L→1≤M→L*M=Q→∃g h:𝒜,A g L∧A h M∧W=g*h∧(M≤L→∀n,h n≠0→∀p∈pf n,(Q^((1+e+e^9)⁻¹))^(e^2)≤↑p))∧∀I:Finset D,∀n:D→ℕ,(∀i∈I,2≤n i)→∀Y H:ℝ,1<Y→0≤H→(∀a∈I,(∀p∈pf (n a),Y≤↑p)∧↑(pf (n a)).card≤H)→(∑i∈I,if O (n i-2) (P.prod id) then (1:ℝ) else 0)≤I.card*((4*C+t)/(θ*ℓ x))+(∑u∈T,∑d∈dv (P.prod id),w u d*((∑i∈I,if n i≡2 [MOD d] then (1:ℝ) else 0)-((I.filter fun a=>O (n a) d).card:ℝ)/↑(φ d)))+E*(I.card*(H*((1+ℓ ↑⌊Q⌋₊)^2/(Y-1)))))→(∃M K:ℝ,0<K∧∀n:ℕ,2≤n→let P:=(J 0 n).filter P;|(∑p∈P,(1:ℝ)/p)-(ℓ (ℓ n)+M)|≤K/ℓ n∧∃E:ℝ,|E|≤K/ℓ n∧(∏p∈P,(1-(1:ℝ)/p))=ξ (-γ)*ξ E/ℓ n)→1/2≤C→(∀t<(1/2:ℝ),∀A≥(1:ℝ),∃C>(0:ℝ),∀{x:ℝ},3≤x→(∑q∈I 1 ⌊x^t⌋₊,⨆a:(ZMod q)ˣ,⨆y:Fin (⌊x⌋₊+1),|(∑n∈I 1 y.val,if (a:ZMod q)=n then ψ n else 0)-(∑n∈I 1 y.val,ψ n)/↑(φ q)|)≤C*(x/(ℓ x)^A))→∀a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→let d:=(2-4*a)/3-1/1000000;let Z(x:ℝ):=J ⌊x⌋₊ ⌊2*x⌋₊;let Q(x:ℝ):=(I 0 ⌊2*x+2⌋₊).filter fun q:ℕ=>let v:ℝ:=q;let t:=ℓ v/ℓ x;P q∧x<v^3∧v^5≤(2*x)^2∧2*x<v^3∧v^5≤x^2∧a<t∧t≤b;let E:=List (ℝ×ℝ);let L(T:E):=d-(T.map Prod.snd).sum;let A(T:E):=T.length≤160∧1/(8*2^T.length)≤L T∧(∀p∈T,1/2^170≤p.1∧p.1≤p.2∧p.2-p.1≤1/2^200)∧∀S p R,T=S++(p::R)→2*p.2≤L S;let F(T:E)(x:ℝ)(h:ℕ→ℝ):=∑q∈Q x,T.foldr (fun p g n=>∑r∈B (x^p.2)\B (x^p.1),g (n*r)) h q;let M(T:E)(x:ℝ):=4*C*(x/(ℓ x)^2)/L T*F T x (fun q=>1/↑q);∀T,A T→∀s S:ℝ,9/4≤ s→s≤S→S≤4→∀t>(0:ℝ),∀e>(0:ℝ),∀ᶠ x:ℝ in atTop,let R:=B (x^(L T/s))\B (x^(L T/S));let K(J:Finset ℕ):=F T x fun n=>(({n}×ˢ(R×ˢ(R×ˢ(R×ˢ I 1 (⌊2*x⌋₊+2))))).filter fun ⟨d,a,b,c,k⟩=>a<b∧b<c∧(∀p∈pf k,b≤p)∧d*(a*b*c*k)-2∈J).card;K ((Z x).filter P)≤K (Z x)*((4*C+t)/(θ*ℓ x))+e*M T x

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H2_R1.H2 := by
  intro make consume hRows
  specialize consume hRows
  intro ros
  try dsimp only
  intro mr hz bv
  exact consume (make ros mr) mr hz bv

end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H2_R1_H2_R1
