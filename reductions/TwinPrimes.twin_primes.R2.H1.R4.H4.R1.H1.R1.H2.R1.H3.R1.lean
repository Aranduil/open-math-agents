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
open _root_.Nat renaming Prime → Pr
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H2_R1_H3_R1

def H1 : Prop :=
  ((let A(b:Bool):ℝ:=if b then 0 else 2*exp eulerMascheroniConstant
  let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>A b) (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1))
  let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s
  (∀ b s,1≤ s→0≤G b s)∧∃ C>0,∀ S:BoundingSieve,
  let P:=S.prodPrimes.primeFactors
  ∀ K:ℝ,2≤K→(∀ x y:ℝ,2≤x→x≤y→
  (∏ p∈P.filter (fun p:ℕ=>x≤(p:ℝ)∧(p:ℝ)<y),(1-S.nu p)⁻¹)≤log y/log x*(1+K/log x))→
  ∀ D z:ℝ,1<D→1<z→z≤D→(∀ p∈P,(p:ℝ)<z)→
  let t:=log (⌈D⌉₊:ℝ)
  let s:=t/log z
  2≤ s→s^13≤t→exp 1≤t→∀ b:Bool,
  let V:=∏ p∈P,(1-S.nu p)
  let E:=exp (sqrt K)*t^(-(1/3:ℝ))
  |(∑ u∈P.powerset,
  (if ((u.prod id:ℕ):ℝ)<D∧(∀ p∈u,let v:=u.filter (p≤·);
  v.card%2=(if b then 1 else 0)→((v.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
  then (-1:ℝ)^u.card else 0)*∏ p∈u,S.nu p)-V|≤V*min (G b s+C*exp (-s)*E) (C*exp (-s)*(1+E))))→(∃ M K:ℝ,0<K∧∀ n:ℕ,2≤n→ let P:=(J 0 n).filter P
  |(∑ p∈P,(1:ℝ)/p)-(ℓ (ℓ n)+M)|≤K/ℓ n∧ ∃ E:ℝ,|E|≤K/ℓ n∧(∏ p∈P,(1-(1:ℝ)/p))=ξ (-γ)*ξ E/ℓ n)→1/2≤(∏' p:ℕ,if Nat.Prime p∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)→let J (b:Bool):=if b then 0 else 2*ξ γ
  let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>J b) (fun _ f b s=>J b+∫ t in (2:ℝ)..max 2 s,f (!b) (t-1)/max 1 (t-1))
  let V (b:Bool)(t:ℝ):=ξ (-γ)*(U ⌈t⌉₊ b t/t)
  ∀α η:ℝ,0<α→α<1→0<η→∃M≥(2:ℝ),∀A B y:ℝ,0≤A→B/3≤B-A→M≤y→y≤B→let P:=((range (⌊y⌋₊+1)).filter Nat.Prime).filter fun p:ℕ=>(p:ℝ)<y;((Ioc ⌊A⌋₊ ⌊B⌋₊).filter (fun n=>n.Coprime (P.prod id))).card≤(B-A)/ℓ y*(V false (α*ℓ B/ℓ y)+η)

def H2 : Prop :=
  ∀ x w z y:ℝ,2≤x→3≤w→y<w→∀ n:ℕ,
 let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p:ℕ=>Nat.Prime p∧2<p∧↑p<z
 let W:=B w;let R:=B z\W;let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
 (∑p∈P with n∣p+2,let m:=(p+2)/n;if O m (W.prod id)∧¬(∃r:ℕ,y<r∧r^2∣m) then (((R.filter fun q=>q∣m).card-2:ℕ):ℝ) else 0)≤(({n}×ˢ(R×ˢ(R×ˢ(R×ˢ Icc 1 (⌊2*x⌋₊+2))))).filter fun ⟨d,a,b,c,k⟩=>a<b∧b<c∧(∀p∈k.primeFactors,b≤p)∧d*(a*b*c*k)-2∈P).card

section
set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H2_R1.H3 := by
  exact fun a b => ⟨a,b⟩
end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H2_R1_H3_R1
