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
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  (∃ M K:ℝ,∀ n:ℕ,2≤n→|(∑ p∈(range (n+1)).filter Nat.Prime,(1:ℝ)/p)-(log (log n)+M)|≤K/log n)→
 ∀ a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→let d:=(2-4*a)/3-1/1000000
 let P(x:ℝ):=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime;let Q(x:ℝ):=(Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)
 let E:=List (ℝ×ℝ);let L(T:E):=d-(T.map Prod.snd).sum
 let A(T:E):=T.length≤160∧1/(8*2^T.length)≤L T∧(∀ p∈T,1/(2:ℝ)^170≤p.1∧p.1≤p.2∧p.2-p.1≤1/(2:ℝ)^200)∧∀ S p R,T=S++(p::R)→2*p.2≤L S
 let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p:ℕ=>p.Prime∧2<p∧↑p<z
 let F(T:E)(x:ℝ)(h:ℕ→ℝ):=∑ q∈Q x,T.foldr (fun p g n=>∑ r∈B (x^p.2)\B (x^p.1),g (n*r)) h q
 let C (T:E)(x z:ℝ)(k:ℕ):=F T x fun n=>∑ p∈(P x).filter (fun p=>n*k∣p+2),if ((p+2)/(n*k)).Coprime ((B z).prod id) then (1:ℝ) else 0
 let M (T:E)(x:ℝ):=4*(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)*(x/(log x)^2)/L T*F T x (fun q=>1/(q:ℝ))
 let J (b:Bool):=if b then 0 else 2*exp eulerMascheroniConstant
 let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>J b) (fun _ f b s=>J b+∫ t in (2:ℝ)..max 2 s,f (!b) (t-1)/max 1 (t-1))
 let V (b:Bool)(t:ℝ):=exp (-eulerMascheroniConstant)*(U ⌈t⌉₊ b t/t)
 (∀ T,A T→∀ b:Bool,∀ t:ℝ,(if b then 2 else 1)≤t→t≤7→∀ e>(0:ℝ),∀ᶠ x:ℝ in atTop,let r:=if b then (-1:ℝ) else 1;r*C T x (x^(L T/t)) 1≤(r*(t*V b t/2)+e)*M T x)→
 (∀ T,A T→∀ s S:ℝ,9/4≤ s→s≤ S→S≤4→∀ e>(0:ℝ),∀ᶠ x:ℝ in atTop,let w:=x^(L T/S);let z:=x^(L T/s);let H:=S/s
 let G (i:ℕ):=1+(H-1)*i/32
 C T x z 1≤C T x w 1-(∑ q∈B z\B w,C T x w q)/2+
 (S/(2*(44/75-2/1000000))*(∑ i∈range 32,V false (9999/10000*((3*s-1)*H/G (i+1)-2))*(∫ v in G i..G (i+1),log v*log (H/v)/v^2))+e)*M T x)→
 ∀ᶠ x:ℝ in atTop,C [] x (x^(d/(9/4))) 1≤97519/100000*M [] x

def H2 : Prop :=
  ∀ u>(0:ℝ),∀ e>(0:ℝ),∀ᶠ x:ℝ in atTop,∀ w z:ℝ,x^u≤w→∀ n:ℕ,
  let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p:ℕ=>Nat.Prime p∧2<p∧↑p<z
  let W:=B w
  let y:=x^(u/2)
  (∑p∈(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime with n∣p+2,let m:=(p+2)/n;
   if O m (W.prod id)∧(∃ r:ℕ,y<r∧r^2∣m) then ((((B z\W).filter fun q=>q∣m).card-2:ℕ):ℝ) else 0)
  ≤(e*(x/(log x)^2))*(1/(n:ℝ))

section
set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H2_R1.H1 := by
  exact fun a b => ⟨a,b⟩
end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H2_R1_H1_R1
