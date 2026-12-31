import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R2_H1_R1
import Mathlib
open Filter Finset Real
open scoped Classical BigOperators Topology ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R2_H1_R1_H1_R1

def H1 : Prop :=
  ∀ η:ℝ,0<η→∀ A a b k:ℕ,∀ B:ℝ,0≤B→∃ C>0,∀ᶠ x:ℝ in atTop,
  ∀ (ι:Type)(T:Finset ι)(n:ι→ℕ)(F G:ι→ℂ),
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter Nat.Prime |>.filter (fun p:ℕ=>(p:ℝ)<z)).prod id;
  let E:=(P.divisors.filter (fun d=>⌊x^η⌋₊<d)).biUnion (fun d=>(Ioc 0 ⌊2*x⌋₊).filter (fun n=>d∣n));
  (∀ i∈T,n i∉E→F i=G i)→
  (∀ m∈E,(∑ i∈T.filter (fun j=>n j=m),‖F i-G i‖)≤
  (B*(log x)^k)*((m.divisors.card:ℝ)^a*((m+2).divisors.card:ℝ)^b))→
  ‖(∑ i∈T,F i)-(∑ i∈T,G i)‖≤C*x/(log x)^A

def H2 : Prop :=
  ∀ κ K E e r:ℝ,0<κ→κ≤1/1000→2≤K→2≤E→0≤e→0≤r→
  ∀ A a b W:ℕ,∀ B:ℝ,0≤B→∃ C>0,∀ᶠ x:ℝ in atTop,
  ∀ (Q R T:Finset ℕ)(M Z:ℕ)(N l u:Fin 3→ℝ)(D:Fin 3→Finset ℕ)(c:ℕ→ℕ→ℕ→ℂ),
  1≤x→(∀ i,0<N i)→(∀ i,0≤l i)→(∀ i,l i≤u i)→(∀ i,u i≤2)→
  (∀ i,D i=Ioc ⌊l i*N i⌋₊ ⌊u i*N i⌋₊)→(∀ i,∀ n∈D i,N i≤(n:ℝ))→
  (∀ q∈Q,q.Prime∧(q:ℝ)≤x^e)→(∀ v∈R,0<v∧(v:ℝ)≤x^r)→
  (∀ q∈Q,∀ v∈R,Nat.Coprime 2 (q*v))→(∀ m∈T,0< m∧m≤M)→1≤M→(Z:ℝ)≤2*x→
  (∀ m∈T,∀ h∈D 0,∀ i∈D 1,∀ j∈D 2,m*(h*i*j)∈Ioc 0 Z)→
  x/K≤(M:ℝ)*N 0*N 1*N 2→N 0*N 1*N 2*M≤K*x→
  (∀ q∈Q,∀ v∈R,∀ m∈T,‖c q v m‖≤B*(m.divisors.card:ℝ)^a*((q*v).divisors.card:ℝ)^b)→
  let I(n:ℕ):=if n≤1 then 0 else Nat.log 2 (n-1)+1;
  (∀ j∈Q.image I,∀ k∈R.image I,
  let U:=((2^j:ℕ):ℝ); let V:=((2^k:ℕ):ℝ);
  (∀ q∈Q.filter (fun n=>I n=j),∀ v∈R.filter (fun n=>I n=k),∀ m∈T,c q v m=0)∨
  ∃ t d h s:ℝ,1/3≤t∧t≤2/5∧d≤(2-4*t)/3-κ∧h≤κ/100∧0≤ s∧s≤κ/100∧
  x^t/K≤U∧U≤K*x^t∧V≤K*x^d∧(M:ℝ)≤K*x^(κ+s)∧U*V*M≤x^E∧
  ∀ i,x^(1-2*t-κ/10-h)/K≤N i)→
  let δ:=((1+log x)^W)⁻¹; let g:=Real.smoothTransition;
  let f(i:Fin 3)(n:ℕ):ℂ:=let y:=(n:ℝ)/N i;
  ((if l i+δ≤u i then g ((y-l i)/δ)-g ((y-(u i-δ))/δ) else 0:ℝ):ℂ);
  ‖∑ q∈Q,∑ v∈R,∑ m∈T,c q v m*
  (∑ h∈D 0,∑ i∈D 1,∑ j∈D 2,let n:=m*(h*i*j);let w:=(q*v)*1;
  ((if (n:ZMod w) = -2 then (1:ℂ) else 0)-
  (if n.Coprime w then (w.totient:ℂ)⁻¹ else 0))*(f 0 h*(f 1 i*f 2 j)))‖≤C*x/(log x)^A

def H3 : Prop :=
  (∀ η:ℝ,0<η→∀ A a b k:ℕ,∀ B:ℝ,0≤B→∃ C>0,∀ᶠ x:ℝ in atTop,
  ∀ (ι:Type)(T:Finset ι)(n:ι→ℕ)(F G:ι→ℂ),
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter Nat.Prime |>.filter (fun p:ℕ=>(p:ℝ)<z)).prod id;
  let E:=(P.divisors.filter (fun d=>⌊x^η⌋₊<d)).biUnion (fun d=>(Ioc 0 ⌊2*x⌋₊).filter (fun n=>d∣n));
  (∀ i∈T,n i∉E→F i=G i)→
  (∀ m∈E,(∑ i∈T.filter (fun j=>n j=m),‖F i-G i‖)≤
  (B*(log x)^k)*((m.divisors.card:ℝ)^a*((m+2).divisors.card:ℝ)^b))→
  ‖(∑ i∈T,F i)-(∑ i∈T,G i)‖≤C*x/(log x)^A)→(∀ κ K E e r:ℝ,0<κ→κ≤1/1000→2≤K→2≤E→0≤e→0≤r→
  ∀ A a b W:ℕ,∀ B:ℝ,0≤B→∃ C>0,∀ᶠ x:ℝ in atTop,
  ∀ (Q R T:Finset ℕ)(M Z:ℕ)(N l u:Fin 3→ℝ)(D:Fin 3→Finset ℕ)(c:ℕ→ℕ→ℕ→ℂ),
  1≤x→(∀ i,0<N i)→(∀ i,0≤l i)→(∀ i,l i≤u i)→(∀ i,u i≤2)→
  (∀ i,D i=Ioc ⌊l i*N i⌋₊ ⌊u i*N i⌋₊)→(∀ i,∀ n∈D i,N i≤(n:ℝ))→
  (∀ q∈Q,q.Prime∧(q:ℝ)≤x^e)→(∀ v∈R,0<v∧(v:ℝ)≤x^r)→
  (∀ q∈Q,∀ v∈R,Nat.Coprime 2 (q*v))→(∀ m∈T,0< m∧m≤M)→1≤M→(Z:ℝ)≤2*x→
  (∀ m∈T,∀ h∈D 0,∀ i∈D 1,∀ j∈D 2,m*(h*i*j)∈Ioc 0 Z)→
  x/K≤(M:ℝ)*N 0*N 1*N 2→N 0*N 1*N 2*M≤K*x→
  (∀ q∈Q,∀ v∈R,∀ m∈T,‖c q v m‖≤B*(m.divisors.card:ℝ)^a*((q*v).divisors.card:ℝ)^b)→
  let I(n:ℕ):=if n≤1 then 0 else Nat.log 2 (n-1)+1;
  (∀ j∈Q.image I,∀ k∈R.image I,
  let U:=((2^j:ℕ):ℝ); let V:=((2^k:ℕ):ℝ);
  (∀ q∈Q.filter (fun n=>I n=j),∀ v∈R.filter (fun n=>I n=k),∀ m∈T,c q v m=0)∨
  ∃ t d h s:ℝ,1/3≤t∧t≤2/5∧d≤(2-4*t)/3-κ∧h≤κ/100∧0≤ s∧s≤κ/100∧
  x^t/K≤U∧U≤K*x^t∧V≤K*x^d∧(M:ℝ)≤K*x^(κ+s)∧U*V*M≤x^E∧
  ∀ i,x^(1-2*t-κ/10-h)/K≤N i)→
  let δ:=((1+log x)^W)⁻¹; let g:=Real.smoothTransition;
  let f(i:Fin 3)(n:ℕ):ℂ:=let y:=(n:ℝ)/N i;
  ((if l i+δ≤u i then g ((y-l i)/δ)-g ((y-(u i-δ))/δ) else 0:ℝ):ℂ);
  ‖∑ q∈Q,∑ v∈R,∑ m∈T,c q v m*
  (∑ h∈D 0,∑ i∈D 1,∑ j∈D 2,let n:=m*(h*i*j);let w:=(q*v)*1;
  ((if (n:ZMod w) = -2 then (1:ℂ) else 0)-
  (if n.Coprime w then (w.totient:ℂ)⁻¹ else 0))*(f 0 h*(f 1 i*f 2 j)))‖≤C*x/(log x)^A)→∀ L:Bool,∀ N b:ℕ,∃ C:ℕ,∀ᶠ x:ℝ in atTop,∀ t:ℕ,Nat.find (ShortMoving127.cost L N b x t)≤C

theorem main : H1 → H2 → H3 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R2_H1_R1.H1 :=
  fun rough cell returnBound => returnBound rough cell

end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R2_H1_R1_H1_R1
