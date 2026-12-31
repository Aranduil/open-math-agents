import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1
import Mathlib
/-! Split the signed three-long contribution by the short-factor cutoff. -/
open _root_.Nat renaming log → nl
open List renaming replicate → rp
open List (cons)
open Finset renaming range → rg
open ArithmeticFunction renaming log → al
open ArithmeticFunction (vonMangoldt)
open Set renaming Icc → Jx
open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius
open scoped Classical
open InversePhase renaming rowCost → ρ, taylorCost → σ
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1

def H1 : Prop :=
  ∀ a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→
  ∃ C>0,∀ᶠ x:ℝ in atTop,
  let l:=(2-4*a)/3-1/1000000
  let S:=(Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)
  ∀ w:ArithmeticFunction ℝ,(∀ n,|w n|≤1)→
  ∀ j:ℕ,∀ y∈Set.Icc x (2*x),let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let K(k:ℕ):=∑ q∈S.filter (fun q=>Nat.log 2 (q-1)=j),if q^5≤k^2∧k<q^3 then
  ∑ d∈(Icc 1 ⌊x^l⌋₊).filter (fun d=>d.Coprime 2),
  w d*((if q*d∣k+2 then (1:ℝ) else 0)-(if k.Coprime (q*d) then ((q*d).totient:ℝ)⁻¹ else 0))
  else 0;
  let T:=Nat.rec (motive:=fun _=>ℕ→Finset (List ℕ)) (fun n=>if n=1 then {[]} else ∅) (fun _ t n=>n.divisorsAntidiagonal.biUnion (fun p=>(t p.2).image (List.cons p.1)));
  let a':=min (2/5) (min (2/5) (max (1/3) (log ((2^j:ℕ):ℝ)/log x))+1/2000000/50);
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let Q(k:ℕ)(L:List ℕ):=(range L.length).powerset.filter (fun I=>
  ⌈(k:ℝ)^a'⌉₊≤I.prod (fun i=>L[i]!)∧I.prod (fun i=>L[i]!)≤⌊(k:ℝ)^(1-a')⌋₊);
  let U(k:ℕ)(L:List ℕ):=∃ i∈range L.length,⌊(k:ℝ)^(1-a')⌋₊<L[i]!;
  let R(k:ℕ)(L:List ℕ):=((range L.length).filter (fun i=>L[i]!≤⌊(k:ℝ)^(1-2*a')⌋₊)).prod (fun i=>L[i]!);
  let B(k:ℕ):=∑ o:Fin 6,∑ L∈(T (2*(o.val+1)) k).filter (fun L=>(¬(Q k L).Nonempty∧¬U k L)∧R k L≤⌊x^(1/2000000:ℝ)⌋₊),
  (![6,-15,20,-15,6,-1]:Fin 6→ℝ) o*((List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log]).zipWith
  (fun (g:ArithmeticFunction ℝ) p=>g p) L).prod;
  |∑ k∈(Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun k=>k.Coprime P),B k*K k|≤C*x/(log x)^3

def H2 : Prop :=
  (∀e>(0:ℝ),∃N,∀b,Nat.find (σ e b)≤N)→
  (∀A≥(1:ℝ),∃C>0,∀ᶠ x:ℝ in atTop,∀u v:ℝ,x≤u→u≤v→v≤2*x→∀q r:ℕ,0<q → r.Coprime q→|∑p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A)→
  ∀a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→
  ∃C>0,∀ᶠ x:ℝ in atTop,
  let l:=(2-4*a)/3-1/1000000
  let S:=(Icc 0 ⌊2*x+2⌋₊).filter λ q:ℕ=>let r:ℝ:=q;q.Prime∧x<r^3∧r^5≤(2*x)^2∧2*x<r^3∧r^5≤x^2∧a<log r/log x∧log r/log x≤b
  let V(f:ArithmeticFunction ℝ)(Q:ℝ):=(∀n,|f n|≤1)∧∀n,f n≠0→(n:ℝ)≤Q
  ∀w:ArithmeticFunction ℝ,V w (x^l)→(∃Q:Finset ℕ,2∉Q∧∀n,w n≠0→n.primeFactors⊆Q)→
  (∀Q R:ℝ,1≤Q→1≤R→Q*R=x^l→∃f g,V f Q∧V g R∧w=f*g)→
  ∀j:ℕ,∀y∈Jx x (2*x),let z:=x^(1/log (log x));
  let P:=((rg (⌊z⌋₊+1)).filter (λ p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let K(k:ℕ):=∑q∈S.filter (λ q=>nl 2 (q-1)=j),if q^5≤k^2∧k<q^3 then
  ∑d∈(Icc 1 ⌊x^l⌋₊).filter (λ d=>d.Coprime 2),
  w d*((if q*d∣k+2 then (1:ℝ) else 0)-(if k.Coprime (q*d) then ((q*d).totient:ℝ)⁻¹ else 0))
  else 0;
  let T:=Nat.rec (motive:=λ _=>ℕ→Finset (List ℕ)) (λ n=>if n=1 then {[]} else ∅) (λ _ t n=>n.divisorsAntidiagonal.biUnion (λ p=>(t p.2).image (cons p.1)));
  let a':=min (2/5) (min (2/5) (max (1/3) (log ((2^j:ℕ):ℝ)/log x))+1/2000000/50);
  let G:ArithmeticFunction ℝ:=⟨λ n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let Q(k:ℕ)(L:List ℕ):=(rg L.length).powerset.filter (λ I=>
  ⌈(k:ℝ)^a'⌉₊≤I.prod (λ i=>L[i]!)∧I.prod (λ i=>L[i]!)≤⌊(k:ℝ)^(1-a')⌋₊);
  let U(k:ℕ)(L:List ℕ):=∃i∈rg L.length,⌊(k:ℝ)^(1-a')⌋₊<L[i]!;
  let R(k:ℕ)(L:List ℕ):=((rg L.length).filter (λ i=>L[i]!≤⌊(k:ℝ)^(1-2*a')⌋₊)).prod (λ i=>L[i]!);
  let B(k:ℕ):=∑o:Fin 6,∑L∈(T (2*(o.1+1)) k).filter (λ L=>(¬(Q k L).Nonempty∧¬U k L)∧¬(R k L≤⌊x^(1/2000000:ℝ)⌋₊)),
  (![6,-15,20,-15,6,-1]:Fin 6→ℝ) o*((rp (o.1+1) G++rp o.1 (ζ:ArithmeticFunction ℝ)++[al]).zipWith
  (λ (g:ArithmeticFunction ℝ) p=>g p) L).prod;
  |∑k∈(Ioc ⌊x⌋₊ ⌊y⌋₊).filter (λ k=>k.Coprime P),B k*K k|≤C*x/(log x)^3

section
private theorem split_at_short_product {ι : Type} (J : Finset ι) (v : ι → ℝ)
    (p q : ι → Prop) [DecidablePred p] [DecidablePred q] :
    (∑ i∈J.filter p,v i) = (∑ i∈J.filter (fun i=>p i∧q i),v i) +
      (∑ i∈J.filter (fun i=>p i∧¬q i),v i) := by
  simp only [sum_filter,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hp : p i <;> by_cases hq : q i <;> simp [hp,hq]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1.H2 := by
  intro hSmall hLarge hTaylor
  specialize hLarge hTaylor
  intro hinterval
  dsimp only
  intro a b ha hab he hn η hη
  obtain ⟨C,hC,hSmall⟩ := hSmall a b ha hab he hn
  obtain ⟨D,hD,hLarge⟩ := hLarge hinterval a b ha hab he hn
  refine ⟨C+D,add_pos hC hD,?_⟩
  filter_upwards [hSmall,hLarge] with x hSmall hLarge
  try dsimp only
  intro w hw ho hs hr j _hj y hy
  have hSmall := hSmall w hw.1 j y hy
  have hLarge := hLarge w hw ho hs j y hy
  let l := (2-4*a)/3-1/1000000
  let S := (Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)
  let z:=x^(1/log (log x))
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id
  let K(k:ℕ):=∑ q∈S.filter (fun q=>Nat.log 2 (q-1)=j),if q^5≤k^2∧k<q^3 then
    ∑ d∈(Icc 1 ⌊x^l⌋₊).filter (fun d=>d.Coprime 2),
    w d*((if q*d∣k+2 then (1:ℝ) else 0)-(if k.Coprime (q*d) then ((q*d).totient:ℝ)⁻¹ else 0))
    else 0
  let T:=Nat.rec (motive:=fun _=>ℕ→Finset (List ℕ)) (fun n=>if n=1 then {[]} else ∅) (fun _ t n=>n.divisorsAntidiagonal.biUnion (fun p=>(t p.2).image (List.cons p.1)))
  let a':=min (2/5) (min (2/5) (max (1/3) (log ((2^j:ℕ):ℝ)/log x))+1/2000000/50)
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩
  let Q(k:ℕ)(L:List ℕ):=(range L.length).powerset.filter (fun I=>
    ⌈(k:ℝ)^a'⌉₊≤I.prod (fun i=>L[i]!)∧I.prod (fun i=>L[i]!)≤⌊(k:ℝ)^(1-a')⌋₊)
  let U(k:ℕ)(L:List ℕ):=∃ i∈range L.length,⌊(k:ℝ)^(1-a')⌋₊<L[i]!
  let R(k:ℕ)(L:List ℕ):=((range L.length).filter (fun i=>L[i]!≤⌊(k:ℝ)^(1-2*a')⌋₊)).prod (fun i=>L[i]!)
  let B₁(k:ℕ):=∑ o:Fin 6,∑ L∈(T (2*(o.val+1)) k).filter (fun L=>¬(Q k L).Nonempty∧¬U k L),
    (![6,-15,20,-15,6,-1]:Fin 6→ℝ) o*((List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log]).zipWith
    (fun (g:ArithmeticFunction ℝ) p=>g p) L).prod
  let B₂(k:ℕ):=∑ o:Fin 6,∑ L∈(T (2*(o.val+1)) k).filter (fun L=>(¬(Q k L).Nonempty∧¬U k L)∧R k L≤⌊x^(1/2000000:ℝ)⌋₊),
    (![6,-15,20,-15,6,-1]:Fin 6→ℝ) o*((List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log]).zipWith
    (fun (g:ArithmeticFunction ℝ) p=>g p) L).prod
  let B₃(k:ℕ):=∑ o:Fin 6,∑ L∈(T (2*(o.val+1)) k).filter (fun L=>(¬(Q k L).Nonempty∧¬U k L)∧¬(R k L≤⌊x^(1/2000000:ℝ)⌋₊)),
    (![6,-15,20,-15,6,-1]:Fin 6→ℝ) o*((List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log]).zipWith
    (fun (g:ArithmeticFunction ℝ) p=>g p) L).prod
  let J := (Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun k=>k.Coprime P)
  change |∑ k∈J,B₁ k*K k| ≤ _
  change |∑ k∈J,B₂ k*K k| ≤ _ at hSmall
  change |∑ k∈J,B₃ k*K k| ≤ _ at hLarge
  have hParts : (∑ k∈J,B₁ k*K k) = ∑ k∈J,(B₂ k+B₃ k)*K k := by
    refine sum_congr rfl fun k _ => ?_
    apply congrArg (fun v : ℝ => v * K k)
    dsimp only [B₁,B₂,B₃]
    rw [←sum_add_distrib]
    exact sum_congr rfl fun o _ => split_at_short_product _ _
      (fun L => ¬(Q k L).Nonempty∧¬U k L) (fun L => R k L≤⌊x^(1/2000000:ℝ)⌋₊)
  rw [hParts]
  simp only [add_mul,sum_add_distrib]
  exact (abs_add_le _ _).trans ((add_le_add hSmall hLarge).trans_eq (by ring))
end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1
