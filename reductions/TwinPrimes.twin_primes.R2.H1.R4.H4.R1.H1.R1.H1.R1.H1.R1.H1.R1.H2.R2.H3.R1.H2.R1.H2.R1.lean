import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1
import Mathlib
/-! The large-short contribution vanishes in the cube-root strip. -/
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
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ x:ℝ,32≤x→∀ a':ℝ,1/3≤a'→a'≤2/5→a'≤(1/3+13/(25*2000000):ℝ)→∀ k:ℕ,x<(k:ℝ)→(k:ℝ)≤2*x→
  let T:=Nat.rec (motive:=fun _=>ℕ→Finset (List ℕ)) (fun n=>if n=1 then {[]} else ∅) (fun _ t n=>n.divisorsAntidiagonal.biUnion (fun p=>(t p.2).image (List.cons p.1)));
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let Q(k:ℕ)(L:List ℕ):=(range L.length).powerset.filter (fun I=>
  ⌈(k:ℝ)^a'⌉₊≤I.prod (fun i=>L[i]!)∧I.prod (fun i=>L[i]!)≤⌊(k:ℝ)^(1-a')⌋₊);
  let U(k:ℕ)(L:List ℕ):=∃ i∈range L.length,⌊(k:ℝ)^(1-a')⌋₊<L[i]!;
  let R(k:ℕ)(L:List ℕ):=((range L.length).filter (fun i=>L[i]!≤⌊(k:ℝ)^(1-2*a')⌋₊)).prod (fun i=>L[i]!);
  (∑ o:Fin 6,∑ L∈(T (2*(o.val+1)) k).filter (fun L=>(¬(Q k L).Nonempty∧¬U k L)∧¬(R k L≤⌊x^(1/2000000:ℝ)⌋₊)),
  (![6,-15,20,-15,6,-1]:Fin 6→ℝ) o*((List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log]).zipWith
  (fun (g:ArithmeticFunction ℝ) p=>g p) L).prod)=0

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
 (fun(g:ArithmeticFunction ℝ) p=>g p) L).prod;
 (1/3+13/(25*2000000):ℝ)<a'→|∑k∈(Ioc ⌊x⌋₊ ⌊y⌋₊).filter (λ k=>k.Coprime P),B k*K k|≤C*x/(log x)^3

section
set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.H2 := by
  intro vanishes away hTaylor
  specialize away hTaylor
  intro hinterval
  dsimp only
  intro a b ha hab hb hn
  obtain ⟨C,hC,hbound⟩ := away hinterval a b ha hab hb hn
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,eventually_ge_atTop (32:ℝ)] with x hbound hx
  try dsimp only
  intro w hw ho hs j y hy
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
  let B₁(k:ℕ):=∑ o:Fin 6,∑ L∈(T (2*(o.val+1)) k).filter (fun L=>(¬(Q k L).Nonempty∧¬U k L)∧¬(R k L≤⌊x^(1/2000000:ℝ)⌋₊)),
    (![6,-15,20,-15,6,-1]:Fin 6→ℝ) o*((List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log]).zipWith
    (fun (g:ArithmeticFunction ℝ) p=>g p) L).prod
  let J := (Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun k=>k.Coprime P)
  by_cases hcut : a' ≤ (1/3+13/(25*2000000):ℝ)
  · have hlo : 1/3 ≤ a' := by
      unfold a'
      refine le_min (by norm_num) ?_
      have ht : (1:ℝ)/3 ≤ min (2/5) (max (1/3) (log ((2^j:ℕ):ℝ)/log x)) :=
        le_min (by norm_num) (le_max_left _ _)
      linarith only [ht]
    have hhi : a' ≤ 2/5 := min_le_left _ _
    have hx₀ : 0 ≤ x := by linarith only [hx]
    have hz : (∑ k∈J,B₁ k*K k) = 0 := by
      apply sum_eq_zero
      intro k hk
      have hk := mem_Ioc.mp (mem_filter.mp hk).1
      have hl : x < (k:ℝ) := (Nat.floor_lt (a := x) (n := k) hx₀).mp hk.1
      have hu : (k:ℝ) ≤ 2*x := ((Nat.cast_le.mpr hk.2).trans
        (Nat.floor_le (hx₀.trans hy.1))).trans hy.2
      have hzero : B₁ k = 0 := vanishes x hx a' hlo hhi hcut k hl hu
      rw [hzero,zero_mul]
    change |∑ k∈J,B₁ k*K k| ≤ _
    rw [hz,abs_zero]
    exact div_nonneg (mul_nonneg hC.le hx₀) (pow_nonneg (log_nonneg (by linarith only [hx])) 3)
  exact hbound w hw ho hs j y hy (lt_of_not_ge hcut)
end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1
