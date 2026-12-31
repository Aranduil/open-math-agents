import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2
import Mathlib

open Filter Finset Real
open scoped Classical Topology BigOperators FourierTransform
private theorem long_from_power_and_bands : 
  (
  ∃ K>(0:ℝ),∀ᶠ x:ℝ in atTop,∀ N Q R D:ℝ,
    let e:ℝ:=1/2000000/100;
    let F:=x^e;
    x^(8*e)≤N→1≤Q→1≤R→1≤D→D∈Set.Icc (Q*R/F) (F*(Q*R))→
    Q^2*R≤x^(1-1/320:ℝ)→N^(5/2:ℝ)*Q*R^(5/2:ℝ)≤x^(1-1/320:ℝ)→
    N^(5/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ)≤x^(1-1/320:ℝ)→
    ∀ d:ℕ,0<d→(d:ℝ)≤F→∀ (P S I J:Finset ℕ)(H:Finset ℤ),
    (∀ n∈P,(n:ℝ)∈Set.Icc (N/F) (F*N))→(∀ s∈S,(s:ℝ)∈Set.Icc (R/F) (F*R))→
    (∀ h∈H,|(h:ℝ)|≤F*(N*Q^2*R^2/x))→(∀ r∈I,(r:ℝ)∈Set.Icc Q (2*Q))→
    (∀ k∈J,(k:ℝ)∈Set.Icc D (2*D))→∀ T:ℕ→Finset (ℕ×ℕ×ℤ),
    (∀ n∈P,∀ z∈T n,z.1∈P∧z.2.1∈S∧z.2.2∈H∧z.2.2≠0∧(n:ℤ)≠z.1∧IsCoprime (z.1:ℤ) n)→
    ∀ (w:ℕ→(ℕ×ℕ×ℤ)→ℂ)(W:ℝ),0≤W→(∀ n∈P,∀ z∈T n,‖w n z‖≤W)→
    (∑ r∈I,∑ k∈J,∑ n∈P,‖∑ z∈T n,let u:=d*k*z.1;let v:=n*r*z.2.1;
    if u.Coprime v then w n z*fourier 1
    (((((-2)*z.2.2*((1:ℤ)*n-z.1):ℤ):ℝ)*(u.gcdA v:ℝ)/(((n*r:ℕ):ℝ)*z.2.1):ℝ):UnitAddCircle)
    else 0‖^2)≤K*W^2*(N^3*Q^2*R^3)*x^(-(1/640:ℝ))
  ) →
  (
  ∀ K>(0:ℝ),∃ C>(0:ℝ),∀ᶠ x:ℝ in atTop,
   (∀ N Q R D:ℝ,
    let e:ℝ:=1/2000000/100;
    let F:=x^e;
    x^(8*e)≤N→1≤Q→1≤R→1≤D→D∈Set.Icc (Q*R/F) (F*(Q*R))→
    Q^2*R≤x^(1-1/320:ℝ)→N^(5/2:ℝ)*Q*R^(5/2:ℝ)≤x^(1-1/320:ℝ)→
    N^(5/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ)≤x^(1-1/320:ℝ)→
    ∀ d:ℕ,0<d→(d:ℝ)≤F→∀ (P S I J:Finset ℕ)(H:Finset ℤ),
    (∀ n∈P,(n:ℝ)∈Set.Icc (N/F) (F*N))→(∀ s∈S,(s:ℝ)∈Set.Icc (R/F) (F*R))→
    (∀ h∈H,|(h:ℝ)|≤F*(N*Q^2*R^2/x))→(∀ r∈I,(r:ℝ)∈Set.Icc Q (2*Q))→
    (∀ k∈J,(k:ℝ)∈Set.Icc D (2*D))→∀ T:ℕ→Finset (ℕ×ℕ×ℤ),
    (∀ n∈P,∀ z∈T n,z.1∈P∧z.2.1∈S∧z.2.2∈H∧z.2.2≠0∧(n:ℤ)≠z.1∧IsCoprime (z.1:ℤ) n)→
    ∀ (w:ℕ→(ℕ×ℕ×ℤ)→ℂ)(W:ℝ),0≤W→(∀ n∈P,∀ z∈T n,‖w n z‖≤W)→
    (∑ r∈I,∑ k∈J,∑ n∈P,‖∑ z∈T n,let u:=d*k*z.1;let v:=n*r*z.2.1;
    if u.Coprime v then w n z*fourier 1
    (((((-2)*z.2.2*((1:ℤ)*n-z.1):ℤ):ℝ)*(u.gcdA v:ℝ)/(((n*r:ℕ):ℝ)*z.2.1):ℝ):UnitAddCircle)
    else 0‖^2)≤K*W^2*(N^3*Q^2*R^3)*x^(-(1/640:ℝ)))→
   ∀ t r ν:ℝ,
   1/3<t→t≤2/5→49/1000<r → r≤(2-4*t)/3-1/2000000→
   19/40000000≤ν→ν≤(3*t-1)/2+1/20000000→1-1/2000000<2*(t+r)+ν→
   ∀ S E:Finset ℕ,
   (∀q∈S,q.Prime∧(q:ℝ)∈Set.Icc (x^t) (2*x^t))→
   (∀d∈E,d.Coprime 2∧(d:ℝ)∈Set.Icc (x^r) (2*x^r))→
   let z:=x^(1/log (log x));
   let A:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
   let P:=((Icc 1 ⌊2*x^ν⌋₊).filter (fun n:ℕ=>x^ν<(n:ℝ)∧(n:ℝ)≤2*x^ν∧n.Coprime A)).filter Squarefree;
   ∀ (w β:ℕ→ℝ)(W:ℝ),0≤W→(∀d∈E,|w d|≤1)→(∀n∈P,|β n|≤W)→
   let Q:=(S×ˢE).image (fun e=>e.1*e.2);
   let c(j:ℕ):=∑ e∈(S×ˢE).filter (fun e=>e.1*e.2=j),w e.2;
   let M:=x^(1-ν);
   let B:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
   let F:=((𝓕 (fun s:ℝ=>(B s:ℂ))) (0:ℝ)).re;
   let D:Finset ℕ:=Q.filter (fun d:ℕ=>Int.gcd (-2) (d:ℤ)=1);
   let R(m:ℕ):=∑ d∈D,if m.Coprime d then c d*∑ n∈P,
     if Int.ModEq (↑d:ℤ) ((m:ℤ)*n) (-2) then β n else 0 else 0;
   (∑ m∈Icc 0 ⌈3*M⌉₊,B ((m:ℝ)/M)*R m^2) - M*F*
   (∑ d∈D,∑ e∈D,(c d*c e/(d.lcm e:ℝ))*∑ n∈P,∑ k∈P,
     if n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k then β n*β k else 0)≤C*W^2*x^(1+ν-1/20000000000)
  ) →
  (
  ∀ a b:ℝ,1/3≤a→a<b→b≤2/5→b-a≤1/100000000→
   ∀ x : ℝ, 1 < x → ∀ i k : ℕ,∀ ν:ℝ,19*(1/2000000)/20≤ν→
   ν≤(3*min (2/5) (max (1/3) (log ((2^i:ℕ):ℝ)/log x))-1)/2+1/20000000→
   1-1/2000000<2*(min (2/5) (max (1/3) (log ((2^i:ℕ):ℝ)/log x))+log ((2^k:ℕ):ℝ)/log x)+ν→
   let S:=((Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)).filter (fun q=>Nat.log 2 (q-1)=i);
   let d:ℝ:=(2-4*a)/3-1/1000000;
   let E:=((Icc 1 ⌊x^d⌋₊).filter (fun r=>r.Coprime 2)).filter (fun r=>Nat.log 2 r=k);
   S.Nonempty→ E.Nonempty→
   let t:=min (2/5) (max (1/3) (log ((2^i:ℕ):ℝ)/log x));
   let r:=log ((2^k:ℕ):ℝ)/log x;
   1/3<t∧t≤2/5∧49/1000<r∧r≤(2-4*t)/3-1/2000000∧
   (∀ q∈S,q.Prime∧(q:ℝ)∈Set.Icc (x^t) (2*x^t))∧
   (∀ d∈E,d.Coprime 2∧(d:ℝ)∈Set.Icc (x^r) (2*x^r))
  ) →
  (
  ∀ N:ℕ,∀ a b:ℝ,1/3≤a→a<b→b≤2/5→b-a≤1/100000000→
   ∀ᶠ x:ℝ in atTop,∀ i k:ℕ,∀ ν:ℝ,19*(1/2000000)/20≤ν→
   ν≤(3*min (2/5) (max (1/3) (log ((2^i:ℕ):ℝ)/log x))-1)/2+1/20000000→
   1-1/2000000<2*(min (2/5) (max (1/3) (log ((2^i:ℕ):ℝ)/log x))+log ((2^k:ℕ):ℝ)/log x)+ν→
   let S:=((Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)).filter (fun q=>Nat.log 2 (q-1)=i);
   let d:ℝ:=(2-4*a)/3-1/1000000;
   let E:=((Icc 1 ⌊x^d⌋₊).filter (fun r=>r.Coprime 2)).filter (fun r=>Nat.log 2 r=k);
   S.Nonempty→ E.Nonempty→
   let V(f:ArithmeticFunction ℝ)(Q:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤Q;
   ∀ w:ArithmeticFunction ℝ,V w (x^d)→
   (∀ Q R:ℝ,1≤Q→1≤R→Q*R=x^d→∃ f g,V f Q∧V g R∧w=f*g)→
   (∃ J:Finset ℕ,2∉J∧∀ n,w n≠0→n.primeFactors⊆J)→
   let z:=x^(1/log (log x));
   let A:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
   let P:=((Icc 1 ⌊2*x^ν⌋₊).filter (fun n:ℕ=>x^ν<(n:ℝ)∧(n:ℝ)≤2*x^ν∧n.Coprime A)).filter Squarefree;
   let W:=((1+log (2*x))*(log x)^2)^12;
   ∀ β:ℕ→ℝ,(∀ n∈P,|β n|≤W)→
   let Q:=(S×ˢE).image (fun e=>e.1*e.2);
   let c(j:ℕ):=∑ e∈(S×ˢE).filter (fun e=>e.1*e.2=j),w e.2;
   let M:=x^(1-ν);
   let B:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
   let F:=((𝓕 (fun s:ℝ=>(B s:ℂ))) (0:ℝ)).re;
   let D:Finset ℕ:=Q.filter (fun d:ℕ=>Int.gcd (-2) (d:ℤ)=1);
   let R(m:ℕ):=∑ d∈D,if m.Coprime d then c d*∑ n∈P,
     if Int.ModEq (↑d:ℤ) ((m:ℤ)*n) (-2) then β n else 0 else 0;
   (∑ m∈Icc 0 ⌈3*M⌉₊,B ((m:ℝ)/M)*R m^2) - M*F*
   (∑ d∈D,∑ e∈D,(c d*c e/(d.lcm e:ℝ))*∑ n∈P,∑ k∈P,
     if n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k then β n*β k else 0)≤W^2*x^(1+ν)/(log x)^N
  ) := by
  intro raw power bands N a b ha hab hb hn
  obtain ⟨K,hK,hrAt⟩ := raw
  obtain ⟨C,hC,he⟩ := power K hK
  have hρ : (0:ℝ)<1/20000000000 := by norm_num
  have hl := (isLittleO_log_rpow_rpow_atTop (N:ℝ) hρ).bound (one_div_pos.mpr hC)
  filter_upwards [hrAt,he,hl,eventually_gt_atTop (1:ℝ)] with x hRaw he hl hx
  intro i k ν hlo hhi hsep S d E hS hE V w hw hSplit hOdd z A P W β hβ Q c M B mass D row
  let t := min (2/5) (max (1/3) (log ((2^i:ℕ):ℝ)/log x))
  let r := log ((2^k:ℕ):ℝ)/log x
  obtain ⟨ht,ht',hr,hr',hS',hE'⟩ := bands a b ha hab hb hn x hx i k ν hlo hhi hsep hS hE
  have hW : 0≤W := by unfold W; positivity
  have hlo' : (19 / 40000000 : ℝ) ≤ ν := by
    convert hlo using 1 <;> norm_num
  have h := he hRaw t r ν ht ht' hr hr' hlo' hhi hsep S E hS' hE' w β W hW (fun e _ => hw.1 e) hβ
  have hp : (log x)^N ≤ (1/C)*x^(1/20000000000:ℝ) := by
    simpa only [rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (log_nonneg hx.le) _),
      abs_of_nonneg (rpow_nonneg (zero_le_one.trans hx.le) _)] using hl
  refine h.trans ((le_div_iff₀ (pow_pos (log_pos hx) _)).mpr ?_)
  have ht := mul_le_mul_of_nonneg_left hp
    (show 0≤C*W^2*x^(1+ν-1/20000000000) by positivity)
  refine ht.trans_eq ?_
  rw [rpow_sub (zero_lt_one.trans hx)]
  field_simp [hC.ne', (rpow_pos_of_pos (zero_lt_one.trans hx) (1/20000000000:ℝ)).ne'] <;> ring

open scoped Classical
open InversePhase renaming rowCost → ρ, taylorCost → σ
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1

def H1 : Prop :=
 (∀e>(0:ℝ),∃N,∀b,Nat.find (σ e b)≤N)→
  ∃ K>(0:ℝ),∀ᶠ x:ℝ in atTop,∀ N Q R D:ℝ,
   let e:ℝ:=1/2000000/100;
   let F:=x^e;
   x^(8*e)≤N→1≤Q→1≤R→1≤D→D∈Set.Icc (Q*R/F) (F*(Q*R))→
   Q^2*R≤x^(1-1/320:ℝ)→N^(5/2:ℝ)*Q*R^(5/2:ℝ)≤x^(1-1/320:ℝ)→
   N^(5/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ)≤x^(1-1/320:ℝ)→
   ∀ d:ℕ,0<d→(d:ℝ)≤F→∀ (P S I J:Finset ℕ)(H:Finset ℤ),
   (∀ n∈P,(n:ℝ)∈Set.Icc (N/F) (F*N))→(∀ s∈S,(s:ℝ)∈Set.Icc (R/F) (F*R))→
   (∀ h∈H,|(h:ℝ)|≤F*(N*Q^2*R^2/x))→(∀ r∈I,(r:ℝ)∈Set.Icc Q (2*Q))→
   (∀ k∈J,(k:ℝ)∈Set.Icc D (2*D))→∀ T:ℕ→Finset (ℕ×ℕ×ℤ),
   (∀ n∈P,∀ z∈T n,z.1∈P∧z.2.1∈S∧z.2.2∈H∧z.2.2≠0∧(n:ℤ)≠z.1∧IsCoprime (z.1:ℤ) n)→
   ∀ (w:ℕ→(ℕ×ℕ×ℤ)→ℂ)(W:ℝ),0≤W→(∀ n∈P,∀ z∈T n,‖w n z‖≤W)→
   (∑ r∈I,∑ k∈J,∑ n∈P,‖∑ z∈T n,let u:=d*k*z.1;let v:=n*r*z.2.1;
   if u.Coprime v then w n z*fourier 1
   (((((-2)*z.2.2*((1:ℤ)*n-z.1):ℤ):ℝ)*(u.gcdA v:ℝ)/(((n*r:ℕ):ℝ)*z.2.1):ℝ):UnitAddCircle)
   else 0‖^2)≤K*W^2*(N^3*Q^2*R^3)*x^(-(1/640:ℝ))

def H2 : Prop :=
 ∀ K>(0:ℝ),∃ C>(0:ℝ),∀ᶠ x:ℝ in atTop,
  (∀ N Q R D:ℝ,
   let e:ℝ:=1/2000000/100;
   let F:=x^e;
   x^(8*e)≤N→1≤Q→1≤R→1≤D→D∈Set.Icc (Q*R/F) (F*(Q*R))→
   Q^2*R≤x^(1-1/320:ℝ)→N^(5/2:ℝ)*Q*R^(5/2:ℝ)≤x^(1-1/320:ℝ)→
   N^(5/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ)≤x^(1-1/320:ℝ)→
   ∀ d:ℕ,0<d→(d:ℝ)≤F→∀ (P S I J:Finset ℕ)(H:Finset ℤ),
   (∀ n∈P,(n:ℝ)∈Set.Icc (N/F) (F*N))→(∀ s∈S,(s:ℝ)∈Set.Icc (R/F) (F*R))→
   (∀ h∈H,|(h:ℝ)|≤F*(N*Q^2*R^2/x))→(∀ r∈I,(r:ℝ)∈Set.Icc Q (2*Q))→
   (∀ k∈J,(k:ℝ)∈Set.Icc D (2*D))→∀ T:ℕ→Finset (ℕ×ℕ×ℤ),
   (∀ n∈P,∀ z∈T n,z.1∈P∧z.2.1∈S∧z.2.2∈H∧z.2.2≠0∧(n:ℤ)≠z.1∧IsCoprime (z.1:ℤ) n)→
   ∀ (w:ℕ→(ℕ×ℕ×ℤ)→ℂ)(W:ℝ),0≤W→(∀ n∈P,∀ z∈T n,‖w n z‖≤W)→
   (∑ r∈I,∑ k∈J,∑ n∈P,‖∑ z∈T n,let u:=d*k*z.1;let v:=n*r*z.2.1;
   if u.Coprime v then w n z*fourier 1
   (((((-2)*z.2.2*((1:ℤ)*n-z.1):ℤ):ℝ)*(u.gcdA v:ℝ)/(((n*r:ℕ):ℝ)*z.2.1):ℝ):UnitAddCircle)
   else 0‖^2)≤K*W^2*(N^3*Q^2*R^3)*x^(-(1/640:ℝ)))→
  ∀ t r ν:ℝ,
  1/3<t→t≤2/5→49/1000<r → r≤(2-4*t)/3-1/2000000→
  19/40000000≤ν→ν≤(3*t-1)/2+1/20000000→1-1/2000000<2*(t+r)+ν→
  ∀ S E:Finset ℕ,
  (∀q∈S,q.Prime∧(q:ℝ)∈Set.Icc (x^t) (2*x^t))→
  (∀d∈E,d.Coprime 2∧(d:ℝ)∈Set.Icc (x^r) (2*x^r))→
  let z:=x^(1/log (log x));
  let A:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let P:=((Icc 1 ⌊2*x^ν⌋₊).filter (fun n:ℕ=>x^ν<(n:ℝ)∧(n:ℝ)≤2*x^ν∧n.Coprime A)).filter Squarefree;
  ∀ (w β:ℕ→ℝ)(W:ℝ),0≤W→(∀d∈E,|w d|≤1)→(∀n∈P,|β n|≤W)→
  let Q:=(S×ˢE).image (fun e=>e.1*e.2);
  let c(j:ℕ):=∑ e∈(S×ˢE).filter (fun e=>e.1*e.2=j),w e.2;
  let M:=x^(1-ν);
  let B:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let F:=((𝓕 (fun s:ℝ=>(B s:ℂ))) (0:ℝ)).re;
  let D:Finset ℕ:=Q.filter (fun d:ℕ=>Int.gcd (-2) (d:ℤ)=1);
  let R(m:ℕ):=∑ d∈D,if m.Coprime d then c d*∑ n∈P,
    if Int.ModEq (↑d:ℤ) ((m:ℤ)*n) (-2) then β n else 0 else 0;
  (∑ m∈Icc 0 ⌈3*M⌉₊,B ((m:ℝ)/M)*R m^2) - M*F*
  (∑ d∈D,∑ e∈D,(c d*c e/(d.lcm e:ℝ))*∑ n∈P,∑ k∈P,
    if n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k then β n*β k else 0)≤C*W^2*x^(1+ν-1/20000000000)

def H3 : Prop :=
 ∀ a b:ℝ,1/3≤a→a<b→b≤2/5→b-a≤1/100000000→
  ∀ x : ℝ, 1 < x → ∀ i k : ℕ,∀ ν:ℝ,19*(1/2000000)/20≤ν→
  ν≤(3*min (2/5) (max (1/3) (log ((2^i:ℕ):ℝ)/log x))-1)/2+1/20000000→
  1-1/2000000<2*(min (2/5) (max (1/3) (log ((2^i:ℕ):ℝ)/log x))+log ((2^k:ℕ):ℝ)/log x)+ν→
  let S:=((Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)).filter (fun q=>Nat.log 2 (q-1)=i);
  let d:ℝ:=(2-4*a)/3-1/1000000;
  let E:=((Icc 1 ⌊x^d⌋₊).filter (fun r=>r.Coprime 2)).filter (fun r=>Nat.log 2 r=k);
  S.Nonempty→ E.Nonempty→
  let t:=min (2/5) (max (1/3) (log ((2^i:ℕ):ℝ)/log x));
  let r:=log ((2^k:ℕ):ℝ)/log x;
  1/3<t∧t≤2/5∧49/1000<r∧r≤(2-4*t)/3-1/2000000∧
  (∀ q∈S,q.Prime∧(q:ℝ)∈Set.Icc (x^t) (2*x^t))∧
  (∀ d∈E,d.Coprime 2∧(d:ℝ)∈Set.Icc (x^r) (2*x^r))

theorem main : H1 → H2 → H3 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2.H1 := by
  intro step1 step2 step3 hTaylor
  exact long_from_power_and_bands (step1 hTaylor) step2 step3
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1
