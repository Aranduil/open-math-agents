import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1
import Mathlib
open Finset Filter Real
open scoped Classical BigOperators Topology ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R2

def H1 : Prop :=
  ∀ t:Bool,∀ a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→
  ∃ C≥(0:ℝ),∀ᶠ x:ℝ in atTop,
  let l:ℝ:=(2-4*a)/3-1/1000000
  let Q:=(Icc 0 ⌊2*x+2⌋₊).filter fun q:ℕ=>
    let r:ℝ:=q
    Nat.Prime q∧x<r^3∧r^5≤(2*x)^2∧2*x<r^3∧r^5≤x^2∧a<log r/log x∧log r/log x≤b
  ∀ w:ArithmeticFunction ℝ,(∀ n,|w n|≤1)→(∀ n,w n≠0→n.Coprime 2)→
  let z:=x^(1/log (log x))
  let Z:=((range (⌊z⌋₊+1)).filter fun p:ℕ=>Nat.Prime p∧(p:ℝ)<z).prod id
  let B(j k:ℕ):ℝ:=∑ q∈Q.filter (fun q=>Nat.log 2 (q-1)=j),∑ n∈Icc 1 ⌊x^l⌋₊,w n*
    ((if q*n∣k+2 then 1 else 0)-(if k.Coprime (q*n) then 1/(↑(Nat.totient (q*n)):ℝ) else 0))
  let Y:=⌊(2*x)^(1/6:ℝ)⌋₊
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤Y then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩
  let E:ℕ→ℕ→Finset (List ℕ):=Nat.rec (fun n=>if n=1 then {[]} else ∅)
    (fun _ f n=>n.divisorsAntidiagonal.biUnion (fun d=>(f d.2).image (List.cons d.1)))
  let F (i:ℕ):List (ArithmeticFunction ℝ):=List.replicate i G++List.replicate (i-1) (ζ : ArithmeticFunction ℝ)++[ArithmeticFunction.log]
  let α (j:ℕ):ℝ:=min (2/5) (min (2/5) (max (1/3) (log ((2^j:ℕ):ℝ)/log x))+1/2000000/50)
  let R (i j k:ℕ):ℝ:=∑ v∈(E (F i).length k).filter (fun v=>
    let S:=range v.length;let u:=⌊(k:ℝ)^(1-α j)⌋₊
    (¬(∃ I⊆S,⌈(k:ℝ)^(α j)⌉₊≤I.prod (fun z=>v[z]!)∧I.prod (fun z=>v[z]!)≤u)∧¬(∃ z∈S,u<v[z]!)∧((S.filter (fun z=>v[z]!≤⌊(k:ℝ)^(1-2*α j)⌋₊)).prod (fun z=>v[z]!))≤⌊x^(1/2000000:ℝ)⌋₊)∧decide (⌊(k:ℝ)^(1-2*α j)⌋₊<v[v.length-1]!)=t
),((F i).zipWith (fun (g:ArithmeticFunction ℝ) n=>g n) v).prod
  ∀ y∈Icc ⌊x⌋₊ ⌊2*x⌋₊,∀ j i:ℕ,i∈Icc 1 6→|∑ k∈Ioc ⌊x⌋₊ y,if k.Coprime Z then R i j k*B j k else 0|≤C*x/(log x)^3

def H2 : Prop :=
  ∀ w:ArithmeticFunction ℝ,(∀ n,|w n|≤1)→∃ u:ArithmeticFunction ℝ,(∀ n,|u n|≤1)∧(∀ n,u n≠0→n.Coprime 2)∧
  ∀ x:ℝ,∀ k D:ℕ,∀ Q:Finset ℕ,0≤x→x<(k:ℝ)→(k:ℝ)≤2*x→
  (∀ q∈Q,2*x<(q:ℝ)^3∧(q:ℝ)^5≤x^2)→
  (∑ q∈Q,if q^5≤k^2∧k<q^3 then ∑ d∈(Icc 1 D).filter (fun d=>d.Coprime 2),
     w d*((if q*d∣k+2 then (1:ℝ) else 0)-(if k.Coprime (q*d) then ((q*d).totient:ℝ)⁻¹ else 0)) else 0)=
   ∑ q∈Q,∑ d∈Icc 1 D,u d*((if q*d∣k+2 then (1:ℝ) else 0)-(if k.Coprime (q*d) then 1/((q*d).totient:ℝ) else 0))

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1.H1 := by
  classical
  intro modes kernel a b ha hab hb hab'
  obtain ⟨C₀,h₀,e₀⟩:=modes false a b ha hab hb hab'
  obtain ⟨C₁,h₁,e₁⟩:=modes true a b ha hab hb hab'
  let β:Fin 6→ℝ:=![6,-15,20,-15,6,-1]
  let A:=∑o:Fin 6,|β o|
  have hA:0≤A:=sum_nonneg (fun i _=>abs_nonneg _)
  refine ⟨(A+1)*(C₀+C₁+1),mul_pos (by linarith) (by linarith),?_⟩
  filter_upwards [e₀,e₁,eventually_ge_atTop (2:ℝ)] with x e₀ e₁ hx
  try dsimp only
  intro w hw j y hy
  obtain ⟨u,hu,huOdd,uk⟩:=kernel w hw
  let l:ℝ:=(2-4*a)/3-1/1000000
  let S:Finset ℕ:=(Icc 0 ⌊2*x+2⌋₊).filter fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b
  let z:=x^(1/log (log x))
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id
  let K(k:ℕ):=∑ q∈S.filter (fun q=>Nat.log 2 (q-1)=j),if q^5≤k^2∧k<q^3 then
    ∑ d∈(Icc 1 ⌊x^l⌋₊).filter (fun d=>d.Coprime 2),
    w d*((if q*d∣k+2 then (1:ℝ) else 0)-(if k.Coprime (q*d) then ((q*d).totient:ℝ)⁻¹ else 0)) else 0
  let T:=Nat.rec (motive:=fun _=>ℕ→Finset (List ℕ)) (fun n=>if n=1 then {[]} else ∅) (fun _ t n=>n.divisorsAntidiagonal.biUnion (fun p=>(t p.2).image (List.cons p.1)))
  let a':=min (2/5:ℝ) (min (2/5:ℝ) (max (1/3:ℝ) (log ((2^j:ℕ):ℝ)/log x))+1/2000000/50)
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩
  let Q(k:ℕ)(L:List ℕ):=(range L.length).powerset.filter (fun I=>
  ⌈(k:ℝ)^a'⌉₊≤I.prod (fun i=>L[i]!)∧I.prod (fun i=>L[i]!)≤⌊(k:ℝ)^(1-a')⌋₊)
  let U(k:ℕ)(L:List ℕ):=∃ i∈range L.length,⌊(k:ℝ)^(1-a')⌋₊<L[i]!
  let R(k:ℕ)(L:List ℕ):=((range L.length).filter (fun i=>L[i]!≤⌊(k:ℝ)^(1-2*a')⌋₊)).prod (fun i=>L[i]!)
  let shortTuples(k:ℕ)(o:Fin 6):=(T (2*(o.val+1)) k).filter (fun L=>(¬(Q k L).Nonempty∧¬U k L)∧R k L≤⌊x^(1/2000000:ℝ)⌋₊)

  let shell:=(Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun k=>k.Coprime P)
  let F(i:ℕ):List (ArithmeticFunction ℝ):=List.replicate i G++List.replicate (i-1) (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log]
  let val(o:Fin 6)(L:List ℕ):=((F (o.val+1)).zipWith (fun (g:ArithmeticFunction ℝ) p=>g p) L).prod
  let tag(k:ℕ)(L:List ℕ):=decide (⌊(k:ℝ)^(1-2*a')⌋₊<L[L.length-1]!)
  let V(t:Bool)(k:ℕ)(o:Fin 6):=∑ L∈(shortTuples k o).filter (fun L=>tag k L=t),val o L
  let H(t:Bool)(o:Fin 6):=∑ k∈shell,V t k o*K k
  let Bn(k:ℕ):ℝ:=∑ q∈S.filter (fun q=>Nat.log 2 (q-1)=j),∑ d∈Icc 1 ⌊x^l⌋₊,
    u d*((if q*d∣k+2 then 1 else 0)-(if k.Coprime (q*d) then 1/((q*d).totient:ℝ) else 0))
  have hx0:0≤x := by linarith
  have hy0:0≤y := hx0.trans hy.1
  have kb (k:ℕ) (hk:k∈shell):K k=Bn k := by
    obtain ⟨hlo,hhi⟩:=mem_Ioc.mp (mem_filter.mp hk).1
    have low:x<(k:ℝ) := (Nat.floor_lt hx0).1 hlo
    have high:(k:ℝ)≤2*x := ((Nat.le_floor_iff hy0).1 hhi).trans hy.2
    apply uk x k ⌊x^l⌋₊ (S.filter (fun q=>Nat.log 2 (q-1)=j)) hx0 low high
    intro q hq
    obtain ⟨_,_,_,_,q₀,q₁,_,_⟩:=mem_filter.mp (mem_filter.mp hq).1
    exact ⟨q₀,q₁⟩
  let balanced(k:ℕ)(L:List ℕ):Prop:=∃I⊆range L.length,
      ⌈(k:ℝ)^a'⌉₊≤I.prod (fun i=>L[i]!)∧I.prod (fun i=>L[i]!)≤⌊(k:ℝ)^(1-a')⌋₊
  have biff (k:ℕ) (L:List ℕ):(Q k L).Nonempty↔balanced k L := by
    constructor
    · rintro ⟨I,hI⟩
      obtain ⟨hS,hl,hu'⟩:=mem_filter.mp hI
      exact ⟨I,mem_powerset.mp hS,hl,hu'⟩
    · rintro ⟨I,hS,hl,hu'⟩
      exact ⟨I,mem_filter.mpr ⟨mem_powerset.mpr hS,hl,hu'⟩⟩
  let ok(k:ℕ)(L:List ℕ):Prop:=¬balanced k L∧¬U k L∧R k L≤⌊x^(1/2000000:ℝ)⌋₊
  let N(t:Bool)(o:Fin 6)(k:ℕ):=∑ L∈(T (F (o.val+1)).length k).filter (fun L=>ok k L∧tag k L=t),val o L
  have fl (o:Fin 6):(F (o.val+1)).length=2*(o.val+1) := by
    simp only [F,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    omega
  have nv (t:Bool) (o:Fin 6) (k:ℕ):N t o k=V t k o := by
    dsimp only [N,V]
    refine sum_congr ?_ (fun _ _=>rfl)
    ext L
    simp only [fl,shortTuples,ok,mem_filter,biff]
    tauto
  have hy':⌊y⌋₊∈Icc ⌊x⌋₊ ⌊2*x⌋₊ := mem_Icc.mpr ⟨Nat.floor_mono hy.1,Nat.floor_mono hy.2⟩
  let X:=x/(log x)^3
  have hx₁:1≤x:=by linarith
  have hX:0≤X:=div_nonneg hx0 (pow_nonneg (Real.log_nonneg hx₁) _)
  have cost (t:Bool) (o:Fin 6):|H t o|≤(if t then C₁ else C₀)*X := by
    have ho:o.val+1∈Icc 1 6 := mem_Icc.mpr ⟨by omega,by have := o.isLt;omega⟩
    have vbound:|∑ k∈Ioc ⌊x⌋₊ ⌊y⌋₊,if k.Coprime P then N t o k*Bn k else 0|≤
        (if t then C₁ else C₀)*x/(log x)^3 := by
      cases t with
      | false => exact e₀ u hu huOdd ⌊y⌋₊ hy' j (o.val+1) ho
      | true => exact e₁ u hu huOdd ⌊y⌋₊ hy' j (o.val+1) ho
    have hFn:H t o=∑k∈Ioc ⌊x⌋₊ ⌊y⌋₊,if k.Coprime P then N t o k*Bn k else 0 := by
      calc
        _ = ∑k∈shell,N t o k*Bn k := by
          apply sum_congr rfl;intro k hk;rw [nv,kb k hk]
        _ = _ := by simp only [shell,Finset.sum_filter]
    simpa only [hFn,X,mul_div_assoc] using vbound
  have split (k:ℕ) (o:Fin 6):(∑L∈shortTuples k o,val o L)=V false k o+V true k o := by
    simp only [V,Finset.sum_filter,←sum_add_distrib]
    apply sum_congr rfl;intro L _
    cases ht:tag k L <;> simp [ht]
  have exchange :
      (∑k∈shell,(∑o:Fin 6,∑L∈shortTuples k o,β o*val o L)*K k)=
      ∑o:Fin 6,β o*(H false o+H true o) := by
    calc
      _ = ∑ k∈shell,∑o:Fin 6,β o*(V false k o*K k+V true k o*K k) := by
        apply sum_congr rfl;intro k _
        rw [sum_mul]
        apply sum_congr rfl;intro o _
        rw [←mul_sum,split];ring
      _ = ∑o:Fin 6,∑k∈shell,β o*(V false k o*K k+V true k o*K k) := sum_comm
      _ = _ := by
        apply sum_congr rfl;intro o _
        rw [←mul_sum,sum_add_distrib]
  change |∑k∈shell,(∑o:Fin 6,∑L∈shortTuples k o,β o*val o L)*K k|≤_
  rw [exchange]
  calc
    _ ≤ ∑o:Fin 6,|β o*(H false o+H true o)| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le (univ:Finset (Fin 6)) (fun o=>β o*(H false o+H true o))
    _ ≤ ∑o:Fin 6,|β o| * (C₀*X+C₁*X) := by
      apply sum_le_sum;intro o _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (abs_add_le _ _).trans (add_le_add (cost false o) (cost true o))
    _ = A*((C₀+C₁)*X) := by rw [←sum_mul,add_mul]
    _ ≤ (A+1)*((C₀+C₁+1)*X) := mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (by linarith) hX)
      (mul_nonneg (add_nonneg h₀ h₁) hX) (by linarith)
    _ = _ := by dsimp only [X];ring
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R2
