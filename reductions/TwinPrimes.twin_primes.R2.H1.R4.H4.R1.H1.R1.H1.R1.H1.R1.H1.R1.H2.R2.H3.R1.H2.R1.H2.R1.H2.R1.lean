import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1
import Mathlib
open Filter Finset Real
open _root_.Nat renaming log → nl
open List renaming replicate → rp
open List (cons)
open Finset renaming range → rg
open ArithmeticFunction renaming log → al
open Set renaming Icc → Jx
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius

private theorem strict_hb_marked_normalize (x a b : ℝ) (hx : 0≤x) (i : ℕ) :
    (((Icc 0 ⌊2*x+2⌋₊).filter fun q:ℕ=>let u:ℝ:=q;
      q.Prime∧x<u^3∧u^5≤(2*x)^2∧2*x<u^3∧u^5≤x^2∧a<log u/log x∧log u/log x≤b).filter
      (fun q=>Nat.log 2 (q-1)=i)) =
    (((Icc 0 ⌊2*x+2⌋₊).filter fun q:ℕ=>let u:ℝ:=q;
      q.Prime∧2*x<u^3∧u^5≤x^2∧a<log u/log x∧log u/log x≤b).filter (fun q=>Nat.log 2 (q-1)=i)) := by
  ext q
  simp only [Finset.mem_filter]
  have h₁ : 2*x<(q:ℝ)^3 → x<(q:ℝ)^3 := by intro h; linarith only [hx,h]
  have h₂ : (q:ℝ)^5≤x^2 → (q:ℝ)^5≤(2*x)^2 := by intro h; nlinarith only [h,sq_nonneg x]
  constructor
  · rintro ⟨⟨hI,hP,_,_,h₃,h₅,ha,hb⟩,hi⟩
    exact ⟨⟨hI,hP,h₃,h₅,ha,hb⟩,hi⟩
  · rintro ⟨⟨hI,hP,h₃,h₅,ha,hb⟩,hi⟩
    exact ⟨⟨hI,hP,h₁ h₃,h₂ h₅,h₃,h₅,ha,hb⟩,hi⟩

private theorem strict_hb_plain_discrepancy (T U : Finset ℕ) (α β : ℕ→ℝ) (d : ℕ) :
  (∑ m∈T,∑ n∈U,α m*β n*((if d∣m*n+2 then 1 else 0)-(if (m*n).Coprime d then (d.totient:ℝ)⁻¹ else 0))) =
  (∑ m∈T,∑ n∈U,if Int.ModEq (d:ℤ) ((m:ℤ)*n) (-2) then α m*β n else 0)-
  (∑ m∈T,∑ n∈U,if (m*n).Coprime d then α m*β n else 0)/(d.totient:ℝ) := by
  simp only [div_eq_mul_inv,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine sum_congr rfl fun m _=>sum_congr rfl fun n _=>?_
  have hh : Int.ModEq (d:ℤ) ((m:ℤ)*n) (-2) ↔ d∣m*n+2 := by
    constructor
    · intro h
      have h' : (d:ℤ)∣((m*n+2:ℕ):ℤ) := by
        simpa only [neg_sub,sub_neg_eq_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
          dvd_neg.mpr (Int.modEq_iff_dvd.mp h)
      exact_mod_cast h'
    · intro h
      have h' : (d:ℤ)∣((m*n+2:ℕ):ℤ) := by exact_mod_cast h
      apply Int.modEq_iff_dvd.mpr
      apply dvd_neg.mp
      simpa only [neg_sub,sub_neg_eq_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using h'
  by_cases hd : d ∣ m * n + 2
  · have hm := hh.mpr hd
    split_ifs <;> ring
  · have hm : ¬ Int.ModEq (d : ℤ) ((m : ℤ) * n) (-2) := fun h => hd (hh.mp h)
    split_ifs <;> ring

private theorem strict_hb_kernel_sum_reorder (Q D T U : Finset ℕ) (f : ℕ→ℝ) (α β : ℕ→ℝ)
     (H : ℕ→ℕ→ℝ) :
    (∑ m∈T,∑ n∈U,α m*β n*(∑ q∈Q,∑ d∈D,f d*H (q*d) (m*n))) =
    (∑ q∈Q,∑ d∈D,f d*(∑ m∈T,∑ n∈U,α m*β n*H (q*d) (m*n))) := by
  let K (m n q d : ℕ) := α m*β n*(f d*H (q*d) (m*n))
  calc
    _ = ∑ m∈T,∑ n∈U,∑ q∈Q,∑ d∈D,K m n q d := by simp only [Finset.mul_sum,K]
    _ = ∑ m∈T,∑ q∈Q,∑ n∈U,∑ d∈D,K m n q d :=
      sum_congr rfl fun m _=>sum_comm
    _ = ∑ q∈Q,∑ m∈T,∑ n∈U,∑ d∈D,K m n q d := sum_comm
    _ = ∑ q∈Q,∑ m∈T,∑ d∈D,∑ n∈U,K m n q d :=
      sum_congr rfl fun q _=>sum_congr rfl fun m _=>sum_comm
    _ = ∑ q∈Q,∑ d∈D,∑ m∈T,∑ n∈U,K m n q d := sum_congr rfl fun q _=>sum_comm
    _ = _ := by
      simp only [Finset.mul_sum,K]
      exact sum_congr rfl fun q _=>sum_congr rfl fun d _=>sum_congr rfl fun m _=>sum_congr rfl fun n _=>by ring


private theorem subset_from_powerset (L : List ℕ) (p : Finset ℕ → Prop) [DecidablePred p] :
    ((Finset.range L.length).powerset.filter p).Nonempty ↔ ∃ I⊆Finset.range L.length,p I := by
  constructor
  · rintro ⟨I,hI⟩
    obtain ⟨hI,hp⟩ := Finset.mem_filter.mp hI
    exact ⟨I,Finset.mem_powerset.mp hI,hp⟩
  · rintro ⟨I,hI,hp⟩
    exact ⟨I,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hI,hp⟩⟩

open scoped Classical
open InversePhase renaming rowCost → ρ, taylorCost → σ
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  (∀e>(0:ℝ),∃N,∀b,Nat.find (σ e b)≤N)→
  (∀A≥(1:ℝ),∃C>0,∀ᶠ x:ℝ in atTop,∀u v:ℝ,x≤u→u≤v→v≤2*x→∀q r:ℕ,0<q → r.Coprime q→|∑p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A)→
  ∀ N:ℕ,∀ a b:ℝ,1/3≤a→a<b→b≤2/5→b-a≤1/100000000→
   ∃ C>0,∀ᶠ x:ℝ in atTop,∀ i:ℕ,∀ ν:ℝ,19*(1/2000000)/20≤ν→
   ν≤(3*min (2/5) (max (1/3) (log ((2^i:ℕ):ℝ)/log x))-1)/2+1/20000000→
   let z:=x^(1/log (log x));
   let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
   let S:=((Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)).filter (fun q=>Nat.log 2 (q-1)=i);
   let d:ℝ:=(2-4*a)/3-1/1000000;
   let D:=(Icc 1 ⌊x^d⌋₊).filter (fun r=>r.Coprime 2);
   let V(f:ArithmeticFunction ℝ)(R:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤R;
   ∀ w:ArithmeticFunction ℝ,V w (x^d)→(∃ E:Finset ℕ,2∉E∧∀ n,w n≠0→n.primeFactors⊆E)→
   (∀ Q R:ℝ,1≤Q→1≤R→Q*R=x^d→∃ f g,V f Q∧V g R∧w=f*g)→
   ∀ o:Fin 6,∀ B:List (Finset ℕ),∀ L:List Bool,L.length=2*(o.val+1)→
   (∀ J∈B,∃ u v:ℕ,J=Ioc u v)→∀ T:Finset ℕ,
   (∀ m∈T,x^(1-ν)≤(m:ℝ)∧(m:ℝ)≤2*x^(1-ν)∧m.Coprime P)→
   let U:=((Icc 1 ⌊2*x^ν⌋₊).filter (fun n:ℕ=>x^ν<(n:ℝ)∧(n:ℝ)≤2*x^ν∧n.Coprime P));
   let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
   let F:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
   let Z:List (ArithmeticFunction ℝ):=F.zipWith (fun f J=>⟨fun n=>if n∈J∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) B;
   let A(c:Bool):ArithmeticFunction ℝ:=List.prod (α:=ArithmeticFunction ℝ) (((Z.zip L).filter (fun p=>p.2==c)).map Prod.fst);
   |∑ q∈S,∑ r∈D,w r*((∑ m∈T,∑ n∈U,if Int.ModEq (↑(q*r):ℤ) ((m:ℤ)*n) (-2) then A true m*A false n else 0)-
   (∑ m∈T,∑ n∈U,if (m*n).Coprime (q*r) then A true m*A false n else 0)/((q*r).totient:ℝ))|≤C*x/(log x)^N

def H2 : Prop :=
  ∃C>0,∀ᶠ x:ℝ in atTop,∀a b:ℝ,1/3≤a→a<b→b≤2/5→b-a≤1/100000000→
 ∀i:ℕ,∀y∈Icc ⌊x⌋₊ ⌊2*x⌋₊,∀o:Fin 6,∀K≥(0:ℝ),
 let AF:=ArithmeticFunction ℝ
 let l:ℝ:=(2-4*a)/3-1/1000000
 let V(f:AF)(L:ℝ):=(∀n,|f n|≤1)∧∀n,f n≠0→(n:ℝ)≤L
 ∀w:AF,V w (x^l)→
 let Q:=((Icc 0 ⌊2*x+2⌋₊).filter fun q:ℕ=>let u:ℝ:=q;q.Prime∧2*x<u^3∧u^5≤x^2∧a<log u/log x∧log u/log x≤b).filter (fun q=>Nat.log 2 (q-1)=i)
 let D:=(Icc 1 ⌊x^l⌋₊).filter (fun d=>d.Coprime 2)
 let z:=x^(1/log (log x))
 let P:=((range (⌊z⌋₊+1)).filter fun p:ℕ=>p.Prime∧(p:ℝ)<z).prod id
 let G:AF:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:AF) n else 0,by simp⟩
 let F:=List.replicate (o.val+1) G++List.replicate o.val (ζ:AF)++[ArithmeticFunction.log]
 let A:=min (2/5) (max (1/3) (log ((2^i:ℕ):ℝ)/log x))
 let t:=min (2/5) (A+1/2000000/50)
 let J:=Ioc ⌊x⌋₊ y
 let H(d n:ℕ):ℝ:=(if d∣n+2 then 1 else 0)-(if n.Coprime d then (d.totient:ℝ)⁻¹ else 0)
 let B(n:ℕ):ℝ:=∑q∈Q,∑d∈D,w d*H (q*d) n
 let T:=Nat.rec (motive:=fun _=>ℕ→Finset (List ℕ)) (fun n=>if n=1 then {[]} else ∅)
  (fun _ f n=>n.divisorsAntidiagonal.biUnion (fun d=>(f d.2).image (List.cons d.1)))
 let U(n:ℕ)(L:List ℕ):=let I:=range L.length;let p:=fun j=>L[j]!;let f:=⌊(n:ℝ)^(1-t)⌋₊;
  ¬(∃S⊆I,⌈(n:ℝ)^t⌉₊≤S.prod p∧S.prod p≤f)∧¬(∃j∈I,f<p j)∧
  ⌊x^(1/2000000:ℝ)⌋₊<(I.filter (fun j=>p j≤⌊(n:ℝ)^(1-2*t)⌋₊)).prod p
 (∀ν:ℝ,19/40000000≤ν→ν≤(3*A-1)/2+1/20000000→
  ∀(X:List (Finset ℕ))(L:List Bool)(E:Finset ℕ),L.length=F.length→
  (∀I∈X,∃a b:ℕ,I=Ioc a b)→(∀m∈E,(m:ℝ)∈Set.Icc (x^(1-ν)) (2*x^(1-ν))∧m.Coprime P)→
  let Q:=(Icc 1 ⌊2*x^ν⌋₊).filter fun n:ℕ=>x^ν<(n:ℝ)∧(n:ℝ)≤2*x^ν∧n.Coprime P
  let M:=F.zipWith (fun f I=>⟨fun n=>if n∈I∧n.Coprime P then f n else 0,by
     split_ifs
     · exact f.map_zero'
     · rfl⟩) X
  let α(b:Bool):AF:=((M.zip L).filter (fun z=>z.2==b)).map Prod.fst|>.prod
  |∑m∈E,∑n∈Q,α true m*α false n*B (m*n)|≤K*x/(log x)^(3+12*(6+(12+8)*2+2^76-1+3)))→
  |∑n∈J.filter (fun n=>n.Coprime P),(∑L∈(T F.length n).filter (U n),(F.zipWith (fun (a:AF) b=>a b) L).prod)*B n|
  ≤(5^12*(20*K)+C)*x/(log x)^3

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.H2 :=
by
  classical
  intro full mesh hTaylor
  specialize full hTaylor
  intro centered a b ha hab hb hn
  let N : ℕ := 3+12*(6+(12+8)*2+2^76-1+3)
  have hb' : b≤2/5 := hb.trans (by norm_num)
  obtain ⟨K,hK,eFull⟩ := full centered N a b ha hab hb' hn
  obtain ⟨C,hC,eMesh⟩ := mesh
  let D : ℝ := 5^12*(20*K)+C
  refine ⟨6*20*D,by positivity,?_⟩
  filter_upwards [eFull,eMesh,eventually_gt_atTop (1:ℝ)] with x hFull hMesh hx
  intro l S V w hw hOdd hSplit j y hy z P K₀ T a' G Q U R B _hFar
  have hx₀ : 0≤x := (zero_lt_one.trans hx).le
  let J := (Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun k => k.Coprime P)
  have hy₀ : 0≤y := hx₀.trans hy.1
  have hyNat : ⌊y⌋₊∈Icc ⌊x⌋₊ ⌊2*x⌋₊ :=
    mem_Icc.mpr ⟨Nat.floor_mono hy.1,Nat.floor_mono hy.2⟩
  let S₁ := ((Icc 0 ⌊2*x+2⌋₊).filter fun q:ℕ=>let u:ℝ:=q;
    q.Prime∧2*x<u^3∧u^5≤x^2∧a<log u/log x∧log u/log x≤b).filter (fun q=>Nat.log 2 (q-1)=j)
  let D₁ := (Icc 1 ⌊x^l⌋₊).filter (fun d=>d.Coprime 2)
  let K₁ (n : ℕ) : ℝ := ∑ q∈S₁,∑ d∈D₁,w d*((if q*d∣n+2 then 1 else 0)-
    (if n.Coprime (q*d) then ((q*d).totient:ℝ)⁻¹ else 0))
  have hMark : S.filter (fun q=>nl 2 (q-1)=j)=S₁ :=
    strict_hb_marked_normalize x a b hx₀ j
  have hSame (n : ℕ) (hn : n∈J) : K₀ n = K₁ n := by
    have hn' := mem_Ioc.mp (mem_filter.mp hn).1
    have hlow : x<(n:ℝ) := (Nat.floor_lt hx₀).mp hn'.1
    have hhigh : (n:ℝ)≤2*x := ((Nat.le_floor_iff hy₀).mp hn'.2).trans hy.2
    dsimp only [K₀,K₁]
    rw [← hMark]
    refine sum_congr rfl fun q hq => ?_
    have hq' := (mem_filter.mp (mem_filter.mp hq).1).2
    have hq5 : q^5≤n^2 := by
      exact_mod_cast hq'.2.2.2.2.1.trans (pow_le_pow_left₀ hx₀ hlow.le 2)
    have hq3 : n<q^3 := by exact_mod_cast hhigh.trans_lt hq'.2.2.2.1
    rw [if_pos ⟨hq5,hq3⟩]
  let F (o : Fin 6) := rp (o.val+1) G++rp o.val (ζ:ArithmeticFunction ℝ)++[al]
  let s : Fin 6 → ℝ := ![6,-15,20,-15,6,-1]
  let A (n:ℕ)(v:List ℕ) : Prop := (¬(Q n v).Nonempty∧¬U n v)∧¬(R n v≤⌊x^(1/2000000:ℝ)⌋₊)
  let W (o:Fin 6)(n:ℕ) : ℝ := ∑ v∈(T (2*(o.val+1)) n).filter (A n),
    ((F o).zipWith (fun (g:ArithmeticFunction ℝ) p=>g p) v).prod
  let meshSelector (n : ℕ) (v : List ℕ) : Prop :=
    let I := range v.length
    let p := fun j => v[j]!
    let f := ⌊(n : ℝ)^(1-a')⌋₊
    ¬(∃ S ⊆ I, ⌈(n : ℝ)^a'⌉₊ ≤ S.prod p ∧ S.prod p ≤ f) ∧
      ¬(∃ j ∈ I, f < p j) ∧
      ⌊x^(1/2000000 : ℝ)⌋₊ < (I.filter (fun j => p j ≤ ⌊(n : ℝ)^(1-2*a')⌋₊)).prod p
  have hSelector (n : ℕ) (v : List ℕ) : meshSelector n v ↔ A n v := by
    simp only [meshSelector,A,Q,U,R,subset_from_powerset,not_le,and_assoc]
  have by_order (o:Fin 6) : |∑ n∈J,W o n*K₁ n|≤D*x/(log x)^3 := by
    have hFlen : (F o).length = 2 * (o.val + 1) := by
      simp only [F,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
      omega
    let meshSum (n : ℕ) : ℝ := ∑ v ∈ (T (F o).length n).filter (meshSelector n),
      ((F o).zipWith (fun (g : ArithmeticFunction ℝ) p => g p) v).prod
    have hMeshSum (n : ℕ) : meshSum n = W o n := by
      dsimp only [meshSum,W]
      rw [hFlen]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext v
      simp only [mem_filter,hSelector]
    have hLocal := hMesh a b ha hab hb' hn j ⌊y⌋₊ hyNat o K hK.le w hw
    have hApplied := hLocal (by
      intro ν hν hν' X L E hL hBox hT Q' M α
      have hLen : L.length = 2 * (o.val + 1) := hL.trans hFlen
      have hz : 19*(1/2000000:ℝ)/20≤ν := by convert hν using 1 <;> norm_num
      have h := hFull j ν hz hν' w hw hOdd hSplit o X L hLen hBox E
        (fun m hm=>⟨(hT m hm).1.1,(hT m hm).1.2,(hT m hm).2⟩)
      have heq : (∑ m∈E,∑ n∈Q',α true m*α false n*K₁ (m*n)) =
          ∑ q∈S₁,∑ d∈D₁,w d*
            ((∑ m∈E,∑ n∈Q',if Int.ModEq ((q*d:ℕ):ℤ) ((m:ℤ)*n) (-2) then α true m*α false n else 0)-
            (∑ m∈E,∑ n∈Q',if (m*n).Coprime (q*d) then α true m*α false n else 0)/((q*d).totient:ℝ)) := by
        let H (d k : ℕ) : ℝ :=
          (if d ∣ k + 2 then 1 else 0) - (if k.Coprime d then (d.totient : ℝ)⁻¹ else 0)
        calc
          _ = ∑ q ∈ S₁, ∑ d ∈ D₁, w d * (∑ m ∈ E, ∑ n ∈ Q', α true m * α false n * H (q*d) (m*n)) :=
            strict_hb_kernel_sum_reorder S₁ D₁ E Q' w (α true) (α false) H
          _ = _ := sum_congr rfl fun q _ => sum_congr rfl fun d _ =>
            congrArg (fun z : ℝ => w d * z) (strict_hb_plain_discrepancy E Q' (α true) (α false) (q*d))
      change |∑ m∈E,∑ n∈Q',α true m*α false n*K₁ (m*n)|≤_
      rw [heq]
      rw [hMark] at h
      simpa only [N,D₁,l,α,M,Q'] using h)
    have hBound : |∑ n ∈ J, meshSum n * K₁ n| ≤ D*x/(log x)^3 := hApplied
    simpa only [hMeshSum] using hBound
  have hSum : (∑ n∈J,B n*K₀ n) = ∑ o:Fin 6,s o*(∑ n∈J,W o n*K₁ n) := by
    calc
      _ = ∑ n∈J,∑ o:Fin 6,s o*(W o n*K₁ n) := by
        refine sum_congr rfl fun n hn => ?_
        simp only [hSame n hn,B,W,F,A,s,Finset.mul_sum,mul_assoc,Finset.sum_mul]
      _ = _ := by
        rw [Finset.sum_comm]
        exact sum_congr rfl fun o _ => (Finset.mul_sum ..).symm
  change |∑ n∈J,B n*K₀ n|≤_
  rw [hSum]
  calc
    _ ≤ ∑ o:Fin 6,|s o*(∑ n∈J,W o n*K₁ n)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _o:Fin 6,(20:ℝ)*(D*x/(log x)^3) := by
      refine sum_le_sum fun o _ => ?_
      rw [abs_mul]
      have hsign : |s o|≤20 := by fin_cases o <;> norm_num [s]
      exact mul_le_mul hsign (by_order o) (abs_nonneg _) (by norm_num)
    _ = 6*20*D*x/(log x)^3 := by
      simp only [sum_const,Fintype.card_fin,Finset.card_univ,nsmul_eq_mul,Nat.cast_ofNat]
      ring

end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1
