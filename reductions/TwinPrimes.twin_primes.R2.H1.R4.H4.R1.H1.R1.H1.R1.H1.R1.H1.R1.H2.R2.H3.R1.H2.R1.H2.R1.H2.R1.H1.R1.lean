import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib
open Filter Finset Real
open ArithmeticFunction (vonMangoldt)
open scoped Classical Topology BigOperators FourierTransform ContDiff
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius


open Filter Finset Real ArithmeticFunction
open scoped BigOperators Classical Topology ArithmeticFunction.zeta ArithmeticFunction.Moebius

namespace H4TypeIII.StrictAboveRectangles
private theorem rectangle_partition (Q R T U : Finset ℕ) (α β : ℕ → ℝ)
    (f : ArithmeticFunction ℝ) (p : ℕ → Prop) [DecidablePred p] :
  let bilinearDiscrepancy (T U : Finset ℕ) (α β : ℕ→ℝ) (a:ℤ) (d:ℕ) :=
    (∑ m∈T,∑ n∈U,if Int.ModEq (d:ℤ) ((m:ℤ)*n) a then α m*β n else 0) -
      (∑ m∈T,∑ n∈U,if (m*n).Coprime d then α m*β n else 0)/(d.totient:ℝ)
  let matrix (Q D T U : Finset ℕ) (α β : ℕ→ℝ) (w : ArithmeticFunction ℝ) :=
    ∑ q∈Q,∑ d∈D,w d * bilinearDiscrepancy T U α β (-2) (q*d);
    matrix Q R T U α β f =
      matrix Q R T (U.filter p) α β f + matrix Q R T (U.filter fun n => ¬p n) α β f := by
  intro bilinearDiscrepancy matrix
  unfold matrix
  rw [←Finset.sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [←Finset.sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [←mul_add]
  apply congrArg (fun z : ℝ => f r*z)
  unfold bilinearDiscrepancy
  have hSum (g : ℕ → ℕ → ℝ) : (∑ m ∈ T,∑ n ∈ U,g m n) =
      (∑ m ∈ T,∑ n ∈ U.filter p,g m n) + (∑ m ∈ T,∑ n ∈ U.filter (fun n => ¬p n),g m n) := by
    rw [←Finset.sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    simp only [Finset.sum_filter,←Finset.sum_add_distrib]
    exact sum_congr rfl fun n _ => by by_cases h : p n <;> simp [h]
  rw [hSum (fun m n => if Int.ModEq (↑(q*r):ℤ) ((m:ℤ)*n) (-2) then α m*β n else 0),
    hSum (fun m n => if (m*n).Coprime (q*r) then α m*β n else 0)]
  ring

theorem above_exact_join_squarefree_nonsquarefree
    (free : (∀A≥(1:ℝ),∃C>0,∀ᶠ x:ℝ in atTop,∀u v:ℝ,x≤u→u≤v→v≤2*x→∀q r:ℕ,0<q → r.Coprime q→|∑p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A) →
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
  let U:=((Icc 1 ⌊2*x^ν⌋₊).filter (fun n:ℕ=>x^ν<(n:ℝ)∧(n:ℝ)≤2*x^ν∧n.Coprime P)).filter (fun n=>Squarefree n);
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let F:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  let Z:List (ArithmeticFunction ℝ):=F.zipWith (fun f J=>⟨fun n=>if n∈J∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) B;
  let A(c:Bool):ArithmeticFunction ℝ:=List.prod (α:=ArithmeticFunction ℝ) (((Z.zip L).filter (fun p=>p.2==c)).map Prod.fst);
  |∑ q∈S,∑ r∈D,w r*((∑ m∈T,∑ n∈U,if Int.ModEq (↑(q*r):ℤ) ((m:ℤ)*n) (-2) then A true m*A false n else 0)-
  (∑ m∈T,∑ n∈U,if (m*n).Coprime (q*r) then A true m*A false n else 0)/((q*r).totient:ℝ))|≤C*x/(log x)^N)
    (full : ∀ N:ℕ,∀ a b:ℝ,1/3≤a→a<b→b≤2/5→b-a≤1/100000000→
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
  let U:=((Icc 1 ⌊2*x^ν⌋₊).filter (fun n:ℕ=>x^ν<(n:ℝ)∧(n:ℝ)≤2*x^ν∧n.Coprime P)).filter (fun n=>¬Squarefree n);
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let F:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  let Z:List (ArithmeticFunction ℝ):=F.zipWith (fun f J=>⟨fun n=>if n∈J∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) B;
  let A(c:Bool):ArithmeticFunction ℝ:=List.prod (α:=ArithmeticFunction ℝ) (((Z.zip L).filter (fun p=>p.2==c)).map Prod.fst);
  |∑ q∈S,∑ r∈D,w r*((∑ m∈T,∑ n∈U,if Int.ModEq (↑(q*r):ℤ) ((m:ℤ)*n) (-2) then A true m*A false n else 0)-
  (∑ m∈T,∑ n∈U,if (m*n).Coprime (q*r) then A true m*A false n else 0)/((q*r).totient:ℝ))|≤C*x/(log x)^N)
    (siegel : (∀A≥(1:ℝ),∃C>0,∀ᶠ x:ℝ in atTop,∀u v:ℝ,x≤u→u≤v→v≤2*x→∀q r:ℕ,0<q → r.Coprime q→|∑p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A)) :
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
  (∑ m∈T,∑ n∈U,if (m*n).Coprime (q*r) then A true m*A false n else 0)/((q*r).totient:ℝ))|≤C*x/(log x)^N := by
  classical
  intro N a b ha hab hb narrow
  have free := free siegel
  obtain ⟨C,hC,hFree⟩ := free N a b ha hab hb narrow
  obtain ⟨D,hD,hFull⟩ := full N a b ha hab hb narrow
  refine ⟨C+D,add_pos hC hD,?_⟩
  filter_upwards [hFree,hFull] with x hFree hFull
  dsimp only at hFree hFull
  intro i ν hν htop z P S d R V w hw ho hsplit o boxes L hL hBox T hT U G F Z A
  let bilinearDiscrepancy (T U : Finset ℕ) (α β : ℕ→ℝ) (a:ℤ) (d:ℕ) :=
    (∑ m∈T,∑ n∈U,if Int.ModEq (d:ℤ) ((m:ℤ)*n) a then α m*β n else 0) -
      (∑ m∈T,∑ n∈U,if (m*n).Coprime d then α m*β n else 0)/(d.totient:ℝ)
  let matrix (Q D T U : Finset ℕ) (α β : ℕ→ℝ) (w : ArithmeticFunction ℝ) :=
    ∑ q∈Q,∑ d∈D,w d * bilinearDiscrepancy T U α β (-2) (q*d)
  let α (m : ℕ) : ℝ := A true m
  let β (n : ℕ) : ℝ := A false n
  have hsf : |matrix S R T (U.filter Squarefree) α β w| ≤ C*x/(log x)^N := by
    exact hFree i ν hν htop w hw ho hsplit o boxes L hL hBox T hT
  have hnsf : |matrix S R T (U.filter fun n => ¬Squarefree n) α β w| ≤ D*x/(log x)^N := by
    exact hFull i ν hν htop w hw ho hsplit o boxes L hL hBox T hT
  change |matrix S R T U α β w| ≤ _
  have hpart : matrix S R T U α β w =
      matrix S R T (U.filter Squarefree) α β w +
        matrix S R T (U.filter fun n => ¬ Squarefree n) α β w :=
    rectangle_partition S R T U α β w Squarefree
  rw [hpart]
  exact (abs_add_le _ _).trans ((add_le_add hsf hnsf).trans_eq (by ring))
end H4TypeIII.StrictAboveRectangles

open scoped Classical
open InversePhase renaming rowCost → ρ, taylorCost → σ
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
 (∀e>(0:ℝ),∃N,∀b,Nat.find (σ e b)≤N)→
  (∀A≥(1:ℝ),∃C>0,∀ᶠ x:ℝ in atTop,∀u v:ℝ,x≤u→u≤v→v≤2*x→∀q r:ℕ,0<q → r.Coprime q→|∑p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A) →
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
   let U:=((Icc 1 ⌊2*x^ν⌋₊).filter (fun n:ℕ=>x^ν<(n:ℝ)∧(n:ℝ)≤2*x^ν∧n.Coprime P)).filter (fun n=>Squarefree n);
   let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
   let F:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
   let Z:List (ArithmeticFunction ℝ):=F.zipWith (fun f J=>⟨fun n=>if n∈J∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) B;
   let A(c:Bool):ArithmeticFunction ℝ:=List.prod (α:=ArithmeticFunction ℝ) (((Z.zip L).filter (fun p=>p.2==c)).map Prod.fst);
   |∑ q∈S,∑ r∈D,w r*((∑ m∈T,∑ n∈U,if Int.ModEq (↑(q*r):ℤ) ((m:ℤ)*n) (-2) then A true m*A false n else 0)-
   (∑ m∈T,∑ n∈U,if (m*n).Coprime (q*r) then A true m*A false n else 0)/((q*r).totient:ℝ))|≤C*x/(log x)^N

def H2 : Prop :=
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
   let U:=((Icc 1 ⌊2*x^ν⌋₊).filter (fun n:ℕ=>x^ν<(n:ℝ)∧(n:ℝ)≤2*x^ν∧n.Coprime P)).filter (fun n=>¬Squarefree n);
   let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
   let F:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
   let Z:List (ArithmeticFunction ℝ):=F.zipWith (fun f J=>⟨fun n=>if n∈J∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) B;
   let A(c:Bool):ArithmeticFunction ℝ:=List.prod (α:=ArithmeticFunction ℝ) (((Z.zip L).filter (fun p=>p.2==c)).map Prod.fst);
   |∑ q∈S,∑ r∈D,w r*((∑ m∈T,∑ n∈U,if Int.ModEq (↑(q*r):ℤ) ((m:ℤ)*n) (-2) then A true m*A false n else 0)-
   (∑ m∈T,∑ n∈U,if (m*n).Coprime (q*r) then A true m*A false n else 0)/((q*r).totient:ℝ))|≤C*x/(log x)^N

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro hsf hnsf hTaylor sw
  exact H4TypeIII.StrictAboveRectangles.above_exact_join_squarefree_nonsquarefree (hsf hTaylor) hnsf sw
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
