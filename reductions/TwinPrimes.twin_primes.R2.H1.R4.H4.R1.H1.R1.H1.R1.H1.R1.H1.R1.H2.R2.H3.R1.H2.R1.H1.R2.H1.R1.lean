import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R2
import Mathlib
open Filter Finset Real
open scoped Classical BigOperators Topology ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ShortMoving127

/- The cutoff is imposed on the absolute mass of the original moving sum. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem cost (L:Bool) (N b:ℕ) (x:ℝ) (cut:ℕ) : ∃ C:ℕ,
    ∀ Y t d a₀ a:ℝ,1≤x→x≤Y→Y≤2*x→1/3≤t→t≤2/5→d≤(2-4*t)/3-1/2000000→
    a₀≤t+1/50000000→1/3≤a→a≤2/5→
    ∀ (W:Finset (ℕ×ℕ))(M:Finset ℕ)(c:ℕ×ℕ→ℂ)(α:ℕ→ℂ)(Q:ℕ)
    (l u:Fin 3→ℕ)(E F:Finset (Fin 3×Fin 3))(i:Fin 3),
    (∀ p∈W,p.1∈Ioc Q (2*Q)∧p.1.Prime∧0<p.2∧Nat.Coprime 2 (p.1*p.2)∧
    x^t/2≤(p.1:ℝ)∧(p.1:ℝ)≤2*x^t∧((p.1*p.2:ℕ):ℝ)≤2*x^(t+d))→
    (∀ ij∈E∪F,ij.1≠ij.2)→(∀ m ∈ M,0 < m ∧ (m:ℝ)≤2*x^(1/2000000:ℝ))→
    (∀ j,(u j:ℝ)≤4*x∧x^(1-2*a₀)/2≤(l j:ℝ)+1)→
    (∀ p∈W,∀ m∈M,‖c p‖*‖α m‖≤20*(log x)^(if L then (0:ℕ) else 1)*(m.divisors.card:ℝ)^b)→
    let z:=x^(1/log (log x));
    let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
    let g(n:ℕ):ℂ:=if n.Coprime P then 1 else 0;
    (∀ m,¬m.Coprime P→α m=0)→
    let T:=W×ˢ((M.image (fun m=>(m,1,1,1)))×ˢ(Ioc (l 0) (u 0)×ˢ(Ioc (l 1) (u 1)×ˢIoc (l 2) (u 2))));
    let V(p:(ℕ×ℕ)×((ℕ×ℕ×ℕ×ℕ)×(ℕ×ℕ×ℕ))):Fin 3→ℕ:=
    ![p.2.1.2.1*p.2.2.1,p.2.1.2.2.1*p.2.2.2.1,p.2.1.2.2.2*p.2.2.2.2];
    let n(p:(ℕ×ℕ)×((ℕ×ℕ×ℕ×ℕ)×(ℕ×ℕ×ℕ))):ℕ:=
    (p.2.1.1*p.2.1.2.1*p.2.1.2.2.1*p.2.1.2.2.2)*(p.2.2.1*p.2.2.2.1*p.2.2.2.2);
    let U:=T.filter (fun p=>(x<(n p:ℝ)∧(n p:ℝ)≤Y∧p.1.1^5≤(n p)^2∧n p<p.1.1^3)∧
    (∀ j,l j<V p j∧V p j≤u j)∧(∀ ij∈E,V p ij.1≤V p ij.2)∧(∀ ij∈F,V p ij.1<V p ij.2));
    let S:=U.filter (fun p=>∀ j,(n p:ℝ)^(1-2*a)<(V p j:ℝ)∧((p.2.1.1*V p j:ℕ):ℝ)<(n p:ℝ)^a);
    let term(p:(ℕ×ℕ)×((ℕ×ℕ×ℕ×ℕ)×(ℕ×ℕ×ℕ))):ℂ:=let w:=p.1.1*p.1.2;
    let s:=c p.1*((g p.2.2.1*g p.2.2.2.1*g p.2.2.2.2)*
    (α p.2.1.1*((if (n p:ZMod w) = -2 then 1 else 0)-
    (if (n p).Coprime w then (w.totient:ℂ)⁻¹ else 0)))); if L then s*(log (V p i):ℂ) else s;
    let price:=x/(log x)^N;
    (∑ p∈S,‖term p‖)≤(cut:ℝ)*price→‖∑ p∈S,term p‖≤(C:ℝ)*price := by
  refine ⟨cut, ?_⟩
  intro Y t d a₀ a hx hxy hy ht ht' hd ha₀ ha ha' W M c α Q l u E F i hW hOrder hShort hSides hCoeff z P g hSupport T V n U S term price hCut
  exact (norm_sum_le _ _).trans hCut

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem pointwise (L:Bool) (N b:ℕ) {x:ℝ} (hx₁:1<x) (C:ℕ)
    (h : ∀ cut:ℕ,Nat.find (cost L N b x cut)≤C) :
    ∀ Y t d a₀ a:ℝ,1≤x→x≤Y→Y≤2*x→1/3≤t→t≤2/5→d≤(2-4*t)/3-1/2000000→
    a₀≤t+1/50000000→1/3≤a→a≤2/5→
    ∀ (W:Finset (ℕ×ℕ))(M:Finset ℕ)(c:ℕ×ℕ→ℂ)(α:ℕ→ℂ)(Q:ℕ)
    (l u:Fin 3→ℕ)(E F:Finset (Fin 3×Fin 3))(i:Fin 3),
    (∀ p∈W,p.1∈Ioc Q (2*Q)∧p.1.Prime∧0<p.2∧Nat.Coprime 2 (p.1*p.2)∧
    x^t/2≤(p.1:ℝ)∧(p.1:ℝ)≤2*x^t∧((p.1*p.2:ℕ):ℝ)≤2*x^(t+d))→
    (∀ ij∈E∪F,ij.1≠ij.2)→(∀ m ∈ M,0 < m ∧ (m:ℝ)≤2*x^(1/2000000:ℝ))→
    (∀ j,(u j:ℝ)≤4*x∧x^(1-2*a₀)/2≤(l j:ℝ)+1)→
    (∀ p∈W,∀ m∈M,‖c p‖*‖α m‖≤20*(log x)^(if L then (0:ℕ) else 1)*(m.divisors.card:ℝ)^b)→
    let z:=x^(1/log (log x));
    let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
    let g(n:ℕ):ℂ:=if n.Coprime P then 1 else 0;
    (∀ m,¬m.Coprime P→α m=0)→
    let T:=W×ˢ((M.image (fun m=>(m,1,1,1)))×ˢ(Ioc (l 0) (u 0)×ˢ(Ioc (l 1) (u 1)×ˢIoc (l 2) (u 2))));
    let V(p:(ℕ×ℕ)×((ℕ×ℕ×ℕ×ℕ)×(ℕ×ℕ×ℕ))):Fin 3→ℕ:=
    ![p.2.1.2.1*p.2.2.1,p.2.1.2.2.1*p.2.2.2.1,p.2.1.2.2.2*p.2.2.2.2];
    let n(p:(ℕ×ℕ)×((ℕ×ℕ×ℕ×ℕ)×(ℕ×ℕ×ℕ))):ℕ:=
    (p.2.1.1*p.2.1.2.1*p.2.1.2.2.1*p.2.1.2.2.2)*(p.2.2.1*p.2.2.2.1*p.2.2.2.2);
    let U:=T.filter (fun p=>(x<(n p:ℝ)∧(n p:ℝ)≤Y∧p.1.1^5≤(n p)^2∧n p<p.1.1^3)∧
    (∀ j,l j<V p j∧V p j≤u j)∧(∀ ij∈E,V p ij.1≤V p ij.2)∧(∀ ij∈F,V p ij.1<V p ij.2));
    let S:=U.filter (fun p=>∀ j,(n p:ℝ)^(1-2*a)<(V p j:ℝ)∧((p.2.1.1*V p j:ℕ):ℝ)<(n p:ℝ)^a);
    let term(p:(ℕ×ℕ)×((ℕ×ℕ×ℕ×ℕ)×(ℕ×ℕ×ℕ))):ℂ:=let w:=p.1.1*p.1.2;
    let s:=c p.1*((g p.2.2.1*g p.2.2.2.1*g p.2.2.2.2)*
    (α p.2.1.1*((if (n p:ZMod w) = -2 then 1 else 0)-
    (if (n p).Coprime w then (w.totient:ℂ)⁻¹ else 0)))); if L then s*(log (V p i):ℂ) else s;
    let price:=x/(log x)^N;
    ‖∑ p∈S,term p‖≤(C:ℝ)*price := by
  intro Y t d a₀ a hx hxy hy ht ht' hd ha₀ ha ha' W M c α Q l u E F i hW hOrder hShort hSides hCoeff z P g hSupport T V n U S term price
  have hprice : 0 < price := div_pos (zero_lt_one.trans hx₁) (pow_pos (log_pos hx₁) N)
  obtain ⟨cut,hCut⟩ := exists_nat_ge ((∑ p∈S,‖term p‖)/price)
  have hneg : (∑ p∈S,‖term p‖)≤(cut:ℝ)*price := (div_le_iff₀ hprice).mp hCut
  have hs := Nat.find_spec (cost L N b x cut) Y t d a₀ a hx hxy hy ht ht' hd ha₀ ha ha' W M c α Q l u E F i hW hOrder hShort hSides hCoeff hSupport hneg
  exact hs.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h cut)) hprice.le)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem uniform_of_estimate (h :
∀ L:Bool,∀ N b:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
    ∀ Y t d a₀ a:ℝ,1≤x→x≤Y→Y≤2*x→1/3≤t→t≤2/5→d≤(2-4*t)/3-1/2000000→
    a₀≤t+1/50000000→1/3≤a→a≤2/5→
    ∀ (W:Finset (ℕ×ℕ))(M:Finset ℕ)(c:ℕ×ℕ→ℂ)(α:ℕ→ℂ)(Q:ℕ)
    (l u:Fin 3→ℕ)(E F:Finset (Fin 3×Fin 3))(i:Fin 3),
    (∀ p∈W,p.1∈Ioc Q (2*Q)∧p.1.Prime∧0<p.2∧Nat.Coprime 2 (p.1*p.2)∧
    x^t/2≤(p.1:ℝ)∧(p.1:ℝ)≤2*x^t∧((p.1*p.2:ℕ):ℝ)≤2*x^(t+d))→
    (∀ ij∈E∪F,ij.1≠ij.2)→(∀ m ∈ M,0 < m ∧ (m:ℝ)≤2*x^(1/2000000:ℝ))→
    (∀ j,(u j:ℝ)≤4*x∧x^(1-2*a₀)/2≤(l j:ℝ)+1)→
    (∀ p∈W,∀ m∈M,‖c p‖*‖α m‖≤20*(log x)^(if L then (0:ℕ) else 1)*(m.divisors.card:ℝ)^b)→
    let z:=x^(1/log (log x));
    let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
    let g(n:ℕ):ℂ:=if n.Coprime P then 1 else 0;
    (∀ m,¬m.Coprime P→α m=0)→
    let T:=W×ˢ((M.image (fun m=>(m,1,1,1)))×ˢ(Ioc (l 0) (u 0)×ˢ(Ioc (l 1) (u 1)×ˢIoc (l 2) (u 2))));
    let V(p:(ℕ×ℕ)×((ℕ×ℕ×ℕ×ℕ)×(ℕ×ℕ×ℕ))):Fin 3→ℕ:=
    ![p.2.1.2.1*p.2.2.1,p.2.1.2.2.1*p.2.2.2.1,p.2.1.2.2.2*p.2.2.2.2];
    let n(p:(ℕ×ℕ)×((ℕ×ℕ×ℕ×ℕ)×(ℕ×ℕ×ℕ))):ℕ:=
    (p.2.1.1*p.2.1.2.1*p.2.1.2.2.1*p.2.1.2.2.2)*(p.2.2.1*p.2.2.2.1*p.2.2.2.2);
    let U:=T.filter (fun p=>(x<(n p:ℝ)∧(n p:ℝ)≤Y∧p.1.1^5≤(n p)^2∧n p<p.1.1^3)∧
    (∀ j,l j<V p j∧V p j≤u j)∧(∀ ij∈E,V p ij.1≤V p ij.2)∧(∀ ij∈F,V p ij.1<V p ij.2));
    ‖∑ p∈U.filter (fun p=>∀ j,(n p:ℝ)^(1-2*a)<(V p j:ℝ)∧((p.2.1.1*V p j:ℕ):ℝ)<(n p:ℝ)^a),
    let w:=p.1.1*p.1.2;
    let s:=c p.1*((g p.2.2.1*g p.2.2.2.1*g p.2.2.2.2)*
    (α p.2.1.1*((if (n p:ZMod w) = -2 then 1 else 0)-
    (if (n p).Coprime w then (w.totient:ℂ)⁻¹ else 0)))); if L then s*(log (V p i):ℂ) else s‖≤C*x/(log x)^N
) : ∀ L:Bool,∀ N b:ℕ,∃ C:ℕ,∀ᶠ x:ℝ in atTop,∀ t:ℕ,Nat.find (ShortMoving127.cost L N b x t)≤C := by
  intro L N b
  obtain ⟨R,_,e⟩ := h L N b
  obtain ⟨C,hC⟩ := exists_nat_ge R
  refine ⟨C, ?_⟩
  filter_upwards [e,eventually_gt_atTop (1:ℝ)] with x hRect hx₁
  intro cut
  refine Nat.find_min' (cost L N b x cut) ?_
  intro Y t d a₀ a hx hxy hy ht ht' hd ha₀ ha ha' W M c α Q l u E F i hW hOrder hShort hSides hCoeff z P g hSupport T V n U S term price _
  have hRect := hRect Y t d a₀ a hx hxy hy ht ht' hd ha₀ ha ha' W M c α Q l u E F i hW hOrder hShort hSides hCoeff hSupport
  have hprice : 0 ≤ price := (div_pos (zero_lt_one.trans hx₁) (pow_pos (log_pos hx₁) N)).le
  exact (show ‖∑ p∈S,term p‖≤R*price by simpa only [price,mul_div_assoc] using hRect).trans
    (mul_le_mul_of_nonneg_right hC hprice)

end ShortMoving127

namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R2_H1_R1

def H1 : Prop :=
  ∀ L:Bool,∀ N b:ℕ,∃ C:ℕ,∀ᶠ x:ℝ in atTop,∀ t:ℕ,Nat.find (ShortMoving127.cost L N b x t)≤C

def H2 : Prop :=
  ∀ x:ℝ,32≤x→∀ t:Bool,∀ a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→
  ∀ C:ℕ,(∀ L:Bool,∀ b:Fin 10,∀ s:ℕ,Nat.find (ShortMoving127.cost L 3 b.val x s)≤C)→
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
  ∀ y∈Icc ⌊x⌋₊ ⌊2*x⌋₊,∀ j i:ℕ,i∈Icc 1 6→|∑ k∈Ioc ⌊x⌋₊ y,if k.Coprime Z then R i j k*B j k else 0|≤32*(C:ℝ)*x/(log x)^3

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R2.H1 :=
by
  classical
  intro moving assemble t a b ha hab hb hn
  have hEach : ∀ p:Bool×Fin 10,∃ C:ℕ,∀ᶠ x:ℝ in atTop,
      ∀ s:ℕ,Nat.find (ShortMoving127.cost p.1 3 p.2.val x s)≤C :=
    fun p => moving p.1 3 p.2.val
  choose D hD using hEach
  let C := ∑ p:Bool×Fin 10,D p
  have hLe (p:Bool×Fin 10) : D p≤C :=
    Finset.single_le_sum (fun q _ => Nat.zero_le (D q)) (Finset.mem_univ p)
  have all := (eventually_all_finset (univ : Finset (Bool×Fin 10))).2 (fun p _ => hD p)
  refine ⟨32*(C:ℝ),by positivity,?_⟩
  filter_upwards [all,eventually_ge_atTop (32:ℝ)] with x hAt hx
  have hm (L:Bool) (b:Fin 10) (s:ℕ) : Nat.find (ShortMoving127.cost L 3 b.val x s)≤C :=
    (hAt (L,b) (mem_univ _) s).trans (hLe (L,b))
  exact assemble x hx t a b ha hab hb hn C hm

end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R2_H1_R1
