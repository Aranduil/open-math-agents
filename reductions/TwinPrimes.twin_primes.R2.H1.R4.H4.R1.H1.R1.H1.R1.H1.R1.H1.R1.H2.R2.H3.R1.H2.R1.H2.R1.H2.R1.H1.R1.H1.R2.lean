import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
open Filter Finset Real
open ArithmeticFunction (vonMangoldt)
open scoped Classical Topology BigOperators FourierTransform ArithmeticFunction.Moebius ArithmeticFunction.zeta

private theorem type3_dyad_product_inj {x t r : ℝ} {S E : Finset ℕ}
    (hx : 1<x) (h₂ : 2<x^(1/9:ℝ)) (ht : 1/3≤t)
    (hr : r≤(2-4*t)/3-1/2000000)
    (hS : ∀ q∈S,q.Prime∧(q:ℝ)∈Set.Icc (x^t) (2*x^t))
    (hE : ∀ d∈E,d.Coprime 2∧(d:ℝ)∈Set.Icc (x^r) (2*x^r)) :
    Set.InjOn (fun e : ℕ×ℕ=>e.1*e.2) (↑(S×ˢE) : Set (ℕ×ℕ)) := by
  have hx₀ := zero_lt_one.trans hx
  have hGap : (1:ℝ)/9+r≤t := by linarith only [ht,hr]
  rintro ⟨p,u⟩ hp ⟨q,v⟩ hq he
  obtain ⟨hp,hu⟩ := Finset.mem_product.mp hp
  obtain ⟨hq,hv⟩ := Finset.mem_product.mp hq
  have hp' := (hS p hp).1
  change p*u=q*v at he
  have hv₀ : 0<v := Nat.cast_pos.mp ((rpow_pos_of_pos hx₀ _).trans_le (hE v hv).2.1)
  have hvp : v<p := by
    apply (Nat.cast_lt (α := ℝ)).mp
    refine (hE v hv).2.2.trans_lt ((mul_lt_mul_of_pos_right h₂ (rpow_pos_of_pos hx₀ r)).trans_le ?_)
    rw [← rpow_add hx₀]
    exact (rpow_le_rpow_of_exponent_le hx.le hGap).trans (hS p hp).2.1
  have hdiv : p∣q*v := he ▸ dvd_mul_right p u
  have hpq : p=q := by
    rcases hp'.dvd_mul.mp hdiv with h | h
    · exact ((Nat.dvd_prime (hS q hq).1).mp h).resolve_left hp'.ne_one
    exact (hvp.not_ge (Nat.le_of_dvd hv₀ h)).elim
  subst q
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hp'.pos he)

private theorem type3_dyad_fibre_value (S E : Finset ℕ) (w : ℕ→ℝ)
    (hinj : Set.InjOn (fun e : ℕ×ℕ=>e.1*e.2) (↑(S×ˢE) : Set (ℕ×ℕ)))
    {q d : ℕ} (hq : q∈S) (hd : d∈E) :
    (∑ e∈(S×ˢE).filter (fun e=>e.1*e.2=q*d),w e.2)=w d := by
  have h : (q,d)∈S×ˢE := mem_product.mpr ⟨hq,hd⟩
  have h₁ : (S×ˢE).filter (fun e=>e.1*e.2=q*d)={(q,d)} := by
    ext e
    rw [mem_filter,mem_singleton]
    exact ⟨fun he=>hinj he.1 h he.2,fun he=>he.symm ▸ ⟨h,rfl⟩⟩
  rw [h₁,sum_singleton]

theorem short_rectangle_from_modes :
  (
 ∃ C>0,∀ᶠ x:ℝ in atTop,∀ ν v W:ℝ,
  ν≤1→v≤1→2*v+ν≤1-1/2000000→0≤W→
  ∀ (P Q:Finset ℕ)(β c:ℕ→ℝ),
  (∀ n∈P,0 < n ∧ (n:ℝ)≤2*x^ν∧|β n|≤W)→
  (∀ d∈Q,0 < d ∧ (d:ℝ)≤4*x^v∧d.Coprime 2∧|c d|≤1)→
  let M:=x^(1-ν);
  let B:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let F:=((𝓕 (fun s:ℝ=>(B s:ℂ))) (0:ℝ)).re;
  let D:Finset ℕ:=Q.filter (fun d:ℕ=>Int.gcd (-2) (d:ℤ)=1);
  let R(m:ℕ):=∑ d∈D,if m.Coprime d then c d*∑ n∈P,
    if Int.ModEq (↑d:ℤ) ((m:ℤ)*n) (-2) then β n else 0 else 0;
  (∑ m∈Icc 0 ⌈3*M⌉₊,B ((m:ℝ)/M)*R m^2) - M*F*
  (∑ d∈D,∑ e∈D,(c d*c e/(d.lcm e:ℝ))*∑ n∈P,∑ k∈P,
    if n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k then β n*β k else 0)≤C*W^2/x^2
 ) →
  (
 (∀A≥(1:ℝ),∃C>0,∀ᶠ x:ℝ in atTop,∀u v:ℝ,x≤u→u≤v→v≤2*x→∀q r:ℕ,0<q → r.Coprime q→|∑p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A) →
   ∀ k A:ℕ,∀ η δ:ℝ,0<η→0<δ→∃ C>0,∀ᶠ x:ℝ in atTop,
  ∀ (v s:ℝ)(R Q y:ℕ)(o:Fin 6)(boxes:List (Finset ℕ))(lab:List Bool)(b:Bool)
    (U V:Finset ℕ)(M:ℝ)(f:ℕ→ℝ),
  η≤v→v≤1→s+δ≤v→1≤R→1≤Q→(R:ℝ)≤x^s→(Q:ℝ)≤2*x→
  U⊆Icc 1 Q→V⊆Icc R (2*R)→(∀ i∈U,|f i|≤1)→(∀ B∈boxes,∃ l h:ℕ,B=Ioc l h)→
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
 let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤y then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let Fs:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  let W:List (ArithmeticFunction ℝ):=Fs.zipWith (fun f B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) boxes;
  let F:=((W.zip lab).filter (fun p=>p.2==b)).map Prod.fst;
  F.length=k→
  let w:ℝ:=((1+log (2*x))*(log x)^2)^12;
  let b₀:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let m:=((𝓕 (fun u:ℝ=>(b₀ u:ℂ))) (0:ℝ)).re;
  let z₀(d e n k:ℕ):ℝ:=if n.Coprime d∧k.Coprime e then
    (M*m/(d.lcm e:ℝ))*((if Nat.ModEq (d.gcd e) n k then 1 else 0)-1/((d.gcd e).totient:ℝ))
    else 0;
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧Squarefree n∧n.Coprime P);
  (∑ q∈V,∑ i∈U,∑ j∈U,f i*f j*∑ n∈J,∑ k∈J,F.prod n*F.prod k*z₀ (q*i) (q*j) n k)≤C*w^2*(|M*m|/(R:ℝ))*(x^v)^2/(log x)^A
 ) →
  (
 ∀ A:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,∀ ν v W Z:ℝ,
  0≤ν→ν≤1/8→v≤5/9→0≤W→0≤Z→
  ∀ (T P D:Finset ℕ)(α β c:ℕ→ℝ),
  let M:=x^(1-ν)
  (∀ m∈T,(m:ℝ)∈Set.Icc M (2*M)∧|α m|≤W)→
  (∀ n∈P,0<n∧(n:ℝ)≤2*x^ν∧|β n|≤W)→
  (∀ d∈D,x^v≤(d:ℝ)∧(d:ℝ)≤4*x^v∧d.Coprime 2∧|c d|≤1)→
  let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
  let μ₀:=((𝓕 (fun u:ℝ=>(b u:ℂ))) (0:ℝ)).re
  let L(d e n k:ℕ):ℝ:=if n.Coprime d∧k.Coprime e then
    (M*μ₀/(d.lcm e:ℝ))*((if Nat.ModEq (d.gcd e) n k then 1 else 0)-1/((d.gcd e).totient:ℝ)) else 0
  let R(m:ℕ):=∑ d∈D,if m.Coprime d then c d*∑ n∈P,if Int.ModEq (d:ℤ) ((m:ℤ)*n) (-2) then β n else 0 else 0
  let S:=M*μ₀*(∑ d∈D,∑ e∈D,(c d*c e/(d.lcm e:ℝ))*∑ n∈P,∑ k∈P,
    if n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k then β n*β k else 0)
  (∑ d∈D,∑ e∈D,c d*c e*∑ n∈P,∑ k∈P,β n*β k*L d e n k)≤Z*W^2*x^(1+ν)/(log x)^(2*A)→
  (∑ m∈Icc 0 ⌈3*M⌉₊,b ((m:ℝ)/M)*R m^2)-S≤Z*W^2*x^(1+ν)/(log x)^(2*A)→
  |∑ d∈D,c d*((∑ m∈T,∑ n∈P,if Int.ModEq (d:ℤ) ((m:ℤ)*n) (-2) then α m*β n else 0)-
    (∑ m∈T,∑ n∈P,if (m*n).Coprime d then α m*β n else 0)/(d.totient:ℝ))|
  ≤C*(1+Z)*W^2*x/(log x)^A
 ) →
  ((
 ∀ a b:ℝ,1/3≤a→a<b→b≤2/5→b-a≤1/100000000→
  ∀ x : ℝ, 1 < x → ∀ i k : ℕ, ∀ ν : ℝ,19*(1/2000000)/20≤ν→
  ν≤(3*min (2/5) (max (1/3) (log ((2^i:ℕ):ℝ)/log x))-1)/2+1/20000000→
  let S:=((Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)).filter (fun q=>Nat.log 2 (q-1)=i);
  let d:ℝ:=(2-4*a)/3-1/1000000;
  let E:=((Icc 1 ⌊x^d⌋₊).filter (fun r=>r.Coprime 2)).filter (fun r=>Nat.log 2 r=k);
  S.Nonempty→ E.Nonempty→
  let t:=min (2/5) (max (1/3) (log ((2^i:ℕ):ℝ)/log x));
  let r:=log ((2^k:ℕ):ℝ)/log x;
  1/3≤t∧t≤2/5∧0≤r∧r≤(2-4*t)/3-1/2000000∧
  (∀ q∈S,q.Prime∧(q:ℝ)∈Set.Icc (x^t) (2*x^t))∧
  (∀ d∈E,d.Coprime 2∧(d:ℝ)∈Set.Icc (x^r) (2*x^r))
 ) ∧ (
 ∀ x:ℝ,2≤x→1<log x→∀ (y:ℕ)(o:Fin 6)(B:List (Finset ℕ))(L:List Bool)(b:Bool)(n:ℕ),
  let z:=x^(1/log (log x))
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id
  0<n→(n:ℝ)≤2*x→n.Coprime P→
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤y then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩
  let V:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log]
  let F:=V.zipWith (fun f E=>⟨fun n=>if n∈E∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) B
  |List.prod (α:=ArithmeticFunction ℝ) (((F.zip L).filter (fun p=>p.2==b)).map Prod.fst) n|
  ≤((1+log (2*x))*(log x)^2)^12
 )) →
  (
 (∀A≥(1:ℝ),∃C>0,∀ᶠ x:ℝ in atTop,∀u v:ℝ,x≤u→u≤v→v≤2*x→∀q r:ℕ,0<q → r.Coprime q→|∑p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A)→
  ∀ N:ℕ,∀ a b:ℝ,1/3≤a→a<b→b≤2/5→b-a≤1/100000000→
  ∃ C>0,∀ᶠ x:ℝ in atTop,∀ i k:ℕ,∀ ν:ℝ,19*(1/2000000)/20≤ν→
  let t:=min (2/5) (max (1/3) (log ((2^i:ℕ):ℝ)/log x));
  ν≤(3*t-1)/2+1/20000000→
  2*(t+log ((2^k:ℕ):ℝ)/log x)+ν≤1-1/2000000→
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let S:=((Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)).filter (fun q=>Nat.log 2 (q-1)=i);
  let d:ℝ:=(2-4*a)/3-1/1000000;
  let D:=((Icc 1 ⌊x^d⌋₊).filter (fun r=>r.Coprime 2)).filter (fun r=>Nat.log 2 r=k);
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
 ) := by
  classical
  intro short zero rectangle hHelpers siegel N a b ha hab hb narrow
  obtain ⟨bands,coef⟩ := hHelpers
  let A := N+72
  let η : ℝ := 19*(1/2000000)/20
  have hη : 0<η := by norm_num [η]
  let B : ContDiffBump (3/2:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  let F := ((𝓕 (fun u:ℝ=>(B u:ℂ))) (0:ℝ)).re
  obtain ⟨C,hC,hRect⟩ := rectangle A
  obtain ⟨Kshort,hKshort,hShort⟩ := short
  have hLogPow := (isLittleO_log_rpow_rpow_atTop ((2*A:ℕ):ℝ) (by norm_num : (0:ℝ)<1)).bound
    (by norm_num : (0:ℝ)<1)
  choose K hK hZero using fun k : ℕ => zero siegel k (2*A) η η hη hη
  let K₀ := ∑ k∈range 13,K k
  have hKK (k : ℕ) (hk : k∈range 13) : K k≤K₀ := single_le_sum (fun j _=>(hK j).le) hk
  have hK₀ : 0<K₀ := (hK 0).trans_le (hKK 0 (by decide))
  let Z₀ := 1+Kshort+K₀*|F|
  have hZ₀ : 1≤Z₀ := by dsimp [Z₀]; linarith only [hKshort,mul_nonneg hK₀.le (abs_nonneg F)]
  refine ⟨C*(1+Z₀)*(3:ℝ)^24,by positivity,?_⟩
  filter_upwards [hShort,hLogPow,
    (eventually_all_finset (range 13)).2 (fun k _=>hZero k),hRect,
    eventually_ge_atTop (2:ℝ),tendsto_log_atTop.eventually_gt_atTop 1,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/9)).eventually_ge_atTop 3,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<4/9)).eventually_ge_atTop 2]
    with x hxShort hxPow hxZero hxRect hx hLog hxLarge hxMargin
  intro i j ν hν t hν' hSep z P S d E V w hw hOdd hSplit o boxes lab hL hBox T hT U G Gs rows α
  have hx₁ : 1<x := by linarith
  have hx₀ := zero_lt_one.trans hx₁
  have hLog₀ := log_pos hx₁
  have hwide : ν≤1/8 := by
    have ht : t≤2/5 := min_le_left _ _
    linarith only [ht,hν']
  rcases S.eq_empty_or_nonempty with he | hS₀
  · simp only [he,sum_empty,abs_zero]; positivity
  rcases E.eq_empty_or_nonempty with he | hE₀
  · simp only [he,sum_empty,sum_const_zero,abs_zero]; positivity
  let r := log ((2^j:ℕ):ℝ)/log x
  let v := t+r
  let M := x^(1-ν)
  let W := ((1+log (2*x))*(log x)^2)^12
  let Q := (S×ˢE).image (fun qd=>qd.1*qd.2)
  let c (j : ℕ) := ∑ e∈(S×ˢE).filter (fun e=>e.1*e.2=j),w e.2
  have hM : 0<M := rpow_pos_of_pos hx₀ _
  have hW : 0≤W := by unfold W; positivity
  have hv : v≤5/9 := by
    obtain ⟨ht,ht',hr,hr',_,_⟩ := bands a b ha hab hb narrow x hx₁ i j ν hν hν' hS₀ hE₀
    unfold v; linarith only [ht,hr']
  obtain ⟨ht,ht',hr,hr',hS,hE⟩ := bands a b ha hab hb narrow x hx₁ i j ν hν hν' hS₀ hE₀
  have hν₀ : 0≤ν := (hη.trans_le hν).le
  have hInj : Set.InjOn (fun e : ℕ×ℕ=>e.1*e.2) (↑(S×ˢE) : Set (ℕ×ℕ)) :=
    type3_dyad_product_inj hx₁ ((by norm_num : (2:ℝ)<3).trans_le hxLarge) ht hr' hS hE
  have hc (q : ℕ) (hq : q∈S) (e : ℕ) (he : e∈E) : c (q*e)=w e := type3_dyad_fibre_value S E w hInj hq he
  have hqOdd (q : ℕ) (hq : q∈S) : q.Coprime 2 := by
    refine (Nat.coprime_primes (hS q hq).1 Nat.prime_two).mpr ?_
    intro he
    have hh := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
    have hh₁ := hh.2.2.2.1
    have hh₂ := hh.2.2.2.2.1
    norm_num [he] at hh₁ hh₂
    have hx' : x≤4 := by linarith only [hh₁]
    have hPow : x^2≤(4:ℝ)^2 := pow_le_pow_left₀ hx₀.le hx' 2
    norm_num at hPow
    linarith only [hPow,hh₂]
  have hQ (m : ℕ) (hm : m∈Q) : x^v≤(m:ℝ)∧(m:ℝ)≤4*x^v∧m.Coprime 2∧|c m|≤1 := by
    obtain ⟨⟨q,e⟩,hMem,rfl⟩ := mem_image.mp hm
    obtain ⟨hq,he⟩ := mem_product.mp hMem
    obtain ⟨hL,hU⟩ := (hS q hq).2
    obtain ⟨hL',hU'⟩ := (hE e he).2
    rw [hc q hq e he,Nat.cast_mul,show v=t+r from rfl,rpow_add hx₀]
    refine ⟨mul_le_mul hL hL' (by positivity) (by positivity),?_,(hqOdd q hq).mul_left (hE e he).1,hw.1 e⟩
    exact (mul_le_mul hU hU' (by positivity) (by positivity)).trans_eq (by ring)
  have hUdata (n : ℕ) (hn : n∈U) : 0<n∧(n:ℝ)≤2*x^ν∧|α false n|≤W := by
    obtain ⟨hMem,_⟩ := Finset.mem_filter.mp hn
    obtain ⟨hI,_,hCap,hC⟩ := Finset.mem_filter.mp hMem
    have hpos := (Finset.mem_Icc.mp hI).1
    have hExp : x^ν≤x := by simpa only [rpow_one] using
      rpow_le_rpow_of_exponent_le hx₁.le (show ν≤1 by linarith only [hwide])
    exact ⟨hpos,hCap,coef x hx hLog ⌊(2*x)^(1/6:ℝ)⌋₊ o boxes lab false n hpos
      (hCap.trans (mul_le_mul_of_nonneg_left hExp (by norm_num))) hC⟩
  have hTdata (m : ℕ) (hm : m∈T) : (m:ℝ)∈Set.Icc M (2*M)∧|α true m|≤W := by
    obtain ⟨hm₁,hm₂,hmP⟩ := hT m hm
    have hpos := Nat.cast_pos.mp (hM.trans_le hm₁)
    have hExp : M≤x := by simpa only [M,rpow_one] using
      rpow_le_rpow_of_exponent_le hx₁.le (show 1-ν≤1 by linarith only [hν₀])
    exact ⟨⟨hm₁,hm₂⟩,coef x hx hLog ⌊(2*x)^(1/6:ℝ)⌋₊ o boxes lab true m hpos
      (hm₂.trans (mul_le_mul_of_nonneg_left hExp (by norm_num))) hmP⟩
  have hLmode := hxShort ν v W (by linarith only [hwide]) (by linarith only [hv]) hSep hW
    U Q (α false) c hUdata
    (fun n hn=>⟨Nat.cast_pos.mp ((rpow_pos_of_pos hx₀ _).trans_le (hQ n hn).1),(hQ n hn).2⟩)
  have hRed : Q.filter (fun d:ℕ=>Int.gcd (-2) (d:ℤ)=1)=Q :=
    filter_eq_self.mpr fun m hm=>(hQ m hm).2.2.1.symm.gcd_eq_one
  have hCap : 4*x^v≤2*x := calc
    _ ≤ 4*x^(5/9:ℝ) := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hx₁.le hv) (by norm_num)
    _ = (2*x^(5/9:ℝ))*2 := by ring
    _ ≤ (2*x^(5/9:ℝ))*x^(4/9:ℝ) := mul_le_mul_of_nonneg_left hxMargin (by positivity)
    _ = _ := by rw [mul_assoc,← rpow_add hx₀,show (5/9:ℝ)+4/9=1 by norm_num,rpow_one]
  have hSub : Q⊆Icc 1 ⌊2*x⌋₊ := fun m hm=>mem_Icc.mpr
    ⟨Nat.cast_pos.mp ((rpow_pos_of_pos hx₀ _).trans_le (hQ m hm).1),Nat.le_floor ((hQ m hm).2.1.trans hCap)⟩
  let k := (((rows.zip lab).filter (fun p=>p.2==false)).map Prod.fst).length
  have hk : k∈range 13 := by
    rw [mem_range]
    have hh : k≤lab.length := by
      unfold k
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by rw [List.length_zip]; exact min_le_right _ _)
    have ho := o.isLt
    omega
  have hTop : 1≤⌊2*x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hZmode := hxZero k hk ν 0 1 ⌊2*x⌋₊ ⌊(2*x)^(1/6:ℝ)⌋₊ o boxes lab false Q {1} M c
    hν (by linarith only [hwide]) (by simpa [η] using hν) le_rfl hTop (by simp)
    (Nat.floor_le (by positivity)) hSub (by simp) (fun m hm=>(hQ m hm).2.2.2) hBox rfl
  have hMass : M*(x^ν)^2=x^(1+ν) := by
    unfold M
    rw [pow_two,← rpow_add hx₀,← rpow_add hx₀]
    congr 1
    ring
  have hKz : K k*|F|≤Z₀ := (mul_le_mul_of_nonneg_right (hKK k hk) (abs_nonneg F)).trans
    (by dsimp [Z₀]; linarith only [hKshort])
  have hZ := (mul_le_mul_of_nonneg_right hKz
    (show 0≤W^2*x^(1+ν)/(log x)^(2*A) by positivity))
  have hXp : (log x)^(2*A)≤x := by
    simpa only [rpow_natCast,rpow_one,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hLog₀.le _),
      abs_of_nonneg hx₀.le,one_mul] using hxPow
  have hExp : x≤x^(1+ν) := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx₁.le (show 1≤1+ν by linarith only [hν₀])
  have hFrac : 1≤x^(1+ν)/(log x)^(2*A) := (le_div_iff₀ (pow_pos hLog₀ _)).mpr
    (by rw [one_mul]; exact hXp.trans hExp)
  have hNon : Kshort*W^2/x^2≤Z₀*(W^2*x^(1+ν)/(log x)^(2*A)) := calc
    _ ≤ Kshort*W^2 := div_le_self (by positivity) (one_le_pow₀ hx₁.le)
    _ ≤ Z₀*W^2 := mul_le_mul_of_nonneg_right
      (by dsimp [Z₀]; linarith only [mul_nonneg hK₀.le (abs_nonneg F)]) (sq_nonneg _)
    _ ≤ (Z₀*W^2)*(x^(1+ν)/(log x)^(2*A)) := le_mul_of_one_le_right (by positivity) hFrac
    _ = _ := by ring
  have hMain := hxRect ν v W Z₀ hν₀ hwide hv hW (zero_le_one.trans hZ₀) T U Q (α true) (α false) c hTdata hUdata hQ
  -- The two obligations here compare the actual covariance and the nonzero mode.
  have hz' := hZmode
  simp only [sum_singleton,one_mul,Nat.cast_one,div_one,abs_mul,abs_of_pos hM] at hz'
  have hz' := hz'.trans (by
    calc
      _ = (K k*|F|)*(W^2*x^(1+ν)/(log x)^(2*A)) := by rw [← hMass]; ring
      _ ≤ _ := hZ)
  have hmode' := hLmode.trans hNon
  have hScaleEq : Z₀ * (W^2*x^(1+ν)/(log x)^(2*A)) =
      Z₀ * W^2*x^(1+ν)/(log x)^(2*A) := by ring
  have hOut := hMain
    (by simpa only [U,G,Gs,rows,α,W,F,B,k,P,z,M,Finset.filter_filter,and_assoc,and_left_comm,and_comm]
      using hz'.trans_eq hScaleEq)
    (by simpa only [hRed,W,B,F,U,M,Q,c,α] using hmode'.trans_eq hScaleEq)
  let g (q : ℕ) : ℝ :=
    (∑ m∈T,∑ n∈U,if Int.ModEq (q:ℤ) ((m:ℤ)*n) (-2) then α true m*α false n else 0)-
    (∑ m∈T,∑ n∈U,if (m*n).Coprime q then α true m*α false n else 0)/(q.totient:ℝ)
  have hMatrix : (∑ q∈Q,c q*g q)=∑ q∈S,∑ e∈E,w e*g (q*e) := by
    unfold Q
    rw [Finset.sum_image hInj,Finset.sum_product]
    exact sum_congr rfl fun q hq=>sum_congr rfl fun e he=>congrArg (fun x : ℝ=>x*g (q*e)) (hc q hq e he)
  change |∑ q∈Q,c q*g q|≤_ at hOut
  rw [hMatrix] at hOut
  have hLog₂ : log (2:ℝ)≤1 := by
    have h := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith only [h]
  have hwLog : W≤(3:ℝ)^12*(log x)^36 := by
    unfold W
    have h₁ : 1+log (2*x)≤3*log x := by
      rw [log_mul (by norm_num : (2:ℝ)≠0) hx₀.ne']
      linarith only [hLog₂,hLog]
    calc
      _ ≤ ((3*log x)*(log x)^2)^12 := pow_le_pow_left₀
        (mul_nonneg (by have hh := log_nonneg (show (1 : ℝ) ≤ 2*x by linarith only [hx]); linarith only [hh])
          (sq_nonneg _))
        (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)) _
      _ = _ := by ring
  have hW_sq : W^2≤(3:ℝ)^24*(log x)^72 :=
    (pow_le_pow_left₀ hW hwLog 2).trans_eq (by ring)
  refine hOut.trans ?_
  calc
    _ ≤ C*(1+Z₀)*((3:ℝ)^24*(log x)^72)*x/(log x)^A := by gcongr
    _ = _ := by unfold A; rw [pow_add]; field_simp [hLog₀.ne'] <;> ring

theorem long_rectangle_from_modes :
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
 ) →
  (
 (∀A≥(1:ℝ),∃C>0,∀ᶠ x:ℝ in atTop,∀u v:ℝ,x≤u→u≤v→v≤2*x→∀q r:ℕ,0<q → r.Coprime q→|∑p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A) →
   ∀ k A:ℕ,∀ η δ:ℝ,0<η→0<δ→∃ C>0,∀ᶠ x:ℝ in atTop,
  ∀ (v s:ℝ)(R Q y:ℕ)(o:Fin 6)(boxes:List (Finset ℕ))(lab:List Bool)(b:Bool)
    (U V:Finset ℕ)(M:ℝ)(f:ℕ→ℝ),
  η≤v→v≤1→s+δ≤v→1≤R→1≤Q→(R:ℝ)≤x^s→(Q:ℝ)≤2*x→
  U⊆Icc 1 Q→V⊆Icc R (2*R)→(∀ i∈U,|f i|≤1)→(∀ B∈boxes,∃ l h:ℕ,B=Ioc l h)→
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
 let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤y then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let Fs:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  let W:List (ArithmeticFunction ℝ):=Fs.zipWith (fun f B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) boxes;
  let F:=((W.zip lab).filter (fun p=>p.2==b)).map Prod.fst;
  F.length=k→
  let w:ℝ:=((1+log (2*x))*(log x)^2)^12;
  let b₀:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let m:=((𝓕 (fun u:ℝ=>(b₀ u:ℂ))) (0:ℝ)).re;
  let z₀(d e n k:ℕ):ℝ:=if n.Coprime d∧k.Coprime e then
    (M*m/(d.lcm e:ℝ))*((if Nat.ModEq (d.gcd e) n k then 1 else 0)-1/((d.gcd e).totient:ℝ))
    else 0;
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧Squarefree n∧n.Coprime P);
  (∑ q∈V,∑ i∈U,∑ j∈U,f i*f j*∑ n∈J,∑ k∈J,F.prod n*F.prod k*z₀ (q*i) (q*j) n k)≤C*w^2*(|M*m|/(R:ℝ))*(x^v)^2/(log x)^A
 ) →
  (
 ∀ A:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,∀ ν v W Z:ℝ,
  0≤ν→ν≤1/8→v≤5/9→0≤W→0≤Z→
  ∀ (T P D:Finset ℕ)(α β c:ℕ→ℝ),
  let M:=x^(1-ν)
  (∀ m∈T,(m:ℝ)∈Set.Icc M (2*M)∧|α m|≤W)→
  (∀ n∈P,0<n∧(n:ℝ)≤2*x^ν∧|β n|≤W)→
  (∀ d∈D,x^v≤(d:ℝ)∧(d:ℝ)≤4*x^v∧d.Coprime 2∧|c d|≤1)→
  let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
  let μ₀:=((𝓕 (fun u:ℝ=>(b u:ℂ))) (0:ℝ)).re
  let L(d e n k:ℕ):ℝ:=if n.Coprime d∧k.Coprime e then
    (M*μ₀/(d.lcm e:ℝ))*((if Nat.ModEq (d.gcd e) n k then 1 else 0)-1/((d.gcd e).totient:ℝ)) else 0
  let R(m:ℕ):=∑ d∈D,if m.Coprime d then c d*∑ n∈P,if Int.ModEq (d:ℤ) ((m:ℤ)*n) (-2) then β n else 0 else 0
  let S:=M*μ₀*(∑ d∈D,∑ e∈D,(c d*c e/(d.lcm e:ℝ))*∑ n∈P,∑ k∈P,
    if n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k then β n*β k else 0)
  (∑ d∈D,∑ e∈D,c d*c e*∑ n∈P,∑ k∈P,β n*β k*L d e n k)≤Z*W^2*x^(1+ν)/(log x)^(2*A)→
  (∑ m∈Icc 0 ⌈3*M⌉₊,b ((m:ℝ)/M)*R m^2)-S≤Z*W^2*x^(1+ν)/(log x)^(2*A)→
  |∑ d∈D,c d*((∑ m∈T,∑ n∈P,if Int.ModEq (d:ℤ) ((m:ℤ)*n) (-2) then α m*β n else 0)-
    (∑ m∈T,∑ n∈P,if (m*n).Coprime d then α m*β n else 0)/(d.totient:ℝ))|
  ≤C*(1+Z)*W^2*x/(log x)^A
 ) →
  ((
 ∀ a b:ℝ,1/3≤a→a<b→b≤2/5→b-a≤1/100000000→
  ∀ x : ℝ, 1 < x → ∀ i k : ℕ, ∀ ν : ℝ,19*(1/2000000)/20≤ν→
  ν≤(3*min (2/5) (max (1/3) (log ((2^i:ℕ):ℝ)/log x))-1)/2+1/20000000→
  let S:=((Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)).filter (fun q=>Nat.log 2 (q-1)=i);
  let d:ℝ:=(2-4*a)/3-1/1000000;
  let E:=((Icc 1 ⌊x^d⌋₊).filter (fun r=>r.Coprime 2)).filter (fun r=>Nat.log 2 r=k);
  S.Nonempty→ E.Nonempty→
  let t:=min (2/5) (max (1/3) (log ((2^i:ℕ):ℝ)/log x));
  let r:=log ((2^k:ℕ):ℝ)/log x;
  1/3≤t∧t≤2/5∧0≤r∧r≤(2-4*t)/3-1/2000000∧
  (∀ q∈S,q.Prime∧(q:ℝ)∈Set.Icc (x^t) (2*x^t))∧
  (∀ d∈E,d.Coprime 2∧(d:ℝ)∈Set.Icc (x^r) (2*x^r))
 ) ∧ (
 ∀ x:ℝ,2≤x→1<log x→∀ (y:ℕ)(o:Fin 6)(B:List (Finset ℕ))(L:List Bool)(b:Bool)(n:ℕ),
  let z:=x^(1/log (log x))
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id
  0<n→(n:ℝ)≤2*x→n.Coprime P→
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤y then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩
  let V:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log]
  let F:=V.zipWith (fun f E=>⟨fun n=>if n∈E∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) B
  |List.prod (α:=ArithmeticFunction ℝ) (((F.zip L).filter (fun p=>p.2==b)).map Prod.fst) n|
  ≤((1+log (2*x))*(log x)^2)^12
 )) →
  (
 (∀A≥(1:ℝ),∃C>0,∀ᶠ x:ℝ in atTop,∀u v:ℝ,x≤u→u≤v→v≤2*x→∀q r:ℕ,0<q → r.Coprime q→|∑p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A)→
  ∀ N:ℕ,∀ a b:ℝ,1/3≤a→a<b→b≤2/5→b-a≤1/100000000→
  ∃ C>0,∀ᶠ x:ℝ in atTop,∀ i k:ℕ,∀ ν:ℝ,19*(1/2000000)/20≤ν→
  let t:=min (2/5) (max (1/3) (log ((2^i:ℕ):ℝ)/log x));
  ν≤(3*t-1)/2+1/20000000→
  1-1/2000000<2*(t+log ((2^k:ℕ):ℝ)/log x)+ν→
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let S:=((Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)).filter (fun q=>Nat.log 2 (q-1)=i);
  let d:ℝ:=(2-4*a)/3-1/1000000;
  let D:=((Icc 1 ⌊x^d⌋₊).filter (fun r=>r.Coprime 2)).filter (fun r=>Nat.log 2 r=k);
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
 ) := by
  classical
  intro long zero rectangle hHelpers siegel N a b ha hab hb narrow
  obtain ⟨bands,coef⟩ := hHelpers
  let A := N+72
  let η : ℝ := 19*(1/2000000)/20
  have hη : 0<η := by norm_num [η]
  let B : ContDiffBump (3/2:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  let F := ((𝓕 (fun u:ℝ=>(B u:ℂ))) (0:ℝ)).re
  obtain ⟨C,hC,hRect⟩ := rectangle A
  choose K hK hZero using fun k : ℕ => zero siegel k (2*A) η η hη hη
  let K₀ := ∑ k∈range 13,K k
  have hKK (k : ℕ) (hk : k∈range 13) : K k≤K₀ := single_le_sum (fun j _=>(hK j).le) hk
  have hK₀ : 0<K₀ := (hK 0).trans_le (hKK 0 (by decide))
  let Z₀ := 1+K₀*|F|
  have hZ₀ : 1≤Z₀ := le_add_of_nonneg_right (by positivity)
  refine ⟨C*(1+Z₀)*(3:ℝ)^24,by positivity,?_⟩
  filter_upwards [long (2*A) a b ha hab hb narrow,
    (eventually_all_finset (range 13)).2 (fun k _=>hZero k),hRect,
    eventually_ge_atTop (2:ℝ),tendsto_log_atTop.eventually_gt_atTop 1,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/9)).eventually_ge_atTop 3,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<4/9)).eventually_ge_atTop 2]
    with x hxLong hxZero hxRect hx hLog hxLarge hxMargin
  intro i j ν hν t hν' hSep z P S d E V w hw hOdd hSplit o boxes lab hL hBox T hT U G Gs rows α
  have hx₁ : 1<x := by linarith
  have hx₀ := zero_lt_one.trans hx₁
  have hLog₀ := log_pos hx₁
  have hwide : ν≤1/8 := by
    have ht : t≤2/5 := min_le_left _ _
    linarith only [ht,hν']
  rcases S.eq_empty_or_nonempty with he | hS₀
  · simp only [he,sum_empty,abs_zero]; positivity
  rcases E.eq_empty_or_nonempty with he | hE₀
  · simp only [he,sum_empty,sum_const_zero,abs_zero]; positivity
  let r := log ((2^j:ℕ):ℝ)/log x
  let v := t+r
  let M := x^(1-ν)
  let W := ((1+log (2*x))*(log x)^2)^12
  let Q := (S×ˢE).image (fun qd=>qd.1*qd.2)
  let c (j : ℕ) := ∑ e∈(S×ˢE).filter (fun e=>e.1*e.2=j),w e.2
  have hM : 0<M := rpow_pos_of_pos hx₀ _
  have hW : 0≤W := by unfold W; positivity
  have hv : v≤5/9 := by
    obtain ⟨ht,ht',hr,hr',_,_⟩ := bands a b ha hab hb narrow x hx₁ i j ν hν hν' hS₀ hE₀
    unfold v; linarith only [ht,hr']
  obtain ⟨ht,ht',hr,hr',hS,hE⟩ := bands a b ha hab hb narrow x hx₁ i j ν hν hν' hS₀ hE₀
  have hν₀ : 0≤ν := (hη.trans_le hν).le
  have hInj : Set.InjOn (fun e : ℕ×ℕ=>e.1*e.2) (↑(S×ˢE) : Set (ℕ×ℕ)) :=
    type3_dyad_product_inj hx₁ ((by norm_num : (2:ℝ)<3).trans_le hxLarge) ht hr' hS hE
  have hc (q : ℕ) (hq : q∈S) (e : ℕ) (he : e∈E) : c (q*e)=w e := type3_dyad_fibre_value S E w hInj hq he
  have hqOdd (q : ℕ) (hq : q∈S) : q.Coprime 2 := by
    refine (Nat.coprime_primes (hS q hq).1 Nat.prime_two).mpr ?_
    intro he
    have hh := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
    have hh₁ := hh.2.2.2.1
    have hh₂ := hh.2.2.2.2.1
    norm_num [he] at hh₁ hh₂
    have hx' : x≤4 := by linarith only [hh₁]
    have hPow : x^2≤(4:ℝ)^2 := pow_le_pow_left₀ hx₀.le hx' 2
    norm_num at hPow
    linarith only [hPow,hh₂]
  have hQ (m : ℕ) (hm : m∈Q) : x^v≤(m:ℝ)∧(m:ℝ)≤4*x^v∧m.Coprime 2∧|c m|≤1 := by
    obtain ⟨⟨q,e⟩,hMem,rfl⟩ := mem_image.mp hm
    obtain ⟨hq,he⟩ := mem_product.mp hMem
    obtain ⟨hL,hU⟩ := (hS q hq).2
    obtain ⟨hL',hU'⟩ := (hE e he).2
    rw [hc q hq e he,Nat.cast_mul,show v=t+r from rfl,rpow_add hx₀]
    refine ⟨mul_le_mul hL hL' (by positivity) (by positivity),?_,(hqOdd q hq).mul_left (hE e he).1,hw.1 e⟩
    exact (mul_le_mul hU hU' (by positivity) (by positivity)).trans_eq (by ring)
  have hUdata (n : ℕ) (hn : n∈U) : 0<n∧(n:ℝ)≤2*x^ν∧|α false n|≤W := by
    obtain ⟨hMem,_⟩ := Finset.mem_filter.mp hn
    obtain ⟨hI,_,hCap,hC⟩ := Finset.mem_filter.mp hMem
    have hpos := (Finset.mem_Icc.mp hI).1
    have hExp : x^ν≤x := by simpa only [rpow_one] using
      rpow_le_rpow_of_exponent_le hx₁.le (show ν≤1 by linarith only [hwide])
    exact ⟨hpos,hCap,coef x hx hLog ⌊(2*x)^(1/6:ℝ)⌋₊ o boxes lab false n hpos
      (hCap.trans (mul_le_mul_of_nonneg_left hExp (by norm_num))) hC⟩
  have hTdata (m : ℕ) (hm : m∈T) : (m:ℝ)∈Set.Icc M (2*M)∧|α true m|≤W := by
    obtain ⟨hm₁,hm₂,hmP⟩ := hT m hm
    have hpos := Nat.cast_pos.mp (hM.trans_le hm₁)
    have hExp : M≤x := by simpa only [M,rpow_one] using
      rpow_le_rpow_of_exponent_le hx₁.le (show 1-ν≤1 by linarith only [hν₀])
    exact ⟨⟨hm₁,hm₂⟩,coef x hx hLog ⌊(2*x)^(1/6:ℝ)⌋₊ o boxes lab true m hpos
      (hm₂.trans (mul_le_mul_of_nonneg_left hExp (by norm_num))) hmP⟩
  have hLmode := hxLong i j ν hν hν' hSep hS₀ hE₀ w hw hSplit hOdd (α false) (fun n hn=>(hUdata n hn).2.2)
  have hRed : Q.filter (fun d:ℕ=>Int.gcd (-2) (d:ℤ)=1)=Q :=
    filter_eq_self.mpr fun m hm=>(hQ m hm).2.2.1.symm.gcd_eq_one
  have hCap : 4*x^v≤2*x := calc
    _ ≤ 4*x^(5/9:ℝ) := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hx₁.le hv) (by norm_num)
    _ = (2*x^(5/9:ℝ))*2 := by ring
    _ ≤ (2*x^(5/9:ℝ))*x^(4/9:ℝ) := mul_le_mul_of_nonneg_left hxMargin (by positivity)
    _ = _ := by rw [mul_assoc,← rpow_add hx₀,show (5/9:ℝ)+4/9=1 by norm_num,rpow_one]
  have hSub : Q⊆Icc 1 ⌊2*x⌋₊ := fun m hm=>mem_Icc.mpr
    ⟨Nat.cast_pos.mp ((rpow_pos_of_pos hx₀ _).trans_le (hQ m hm).1),Nat.le_floor ((hQ m hm).2.1.trans hCap)⟩
  let k := (((rows.zip lab).filter (fun p=>p.2==false)).map Prod.fst).length
  have hk : k∈range 13 := by
    rw [mem_range]
    have hh : k≤lab.length := by
      unfold k
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by rw [List.length_zip]; exact min_le_right _ _)
    have ho := o.isLt
    omega
  have hTop : 1≤⌊2*x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hZmode := hxZero k hk ν 0 1 ⌊2*x⌋₊ ⌊(2*x)^(1/6:ℝ)⌋₊ o boxes lab false Q {1} M c
    hν (by linarith only [hwide]) (by simpa [η] using hν) le_rfl hTop (by simp)
    (Nat.floor_le (by positivity)) hSub (by simp) (fun m hm=>(hQ m hm).2.2.2) hBox rfl
  have hMass : M*(x^ν)^2=x^(1+ν) := by
    unfold M
    rw [pow_two,← rpow_add hx₀,← rpow_add hx₀]
    congr 1
    ring
  have hKz : K k*|F|≤Z₀ := (mul_le_mul_of_nonneg_right (hKK k hk) (abs_nonneg F)).trans (le_add_of_nonneg_left zero_le_one)
  have hZ := (mul_le_mul_of_nonneg_right hKz
    (show 0≤W^2*x^(1+ν)/(log x)^(2*A) by positivity))
  have hNon := (mul_le_mul_of_nonneg_right hZ₀
    (show 0≤W^2*x^(1+ν)/(log x)^(2*A) by positivity))
  have hMain := hxRect ν v W Z₀ hν₀ hwide hv hW (zero_le_one.trans hZ₀) T U Q (α true) (α false) c hTdata hUdata hQ
  -- The two obligations here compare the actual covariance and the nonzero mode.
  have hz' := hZmode
  simp only [sum_singleton,one_mul,Nat.cast_one,div_one,abs_mul,abs_of_pos hM] at hz'
  have hz' := hz'.trans (by
    calc
      _ = (K k*|F|)*(W^2*x^(1+ν)/(log x)^(2*A)) := by rw [← hMass]; ring
      _ ≤ _ := hZ)
  have hmode' := hLmode.trans (by
    calc
      _ = 1*(W^2*x^(1+ν)/(log x)^(2*A)) := by ring
      _ ≤ _ := hNon)
  have hScaleEq : Z₀ * (W^2*x^(1+ν)/(log x)^(2*A)) =
      Z₀ * W^2*x^(1+ν)/(log x)^(2*A) := by ring
  have hOut := hMain
    (by simpa only [U,G,Gs,rows,α,W,F,B,k,P,z,M,Finset.filter_filter,and_assoc,and_left_comm,and_comm]
      using hz'.trans_eq hScaleEq)
    (by
      have hRedSource := hRed
      dsimp only [Q, S, E] at hRedSource
      rw [hRedSource] at hmode'
      simpa only [W,B,F,U,M,Q,c,α,P,z,S,E] using hmode'.trans_eq hScaleEq)
  let g (q : ℕ) : ℝ :=
    (∑ m∈T,∑ n∈U,if Int.ModEq (q:ℤ) ((m:ℤ)*n) (-2) then α true m*α false n else 0)-
    (∑ m∈T,∑ n∈U,if (m*n).Coprime q then α true m*α false n else 0)/(q.totient:ℝ)
  have hMatrix : (∑ q∈Q,c q*g q)=∑ q∈S,∑ e∈E,w e*g (q*e) := by
    unfold Q
    rw [Finset.sum_image hInj,Finset.sum_product]
    exact sum_congr rfl fun q hq=>sum_congr rfl fun e he=>congrArg (fun x : ℝ=>x*g (q*e)) (hc q hq e he)
  change |∑ q∈Q,c q*g q|≤_ at hOut
  rw [hMatrix] at hOut
  have hLog₂ : log (2:ℝ)≤1 := by
    have h := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith only [h]
  have hwLog : W≤(3:ℝ)^12*(log x)^36 := by
    unfold W
    have h₁ : 1+log (2*x)≤3*log x := by
      rw [log_mul (by norm_num : (2:ℝ)≠0) hx₀.ne']
      linarith only [hLog₂,hLog]
    calc
      _ ≤ ((3*log x)*(log x)^2)^12 := pow_le_pow_left₀
        (mul_nonneg (by have hh := log_nonneg (show (1 : ℝ) ≤ 2*x by linarith only [hx]); linarith only [hh])
          (sq_nonneg _))
        (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)) _
      _ = _ := by ring
  have hW_sq : W^2≤(3:ℝ)^24*(log x)^72 :=
    (pow_le_pow_left₀ hW hwLog 2).trans_eq (by ring)
  refine hOut.trans ?_
  calc
    _ ≤ C*(1+Z₀)*((3:ℝ)^24*(log x)^72)*x/(log x)^A := by gcongr
    _ = _ := by unfold A; rw [pow_add]; field_simp [hLog₀.ne'] <;> ring

private theorem type3_cofactor_dyads_card {x : ℝ} (hx : 1≤x) (hl : 1≤log x) :
    ((range (Nat.log 2 ⌊x⌋₊+1)).card:ℝ)≤(3+1/log 2)*log x := by
  have hfloor : (1:ℕ)≤⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hnat := Nat.pow_log_le_self 2 (Nat.ne_of_gt (Nat.zero_lt_one.trans_le hfloor))
  have h1 : ((2:ℝ)^(Nat.log 2 ⌊x⌋₊))≤x :=
    (by exact_mod_cast hnat : (2:ℝ)^(Nat.log 2 ⌊x⌋₊)≤(⌊x⌋₊:ℝ)).trans
      (Nat.floor_le (zero_le_one.trans hx))
  have h2 := (log_le_log (by positivity : (0:ℝ)<(2:ℝ)^(Nat.log 2 ⌊x⌋₊)) h1)
  rw [log_pow] at h2
  have htwo : 0<log (2:ℝ) := log_pos (by norm_num)
  have h3 : (Nat.log 2 ⌊x⌋₊:ℝ)≤log x/log 2 := (le_div_iff₀ htwo).2 h2
  rw [card_range,Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ log x/log 2+1 := add_le_add h3 (le_refl (1 : ℝ))
    _ ≤ (3+1/log 2)*log x := by rw [add_mul,one_div,mul_comm (log (2:ℝ))⁻¹,← div_eq_mul_inv]; linarith

private theorem modulus_dyads (S D J : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (hJ : ∀ d ∈ D, Nat.log 2 d ∈ J) :
    (∑ q∈S,∑ d∈D,f q d) = ∑ k∈J,∑ q∈S,∑ d∈D.filter (fun d=>Nat.log 2 d=k),f q d := by
  rw [sum_comm (s := J)]
  exact sum_congr rfl fun q _ => (sum_fiberwise_of_maps_to hJ (fun d=>f q d)).symm

set_option maxHeartbeats 3000000 in
private theorem combine_squarefree_dyadic :
  ((∀A≥(1:ℝ),∃C>0,∀ᶠ x:ℝ in atTop,∀u v:ℝ,x≤u→u≤v→v≤2*x→∀q r:ℕ,0<q → r.Coprime q→|∑p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A)→
 ∀ N:ℕ,∀ a b:ℝ,1/3≤a→a<b→b≤2/5→b-a≤1/100000000→
 ∃ C>0,∀ᶠ x:ℝ in atTop,∀ i k:ℕ,∀ ν:ℝ,19*(1/2000000)/20≤ν→
 let t:=min (2/5) (max (1/3) (log ((2^i:ℕ):ℝ)/log x));
 ν≤(3*t-1)/2+1/20000000→
 2*(t+log ((2^k:ℕ):ℝ)/log x)+ν≤1-1/2000000→
 let z:=x^(1/log (log x));
 let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
 let S:=((Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)).filter (fun q=>Nat.log 2 (q-1)=i);
 let d:ℝ:=(2-4*a)/3-1/1000000;
 let D:=((Icc 1 ⌊x^d⌋₊).filter (fun r=>r.Coprime 2)).filter (fun r=>Nat.log 2 r=k);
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
 (∑ m∈T,∑ n∈U,if (m*n).Coprime (q*r) then A true m*A false n else 0)/((q*r).totient:ℝ))|≤C*x/(log x)^N)→
  ((∀A≥(1:ℝ),∃C>0,∀ᶠ x:ℝ in atTop,∀u v:ℝ,x≤u→u≤v→v≤2*x→∀q r:ℕ,0<q → r.Coprime q→|∑p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A)→
 ∀ N:ℕ,∀ a b:ℝ,1/3≤a→a<b→b≤2/5→b-a≤1/100000000→
 ∃ C>0,∀ᶠ x:ℝ in atTop,∀ i k:ℕ,∀ ν:ℝ,19*(1/2000000)/20≤ν→
 let t:=min (2/5) (max (1/3) (log ((2^i:ℕ):ℝ)/log x));
 ν≤(3*t-1)/2+1/20000000→
 1-1/2000000<2*(t+log ((2^k:ℕ):ℝ)/log x)+ν→
 let z:=x^(1/log (log x));
 let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
 let S:=((Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)).filter (fun q=>Nat.log 2 (q-1)=i);
 let d:ℝ:=(2-4*a)/3-1/1000000;
 let D:=((Icc 1 ⌊x^d⌋₊).filter (fun r=>r.Coprime 2)).filter (fun r=>Nat.log 2 r=k);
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
 (∑ m∈T,∑ n∈U,if (m*n).Coprime (q*r) then A true m*A false n else 0)/((q*r).totient:ℝ))|≤C*x/(log x)^N)→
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
  (∑ m∈T,∑ n∈U,if (m*n).Coprime (q*r) then A true m*A false n else 0)/((q*r).totient:ℝ))|≤C*x/(log x)^N := by
  intro low high sw N a b ha hab hb narrow
  obtain ⟨C,hC,hLow⟩ := low sw (N+1) a b ha hab hb narrow
  obtain ⟨B,hB,hHigh⟩ := high sw (N+1) a b ha hab hb narrow
  let K : ℝ := 3+1/log 2
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K*(C+B),mul_pos hK (add_pos hC hB),?_⟩
  filter_upwards [hLow,hHigh,eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually_ge_atTop 1] with x hLow hHigh hx hlog
  dsimp only at hLow hHigh
  intro i ν hν htop z P S d D V w hw ho hsplit o boxes L hL hBox T hT U G F Z A
  let J := range (Nat.log 2 ⌊x⌋₊+1)
  have hx₀ : 0 ≤ x := (zero_lt_one.trans hx).le
  have hd : d ≤ 1 := by dsimp only [d]; linarith only [ha]
  have hJ (r : ℕ) (hr : r ∈ D) : Nat.log 2 r ∈ J := by
    have hr₀ : r ≤ ⌊x^d⌋₊ := (mem_Icc.mp (mem_filter.mp hr).1).2
    have hrx : (r:ℝ) ≤ x := by
      exact ((Nat.cast_le.mpr hr₀).trans (Nat.floor_le (rpow_nonneg hx₀ _))).trans
        (by simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx.le hd)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.le_floor hrx)))
  let g (q r : ℕ) : ℝ := w r*((∑ m∈T,∑ n∈U,
    if Int.ModEq (↑(q*r):ℤ) ((m:ℤ)*n) (-2) then A true m*A false n else 0)-
    (∑ m∈T,∑ n∈U,if (m*n).Coprime (q*r) then A true m*A false n else 0)/((q*r).totient:ℝ))
  change |∑ q∈S,∑ r∈D,g q r| ≤ _
  rw [modulus_dyads S D J g hJ]
  have hxlog := log_pos hx
  have hC₀ : 0 ≤ C*x/(log x)^(N+1) := by positivity
  have hB₀ : 0 ≤ B*x/(log x)^(N+1) := by positivity
  have hTerm (k : ℕ) (_ : k ∈ J) : |∑ q∈S,∑ r∈D.filter (fun r=>Nat.log 2 r=k),g q r| ≤
      (C+B)*x/(log x)^(N+1) := by
    by_cases h : 2*(min (2/5) (max (1/3) (log ((2^i:ℕ):ℝ)/log x))+log ((2^k:ℕ):ℝ)/log x)+ν≤1-1/2000000
    · have h₀ := hLow i k ν hν htop h w hw ho hsplit o boxes L hL hBox T hT
      refine h₀.trans ?_
      rw [add_mul,add_div]
      exact le_add_of_nonneg_right hB₀
    · have h₀ := hHigh i k ν hν htop (lt_of_not_ge h) w hw ho hsplit o boxes L hL hBox T hT
      refine h₀.trans ?_
      rw [add_mul,add_div]
      exact le_add_of_nonneg_left hC₀
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hTerm).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right
    (type3_cofactor_dyads_card hx.le hlog) (by positivity : 0 ≤ (C+B)*x/(log x)^(N+1))).trans_eq ?_
  rw [pow_succ]
  unfold K
  field_simp

open scoped Classical
open InversePhase renaming rowCost → ρ, taylorCost → σ
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2

def H1 : Prop :=
 (∀e>(0:ℝ),∃N,∀b,Nat.find (σ e b)≤N)→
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

def H2 : Prop :=
 (∀A≥(1:ℝ),∃C>0,∀ᶠ x:ℝ in atTop,∀u v:ℝ,x≤u→u≤v→v≤2*x→∀q r:ℕ,0<q → r.Coprime q→|∑p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A) →
   ∀ k A:ℕ,∀ η δ:ℝ,0<η→0<δ→∃ C>0,∀ᶠ x:ℝ in atTop,
  ∀ (v s:ℝ)(R Q y:ℕ)(o:Fin 6)(boxes:List (Finset ℕ))(lab:List Bool)(b:Bool)
    (U V:Finset ℕ)(M:ℝ)(f:ℕ→ℝ),
  η≤v→v≤1→s+δ≤v→1≤R→1≤Q→(R:ℝ)≤x^s→(Q:ℝ)≤2*x→
  U⊆Icc 1 Q→V⊆Icc R (2*R)→(∀ i∈U,|f i|≤1)→(∀ B∈boxes,∃ l h:ℕ,B=Ioc l h)→
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
 let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤y then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let Fs:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  let W:List (ArithmeticFunction ℝ):=Fs.zipWith (fun f B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) boxes;
  let F:=((W.zip lab).filter (fun p=>p.2==b)).map Prod.fst;
  F.length=k→
  let w:ℝ:=((1+log (2*x))*(log x)^2)^12;
  let b₀:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let m:=((𝓕 (fun u:ℝ=>(b₀ u:ℂ))) (0:ℝ)).re;
  let z₀(d e n k:ℕ):ℝ:=if n.Coprime d∧k.Coprime e then
    (M*m/(d.lcm e:ℝ))*((if Nat.ModEq (d.gcd e) n k then 1 else 0)-1/((d.gcd e).totient:ℝ))
    else 0;
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧Squarefree n∧n.Coprime P);
  (∑ q∈V,∑ i∈U,∑ j∈U,f i*f j*∑ n∈J,∑ k∈J,F.prod n*F.prod k*z₀ (q*i) (q*j) n k)≤C*w^2*(|M*m|/(R:ℝ))*(x^v)^2/(log x)^A

def H3 : Prop :=
 (∃ C>0,∀ᶠ x:ℝ in atTop,∀ ν v W:ℝ,
  ν≤1→v≤1→2*v+ν≤1-1/2000000→0≤W→
  ∀ (P Q:Finset ℕ)(β c:ℕ→ℝ),
  (∀ n∈P,0 < n ∧ (n:ℝ)≤2*x^ν∧|β n|≤W)→
  (∀ d∈Q,0 < d ∧ (d:ℝ)≤4*x^v∧d.Coprime 2∧|c d|≤1)→
  let M:=x^(1-ν);
  let B:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let F:=((𝓕 (fun s:ℝ=>(B s:ℂ))) (0:ℝ)).re;
  let D:Finset ℕ:=Q.filter (fun d:ℕ=>Int.gcd (-2) (d:ℤ)=1);
  let R(m:ℕ):=∑ d∈D,if m.Coprime d then c d*∑ n∈P,
    if Int.ModEq (↑d:ℤ) ((m:ℤ)*n) (-2) then β n else 0 else 0;
  (∑ m∈Icc 0 ⌈3*M⌉₊,B ((m:ℝ)/M)*R m^2) - M*F*
  (∑ d∈D,∑ e∈D,(c d*c e/(d.lcm e:ℝ))*∑ n∈P,∑ k∈P,
    if n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k then β n*β k else 0)≤C*W^2/x^2) ∧
  (∀ a b:ℝ,1/3≤a→a<b→b≤2/5→b-a≤1/100000000→
  ∀ x : ℝ, 1 < x → ∀ i k : ℕ, ∀ ν : ℝ,19*(1/2000000)/20≤ν→
  ν≤(3*min (2/5) (max (1/3) (log ((2^i:ℕ):ℝ)/log x))-1)/2+1/20000000→
  let S:=((Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)).filter (fun q=>Nat.log 2 (q-1)=i);
  let d:ℝ:=(2-4*a)/3-1/1000000;
  let E:=((Icc 1 ⌊x^d⌋₊).filter (fun r=>r.Coprime 2)).filter (fun r=>Nat.log 2 r=k);
  S.Nonempty→ E.Nonempty→
  let t:=min (2/5) (max (1/3) (log ((2^i:ℕ):ℝ)/log x));
  let r:=log ((2^k:ℕ):ℝ)/log x;
  1/3≤t∧t≤2/5∧0≤r∧r≤(2-4*t)/3-1/2000000∧
  (∀ q∈S,q.Prime∧(q:ℝ)∈Set.Icc (x^t) (2*x^t))∧
  (∀ d∈E,d.Coprime 2∧(d:ℝ)∈Set.Icc (x^r) (2*x^r)))

def H4 : Prop :=
 (∀ A:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,∀ ν v W Z:ℝ,
  0≤ν→ν≤1/8→v≤5/9→0≤W→0≤Z→
  ∀ (T P D:Finset ℕ)(α β c:ℕ→ℝ),
  let M:=x^(1-ν)
  (∀ m∈T,(m:ℝ)∈Set.Icc M (2*M)∧|α m|≤W)→
  (∀ n∈P,0<n∧(n:ℝ)≤2*x^ν∧|β n|≤W)→
  (∀ d∈D,x^v≤(d:ℝ)∧(d:ℝ)≤4*x^v∧d.Coprime 2∧|c d|≤1)→
  let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
  let μ₀:=((𝓕 (fun u:ℝ=>(b u:ℂ))) (0:ℝ)).re
  let L(d e n k:ℕ):ℝ:=if n.Coprime d∧k.Coprime e then
    (M*μ₀/(d.lcm e:ℝ))*((if Nat.ModEq (d.gcd e) n k then 1 else 0)-1/((d.gcd e).totient:ℝ)) else 0
  let R(m:ℕ):=∑ d∈D,if m.Coprime d then c d*∑ n∈P,if Int.ModEq (d:ℤ) ((m:ℤ)*n) (-2) then β n else 0 else 0
  let S:=M*μ₀*(∑ d∈D,∑ e∈D,(c d*c e/(d.lcm e:ℝ))*∑ n∈P,∑ k∈P,
    if n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k then β n*β k else 0)
  (∑ d∈D,∑ e∈D,c d*c e*∑ n∈P,∑ k∈P,β n*β k*L d e n k)≤Z*W^2*x^(1+ν)/(log x)^(2*A)→
  (∑ m∈Icc 0 ⌈3*M⌉₊,b ((m:ℝ)/M)*R m^2)-S≤Z*W^2*x^(1+ν)/(log x)^(2*A)→
  |∑ d∈D,c d*((∑ m∈T,∑ n∈P,if Int.ModEq (d:ℤ) ((m:ℤ)*n) (-2) then α m*β n else 0)-
    (∑ m∈T,∑ n∈P,if (m*n).Coprime d then α m*β n else 0)/(d.totient:ℝ))|
  ≤C*(1+Z)*W^2*x/(log x)^A) ∧
  (∀ x:ℝ,2≤x→1<log x→∀ (y:ℕ)(o:Fin 6)(B:List (Finset ℕ))(L:List Bool)(b:Bool)(n:ℕ),
  let z:=x^(1/log (log x))
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id
  0<n→(n:ℝ)≤2*x→n.Coprime P→
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤y then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩
  let V:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log]
  let F:=V.zipWith (fun f E=>⟨fun n=>if n∈E∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) B
  |List.prod (α:=ArithmeticFunction ℝ) (((F.zip L).filter (fun p=>p.2==b)).map Prod.fst) n|
  ≤((1+log (2*x))*(log x)^2)^12)

theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro long zero sb ca hTaylor
  exact combine_squarefree_dyadic
    (short_rectangle_from_modes sb.1 zero ca.1 ⟨sb.2,ca.2⟩)
    (long_rectangle_from_modes (long hTaylor) zero ca.1 ⟨sb.2,ca.2⟩)
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2
