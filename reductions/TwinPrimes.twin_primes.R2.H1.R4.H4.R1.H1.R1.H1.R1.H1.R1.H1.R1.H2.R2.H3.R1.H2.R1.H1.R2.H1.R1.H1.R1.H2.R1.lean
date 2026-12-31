import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R2_H1_R1_H1_R1
import Mathlib
open Filter Finset Real
open scoped Classical BigOperators Topology SchwartzMap FourierTransform

namespace ShortCompletion127

/- Truncate the absolute mass of the completed three-axis congruence sum. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem cost (κ:ℝ) (cut:ℕ) : ∃ C:ℕ,
    ∀ x t d μ:ℝ,1≤x→1/3≤t→t≤2/5→d≤(2-t)/3-κ-t→μ≤κ+κ/100→
    ∀ Q R M s:ℕ,NeZero s→1≤Q→1≤R→1≤M→
    x^(t-κ/2)≤(Q:ℝ)→(Q:ℝ)≤x^t→(R:ℝ)≤x^d→(M:ℝ)≤x^μ→(s:ℝ)≤x^(κ/1000)→
    ∀ (A B D:Finset ℕ)(ψ:Fin 3→𝓢(ℝ,ℂ))(N:Fin 3→ℝ)(L:Fin 3→ℕ),
    (∀ i,0<N i)→(∀ i,(L i:ℝ)*N i≤x^(κ/1000)*(Q:ℝ)*R*s)→(∀ i,L i≤Q)→
    x≤x^(κ/1000)*(M:ℝ)*N 0*N 1*N 2→
    (∀ r∈B,0<r∧r≤R∧Squarefree r)→(∀ r∈B,(R:ℝ)/2≤(r:ℝ))→(∀ r∈B,r.Coprime s)→
    (∀ q∈A,q.Prime∧q≤Q∧(Q:ℝ)/2≤(q:ℝ))→(∀ q∈A,q.Coprime s)→
    (∀ q∈A,∀ r∈B,q.Coprime r)→(∀ q∈A,∀ i,L i<q)→(∀ m∈D,0< m∧m≤M)→
    ∀ c:ℕ→ℕ→ℕ→ℂ,(∀ q∈A,∀ r∈B,∀ m∈D,‖c q r m‖≤1)→
    let F(i:Fin 3):=𝓕 (ψ i);
    let J(i:Fin 3):=1+SchwartzMap.seminorm ℂ 0 0 (F i)+SchwartzMap.seminorm ℂ 1 1 (F i);
    let T (i:Fin 3):=(Icc (-(L i:ℤ)) (L i:ℤ)).filter (· ≠ 0);
    let term(q r m:ℕ):ℂ:=c q r m*
    (let w:=q*r*s;
    if h:0<w∧Nat.Coprime 2 w∧m.Coprime w then
    letI : NeZero w:=⟨h.1.ne'⟩;
    let a:= -(ZMod.unitOfCoprime 2 h.2.1)*(ZMod.unitOfCoprime m h.2.2)⁻¹;
    ((N 0*N 1*N 2/(w:ℝ)^3:ℝ):ℂ)*
    ∑ b∈T 0,∑ d∈T 1,∑ e∈T 2,
    (F 0 (N 0/w*b)*(F 1 (N 1/w*d)*F 2 (N 2/w*e)))*
    ∑ u:(ZMod w)ˣ,∑ v:(ZMod w)ˣ,
    ZMod.stdAddChar ((b : ZMod w)*(u : ZMod w) + (d : ZMod w)*(v : ZMod w) + (↑(a*(u*v)⁻¹) : ZMod w)*(e : ZMod w))
    else 0);
    let price:=x^(-κ/8)*(N 0*N 1*N 2*(M:ℝ))*(s:ℝ)^7*(J 0*(J 1*J 2))*(1+Real.log x)^254;
    (∑ q∈A,∑ r∈B,∑ m∈D,‖term q r m‖)≤(cut:ℝ)*price→‖∑ q∈A,∑ r∈B,∑ m∈D,term q r m‖≤(C:ℝ)*price := by
  refine ⟨cut, ?_⟩
  intro x t d μ hx ht ht' hd hμ Q R M s hs hQ hR hM hQlo hQhi hRhi hMhi hsHi A B D ψ N L hN hFreq hL hScale hRset hRlo hRcp hQset hQcp hQR hLq hMset c hc F J T term price hCut
  refine le_trans ?_ hCut
  exact (norm_sum_le _ _).trans (sum_le_sum fun q _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun r _ => norm_sum_le _ _))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem uniform_of_estimate (h :
∀ κ:ℝ,0<κ→κ≤1/1000→∃ C>0,
    ∀ x t d μ:ℝ,1≤x→1/3≤t→t≤2/5→d≤(2-t)/3-κ-t→μ≤κ+κ/100→
    ∀ Q R M s:ℕ,NeZero s→1≤Q→1≤R→1≤M→
    x^(t-κ/2)≤(Q:ℝ)→(Q:ℝ)≤x^t→(R:ℝ)≤x^d→(M:ℝ)≤x^μ→(s:ℝ)≤x^(κ/1000)→
    ∀ (A B D:Finset ℕ)(ψ:Fin 3→𝓢(ℝ,ℂ))(N:Fin 3→ℝ)(L:Fin 3→ℕ),
    (∀ i,0<N i)→(∀ i,(L i:ℝ)*N i≤x^(κ/1000)*(Q:ℝ)*R*s)→(∀ i,L i≤Q)→
    x≤x^(κ/1000)*(M:ℝ)*N 0*N 1*N 2→
    (∀ r∈B,0<r∧r≤R∧Squarefree r)→(∀ r∈B,(R:ℝ)/2≤(r:ℝ))→(∀ r∈B,r.Coprime s)→
    (∀ q∈A,q.Prime∧q≤Q∧(Q:ℝ)/2≤(q:ℝ))→(∀ q∈A,q.Coprime s)→
    (∀ q∈A,∀ r∈B,q.Coprime r)→(∀ q∈A,∀ i,L i<q)→(∀ m∈D,0< m∧m≤M)→
    ∀ c:ℕ→ℕ→ℕ→ℂ,(∀ q∈A,∀ r∈B,∀ m∈D,‖c q r m‖≤1)→
    let F(i:Fin 3):=𝓕 (ψ i);
    let J(i:Fin 3):=1+SchwartzMap.seminorm ℂ 0 0 (F i)+SchwartzMap.seminorm ℂ 1 1 (F i);
    let T (i:Fin 3):=(Icc (-(L i:ℤ)) (L i:ℤ)).filter (· ≠ 0);
    ‖∑ q∈A,∑ r∈B,∑ m∈D,c q r m*
    (let w:=q*r*s;
    if h:0<w∧Nat.Coprime 2 w∧m.Coprime w then
    letI : NeZero w:=⟨h.1.ne'⟩;
    let a:= -(ZMod.unitOfCoprime 2 h.2.1)*(ZMod.unitOfCoprime m h.2.2)⁻¹;
    ((N 0*N 1*N 2/(w:ℝ)^3:ℝ):ℂ)*
    ∑ b∈T 0,∑ d∈T 1,∑ e∈T 2,
    (F 0 (N 0/w*b)*(F 1 (N 1/w*d)*F 2 (N 2/w*e)))*
    ∑ u:(ZMod w)ˣ,∑ v:(ZMod w)ˣ,
    ZMod.stdAddChar ((b : ZMod w)*(u : ZMod w) + (d : ZMod w)*(v : ZMod w) + (↑(a*(u*v)⁻¹) : ZMod w)*(e : ZMod w))
    else 0)‖≤C*x^(-κ/8)*(N 0*N 1*N 2*(M:ℝ))*(s:ℝ)^7*(J 0*(J 1*J 2))*(1+Real.log x)^254
) : ∀ κ:ℝ,0<κ→κ≤1/1000→∃ C:ℕ,∀ t:ℕ,Nat.find (ShortCompletion127.cost κ t)≤C := by
  intro κ hκ hκmax
  obtain ⟨bound,_,hEstimate⟩ := h κ hκ hκmax
  obtain ⟨C,hC⟩ := exists_nat_ge bound
  refine ⟨C, ?_⟩
  intro cut
  refine Nat.find_min' (cost κ cut) ?_
  intro x t d μ hx ht ht' hd hμ Q R M s hs hQ hR hM hQlo hQhi hRhi hMhi hsHi A B D ψ N L hN hFreq hL hScale hRset hRlo hRcp hQset hQcp hQR hLq hMset c hc F J T term price _
  have hx₀ : 0<x := zero_lt_one.trans_le hx
  have hM₀ : 0<(M:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hM)
  have hs₀ : 0<(s:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hs.out)
  have hJ (i:Fin 3) : 0 < J i := by
    dsimp only [J]
    have h₀ := apply_nonneg (SchwartzMap.seminorm ℂ 0 0) (F i)
    have h₁ := apply_nonneg (SchwartzMap.seminorm ℂ 1 1) (F i)
    linarith only [h₀,h₁]
  have hlog := log_nonneg hx
  have hprice : 0 < price := by
    unfold price
    exact mul_pos
      (mul_pos (mul_pos (mul_pos (rpow_pos_of_pos hx₀ _) (mul_pos (mul_pos (mul_pos (hN 0) (hN 1)) (hN 2)) hM₀))
        (pow_pos hs₀ _)) (mul_pos (hJ 0) (mul_pos (hJ 1) (hJ 2))))
      (pow_pos (by linarith only [hlog]) _)
  have hv := hEstimate x t d μ hx ht ht' hd hμ Q R M s hs hQ hR hM hQlo hQhi hRhi hMhi hsHi A B D ψ N L hN hFreq hL hScale hRset hRlo hRcp hQset hQcp hQR hLq hMset c hc
  change ‖∑ q ∈ A, ∑ r ∈ B, ∑ m ∈ D, term q r m‖ ≤ _ at hv
  have hPriceEq : bound*x^(-κ/8)*(N 0*N 1*N 2*(M:ℝ))*(s:ℝ)^7*
        (J 0*(J 1*J 2))*(1+Real.log x)^254 = bound * price := by
    dsimp only [price]
    ring
  have hBound : ‖∑ q ∈ A, ∑ r ∈ B, ∑ m ∈ D, term q r m‖ ≤ bound * price :=
    (show _ ≤ _ from hv).trans_eq hPriceEq
  exact hBound.trans (mul_le_mul_of_nonneg_right hC hprice.le)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem estimate_of_uniform (h : ∀ κ:ℝ,0<κ→κ≤1/1000→∃ C:ℕ,∀ t:ℕ,Nat.find (ShortCompletion127.cost κ t)≤C) :
∀ κ:ℝ,0<κ→κ≤1/1000→∃ C>0,
    ∀ x t d μ:ℝ,1≤x→1/3≤t→t≤2/5→d≤(2-t)/3-κ-t→μ≤κ+κ/100→
    ∀ Q R M s:ℕ,NeZero s→1≤Q→1≤R→1≤M→
    x^(t-κ/2)≤(Q:ℝ)→(Q:ℝ)≤x^t→(R:ℝ)≤x^d→(M:ℝ)≤x^μ→(s:ℝ)≤x^(κ/1000)→
    ∀ (A B D:Finset ℕ)(ψ:Fin 3→𝓢(ℝ,ℂ))(N:Fin 3→ℝ)(L:Fin 3→ℕ),
    (∀ i,0<N i)→(∀ i,(L i:ℝ)*N i≤x^(κ/1000)*(Q:ℝ)*R*s)→(∀ i,L i≤Q)→
    x≤x^(κ/1000)*(M:ℝ)*N 0*N 1*N 2→
    (∀ r∈B,0<r∧r≤R∧Squarefree r)→(∀ r∈B,(R:ℝ)/2≤(r:ℝ))→(∀ r∈B,r.Coprime s)→
    (∀ q∈A,q.Prime∧q≤Q∧(Q:ℝ)/2≤(q:ℝ))→(∀ q∈A,q.Coprime s)→
    (∀ q∈A,∀ r∈B,q.Coprime r)→(∀ q∈A,∀ i,L i<q)→(∀ m∈D,0< m∧m≤M)→
    ∀ c:ℕ→ℕ→ℕ→ℂ,(∀ q∈A,∀ r∈B,∀ m∈D,‖c q r m‖≤1)→
    let F(i:Fin 3):=𝓕 (ψ i);
    let J(i:Fin 3):=1+SchwartzMap.seminorm ℂ 0 0 (F i)+SchwartzMap.seminorm ℂ 1 1 (F i);
    let T (i:Fin 3):=(Icc (-(L i:ℤ)) (L i:ℤ)).filter (· ≠ 0);
    ‖∑ q∈A,∑ r∈B,∑ m∈D,c q r m*
    (let w:=q*r*s;
    if h:0<w∧Nat.Coprime 2 w∧m.Coprime w then
    letI : NeZero w:=⟨h.1.ne'⟩;
    let a:= -(ZMod.unitOfCoprime 2 h.2.1)*(ZMod.unitOfCoprime m h.2.2)⁻¹;
    ((N 0*N 1*N 2/(w:ℝ)^3:ℝ):ℂ)*
    ∑ b∈T 0,∑ d∈T 1,∑ e∈T 2,
    (F 0 (N 0/w*b)*(F 1 (N 1/w*d)*F 2 (N 2/w*e)))*
    ∑ u:(ZMod w)ˣ,∑ v:(ZMod w)ˣ,
    ZMod.stdAddChar ((b : ZMod w)*(u : ZMod w) + (d : ZMod w)*(v : ZMod w) + (↑(a*(u*v)⁻¹) : ZMod w)*(e : ZMod w))
    else 0)‖≤C*x^(-κ/8)*(N 0*N 1*N 2*(M:ℝ))*(s:ℝ)^7*(J 0*(J 1*J 2))*(1+Real.log x)^254
  := by
  intro κ hκ hκmax
  obtain ⟨C,hC⟩ := h κ hκ hκmax
  refine ⟨(C:ℝ)+1,by positivity,?_⟩
  intro x t d μ hx ht ht' hd hμ Q R M s hs hQ hR hM hQlo hQhi hRhi hMhi hsHi A B D ψ N L hN hFreq hL hScale hRset hRlo hRcp hQset hQcp hQR hLq hMset c hc F J T
  let term (q r m : ℕ) : ℂ := c q r m *
    (let w := q*r*s
     if h : 0 < w ∧ Nat.Coprime 2 w ∧ m.Coprime w then
       letI : NeZero w := ⟨h.1.ne'⟩
       let a := -(ZMod.unitOfCoprime 2 h.2.1) * (ZMod.unitOfCoprime m h.2.2)⁻¹
       ((N 0*N 1*N 2/(w : ℝ)^3 : ℝ) : ℂ) *
         ∑ b ∈ T 0, ∑ d ∈ T 1, ∑ e ∈ T 2,
           (F 0 (N 0/w*b) * (F 1 (N 1/w*d) * F 2 (N 2/w*e))) *
           ∑ u : (ZMod w)ˣ, ∑ v : (ZMod w)ˣ,
             ZMod.stdAddChar ((b : ZMod w)*(u : ZMod w) + (d : ZMod w)*(v : ZMod w) +
               (↑(a*(u*v)⁻¹) : ZMod w)*(e : ZMod w))
     else 0)
  let price := x^(-κ/8)*(N 0*N 1*N 2*(M : ℝ))*(s : ℝ)^7*(J 0*(J 1*J 2))*(1+Real.log x)^254
  have hx₀ : 0<x := zero_lt_one.trans_le hx
  have hM₀ : 0<(M:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hM)
  have hs₀ : 0<(s:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hs.out)
  have hJ (i:Fin 3) : 0 < J i := by
    dsimp only [J]
    have h₀ := apply_nonneg (SchwartzMap.seminorm ℂ 0 0) (F i)
    have h₁ := apply_nonneg (SchwartzMap.seminorm ℂ 1 1) (F i)
    linarith only [h₀,h₁]
  have hlog := log_nonneg hx
  have hprice : 0 < price := by
    unfold price
    exact mul_pos
      (mul_pos (mul_pos (mul_pos (rpow_pos_of_pos hx₀ _) (mul_pos (mul_pos (mul_pos (hN 0) (hN 1)) (hN 2)) hM₀))
        (pow_pos hs₀ _)) (mul_pos (hJ 0) (mul_pos (hJ 1) (hJ 2))))
      (pow_pos (by linarith only [hlog]) _)
  obtain ⟨cut,hCut⟩ := exists_nat_ge ((∑ q∈A,∑ r∈B,∑ m∈D,‖term q r m‖)/price)
  have hmass : (∑ q∈A,∑ r∈B,∑ m∈D,‖term q r m‖)≤(cut:ℝ)*price := (div_le_iff₀ hprice).mp hCut
  have hval := Nat.find_spec (cost κ cut) x t d μ hx ht ht' hd hμ Q R M s hs hQ hR hM hQlo hQhi hRhi hMhi hsHi A B D ψ N L hN hFreq hL hScale hRset hRlo hRcp hQset hQcp hQR hLq hMset c hc hmass
  have hle : (Nat.find (cost κ cut):ℝ)≤(C:ℝ)+1 :=
    (Nat.cast_le.mpr (hC cut)).trans (le_add_of_nonneg_right zero_le_one)
  simpa only [price,mul_assoc] using hval.trans (mul_le_mul_of_nonneg_right hle hprice.le)

end ShortCompletion127

namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  (∀ κ:ℝ,0<κ→κ≤1/1000→∃ C>0,
  ∀ {x t d μ:ℝ},1≤x→1/3≤t→t≤2/5→d≤(2-t)/3-κ-t→μ≤κ+κ/100→
  ∀ (R P T:Finset ℕ)(Y Q M:ℕ),1≤Y→1≤Q→1≤M→
  (Y:ℝ)≤x^d→(Q:ℝ)≤x^t→(M:ℝ)≤x^μ→R.card≤Y→T.card≤M→
  (∀ r∈R,0<r∧r≤Y∧r≤Q∧Squarefree r)→
  (∀ q∈P,q.Prime∧q≤Q∧(Q:ℝ)/2≤(q:ℝ))→
  ∀ {H:ℝ},1≤H→H≤(Q:ℝ)^2→H≤x^(3*t+3*d+μ-1+7*(κ/1000))→
  ∀ (A B:ℤ)(w:ℕ→ℕ→ℕ→ℂ),(∀ r∈R,∀ q∈P,∀ m∈T,‖w r q m‖≤1)→
  let f:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let L(r q m:ℕ):=q.Coprime r∧m.Coprime (r*q)∧IsUnit (A:ZMod (r*q))∧IsUnit (B:ZMod (r*q));
  let W(r q m:ℕ):=@ite ℂ (L r q m) (Classical.propDecidable _) (w r q m) 0;
  let U(r q m:ℕ):=@dite (ZMod (r*q))ˣ (L r q m) (Classical.propDecidable _) (fun h=>h.2.2.1.unit/h.2.2.2.unit/ZMod.unitOfCoprime m h.2.1) (fun _=>1);
  let K(r q m h:ℕ):ℂ:=
  let n:=r*q;
  if hn:n≠0 then
  letI : NeZero n:=⟨hn⟩;
  if h.Coprime n then
  (n:ℂ)⁻¹*∑ u:(ZMod n)ˣ,∑ v:(ZMod n)ˣ,
  ZMod.stdAddChar ((u:ZMod n)+(v:ZMod n)+((U r q m:ZMod n)*(h:ZMod n))*(↑(u*v)⁻¹:ZMod n))
  else 0 else 0;
  (∑ r∈R,∑ a∈P ×ˢ T,∑ b∈P ×ˢ T,‖W r a.1 a.2*W r b.1 b.2‖*
  ‖∑ h∈Finset.Icc 0 ⌈3*H⌉₊,(f ((h:ℝ)/H):ℂ)*(K r a.1 a.2 h*star (K r b.1 b.2 h))‖)≤
  C*((Q:ℝ)*M)*x^(1-κ/3)) →
  ∀ κ:ℝ,0<κ→κ≤1/1000→∃ C:ℕ,∀ t:ℕ,Nat.find (ShortCompletion127.cost κ t)≤C

def H2 : Prop :=
  (∀ κ:ℝ,0<κ→κ≤1/1000→∃ C:ℕ,∀ t:ℕ,Nat.find (ShortCompletion127.cost κ t)≤C)→∀ κ K E e r:ℝ,0<κ→κ≤1/1000→2≤K→2≤E→0≤e→0≤r→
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
  ∀ κ:ℝ,0<κ→κ≤1/1000→∃ C>0,
  ∀ {x t d μ:ℝ},1≤x→1/3≤t→t≤2/5→d≤(2-t)/3-κ-t→μ≤κ+κ/100→
  ∀ (R P T:Finset ℕ)(Y Q M:ℕ),1≤Y→1≤Q→1≤M→
  (Y:ℝ)≤x^d→(Q:ℝ)≤x^t→(M:ℝ)≤x^μ→R.card≤Y→T.card≤M→
  (∀ r∈R,0<r∧r≤Y∧r≤Q∧Squarefree r)→
  (∀ q∈P,q.Prime∧q≤Q∧(Q:ℝ)/2≤(q:ℝ))→
  ∀ {H:ℝ},1≤H→H≤(Q:ℝ)^2→H≤x^(3*t+3*d+μ-1+7*(κ/1000))→
  ∀ (A B:ℤ)(w:ℕ→ℕ→ℕ→ℂ),(∀ r∈R,∀ q∈P,∀ m∈T,‖w r q m‖≤1)→
  let f:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let L(r q m:ℕ):=q.Coprime r∧m.Coprime (r*q)∧IsUnit (A:ZMod (r*q))∧IsUnit (B:ZMod (r*q));
  let W(r q m:ℕ):=@ite ℂ (L r q m) (Classical.propDecidable _) (w r q m) 0;
  let U(r q m:ℕ):=@dite (ZMod (r*q))ˣ (L r q m) (Classical.propDecidable _) (fun h=>h.2.2.1.unit/h.2.2.2.unit/ZMod.unitOfCoprime m h.2.1) (fun _=>1);
  let K(r q m h:ℕ):ℂ:=
  let n:=r*q;
  if hn:n≠0 then
  letI : NeZero n:=⟨hn⟩;
  if h.Coprime n then
  (n:ℂ)⁻¹*∑ u:(ZMod n)ˣ,∑ v:(ZMod n)ˣ,
  ZMod.stdAddChar ((u:ZMod n)+(v:ZMod n)+((U r q m:ZMod n)*(h:ZMod n))*(↑(u*v)⁻¹:ZMod n))
  else 0 else 0;
  (∑ r∈R,∑ a∈P ×ˢ T,∑ b∈P ×ˢ T,‖W r a.1 a.2*W r b.1 b.2‖*
  ‖∑ h∈Finset.Icc 0 ⌈3*H⌉₊,(f ((h:ℝ)/H):ℂ)*(K r a.1 a.2 h*star (K r b.1 b.2 h))‖)≤
  C*((Q:ℝ)*M)*x^(1-κ/3)

theorem main : H1 → H2 → H3 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R2_H1_R1_H1_R1.H2 :=
  by
    intro completed cellBound pairMass
    unfold H2 at cellBound
    exact cellBound (completed pairMass)

end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1
