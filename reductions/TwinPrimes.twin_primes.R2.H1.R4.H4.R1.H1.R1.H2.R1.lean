import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1
import Mathlib

open Real renaming eulerMascheroniConstant → γ
open Finset renaming Icc → I, Ioc → J
open Real renaming log → ℓ
open Real renaming exp → ξ
open ArithmeticFunction renaming vonMangoldt → ψ
open _root_.Nat renaming Prime → P
open _root_.Nat renaming Coprime → O
open _root_.Nat renaming primeFactors → pf
open _root_.Nat renaming totient → φ
open _root_.Nat renaming divisors → dv
open Filter Finset Real
open ArithmeticFunction (vonMangoldt)
open scoped Classical Topology BigOperators Interval


open scoped Classical
open InversePhase renaming rowCost → ρ, taylorCost → σ
open _root_.Nat renaming Prime → Pr
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H2_R1

/- The two applications of the delay sieve share its actual upstream estimate.
   The signed switching identity below counts each prime divisor once. -/
private theorem extra_band_conditions {x:ℝ} {q:ℕ} {p:Prop} :
    (x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧2*x<(q:ℝ)^3∧(q:ℝ)^5≤x^2∧p) ↔
    (2*x<(q:ℝ)^3∧(q:ℝ)^5≤x^2∧p) := by
  constructor
  · exact fun h => h.2.2
  · intro h
    have h₁ : x<(q:ℝ)^3 := by
      by_cases hx : 0≤x
      · linarith [h.1]
      · exact (lt_of_not_ge hx).trans_le (by positivity)
    have h₂ : (q:ℝ)^5≤(2*x)^2 := h.2.1.trans (by nlinarith [sq_nonneg x])
    exact ⟨h₁,h₂,h⟩

private theorem signed_pay {a b c t v:ℝ} (h:2*a+c=2*b+t) (g:t≤2*v) :
    a≤b-c/2+v := by linarith only [h,g]

private theorem push_bound (Q:Finset ℕ)(B:(ℝ×ℝ)→Finset ℕ)(a b c:ℕ→ℝ)(k:ℝ)
    (hs:∀ n,a n≤b n+k*c n) (T:List (ℝ×ℝ)) :
    let F(h:ℕ→ℝ):=∑q∈Q,T.foldr (fun p g n=>∑r∈B p,g (n*r)) h q
    F a≤F b+k*F c := by
  intro F
  let L(T:List (ℝ×ℝ))(h:ℕ→ℝ) := T.foldr (fun p g n=>∑r∈B p,g (n*r)) h
  have H : ∀ T n,L T a n≤L T b n+k*L T c n := by
    intro T
    induction T with
    | nil => exact hs
    | cons p T ih =>
      intro n
      change (∑r∈B p,L T a (n*r))≤(∑r∈B p,L T b (n*r))+k*(∑r∈B p,L T c (n*r))
      rw [Finset.mul_sum,←Finset.sum_add_distrib]
      exact sum_le_sum fun r _ => ih (n*r)
  change (∑q∈Q,L T a q)≤(∑q∈Q,L T b q)+k*(∑q∈Q,L T c q)
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  exact sum_le_sum fun q _ => H T q

private theorem sum_pos_fold (Q:Finset ℕ)(B:(ℝ×ℝ)→Finset ℕ)(T:List (ℝ×ℝ)) :
    0≤∑q∈Q,T.foldr (fun p g n=>∑r∈B p,g (n*r)) (fun m:ℕ=>1/(m:ℝ)) q := by
  have h : ∀ T:List (ℝ×ℝ),∀ n:ℕ,0≤T.foldr (fun p g n=>∑r∈B p,g (n*r)) (fun m:ℕ=>1/(m:ℝ)) n := by
    intro T
    induction T with
    | nil => intro n; dsimp only [List.foldr_nil]; positivity
    | cons p T ih => intro n; exact sum_nonneg fun r _ => ih (n*r)
  exact sum_nonneg fun q _ => h T q

private theorem excess_le (k:ℕ) : (k:ℝ)-2 ≤ ((k-2:ℕ):ℝ) := by
  by_cases hk : 2≤k
  · rw [Nat.cast_sub hk] <;> norm_num
  · have z : (k:ℝ)≤2 := by exact_mod_cast (show k≤2 by omega)
    have z' : 0≤((k-2:ℕ):ℝ) := by positivity
    linarith only [z,z']

private theorem signed_point (o d g:Prop) [Decidable o] [Decidable d] [Decidable g] (k:ℕ) :
    (if o then (if d then 0 else (k:ℝ)-2) else 0) ≤
    (if o∧¬g then ((k-2:ℕ):ℝ) else 0)+(if o∧g then ((k-2:ℕ):ℝ) else 0) := by
  have h := excess_le k
  have hp : 0≤((k-2:ℕ):ℝ) := by positivity
  by_cases a:o <;> by_cases b:d <;> by_cases c:g <;>
    simp only [a,b,c,not_true_eq_false,not_false_eq_true,and_true,and_false,true_and,false_and,
      if_true,if_false,zero_add,add_zero] <;> first | exact h | exact hp | exact le_rfl

private theorem collect {α β:Type*} (I:Finset α) (D:Finset β)
    (a b e:α→ℝ) (c:β→α→ℝ)
    (h:∀i∈I,2*a i+(∑q∈D,c q i)=2*b i+e i) :
    2*(∑i∈I,a i)+(∑q∈D,∑i∈I,c q i)=2*(∑i∈I,b i)+(∑i∈I,e i) := by
  calc
    _ = ∑i∈I,(2*a i+∑q∈D,c q i) := by
      rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_comm (s := D) (t := I)]
    _ = ∑i∈I,(2*b i+e i) := Finset.sum_congr rfl h
    _ = _ := by rw [Finset.sum_add_distrib,Finset.mul_sum]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem signed_identity :
  ∀(Q P U W:Finset ℕ)(T:List (ℝ×ℝ))(G:(ℝ×ℝ)→Finset ℕ),W⊆U→(∀p∈U,p.Prime)→
 let F(h:ℕ→ℝ):=∑q∈Q,T.foldr (fun p g n=>∑r∈G p,g (n*r)) h q
 let C (S:Finset ℕ)(k:ℕ):=F fun n=>∑p∈P with n*k∣p+2,if O ((p+2)/(n*k)) (S.prod id) then (1:ℝ) else 0
 let X:=F fun n=>∑p∈P with n∣p+2,let m:=(p+2)/n; let k:=((U\W).filter fun q=>q∣m).card; if O m (W.prod id) then (if O m (U.prod id) then 0 else (k:ℝ)-2) else 0
 2*C U 1+(∑q∈U\W,C W q)=2*C W 1+X := by
  classical
  let cut (U:Finset ℕ) (k n m:ℕ):ℝ :=
    if n*k∣m then if (m/(n*k)).Coprime (U.prod id) then 1 else 0 else 0

  let extra (U W:Finset ℕ) (n m:ℕ):ℝ := if n∣m then
    if (m/n).Coprime (W.prod id) then (if (m/n).Coprime (U.prod id) then 0 else (((U\W).filter fun q=>q∣m/n).card:ℝ)-2) else 0 else 0

  have cell (U W:Finset ℕ) (hu:W⊆U) (hp:∀ p∈U,Nat.Prime p)
      (n m:ℕ) (hm : 0 < m) :
      2*cut U 1 n m+(∑q∈U\W,cut W q n m)=2*cut W 1 n m+extra U W n m := by
    classical
    by_cases hn:n∣m
    · have hnpos : 0<n := Nat.pos_of_dvd_of_pos hn hm
      obtain ⟨v,rfl⟩ := hn
      let D:=U\W
      let K:=D.filter fun p=>p∣v
      have hcop (p:ℕ)(h:p∈D) : p.Coprime (W.prod id) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro q hq
        change p.Coprime q
        apply (hp p (Finset.mem_sdiff.mp h).1).coprime_iff_not_dvd.mpr
        intro hd
        have eq: p=q := (Nat.prime_dvd_prime_iff_eq (hp p (Finset.mem_sdiff.mp h).1) (hp q (hu hq))).mp hd
        exact (Finset.mem_sdiff.mp h).2 (eq.symm ▸ hq)
      have hc (q:ℕ)(hq:q∈D) :
          cut W q n (n*v) = if q∣v ∧ v.Coprime (W.prod id) then 1 else 0 := by
        have HD : n*q∣n*v ↔ q∣v :=
          ⟨Nat.dvd_of_mul_dvd_mul_left hnpos,Nat.mul_dvd_mul_left n⟩
        have hv : n*v/(n*q)=v/q := by rw [←Nat.div_div_eq_div_mul,Nat.mul_div_cancel_left _ hnpos]
        by_cases hqv:q∣v
        · have eqc : v.Coprime (W.prod id) ↔ (v/q).Coprime (W.prod id) := by
            constructor
            · intro hv;exact hv.coprime_div_left hqv
            · intro h
              have h' := (Nat.coprime_mul_iff_left.mpr ⟨hcop q hq,h⟩)
              rwa [Nat.mul_div_cancel' hqv] at h'
          unfold cut
          rw [if_pos (HD.mpr hqv),hv]
          by_cases h : v.Coprime (W.prod id)
          · exact (if_pos (eqc.mp h)).trans (if_pos ⟨hqv,h⟩).symm
          · exact (if_neg (fun hp => h (eqc.mpr hp))).trans (if_neg (fun hhv => h hhv.2)).symm
        · simp [cut,HD,hqv]
      have hsum : (∑q∈D,cut W q n (n*v)) =
          if v.Coprime (W.prod id) then (K.card:ℝ) else 0 := by
        by_cases hw : v.Coprime (W.prod id)
        · rw [if_pos hw]
          calc
            _ = ∑ q∈D,(if q∣v then (1:ℝ) else 0) := by
              apply Finset.sum_congr rfl
              intro q hq
              rw [hc q hq]
              by_cases h : q∣v
              · exact (if_pos ⟨h,hw⟩).trans (if_pos h).symm
              · exact (if_neg (fun hp => h hp.1)).trans (if_neg h).symm
            _ = (K.card:ℝ) := by
              unfold K
              rw [← Finset.sum_filter]
              simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
        · rw [if_neg hw]
          refine Finset.sum_eq_zero ?_
          intro q hq
          exact (hc q hq).trans (if_neg (fun h => hw h.2))
      change 2*cut U 1 n (n*v)+(∑q∈D,cut W q n (n*v))=2*cut W 1 n (n*v)+extra U W n (n*v)
      have hdiv : n*v/n=v := Nat.mul_div_cancel_left _ hnpos
      have hdvd : n∣n*v := dvd_mul_right n v
      have hcut (C:Finset ℕ) : cut C 1 n (n*v) = if v.Coprime (C.prod id) then 1 else 0 := by
        unfold cut
        rw [mul_one,if_pos hdvd,hdiv]
      have hExtra : extra U W n (n*v) =
          if v.Coprime (W.prod id) then (if v.Coprime (U.prod id) then 0 else (K.card:ℝ)-2) else 0 := by
        unfold extra
        rw [if_pos hdvd,hdiv]
      rw [hcut U,hcut W,hExtra,hsum]
      by_cases hv : v.Coprime (U.prod id)
      · have hw : v.Coprime (W.prod id) := Nat.coprime_prod_right_iff.mpr
            fun q hq=>Nat.coprime_prod_right_iff.mp hv q (hu hq)
        have he : K=∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro q hq
          obtain ⟨hd,hv'⟩:=Finset.mem_filter.mp hq
          have huq := (Finset.mem_sdiff.mp hd).1
          have hqcop:q.Coprime v := (Nat.coprime_prod_right_iff.mp hv q huq).symm
          exact (hp q huq).coprime_iff_not_dvd.mp hqcop hv'
        simp only [if_pos hv,if_pos hw,he,Finset.card_empty,Nat.cast_zero,add_zero]
      · by_cases hw : v.Coprime (W.prod id)
        · simp only [if_neg hv,if_pos hw] <;> ring
        · simp only [if_neg hv,if_neg hw] <;> ring
    · have hq (q:ℕ) : ¬n*q∣m := fun h=>hn (dvd_trans (dvd_mul_right n q) h)
      simp [cut,extra,hn,hq]

  let nested (B:(ℝ×ℝ)→Finset ℕ) (T:List (ℝ×ℝ)) (f:ℕ→ℝ) : ℕ→ℝ :=
    T.foldr (fun p g n=>∑r∈B p,g (n*r)) f

  have fold_pay (B:(ℝ×ℝ)→Finset ℕ) (D:Finset ℕ)
      (a b e:ℕ→ℝ)(c:ℕ→ℕ→ℝ)
      (h:∀n,2*a n+(∑q∈D,c q n)=2*b n+e n) :
      ∀ (T:List (ℝ×ℝ)) n,
        2*nested B T a n+(∑q∈D,nested B T (c q) n)=2*nested B T b n+nested B T e n := by
    intro T
    induction T with
    | nil => exact h
    | cons p T ih => intro n;exact collect (B p) D _ _ _ _ (fun r _=>ih (n*r))

  intro Q P U W T G hsub hp
  try dsimp only
  let a (n:ℕ):=∑p∈P,cut U 1 n (p+2)
  let b (n:ℕ):=∑p∈P,cut W 1 n (p+2)
  let c (q n:ℕ):=∑p∈P,cut W q n (p+2)
  let e (n:ℕ):=∑p∈P,extra U W n (p+2)
  have hb (n:ℕ) : 2*a n+(∑q∈U\W,c q n)=2*b n+e n :=
    collect P _ _ _ _ _ fun p _=>cell U W hsub hp n (p+2) (by omega)
  have h:=collect Q (U\W) _ _ _ _ (fun q _=>fold_pay G _ a b e c hb T q)
  simpa only [a,b,c,e,cut,extra,nested,Finset.sum_filter] using h

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem volume_payment :
  ((let A(b:Bool):ℝ:=if b then 0 else 2*exp eulerMascheroniConstant
   let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>A b) (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1))
   let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s
   (∀ b s,1≤ s→0≤G b s)∧∃ C>0,∀ S:BoundingSieve,
   let P:=S.prodPrimes.primeFactors
   ∀ K:ℝ,2≤K→(∀ x y:ℝ,2≤x→x≤y→
    (∏ p∈P.filter (fun p:ℕ=>x≤(p:ℝ)∧(p:ℝ)<y),(1-S.nu p)⁻¹)≤log y/log x*(1+K/log x))→
   ∀ D z:ℝ,1<D→1<z→z≤D→(∀ p∈P,(p:ℝ)<z)→
   let t:=log (⌈D⌉₊:ℝ)
   let s:=t/log z
   2≤ s→s^13≤t→exp 1≤t→∀ b:Bool,
   let V:=∏ p∈P,(1-S.nu p)
   let E:=exp (sqrt K)*t^(-(1/3:ℝ))
   |(∑ u∈P.powerset,
    (if ((u.prod id:ℕ):ℝ)<D∧(∀ p∈u,let v:=u.filter (p≤·);
     v.card%2=(if b then 1 else 0)→((v.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
     then (-1:ℝ)^u.card else 0)*∏ p∈u,S.nu p)-V|≤V*min (G b s+C*exp (-s)*E) (C*exp (-s)*(1+E)))) →
  ((∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)≤N)→
  (let A(b:Bool):ℝ:=if b then 0 else 2*ξ γ; let U:ℕ → Bool → ℝ → ℝ:=Nat.rec (fun b _=>A b) (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1)); let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s;(∀ b s,1 ≤ s → 0 ≤ G b s) ∧ ∃ C>0,∀ S:BoundingSieve,let P : Finset ℕ := pf S.prodPrimes;∀ K:ℝ,2 ≤ K → (∀ x y:ℝ,2 ≤ x → x ≤ y → (∏p∈P.filter (fun p : ℕ => x ≤ (p : ℝ) ∧ (p : ℝ) < y),(1-S.nu p)⁻¹) ≤ ℓ y/ℓ x*(1+K/ℓ x)) → ∀ D z:ℝ,1 < D → 1 < z → z ≤ D → (∀ p ∈ P, (p : ℝ) < z) → let t:=ℓ ↑⌈D⌉₊; let s:=t/ℓ z;2 ≤ s → s^13 ≤ t → ξ 1 ≤ t → ∀ b:Bool,let V:=∏p∈P,(1-S.nu p); let E:=ξ (√K)*t^(-(1/3:ℝ));|(∑u∈P.powerset,(if ↑(u.prod id) < D ∧ (∀ p∈u,let v:=u.filter (p ≤ ·);v.card%2=(if b then 1 else 0) → ↑(v.prod id)*(p:ℝ)^2 < D) then (-1:ℝ)^u.card else 0)*∏p∈u,S.nu p)-V| ≤ V*min (G b s+C*ξ (-s)*E) (C*ξ (-s)*(1+E))) → let C:=(∏' p:ℕ,if P p ∧ 2 < p then (1:ℝ)-1/(↑p-1)^2 else 1);(∃ M K:ℝ,0<K ∧ ∀ n:ℕ,2 ≤ n → let P:=(J 0 n).filter P;|(∑p∈P,(1:ℝ)/p)-(ℓ (ℓ n)+M)| ≤ K/ℓ n ∧ ∃ E:ℝ,|E| ≤ K/ℓ n ∧ (∏p∈P,(1-(1:ℝ)/p))=ξ (-γ)*ξ E/ℓ n) → 1/2 ≤ C → (∀ t < (1/2:ℝ),∀ A ≥ (1:ℝ),∃ C>(0:ℝ),∀{x:ℝ},3 ≤ x → (∑q∈I 1 ⌊x^t⌋₊,⨆a:(ZMod q)ˣ,⨆y:Fin (⌊x⌋₊+1),|(∑n∈I 1 y.val,if (a:ZMod q)=n then ψ n else 0)-(∑n∈I 1 y.val,ψ n)/↑(φ q)|) ≤ C*(x/(ℓ x)^A)) → ∀ a b:ℝ,1/3 ≤ a → a<b → b ≤ 2/5-1/100000000 → b-a ≤ 1/100000000 → let d:=(2-4*a)/3-1/1000000; let Z(x:ℝ):=J ⌊x⌋₊ ⌊2*x⌋₊; let Q(x:ℝ):=(I 0 ⌊2*x+2⌋₊).filter fun q:ℕ=>let v:ℝ:=q; let t:=ℓ v/ℓ x;P q ∧ x < v^3 ∧ v^5 ≤ (2*x)^2 ∧ 2*x < v^3 ∧ v^5 ≤ x^2 ∧ a < t ∧ t ≤ b; let E:=List (ℝ×ℝ); let L(T:E):=d-(T.map Prod.snd).sum; let A(T:E):=T.length ≤ 160 ∧ 1/(8*2^T.length) ≤ L T ∧ (∀ p∈T,1/2^170 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2-p.1 ≤ 1/2^200) ∧ ∀ S p R,T=S++(p::R) → 2*p.2 ≤ L S; let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p=>P p ∧ 2 < p ∧ ↑p < z; let F(T:E)(x:ℝ)(h:ℕ → ℝ):=∑q∈Q x,T.foldr (fun p g n=>∑r∈B (x^p.2)\B (x^p.1),g (n*r)) h q; let M(T:E)(x:ℝ):=4*C*(x/(ℓ x)^2)/L T*F T x (fun q=>1/↑q);∀ T,A T → ∀ s S:ℝ,9/4 ≤ s → s ≤ S → S ≤ 4 → ∀ t>(0:ℝ),∀ e>(0:ℝ),∀ᶠ x:ℝ in atTop,let R:=B (x^(L T/s))\B (x^(L T/S)); let K(J:Finset ℕ):=F T x fun n=>(({n}×ˢ(R×ˢ(R×ˢ(R×ˢ I 1 (⌊2*x⌋₊+2))))).filter fun ⟨d,a,b,c,k⟩=>a<b ∧ b<c ∧ (∀ p∈pf k,b ≤ p) ∧ d*(a*b*c*k)-2∈J).card;K ((Z x).filter P) ≤ K (Z x)*((4*C+t)/((44/75-2/1000000)*ℓ x))+e*M T x) → 
  (((let A(b:Bool):ℝ:=if b then 0 else 2*exp eulerMascheroniConstant
  let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>A b) (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1))
  let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s
  (∀ b s,1≤ s→0≤G b s)∧∃ C>0,∀ S:BoundingSieve,
  let P:=S.prodPrimes.primeFactors
  ∀ K:ℝ,2≤K→(∀ x y:ℝ,2≤x→x≤y→
  (∏ p∈P.filter (fun p:ℕ=>x≤(p:ℝ)∧(p:ℝ)<y),(1-S.nu p)⁻¹)≤log y/log x*(1+K/log x))→
  ∀ D z:ℝ,1<D→1<z→z≤D→(∀ p∈P,(p:ℝ)<z)→
  let t:=log (⌈D⌉₊:ℝ)
  let s:=t/log z
  2≤ s→s^13≤t→exp 1≤t→∀ b:Bool,
  let V:=∏ p∈P,(1-S.nu p)
  let E:=exp (sqrt K)*t^(-(1/3:ℝ))
  |(∑ u∈P.powerset,
  (if ((u.prod id:ℕ):ℝ)<D∧(∀ p∈u,let v:=u.filter (p≤·);
  v.card%2=(if b then 1 else 0)→((v.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
  then (-1:ℝ)^u.card else 0)*∏ p∈u,S.nu p)-V|≤V*min (G b s+C*exp (-s)*E) (C*exp (-s)*(1+E))))→(∃ M K:ℝ,0<K∧∀ n:ℕ,2≤n→ let P:=(J 0 n).filter P
  |(∑ p∈P,(1:ℝ)/p)-(ℓ (ℓ n)+M)|≤K/ℓ n∧ ∃ E:ℝ,|E|≤K/ℓ n∧(∏ p∈P,(1-(1:ℝ)/p))=ξ (-γ)*ξ E/ℓ n)→1/2≤(∏' p:ℕ,if Nat.Prime p∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)→let J (b:Bool):=if b then 0 else 2*ξ γ
  let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>J b) (fun _ f b s=>J b+∫ t in (2:ℝ)..max 2 s,f (!b) (t-1)/max 1 (t-1))
  let V (b:Bool)(t:ℝ):=ξ (-γ)*(U ⌈t⌉₊ b t/t)
  ∀α η:ℝ,0<α→α<1→0<η→∃M≥(2:ℝ),∀A B y:ℝ,0≤A→B/3≤B-A→M≤y→y≤B→let P:=((range (⌊y⌋₊+1)).filter Nat.Prime).filter fun p:ℕ=>(p:ℝ)<y;((Ioc ⌊A⌋₊ ⌊B⌋₊).filter (fun n=>n.Coprime (P.prod id))).card≤(B-A)/ℓ y*(V false (α*ℓ B/ℓ y)+η)) →
  ((∃ M K:ℝ,0<K∧∀ n:ℕ,2≤n→ let P:=(J 0 n).filter P
  |(∑ p∈P,(1:ℝ)/p)-(ℓ (ℓ n)+M)|≤K/ℓ n∧ ∃ E:ℝ,|E|≤K/ℓ n∧(∏ p∈P,(1-(1:ℝ)/p))=ξ (-γ)*ξ E/ℓ n)→1/2≤(∏' p:ℕ,if Nat.Prime p∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)→let J (b:Bool):=if b then 0 else 2*ξ γ
  let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>J b) (fun _ f b s=>J b+∫ t in (2:ℝ)..max 2 s,f (!b) (t-1)/max 1 (t-1))
  let V (b:Bool)(t:ℝ):=ξ (-γ)*(U ⌈t⌉₊ b t/t)
  (∀α η:ℝ,0<α→α<1→0<η→∃M≥(2:ℝ),∀A B y:ℝ,0≤A→B/3≤B-A→M≤y→y≤B→let P:=((range (⌊y⌋₊+1)).filter Nat.Prime).filter fun p:ℕ=>(p:ℝ)<y;((Ioc ⌊A⌋₊ ⌊B⌋₊).filter (fun n=>n.Coprime (P.prod id))).card≤(B-A)/ℓ y*(V false (α*ℓ B/ℓ y)+η))→
  ∀ a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→let d:=(2-4*a)/3-1/1000000
  let Q(x:ℝ):=(Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<ℓ (q:ℝ)/ℓ x∧ℓ (q:ℝ)/ℓ x≤b)
  let E:=List (ℝ×ℝ);let L(T:E):=d-(T.map Prod.snd).sum
  let A(T:E):=T.length≤160∧1/(8*2^T.length)≤L T∧(∀ p∈T,1/2^170≤p.1∧p.1≤p.2∧p.2-p.1≤1/2^200)∧∀ S p R,T=S++(p::R)→2*p.2≤L S
  let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p:ℕ=>p.Prime∧2<p∧↑p<z
  let F(T:E)(x:ℝ)(h:ℕ→ℝ):=∑ q∈Q x,T.foldr (fun p g n=>∑ r∈B (x^p.2)\B (x^p.1),g (n*r)) h q
  let C:ℝ:=(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)
  let M (T:E)(x:ℝ):=4*C*(x/(ℓ x)^2)/L T*F T x (fun q=>1/(q:ℝ))
  ∀ T,A T→∀ s S:ℝ,9/4≤ s→s≤ S→S≤4→∀ e>(0:ℝ),∃ t>(0:ℝ),∀ᶠ x:ℝ in atTop,let w:=x^(L T/S);let z:=x^(L T/s);let H:=S/s
  let G (i:ℕ):=1+(H-1)*i/32
  let R:=B z\B w
  (F T x fun n=>(({n}×ˢ(R×ˢ(R×ˢ(R×ˢ Icc 1 (⌊2*x⌋₊+2))))).filter fun ⟨d,a,b,c,k⟩=>a<b∧b<c∧(∀p∈k.primeFactors,b≤p)∧d*(a*b*c*k)-2∈(Ioc ⌊x⌋₊ ⌊2*x⌋₊)).card)*((4*C+t)/((44/75-2/1000000)*ℓ x))≤2*((S/(2*(44/75-2/1000000))*(∑ i∈range 32,V false (9999/10000*((3*s-1)*H/G (i+1)-2))*(∫ v in G i..G (i+1),ℓ v*ℓ (H/v)/v^2))+e)*M T x)) →
  ((∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)≤N)→
  (∃ M K:ℝ,0<K∧∀ n:ℕ,2≤n→ let P:=(J 0 n).filter P
  |(∑ p∈P,(1:ℝ)/p)-(ℓ (ℓ n)+M)|≤K/ℓ n∧ ∃ E:ℝ,|E|≤K/ℓ n∧(∏ p∈P,(1-(1:ℝ)/p))=ξ (-γ)*ξ E/ℓ n)→1/2≤(∏' p:ℕ,if Nat.Prime p∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)→(∀ t<(1/2:ℝ),∀ A≥(1:ℝ),∃ C>(0:ℝ),∀ {x:ℝ},3≤x→(∑ q∈I 1 ⌊x^t⌋₊,⨆ a:(ZMod q)ˣ,⨆ y:Fin (⌊x⌋₊+1),|(∑ n∈I 1 y.val,if (a:ZMod q)=n then ψ n else 0)-(∑ n∈I 1 y.val,ψ n)/↑(φ q)|)≤C*(x/(ℓ x)^A))→
  ∀ a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→let d:=(2-4*a)/3-1/1000000
  let P(x:ℝ):=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime;let Q(x:ℝ):=(Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<ℓ (q:ℝ)/ℓ x∧ℓ (q:ℝ)/ℓ x≤b)
  let E:=List (ℝ×ℝ);let L(T:E):=d-(T.map Prod.snd).sum
  let A(T:E):=T.length≤160∧1/(8*2^T.length)≤L T∧(∀ p∈T,1/2^170≤p.1∧p.1≤p.2∧p.2-p.1≤1/2^200)∧∀ S p R,T=S++(p::R)→2*p.2≤L S
  let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p:ℕ=>p.Prime∧2<p∧↑p<z
  let F(T:E)(x:ℝ)(h:ℕ→ℝ):=∑ q∈Q x,T.foldr (fun p g n=>∑ r∈B (x^p.2)\B (x^p.1),g (n*r)) h q
  let M (T:E)(x:ℝ):=4*(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)*(x/(ℓ x)^2)/L T*F T x (fun q=>1/(q:ℝ))
  let J (b:Bool):=if b then 0 else 2*ξ γ
  let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>J b) (fun _ f b s=>J b+∫ t in (2:ℝ)..max 2 s,f (!b) (t-1)/max 1 (t-1))
  let V (b:Bool)(t:ℝ):=ξ (-γ)*(U ⌈t⌉₊ b t/t)
  ∀ T,A T→∀ s S:ℝ,9/4≤ s→s≤ S→S≤4→∀ e>(0:ℝ),∀ᶠ x:ℝ in atTop,let w:=x^(L T/S);let z:=x^(L T/s);let H:=S/s
  let G (i:ℕ):=1+(H-1)*i/32
  let R:=B z\B w
  (F T x fun n=>(({n}×ˢ(R×ˢ(R×ˢ(R×ˢ Icc 1 (⌊2*x⌋₊+2))))).filter fun ⟨d,a,b,c,k⟩=>a<b∧b<c∧(∀p∈k.primeFactors,b≤p)∧d*(a*b*c*k)-2∈P x).card)≤2*((S/(2*(44/75-2/1000000))*(∑ i∈range 32,V false (9999/10000*((3*s-1)*H/G (i+1)-2))*(∫ v in G i..G (i+1),ℓ v*ℓ (H/v)/v^2))+e)*M T x)) := by
  classical
  intro rosser physical cofactor angular hRows
  have upper := physical hRows rosser
  have volume : ((∃ M K:ℝ,0<K∧∀ n:ℕ,2≤n→ let P:=(J 0 n).filter P
  |(∑ p∈P,(1:ℝ)/p)-(ℓ (ℓ n)+M)|≤K/ℓ n∧ ∃ E:ℝ,|E|≤K/ℓ n∧(∏ p∈P,(1-(1:ℝ)/p))=ξ (-γ)*ξ E/ℓ n)→1/2≤(∏' p:ℕ,if Nat.Prime p∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)→(∀ t<(1/2:ℝ),∀ A≥(1:ℝ),∃ C>(0:ℝ),∀ {x:ℝ},3≤x→(∑ q∈I 1 ⌊x^t⌋₊,⨆ a:(ZMod q)ˣ,⨆ y:Fin (⌊x⌋₊+1),|(∑ n∈I 1 y.val,if (a:ZMod q)=n then ψ n else 0)-(∑ n∈I 1 y.val,ψ n)/↑(φ q)|)≤C*(x/(ℓ x)^A))→
  ∀ a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→let d:=(2-4*a)/3-1/1000000
  let P(x:ℝ):=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime;let Q(x:ℝ):=(Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<ℓ (q:ℝ)/ℓ x∧ℓ (q:ℝ)/ℓ x≤b)
  let E:=List (ℝ×ℝ);let L(T:E):=d-(T.map Prod.snd).sum
  let A(T:E):=T.length≤160∧1/(8*2^T.length)≤L T∧(∀ p∈T,1/2^170≤p.1∧p.1≤p.2∧p.2-p.1≤1/2^200)∧∀ S p R,T=S++(p::R)→2*p.2≤L S
  let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p:ℕ=>p.Prime∧2<p∧↑p<z
  let F(T:E)(x:ℝ)(h:ℕ→ℝ):=∑ q∈Q x,T.foldr (fun p g n=>∑ r∈B (x^p.2)\B (x^p.1),g (n*r)) h q
  let C:ℝ:=(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)
  let M (T:E)(x:ℝ):=4*C*(x/(ℓ x)^2)/L T*F T x (fun q=>1/(q:ℝ))
  let J (b:Bool):=if b then 0 else 2*ξ γ
  let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>J b) (fun _ f b s=>J b+∫ t in (2:ℝ)..max 2 s,f (!b) (t-1)/max 1 (t-1))
  let V (b:Bool)(t:ℝ):=ξ (-γ)*(U ⌈t⌉₊ b t/t)
  ∀ T,A T→∀ s S:ℝ,9/4≤ s→s≤ S→S≤4→∀ e>(0:ℝ),∃ t>(0:ℝ),∀ᶠ x:ℝ in atTop,let w:=x^(L T/S);let z:=x^(L T/s);let H:=S/s
  let G (i:ℕ):=1+(H-1)*i/32
  let R:=B z\B w
  (F T x fun n=>(({n}×ˢ(R×ˢ(R×ˢ(R×ˢ Icc 1 (⌊2*x⌋₊+2))))).filter fun ⟨d,a,b,c,k⟩=>a<b∧b<c∧(∀p∈k.primeFactors,b≤p)∧d*(a*b*c*k)-2∈(Ioc ⌊x⌋₊ ⌊2*x⌋₊)).card)*((4*C+t)/((44/75-2/1000000)*ℓ x))≤2*((S/(2*(44/75-2/1000000))*(∑ i∈range 32,V false (9999/10000*((3*s-1)*H/G (i+1)-2))*(∫ v in G i..G (i+1),ℓ v*ℓ (H/v)/v^2))+e)*M T x)) := by
    intro mr hz _
    exact angular mr hz (cofactor rosser mr hz)
  try dsimp only
  intro mr hz bv a b ha hab hb hn
  try dsimp only
  intro T hT s S hs hsS hS e he
  obtain ⟨t,ht,hv⟩:=volume mr hz bv a b ha hab hb hn T hT s S hs hsS hS (e/2) (half_pos he)
  have hp:=upper mr hz bv a b ha hab hb hn T hT s S hs hsS hS t ht e he
  filter_upwards [hp,hv] with x h v
  calc
    _ ≤ _ := h
    _ ≤ _ := add_le_add v le_rfl
    _ = _ := by ring


set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem excess_payment :
  (∀ u>(0:ℝ),∀ e>(0:ℝ),∀ᶠ x:ℝ in atTop,∀ w z:ℝ,x^u≤w→∀ n:ℕ,
  let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p:ℕ=>Nat.Prime p∧2<p∧↑p<z
  let W:=B w
  let y:=x^(u/2)
  (∑p∈(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime with n∣p+2,let m:=(p+2)/n;
   if O m (W.prod id)∧(∃ r:ℕ,y<r∧r^2∣m) then ((((B z\W).filter fun q=>q∣m).card-2:ℕ):ℝ) else 0)
  ≤(e*(x/(log x)^2))*(1/(n:ℝ))) →
  (∀ x w z y:ℝ,2≤x→3≤w→y<w→∀ n:ℕ,
 let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p:ℕ=>Nat.Prime p∧2<p∧↑p<z
 let W:=B w;let R:=B z\W;let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
 (∑p∈P with n∣p+2,let m:=(p+2)/n;if O m (W.prod id)∧¬(∃r:ℕ,y<r∧r^2∣m) then (((R.filter fun q=>q∣m).card-2:ℕ):ℝ) else 0)≤(({n}×ˢ(R×ˢ(R×ˢ(R×ˢ Icc 1 (⌊2*x⌋₊+2))))).filter fun ⟨d,a,b,c,k⟩=>a<b∧b<c∧(∀p∈k.primeFactors,b≤p)∧d*(a*b*c*k)-2∈P).card) →
  ((∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)≤N)→
  (∃ M K:ℝ,0<K∧∀ n:ℕ,2≤n→ let P:=(J 0 n).filter P
  |(∑ p∈P,(1:ℝ)/p)-(ℓ (ℓ n)+M)|≤K/ℓ n∧ ∃ E:ℝ,|E|≤K/ℓ n∧(∏ p∈P,(1-(1:ℝ)/p))=ξ (-γ)*ξ E/ℓ n)→1/2≤(∏' p:ℕ,if Nat.Prime p∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)→(∀ t<(1/2:ℝ),∀ A≥(1:ℝ),∃ C>(0:ℝ),∀ {x:ℝ},3≤x→(∑ q∈I 1 ⌊x^t⌋₊,⨆ a:(ZMod q)ˣ,⨆ y:Fin (⌊x⌋₊+1),|(∑ n∈I 1 y.val,if (a:ZMod q)=n then ψ n else 0)-(∑ n∈I 1 y.val,ψ n)/↑(φ q)|)≤C*(x/(ℓ x)^A))→
  ∀ a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→let d:=(2-4*a)/3-1/1000000
  let P(x:ℝ):=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime;let Q(x:ℝ):=(Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<ℓ (q:ℝ)/ℓ x∧ℓ (q:ℝ)/ℓ x≤b)
  let E:=List (ℝ×ℝ);let L(T:E):=d-(T.map Prod.snd).sum
  let A(T:E):=T.length≤160∧1/(8*2^T.length)≤L T∧(∀ p∈T,1/2^170≤p.1∧p.1≤p.2∧p.2-p.1≤1/2^200)∧∀ S p R,T=S++(p::R)→2*p.2≤L S
  let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p:ℕ=>p.Prime∧2<p∧↑p<z
  let F(T:E)(x:ℝ)(h:ℕ→ℝ):=∑ q∈Q x,T.foldr (fun p g n=>∑ r∈B (x^p.2)\B (x^p.1),g (n*r)) h q
  let M (T:E)(x:ℝ):=4*(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)*(x/(ℓ x)^2)/L T*F T x (fun q=>1/(q:ℝ))
  let J (b:Bool):=if b then 0 else 2*ξ γ
  let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>J b) (fun _ f b s=>J b+∫ t in (2:ℝ)..max 2 s,f (!b) (t-1)/max 1 (t-1))
  let V (b:Bool)(t:ℝ):=ξ (-γ)*(U ⌈t⌉₊ b t/t)
  ∀ T,A T→∀ s S:ℝ,9/4≤ s→s≤ S→S≤4→∀ e>(0:ℝ),∀ᶠ x:ℝ in atTop,let w:=x^(L T/S);let z:=x^(L T/s);let H:=S/s
  let G (i:ℕ):=1+(H-1)*i/32
  let R:=B z\B w
  (F T x fun n=>(({n}×ˢ(R×ˢ(R×ˢ(R×ˢ Icc 1 (⌊2*x⌋₊+2))))).filter fun ⟨d,a,b,c,k⟩=>a<b∧b<c∧(∀p∈k.primeFactors,b≤p)∧d*(a*b*c*k)-2∈P x).card)≤2*((S/(2*(44/75-2/1000000))*(∑ i∈range 32,V false (9999/10000*((3*s-1)*H/G (i+1)-2))*(∫ v in G i..G (i+1),ℓ v*ℓ (H/v)/v^2))+e)*M T x)) →
  ((∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)≤N)→
  (∃ M K:ℝ,0<K∧∀ n:ℕ,2≤n→ let P:=(J 0 n).filter P
  |(∑ p∈P,(1:ℝ)/p)-(ℓ (ℓ n)+M)|≤K/ℓ n∧ ∃ E:ℝ,|E|≤K/ℓ n∧(∏ p∈P,(1-(1:ℝ)/p))=ξ (-γ)*ξ E/ℓ n)→1/2≤(∏' p:ℕ,if Nat.Prime p∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)→(∀ t<(1/2:ℝ),∀ A≥(1:ℝ),∃ C>(0:ℝ),∀ {x:ℝ},3≤x→(∑ q∈I 1 ⌊x^t⌋₊,⨆ a:(ZMod q)ˣ,⨆ y:Fin (⌊x⌋₊+1),|(∑ n∈I 1 y.val,if (a:ZMod q)=n then ψ n else 0)-(∑ n∈I 1 y.val,ψ n)/↑(φ q)|)≤C*(x/(ℓ x)^A))→
  ∀ a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→let d:=(2-4*a)/3-1/1000000
  let P(x:ℝ):=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime;let Q(x:ℝ):=(Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<ℓ (q:ℝ)/ℓ x∧ℓ (q:ℝ)/ℓ x≤b)
  let E:=List (ℝ×ℝ);let L(T:E):=d-(T.map Prod.snd).sum
  let A(T:E):=T.length≤160∧1/(8*2^T.length)≤L T∧(∀ p∈T,1/2^170≤p.1∧p.1≤p.2∧p.2-p.1≤1/2^200)∧∀ S p R,T=S++(p::R)→2*p.2≤L S
  let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p:ℕ=>p.Prime∧2<p∧↑p<z
  let F(T:E)(x:ℝ)(h:ℕ→ℝ):=∑ q∈Q x,T.foldr (fun p g n=>∑ r∈B (x^p.2)\B (x^p.1),g (n*r)) h q
  let M (T:E)(x:ℝ):=4*(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)*(x/(ℓ x)^2)/L T*F T x (fun q=>1/(q:ℝ))
  let J (b:Bool):=if b then 0 else 2*ξ γ
  let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>J b) (fun _ f b s=>J b+∫ t in (2:ℝ)..max 2 s,f (!b) (t-1)/max 1 (t-1))
  let V (b:Bool)(t:ℝ):=ξ (-γ)*(U ⌈t⌉₊ b t/t)
  ∀ T,A T→∀ s S:ℝ,9/4≤ s→s≤ S→S≤4→∀ e>(0:ℝ),∀ᶠ x:ℝ in atTop,let w:=x^(L T/S);let z:=x^(L T/s);let H:=S/s
  let G (i:ℕ):=1+(H-1)*i/32
  let W:=B w;let D:=B z
  (F T x fun n=>∑p∈P x with n∣p+2,let m:=(p+2)/n; let k:=((D\W).filter fun q=>q∣m).card; if O m (W.prod id) then (if O m (D.prod id) then 0 else (k:ℝ)-2) else 0)≤2*((S/(2*(44/75-2/1000000))*(∑ i∈range 32,V false (9999/10000*((3*s-1)*H/G (i+1)-2))*(∫ v in G i..G (i+1),ℓ v*ℓ (H/v)/v^2))+e)*M T x)) := by
  classical
  intro bad inj ang hRows
  specialize ang hRows
  try dsimp only
  intro mertens hz bv a b ha hab hb hn
  try dsimp only
  intro T hT s S hs hsS hS e he
  let L:ℝ:=(2-4*a)/3-1/1000000-(T.map Prod.snd).sum
  have hL : 0<L := lt_of_lt_of_le (by positivity) hT.2.1
  have hSp : 0<S := by linarith only [hs,hsS]
  let u:=L/S
  let δ:=e/L
  have hu : 0<u := div_pos hL hSp
  have hδ : 0<δ := div_pos he hL
  have hh:=ang mertens hz bv a b ha hab hb hn T hT s S hs hsS hS (e/2) (half_pos he)
  filter_upwards [hh,bad u hu δ hδ,eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop hu).eventually_ge_atTop 3] with x hg hbad hx hw
  let w:=x^u
  let z:=x^(L/s)
  let y:=x^(u/2)
  let B(v:ℝ):=(range (⌊v⌋₊+1)).filter fun p:ℕ=>Nat.Prime p∧2<p∧(p:ℝ)<v
  let W:=B w
  let D:=B z
  let R:=D\W
  let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
  let Q:=(Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<ℓ (q:ℝ)/ℓ x∧ℓ (q:ℝ)/ℓ x≤b)
  let A(p:ℝ×ℝ):=B (x^p.2)\B (x^p.1)
  let K(n:ℕ):=P.filter (fun p=>n∣p+2)
  let k(m:ℕ):=(R.filter fun q=>q∣m).card
  let badp(m:ℕ):Prop:=∃r:ℕ,y<r∧r^2∣m
  let E(m:ℕ):ℝ:=((k m-2:ℕ):ℝ)
  let sc(n:ℕ):=∑p∈K n,let m:=(p+2)/n; if O m (W.prod id) then (if O m (D.prod id) then 0 else (k m:ℝ)-2) else 0
  let gc(n:ℕ):=∑p∈K n,let m:=(p+2)/n; if O m (W.prod id)∧¬badp m then E m else 0
  let bc(n:ℕ):=∑p∈K n,let m:=(p+2)/n; if O m (W.prod id)∧badp m then E m else 0
  let tp(n:ℕ):ℝ:=(({n}×ˢ(R×ˢ(R×ˢ(R×ˢ Icc 1 (⌊2*x⌋₊+2))))).filter fun ⟨d,a,b,c,k⟩=>a<b∧b<c∧(∀p∈k.primeFactors,b≤p)∧d*(a*b*c*k)-2∈P).card
  let X:=x/(log x)^2
  have hy : y<w := Real.rpow_lt_rpow_of_exponent_lt (by linarith only [hx]) (show u/2 < u by linarith only [hu])
  have pair(n:ℕ) : sc n ≤ gc n+bc n := by
    dsimp only [sc,gc,bc]
    rw [←Finset.sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    exact signed_point (O ((p+2)/n) (W.prod id)) (O ((p+2)/n) (D.prod id)) (badp ((p+2)/n)) (k ((p+2)/n))
  have pt(n:ℕ) : sc n≤tp n+(δ*X)*(1/(n:ℝ)) := by
    exact (pair n).trans (add_le_add (inj x w z y hx hw hy n) (hbad w z le_rfl n))
  have allx:=push_bound Q A sc tp (fun n=>1/(n:ℝ)) (δ*X) pt T
  let mass:ℝ:=∑q∈Q,T.foldr (fun p g n=>∑r∈A p,g (n*r)) (fun n:ℕ=>1/(n:ℝ)) q
  have hm : (0:ℝ) ≤ mass := sum_pos_fold Q A T
  have hX : 0≤X := div_nonneg (by linarith only [hx]) (sq_nonneg _)
  have hz' : 1≤4*(∏' p:ℕ,if Nat.Prime p∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1) := by linarith only [hz]
  have pay : (δ*X)*mass ≤ 4*(∏' p:ℕ,if Nat.Prime p∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)*((δ*X)*mass) := by
    have hr := mul_le_mul_of_nonneg_right hz' (mul_nonneg (mul_nonneg hδ.le hX) hm)
    simpa only [one_mul] using hr
  refine (allx.trans (add_le_add hg pay)).trans ?_
  dsimp only [δ,X,mass,Q,A,B,L]
  apply le_of_eq
  ring


set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
private theorem signed_payment :
  (∀(Q P U W:Finset ℕ)(T:List (ℝ×ℝ))(G:(ℝ×ℝ)→Finset ℕ),W⊆U→(∀p∈U,p.Prime)→
 let F(h:ℕ→ℝ):=∑q∈Q,T.foldr (fun p g n=>∑r∈G p,g (n*r)) h q
 let C (S:Finset ℕ)(k:ℕ):=F fun n=>∑p∈P with n*k∣p+2,if O ((p+2)/(n*k)) (S.prod id) then (1:ℝ) else 0
 let X:=F fun n=>∑p∈P with n∣p+2,let m:=(p+2)/n; let k:=((U\W).filter fun q=>q∣m).card; if O m (W.prod id) then (if O m (U.prod id) then 0 else (k:ℝ)-2) else 0
 2*C U 1+(∑q∈U\W,C W q)=2*C W 1+X) →
  ((∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)≤N)→
  (∃ M K:ℝ,0<K∧∀ n:ℕ,2≤n→ let P:=(J 0 n).filter P
  |(∑ p∈P,(1:ℝ)/p)-(ℓ (ℓ n)+M)|≤K/ℓ n∧ ∃ E:ℝ,|E|≤K/ℓ n∧(∏ p∈P,(1-(1:ℝ)/p))=ξ (-γ)*ξ E/ℓ n)→1/2≤(∏' p:ℕ,if Nat.Prime p∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)→(∀ t<(1/2:ℝ),∀ A≥(1:ℝ),∃ C>(0:ℝ),∀ {x:ℝ},3≤x→(∑ q∈I 1 ⌊x^t⌋₊,⨆ a:(ZMod q)ˣ,⨆ y:Fin (⌊x⌋₊+1),|(∑ n∈I 1 y.val,if (a:ZMod q)=n then ψ n else 0)-(∑ n∈I 1 y.val,ψ n)/↑(φ q)|)≤C*(x/(ℓ x)^A))→
  ∀ a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→let d:=(2-4*a)/3-1/1000000
  let P(x:ℝ):=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime;let Q(x:ℝ):=(Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<ℓ (q:ℝ)/ℓ x∧ℓ (q:ℝ)/ℓ x≤b)
  let E:=List (ℝ×ℝ);let L(T:E):=d-(T.map Prod.snd).sum
  let A(T:E):=T.length≤160∧1/(8*2^T.length)≤L T∧(∀ p∈T,1/2^170≤p.1∧p.1≤p.2∧p.2-p.1≤1/2^200)∧∀ S p R,T=S++(p::R)→2*p.2≤L S
  let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p:ℕ=>p.Prime∧2<p∧↑p<z
  let F(T:E)(x:ℝ)(h:ℕ→ℝ):=∑ q∈Q x,T.foldr (fun p g n=>∑ r∈B (x^p.2)\B (x^p.1),g (n*r)) h q
  let M (T:E)(x:ℝ):=4*(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)*(x/(ℓ x)^2)/L T*F T x (fun q=>1/(q:ℝ))
  let J (b:Bool):=if b then 0 else 2*ξ γ
  let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>J b) (fun _ f b s=>J b+∫ t in (2:ℝ)..max 2 s,f (!b) (t-1)/max 1 (t-1))
  let V (b:Bool)(t:ℝ):=ξ (-γ)*(U ⌈t⌉₊ b t/t)
  ∀ T,A T→∀ s S:ℝ,9/4≤ s→s≤ S→S≤4→∀ e>(0:ℝ),∀ᶠ x:ℝ in atTop,let w:=x^(L T/S);let z:=x^(L T/s);let H:=S/s
  let G (i:ℕ):=1+(H-1)*i/32
  let W:=B w;let D:=B z
  (F T x fun n=>∑p∈P x with n∣p+2,let m:=(p+2)/n; let k:=((D\W).filter fun q=>q∣m).card; if O m (W.prod id) then (if O m (D.prod id) then 0 else (k:ℝ)-2) else 0)≤2*((S/(2*(44/75-2/1000000))*(∑ i∈range 32,V false (9999/10000*((3*s-1)*H/G (i+1)-2))*(∫ v in G i..G (i+1),ℓ v*ℓ (H/v)/v^2))+e)*M T x)) →
  ((∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)≤N)→
  (∃ M K:ℝ,0<K∧∀ n:ℕ,2≤n→ let P:=(J 0 n).filter P
 |(∑ p∈P,(1:ℝ)/p)-(ℓ (ℓ n)+M)|≤K/ℓ n∧ ∃ E:ℝ,|E|≤K/ℓ n∧(∏ p∈P,(1-(1:ℝ)/p))=ξ (-γ)*ξ E/ℓ n)→1/2≤(∏' p:ℕ,if Nat.Prime p∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)→(∀ t<(1/2:ℝ),∀ A≥(1:ℝ),∃ C>(0:ℝ),∀ {x:ℝ},3≤x→(∑ q∈I 1 ⌊x^t⌋₊,⨆ a:(ZMod q)ˣ,⨆ y:Fin (⌊x⌋₊+1),|(∑ n∈I 1 y.val,if (a:ZMod q)=n then ψ n else 0)-(∑ n∈I 1 y.val,ψ n)/↑(φ q)|)≤C*(x/(ℓ x)^A))→
 ∀ a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→let d:=(2-4*a)/3-1/1000000
 let P(x:ℝ):=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime;let Q(x:ℝ):=(Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)
 let E:=List (ℝ×ℝ);let L(T:E):=d-(T.map Prod.snd).sum
 let A(T:E):=T.length≤160∧1/(8*2^T.length)≤L T∧(∀ p∈T,1/(2:ℝ)^170≤p.1∧p.1≤p.2∧p.2-p.1≤1/(2:ℝ)^200)∧∀ S p R,T=S++(p::R)→2*p.2≤L S
 let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p:ℕ=>p.Prime∧2<p∧↑p<z
 let F(T:E)(x:ℝ)(h:ℕ→ℝ):=∑ q∈Q x,T.foldr (fun p g n=>∑ r∈B (x^p.2)\B (x^p.1),g (n*r)) h q
 let C (T:E)(x z:ℝ)(k:ℕ):=F T x fun n=>∑ p∈(P x).filter (fun p=>n*k∣p+2),if ((p+2)/(n*k)).Coprime ((B z).prod id) then (1:ℝ) else 0
 let M (T:E)(x:ℝ):=4*(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)*(x/(log x)^2)/L T*F T x (fun q=>1/(q:ℝ))
 let J (b:Bool):=if b then 0 else 2*exp eulerMascheroniConstant
 let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>J b) (fun _ f b s=>J b+∫ t in (2:ℝ)..max 2 s,f (!b) (t-1)/max 1 (t-1))
 let V (b:Bool)(t:ℝ):=exp (-eulerMascheroniConstant)*(U ⌈t⌉₊ b t/t)
 ∀ T,A T→∀ s S:ℝ,9/4≤ s→s≤ S→S≤4→∀ e>(0:ℝ),∀ᶠ x:ℝ in atTop,let w:=x^(L T/S);let z:=x^(L T/s);let H:=S/s
 let G (i:ℕ):=1+(H-1)*i/32
 C T x z 1≤C T x w 1-(∑ q∈B z\B w,C T x w q)/2+
 (S/(2*(44/75-2/1000000))*(∑ i∈range 32,V false (9999/10000*((3*s-1)*H/G (i+1)-2))*(∫ v in G i..G (i+1),log v*log (H/v)/v^2))+e)*M T x) := by
  classical
  intro identify analytic hRows
  specialize analytic hRows
  try dsimp only
  intro hm hz bv a b ha hab hb hn
  intro T hT s S hs hsS hS e he
  have hp := analytic hm hz bv a b ha hab hb hn T hT s S hs hsS hS e he
  filter_upwards [hp,eventually_ge_atTop (1:ℝ)] with x hpa hx
  let l:ℝ:=(2-4*a)/3-1/1000000-(T.map Prod.snd).sum
  let w:=x^(l/S);let z:=x^(l/s)
  let B(v:ℝ):=(range (⌊v⌋₊+1)).filter fun p:ℕ=>p.Prime∧2<p∧(p:ℝ)<v
  have hl : 0≤l := le_trans (by positivity) hT.2.1
  have hwz : w≤z := Real.rpow_le_rpow_of_exponent_le hx
    (div_le_div_of_nonneg_left hl (by linarith only [hs]) hsS)
  have hsub : B w ⊆ B z := by
    intro q hq
    rcases mem_filter.mp hq with ⟨hr,hq,hq2,hw⟩
    exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp hr)
      (Nat.succ_le_succ (Nat.floor_mono hwz))),hq,hq2,hw.trans_le hwz⟩
  let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
  let Q:=(Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧
    2*x<(q:ℝ)^3∧(q:ℝ)^5≤x^2∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)
  have hi := identify Q P (B z) (B w) T (fun p=>B (x^p.2)\B (x^p.1)) hsub
    (fun q hq=>(mem_filter.mp hq).2.1)
  exact signed_pay hi hpa

def H1 : Prop :=
  ((∃M K:ℝ,∀n:ℕ,2≤n→|(∑p∈(range (n+1)).filter Pr,(1:ℝ)/p)-(ℓ (ℓ n)+M)|≤K/ℓ n)→
 ∀a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→let d:=(2-4*a)/3-1/1000000
 let P(x:ℝ):=(J ⌊x⌋₊ ⌊2*x⌋₊).filter Pr;let Q(x:ℝ):=(I 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x< (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<ℓ (q:ℝ)/ℓ x∧ℓ (q:ℝ)/ℓ x≤b)
 let E:=List (ℝ×ℝ);let L(T:E):=d-(T.map Prod.snd).sum
 let A(T:E):=T.length≤160∧1/(8*2^T.length)≤L T∧(∀p∈T,1/(2:ℝ)^170≤p.1∧p.1≤p.2∧p.2-p.1≤1/(2:ℝ)^200)∧∀S p R,T=S++(p::R)→2*p.2≤L S
 let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p:ℕ=>p.Prime∧2<p∧↑p<z
 let F(T:E)(x:ℝ)(h:ℕ→ℝ):=∑q∈Q x,T.foldr (fun p g n=>∑r∈B (x^p.2)\B (x^p.1),g (n*r)) h q
 let C (T:E)(x z:ℝ)(k:ℕ):=F T x fun n=>∑p∈(P x).filter (fun p=>n*k∣p+2),if ((p+2)/(n*k)).Coprime ((B z).prod id) then (1:ℝ) else 0
 let M (T:E)(x:ℝ):=4*(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)*(x/(ℓ x)^2)/L T*F T x (fun q=>1/(q:ℝ))
 let J (b:Bool):=if b then 0 else 2*ξ γ
 let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>J b) (fun _ f b s=>J b+∫ t in (2:ℝ)..max 2 s,f (!b) (t-1)/max 1 (t-1))
 let V (b:Bool)(t:ℝ):=ξ (-γ)*(U ⌈t⌉₊ b t/t)
 (∀T,A T→∀b:Bool,∀t:ℝ,(if b then 2 else 1)≤t→t≤7→∀e>(0:ℝ),∀ᶠ x:ℝ in atTop,let r:=if b then (-1:ℝ) else 1;r*C T x (x^(L T/t)) 1≤(r*(t*V b t/2)+e)*M T x)→
 (∀T,A T→∀s S:ℝ,9/4≤ s→s≤ S→S≤4→∀e>(0:ℝ),∀ᶠ x:ℝ in atTop,let w:=x^(L T/S);let z:=x^(L T/s);let H:=S/s
 let G (i:ℕ):=1+(H-1)*i/32
 C T x z 1≤C T x w 1-(∑q∈B z\B w,C T x w q)/2+
 (S/(2*(44/75-2/1000000))*(∑i∈range 32,V false (9999/10000*((3*s-1)*H/G (i+1)-2))*(∫ v in G i..G (i+1),ℓ v*ℓ (H/v)/v^2))+e)*M T x)→
 ∀ᶠ x:ℝ in atTop,C [] x (x^(d/(9/4))) 1≤97519/100000*M [] x) ∧
  (∀u>(0:ℝ),∀e>(0:ℝ),∀ᶠ x:ℝ in atTop,∀w z:ℝ,x^u≤w→∀n:ℕ,
  let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p:ℕ=>Pr p∧2<p∧↑p<z
  let W:=B w
  let y:=x^(u/2)
  (∑p∈(J ⌊x⌋₊ ⌊2*x⌋₊).filter Pr with n∣p+2,let m:=(p+2)/n;
   if O m (W.prod id)∧(∃r:ℕ,y<r∧r^2∣m) then ((((B z\W).filter fun q=>q∣m).card-2:ℕ):ℝ) else 0)
≤(e*(x/(ℓ x)^2))*(1/(n:ℝ)))

open _root_.Nat renaming find → ϝ, rec → ϰ
open _root_.Prod renaming snd → ϖ
open Finset renaming range → ι

def H2 : Prop :=
  (∀e>(0:ℝ),∀k,∃N,∀b,ϝ (ρ e k b)≤N)→(let A(b:Bool):ℝ:=if b then 0 else 2*ξ γ;let U:ℕ→Bool→ℝ→ℝ:=ϰ (λ b _=>A b) (λ _ f b x=>A b+∫t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1));let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s;(∀b s,1≤ s→0≤G b s)∧∃C>0,∀S:BoundingSieve,let P:Finset ℕ:=pf S.prodPrimes;∀K:ℝ,2≤K→(∀x y:ℝ,2≤x→x≤y→(∏p∈P.filter (λ p:ℕ=>x≤(p:ℝ)∧(p:ℝ)<y),(1-S.nu p)⁻¹)≤ℓ y/ℓ x*(1+K/ℓ x))→∀D z:ℝ,1<D→1<z→z≤D→(∀p∈P,(p:ℝ)<z)→let t:=ℓ ↑⌈D⌉₊;let s:=t/ℓ z;2≤ s→s^13≤t→ξ 1≤t→∀b:Bool,let V:=∏p∈P,(1-S.nu p);let E:=ξ (√K)*t^(-(1/3:ℝ));|(∑u∈P.powerset,(if ↑(u.prod id)<D∧(∀p∈u,let v:=u.filter (p≤·);v.card%2=(if b then 1 else 0)→↑(v.prod id)*(p:ℝ)^2<D) then (-1:ℝ)^u.card else 0)*∏p∈u,S.nu p)-V|≤V*min (G b s+C*ξ (-s)*E) (C*ξ (-s)*(1+E)))→let C:=(∏' p:ℕ,if P p∧2<p then (1:ℝ)-1/(↑p-1)^2 else 1);(∃M K:ℝ,0<K∧∀n:ℕ,2≤n→let P:=(J 0 n).filter P;|(∑p∈P,(1:ℝ)/p)-(ℓ (ℓ n)+M)|≤K/ℓ n∧∃E:ℝ,|E|≤K/ℓ n∧(∏p∈P,(1-(1:ℝ)/p))=ξ (-γ)*ξ E/ℓ n)→1/2≤C→(∀t<(1/2:ℝ),∀A≥(1:ℝ),∃C>(0:ℝ),∀{x:ℝ},3≤x→(∑q∈I 1 ⌊x^t⌋₊,⨆a:(ZMod q)ˣ,⨆y:Fin (⌊x⌋₊+1),|(∑n∈I 1 y.val,if (a:ZMod q)=n then ψ n else 0)-(∑n∈I 1 y.val,ψ n)/↑(φ q)|)≤C*(x/(ℓ x)^A))→∀a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→let d:=(2-4*a)/3-1/1000000;let Z(x:ℝ):=J ⌊x⌋₊ ⌊2*x⌋₊;let Q(x:ℝ):=(I 0 ⌊2*x+2⌋₊).filter λ q:ℕ=>let v:ℝ:=q;let t:=ℓ v/ℓ x;P q∧x<v^3∧v^5≤(2*x)^2∧2*x<v^3∧v^5≤x^2∧a<t∧t≤b;let E:=List (ℝ×ℝ);let L(T:E):=d-(T.map ϖ).sum;let A(T:E):=T.length≤160∧1/(8*2^T.length)≤L T∧(∀p∈T,1/2^170≤p.1∧p.1≤p.2∧p.2-p.1≤1/2^200)∧∀S p R,T=S++(p::R)→2*p.2≤L S;let B(z:ℝ):=(ι (⌊z⌋₊+1)).filter λ p=>P p∧2<p∧↑p<z;let F(T:E)(x:ℝ)(h:ℕ→ℝ):=∑q∈Q x,T.foldr (λ p g n=>∑r∈B (x^p.2)\B (x^p.1),g (n*r)) h q;let M(T:E)(x:ℝ):=4*C*(x/(ℓ x)^2)/L T*F T x (λ q=>1/↑q);∀T,A T→∀s S:ℝ,9/4≤ s→s≤S→S≤4→∀t>(0:ℝ),∀e>(0:ℝ),∀ᶠ x:ℝ in atTop,let R:=B (x^(L T/s))\B (x^(L T/S));let K(J:Finset ℕ):=F T x λ n=>(({n}×ˢ(R×ˢ(R×ˢ(R×ˢ I 1 (⌊2*x⌋₊+2))))).filter λ ⟨d,a,b,c,k⟩=>a<b∧b<c∧(∀p∈pf k,b≤p)∧d*(a*b*c*k)-2∈J).card;K ((Z x).filter P)≤K (Z x)*((4*C+t)/((44/75-2/1000000)*ℓ x))+e*M T x

def H3 : Prop :=
  (((let A(b:Bool):ℝ:=if b then 0 else 2*exp eulerMascheroniConstant
  let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>A b) (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1))
  let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s
  (∀ b s,1≤ s→0≤G b s)∧∃ C>0,∀ S:BoundingSieve,
  let P:=S.prodPrimes.primeFactors
  ∀ K:ℝ,2≤K→(∀ x y:ℝ,2≤x→x≤y→
  (∏ p∈P.filter (fun p:ℕ=>x≤(p:ℝ)∧(p:ℝ)<y),(1-S.nu p)⁻¹)≤log y/log x*(1+K/log x))→
  ∀ D z:ℝ,1<D→1<z→z≤D→(∀ p∈P,(p:ℝ)<z)→
  let t:=log (⌈D⌉₊:ℝ)
  let s:=t/log z
  2≤ s→s^13≤t→exp 1≤t→∀ b:Bool,
  let V:=∏ p∈P,(1-S.nu p)
  let E:=exp (sqrt K)*t^(-(1/3:ℝ))
  |(∑ u∈P.powerset,
  (if ((u.prod id:ℕ):ℝ)<D∧(∀ p∈u,let v:=u.filter (p≤·);
  v.card%2=(if b then 1 else 0)→((v.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
  then (-1:ℝ)^u.card else 0)*∏ p∈u,S.nu p)-V|≤V*min (G b s+C*exp (-s)*E) (C*exp (-s)*(1+E))))→(∃ M K:ℝ,0<K∧∀ n:ℕ,2≤n→ let P:=(J 0 n).filter P
  |(∑ p∈P,(1:ℝ)/p)-(ℓ (ℓ n)+M)|≤K/ℓ n∧ ∃ E:ℝ,|E|≤K/ℓ n∧(∏ p∈P,(1-(1:ℝ)/p))=ξ (-γ)*ξ E/ℓ n)→1/2≤(∏' p:ℕ,if Nat.Prime p∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)→let J (b:Bool):=if b then 0 else 2*ξ γ
  let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>J b) (fun _ f b s=>J b+∫ t in (2:ℝ)..max 2 s,f (!b) (t-1)/max 1 (t-1))
  let V (b:Bool)(t:ℝ):=ξ (-γ)*(U ⌈t⌉₊ b t/t)
  ∀α η:ℝ,0<α→α<1→0<η→∃M≥(2:ℝ),∀A B y:ℝ,0≤A→B/3≤B-A→M≤y→y≤B→let P:=((range (⌊y⌋₊+1)).filter Nat.Prime).filter fun p:ℕ=>(p:ℝ)<y;((Ioc ⌊A⌋₊ ⌊B⌋₊).filter (fun n=>n.Coprime (P.prod id))).card≤(B-A)/ℓ y*(V false (α*ℓ B/ℓ y)+η)) ∧
  (∀ x w z y:ℝ,2≤x→3≤w→y<w→∀ n:ℕ,
 let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p:ℕ=>Nat.Prime p∧2<p∧↑p<z
 let W:=B w;let R:=B z\W;let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
 (∑p∈P with n∣p+2,let m:=(p+2)/n;if O m (W.prod id)∧¬(∃r:ℕ,y<r∧r^2∣m) then (((R.filter fun q=>q∣m).card-2:ℕ):ℝ) else 0)≤(({n}×ˢ(R×ˢ(R×ˢ(R×ˢ Icc 1 (⌊2*x⌋₊+2))))).filter fun ⟨d,a,b,c,k⟩=>a<b∧b<c∧(∀p∈k.primeFactors,b≤p)∧d*(a*b*c*k)-2∈P).card)

def H4 : Prop :=
  (∃ M K:ℝ,0<K∧∀ n:ℕ,2≤n→ let P:=(J 0 n).filter P
  |(∑ p∈P,(1:ℝ)/p)-(ℓ (ℓ n)+M)|≤K/ℓ n∧ ∃ E:ℝ,|E|≤K/ℓ n∧(∏ p∈P,(1-(1:ℝ)/p))=ξ (-γ)*ξ E/ℓ n)→1/2≤(∏' p:ℕ,if Nat.Prime p∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)→let J (b:Bool):=if b then 0 else 2*ξ γ
  let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>J b) (fun _ f b s=>J b+∫ t in (2:ℝ)..max 2 s,f (!b) (t-1)/max 1 (t-1))
  let V (b:Bool)(t:ℝ):=ξ (-γ)*(U ⌈t⌉₊ b t/t)
  (∀α η:ℝ,0<α→α<1→0<η→∃M≥(2:ℝ),∀A B y:ℝ,0≤A→B/3≤B-A→M≤y→y≤B→let P:=((range (⌊y⌋₊+1)).filter Nat.Prime).filter fun p:ℕ=>(p:ℝ)<y;((Ioc ⌊A⌋₊ ⌊B⌋₊).filter (fun n=>n.Coprime (P.prod id))).card≤(B-A)/ℓ y*(V false (α*ℓ B/ℓ y)+η))→
  ∀ a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→let d:=(2-4*a)/3-1/1000000
  let Q(x:ℝ):=(Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<ℓ (q:ℝ)/ℓ x∧ℓ (q:ℝ)/ℓ x≤b)
  let E:=List (ℝ×ℝ);let L(T:E):=d-(T.map Prod.snd).sum
  let A(T:E):=T.length≤160∧1/(8*2^T.length)≤L T∧(∀ p∈T,1/2^170≤p.1∧p.1≤p.2∧p.2-p.1≤1/2^200)∧∀ S p R,T=S++(p::R)→2*p.2≤L S
  let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p:ℕ=>p.Prime∧2<p∧↑p<z
  let F(T:E)(x:ℝ)(h:ℕ→ℝ):=∑ q∈Q x,T.foldr (fun p g n=>∑ r∈B (x^p.2)\B (x^p.1),g (n*r)) h q
  let C:ℝ:=(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)
  let M (T:E)(x:ℝ):=4*C*(x/(ℓ x)^2)/L T*F T x (fun q=>1/(q:ℝ))
  ∀ T,A T→∀ s S:ℝ,9/4≤ s→s≤ S→S≤4→∀ e>(0:ℝ),∃ t>(0:ℝ),∀ᶠ x:ℝ in atTop,let w:=x^(L T/S);let z:=x^(L T/s);let H:=S/s
  let G (i:ℕ):=1+(H-1)*i/32
  let R:=B z\B w
  (F T x fun n=>(({n}×ˢ(R×ˢ(R×ˢ(R×ˢ Icc 1 (⌊2*x⌋₊+2))))).filter fun ⟨d,a,b,c,k⟩=>a<b∧b<c∧(∀p∈k.primeFactors,b≤p)∧d*(a*b*c*k)-2∈(Ioc ⌊x⌋₊ ⌊2*x⌋₊)).card)*((4*C+t)/((44/75-2/1000000)*ℓ x))≤2*((S/(2*(44/75-2/1000000))*(∑ i∈range 32,V false (9999/10000*((3*s-1)*H/G (i+1)-2))*(∫ v in G i..G (i+1),ℓ v*ℓ (H/v)/v^2))+e)*M T x)

section
set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1.H2 := by
  classical
  intro primeControl physical switching angular hRows
  obtain ⟨policy,bad⟩ := primeControl
  obtain ⟨cofactor,inj⟩ := switching
  try dsimp only
  intro mertens hz ros bv a b ha hab hb hn ordinary
  have paid := volume_payment ros physical cofactor angular
  have switched := signed_payment signed_identity (excess_payment bad inj paid) hRows
  have hm : (∃ M K:ℝ,∀ n:ℕ,2≤n→|(∑ p∈(range (n+1)).filter P,(1:ℝ)/p)-(log (log n)+M)|≤K/log n) := by
    obtain ⟨M,K,_,mh⟩ := mertens
    refine ⟨M,K,fun n hn => ?_⟩
    have hf : (range (n+1)).filter Nat.Prime = (Ioc 0 n).filter Nat.Prime := by
      ext p
      simp only [mem_filter,mem_range,mem_Ioc,Nat.lt_succ_iff]
      exact ⟨fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
    rw [hf]
    exact (mh n hn).1
  have hs := switched mertens hz bv a b ha hab hb hn
  have hi := policy hm a b ha hab hb hn (by
    intro T ht
    have h := ordinary T ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
    simpa only [mul_one,extra_band_conditions] using h) hs
  simpa only [mul_one,List.map_nil,List.sum_nil,List.foldr_nil,sub_zero,extra_band_conditions] using hi

end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H2_R1
