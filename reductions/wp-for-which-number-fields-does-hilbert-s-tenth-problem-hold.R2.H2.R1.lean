import OMAReductions.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R2
import Mathlib

namespace OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R2_H2_R1
open IsDedekindDomain NumberField NumberField.InfinitePlace
open Module Ideal Finset Real MeasureTheory Classical Asymptotics Bornology
open Complex (I)
open Complex renaming Gammaℝ → Γ, Gammaℂ → Δ
open scoped nonZeroDivisors ComplexConjugate

def H1 : Prop :=
  ∀(K:Type)[Field K][NumberField K],∀(D:ℝ)(c:ℝ→ℝ),1≤D→
 let J:=Ideal (𝓞 K);let U:=InfinitePlace K;let P:=HeightOneSpectrum (𝓞 K);let W:=J →*₀ ℂ;
 let R(w:W)(H:ℝ)(q:ℕ)(b:Prop):Prop:=
 {p:P|w p.asIdeal=0}.Finite∧(∀p:P,w p.asIdeal≠0→‖w p.asIdeal‖=1)∧
 ∃(n:ℕ+)(g h:Multiset ℂ)(z:ℂ)(l:ℂ→ℂ),
 let a(i:ℕ):ℂ:=∑ᶠ J∈{J:(Ideal (𝓞 K))⁰|absNorm J.val=i},w J.val;
 let r:=g.card+2*h.card;
 a 1=1∧0<r∧(q=0∨(r:ℝ)≤D∧((n:ℕ):ℝ)≤D*(q:ℝ)^D)∧
 (∀ x∈g+h,0≤x.re∧‖x‖≤H)∧‖z‖=1∧Differentiable ℂ l∧
 (∀s:ℂ,1<s.re→ l s=(if q=0 then s*(s-1) else 1)*((n:ℕ):ℂ)^(s/2)*(g.map fun x=>Γ (s+x)).prod*
 (h.map fun x=>Δ (s+x)).prod*LSeries a s)∧
 (∀s:ℂ,l s=z*conj (l (1-conj s)))∧(∀s:ℂ,1≤ s.re→ l s≠0)∧
 (∀ A:ℝ,1<A→ l =O[cobounded ℂ] fun s=>Real.exp (‖s‖^A))∧
 (b→ g.map conj =g∧h.map conj =h∧conj z=z∧(∀s:ℂ,conj (l (conj s))=l s)∧
 (∀ i,conj (a i)=a i)∧∀ e:ℝ,0<e→∀x:ℝ,l x=0→ x≤1-c e*(q:ℝ)^(-e));
 (∃w:W,R w D 0 False∧∀p:P,w p.asIdeal=1)

def H2 : Prop :=
  ∀(K:Type)[Field K][NumberField K],∃ c:ℝ→ℝ,(∀ e:ℝ,0<e→0<c e)∧let J:=Ideal (𝓞 K);
 ∀(q:ℕ)[NeZero q](f:J →* ℂ),(∃ I,f I= -1)→
 (∀ I:J,f I^2=if I≠⊥∧I⊔span {(q:𝓞 K)}=⊤ then 1 else 0)→
 (∀ a:𝓞 K,a≠0→(q:𝓞 K)∣a-1→(∀ w:InfinitePlace K,∀h:w.IsReal,0<embedding_of_isReal h a)→ f (span {a})=1)→
 ∃ l:ℂ→ℂ,Differentiable ℂ l∧(∀s:ℂ,1<s.re→ l s=LSeries (fun i=>∑ᶠ I∈{I:(Ideal (𝓞 K))⁰|absNorm I.val=i},f I.val) s)∧
 ∀ e:ℝ,0<e→∀x:ℝ,l x=0→0<x→ x<1→ x≤1-c e*(q:ℝ)^(-e)

def H3 : Prop :=
  ∀(K:Type)[Field K][NumberField K],∀(D:ℝ)(c:ℝ→ℝ),1≤D→(∀ e:ℝ,0<e→0<c e)→
 let J:=Ideal (𝓞 K);let U:=InfinitePlace K;let P:=HeightOneSpectrum (𝓞 K);let W:=J →*₀ ℂ;
 let R(w:W)(H:ℝ)(q:ℕ)(b:Prop):Prop:=
 {p:P|w p.asIdeal=0}.Finite∧(∀p:P,w p.asIdeal≠0→‖w p.asIdeal‖=1)∧
 ∃(n:ℕ+)(g h:Multiset ℂ)(z:ℂ)(l:ℂ→ℂ),
 let a(i:ℕ):ℂ:=∑ᶠ J∈{J:(Ideal (𝓞 K))⁰|absNorm J.val=i},w J.val;
 let r:=g.card+2*h.card;
 a 1=1∧0<r∧(q=0∨(r:ℝ)≤D∧((n:ℕ):ℝ)≤D*(q:ℝ)^D)∧
 (∀ x∈g+h,0≤x.re∧‖x‖≤H)∧‖z‖=1∧Differentiable ℂ l∧
 (∀s:ℂ,1<s.re→ l s=(if q=0 then s*(s-1) else 1)*((n:ℕ):ℂ)^(s/2)*(g.map fun x=>Γ (s+x)).prod*
 (h.map fun x=>Δ (s+x)).prod*LSeries a s)∧
 (∀s:ℂ,l s=z*conj (l (1-conj s)))∧(∀s:ℂ,1≤ s.re→ l s≠0)∧
 (∀ A:ℝ,1<A→ l =O[cobounded ℂ] fun s=>Real.exp (‖s‖^A))∧
 (b→ g.map conj =g∧h.map conj =h∧conj z=z∧(∀s:ℂ,conj (l (conj s))=l s)∧
 (∀ i,conj (a i)=a i)∧∀ e:ℝ,0<e→∀x:ℝ,l x=0→ x≤1-c e*(q:ℝ)^(-e));
 (∃w:W,R w D 0 False∧∀p:P,w p.asIdeal=1)→
 ∀(A B:ℝ),0<A→0<B→∃ C L:ℝ,∀ X:ℝ,L≤X→∀(q:ℕ)[NeZero q],(q:ℝ)≤log X^B→
 ∀(k:U→ℤ)(t:U→ℝ),let M:=∑ w,(|(k w:ℝ)|+|t w|);M≤log X^B→
 ∀f:J →* ℂ,let u(J:J):=J≠⊥∧J⊔span {(q:𝓞 K)}=⊤;
 (∀J,‖f J‖=if u J then 1 else 0)→
 (∀ a:𝓞 K,a≠0→(q:𝓞 K)∣a-1→f (span {a})=∏w:U,
 let z:=w.embedding a;(z/‖z‖)^k w*Complex.exp (I*((t w*log ‖z‖:ℝ):ℂ)))→
 let V(r:ℝ):Prop:=(∀w:U,t w=r*mult w∧(w.IsReal→Even (k w))∧(w.IsComplex→k w=0)) ∧
 ∀J,u J→f J=((absNorm J:ℝ):ℂ)^((r:ℂ)*I);
 (¬(∃ r,V r)→let E(w:W)(s:ℝ):Prop:=∀p:P,u p.asIdeal→ f p.asIdeal=w p.asIdeal*((absNorm p.asIdeal:ℝ):ℂ)^((s:ℂ)*I);
 let B:=D*(M+1);
 (∃ w v:W,E w 0∧R w B q False∧R v B q False∧∀p:P,w p.asIdeal≠0→ v p.asIdeal=w p.asIdeal^2)∨
 ∃(w:W)(s:ℝ),|s|≤M∧E w s∧R w D q True∧∀p:P,w p.asIdeal≠0→ w p.asIdeal^2=1)→
 let c:=if h:∃ r,V r then let i:=1+(h.choose:ℂ)*I;(X:ℂ)^i/i else 0;
 ‖(∑J∈(Ring.HasFiniteQuotients.finite_absNorm_le (R:=𝓞 K) ⌊X⌋₊).toFinset,
 ((if h:∃p:Ideal (𝓞 K),p.IsPrime∧p≠⊥∧∃j:ℕ,1≤j∧J=p^j then log (absNorm h.choose) else 0:ℝ):ℂ)*f J)-c‖≤C*X*log X^(-A)

def H4 : Prop :=
  ∀(K:Type)[Field K][NumberField K],∀c:ℝ→ℝ,(∀ e:ℝ,0<e→0<c e)→ let J:=Ideal (𝓞 K);
 (∀(q:ℕ)[NeZero q](f:J →* ℂ),(∃ I,f I= -1)→
 (∀ I:J,f I^2=if I≠⊥∧I⊔span {(q:𝓞 K)}=⊤ then 1 else 0)→
 (∀ a:𝓞 K,a≠0→(q:𝓞 K)∣a-1→(∀ w:InfinitePlace K,∀h:w.IsReal,0<embedding_of_isReal h a)→ f (span {a})=1)→
 ∃ l:ℂ→ℂ,Differentiable ℂ l∧(∀s:ℂ,1<s.re→ l s=LSeries (fun i=>∑ᶠ I∈{I:(Ideal (𝓞 K))⁰|absNorm I.val=i},f I.val) s)∧
 ∀ e:ℝ,0<e→∀x:ℝ,l x=0→0<x→ x<1→ x≤1-c e*(q:ℝ)^(-e))→
 ∃ D:ℝ,1≤D∧let U:=InfinitePlace K;let P:=HeightOneSpectrum (𝓞 K);let W:=J →*₀ ℂ;
 let R(w:W)(H:ℝ)(q:ℕ)(b:Prop):Prop:=
 {p:P|w p.asIdeal=0}.Finite∧(∀p:P,w p.asIdeal≠0→‖w p.asIdeal‖=1)∧
 ∃(n:ℕ+)(g h:Multiset ℂ)(z:ℂ)(l:ℂ→ℂ),
 let a(i:ℕ):ℂ:=∑ᶠ J∈{J:(Ideal (𝓞 K))⁰|absNorm J.val=i},w J.val;
 let r:=g.card+2*h.card;
 a 1=1∧0<r∧(q=0∨(r:ℝ)≤D∧((n:ℕ):ℝ)≤D*(q:ℝ)^D)∧
 (∀ x∈g+h,0≤x.re∧‖x‖≤H)∧‖z‖=1∧Differentiable ℂ l∧
 (∀s:ℂ,1<s.re→ l s=(if q=0 then s*(s-1) else 1)*((n:ℕ):ℂ)^(s/2)*(g.map fun x=>Γ (s+x)).prod*
 (h.map fun x=>Δ (s+x)).prod*LSeries a s)∧
 (∀s:ℂ,l s=z*conj (l (1-conj s)))∧(∀s:ℂ,1≤ s.re→ l s≠0)∧
 (∀ A:ℝ,1<A→ l =O[cobounded ℂ] fun s=>Real.exp (‖s‖^A))∧
 (b→ g.map conj =g∧h.map conj =h∧conj z=z∧(∀s:ℂ,conj (l (conj s))=l s)∧
 (∀ i,conj (a i)=a i)∧∀ e:ℝ,0<e→∀x:ℝ,l x=0→ x≤1-c e*(q:ℝ)^(-e));
 
 ∀(q:ℕ)[NeZero q],∀(k:U→ℤ)(t:U→ℝ),let M:=∑ w,(|(k w:ℝ)|+|t w|);
 ∀f:J →* ℂ,let u(J:J):=J≠⊥∧J⊔span {(q:𝓞 K)}=⊤;
 (∀J,‖f J‖=if u J then 1 else 0)→
 (∀ a:𝓞 K,a≠0→(q:𝓞 K)∣a-1→f (span {a})=∏w:U,
 let z:=w.embedding a;(z/‖z‖)^k w*Complex.exp (I*((t w*log ‖z‖:ℝ):ℂ)))→
 ¬(∃ r:ℝ,(∀w:U,t w=r*mult w∧(w.IsReal→Even (k w))∧(w.IsComplex→k w=0)) ∧
 ∀J,u J→f J=((absNorm J:ℝ):ℂ)^((r:ℂ)*I))→
 let E(w:W)(s:ℝ):Prop:=∀p:P,u p.asIdeal→ f p.asIdeal=w p.asIdeal*((absNorm p.asIdeal:ℝ):ℂ)^((s:ℂ)*I);
 let B:=D*(M+1);
 (∃ w v:W,E w 0∧R w B q False∧R v B q False∧∀p:P,w p.asIdeal≠0→ v p.asIdeal=w p.asIdeal^2)∨
 ∃(w:W)(s:ℝ),|s|≤M∧E w s∧R w D q True∧∀p:P,w p.asIdeal≠0→ w p.asIdeal^2=1

set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R2.H2 :=
by
  intro hz hs hp hc K _ _ A B hA hB
  obtain ⟨c,he,hs'⟩ := hs K
  obtain ⟨D,hD,h⟩ := hc K c he hs'
  obtain ⟨C,L,H⟩ := hp K D c hD he (hz K D c hD) A B hA hB
  refine ⟨C,L,?_⟩
  intro X hX q _ hq k t hM f
  dsimp only
  intro hf hg
  exact H X hX q hq k t hM f hf hg (h q k t f hf hg)

end OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R2_H2_R1
