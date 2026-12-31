import OMAReductions.R_mo_292130_R1
import Mathlib

namespace OMA.R_mo_292130_R1_H1_R1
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

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → H3 → OMA.R_mo_292130_R1.H1 := by
  intro hz hs hp K _ _
  obtain ⟨c,hc,h⟩ := hs K
  obtain ⟨D,hD,hf⟩ := hp K c hc h
  exact ⟨D,c,hD,hc,hz K D c hD,hf⟩
end OMA.R_mo_292130_R1_H1_R1
