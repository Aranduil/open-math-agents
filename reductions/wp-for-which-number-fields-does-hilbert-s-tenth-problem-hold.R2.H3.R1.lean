import OMAReductions.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R2
import Mathlib

namespace OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R2_H3_R1
open IsDedekindDomain NumberField NumberField.InfinitePlace
open Module Ideal Finset Real MeasureTheory Classical
open Complex (I)

def H1 : Prop :=
  (∀(K:Type)[Field K][NumberField K](A B:ℝ),0<A→0<B→∃ C L:ℝ,∀ X:ℝ,L≤X→∀(q:ℕ)[NeZero q],(q:ℝ)≤log X^B→
 ∀(k:InfinitePlace K→ℤ)(t:InfinitePlace K→ℝ),(∑ w,(|(k w:ℝ)|+|t w|))≤log X^B→
 ∀f:Ideal (𝓞 K) →* ℂ,let u (J:Ideal (𝓞 K)):=J≠⊥∧J⊔span {(q:𝓞 K)}=⊤;
 (∀ J,‖f J‖=if u J then 1 else 0)→
 (∀ a:𝓞 K,a≠0→(q:𝓞 K)∣a-1→f (span {a})=∏ w:InfinitePlace K,
 let z:=w.embedding a;(z/‖z‖)^k w*Complex.exp (I*((t w*log ‖z‖:ℝ):ℂ)))→
 let c:=if h:∃ r:ℝ,(∀ w:InfinitePlace K,t w=r*mult w∧(w.IsReal→Even (k w))∧(w.IsComplex→k w=0)) ∧
 ∀J,u J→f J=((absNorm J:ℝ):ℂ)^((r:ℂ)*I) then let i:=1+(h.choose:ℂ)*I;(X:ℂ)^i/i else 0;
 ‖(∑ J∈(Ring.HasFiniteQuotients.finite_absNorm_le (R:=𝓞 K) ⌊X⌋₊).toFinset,
 ((if h:∃ p:Ideal (𝓞 K),p.IsPrime∧p≠⊥∧∃ j:ℕ,1≤j∧J=p^j then log (absNorm h.choose) else 0:ℝ):ℂ)*f J)-c‖≤C*X*log X^(-A)) →
 ∀(K:Type)[Field K][NumberField K]{ι:Type}[Fintype ι][DecidableEq ι](D:ℝ),1<D→
 ∀(a:Ideal (𝓞 K)),a≠⊥→∀b:Basis ι ℤ a,
 (∀ x:a,let r:=(absNorm a:ℝ)^((1:ℝ)/finrank ℚ K);let s:=⨆ i,|(b.repr x i:ℝ)|;
 let n:=⨆ f:K →+* ℂ,‖f ((x : 𝓞 K) : K)‖;D⁻¹*r*s≤n∧n≤D*r*s)→
 ∀A B:ℝ,1<A→0<B→∃ C L:ℝ,∀ N:ℝ,L≤N→∀Q:ℝ,
 exp (log N^((1:ℝ)/100))<Q→Q<exp (log N^((1:ℝ)/3))→
 ∀S:Set (ι→ℝ),Convex ℝ S→S⊆{v|∀ i,|v i|≤N}→
 ∀q:ℕ,1≤q→(q:ℝ)≤log N^B→∀c:ι→ℤ,
 let m:=∏ p∈(range ⌈Q⌉₊).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<Q),p;
 let z (v:ι→ℤ):𝓞 K := b.equivFun.symm v;
 let w (v:ι→ℤ):ℝ := if h:∃ J:Ideal (𝓞 K),span {z v}=a*J then
 (if g:∃ p:Ideal (𝓞 K),p.IsPrime∧p≠⊥∧∃ j:ℕ,1≤j∧h.choose=p^j then log (absNorm g.choose) else 0) else 0;
 let T:Ideal (𝓞 K):=span {(m:𝓞 K)};
 let r (x:𝓞 K):ℝ:=if span {x}⊔T*a=a then (dedekindZeta_residue K)⁻¹*((m:ℝ)^finrank ℚ K/(Nat.card (𝓞 K ⧸ T)ˣ:ℝ)) else 0;
 let u:=∑ y∈Fintype.piFinset (fun _:ι=>range (q*m)),
 if ∀i,(q:ℤ)∣(y i:ℤ)-c i then r (z fun i=>(y i:ℤ)) else 0;
 let V:Finset (ι→ℤ):=(Fintype.piFinset fun _:ι=>Icc (-⌊N⌋) ⌊N⌋).filter
    (fun v=>(fun i=>(v i:ℝ))∈S∧∀ i,(q:ℤ)∣v i-c i);
 |∑ v∈V,w v - (volume S).toReal*((((q*m:ℕ):ℝ)^Fintype.card ι)⁻¹*u)| ≤ C*N^Fintype.card ι*log N^(-A)

def H2 : Prop :=
  (∀(K:Type)[Field K][NumberField K]{ι:Type}[Fintype ι][DecidableEq ι](D:ℝ),1<D→
 ∀(a:Ideal (𝓞 K)),a≠⊥→∀ b:Basis ι ℤ a,
 (∀ x:a,let r:= (absNorm a:ℝ)^((1:ℝ)/finrank ℚ K);let s:=⨆ i,|(b.repr x i:ℝ)|;
 let n:=⨆ f:K →+* ℂ,‖f ((x : 𝓞 K) : K)‖;D⁻¹*r*s≤n ∧ n≤D*r*s)→
 ∀ A B:ℝ,1<A→0<B→∃ C L:ℝ,∀ N:ℝ,L≤N→∀ Q:ℝ,
 exp (log N^((1:ℝ)/100))<Q→Q<exp (log N^((1:ℝ)/3))→
 ∀ S:Set (ι → ℝ),Convex ℝ S→S⊆{v|∀ i,|v i|≤N}→
 ∀ q:ℕ,1≤q→(q:ℝ)≤log N^B→∀ c:ι → ℤ,
 let m:=∏ p ∈ (range ⌈Q⌉₊).filter (fun p:ℕ=>p.Prime ∧ (p:ℝ)<Q),p;
 let z (v:ι → ℤ):𝓞 K := b.equivFun.symm v;
 let w (v:ι → ℤ):ℝ := if h:∃ J:Ideal (𝓞 K),span {z v}=a*J then
 (if g:∃ p:Ideal (𝓞 K),p.IsPrime ∧ p≠⊥ ∧ ∃ j:ℕ,1≤j ∧ h.choose=p^j then log (absNorm g.choose) else 0) else 0;
 let T:Ideal (𝓞 K):=span {(m:𝓞 K)};
 let r (x:𝓞 K):ℝ:=if span {x} ⊔ T*a=a then (dedekindZeta_residue K)⁻¹*((m:ℝ)^finrank ℚ K/(Nat.card (𝓞 K ⧸ T)ˣ:ℝ)) else 0;
 let u:=∑ y ∈ Fintype.piFinset (fun _:ι=>range (q*m)),
 if ∀ i,(q:ℤ)∣(y i:ℤ)-c i then r (z fun i=>(y i:ℤ)) else 0;
 let V:Finset (ι → ℤ):=(Fintype.piFinset fun _:ι=>Icc (-⌊N⌋) ⌊N⌋).filter
    (fun v=>(fun i=>(v i:ℝ))∈S ∧ ∀ i,(q:ℤ)∣v i-c i);
 |∑ v ∈ V,w v - (volume S).toReal*((((q*m:ℕ):ℝ)^Fintype.card ι)⁻¹*u)| ≤ C*N^Fintype.card ι*log N^(-A)) →
 ∀(K:Type)[Field K][NumberField K](S:Finset (HeightOneSpectrum (𝓞 K))) (x y:HeightOneSpectrum (𝓞 K) → K) (n:ℕ) (e:ℝ),0<e→∃a b:(S:Set (HeightOneSpectrum (𝓞 K))).integer K,a≠0∧b≠0∧(∀p∈S,p.valuation K ((a:K)-x p)≤WithZero.exp (-(n:ℤ))∧p.valuation K ((b:K)-y p)≤WithZero.exp (-(n:ℤ)))∧(∀(w:InfinitePlace K) (h:w.IsReal),let f:=embedding_of_isReal h;|f a/f b-1/2| <e∧0<f b)∧Prime a∧Prime (a+b)∧Prime (a-b)∧¬Associated a (a+b)∧¬Associated a (a-b)∧¬Associated (a+b) (a-b)

set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R2.H3 :=
  fun hb ha hg => ha (hb hg)

end OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R2_H3_R1
