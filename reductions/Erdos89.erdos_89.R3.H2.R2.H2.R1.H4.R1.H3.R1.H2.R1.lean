import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H4_R1_H3_R1
import Mathlib
open Filter Finset Real EuclideanGeometry NumberField IsDedekindDomain
open scoped Classical Topology Pointwise ComplexConjugate nonZeroDivisors
/- 依据 Liam Price 的 Planar89 源码改编，Apache-2.0。 -/

namespace OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H4_R1_H3_R1_H2_R1
set_option maxRecDepth 4096 in
def H1 : Prop :=
let e:=exp; let w:=fun n:ℕ=>log (log (2*(n:ℝ))); let D:=fun K:Subfield ℂ=>Module.finrank ℚ K; ∀ b:ℝ,1000< b→∀ᶠ n:ℕ in atTop,∀(P:Finset ℂ),P.card=n→(distinctDistances P:ℝ)*√(log (2*(P.card:ℝ)))/P.card≤1→∀(K:Subfield ℂ)[NumberField K],(∀z∈K,conj z∈K)→ let X:=(1/b)*w n; let Y:=e (0.00001*X); ∀(k r:ℕ) (β:Fin r→ℂ) (M:Fin r→ℕ) (U A:Finset ℂ) (f:ℂ→ℂ) (g:ℂ→ Fin r→ℤ),(let B:=Fintype.piFinset fun i=>Icc (-(M i:ℤ)) (M i:ℤ); let v (u:Fin r→ℤ):=∑ i,(u i:ℂ)*β i; 0< k∧P.Nonempty∧((P-P).card:ℝ)≤ e k*P.card∧(k:ℝ)≤ Y∧(r:ℝ)≤ Y∧(∀ i,0< M i)∧B.image v=U∧B.card=U.card∧U⊆4 • P-4 • P∧A⊆P∧(∀ p∈P,f p∈A)∧(∀ p∈P,∀ i,|(g p i:ℝ)|≤2*M i)∧(∀ p∈P,p=f p+v (g p))∧(A.card:ℝ)≤ e Y∧(P.card:ℝ)≤ e Y*U.card∧(U.card:ℝ)≤ e Y*P.card∧(D K:ℝ)≤100*(w P.card)^2∧(∀ E:Subfield ℂ,(∃ u w:ℂ,u≠0∧∀ x∈P,u*x+w∈E)→ K≤ E)∧(∀ x∈P,IsIntegral ℤ x∧∃ z:K,(z:ℂ)=x∧∀ σ:K→+*ℂ,‖σ z‖≤ e (e Y)))→∃ o:Fin r,e (e (10*X))≤(M o:ℝ)∧(∀ E:Subfield ℂ,(∀ i,e (e (0.4*X))≤(M i:ℝ)→β i/β o∈E)→ K≤ E)∧(D K:ℝ)≤ Y∧w P.card=b*X∧1000< b∧1≤ X∧2≤ P.card∧(distinctDistances P:ℝ)*√(log (2*(P.card:ℝ)))/P.card≤1∧∃ z∈K,conj z≠z

set_option maxRecDepth 4096 in
def H2 : Prop :=
let e:=exp; let w:=fun n:ℕ=>log (log (2*(n:ℝ))); let D:=fun K:Subfield ℂ=>Module.finrank ℚ K; let s (P:Finset ℂ) (K:Subfield ℂ)[NumberField K](b X:ℝ):=let Y:=e (0.00001*X); ∃(k r:ℕ) (β:Fin r→ℂ) (M:Fin r→ℕ) (U A:Finset ℂ) (f:ℂ→ℂ) (g:ℂ→ Fin r→ℤ),let B:=Fintype.piFinset fun i=>Icc (-(M i:ℤ)) (M i:ℤ); let v (u:Fin r→ℤ):=∑ i,(u i:ℂ)*β i; 0< k∧P.Nonempty∧((P-P).card:ℝ)≤ e k*P.card∧(k:ℝ)≤ Y∧(r:ℝ)≤ Y∧(∀ i,0< M i)∧B.image v=U∧B.card=U.card∧U⊆4 • P-4 • P∧A⊆P∧(∀ p∈P,f p∈A)∧(∀ p∈P,∀ i,|(g p i:ℝ)|≤2*M i)∧(∀ p∈P,p=f p+v (g p))∧(A.card:ℝ)≤ e Y∧(P.card:ℝ)≤ e Y*U.card∧(U.card:ℝ)≤ e Y*P.card∧(D K:ℝ)≤100*(w P.card)^2∧(∀ E:Subfield ℂ,(∃ u w:ℂ,u≠0∧∀ x∈P,u*x+w∈E)→ K≤ E)∧(∀ x∈P,IsIntegral ℤ x∧∃ z:K,(z:ℂ)=x∧∀ σ:K→+*ℂ,‖σ z‖≤ e (e Y))∧∃ o:Fin r,e (e (10*X))≤(M o:ℝ)∧(∀ E:Subfield ℂ,(∀ i,e (e (0.4*X))≤(M i:ℝ)→β i/β o∈E)→ K≤ E)∧(D K:ℝ)≤ Y∧w P.card=b*X∧1000< b∧1≤ X∧2≤ P.card∧(distinctDistances P:ℝ)*√(log (2*(P.card:ℝ)))/P.card≤1∧∃ z∈K,conj z≠z;let q:=fun (P:Finset ℂ) (T d:ℝ)=>∃(K:Subfield ℂ) (_:NumberField K),(∀z∈K,conj z∈K)∧(D K:ℝ)≤ d∧∃(u v:ℂ) (_:u≠0) (h:∀z∈P,u*z+v∈K) (I:FractionalIdeal (𝓞 K)⁰ K) (R:(K→+*ℂ)→ℝ),I≠0∧(∀σ,0< R σ)∧(∀σ τ,(∀z,τ z=conj (σ z))→ R σ=R τ)∧log |(discr K:ℝ)|≤ T∧(∏ σ,R σ)≤(P.card:ℝ)*e T*(FractionalIdeal.absNorm I:ℝ)∧(∀z (hz:z∈P) (σ:K→+*ℂ),‖σ ⟨u*z+v,h z hz⟩‖≤ R σ)∧(∀z (hz:z∈P),∃m:ℕ,1≤ m∧(m:ℝ)≤ e T∧(m:K)*(⟨u*z+v,h z hz⟩:K)∈I);(∃ C:ℝ,1≤ C∧∀ P:Finset ℂ,∀ E⊆P ×ˢ P,∀(G:Finset (ℂ × ℂ)) (t N:ℝ),2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2→(∀ g∈G,‖g.1‖=1)→(∀ g∈G,t≤((E.filter fun p=>g.1*p.1+g.2=p.2).card:ℝ))→(G.card:ℝ)*t^2≤ C*N*E.card)→∀b:ℝ,1000< b→∀ᶠ X:ℝ in atTop,∀(P:Finset ℂ) (K:Subfield ℂ)[NumberField K],(∀z∈K,conj z∈K)→ s P K b X→∃Q⊆P,(1/20:ℝ)*P.card≤ Q.card∧q Q (e (20*X)) (D K)

set_option maxRecDepth 4096 in
theorem main : H1 → H2 → OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H4_R1_H3_R1.H2 := by
  intro hsetup hbox
  dsimp only [H1,H2,OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H4_R1_H3_R1.H2] at hsetup hbox ⊢
  intro hs hl δ hδ hδ'
  let b : ℝ := 20/δ
  have hb : 1000 < b := by
    dsimp [b]
    rw [lt_div_iff₀ hδ]
    nlinarith
  have hW : Tendsto (fun n:ℕ => log (log (2*(n:ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0:ℝ)<2 by norm_num)))
  have ht := hW.const_mul_atTop (by positivity : 0 < 1/b)
  filter_upwards [hsetup b hb, ht.eventually (hbox hs b hb)] with n hn hx
  intro P he hr K nf hp
  letI : NumberField K := nf
  obtain ⟨hp,hK,hdeg,hmin,hwhole⟩ := hp
  obtain ⟨k,r,β,M,U,A,f,g,hk,hp,hD,hkY,hrY,hM,hi,hc,hU,hA,hf,hg,hv,hcover,hsize,hupper⟩ := hp
  have hscale : 0.00001*((1/b)*(log (log (2*(n:ℝ))))) = (0.00001*(1/(20/δ)))*(log (log (2*(P.card:ℝ)))) := by
    rw [he]; dsimp [b]; ring
  have hpure := hn P he hr K hK k r β M U A f g
  have hdata : let B:=Fintype.piFinset fun i=>Icc (-(M i:ℤ)) (M i:ℤ);
 let v (u:Fin r→ℤ):=∑ i,(u i:ℂ)*β i;
 0< k∧P.Nonempty∧((P-P).card:ℝ)≤ exp k*P.card∧(k:ℝ)≤(exp (0.00001*((1/b)*(log (log (2*(n:ℝ)))))))∧(r:ℝ)≤(exp (0.00001*((1/b)*(log (log (2*(n:ℝ)))))))∧
 (∀ i,0<M i)∧B.image v=U∧B.card=U.card∧U⊆4 • P-4 • P∧A⊆P∧
 (∀ p∈P,f p∈A)∧(∀ p∈P,∀ i,|(g p i:ℝ)|≤2*M i)∧(∀ p∈P,p=f p+v (g p))∧
 (A.card:ℝ)≤ exp (exp (0.00001*((1/b)*(log (log (2*(n:ℝ)))))))∧(P.card:ℝ)≤ exp (exp (0.00001*((1/b)*(log (log (2*(n:ℝ)))))))*U.card∧(U.card:ℝ)≤ exp (exp (0.00001*((1/b)*(log (log (2*(n:ℝ)))))))*P.card∧
 (Module.finrank ℚ K:ℝ)≤100*(log (log (2*(P.card:ℝ))))^2∧
 (∀ E:Subfield ℂ,(∃ u w:ℂ,u≠0∧∀ x∈P,u*x+w∈E)→K≤E)∧
 (∀ x∈P,IsIntegral ℤ x∧∃ z:K,(z:ℂ)=x∧∀ σ:K→+*ℂ,‖σ z‖≤ exp (exp (exp (0.00001*((1/b)*(log (log (2*(n:ℝ))))))))) := by
    simpa only [hscale] using (show let B:=Fintype.piFinset fun i=>Icc (-(M i:ℤ)) (M i:ℤ);
 let v (u:Fin r→ℤ):=∑ i,(u i:ℂ)*β i;
 0< k∧P.Nonempty∧((P-P).card:ℝ)≤ exp k*P.card∧(k:ℝ)≤(exp ((0.00001*(1/(20/δ)))*(log (log (2*(P.card:ℝ))))))∧(r:ℝ)≤(exp ((0.00001*(1/(20/δ)))*(log (log (2*(P.card:ℝ))))))∧
 (∀ i,0<M i)∧B.image v=U∧B.card=U.card∧U⊆4 • P-4 • P∧A⊆P∧
 (∀ p∈P,f p∈A)∧(∀ p∈P,∀ i,|(g p i:ℝ)|≤2*M i)∧(∀ p∈P,p=f p+v (g p))∧
 (A.card:ℝ)≤ exp (exp ((0.00001*(1/(20/δ)))*(log (log (2*(P.card:ℝ))))))∧(P.card:ℝ)≤ exp (exp ((0.00001*(1/(20/δ)))*(log (log (2*(P.card:ℝ))))))*U.card∧(U.card:ℝ)≤ exp (exp ((0.00001*(1/(20/δ)))*(log (log (2*(P.card:ℝ))))))*P.card∧
 (Module.finrank ℚ K:ℝ)≤100*(log (log (2*(P.card:ℝ))))^2∧
 (∀ E:Subfield ℂ,(∃ u w:ℂ,u≠0∧∀ x∈P,u*x+w∈E)→K≤E)∧
 (∀ x∈P,IsIntegral ℤ x∧∃ z:K,(z:ℂ)=x∧∀ σ:K→+*ℂ,‖σ z‖≤ exp (exp (exp ((0.00001*(1/(20/δ)))*(log (log (2*(P.card:ℝ)))))))) from
      ⟨hk,hp,hD,hkY,hrY,hM,hi,hc,hU,hA,hf,hg,hv,hcover,hsize,hupper,hdeg,hmin,hwhole⟩)
  have hext := hpure hdata
  obtain ⟨Q,hQ,hcard,J,jf,hJ,hdegree,u,v,hu,hm,I,R,hI,hpos,hpair,hdisc,hvol,hbound,hclear⟩ :=
    hx P K hK (by
      refine ⟨k,r,β,M,U,A,f,g,?_⟩
      rcases hdata with ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19⟩
      exact ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,hext⟩)
  have ht' : 20*((1/b)*(log (log (2*(n:ℝ)))))=δ*(log (log (2*(n:ℝ)))) := by
    dsimp [b]; field_simp
  refine ⟨Q,hQ,hcard,J,jf,hJ,?_,u,v,hu,hm,I,R,hI,hpos,hpair,?_,?_,hbound,?_⟩
  · exact hdegree.trans (by simpa only [he] using hdeg)
  · simpa only [ht'] using hdisc
  · simpa only [ht'] using hvol
  · simpa only [ht'] using hclear

end OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H4_R1_H3_R1_H2_R1
