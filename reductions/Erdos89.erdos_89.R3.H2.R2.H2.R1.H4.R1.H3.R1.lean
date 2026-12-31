import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H4_R1
import Mathlib
open Filter Finset Real EuclideanGeometry NumberField IsDedekindDomain
open scoped Classical Topology Pointwise ComplexConjugate nonZeroDivisors
/- 依据 Liam Price 的 Planar89 源码改编，Apache-2.0。 -/
namespace Planar89Layout2

/-- 分式理想盒子在可逆复仿射映射下拉回，所有数值界保持不变。 -/
theorem affine_box_pullback :
  let b := (fun (P:Finset ℂ) (T d:ℝ)=>
    ∃(K:Subfield ℂ) (_:NumberField K),(∀z∈K,conj z∈K)∧
  (Module.finrank ℚ K:ℝ)≤ d∧∃(u v:ℂ) (_:u≠0) (h:∀z∈P,u*z+v∈K)
  (I:FractionalIdeal (𝓞 K)⁰ K) (R:(K →+* ℂ)→ℝ),
  I≠0∧(∀σ,0<R σ)∧(∀σ τ,(∀z,τ z=conj (σ z))→ R σ=R τ)∧
  log |(discr K:ℝ)| ≤ T∧
  (∏ σ,R σ)≤(P.card:ℝ)*exp T*(FractionalIdeal.absNorm I:ℝ)∧
  (∀z (hz:z∈P) (σ:K →+* ℂ),‖σ ⟨u*z+v,h z hz⟩‖≤ R σ)∧
  (∀z (hz:z∈P),∃m:ℕ,1≤ m∧(m:ℝ)≤ exp T∧
  (m:K)*(⟨u*z+v,h z hz⟩:K)∈I));
  ∀ (P : Finset ℂ) (u v : ℂ) (T d : ℝ), u ≠ 0 →
    b (P.image fun z => u*z+v) T d → b P T d := by
  dsimp only
  intro P u v T d hu hb
  obtain ⟨K,nf,hst,hdeg,a,c,ha,hmem,I,R,hi,hpos,hpair,hdisc,hvol,hbound,hclear⟩ := hb
  letI : NumberField K := nf
  have inj : Function.Injective (fun z : ℂ => u*z+v) := by
    intro x y h
    exact mul_left_cancel₀ hu (add_right_cancel h)
  have hm (z : ℂ) (hz : z ∈ P) : (a*u)*z+(a*v+c) ∈ K := by
    have h := hmem (u*z+v) (mem_image_of_mem _ hz)
    convert h using 1 <;> ring
  have he (z : ℂ) (hz : z ∈ P) :
      (⟨(a*u)*z+(a*v+c),hm z hz⟩ : K) =
      ⟨a*(u*z+v)+c,hmem (u*z+v) (mem_image_of_mem _ hz)⟩ := by
    apply Subtype.ext
    dsimp only
    ring
  refine ⟨K,nf,hst,hdeg,a*u,a*v+c,mul_ne_zero ha hu,hm,I,R,
    hi,hpos,hpair,hdisc,?_,?_,?_⟩
  · simpa only [card_image_of_injective _ inj] using hvol
  · intro z hz σ
    rw [he z hz]
    exact hbound (u*z+v) (mem_image_of_mem _ hz) σ
  · intro z hz
    rw [he z hz]
    exact hclear (u*z+v) (mem_image_of_mem _ hz)

/-- 从仿射像的子集拉回等势原像，同时拉回盒子。 -/
theorem affine_box_lift :
  let b := (fun (P:Finset ℂ) (T d:ℝ)=>
    ∃(K:Subfield ℂ) (_:NumberField K),(∀z∈K,conj z∈K)∧
  (Module.finrank ℚ K:ℝ)≤ d∧∃(u v:ℂ) (_:u≠0) (h:∀z∈P,u*z+v∈K)
  (I:FractionalIdeal (𝓞 K)⁰ K) (R:(K →+* ℂ)→ℝ),
  I≠0∧(∀σ,0<R σ)∧(∀σ τ,(∀z,τ z=conj (σ z))→ R σ=R τ)∧
  log |(discr K:ℝ)| ≤ T∧
  (∏ σ,R σ)≤(P.card:ℝ)*exp T*(FractionalIdeal.absNorm I:ℝ)∧
  (∀z (hz:z∈P) (σ:K →+* ℂ),‖σ ⟨u*z+v,h z hz⟩‖≤ R σ)∧
  (∀z (hz:z∈P),∃m:ℕ,1≤ m∧(m:ℝ)≤ exp T∧
  (m:K)*(⟨u*z+v,h z hz⟩:K)∈I));
  ∀ (P Q : Finset ℂ) (u v : ℂ) (T d : ℝ), u ≠ 0 →
    Q ⊆ P.image (fun z => u*z+v) → b Q T d →
    ∃ V ⊆ P, V.card = Q.card ∧ b V T d := by
  dsimp only
  intro P Q u v T d hu hQ hb
  have hs : Set.SurjOn (fun z : ℂ => u*z+v) (P : Set ℂ) (Q : Set ℂ) := by
    rw [Set.SurjOn,← coe_image]
    exact hQ
  obtain ⟨V,hV,hinj,he⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hs
  have inj : Function.Injective (fun z : ℂ => u*z+v) := by
    intro x y h
    exact mul_left_cancel₀ hu (add_right_cancel h)
  refine ⟨V,hV,?_,?_⟩
  · rw [← he,card_image_of_injective _ inj]
  · apply affine_box_pullback V u v T d hu
    rwa [he]

end Planar89Layout2

theorem prep_box_mono : let b:=fun (P:Finset ℂ) (T d:ℝ)=> ∃(K:Subfield ℂ) (_:NumberField K),(∀z∈K,conj z∈K)∧ (Module.finrank ℚ K:ℝ)≤ d∧∃(u v:ℂ) (_:u≠0) (h:∀z∈P,u*z+v∈K) (I:FractionalIdeal (𝓞 K)⁰ K) (R:(K →+* ℂ)→ℝ), I≠0∧(∀σ,0< R σ)∧(∀σ τ,(∀z,τ z=conj (σ z))→ R σ=R τ)∧ log |(discr K:ℝ)| ≤ T∧ (∏ σ,R σ)≤(P.card:ℝ)*exp T*(FractionalIdeal.absNorm I:ℝ)∧ (∀z (hz:z∈P) (σ:K →+* ℂ),‖σ ⟨u*z+v,h z hz⟩‖≤ R σ)∧ (∀z (hz:z∈P),∃m:ℕ,1≤ m∧(m:ℝ)≤ exp T∧ (m:K)*(⟨u*z+v,h z hz⟩:K)∈I); 
 ∀ (P:Finset ℂ) (T T' d d':ℝ),T≤T'→d≤d'→b P T d→b P T' d' := by
  dsimp only
  intro P T T' d d' ht hd h
  obtain ⟨K,nf,hst,hdeg,u,v,hu,hm,I,R,hi,hpos,hpair,hdisc,hvol,hbound,hclear⟩ := h
  letI : NumberField K := nf
  refine ⟨K,nf,hst,hdeg.trans hd,u,v,hu,hm,I,R,hi,hpos,hpair,hdisc.trans ht,?_,hbound,?_⟩
  · exact hvol.trans (by gcongr; exact_mod_cast FractionalIdeal.absNorm_nonneg I)
  · intro z hz
    obtain ⟨m,hm,he,hi⟩ := hclear z hz
    exact ⟨m,hm,he.trans (exp_le_exp.mpr ht),hi⟩

namespace OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H4_R1_H3_R1

def H1 : Prop :=
let L:=fun n:ℕ=>log (2*(n:ℝ)); let W:=fun n:ℕ=>log (L n); let r:=fun P:Finset ℂ=>(distinctDistances P:ℝ)*√(L P.card)/P.card;(∀(P:Finset ℂ) (k:ℕ),0< k→ P.Nonempty→((P-P).card:ℝ)≤ exp k*P.card→ let R:ℕ:=262144*(512*k)^4; let E:=64*(↑R:ℝ)^2; ∃(r:ℕ) (β:Fin r→ℂ) (M:Fin r→ℕ) (U A:Finset ℂ),let B:=Fintype.piFinset fun i=>Icc (-(M i:ℤ)) (M i:ℤ); let v (u:Fin r→ℤ):=∑ i,(u i:ℂ)*β i; r≤ R∧(∀ i,0< M i)∧B.image v=U∧B.card=U.card∧U⊆4 • P-4 • P∧A⊆P∧P⊆A+(U-U)∧(P.card:ℝ)≤ exp E*U.card∧(A.card:ℝ)≤ exp (9*(k:ℝ)+E))→(∀ b ρ:ℝ,0< b→ b<0.001→200*b<ρ→∀ᶠ n:ℕ in atTop,∀ P:Finset ℂ,P.card=n→ r P≤1/4→∃ Q⊆P,n≤4*Q.card∧r Q≤4*r P∧((Q-Q).card:ℝ)≤ n*exp (exp (b*W n))∧∃(K:Subfield ℂ) (_:NumberField K) (u v:ℂ),u≠0∧(∀ z∈K,conj z∈K)∧(Module.finrank ℚ K:ℝ)≤100*W Q.card^2∧(∀ E:Subfield ℂ,(∃ a c:ℂ,a≠0∧∀ x∈Q,a*x+c∈E)→ K≤ E)∧∀ x∈Q,IsIntegral ℤ (u*x+v)∧∃ z:K,(z:ℂ)=u*x+v∧∀ σ:K→+*ℂ,‖σ z‖≤ exp (exp (exp (ρ*W n))))→ let p (P:Finset ℂ) (K:Subfield ℂ) [NumberField K] (ρ:ℝ):=(let Y:=exp (ρ*W P.card); ∃(k r:ℕ) (β:Fin r→ℂ) (M:Fin r→ℕ) (U A:Finset ℂ) (f:ℂ→ℂ) (g:ℂ→ Fin r→ℤ),let B:=Fintype.piFinset fun i=>Icc (-(M i:ℤ)) (M i:ℤ); let v (u:Fin r→ℤ):=∑ i,(u i:ℂ)*β i; 0< k∧P.Nonempty∧((P-P).card:ℝ)≤ exp k*P.card∧(k:ℝ)≤ Y∧(r:ℝ)≤ Y∧(∀ i,0< M i)∧B.image v=U∧B.card=U.card∧U⊆4 • P-4 • P∧A⊆P∧(∀ p∈P,f p∈A)∧(∀ p∈P,∀ i,|(g p i:ℝ)|≤2*M i)∧(∀ p∈P,p=f p+v (g p))∧(A.card:ℝ)≤ exp Y∧(P.card:ℝ)≤ exp Y*U.card∧(U.card:ℝ)≤ exp Y*P.card)∧(∀z∈K,conj z∈K)∧(Module.finrank ℚ K:ℝ)≤100*W P.card^2∧(∀E:Subfield ℂ,(∃a c:ℂ,a≠0∧∀x∈P,a*x+c∈E)→ K≤ E)∧∀x∈P,IsIntegral ℤ x∧∃z:K,(z:ℂ)=x∧∀σ:K→+*ℂ,‖σ z‖≤ exp (exp (exp (ρ*W P.card))); ∀ρ:ℝ,0<ρ→∀ᶠ n:ℕ in atTop,∀P:Finset ℂ,P.card=n→ r P≤1/4→∃Q⊆P,n≤4*Q.card∧∃u v:ℂ,u≠0∧let V:=Q.image (fun x=>u*x+v); r V≤4*r P∧∃(K:Subfield ℂ) (_:NumberField K),p V K ρ

def H2 : Prop :=
let L:=fun n:ℕ=>log (2*(n:ℝ)); let W:=fun n:ℕ=>log (L n); let r:=fun P:Finset ℂ=>(distinctDistances P:ℝ)*√(L P.card)/P.card; let p (P:Finset ℂ) (K:Subfield ℂ) [NumberField K] (ρ:ℝ):=(let Y:=exp (ρ*W P.card); ∃(k r:ℕ) (β:Fin r→ℂ) (M:Fin r→ℕ) (U A:Finset ℂ) (f:ℂ→ℂ) (g:ℂ→ Fin r→ℤ),let B:=Fintype.piFinset fun i=>Icc (-(M i:ℤ)) (M i:ℤ); let v (u:Fin r→ℤ):=∑ i,(u i:ℂ)*β i; 0< k∧P.Nonempty∧((P-P).card:ℝ)≤ exp k*P.card∧(k:ℝ)≤ Y∧(r:ℝ)≤ Y∧(∀ i,0< M i)∧B.image v=U∧B.card=U.card∧U⊆4 • P-4 • P∧A⊆P∧(∀ p∈P,f p∈A)∧(∀ p∈P,∀ i,|(g p i:ℝ)|≤2*M i)∧(∀ p∈P,p=f p+v (g p))∧(A.card:ℝ)≤ exp Y∧(P.card:ℝ)≤ exp Y*U.card∧(U.card:ℝ)≤ exp Y*P.card)∧(∀z∈K,conj z∈K)∧(Module.finrank ℚ K:ℝ)≤100*W P.card^2∧(∀E:Subfield ℂ,(∃a c:ℂ,a≠0∧∀x∈P,a*x+c∈E)→ K≤ E)∧∀x∈P,IsIntegral ℤ x∧∃z:K,(z:ℂ)=x∧∀σ:K→+*ℂ,‖σ z‖≤ exp (exp (exp (ρ*W P.card))); let b:=fun (P:Finset ℂ) (T d:ℝ)=>∃(K:Subfield ℂ) (_:NumberField K),(∀z∈K,conj z∈K)∧(Module.finrank ℚ K:ℝ)≤ d∧∃(u v:ℂ) (_:u≠0) (h:∀z∈P,u*z+v∈K) (I:FractionalIdeal (𝓞 K)⁰ K) (R:(K→+*ℂ)→ℝ),I≠0∧(∀σ,0< R σ)∧(∀σ τ,(∀z,τ z=conj (σ z))→ R σ=R τ)∧log |(discr K:ℝ)|≤ T∧(∏ σ,R σ)≤(P.card:ℝ)*exp T*(FractionalIdeal.absNorm I:ℝ)∧(∀z (hz:z∈P) (σ:K→+*ℂ),‖σ ⟨u*z+v,h z hz⟩‖≤ R σ)∧(∀z (hz:z∈P),∃m:ℕ,1≤ m∧(m:ℝ)≤ exp T∧(m:K)*(⟨u*z+v,h z hz⟩:K)∈I);(∃ C:ℝ,1≤ C∧∀ P:Finset ℂ,∀ E⊆P ×ˢ P,∀(G:Finset (ℂ × ℂ)) (t N:ℝ),2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2→(∀ g∈G,‖g.1‖=1)→(∀ g∈G,t≤((E.filter fun p=>g.1*p.1+g.2=p.2).card:ℝ))→(G.card:ℝ)*t^2≤ C*N*E.card)→(∀(P:Finset ℂ) (g:ℂ→ℂ) (t m:ℕ) (U:Finset (ℂ × ℂ)),let c (u:ℂ × ℂ):=(P.filter fun x=>u.1*x+u.2=g x).card; P.Nonempty→0< t→(∀ u∈U,8*t≤ c u)→(∀ u∈U,c u≤ m)→(∑ u∈U,(c u:ℝ)^2)≤192*P.card^2/t+m*((P.card:ℝ)*t))→∀δ:ℝ,0<δ→δ≤0.01→∀ᶠ n:ℕ in atTop,∀P:Finset ℂ,P.card=n→ r P≤1→∀(K:Subfield ℂ)[NumberField K],p P K (0.00001*(1/(20/δ)))→∃Q⊆P,(1/20:ℝ)*P.card≤ Q.card∧b Q (exp (δ*W n)) (100*W n^2)

theorem main : H1 → H2 → OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H4_R1.H3 := by
  intro hc hb cover lines
  dsimp only
  intro sparse low δ hδ hδ'
  let ρ:ℝ := 0.00001*(1/(20/δ))
  have hρ:0<ρ := by dsimp [ρ]; positivity
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((hb sparse lines δ hδ hδ').and (eventually_ge_atTop 2))
  filter_upwards [hc cover low ρ hρ,eventually_ge_atTop (4*m)] with n hn hn' P he hr
  obtain ⟨A,ha,hl,u,v,hu,hs,K,nf,hprep⟩ := hn P he hr
  letI : NumberField K := nf
  let V := A.image (fun x=>u*x+v)
  have inj : Function.Injective (fun x:ℂ=>u*x+v) := by
    intro x y h
    exact mul_left_cancel₀ hu (add_right_cancel h)
  have hk:V.card=A.card := card_image_of_injective _ inj
  obtain ⟨ht,h₂⟩ := hm V.card (by omega)
  obtain ⟨Q,hq,hQ,hbox⟩ := ht V rfl (by linarith) K hprep
  obtain ⟨S,hS,heS,hB⟩ := Planar89Layout2.affine_box_lift A Q u v _ _ hu hq hbox
  have hd:V.card≤n := by rw [hk,←he]; exact card_le_card ha
  have hL:0<log (2*(V.card:ℝ)) := Real.log_pos (by exact_mod_cast (show 1<2*V.card by omega))
  have hw:log (log (2*(V.card:ℝ)))≤log (log (2*(n:ℝ))) := by
    apply log_le_log hL
    apply log_le_log (by positivity)
    exact_mod_cast (show 2*V.card≤2*n by omega)
  have hw0:0≤log (log (2*(V.card:ℝ))) := by
    apply log_nonneg
    have hfour:log (4:ℝ)≤log (2*(V.card:ℝ)) := log_le_log (by norm_num) (by exact_mod_cast (show 4≤2*V.card by omega))
    have hone:1≤log (4:ℝ) := by
      rw [le_log_iff_exp_le (by norm_num)]
      exact le_trans (le_of_lt Real.exp_one_lt_d9) (by norm_num)
    exact hone.trans hfour
  refine ⟨S,hS.trans ha,?_,prep_box_mono S _ _ _ _ ?_ ?_ hB⟩
  · rw [heS]
    change (1/20:ℝ)*V.card≤(Q.card:ℝ) at hQ
    rw [hk] at hQ
    have hl':(n:ℝ)≤4*A.card := by exact_mod_cast hl
    linarith
  · exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw hδ.le)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 hw 2) (by norm_num)

end OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H4_R1_H3_R1
