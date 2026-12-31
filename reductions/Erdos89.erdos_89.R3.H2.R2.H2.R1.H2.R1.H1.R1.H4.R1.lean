import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H2_R1_H1_R1
import Mathlib
/-!
固定距离的赋值计数。
根据 Liam Price 的形式化改编，Apache-2.0。
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
-/
open Filter Finset Real EuclideanGeometry NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate nonZeroDivisors

namespace OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H2_R1_H1_R1_H4_R1

/-- 同时归一化所有大素位，在两种复坐标下控制同一剩余类中的点数。 -/
def H1 : Prop :=
  let L (n:ℕ):=log (2*(n:ℝ))
    let W (n:ℕ):=log (L n)
    let r (P:Finset ℂ):=(distinctDistances P:ℝ)*√(L P.card)/P.card
    let T (i:Bool) (x:ℂ):=if i then conj x else x
    (∃ C:ℝ,1≤ C∧∀ P:Finset ℂ,∀ E⊆P ×ˢ  P,
    ∀ (G:Finset (ℂ × ℂ)) (t N:ℝ),2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2→
    (∀ g∈G,‖g.1‖=1)→
    (∀ g∈G,t≤((E.filter fun p=>g.1*p.1+g.2=p.2).card:ℝ))→
    (G.card:ℝ)*t^2≤ C*N*E.card)→
    ∀ j:ℝ,100≤ j→∃ A:ℝ,1≤ A∧∀ᶠ n:ℕ in atTop,∀ P:Finset ℂ,P.card=n→ r P≤1→
    ∀ (K:Subfield ℂ) [NumberField K],(∀ z∈K,conj z∈K)→∀ u v:ℂ,u≠0→(∀ x∈P,u*x+v∈K)→
    ∀ I:Finset (HeightOneSpectrum (𝓞 K)),(∀ i∈I,exp (A*W n)≤(ringChar (IsLocalRing.ResidueField (i.valuation K).valuationSubring):ℝ))→
    ∃ U⊆P,((P\U).card:ℝ)≤192*n/exp (0.001*W n)∧
    ∃ f:HeightOneSpectrum (𝓞 K)→ Bool→ℂ→ K,
    (∀ i b,∃ u:ℂ,u≠0∧∀ x∈P,∀ y∈P,((f i b x-f i b y:K):ℂ)=u*T b (x-y))∧∀ i∈I,
    let v:=i.valuation K
    let g (z:K):=if h:v z≤1 then IsLocalRing.residue _ (⟨z,h⟩:v.valuationSubring) else 0
    ∀ b,
    (∀ x∈U,v (f i b x)≤1)∧∀ t,((U.filter fun x=>g (f i b x)=t).card:ℝ)*exp (j*W n)< n

/-- 利用归一化和低重数估计限制固定距离下的赋值向量数。 -/
def H2 : Prop :=
  let L (n:ℕ):=log (2*(n:ℝ))
    let W (n:ℕ):=log (L n)
    let r (P:Finset ℂ):=(distinctDistances P:ℝ)*√(L P.card)/P.card
    let T (i:Bool) (x:ℂ):=if i then conj x else x
    let F (P:Finset ℂ) (n B:ℕ) (k b M:ℝ) (A:Finset ((ℂ × ℂ) × ℂ × ℂ)):=
    A⊆(P.offDiag ×ˢ P.offDiag).filter (fun z=>dist z.1.1 z.1.2=dist z.2.1 z.2.2)→
    (∀ z∈A,(P.filter fun x=>∃ t:ℝ,x-z.1.1=t*(z.1.2-z.1.1)).card≤ B)→
    (∀ z∈A,∀ i:Bool,let u:=(z.2.2-z.2.1)/(T i z.1.2-T i z.1.1);
    ((P.filter fun x=>u*T i x+(z.2.1-u*T i z.1.1)∈P).card:ℝ)≤ k*b^50)→
    (A.card:ℝ)≤ M*(B+1)*(1+log b)*n^3
    (∃ C:ℝ,1≤ C∧∀ P:Finset ℂ,∀ E⊆P ×ˢ  P,
    ∀ (G:Finset (ℂ × ℂ)) (t N:ℝ),2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2→
    (∀ g∈G,‖g.1‖=1)→
    (∀ g∈G,t≤((E.filter fun p=>g.1*p.1+g.2=p.2).card:ℝ))→
    (G.card:ℝ)*t^2≤ C*N*E.card)→
    ∀ M γ:ℝ,1≤ M→0<γ→γ≤0.001→∃ j:ℝ,100≤ j∧∀ᶠ n:ℕ in atTop,∀ P:Finset ℂ,P.card=n→ r P≤1→
    ∀ (K:Subfield ℂ) [NumberField K],(∀ z∈K,conj z∈K)→(Module.finrank ℚ K:ℝ)≤100*W n^3→
    ∀ u v:ℂ,u≠0→∀ f:ℂ→ K,(∀ x∈P,(f x:ℂ)=u*x+v)→
    ∀ I:Finset (HeightOneSpectrum (𝓞 K)),(∀ i∈I,exp (j*W n)≤(ringChar (IsLocalRing.ResidueField (i.valuation K).valuationSubring):ℝ))→
    (∃ E⊆P,((P\E).card:ℝ)≤ exp (-W n/200)*n∧
    ∀ U⊆E,∀ A B,F U n B (√n) (exp (exp (450*(W n/100)/10000))) M A)→
    (∃ U⊆P,((P\U).card:ℝ)≤192*n/exp (0.001*W n)∧
    ∃ f:HeightOneSpectrum (𝓞 K)→ Bool→ℂ→ K,
    (∀ i b,∃ u:ℂ,u≠0∧∀ x∈P,∀ y∈P,((f i b x-f i b y:K):ℂ)=u*T b (x-y))∧∀ i∈I,
    let v:=i.valuation K
    let g (z:K):=if h:v z≤1 then IsLocalRing.residue _ (⟨z,h⟩:v.valuationSubring) else 0
    ∀ b,
    (∀ x∈U,v (f i b x)≤1)∧∀ t,((U.filter fun x=>g (f i b x)=t).card:ℝ)*exp (j*W n)< n)→
    ∃ D⊆P.offDiag,((P ×ˢ P\D).card:ℝ)≤ exp (-0.0005*W n)*(n:ℝ)^2∧
    ∀ S⊆D,∀ a:ℝ,(∀ s∈S,dist s.1 s.2=a)→
    ((S.image fun s i => (i:I).val.valuation K (f s.2-f s.1)).card:ℝ)≤ exp (exp (6*γ*W n))

theorem main : H1 → H2 → OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H2_R1_H1_R1.H4 := by
  intro hn hi hs h
  obtain ⟨M,hM,hv⟩ := h
  intro γ hg hu
  obtain ⟨j,hj,hi⟩ := hi hs M γ hM hg hu
  obtain ⟨A,hA,ha⟩ := hn hs j hj
  refine ⟨max A j,hA.trans (le_max_left _ _),?_⟩
  have ht : Tendsto (fun n:ℕ => log (log (2*(n:ℝ)))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0:ℝ)<2 by norm_num)))
  filter_upwards [hi,ha,hv,ht.eventually_ge_atTop 0] with n hi ha hv hw' P hp hr K nf hK hd u v hu f hf I hI
  have hm : ∀ w ≤ max A j, ∀ i ∈ I, exp (w * (log (log (2*(n:ℝ))))) ≤
      (ringChar (IsLocalRing.ResidueField (i.valuation K).valuationSubring):ℝ) := by
    intro w hw i h
    exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hw hw')).trans (hI i h)
  exact hi P hp hr K hK hd u v hu f hf I (hm j (le_max_right _ _)) (hv P hp hr)
    (ha P hp hr K hK u v hu (fun x h => hf x h ▸ (f x).2) I (hm A (le_max_left _ _)))

end OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H2_R1_H1_R1_H4_R1
