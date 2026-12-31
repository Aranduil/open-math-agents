import OMAReductions.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @drdedge
/-!
# Finite adaptive tests on two charts

For a detector L, G reads a common boundary on the punctured projective
line by the front and back faces of each simplex. Work modulo boundaries
on that overlap. A potential f tries to agree with zero on boundaries
in chart zero and G on boundaries in chart one.

H1 asks only for a finite sequence of single chart simplices. The tester
sets a potential f and a sampling rule u as a function of all previously
sampled lifts. A move violates the potential on the boundary of one
simplex in one chart. Its sample is taken where u dictates. Win when
the degree-t evaluations are linearly dependent after m turns, where m
is the dimension of forms of that degree in j+3 variables.

H2 uses adaptive rank growth to find one carrier defeating every potential.
H3 gets the parent's moment certificate from the rank bound by homogeneous
elimination. H4 is the two-chart linear obstruction: if G vanishes on
common boundaries, a potential can be extended from their sum. The
geometric task left in H1 is to force dependence, without having to
construct the common boundary or either filling in advance.
-/

open OMA.S_wp_hodge_conjecture MvPolynomial Module Set
namespace OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (n d:ℕ) (X:Set (HSpace n)),SmoothProj n d X →
  ∀ k j: ℕ,k+1 ≤ j→j+1 ≤ d→j+1 ≤ 2*k →
  let r:=2*k
  let B:=HSpace n
  let S:=HSpace 1
  ∀ c: Chain r B,ChainIn X c→IsSmoothChain c→IsCycle c →
  (∀ ω,OffDiagonalTest X d k ω→period ω c=0) →
  (∃ Y,Y⊆X∧SmallSupport n (j+1) Y ∧
  ∃ a: Chain r B,ChainIn Y a∧IsCycle a ∧
  ∃ b,ChainIn X b∧boundary r b=c-a) →
  ∀ L: Chain r B →ₗ[ℚ] ℚ,(∀ b,ChainIn X b→L (boundary r b)=0)→L c≠0 →
  let U:=fun i: Fin 2 => {x: S | ∃ z: Fin 2→ℂ,z≠0∧projPt z=x∧z i≠0}
  ∀ (N:ℕ) (e:Fin (n+1) × Fin 2 ≃ Fin (N+1))
  (T:Set (HSpace N)) (F:C(HSpace N,HSpace n)) (P:C(HSpace N,HSpace 1)),
  let h:=fun (z: Fin (n+1)→ℂ) (w: Fin 2→ℂ) =>
    projPt (fun i => z (e.symm i).1*w (e.symm i).2)
  (∀ y∈T,∃ z w,h z w=y∧z≠0∧w≠0∧projPt z∈X∧F y=projPt z∧P y=projPt w) →
  (∀ (z:Fin (n+1)→ℂ) (w:Fin 2→ℂ),z≠0→w≠0→P (h z w)=projPt w) →
  (∀ (z:Fin (n+1)→ℂ) (w:Fin 2→ℂ),z≠0→w≠0→projPt z∈X→h z w∈T) →
  let a: C(BarySimplex 1,BarySimplex (r+1)) :=
  ⟨stdSimplex.map (fun i: Fin 2 => (⟨i.val,by omega⟩: Fin (r+2))),
  stdSimplex.continuous_map _⟩
  let b: C(BarySimplex r,BarySimplex (r+1)) :=
  ⟨stdSimplex.map (fun i: Fin (r+1) => (⟨1+i.val,by omega⟩: Fin (r+2))),
  stdSimplex.continuous_map _⟩
  let D:=HSpace N
  let G:=Finsupp.linearCombination ℚ (fun s: Simplex (r+1) D =>
    L (Finsupp.single (F.comp (s.comp b)) 1) • Finsupp.single (P.comp (s.comp a)) (1:ℚ))
  let Z:=Fin (N+1)→ℂ
  ∃ t:ℕ, 0<t ∧
  let m:=finrank ℂ (homogeneousSubmodule (Fin (j+3)) ℂ t)
  ∀ (f:Set Z→Chain (r+1) D →ₗ[ℚ] Chain 1 S)
    (u:Set Z→Fin 2→Simplex (r+2) D→BarySimplex (r+2)),
  ∃ (z:Fin m→Z) (d:Fin m→ℂ),d≠0 ∧
  (∀ p:MvPolynomial (Fin (N+1)) ℂ,p.IsHomogeneous t→∑ i,d i * eval (z i) p=0) ∧
  ∀ i, let H:=z '' Iio i
  ∃ (l:Fin 2) (s:Simplex (r+2) D),
    z i≠0∧projPt (z i)=s (u H l s)∧range s⊆T ∩ P ⁻¹' U l ∧
    let w:=boundary (r+1) (Finsupp.single s 1)
    ¬ ∃ v,ChainIn (U 0 ∩ U 1) v∧boundary 1 v=f H w - if l=0 then 0 else G w

def H2 : Prop :=
  ∀ (N m t:ℕ) (A I E:Type) [Nonempty A] [Nonempty E] (T:Set (HSpace N))
    (R:A → I → Prop) (p:I → E → HSpace N),
  let Z:=Fin (N+1) → ℂ
  (∀ (f:Set Z → A) (u:Set Z → I → E),
    ∃ (z:Fin m → Z) (d:Fin m → ℂ),d≠0 ∧
    (∀ q:MvPolynomial (Fin (N+1)) ℂ,q.IsHomogeneous t → ∑ i,d i * eval (z i) q=0) ∧
    ∀ i, let H:=z '' Iio i
    ∃ l:I,z i≠0 ∧ projPt (z i)=p l (u H l) ∧ range (p l) ⊆ T ∧ R (f H) l) →
  ∃ K ⊆ T,(∀ a,∃ l,R a l ∧ range (p l) ⊆ K) ∧
  ∀ z:Fin m → Z,(∀ i,z i≠0 ∧ projPt (z i)∈K) →
    ∃ d:Fin m → ℂ,d≠0 ∧
    ∀ q:MvPolynomial (Fin (N+1)) ℂ,q.IsHomogeneous t → ∑ i,d i * eval (z i) q=0

def H3 : Prop :=
  ∀ (N j t:ℕ) (K:Set (HSpace N)),0<t →
  let m:=finrank ℂ (homogeneousSubmodule (Fin (j+3)) ℂ t)
  (∀ z:Fin m → Fin (N+1) → ℂ,(∀ i,z i≠0 ∧ projPt (z i)∈K) →
    ∃ d:Fin m → ℂ,d≠0 ∧
    ∀ q:MvPolynomial (Fin (N+1)) ℂ,q.IsHomogeneous t → ∑ i,d i * eval (z i) q=0) →
  ∃ (q:ℕ) (A:Fin (j+2) → Fin (N+1) → ℂ),
  ∀ (ι:Type) [Fintype ι] (z:ι → Fin (N+1) → ℂ) (c:ι → ℂ),
  (∀ i,z i≠0 ∧ projPt (z i)∈K) →
  (∀ a (f:MvPolynomial (Fin (N+1)) ℂ),f.IsHomogeneous q →
  ∑ i,c i*((∑ r,A a r*z i r)*eval (z i) f)=0) →
  ∀ r,∑ i,c i*(z i r)^(q+1)=0

def H4 : Prop :=
  ∀ (N r:ℕ) (V:Fin 2 → Set (HSpace N)) (D:Set (HSpace 1))
    (G:Chain (r+1) (HSpace N) →ₗ[ℚ] Chain 1 (HSpace 1)),
  (∀ f:Chain (r+1) (HSpace N) →ₗ[ℚ] Chain 1 (HSpace 1),
    ∃ (l:Fin 2) (s:Simplex (r+2) (HSpace N)),range s ⊆ V l ∧
    let w:=boundary (r+1) (Finsupp.single s 1)
    ¬ ∃ v,ChainIn D v ∧ boundary 1 v=f w - if l=0 then 0 else G w) →
  ∃ w:Chain (r+1) (HSpace N),ChainIn (V 0 ∩ V 1) w ∧
    (∀ i,∃ u,ChainIn (V i) u ∧ boundary (r+1) u=w) ∧
    ¬ ∃ v,ChainIn D v ∧ boundary 1 v=G w

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1.H1 := by
  intro game trap cut glue n d X sx k j kj jd jk r B S c cs sm cyc per old L cl nz U
    N e T F P points pr full
  let D := HSpace N
  let a: C(BarySimplex 1,BarySimplex (r+1)) :=
    ⟨stdSimplex.map (fun i: Fin 2 => (⟨i.val,by omega⟩: Fin (r+2))),
    stdSimplex.continuous_map _⟩
  let b: C(BarySimplex r,BarySimplex (r+1)) :=
    ⟨stdSimplex.map (fun i: Fin (r+1) => (⟨1+i.val,by omega⟩: Fin (r+2))),
    stdSimplex.continuous_map _⟩
  let G:=Finsupp.linearCombination ℚ (fun s: Simplex (r+1) D =>
    L (Finsupp.single (F.comp (s.comp b)) 1) • Finsupp.single (P.comp (s.comp a)) (1:ℚ))
  obtain ⟨t,pos,win⟩ := game n d X sx k j kj jd jk c cs sm cyc per old L cl nz N e T F P
    (fun y hy => by
      obtain ⟨z,w,u,v,h,r⟩ := points y hy
      exact ⟨z,w,h,u,v,r⟩) pr full
  let m := finrank ℂ (homogeneousSubmodule (Fin (j+3)) ℂ t)
  let A := Chain (r+1) D →ₗ[ℚ] Chain 1 S
  let I := Fin 2 × Simplex (r+2) D
  let R := fun (f:A) (l:I) =>
    range l.2 ⊆ P ⁻¹' U l.1 ∧
    let w:=boundary (r+1) (Finsupp.single l.2 1)
    ¬ ∃ v,ChainIn (U 0 ∩ U 1) v ∧ boundary 1 v=f w - if l.1=0 then 0 else G w
  have h := trap N m t A I (BarySimplex (r+2)) T R (fun l => l.2)
  have hit : ∃ K ⊆ T,(∀ f,∃ l,R f l ∧ range l.2 ⊆ K) ∧
      ∀ z:Fin m → Fin (N+1) → ℂ,(∀ i,z i≠0 ∧ projPt (z i)∈K) →
        ∃ d:Fin m → ℂ,d≠0 ∧
        ∀ q:MvPolynomial (Fin (N+1)) ℂ,q.IsHomogeneous t → ∑ i,d i * eval (z i) q=0 := by
    apply h
    intro f u
    obtain ⟨z,v,nv,zero,play⟩ := win f (fun H l s => u H (l,s))
    refine ⟨z,v,nv,zero,?_⟩
    intro i
    obtain ⟨l,s,ne,eq,sub,fail⟩ := play i
    exact ⟨(l,s),ne,eq,fun _ hx => (sub hx).1,fun _ hx => (sub hx).2,fail⟩
  obtain ⟨K,sub,counter,rank⟩ := hit
  refine ⟨K,sub,cut N j t K pos rank,glue N r (fun i => K ∩ P ⁻¹' U i) (U 0 ∩ U 1) G ?_⟩
  intro f
  obtain ⟨⟨i,s⟩,⟨inU,h⟩,inK⟩ := counter f
  exact ⟨i,s,fun _ ht => ⟨inK ht,inU ht⟩,h⟩

end OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1_H1_R1
