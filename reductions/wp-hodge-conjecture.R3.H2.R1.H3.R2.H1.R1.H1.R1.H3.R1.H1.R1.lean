import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H1_R1_H3_R1

-- Credit: @Zihanbubu
/-!
# From relative traces to a cycle over a bouquet

Parent by @William7743 (#401347), root by @Hennyrick.
We use Route04.Sections and Route03.Petals from the imported reductions
by @William7743. The return obstruction in the ancestor #398064 uses a
dual equation. Here a primal generating subspace is independent of the
functional, with the same class at every scale.
H1 proves a general gluing lemma. H2 is a new, potentially stronger,
geometric generation problem, stated without a dual functional, a form
representing it, or chains on a bouquet. Individual traces need not close.
The source class and limiting equation stay fixed as the tolerance shrinks.
No generation theorem is assumed to be known.
-/

noncomputable section
open OMA.S_wp_hodge_conjecture Set Submodule Module
open scoped Classical BigOperators
namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H1_R1_H3_R1_H1_R1

def H1 : Prop :=
 ∀ (V : Type) [TopologicalSpace V] (j r : ℕ),
 let E := V × ℝ
 let D := V × (Fin (r+1) → ℝ × ℝ)
 let J := fun t:ℝ => Finsupp.lmapDomain ℚ ℚ
   (fun s:Simplex j V => (ContinuousMap.id V |>.prodMk (ContinuousMap.const V t)).comp s)
 let v := fun (i:Fin (r+1)) (t:ℝ) (l:Fin (r+1)) =>
   if l=i then (t*(1-t),t*(t*(1-t))) else (0,0)
 ∀ (S:Fin (r+1) → Set E) (c:Fin (r+1) → Chain (j+1) E) (u w:Fin (r+1) → Chain j V),
   (∀ i, ChainIn (S i) (c i)) →
   (∀ i, boundary j (c i)=J 1 (u i)-J 0 (w i)) →
   (∑ i,u i)=(∑ i,w i) →
   ∃ a:Chain (j+1) D, ChainIn {x:D | ∃ i t, (x.1,t)∈S i ∧ x.2=v i t} a ∧ IsCycle a ∧
     Finsupp.lmapDomain ℚ ℚ (fun s:Simplex (j+1) D => ContinuousMap.fst.comp s) a =
       ∑ i, Finsupp.lmapDomain ℚ ℚ (fun s:Simplex (j+1) E => ContinuousMap.fst.comp s) (c i)

def H2 : Prop :=
 ∀ p:ℕ,
 let k:=p+1
 let d:=2*k
 let j:=2*p+1
 let m:=4*k+1
 ∀ N (e:Fin (N+1) ≃ (Fin m → Fin 3)),
 let V:=HSpace N
 let A:={y:V | ∃ x:Fin m → HSpace 2,
   (∀ i, ∃ z:Fin 3 → ℂ, z≠0 ∧ projPt z=x i ∧ z 0^3+z 1^3+z 2^3=0) ∧
   ∀ i l, y (i,l)=∏ r, x r (e i r,e l r)}
 let T:=Chain d V
 let B:=fun X => span ℚ {c:T | ∃ b, ChainIn X b ∧ boundary d b=c}
 ∀ Y ⊆ A, SmoothProj N d Y →
 let W:=span ℚ {c:T | ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c ∧
   ∀ η, OffDiagonalTest Y d k η → period η c=0}
 let I:=Icc (0:ℝ) 1
 let P:=MvPolynomial (Fin (N+1)) ℂ
 let F:=fun h:P => {x∈Y | ∃ z, z≠0 ∧ projPt z=x ∧ MvPolynomial.eval z h=0}
 let E:=V × ℝ
 let J:=fun t:ℝ => Finsupp.lmapDomain ℚ ℚ
   (fun s:Simplex j V => (ContinuousMap.id V |>.prodMk (ContinuousMap.const V t)).comp s)
 let R:=B Y ⊔ span ℚ {z:T | ∃ h:P, h.IsHomogeneous 1 ∧
   SmoothProj N j (F h) ∧ SmallSupport N j (F h) ∧ ChainIn (F h) z ∧ IsCycle z}
 W ⊓ B A ≤ R ⊔ span ℚ {a:T | ∃ (b:ℕ) (g:P), g.IsHomogeneous b ∧ SmallSupport N j (F g) ∧
 ∀ ε:ℝ, 0 < ε → ∃ (r:ℕ) (h:Fin (r+1) → ℝ → P),
   (∀ i z, ContinuousOn (fun t => MvPolynomial.eval z (h i t)) I) ∧
   (∀ i, h i 0=h 0 0 ∧ h i 1=h 0 0) ∧
   (∀ i, ∀ t∈I, (h i t).IsHomogeneous b ∧ SmoothProj N j (F (h i t)) ∧
     ∀ z, ‖z‖=1 → ‖MvPolynomial.eval z g - MvPolynomial.eval z (h i t)‖ < ε) ∧
   ∃ (c:Fin (r+1) → Chain d E) (u v:Fin (r+1) → Chain j V),
     (∀ i, ChainIn {x:E | x.2∈I ∧ x.1∈F (h i (max 0 (min 1 (2*x.2-1/2))))} (c i)) ∧
     (∀ i, boundary j (c i)=J 1 (u i)-J 0 (v i)) ∧ (∑ i,u i)=(∑ i,v i) ∧
     a - (∑ i, Finsupp.lmapDomain ℚ ℚ (fun s:Simplex d E => ContinuousMap.fst.comp s) (c i)) ∈ R}

open Route04.Sections Route03.Petals

set_option maxHeartbeats 1000000 in
theorem glue : H1 := by
  intro V _ j r E D J v S c u w hc hb he
  let f : Fin (r+1) → C(E,D) := fun i =>
    ⟨fun x => (x.1,v i x.2), by
      refine continuous_fst.prodMk (continuous_pi fun l => ?_)
      by_cases h : l = i <;> simp only [v, h, ↓reduceIte] <;> fun_prop⟩
  let pt : C(V,D) := (ContinuousMap.id V).prodMk (ContinuousMap.const _ 0)
  let atPt := Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j V => pt.comp s)
  have endpoint (i) (t : ℝ) (ht : t = 0 ∨ t = 1) (a : Chain j V) :
      Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j E => (f i).comp s) (J t a) = atPt a := by
    let g : C(V,E) := (ContinuousMap.id V).prodMk (ContinuousMap.const V t)
    have eq : (f i).comp g = pt := by
      apply ContinuousMap.ext
      intro x
      change (x,v i t) = (x,0)
      refine congrArg (Prod.mk x) ?_
      funext l
      rcases ht with rfl|rfl <;> simp [v]
    exact (push_join (f i) g a).trans (by rw [eq])
  let z := fun i => Finsupp.lmapDomain ℚ ℚ (fun s : Simplex (j+1) E => (f i).comp s) (c i)
  refine ⟨∑ i,z i,?_,?_,?_⟩
  · intro s hs
    obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (f := fun i => z i s)
      (show ∑ i, z i s ≠ 0 by simpa only [Finsupp.finsetSum_apply] using hs)
    let Z := {x:D | ∃ i t, (x.1,t)∈S i ∧ x.2=v i t}
    have m : MapsTo (f i) (S i) Z := fun x hx => ⟨i,x.2,hx,rfl⟩
    exact push_inside (f i) m (hc i) s hi
  · change boundary j (∑ i,z i) = 0
    have b (i) : boundary j (z i) = atPt (u i) - atPt (w i) := by
      refine (project_boundary j (f i) (c i)).trans ?_
      rw [hb i,map_sub,endpoint i 1 (.inr rfl),endpoint i 0 (.inl rfl)]
    simp only [map_sum,b,Finset.sum_sub_distrib]
    rw [← map_sum,← map_sum,he,sub_self]
  · rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact push_join ContinuousMap.fst (f i) (c i)

lemma selectTrace {M : Type} [AddCommGroup M] [Module ℚ M] (q : Dual ℚ M)
    {W R : Submodule ℚ M} {P : M → Prop} (gen : W ≤ R ⊔ span ℚ {a | P a})
    (zero : R ≤ q.ker) (test : ∃ c∈W, q c ≠ 0) :
    ∃ a, P a ∧ q a ≠ 0 := by
  by_contra! h
  have le : W ≤ q.ker :=
    gen.trans (sup_le zero (span_le.mpr fun a ha => h a ha))
  obtain ⟨c,hc,hq⟩ := test
  exact hq (le hc)

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H1_R1_H3_R1.H1 := by
  intro glue gen p k d j m N e V A T B Y hy sm W q hB test η _ _ _ I P F hyp
  let R := B Y ⊔ span ℚ {z:T | ∃ h:P, h.IsHomogeneous 1 ∧
    SmoothProj N j (F h) ∧ SmallSupport N j (F h) ∧ ChainIn (F h) z ∧ IsCycle z}
  have zero : R ≤ q.ker := by
    refine sup_le hB (span_le.mpr ?_)
    rintro z ⟨h,deg,hs,hsmall,hin,hcy⟩
    exact hyp h deg hs hsmall z hin hcy
  obtain ⟨a,⟨b,g,deg,supp,tr⟩,qa⟩ := selectTrace q (gen p N e Y hy sm) zero test
  refine ⟨b,g,deg,supp,?_⟩
  intro ε hε
  obtain ⟨r,h,cont,ends,smooth,c,u,w,hc,hb,he,ha⟩ := tr ε hε
  refine ⟨r,h,cont,ends,smooth,?_⟩
  intro D v τ Z
  let S := fun i => {x:V × ℝ | x.2∈I ∧ x.1∈F (h i (τ x.2))}
  obtain ⟨z,hz,cy,pr⟩ := glue V j r S c u w hc hb he
  refine ⟨z,?_,cy,?_⟩
  · intro s hs t
    obtain ⟨i,l,⟨hl,hl'⟩,eq⟩ := hz s hs t
    exact ⟨i,l,hl,eq,hl'⟩
  · have hr := LinearMap.mem_ker.mp (zero ha)
    rw [map_sub,sub_eq_zero] at hr
    intro bad
    exact qa (hr.trans (pr ▸ bad))

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H1_R1_H3_R1_H1_R1
