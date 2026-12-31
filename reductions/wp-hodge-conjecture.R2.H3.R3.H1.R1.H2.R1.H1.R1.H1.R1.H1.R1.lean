import OMAReductions.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge
/-!
# Finite nonadaptive probes for primitive detection

H1 asks only for simultaneous responses to a finite batch of scalar
potentials. The responses lie in small balls about a common collection
of projectors satisfying approximate rank tests on any finite collection
of homogeneous polynomials. No compatible
choice for distinct batches or scales is required.

H2 takes a compact limit of samples and unit approximate relations.
In that limit every homogeneous test vanishes exactly. The overlap
closure needed by H4 follows directly from the cap identity.
H3 encloses this cloud in a projective carrier of the same rank bound.
H4 is the geometric step. A potential exact on the carrier extends to
a neighbourhood for the two buffered charts, contradicting the limit
property. Thus an exact carrier response exists for every individual
potential. The finite recursion then handles the full adaptive game.
The batch existence assertion in H1 remains the open detection problem.
-/
open OMA.S_wp_hodge_conjecture MvPolynomial Module Set
namespace OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  ∃ τ:Chain 1 S→ₗ[ℚ] ℚ,(∀ v,ChainIn (U 0∩U 1) v→τ (boundary 1 v)=0) ∧
  ∀ (ε:ℝ),0<ε→∀ E:Finset (MvPolynomial (Fin (N+1)) ℂ),∀ D':Finset (Chain (r+1) D→ₗ[ℚ] ℚ),
  ∃ W:Set Z,(∀ z∈W,‖z‖=1 ∧ projPt z∈T) ∧
  (∀ z:Fin m→W,∃ d:Fin m→ℂ,‖d‖=1 ∧ ∀ p∈E,p.IsHomogeneous t→‖∑ i,d i * eval (z i).val p‖≤ε) ∧
  ∀ f∈D',∃ (l:Fin 2) (s:Simplex (r+2) D),
  ∃ z∈W,(∀ x,s x∈T ∧ 1≤3*‖P (s x) (l,l)‖ ∧ dist (s x) (projPt z)<ε) ∧
  let w:=boundary (r+1) (Finsupp.single s 1)
  f w ≠ if l=0 then 0 else τ (G w)

def H2 : Prop :=
  ∀ (N m t:ℕ) (A:Type) [Nonempty A] (T:Set (HSpace N)),IsClosed T →
  let Z:=Fin (N+1)→ℂ
  let dep := fun (W:Set Z) => ∀ z:Fin m→W, ∃ d:Fin m→ℂ,d≠0 ∧
    ∀ p:MvPolynomial (Fin (N+1)) ℂ,p.IsHomogeneous t→∑ i,d i * eval (z i).val p=0
  ∀ R:A→Set (HSpace N)→Prop, (∀ a U V, U⊆V→R a U→R a V)→
  (∀ ε:ℝ,0<ε→∀ E:Finset (MvPolynomial (Fin (N+1)) ℂ),∀ D':Finset A,∃ W:Set Z,(∀ z∈W,‖z‖=1∧projPt z∈T)∧
    (∀ z:Fin m→W,∃ d:Fin m→ℂ,‖d‖=1 ∧ ∀ p∈E,p.IsHomogeneous t→‖∑ i,d i * eval (z i).val p‖≤ε) ∧
    ∀ a∈D',∃ z∈W,R a (Metric.ball (projPt z) ε)) →
  ∃ W:Set Z,(∀ z∈W,‖z‖=1∧projPt z∈T)∧ dep W ∧
    ∀ a V,IsOpen V→projPt '' W ⊆ V→ R a V

def H3 : Prop :=
  ∀ (n N:ℕ) (e:Fin (n+1) × Fin 2 ≃ Fin (N+1))
  (X:Set (HSpace n)) (T:Set (HSpace N)), ProjAlg n X →
  let h:=fun (z: Fin (n+1)→ℂ) (w: Fin 2→ℂ) =>
    projPt (fun i => z (e.symm i).1*w (e.symm i).2)
  (∀ y∈T,∃ z w,h z w=y∧z≠0∧w≠0∧projPt z∈X) →
  (∀ (z:Fin (n+1)→ℂ) (w:Fin 2→ℂ),z≠0→w≠0→projPt z∈X→h z w∈T) →
  ProjAlg N T ∧ IsClosed T ∧
  ∀ (m t:ℕ) (W:Set (Fin (N+1)→ℂ)),projPt '' W⊆T →
  (∀ z:Fin m→W,∃ d:Fin m→ℂ,d≠0 ∧
    ∀ p:MvPolynomial (Fin (N+1)) ℂ,p.IsHomogeneous t→∑ i,d i * eval (z i).val p=0) →
  ∃ K,ProjAlg N K ∧ K⊆T ∧ projPt '' W⊆K ∧
    ∀ z:Fin m→Fin (N+1)→ℂ,(∀ i,z i≠0 ∧ projPt (z i)∈K) →
    ∃ d:Fin m→ℂ,d≠0 ∧
    ∀ p:MvPolynomial (Fin (N+1)) ℂ,p.IsHomogeneous t→∑ i,d i * eval (z i) p=0

def H4 : Prop :=
  ∀ (N r:ℕ) (T K:Set (HSpace N)),ProjAlg N T→ProjAlg N K→ K⊆T→
  ∀ (B C:Fin 2→Set (HSpace N)), (∀ l,IsClosed (B l) ∧ IsOpen (C l) ∧ B l⊆C l) →
  let D:=HSpace N
  ∀ A:Chain (r+1) D→ₗ[ℚ] ℚ,(∀ v, ChainIn (T∩(C 0∩C 1)) v → A (boundary (r+1) v)=0) →
  (∃ f:Chain (r+1) D→ₗ[ℚ] ℚ,∀ (l:Fin 2) (s:Simplex (r+2) D), (∀ x,s x∈K∩C l)→
    let w:=boundary (r+1) (Finsupp.single s 1)
    f w=if l=0 then 0 else A w)→
  ∃ V,IsOpen V∧K⊆V∧∃ f':Chain (r+1) D→ₗ[ℚ] ℚ,∀ (l:Fin 2) (s:Simplex (r+2) D),
    (∀ x,s x∈T∧s x∈B l∧s x∈V)→
    let w:=boundary (r+1) (Finsupp.single s 1)
    f' w=if l=0 then 0 else A w


open OMA.R_wp_hodge_conjecture_R2_H3_R3 in
lemma scalar_closed {n N r : ℕ}
    {X : Set (HSpace n)} {T : Set (HSpace N)} {O : Set (HSpace 1)}
    (P:C(HSpace N,HSpace 1)) (F:C(HSpace N,HSpace n)) (pushX: MapsTo F T X)
    (L:Chain r (HSpace n) →ₗ[ℚ] ℚ) (cl:∀ b,ChainIn X b→L (boundary r b)=0)
    (τ:Chain 1 (HSpace 1) →ₗ[ℚ] ℚ) (kill:∀ b,ChainIn O b→τ (boundary 1 b)=0) :
    let a: C(BarySimplex 1,BarySimplex (r+1)) :=
    ⟨stdSimplex.map (fun i: Fin 2 => (⟨i.val,by omega⟩: Fin (r+2))),
    stdSimplex.continuous_map _⟩
    let b: C(BarySimplex r,BarySimplex (r+1)) :=
    ⟨stdSimplex.map (fun i: Fin (r+1) => (⟨1+i.val,by omega⟩: Fin (r+2))),
    stdSimplex.continuous_map _⟩
    let D:=HSpace N
    let G:=Finsupp.linearCombination ℚ (fun s: Simplex (r+1) D =>
      L (Finsupp.single (F.comp (s.comp b)) 1) • Finsupp.single (P.comp (s.comp a)) (1:ℚ))
    ∀ v, ChainIn (T∩P ⁻¹' O) v → τ (G (boundary (r+1) v))=0 := by
  intro a b D G v hin
  -- Specialize the cap argument of the ancestor R2.H3.R3 to the overlap.
  let fr : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex p V :=
    fun {V} [_] p t {j} d s => s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩
  let bk : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex t V :=
    fun {V} [_] p t {j} d s => s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩
  let C₀ : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → (Chain p V →ₗ[ℚ] ℚ) → Chain j V →ₗ[ℚ] Chain t V :=
    fun {V} [_] p t {j} d α => Finsupp.linearCombination ℚ fun s =>
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ)
  have hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩ := by
    intros
    rfl
  have hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩ := by
    intros
    rfl
  have hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ) := by
    intros
    simp only [C₀,Finsupp.linearCombination_single,one_smul]
  let α := τ.comp (Finsupp.lmapDomain ℚ ℚ (fun s:Simplex 1 D => P.comp s))
  let β := L.comp (Finsupp.lmapDomain ℚ ℚ (fun s:Simplex r D => F.comp s))
  let Y := T ∩ P ⁻¹' O
  have hα (u : Chain 2 D) (hu:ChainIn Y u) : α (boundary 1 u)=0 := by
    change τ (Finsupp.mapDomain (fun s:Simplex 1 D => P.comp s) (boundary 1 u))=0
    rw [← push_boundary]
    apply kill
    intro s hs x
    obtain ⟨y,hy,e⟩ := push_in P hu s hs x
    exact e ▸ hy.2
  have hβ (u : Chain (r+1) D) (hu:ChainIn Y u) : β (boundary r u)=0 := by
    change L (Finsupp.mapDomain (fun s:Simplex r D => F.comp s) (boundary r u))=0
    rw [← push_boundary]
    apply cl
    intro s hs x
    obtain ⟨y,hy,e⟩ := push_in F hu s hs x
    exact e ▸ pushX hy.1
  have pair : τ.comp G = β.comp (C₀ 1 r rfl α) := by
    apply map_ext
    intro s
    rw [LinearMap.comp_apply,LinearMap.comp_apply,hc]
    simp only [G,Finsupp.linearCombination_single,one_smul,map_smul,α,β,
      LinearMap.comp_apply,smul_eq_mul]
    change L _ * τ _ = τ (Finsupp.mapDomain _ (Finsupp.single _ 1)) *
      L (Finsupp.mapDomain _ (Finsupp.single _ 1))
    rw [Finsupp.mapDomain_single,Finsupp.mapDomain_single,mul_comm]
    rfl
  have van : C₀ 2 r rfl (α.comp (boundary 1)) v = 0 :=
    cap_zero hf hc (show r+2=r+2 from rfl) (α.comp (boundary 1)) hin hα
  change (τ.comp G) (boundary (r+1) v) = 0
  rw [pair,LinearMap.comp_apply,cap_boundary hf hb hc (show r+1=r+1 from rfl),van,zero_add,map_smul,
    hβ _ (cap_in hb hc (show r+1+1=r+2 from rfl) α hin),smul_zero]

lemma play {Z : Type} (m : ℕ) (P : Set Z → Z → Prop)
    (h : ∀ H, ∃ z, P H z) : ∃ z : Fin m → Z, ∀ i, P (z '' Iio i) (z i) := by
  classical
  choose next hn using h
  let step := fun (i : Fin m) (f : (k : Fin m) → k < i → Z) =>
    next {x | ∃ k, ∃ e : k < i, f k e = x}
  let wf : WellFounded ((· < ·) : Fin m → Fin m → Prop) := wellFounded_lt
  let z : Fin m → Z := wf.fix step
  refine ⟨z,fun i => ?_⟩
  have eq : z i = next (z '' Iio i) := by
    calc
      z i = step i (fun j _ => z j) := wf.fix_eq step i
      _ = next (z '' Iio i) := by
        unfold step
        congr 1
        ext x
        simp
  rw [eq]
  exact hn _

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro batch limit hull tube n d X sx k j kj jd jk r B S c cs sm cyc per old L cl nz U
    N e T F P h points pr full a b D G Z
  obtain ⟨t,ht,τ,kill,tests⟩ := batch n d X sx k j kj jd jk c cs sm cyc per old
    L cl nz N e T F P points pr full
  refine ⟨t,ht,?_⟩
  intro m f u
  obtain ⟨alg,ct,cut⟩ := hull n N e X T sx.1 (by
    intro y hy
    obtain ⟨z,w,eq,hz,hw,hx,_⟩ := points y hy
    exact ⟨z,w,eq,hz,hw,hx⟩) full
  have pushX : MapsTo F T X := by
    intro y hy
    obtain ⟨z,w,_,_,_,hx,eq,_⟩ := points y hy
    exact eq.symm ▸ hx
  have closed := scalar_closed P F pushX L cl τ kill
  let A := τ.comp G
  let B' := fun l:Fin 2 => {x:D | 1≤3*‖P x (l,l)‖}
  let C' := fun l:Fin 2 => {x:D | 0<‖P x (l,l)‖}
  have pair : ∀ l,IsClosed (B' l) ∧ IsOpen (C' l) ∧ B' l⊆C' l := by
    intro l
    have co : Continuous (fun x:D => ‖P x (l,l)‖) :=
      ((continuous_apply (l,l)).comp P.continuous).norm
    refine ⟨isClosed_le continuous_const (continuous_const.mul co),
      isOpen_lt continuous_const co, ?_⟩
    intro x hx
    change 0 < ‖P x (l,l)‖
    change 1 ≤ 3 * ‖P x (l,l)‖ at hx
    linarith
  have chart (l:Fin 2) (y:D) (hy:y∈T) (hc:y∈C' l) : P y∈U l := by
    obtain ⟨z,w,_,_,hw,_,_,eq⟩ := points y hy
    refine ⟨w,hw,eq.symm,?_⟩
    intro bad
    change 0<‖P y (l,l)‖ at hc
    simp [eq,projPt,bad] at hc
  let R := fun (g:Chain (r+1) D →ₗ[ℚ] ℚ) (V:Set D) =>
    ∃ (l:Fin 2) (s:Simplex (r+2) D), (∀ x,s x∈T ∧ s x∈B' l ∧ s x∈V) ∧
      let w:=boundary (r+1) (Finsupp.single s 1)
      g w ≠ if l=0 then 0 else A w
  obtain ⟨W,unit,rank,near⟩ := limit N m t _ T ct R (by
    rintro g V V' sub ⟨l,s,hs,fail⟩
    exact ⟨l,s,fun x => ⟨(hs x).1,(hs x).2.1,sub (hs x).2.2⟩,fail⟩) (by
    intro ε hε E D'
    obtain ⟨W,hw,rk,ok⟩ := tests ε hε E D'
    refine ⟨W,hw,rk,?_⟩
    intro g hg
    obtain ⟨l,s,z,hz,hs,fail⟩ := ok g hg
    exact ⟨z,hz,l,s,hs,fail⟩)
  obtain ⟨K,hK,sub,inc,dep⟩ := cut m t W
    (by rintro _ ⟨z,hz,rfl⟩; exact (unit z hz).2) rank
  have fails (g:Chain (r+1) D →ₗ[ℚ] ℚ) :
      ∃ (l:Fin 2) (s:Simplex (r+2) D), (∀ x,s x∈K∩C' l) ∧
        let w:=boundary (r+1) (Finsupp.single s 1)
        g w ≠ if l=0 then 0 else A w := by
    by_contra! good
    obtain ⟨V,op,kv,g',ok⟩ := tube N r T K alg hK sub B' C' pair A (by
      intro v hv
      apply closed
      intro s hs x
      obtain ⟨hy,h₀,h₁⟩ := hv s hs x
      exact ⟨hy,chart 0 _ hy h₀,chart 1 _ hy h₁⟩) ⟨g,fun l s hs => of_not_not (good l s hs)⟩
    obtain ⟨l,s,hs,fail⟩ := near g' V op (inc.trans kv)
    exact fail (ok l s hs)
  let Q := fun (H:Set Z) (z:Z) => z≠0 ∧ projPt z∈K ∧
    ∃ (l:Fin 2) (s:Simplex (r+2) D),
      projPt z=s (u H l s)∧range s⊆T ∩ P ⁻¹' U l ∧
      let w:=boundary (r+1) (Finsupp.single s 1)
      ¬ ∃ v,ChainIn (U 0 ∩ U 1) v∧boundary 1 v=f H w - if l=0 then 0 else G w
  obtain ⟨z,hz⟩ := play m Q (by
    intro H
    obtain ⟨l,s,hs,fail⟩ := fails (τ.comp (f H))
    obtain ⟨_,_,eq⟩ := hK
    obtain ⟨z,hz,etz,_⟩ := (eq _).mp (hs (u H l s)).1
    refine ⟨z,hz,etz.symm ▸ (hs (u H l s)).1,l,s,etz,?_,?_⟩
    · rintro _ ⟨x,rfl⟩
      have y := sub (hs x).1
      exact ⟨y,chart l _ y (hs x).2⟩
    · rintro w ⟨v,hv,bv⟩
      have h0 := kill v hv
      rw [bv,map_sub,sub_eq_zero] at h0
      apply fail
      by_cases hh : l=0 <;> simpa [hh,A] using h0)
  obtain ⟨d',ne,rel⟩ := dep z fun i => ⟨(hz i).1,(hz i).2.1⟩
  refine ⟨z,d',ne,rel,fun i => ?_⟩
  obtain ⟨ne',_,l,s,eq,rest⟩ := hz i
  exact ⟨l,s,ne',eq,rest⟩
end OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
