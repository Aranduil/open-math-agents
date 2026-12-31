import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H2_R1

-- Credit: @drdedge. Singular fibres of restricted pencils.
/-!
Resolve the total incidence space once. Its finite family of smooth
sources must work at every parameter, including over the fixed base.
A cycle on the projected fibre need not itself come from one source.
Instead separate its pushforward from the two cap images modulo
boundaries. One source then detects the separating functional,
contradicting smooth-source transfer off a finite union of exceptions.
-/
open OMA.S_wp_hodge_conjecture Set
open OMA.R_wp_hodge_conjecture_R2_H3_R2
open scoped ContDiff BigOperators
namespace OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n j X, SmoothProj n (j+2) X → 0 < j →
  ∃ (D : Set (HSpace n)) (A B : Fin (n+1) → ℂ),
  let Y := fun t : ℂ => {x ∈ X | ∃ z, z ≠ 0 ∧ projPt z = x ∧
    (∑ i, A i * z i) = t * (∑ i, B i * z i)}
  D ⊆ X ∧ SmallSupport n (j+1) D ∧ SmoothProj n (j+1) D ∧
  (∃ E : Set ℂ, E.Finite ∧ ∀ t ∉ E, SmoothProj n (j+1) (Y t)) ∧
  (∀ x ∈ X, x ∈ D ↔ ∃ z, z ≠ 0 ∧ projPt z = x ∧ (∑ i, B i * z i) = 0) ∧ SmoothProj n j (D ∩ Y 0) ∧
  ∀ m M, ∀ (F : C(HSpace m,HSpace n)),
    SmoothProj m (j+1) M → MapsTo F M X →
    (∀ l : ℕ, ContDiff ℝ l F) →
    (∀ (V : Set (HChartSpace (j+1))) g, HolLiftInto M V g → ∀ y ∈ V,
      ∃ W p u, HolLiftInto X (d := j+2) W p ∧ u ∈ W ∧ F (projPt (g y)) = projPt (p u) ∧
        ∀ v : HChartSpace (j+1), ∃ w : HChartSpace (j+2), ∀ z : ℂ,
          fderiv ℝ F (projPt (g y)) (fderiv ℝ (fun t => projPt (g t)) y (z • v)) =
            fderiv ℝ (fun t => projPt (p t)) u (z • w)) →
    ∃ (N : ℕ) (e : Fin 2 × Fin (m+1) ≃ Fin (N+1)) (T : Set (HSpace N)),
  let a : HSpace N → HSpace m := fun u ij => ∑ l, u (e (l,ij.1),e (l,ij.2))
  let b : HSpace N → HSpace 1 := fun u ij => ∑ l, u (e (ij.1,l),e (ij.2,l))
  ProjAlg N T ∧
  (∀ z : Fin (N+1) → ℂ, z ≠ 0 ∧ projPt z ∈ T →
    ∃ (x : Fin 2 → ℂ) (y : Fin (m+1) → ℂ),
      x ≠ 0 ∧ y ≠ 0 ∧ ∀ l i, z (e (l,i)) = x l * y i) ∧ MapsTo a T M ∧
  ∀ t : ℂ, M ∩ F ⁻¹' Y t = a '' {u ∈ T | b u = projPt (n:=1) ![1,t]}

def H2 : Prop :=
  ∀ m d M, SmoothProj m d M →
  ∀ (N : ℕ) (e : Fin 2 × Fin (m+1) ≃ Fin (N+1)) (T : Set (HSpace N)),
  let a : HSpace N → HSpace m := fun u ij => ∑ l, u (e (l,ij.1),e (l,ij.2))
  let b : HSpace N → HSpace 1 := fun u ij => ∑ l, u (e (ij.1,l),e (ij.2,l))
  let Charts := fun {s d : ℕ} (U : Set (HSpace s)) (f : C(HSpace s,HSpace d)) =>
    ContDiff ℝ ∞ f ∧
    ∀ z : Fin (s+1) → ℂ, z ≠ 0 → projPt z ∈ U →
      ∃ σ : Fin (d+1) → Fin (s+1), z ∘ σ ≠ 0 ∧
      ∀ w, w ≠ 0 → projPt w ∈ U → w ∘ σ ≠ 0 → projPt (w ∘ σ) = f (projPt w)
  ProjAlg N T →
  (∀ z : Fin (N+1) → ℂ, z ≠ 0 ∧ projPt z ∈ T →
    ∃ (x : Fin 2 → ℂ) (y : Fin (m+1) → ℂ),
      x ≠ 0 ∧ y ≠ 0 ∧ ∀ l i, z (e (l,i)) = x l * y i) → MapsTo a T M →
  ∃ (s r : ℕ) (Z : Fin r → Set (HSpace s)) (j : Fin r → ℕ)
      (h : C(HSpace s,HSpace m)) (p : C(HSpace s,HSpace 1)),
    (∀ i, SmoothProj s (j i) (Z i)) ∧
    Charts (⋃ i, Z i) p ∧
    (∀ x ∈ ⋃ i, Z i, ∃ u ∈ T, h x = a u ∧ p x = b u) ∧
    ∀ y : HSpace 1, (∃ z : Fin 2 → ℂ, z ≠ 0 ∧ projPt z = y) →
    ∀ q : ℕ, ∀ L : Chain q (HSpace m) →ₗ[ℚ] ℚ,
    (∀ c, ChainIn M c → L (boundary q c) = 0) →
    ∀ c : Chain q (HSpace m), ChainIn (a '' {u ∈ T | b u = y}) c →
    IsCycle c → L c ≠ 0 →
    ∃ i, ∃ v : Chain q (HSpace s), ChainIn {x ∈ Z i | p x = y} v ∧
      IsSmoothChain v ∧ IsCycle v ∧
      L (Finsupp.mapDomain (fun σ : Simplex q (HSpace s) => h.comp σ) v) ≠ 0

def H3 : Prop :=
 ∀ n j X, SmoothProj n (j+2) X →
 ∀ k : ℕ, k+1 ≤ j → j+2 < 2*(k+1) →
 let cap := fun (θ : Chain 2 (HSpace n) →ₗ[ℚ] ℚ) =>
 Finsupp.linearCombination ℚ (fun s : Simplex (2*k+2) (HSpace n) =>
 let r := fun {a : ℕ} (f : Fin (a+1) → Fin (2*k+3)) =>
 Finsupp.single (s.comp (⟨_root_.stdSimplex.map f,
 _root_.stdSimplex.continuous_map _⟩ : C(BarySimplex a, _))) (1 : ℚ)
 θ (r (a := 2) (fun i => ⟨i.val, by omega⟩)) •
 r (a := 2*k) (fun i => ⟨2+i.val, by omega⟩))
 ∀ θ : Chain 2 (HSpace n) →ₗ[ℚ] ℚ,
 (∀ c, ChainIn {x | ∃ z, z ≠ 0 ∧ projPt (n:=n) z = x} c → θ (boundary 2 c) = 0) →
 (∃ u, ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u ∧
 ¬ ∃ c, ChainIn X c ∧ boundary (2*k) c = cap θ u) →
 ∀ (D : Set (HSpace n)) (A B : Fin (n+1) → ℂ),
 let Y := fun t : ℂ => {x ∈ X | ∃ z, z ≠ 0 ∧ projPt z = x ∧
 (∑ i, A i * z i) = t * (∑ i, B i * z i)}
 D ⊆ X → SmoothProj n (j+1) D →
 (∀ x ∈ X, x ∈ D ↔ ∃ z, z ≠ 0 ∧ projPt z = x ∧ (∑ i, B i * z i) = 0) → SmoothProj n j (D ∩ Y 0) →
 ∀ m M (F : C(HSpace m,HSpace n)),
 SmoothProj m (j+1) M → MapsTo F M X →
 ∀ s d Z, SmoothProj s d Z →
 ∀ (h : C(HSpace s,HSpace m)) (p : C(HSpace s,HSpace 1)),
 (∀ z : Fin (s+1) → ℂ, z ≠ 0 → projPt z ∈ Z → ∃ σ : Fin 2 → Fin (s+1), z ∘ σ ≠ 0 ∧
 ∀ w, w ≠ 0 → projPt w ∈ Z → w ∘ σ ≠ 0 → projPt (w ∘ σ) = p (projPt w)) → MapsTo h Z M →
 (∀ x ∈ Z, ∀ t : ℂ, p x = projPt (n:=1) ![1,t] → F (h x) ∈ Y t) →
 let P := fun {a b r : ℕ} (f : C(HSpace a,HSpace b)) => Finsupp.mapDomain (fun σ : Simplex r (HSpace a) => f.comp σ) (M := ℚ)
 ∃ E : Set ℂ, E.Finite ∧ ∀ t ∉ E,
 ∀ u : Chain (2*k) (HSpace s), ChainIn {x ∈ Z | p x = projPt (n:=1) ![1,t]} u →
 IsCycle u →
 ∃ v w, ChainIn M v ∧ IsSmoothChain v ∧ IsCycle v ∧
 ChainIn D w ∧ IsSmoothChain w ∧ IsCycle w ∧
 ∃ c, ChainIn X c ∧ boundary (2*k) c =
 P F (P h u) - (cap θ (P F v) + cap θ w)

lemma separate {m n q : ℕ} {M : Set (HSpace m)} {X D : Set (HSpace n)}
    {F : C(HSpace m,HSpace n)} (fm : MapsTo F M X)
    (C : Chain (q+2) (HSpace n) →ₗ[ℚ] Chain q (HSpace n)) (u : Chain q (HSpace m)) :
    let ok := fun u : Chain q (HSpace m) =>
      ∃ v w, ChainIn M v ∧ IsSmoothChain v ∧ IsCycle v ∧
        ChainIn D w ∧ IsSmoothChain w ∧ IsCycle w ∧
        ∃ c, ChainIn X c ∧ boundary q c =
          Finsupp.mapDomain (fun s : Simplex q (HSpace m) => F.comp s) u -
          (C (Finsupp.mapDomain (fun s : Simplex (q+2) (HSpace m) => F.comp s) v) + C w)
    (∀ L : Chain q (HSpace m) →ₗ[ℚ] ℚ, (∀ c, ChainIn M c → L (boundary q c) = 0) →
      L u ≠ 0 → ∃ v, ok v ∧ L v ≠ 0) → ok u := by
  intro ok test
  let cycles {m : ℕ} (M : Set (HSpace m)) (q : ℕ) : Submodule ℚ (Chain q (HSpace m)) := {
    carrier := {u | ChainIn M u ∧ IsSmoothChain u ∧ IsCycle u}
    zero_mem' := by
      refine ⟨fun _ h => (h rfl).elim,fun _ h => (h rfl).elim,?_⟩
      cases q <;> simp [IsCycle]
    add_mem' := by
      rintro a b ⟨ia,sa,za⟩ ⟨ib,sb,zb⟩
      have either (s) (h : (a+b) s ≠ 0) : a s ≠ 0 ∨ b s ≠ 0 := by
        by_cases u : a s = 0
        · right; simpa [u] using h
        exact Or.inl u
      refine ⟨fun s h => (either s h).elim (ia s) (ib s),
        fun s h => (either s h).elim (sa s) (sb s),?_⟩
      cases q with
      | zero => trivial
      | succ i =>
        change boundary i a = 0 at za
        change boundary i b = 0 at zb
        simp [IsCycle,za,zb]
    smul_mem' := by
      rintro t a ⟨ia,sa,za⟩
      have active (s) (h : (t • a) s ≠ 0) : a s ≠ 0 := fun u => h (by simp [u])
      refine ⟨fun s h => ia s (active s h),fun s h => sa s (active s h),?_⟩
      cases q with
      | zero => trivial
      | succ i =>
        change boundary i a = 0 at za
        simp [IsCycle,za]
  }
  let chains (X : Set (HSpace n)) (q : ℕ) : Submodule ℚ (Chain q (HSpace n)) := {
    carrier := {u | ChainIn X u}
    zero_mem' := fun _ h => (h rfl).elim
    add_mem' := by
      intro a b ia ib s h
      by_cases u : a s = 0
      · exact ib s (by simpa [u] using h)
      exact ia s u
    smul_mem' := by
      intro t a ia s h
      exact ia s (fun u => h (by simp [u]))
  }
  let send (F : C(HSpace m,HSpace n)) (q : ℕ) :
      Chain q (HSpace m) →ₗ[ℚ] Chain q (HSpace n) :=
    Finsupp.lmapDomain ℚ ℚ (fun s : Simplex q (HSpace m) => F.comp s)

  let S := (((cycles M (q+2)).map (C.comp (send F (q+2))) ⊔ (cycles D (q+2)).map C) ⊔
      (chains X (q+1)).map (boundary q)).comap (send F q)
  have eqv {u : Chain q (HSpace m)} : u ∈ S ↔ ok u := by
    simp only [S,ok,Submodule.mem_comap,Submodule.mem_sup,Submodule.mem_map]
    constructor
    · rintro ⟨_,⟨_,⟨v,⟨iv,sv,zv⟩,rfl⟩,_,⟨w,⟨iw,sw,zw⟩,rfl⟩,rfl⟩,_,⟨c,ic,rfl⟩,eq⟩
      exact ⟨v,w,iv,sv,zv,iw,sw,zw,c,ic,eq_sub_of_add_eq' eq⟩
    · rintro ⟨v,w,iv,sv,zv,iw,sw,zw,c,ic,eq⟩
      exact ⟨_,⟨_,⟨v,⟨iv,sv,zv⟩,rfl⟩,_,⟨w,⟨iw,sw,zw⟩,rfl⟩,rfl⟩,_,⟨c,ic,rfl⟩,
        add_eq_of_eq_sub' eq⟩

  have bd (b) (ib : ChainIn M b) : boundary q b ∈ S := by
    apply Submodule.mem_comap.mpr
    apply Submodule.mem_sup_right
    refine ⟨_,?_,push_boundary F b⟩
    intro s hs t
    obtain ⟨x,ix,e⟩ := push_in F ib s hs t
    rw [← e]
    exact fm ix

  apply eqv.mp
  by_contra bad
  obtain ⟨L,nz,kill⟩ := Submodule.exists_le_ker_of_notMem bad
  obtain ⟨v,hv,hit⟩ := test L (fun c ic => kill (bd c ic)) nz
  exact hit (kill (eqv.mpr hv))

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H2_R1.H2 := by
  intro graph cover transfer n j X sx k small high
  dsimp only
  intro θ cl alive
  obtain ⟨D,A,B,sub,dim,sd,generic,infD,base,model⟩ := graph n j X sx (by omega)
  refine ⟨D,A,B,sub,dim,sd,generic,?_⟩
  intro m M F sm fm df tf
  obtain ⟨N,e,T,alg,rows,tx,eq⟩ := model m M F sm fm df tf
  obtain ⟨s,r,Z,d,h,p,sz,cp,image,test⟩ := cover m _ M sm N e T alg rows tx
  have good (i : Fin r) := transfer n j X sx k small high θ cl alive D A B sub sd infD base
    m M F sm fm s (d i) (Z i) (sz i) h p
  have lift (i : Fin r) (x) (hx : x ∈ Z i) := image x (mem_iUnion.mpr ⟨i,hx⟩)
  have pieces (i : Fin r) := good i
    (fun z nz hz => by
      obtain ⟨σ,u,w⟩ := cp.2 z nz (mem_iUnion.mpr ⟨i,hz⟩)
      exact ⟨σ,u,fun v nv hv => w v nv (mem_iUnion.mpr ⟨i,hv⟩)⟩)
    (by
      intro x hx
      obtain ⟨u,hu,he,_⟩ := lift i x hx
      rw [he]
      exact tx hu)
    (by
      intro x hx t ht
      obtain ⟨u,hu,he,pe⟩ := lift i x hx
      exact ((Set.ext_iff.mp (eq t) (h x)).mpr ⟨u,⟨hu,pe.symm.trans ht⟩,he.symm⟩).2)
  choose E finite pass using pieces
  refine ⟨⋃ i, E i,finite_iUnion finite,?_⟩
  intro t ht u iu _ zu
  rw [eq t] at iu
  refine separate fm _ u ?_
  intro L bd nz
  obtain ⟨i,v,iv,_,zv,hit⟩ := test (projPt (n:=1) ![1,t])
    ⟨![1,t],fun zero => one_ne_zero (congrFun zero 0),rfl⟩ _ L
    bd u iu zu nz
  exact ⟨_,pass i t (fun h => ht (mem_iUnion.mpr ⟨i,h⟩)) v iv zv,hit⟩

end OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H2_R1_H2_R1
