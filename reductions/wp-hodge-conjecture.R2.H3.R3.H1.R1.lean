import OMAReductions.R_wp_hodge_conjecture_R2_H3_R3

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/326797
/-!
# Detection on the overlap of the two affine charts

H1 concerns only the rational orientation of the projective line.
H2 asks for a Segre family on which the jump between local primitives,
paired with the detecting functional, cannot be split as the difference
of two chart cocycles. It uses degree 2k+1 on the overlap and prescribes
no cycle on the total space or its fibres.

If the product vanished on all total cycles, it would factor through
boundary on the family. Subtracting that same extension from both
chart primitives gives the forbidden splitting. The cap boundary
formula checks the sign. The extra term vanishes by closedness on X.
The ordered face witnesses are from @William7743, PR 326797.
-/
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2_H3_R3
open OMA.R_wp_hodge_conjecture_R2
namespace OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R1

def H1 : Prop :=
  let S := HSpace 1
  let D : Set S := {x | ∃ z : Fin 2 → ℂ, z ≠ 0 ∧ projPt z = x}
  ∃ α : Chain 2 S →ₗ[ℚ] ℚ, (∀ b, ChainIn D b → α (boundary 2 b) = 0) ∧
    ∃ z, ChainIn D z ∧ IsCycle z ∧ α z ≠ 0

def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k j: ℕ, k+1 ≤ j → j+1 ≤ d → j+1 ≤ 2*k →
  let r := 2*k
  let B := HSpace n
  let S := HSpace 1
  ∀ c: Chain r B, ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω, OffDiagonalTest X d k ω → period ω c = 0) →
  (∃ Y, Y ⊆ X ∧ SmallSupport n (j+1) Y ∧
    ∃ a: Chain r B, ChainIn Y a ∧ IsCycle a ∧
      ∃ b, ChainIn X b ∧ boundary r b = c-a) →
  ∀ L: Chain r B →ₗ[ℚ] ℚ, (∀ b, ChainIn X b → L (boundary r b) = 0) → L c ≠ 0 →
  let D: Set S := {x | ∃ z: Fin 2 → ℂ, z ≠ 0 ∧ projPt z = x}
  let U := fun i: Fin 2 => {x: S | ∃ z: Fin 2 → ℂ, z ≠ 0 ∧ projPt z = x ∧ z i ≠ 0}
  ∀ α: Chain 2 S →ₗ[ℚ] ℚ, (∀ b, ChainIn D b → α (boundary 2 b) = 0) →
  (∃ z, ChainIn D z ∧ IsCycle z ∧ α z ≠ 0) →
  ∀ K: Fin 2 → Chain 1 S →ₗ[ℚ] ℚ,
  (∀ i, ∀ b, ChainIn (U i) b → K i (boundary 1 b) = α b) →
  ∃ (N: ℕ) (e: Fin (n+1) × Fin 2 ≃ Fin (N+1))
    (Y: Set (HSpace N)) (F: C(HSpace N,B)) (P: C(HSpace N,S)),
  let V := fun i => Y ∩ P ⁻¹' U i
  let a: C(BarySimplex 1,BarySimplex (r+1)) :=
    ⟨_root_.stdSimplex.map (fun i: Fin 2 => (⟨i.val,by omega⟩: Fin (r+2))),
      _root_.stdSimplex.continuous_map _⟩
  let b: C(BarySimplex r,BarySimplex (r+1)) :=
    ⟨_root_.stdSimplex.map (fun i: Fin (r+1) => (⟨1+i.val,by omega⟩: Fin (r+2))),
      _root_.stdSimplex.continuous_map _⟩
  SmallSupport N (j+1) Y ∧
  (∀ y ∈ Y, ∃ (z: Fin (n+1) → ℂ) (w: Fin 2 → ℂ), z ≠ 0 ∧ w ≠ 0 ∧
    projPt (fun h => z (e.symm h).1 * w (e.symm h).2) = y ∧
    projPt z ∈ X ∧ F y = projPt z ∧ P y = projPt w) ∧
  (∀ (z: Fin (n+1) → ℂ) (w: Fin 2 → ℂ), z ≠ 0 → w ≠ 0 →
    P (projPt (fun h => z (e.symm h).1 * w (e.symm h).2)) = projPt w) ∧
  ¬ ∃ G: Fin 2 → Chain (r+1) (HSpace N) →ₗ[ℚ] ℚ,
    (∀ i, ∀ u, ChainIn (V i) u → G i (boundary (r+1) u) = 0) ∧
    ∀ s: Simplex (r+1) (HSpace N), (∀ x, s x ∈ V 0 ∩ V 1) →
      (G 0 - G 1) (Finsupp.single s 1) =
        (K 0 - K 1) (Finsupp.single (P.comp (s.comp a)) 1) *
        L (Finsupp.single (F.comp (s.comp b)) 1)

lemma factor {m q : ℕ} {Y : Set (HSpace m)}
    (M : Chain (q+1) (HSpace m) →ₗ[ℚ] ℚ)
    (h : ∀ u, ChainIn Y u → IsCycle u → M u = 0) :
    ∃ f : Chain q (HSpace m) →ₗ[ℚ] ℚ, ∀ u, ChainIn Y u → f (boundary q u) = M u := by
  let A : Submodule ℚ (Chain (q+1) (HSpace m)) :=
    { carrier := {u | ChainIn Y u}
      zero_mem' := by intro s hs; exact (hs rfl).elim
      add_mem' := by
        intro u v hu hv s hs x
        by_cases e : u s = 0
        · exact hv s (by simpa [Finsupp.add_apply,e] using hs) x
        exact hu s e x
      smul_mem' := by
        intro r u hu s hs x
        exact hu s (fun he => hs (by simp [Finsupp.smul_apply, he])) x }
  let b := (boundary q).domRestrict A
  obtain ⟨g, hg⟩ := b.rangeRestrict.exists_rightInverse_of_surjective b.range_rangeRestrict
  obtain ⟨f, hf⟩ := ((M.domRestrict A).comp g).exists_extend
  refine ⟨f, fun u hu => ?_⟩
  let v : A := ⟨u,hu⟩
  let w := b.rangeRestrict v
  have eq : b (g w) = b v := congrArg Subtype.val (DFunLike.congr_fun hg w)
  have z : IsCycle ((g w - v : A) : Chain (q+1) (HSpace m)) := by
    change b (g w - v) = 0
    rw [map_sub, eq, sub_self]
  have kill := h _ (g w - v).property z
  change M ((g w).val - u) = 0 at kill
  rw [map_sub] at kill
  exact (DFunLike.congr_fun hf w).trans (sub_eq_zero.mp kill)

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H3_R3.H1 := by
  intro orient obstruction n d X hX k j lo hi bound r B S c ic sc zc pc start L closed nz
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
  obtain ⟨α,hα,det⟩ := orient
  let U := fun i : Fin 2 => {x : S | ∃ z : Fin 2 → ℂ, z ≠ 0 ∧ projPt z = x ∧ z i ≠ 0}
  have localK (i : Fin 2) : ∃ K : Chain 1 S →ₗ[ℚ] ℚ,
      ∀ b, ChainIn (U i) b → K (boundary 1 b) = α b := by
    obtain ⟨K,hK⟩ := chart_primitive (fun a => if a = i then 1 else 0) α hα
    refine ⟨K, fun b hu => ?_⟩
    change (K.comp (boundary 1)) b = α b
    apply on_eq
    intro s hs
    apply Eq.symm
    apply hK
    intro x
    obtain ⟨z,hz,e,hzi⟩ := hu s hs x
    exact ⟨z,hz,e,by simpa using hzi⟩
  choose K hK using localK
  obtain ⟨N,e,Y,F,P,hy,points,hp,no⟩ :=
    obstruction n d X hX k j lo hi bound c ic sc zc pc start L closed nz α hα det K hK
  let V := fun i => Y ∩ P ⁻¹' U i
  let pull := fun p => Finsupp.lmapDomain ℚ ℚ (fun s : Simplex p (HSpace N) => P.comp s)
  let β := α.comp (pull 2)
  let J := fun i => (K i).comp (pull 1)
  let D := Finsupp.lmapDomain ℚ ℚ (fun s : Simplex r (HSpace N) => F.comp s)
  let R := L.comp D
  let M := R.comp (C₀ 2 r rfl β)
  let T := fun i => R.comp (C₀ 1 r rfl (J i))
  have image : F '' Y ⊆ X := by
    rintro _ ⟨y,h,rfl⟩
    obtain ⟨z,w,_,_,_,hz,ef,_⟩ := points y h
    exact ef.symm ▸ hz
  have localEq (i) (u : Chain (r+2) (HSpace N)) (hu : ChainIn (V i) u) :
      T i (boundary (r+1) u) = M u := by
    have vu : ChainIn Y u := fun s hs x => (hu s hs x).1
    have term : R (boundary r (C₀ 1 (r+1) rfl (J i) u)) = 0 := by
      change L (Finsupp.mapDomain (fun s : Simplex r (HSpace N) => F.comp s)
        (boundary r (C₀ 1 (r+1) rfl (J i) u))) = 0
      rw [← push_boundary]
      exact closed _ (chainIn_mono image (push_in F (cap_in hb hc rfl _ vu)))
    change R (C₀ 1 r rfl (J i) (boundary (r+1) u)) = _
    rw [cap_boundary hf hb hc (show r+1=r+1 from rfl), map_add, map_smul, term, smul_zero, add_zero]
    apply congrArg R
    apply on_eq
    intro s hs
    rw [hc 2 r rfl, hc 2 r rfl]
    have inside : ChainIn (U i) (pull 2 (Finsupp.single (fr 2 r rfl s) 1)) := by
      apply chainIn_mono (show P '' (V i) ⊆ U i from Set.image_subset_iff.mpr fun _ h => h.2)
      apply push_in
      exact single_in _ (fun x => hu s hs _)
    have a := hK i _ inside
    have he : J i (boundary 1 (Finsupp.single (fr 2 r rfl s) 1)) = β (Finsupp.single (fr 2 r rfl s) 1) := by
      simp only [J,β,LinearMap.comp_apply,pull,Finsupp.lmapDomain_apply]
      rw [← push_boundary]
      exact a
    exact congrArg (fun x : ℚ => x • Finsupp.single (bk 2 r rfl s) (1 : ℚ)) he
  by_contra fail
  have van (u) (hu : ChainIn Y u) (zu : IsCycle u) : M u = 0 := by
    by_contra h
    refine fail ⟨N,e,Y,F,P,α,u,hy,points,hp,hα,hu,zu,?_⟩
    apply ne_of_eq_of_ne _ h
    apply on_eq
    intro s _
    simp only [M,R,D,β,pull,LinearMap.comp_apply,Finsupp.linearCombination_single,
      hc,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,map_smul,smul_eq_mul,one_mul]
    rfl
  obtain ⟨f,hf'⟩ := factor M van
  apply no
  refine ⟨fun i => T i - f, ?_, ?_⟩
  · intro i u hu
    rw [LinearMap.sub_apply,localEq i u hu,hf' u (fun s hs x => (hu s hs x).1),sub_self]
  · intro s _
    rw [sub_sub_sub_cancel_right]
    simp only [T,R,D,J,pull,LinearMap.sub_apply,
      LinearMap.comp_apply,hc,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,
      map_smul,smul_eq_mul,sub_mul]
    rfl

end OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R1
