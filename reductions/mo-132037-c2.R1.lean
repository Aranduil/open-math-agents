import OMAStatements.S_mo_132037_c2

-- Reduction mo-132037-c2.R1 of Group actions with finite stabilizers and compact quotients
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_132037_c2_R1

/-
The argument uses a fixed subcomplex to detect 2-primary torsion in degree three.
The lemmas below prove the orbit and stabilizer assertions for this subcomplex,
the algebraic obstruction, and the inclusion of classes. The four inputs remain
to be formalized. Here are proposed proof routes, including the candidate for
the existence input.

1. Apply Smith theory to the involution on the finite-dimensional complex.
There are no inversions, so the fixed space is the full subcomplex on the
fixed vertices. Use the ordinary CW realization for cellular homology, via
Dowker's comparison with the metric realization. The free W-action on the
mod-2 acyclic fixed complex Y gives a finite complex Y/W mapping to BW by a
mod-2 homology equivalence (use the Borel construction with fiber Y).
The integral image in degree three is finitely generated. The mapping cone
has injective multiplication by two on integral homology by the coefficient
sequence, so this image is 2-saturated.

2. Use a shift of a mapping telescope. For the right-angled Artin group (RAAG)
level-set method see Bestvina and Brady, Morse theory and finiteness properties
of groups, and I. J. Leary, On finite subgroups of groups of type VF, sections
2 and 3, arXiv math/0510682. In the construction here the shift itself has
height one.

Take S the join of four pairs of points, with the involution interchanging the
last pair. It is a reflected 3-sphere with fixed octahedral 2-sphere. Take an
equivariant self-map of degree zero and fixed degree two. In the one-point
compactification of reflected 3-space pinch off two disjoint balls centered
in the fixed plane. Map each ball modulo boundary once onto the sphere,
preserving orientation on the fixed plane in both and reversing the normal
direction in just one. Use a finite flag mapping cylinder B with both ends
full copies of S. One can subdivide equivariantly, using collars and relative
barycentric subdivision to retain the given ends and avoid inversions. Join
copies of B end to end over the integers, target to next source, to get L
with shift t. Its fixed subcomplex is the degree-two telescope.

Write R_K for the RAAG of K and U_K for the kernel of the height sending its
generators to one. Let D be the height kernel in (R_L ⋊ ⟨t⟩) ⋊ C₂, with t of
height one and C₂ of height zero. Take A the height kernel in R_{L^C₂} ⋊ ⟨t⟩.
The centralizer of the reflection in D is C₂ × A by the RAAG normal form
(a fixed word has invariant commuting initial letters, hence fixed initial
letters). A is torsion-free.

To construct the proper cocompact model for D, use the loop of groups given
by B and its ends. Its vertex and edge groups are U_B ⋊ C₂ and U_S ⋊ C₂.
Both original height maps are onto, so passing to the kernel keeps one loop.
Use nonintegral height slices of the universal Salvetti covers for the vertex
and edge spaces. The target map is inclusion. The source map is inclusion
after a twist by conjugation by a fixed generator w of R_S, since the new
stable letter is t times the inverse of the source copy of w. Realize the
twist by a cellular map of the edge slice. The slice is 3-dimensional and
2-connected. Its reflection-fixed slice is 2-dimensional and simply connected.
All nontrivial cell stabilizers are conjugate to the reflection inside the
edge group, since fixed generators occur in every height. Thus extend the
twisted map orbit by orbit, first on singular cells and then on free cells.

For both K = B and K = S, slice reduced homology is concentrated in degree
three with a copy of H₃(K) per vertex of the universal cover. Use the relative
Morse filtration by height distance to the slice. The commuting orthants at
each vertex pointing toward the slice, cut at the slice, give cones on K
representing the corresponding relative generators. They meet no other vertex
at that distance and are natural under the two end inclusions. The source
therefore induces zero even after twisting. At each vertex space the target
maps together give an isomorphism. Their index map sends [h,g] to h i(g)
from U_B ×_{U_S} R_S to R_B for target inclusion i. This is bijective by
matching heights. Mayer-Vietoris on the tree of mapping cylinders now gives
acyclicity, and the tree and simply connected slices give simple connectivity.
Use equivariant simplicial approximation and subdivision for the model.

Compute H₃(A) from the universal Salvetti cover of the fixed telescope modulo
A. There is one vertex, and k-cubes are indexed by (k−1)-simplices of the
fixed telescope. With consistent orientations the boundary is the simplicial
boundary followed by inverse shift minus identity, from the two opposite cube
faces. Let z_n be the oriented fixed sphere at stage n. Thus z_n − 2 z_{n+1}
is independent of n in group homology. The difference z_0 − z_1 has infinite
order, as seen in ordinary homology of the fixed telescope, the direct limit
under doubling. The two tori at stages zero and one use the three commuting
ratios of paired generators. Their fundamental cycles are the signed octahedral
cycles z_0 and z_1, as is seen by expanding the product of the three loops.
It is the difference of their images that gives the divisible class.

3. Take the HNN extension of D along C₂ × ℤ³ using the two embeddings and
fixing C₂. Its Bass-Serre tree gives the action with the required stabilizers
(the edge group acts on a triangulated Euclidean 3-space). Each edge group
has just one involution. A reduced word centralizing the involution must
therefore use only centralizing vertex elements and the stable letter, by
Britton's lemma. The centralizer is C₂ × W. Finite-order elements of W are
conjugate into A.

4. Exactness of the integral HNN Mayer-Vietoris sequence at H₃(A) gives
the kernel of the vertex map as the image of the difference of the two edge
maps. This also follows by applying group homology to the augmented cellular
sequence of the Bass-Serre tree and using Shapiro's lemma.
-/

open OMA.S_mo_132037_c2
open CategoryTheory

private lemma onePoint (G : Type) [Group G] [MulAction G Unit] :
    IsGComplex G Unit {Set.univ} := by
  have h : ∀ s : Set Unit, s.Nonempty → s = Set.univ := by
    rintro s ⟨x, hx⟩
    exact Set.eq_univ_of_forall (fun y => (Subsingleton.elim x y) ▸ hx)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro s hs
    rw [Set.mem_singleton_iff] at hs
    subst s
    exact ⟨Set.finite_univ, Set.univ_nonempty⟩
  · exact fun _ _ t _ ht => Set.mem_singleton_iff.mpr (h t ht)
  · exact fun v => Set.mem_singleton_iff.mpr (h _ (Set.singleton_nonempty v))
  · rintro g s hs
    rw [Set.mem_singleton_iff] at hs
    subst s
    exact Set.mem_singleton_iff.mpr (h _ (Set.univ_nonempty.image _))
  · exact fun _ _ _ _ _ _ => Subsingleton.elim _ _
  · refine ⟨1, ?_⟩
    intro s hs
    rw [Set.mem_singleton_iff] at hs
    subst s
    simp
  · classical
    refine ⟨{Set.univ}, ?_⟩
    rintro s hs
    rw [Set.mem_singleton_iff] at hs
    subst s
    exact ⟨Set.univ, by simp, 1, by simp⟩

private lemma onePointContract : ContractibleSpace (Realization Unit {Set.univ}) := by
  let : Nonempty (Realization Unit {Set.univ}) := by
    refine ⟨lp.single (E := fun _ : Unit => ℝ) 1 () 1, ?_, ?_, ?_⟩
    · intro v
      cases v
      simp
    · simp [tsum_fintype]
    · ext v
      cases v
      simp
  let : Subsingleton (Realization Unit {Set.univ}) := by
    constructor
    intro a b
    apply Subtype.ext
    apply lp.ext
    funext v
    cases v
    have mass (f : Unit → ℝ) (hf : ∑' v, f v = 1) : f () = 1 := by
      simpa [tsum_fintype] using hf
    exact (mass _ a.property.2.1).trans (mass _ b.property.2.1).symm
  infer_instance

private lemma finiteK (G : Type) [Group G] (hf : Finite G) : IsK 1 G := by
  rw [IsK]
  refine ⟨Unit, inferInstance, {Set.univ}, onePoint G, onePointContract, ?_⟩
  intro σ _
  rw [IsK]
  infer_instance

private lemma inclusion (G : Type) [Group G] (h : IsK 1 G) : IsK 2 G := by
  rw [IsK] at h ⊢
  obtain ⟨V, act, S, hS, hC, hF⟩ := h
  refine ⟨V, act, S, hS, hC, ?_⟩
  intro σ hσ
  exact finiteK _ (by simpa only [IsK] using hF σ hσ)

private lemma fixTrans {G V A : Type} [Group G] [MulAction G V] [Group A] [Finite A]
    (f : A →* G) (τ : Set V) (ht : Finite (pstab G V τ)) :
    ∃ T : Set G, T.Finite ∧ ∀ g : G, (∀ a : A, ∀ w ∈ τ, f a • (g • w) = g • w) →
       ∃ t ∈ T, ∀ a, (g * t⁻¹) * f a = f a * (g * t⁻¹) := by
  classical
  let B := pstab G V τ
  have sel (s : A → B) : ∃ t : G,
      (∀ g : G, (∀ a, g⁻¹ * f a * g = (s a).val) →
        ∀ a, t⁻¹ * f a * t = (s a).val) := by
    by_cases h : ∃ g : G, ∀ a, g⁻¹ * f a * g = (s a).val
    · obtain ⟨g,hg⟩ := h
      exact ⟨g, fun _ _ => hg⟩
    · exact ⟨1, fun g hg => (h ⟨g, hg⟩).elim⟩
  choose r hr using sel
  refine ⟨Set.range r, Set.finite_range _, ?_⟩
  intro g hg
  let s : A → B := fun a => ⟨g⁻¹ * f a * g, by
    intro w hw
    rw [mul_smul, mul_smul, hg a w hw, inv_smul_smul]⟩
  refine ⟨r s, Set.mem_range_self _, ?_⟩
  intro a
  have he : (r s)⁻¹ * f a * r s = g⁻¹ * f a * g := hr s g (fun _ => rfl) a
  calc g * (r s)⁻¹ * f a = g * ((r s)⁻¹ * f a * r s) * (r s)⁻¹ := by group
    _ = _ := by rw [he]; group

private lemma fixedOrbits {G V A : Type} [Group G] [MulAction G V] [Group A] [Finite A]
    (f : A →* G) {S : Set (Set V)} (hs : IsGComplex G V S)
    (hf : ∀ σ ∈ S, Finite (pstab G V σ)) :
    ∃ T : Set (Set V), T.Finite ∧ ∀ σ ∈ S, (∀ a : A, ∀ w ∈ σ, f a • w = w) →
      ∃ τ ∈ T, ∃ c : G, (∀ a, c * f a = f a * c) ∧ (fun v => c • v) '' τ = σ := by
  classical
  obtain ⟨R, hR⟩ := hs.2.2.2.2.2.2
  choose T hT ht using fun τ : S => fixTrans f τ.val (hf _ τ.property)
  let U : Set S := Subtype.val ⁻¹' (R : Set (Set V))
  have hu : U.Finite := R.finite_toSet.preimage Subtype.val_injective.injOn
  let mv (τ : S) (t : G) := (fun v => t • v) '' τ.val
  refine ⟨⋃ τ ∈ U, mv τ '' T τ, hu.biUnion (fun i _ => (hT i).image _), ?_⟩
  intro σ hσ hfix
  obtain ⟨τ,hr,g,rfl⟩ := hR σ hσ
  have hτ : τ ∈ S := by
    have hh := hs.2.2.2.1 g⁻¹ _ hσ
    simpa [Set.image_image] using hh
  let i : S := ⟨τ,hτ⟩
  obtain ⟨t,htr,hcomm⟩ := ht i g (fun a w hw => hfix a _ (Set.mem_image_of_mem _ hw))
  refine ⟨mv i t, Set.mem_biUnion (show i ∈ U from hr) (Set.mem_image_of_mem _ htr),
    g * t⁻¹, hcomm, ?_⟩
  simp [mv, i, Set.image_image, mul_smul]

private lemma subcomplex {G V W U : Type} [Group G] [Group W] [MulAction G V] [MulAction W U]
    (j : W →* G) (hj : Function.Injective j) (i : U → V) (hi : Function.Injective i)
    (he : ∀ w u, i (w • u) = j w • i u)
    {S : Set (Set V)} (hs : IsGComplex G V S) (hf : ∀ σ ∈ S, Finite (pstab G V σ))
    (ho : ∃ T : Set (Set V), T.Finite ∧ ∀ σ : Set U, i '' σ ∈ S →
      ∃ τ ∈ T, ∃ w : W, (fun v => j w • v) '' τ = i '' σ) :
    IsGComplex W U {σ | i '' σ ∈ S} ∧
    ∀ σ : Set U, i '' σ ∈ S → Finite (pstab W U σ) := by
  classical
  have images (w : W) (σ : Set U) :
      i '' ((fun v => w • v) '' σ) = (fun v => j w • v) '' (i '' σ) := by
    simp only [Set.image_image, he]
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro σ hσ
    obtain ⟨hfin,hne⟩ := hs.1 _ hσ
    exact ⟨hfin.of_finite_image hi.injOn, Set.image_nonempty.mp hne⟩
  · intro σ hσ τ ht hne
    exact hs.2.1 _ hσ _ (Set.image_mono ht) (hne.image i)
  · intro u
    change i '' {u} ∈ S
    rw [Set.image_singleton]
    exact hs.2.2.1 _
  · intro w σ hσ
    change i '' _ ∈ S
    rw [images]
    exact hs.2.2.2.1 _ _ hσ
  · intro w σ hσ hw u hu
    apply hi
    rw [he]
    exact hs.2.2.2.2.1 _ _ hσ (by rw [← images, hw]) (i u) (Set.mem_image_of_mem i hu)
  · obtain ⟨n,hn⟩ := hs.2.2.2.2.2.1
    refine ⟨n, fun σ hσ => ?_⟩
    rw [← Set.ncard_image_of_injective σ hi]
    exact hn _ hσ
  · obtain ⟨T,hT,ht⟩ := ho
    have hT' := hT.preimage (Set.image_injective.mpr hi).injOn
    refine ⟨hT'.toFinset, ?_⟩
    intro σ hσ
    obtain ⟨τ,htau,w,hw⟩ := ht σ hσ
    have hτ : i '' ((fun v => w⁻¹ • v) '' σ) = τ := by
      rw [images, ← hw, map_inv]
      simp [Set.image_image]
    refine ⟨_, hT'.mem_toFinset.mpr (show i '' _ ∈ T from hτ.symm ▸ htau), w, ?_⟩
    simp [Set.image_image]
  · intro σ hσ
    let lift : pstab W U σ → pstab G V (i '' σ) := fun w => ⟨j w.val, by
      rintro _ ⟨u, hu, rfl⟩
      rw [← he, w.property u hu]⟩
    have := hf _ hσ
    exact Finite.of_injective lift fun x y h => Subtype.ext (hj (congrArg Subtype.val h))

private lemma fixedComplex {G V W A : Type} [Group G] [Group W] [Group A] [Finite A]
    [MulAction G V] (f : A →* G) (j : W →* G) (hj : Function.Injective j)
    (comm : ∀ w a, j w * f a = f a * j w)
    (cover : ∀ c : G, (∀ a, c * f a = f a * c) → ∃ a w, c = f a * j w)
    {S : Set (Set V)} (hs : IsGComplex G V S) (hf : ∀ σ ∈ S, Finite (pstab G V σ)) :
    let U := {v : V // ∀ a, f a • v = v}
    let R : Set (Set U) := {σ | Subtype.val '' σ ∈ S}
    ∃ _ : MulAction W U, IsGComplex W U R ∧ ∀ σ ∈ R, Finite (pstab W U σ) := by
  intro U R
  let act : MulAction W U := {
    smul := fun w u => ⟨j w • u.val, by
      intro a
      rw [← mul_smul, ← comm, mul_smul, u.property a]⟩
    one_smul := fun u => Subtype.ext (show j 1 • u.val = u.val by simp)
    mul_smul := fun a b u =>
      Subtype.ext (show j (a*b) • u.val = j a • j b • u.val by rw [map_mul, mul_smul])
  }
  refine ⟨act, subcomplex j hj Subtype.val Subtype.val_injective (fun _ _ => rfl) hs hf ?_⟩
  obtain ⟨T,hT,ht⟩ := fixedOrbits f hs hf
  refine ⟨T, hT, ?_⟩
  intro σ hσ
  have hall (a : A) (v : V) (hv : v ∈ Subtype.val '' σ) : f a • v = v := by
    obtain ⟨u,_,rfl⟩ := hv
    exact u.property a
  obtain ⟨τ,hτ,c,hc,he⟩ := ht _ hσ hall
  obtain ⟨a,w,rfl⟩ := cover c hc
  refine ⟨τ,hτ,w,?_⟩
  apply Set.image_injective.mpr (MulAction.injective (f a))
  rw [Set.image_image]
  simp only [← mul_smul, he]
  exact (Set.image_congr (fun v hv => hall a v hv) |>.trans (Set.image_id _)).symm

private lemma freeOfFinite {W U : Type} [Group W] [MulAction W U]
    (hW : ∀ w : W, IsOfFinOrder w → w = 1)
    (R : Set (Set U)) (hf : ∀ σ ∈ R, Finite (pstab W U σ)) :
    ∀ σ ∈ R, ∀ w : W, (∀ u ∈ σ, w • u = u) → w = 1 := by
  intro σ hσ w hw
  have := hf _ hσ
  let v : pstab W U σ := ⟨w, hw⟩
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite v)
  apply hW
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨n, hn, ?_⟩
  change ((pstab W U σ).subtype v)^n = 1
  rw [← map_pow, he, map_one]

private lemma saturatedBound {L : Type} [AddCommGroup L] (U : AddSubgroup L)
    (hU : U.FG) (hs : ∀ x, (2 : ℤ) • x ∈ U → x ∈ U) :
    ∃ N : ℕ, ∀ x : L, (∃ m : ℕ, (2 : ℤ)^m • x = 0) → (2 : ℤ)^N • x = 0 := by
  let M := U.toIntSubmodule
  have hfin : M.FG := by
    obtain ⟨T, he, ht⟩ := (AddSubgroup.fg_iff U).mp hU
    refine Submodule.fg_def.mpr ⟨T, ht, ?_⟩
    ext x
    change x ∈ (Submodule.span ℤ T).toAddSubgroup ↔ x ∈ U
    rw [Submodule.span_int_eq_addSubgroupClosure, he]
  have hall (m : ℕ) (x : L) (hx : (2 : ℤ)^m • x = 0) : x ∈ M := by
    induction m generalizing x with
    | zero =>
      simp only [pow_zero, one_zsmul] at hx
      exact hx.symm ▸ M.zero_mem
    | succ m ih =>
      rw [pow_succ, mul_zsmul] at hx
      exact hs x (ih _ hx)
  let K (m : ℕ) : Submodule ℤ M := {
    carrier := {x | (2 : ℤ)^m • x.val = 0}
    zero_mem' := smul_zero _
    add_mem' := fun {x y} hx hy => by
      change (2 : ℤ)^m • (x.val + y.val) = 0
      rw [smul_add, show (2 : ℤ)^m • x.val = 0 from hx, zero_add]
      exact hy
    smul_mem' := fun r x hx => by
      change (2 : ℤ)^m • (r • x.val) = 0
      rw [smul_comm, show (2 : ℤ)^m • x.val = 0 from hx, smul_zero]
  }
  have hK : Monotone K := by
    intro m n hmn x hx
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hmn
    change (2 : ℤ)^(m+r) • x.val = 0
    rw [pow_add, mul_comm, mul_zsmul, show (2 : ℤ)^m • x.val = 0 from hx, smul_zero]
  obtain ⟨N,hN⟩ := monotone_stabilizes_iff_noetherian.mpr
    (isNoetherian_of_fg_of_noetherian M hfin) ⟨K,hK⟩
  refine ⟨N, ?_⟩
  rintro x ⟨m,hx⟩
  let v : M := ⟨x, hall m x hx⟩
  have hv : v ∈ K m := hx
  have he : K N = K (max N m) := hN _ (le_max_left _ _)
  show v ∈ K N
  rw [he]
  exact hK (le_max_right N m) hv

private lemma dyadicQuotient {M L : Type} [AddCommGroup M] [AddCommGroup L]
    (q : M →+ L) (z : ℕ → M)
    (hr : ∀ n, z n - (2 : ℤ) • z (n+1) = z (n+1) - (2 : ℤ) • z (n+2))
    (hinf : ∀ k : ℤ, k • (z 0 - z 1) = 0 → k = 0)
    (hk : ∀ x, q x = 0 ↔ ∃ k : ℤ, k • (z 0 - z 1) = x) (N : ℕ) :
    ∃ y : L, (2 : ℤ)^(N+1) • y = 0 ∧ (2 : ℤ)^N • y ≠ 0 := by
  let d (n : ℕ) := z n - z (n+1)
  have step (n : ℕ) : (2 : ℤ) • d (n+1) = d n := by
    dsimp [d]
    rw [zsmul_sub]
    have h := hr n
    calc (2 : ℤ) • z (n+1) - (2 : ℤ) • z (n+2) =
        z n - z (n+1) - ((z n - (2 : ℤ) • z (n+1)) -
          (z (n+1) - (2 : ℤ) • z (n+2))) := by abel
      _ = _ := by rw [h, sub_self, sub_zero]
  have power (n : ℕ) : (2 : ℤ)^n • d n = d 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_zsmul, step, ih]
  refine ⟨q (d (N+1)), ?_, ?_⟩
  · rw [← map_zsmul, power]
    exact (hk _).mpr ⟨1, one_zsmul _⟩
  · rw [← map_zsmul]
    intro he
    obtain ⟨k, h⟩ := (hk _).mp he
    have hh : (2*k : ℤ) • d 0 = d 0 := by
      rw [mul_zsmul, show k • d 0 = _ from h, ← mul_zsmul, ← pow_succ', power]
    have hzero := hinf (2*k-1) (by
      rw [sub_zsmul, one_zsmul, show (2*k : ℤ) • (z 0 - z 1) = _ from hh]
      exact add_neg_cancel _)
    omega

def H1 : Prop :=
  ∀ (G V : Type) [Group G] [MulAction G V] (S : Set (Set V))
    (f : Multiplicative (ZMod 2) →* G),
    IsGComplex G V S → ContractibleSpace (Realization V S) →
    let U := {v : V // ∀ a, f a • v = v}
    let R : Set (Set U) := {σ | Subtype.val '' σ ∈ S}
    ∀ (W : Type) [Group W] [MulAction W U],
      IsGComplex W U R → (∀ σ ∈ R, ∀ w : W, (∀ u ∈ σ, w • u = u) → w = 1) →
      ∃ M : AddSubgroup (groupHomology (Rep.trivial ℤ W ℤ) 3),
        M.FG ∧ ∀ x, (2 : ℤ) • x ∈ M → x ∈ M

def H2 : Prop :=
  ∃ (D A : Type) (_ : Group D) (_ : Group A)
    (e : Multiplicative (ZMod 2) →* D) (i : A →* D)
    (a b : (Fin 3 → Multiplicative ℤ) →* A),
    IsK 1 D ∧ Function.Injective e ∧ Function.Injective i ∧
    (∀ w : A, IsOfFinOrder w → w = 1) ∧
    (∀ w u, i w * e u = e u * i w) ∧
    (∀ c : D, (∀ u, c * e u = e u * c) → ∃ u w, c = e u * i w) ∧
    Function.Injective a ∧ Function.Injective b ∧
    let F := fun α : (Fin 3 → Multiplicative ℤ) →* A =>
      (groupHomology.map (A := Rep.trivial ℤ (Fin 3 → Multiplicative ℤ) ℤ)
        (B := Rep.trivial ℤ A ℤ) α (𝟙 _) 3).hom.toAddMonoidHom
    ∃ z : ℕ → groupHomology (Rep.trivial ℤ A ℤ) 3,
      (∀ n, z n - (2 : ℤ) • z (n+1) = z (n+1) - (2 : ℤ) • z (n+2)) ∧
      (∀ k : ℤ, k • (z 0 - z 1) = 0 → k = 0) ∧
      ∀ x, (∃ y, F a y - F b y = x) ↔ ∃ k : ℤ, k • (z 0 - z 1) = x

def H3 : Prop :=
  ∀ (D A : Type) [Group D] [Group A]
    (e : Multiplicative (ZMod 2) →* D) (i : A →* D)
    (a b : (Fin 3 → Multiplicative ℤ) →* A)
    (ha : Function.Injective a) (hb : Function.Injective b),
    IsK 1 D → Function.Injective e → Function.Injective i →
    (∀ w : A, IsOfFinOrder w → w = 1) →
    (∀ w u, i w * e u = e u * i w) →
    (∀ c : D, (∀ u, c * e u = e u * c) → ∃ u w, c = e u * i w) →
    let W := HNNExtension A a.range b.range
      ((MonoidHom.ofInjective ha).symm.trans (MonoidHom.ofInjective hb))
    (∀ w : W, IsOfFinOrder w → w = 1) ∧
    ∃ (G : Type) (_ : Group G) (f : Multiplicative (ZMod 2) →* G) (j : W →* G),
      IsK 2 G ∧ Function.Injective j ∧ (∀ w u, j w * f u = f u * j w) ∧
      (∀ c : G, (∀ u, c * f u = f u * c) → ∃ u w, c = f u * j w)

def H4 : Prop :=
  ∀ (A : Type) [Group A] (a b : (Fin 3 → Multiplicative ℤ) →* A)
    (ha : Function.Injective a) (hb : Function.Injective b),
    let W := HNNExtension A a.range b.range
      ((MonoidHom.ofInjective ha).symm.trans (MonoidHom.ofInjective hb))
    let F := fun α : (Fin 3 → Multiplicative ℤ) →* A =>
      (groupHomology.map (A := Rep.trivial ℤ (Fin 3 → Multiplicative ℤ) ℤ)
        (B := Rep.trivial ℤ A ℤ) α (𝟙 _) 3).hom.toAddMonoidHom
    let q := (groupHomology.map (A := Rep.trivial ℤ A ℤ)
      (B := Rep.trivial ℤ W ℤ) HNNExtension.of (𝟙 _) 3).hom.toAddMonoidHom
    ∀ x, q x = 0 ↔ ∃ y, F a y - F b y = x

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_132037_c2.main := by
  intro h1 h2 h3 h4
  refine ⟨fun G _ => inclusion G, ?_⟩
  obtain ⟨D,A,dg,ag,e,i,a,b,hD,he,hi,ht,comm,cover,ha,hb,z,hr,hinf,himg⟩ := h2
  obtain ⟨hW, G, gg, f, j, hg, hj, hcomm, hcover⟩ :=
    h3 D A e i a b ha hb hD he hi ht comm cover
  refine ⟨G, gg, hg, ?_⟩
  intro hk
  let W := HNNExtension A a.range b.range
    ((MonoidHom.ofInjective ha).symm.trans (MonoidHom.ofInjective hb))
  rw [IsK] at hk
  obtain ⟨V, act, S, hs, hc, hf⟩ := hk
  obtain ⟨wa, hR, htR⟩ := fixedComplex f j hj hcomm hcover hs
    (fun σ hσ => by simpa only [IsK] using hf σ hσ)
  obtain ⟨M, hfg, hsat⟩ := h1 G V S f hs hc W hR (freeOfFinite hW _ htR)
  obtain ⟨N, hn⟩ := saturatedBound M hfg hsat
  let q := (groupHomology.map (A := Rep.trivial ℤ A ℤ)
    (B := Rep.trivial ℤ W ℤ) HNNExtension.of (𝟙 _) 3).hom.toAddMonoidHom
  obtain ⟨y, hy, hne⟩ := dyadicQuotient q z hr hinf
    (fun x => (h4 A a b ha hb x).trans (himg x)) N
  exact hne (hn y ⟨N+1, hy⟩)

end OMA.R_mo_132037_c2_R1
