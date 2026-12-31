import OMAReductions.R_opg_rank_vs_genus_R1_H1_R1
import Mathlib

-- Reduction opg-rank-vs-genus.R1.H1.R1.H2.R1 of step opg-rank-vs-genus.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

/-!
From signed chambers to a graph of boxes

The local Euclidean assumption enters through real lifts of circle maps near
a deleted vertex. Applying these to affine potentials on link triangles and
counting dimensions over the rationals gives an Euler bound. The remaining
inputs concern only surfaces with marked disks and boxes glued in pairs.

The cone coordinate in each tetrahedron stops at the first of two planes.
One pairs disks across the middle of an edge. The other is the marked outer
surface. Both descriptions include the rim.
-/

open OMA.S_opg_rank_vs_genus
open Set Function Topology Relation
open scoped unitInterval

namespace OMA.R_opg_rank_vs_genus_R1_H1_R1_H2_R1

/-- Straighten two families of triangulated surfaces. In each family the
triangles are paired along edges opposite each colour. The vertex count is
the sum of the numbers of two-colour orbits. It gives Euler characteristic
at least twice the number of components. The truncated colour-zero corners
are disks, paired between the families by the identical edge colours 1 and 2.
Send the disks to the indicated squares in a cube face with the same
parametrization on both sides, distinguishing their interiors. -/
def H1 : Prop :=
  ∀ (m : ℕ) (s : Bool → Fin 3 → Equiv.Perm (Fin m)) (sign : Fin m → Bool)
    (v : Bool → Fin m → Fin m) (d : Fin m → Fin m),
    (∀ b a i, s b a (s b a i) = i ∧ sign (s b a i) ≠ sign i) →
    (∀ b a, a ≠ 0 → s b a = s false a) →
    (∀ b i j, v b i = v b j ↔ EqvGen (fun k l => ∃ a, s b a k = l) i j) →
    (∀ b i j, d i = d j ↔ EqvGen (fun k l => ∃ a, a ≠ 0 ∧ s b a k = l) i j) →
    (∀ b, m + 4 * Nat.card (range (v b)) ≤ 2 * Nat.card
      (Σ k : Fin 3, Quotient (EqvGen.setoid (fun i j => ∃ a, a ≠ k ∧ s b a i = j)))) →
    ∃ L : Bool → Fin m → ↥(stdSimplex ℝ (Fin 3)) → (Fin 3 → ℝ),
      (∀ b i, Continuous (L b i)) ∧ (∀ b i x, ‖L b i x‖ = 1) ∧
      (∀ b i z, ‖z‖ = 1 → ∃ j x, v b i = v b j ∧ L b j x = z) ∧
      (∀ b i j x y, v b i = v b j ∧ L b i x = L b j y ↔ x = y ∧
        EqvGen (fun k l => ∃ a, x.val a = 0 ∧ s b a k = l) i j) ∧
      (∀ i x, 1 ≤ 3 * x.val 0 → L false i x = L true i x) ∧
      ∀ b i j x, v b i = v b j →
        let z := L b i x
        let w := max |4 * (m : ℝ) * z 1 - 4 * (d j).val| |4 * (m : ℝ) * z 2|
        (z 0 = 1 ∧ w ≤ 1 ↔ d i = d j ∧ 1 ≤ 3 * x.val 0) ∧
        (z 0 = 1 ∧ w < 1 ↔ d i = d j ∧ 1 < 3 * x.val 0)

/-- A connected bipartite graph of cubes with common top-face squares.
The two vertex maps are constant on each edge label. Use just the vertices
and edges in the images, allowing repeated chamber indices and parallel edges.
The last condition marks the exterior, including the rims of the squares. -/
def H2 : Prop :=
  ∀ (m : ℕ) (v : Bool → Fin m → Fin m) (d : Fin m → Fin m),
    Nonempty (Fin m) → (∀ i j, d i = d j → ∀ b, v b i = v b j) →
    (∀ i j, EqvGen (fun k l => ∃ b, v b k = v b l) i j) →
    ∃ (g : ℕ) (F : Bool → Fin m → ↥{z : Fin 3 → ℝ | ‖z‖ ≤ 1} → ↥(handlebody g)),
      (∀ b i, Continuous (F b i)) ∧ (∀ y, ∃ b i z, F b i z = y) ∧
      (∀ b i j z w, F b i z = F b j w ↔ v b i = v b j ∧ z = w) ∧
      (∀ i j z w, F false i z = F true j w ↔ z = w ∧ z.val 0 = 1 ∧
        ∃ k, v false i = v false k ∧ v true j = v true k ∧
          max |4 * (m : ℝ) * z.val 1 - 4 * (d k).val| |4 * (m : ℝ) * z.val 2| ≤ 1) ∧
      ∀ b i z, F b i z ∈ handlebodyBoundary g ↔ ‖z.val‖ = 1 ∧
        ¬(z.val 0 = 1 ∧ ∃ k, v b i = v b k ∧
          max |4 * (m : ℝ) * z.val 1 - 4 * (d k).val| |4 * (m : ℝ) * z.val 2| < 1)

/-- A real lift on an open star-convex set with a prescribed value. -/
lemma liftOnStar {s : Set (Fin 3 → ℝ)} {a p : Fin 3 → ℝ}
    (ho : IsOpen s) (hc : StarConvex ℝ a s) (hp : p ∈ s)
    {f : (Fin 3 → ℝ) → AddCircle (1 : ℝ)} (hf : ContinuousOn f s)
    {e : ℝ} (he : (e : AddCircle (1 : ℝ)) = f p) :
    ∃ g : (Fin 3 → ℝ) → ℝ, ContinuousOn g s ∧ g p = e ∧
      ∀ x ∈ s, (g x : AddCircle (1 : ℝ)) = f x := by
  classical
  let := hc.contractibleSpace ⟨p,hp⟩
  let := ho.locallyPathConnectedSpace
  let F : C(↥s, AddCircle (1 : ℝ)) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hf⟩
  obtain ⟨G, ⟨hG,hl⟩, _⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    F ⟨p,hp⟩ e he
  let g (x : Fin 3 → ℝ) := if h : x ∈ s then G ⟨x,h⟩ else 0
  refine ⟨g, continuousOn_iff_continuous_domRestrict.mpr ?_, by simp [g,hp,hG], ?_⟩
  · convert G.continuous using 1
    ext x
    simp [Set.domRestrict,g,x.property]
  · intro x hx
    simp only [g, dif_pos hx]
    exact congrFun hl ⟨x,hx⟩

private lemma axisDeleted {r : ℝ} (hr : 0 < r) :
    IsPreconnected {x : Fin 3 → ℝ | x ∈ Metric.ball 0 r ∧ (x 1 ≠ 0 ∨ x 2 ≠ 0)} := by
  let P (i : Fin 3) := {x : Fin 3 → ℝ | x ∈ Metric.ball 0 r ∧ 0 < x i}
  let N (i : Fin 3) := {x : Fin 3 → ℝ | x ∈ Metric.ball 0 r ∧ x i < 0}
  have hp (i) : Convex ℝ (P i) := by
    intro x hx y hy a b ha hb h
    refine ⟨convex_ball _ _ hx.1 hy.1 ha hb h, ?_⟩
    change 0 < a * x i + b * y i
    rcases ha.eq_or_lt with e | e
    · rw [← e, zero_mul, zero_add]
      exact mul_pos (by linarith) hy.2
    exact add_pos_of_pos_of_nonneg (mul_pos e hx.2) (mul_nonneg hb hy.2.le)
  have hn (i) : Convex ℝ (N i) := by
    intro x hx y hy a b ha hb h
    refine ⟨convex_ball _ _ hx.1 hy.1 ha hb h, ?_⟩
    change a * x i + b * y i < 0
    rcases ha.eq_or_lt with e | e
    · rw [← e, zero_mul, zero_add]
      exact mul_neg_of_pos_of_neg (by linarith) hy.2
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg e hx.2) (mul_nonpos_of_nonneg_of_nonpos hb hy.2.le)
  have mem (x y : ℝ) (hx : |x| < r) (hy : |y| < r) :
      ![0,x,y] ∈ Metric.ball (0 : Fin 3 → ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr]
    intro i
    fin_cases i <;> simp [hr,hx,hy,Real.norm_eq_abs]
  have hp' : |r/2| < r := by rw [abs_of_pos (by linarith : 0 < r / 2)]; linarith
  have hn' : |-(r/2)| < r := by rw [abs_neg]; exact hp'
  have e : {x : Fin 3 → ℝ | x ∈ Metric.ball 0 r ∧ (x 1 ≠ 0 ∨ x 2 ≠ 0)} =
      ((P 1 ∪ P 2) ∪ N 1) ∪ N 2 := by
    ext x
    simp only [P,N,mem_ofPred_eq,mem_union,ne_iff_lt_or_gt]
    tauto
  rw [e]
  refine IsPreconnected.union ![0,r/2,-(r/2)]
    (.inl (.inl ⟨mem _ _ hp' hn', ?_⟩)) ⟨mem _ _ hp' hn', ?_⟩ ?_ (hn 2).isPreconnected
  · change 0 < r/2; linarith
  · change -(r/2) < 0; linarith
  refine IsPreconnected.union ![0,-(r/2),r/2]
    (.inr ⟨mem _ _ hn' hp', ?_⟩) ⟨mem _ _ hn' hp', ?_⟩ ?_ (hn 1).isPreconnected
  · change 0 < r/2; linarith
  · change -(r/2) < 0; linarith
  refine IsPreconnected.union ![0,r/2,r/2] ⟨mem _ _ hp' hp', ?_⟩ ⟨mem _ _ hp' hp', ?_⟩
    (hp 1).isPreconnected (hp 2).isPreconnected <;> change 0 < r/2 <;> linarith

private lemma slitStar {r t : ℝ} (ht : t ≠ 0) (htr : |t| < r) :
    StarConvex ℝ ![t,0,0] {x : Fin 3 → ℝ | x ∈ Metric.ball 0 r ∧
      (x 1 ≠ 0 ∨ x 2 ≠ 0 ∨ 0 < t * x 0)} := by
  have hr := (abs_nonneg t).trans_lt htr
  have hmem : ![t,0,0] ∈ Metric.ball (0 : Fin 3 → ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr]
    intro i
    fin_cases i <;> simp [hr,htr,Real.norm_eq_abs]
  intro y hy a b ha hb h
  refine ⟨convex_ball _ _ hmem hy.1 ha hb h, ?_⟩
  change a * 0 + b * y 1 ≠ 0 ∨ a * 0 + b * y 2 ≠ 0 ∨ 0 < t * (a * t + b * y 0)
  rcases hb.eq_or_lt with e | e
  · have ha1 : a = 1 := by linarith
    right; right
    simpa [← e, ha1] using mul_self_pos.mpr ht
  simp only [mul_zero, zero_add]
  rcases hy.2 with h1|h2|h0
  · exact Or.inl (mul_ne_zero e.ne' h1)
  · exact Or.inr (Or.inl (mul_ne_zero e.ne' h2))
  right; right
  rw [mul_add,mul_left_comm t a,mul_left_comm t b]
  exact add_pos_of_nonneg_of_pos (mul_nonneg ha (mul_self_nonneg t)) (mul_pos e h0)

/-- Delete the two opposite half axes in turn. Each slit ball is star convex.
The intersection is the ball minus its first axis, so a lift on each slit
ball with a common starting value agrees everywhere on the overlap. -/
lemma puncturedLift {r : ℝ} (hr : 0 < r)
    {f : (Fin 3 → ℝ) → AddCircle (1 : ℝ)}
    (hf : ContinuousOn f (Metric.ball 0 r \ {0})) :
    ∃ g : (Fin 3 → ℝ) → ℝ, ContinuousOn g (Metric.ball 0 r \ {0}) ∧
      ∀ x ∈ Metric.ball 0 r \ {0}, (g x : AddCircle (1 : ℝ)) = f x := by
  classical
  let U (t : ℝ) := {x : Fin 3 → ℝ | x ∈ Metric.ball 0 r ∧
    (x 1 ≠ 0 ∨ x 2 ≠ 0 ∨ 0 < t * x 0)}
  have ho (t) : IsOpen (U t) := Metric.isOpen_ball.inter
    ((isOpen_ne_fun (continuous_apply 1) continuous_const).union
      ((isOpen_ne_fun (continuous_apply 2) continuous_const).union
        (isOpen_lt continuous_const (continuous_const.mul (continuous_apply 0)))))
  let t := r/2
  have ht : 0 < t := half_pos hr
  have le : |t| < r := by rw [abs_of_pos ht]; exact half_lt_self hr
  have hu : U t ∪ U (-t) = Metric.ball 0 r \ {(0 : Fin 3 → ℝ)} := by
    ext x
    constructor
    · rintro (⟨hx,h⟩|⟨hx,h⟩) <;> refine ⟨hx,?_⟩ <;> rintro (e : x = 0) <;> simp [e] at h
    rintro ⟨hx,hn⟩
    by_cases h : x 1 ≠ 0 ∨ x 2 ≠ 0
    · exact Or.inl ⟨hx,by tauto⟩
    push Not at h
    have hn0 : x 0 ≠ 0 := by
      intro he
      apply hn
      change x = 0
      ext i
      fin_cases i <;> simp [he,h.1,h.2]
    rcases lt_or_gt_of_ne (mul_ne_zero ht.ne' hn0) with e|e
    · exact Or.inr ⟨hx, Or.inr (Or.inr (by rwa [neg_mul,neg_pos]))⟩
    exact Or.inl ⟨hx,Or.inr (Or.inr e)⟩
  have hc : IsPreconnected (U t ∩ U (-t)) := by
    convert axisDeleted hr using 1
    ext x
    simp only [U, mem_ofPred_eq, mem_inter_iff, neg_mul, neg_pos]
    grind
  let p : Fin 3 → ℝ := ![0,t,0]
  have hp (a) : p ∈ U a := by
    refine ⟨?_,Or.inl ht.ne'⟩
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr]
    intro i
    fin_cases i <;> simp [p,hr,le,Real.norm_eq_abs]
  obtain ⟨e,he⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) (f p)
  rw [← hu] at hf ⊢
  obtain ⟨g,hg,hp1,hg'⟩ := liftOnStar (ho t) (slitStar ht.ne' le) (hp _)
    (hf.mono subset_union_left) he
  obtain ⟨k,hk,hp2,hk'⟩ := liftOnStar (ho (-t)) (slitStar (neg_ne_zero.mpr ht.ne')
    (by rwa [abs_neg])) (hp _) (hf.mono subset_union_right) he
  have heq : EqOn g k (U t ∩ U (-t)) :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).eqOn_of_comp_eqOn hc (hg.mono inter_subset_left)
      (hk.mono inter_subset_right) (fun x hx => (hg' x hx.1).trans (hk' x hx.2).symm)
      ⟨hp _,hp _⟩ (hp1.trans hp2.symm)
  let G (x) := if x ∈ U t then g x else k x
  have e1 : EqOn G g (U t) := fun x hx => if_pos hx
  have e2 : EqOn G k (U (-t)) := by
    intro x hx
    by_cases h : x ∈ U t
    · exact (e1 h).trans (heq ⟨h,hx⟩)
    exact if_neg h
  refine ⟨G, (hg.congr e1).union_of_isOpen (hk.congr e2) (ho _) (ho _), ?_⟩
  rintro x (hx|hx)
  · rw [e1 hx,hg' x hx]
  rw [e2 hx,hk' x hx]

lemma localLift {M : Type} [TopologicalSpace M] (z : M)
    (h : ∃ (f : (Fin 3 → ℝ) → M) (U : Set (Fin 3 → ℝ)),
      Continuous f ∧ IsOpenMap f ∧ IsOpen U ∧ z ∈ f '' U ∧ InjOn f U)
    (S : Set M) (hs : IsOpen S) (hz : z ∈ S)
    (φ : M → AddCircle (1 : ℝ)) (hp : ContinuousOn φ (S \ {z})) :
    ∃ V : Set M, IsOpen V ∧ z ∈ V ∧ ∃ g : M → ℝ, ContinuousOn g (V \ {z}) ∧
      ∀ y ∈ V \ {z}, (g y : AddCircle (1 : ℝ)) = φ y := by
  obtain ⟨F,U,hF,ho,hu,⟨x,hx,rfl⟩,hi⟩ := h
  let e := Homeomorph.addRight x
  let f := F ∘ e
  have cf : Continuous f := hF.comp e.continuous
  have of' : IsOpenMap f := ho.comp e.isOpenMap
  have h0 : f 0 = F x := by simp [f,e]
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp
    ((hu.preimage e.continuous).inter (hs.preimage cf)) (0 : Fin 3 → ℝ)
    ⟨by simpa [e] using hx,by rwa [mem_preimage,h0]⟩
  let B := Metric.ball (0 : Fin 3 → ℝ) r
  have hb : (0 : Fin 3 → ℝ) ∈ B := Metric.mem_ball_self hr
  have hin : InjOn f B := fun a ha b hb' eq => e.injective (hi (hr' ha).1 (hr' hb').1 eq)
  have hm : MapsTo f (B \ {0}) (S \ {F x}) := by
    intro a ha
    exact ⟨(hr' ha.1).2, fun h' => ha.2 (hin ha.1 hb ((show f a = F x from h').trans h0.symm))⟩
  obtain ⟨g,hg,hg'⟩ := puncturedLift hr (hp.comp cf.continuousOn hm)
  let j := invFunOn f B
  have hj : LeftInvOn j f B := hin.leftInvOn_invFunOn
  have cj : ContinuousOn j (f '' B) :=
    (of'.domRestrict Metric.isOpen_ball).continuousOn_image_of_leftInvOn hj
  have mj : MapsTo j (f '' B \ {F x}) (B \ {0}) := by
    rintro _ ⟨⟨a,ha,rfl⟩,hne⟩
    rw [hj ha]
    refine ⟨ha,?_⟩
    rintro (e' : a = 0)
    exact hne (e'.symm ▸ h0 : f a = F x)
  refine ⟨f '' B,of' B Metric.isOpen_ball,⟨0,hb,h0⟩,g ∘ j,
    hg.comp (cj.mono sdiff_subset) mj, ?_⟩
  rintro _ ⟨⟨a,ha,rfl⟩,hne⟩
  have hja := mj (show f a ∈ f '' B \ {F x} from ⟨⟨a,ha,rfl⟩,hne⟩)
  rw [hj ha] at hja
  simpa only [comp_apply,hj ha] using hg' a hja

/-- Descend the phases from the compact chamber cover. Separate each apex from
the other apex images before applying the local chart argument. Compactness
and finiteness give a single positive level valid in every chamber. -/
lemma simultaneousLift {M : Type} [TopologicalSpace M] [T2Space M]
    (charts : ∀ z : M, ∃ (f : (Fin 3 → ℝ) → M) (U : Set (Fin 3 → ℝ)),
      Continuous f ∧ IsOpenMap f ∧ IsOpen U ∧ z ∈ f '' U ∧ InjOn f U)
    {m : ℕ} {D : Type} [TopologicalSpace D] [CompactSpace D] [Nonempty D]
    (F : Fin m → I × D → M) (hc : ∀ i, Continuous (F i)) (hs : ∀ z, ∃ i t, F i t = z)
    (hr : ∀ i j t u, F i t = F j u → t.1 = u.1)
    (a : Fin m → M) (ha : ∀ i x, F i (0,x) = a i)
    (p : Fin m → D → ℝ) (hp : ∀ i, Continuous (p i))
    (hgl : ∀ i j (r : I) x y, 0 < r → r < 1 → F i (r,x) = F j (r,y) →
      (p i x : AddCircle (1 : ℝ)) = p j y) :
    ∃ (r : I) (g : M → M → ℝ), 0 < r ∧ r < 1 ∧ ∀ i,
      Continuous (fun x => g (a i) (F i (r,x))) ∧
      ∀ x, (g (a i) (F i (r,x)) : AddCircle (1 : ℝ)) = p i x := by
  classical
  let π : Fin m × I × D → M := fun z => F z.1 z.2
  have cπ : Continuous π := continuous_prod_of_discrete_left.mpr hc
  have sπ : Surjective π := by
    intro z
    obtain ⟨i,t,h⟩ := hs z
    exact ⟨(i,t),h⟩
  have q := cπ.isClosedMap.isQuotientMap cπ sπ
  choose j u h using hs
  let ρ := fun z => (u z).1
  have hρ (i t) : ρ (F i t) = t.1 := hr _ _ _ _ (h (F i t))
  have cρ : Continuous ρ := by
    rw [q.continuous_iff,continuous_prod_of_discrete_left]
    intro i
    simp only [comp_apply,π,hρ]
    exact continuous_fst
  let φ (z) : AddCircle (1 : ℝ) := p (j z) (u z).2
  have hφ (i) (r : I) (x) (h0 : 0 < r) (h1 : r < 1) : φ (F i (r,x)) = p i x := by
    refine hgl _ _ r _ _ h0 h1 ?_
    have e : (u (F i (r,x))).1 = r := hρ _ _
    conv_lhs => arg 2; lhs; rw [← e]
    exact h _
  let W := ρ ⁻¹' Ioo 0 1
  have cφ : ContinuousOn φ W := by
    rw [q.continuousOn_isOpen_iff (isOpen_Ioo.preimage cρ), continuousOn_prod_of_discrete_left]
    intro i
    apply (((AddCircle.continuous_mk' (1 : ℝ)).comp ((hp i).comp
      (continuous_snd (X := I)))).continuousOn).congr
    rintro ⟨r,x⟩ hx
    have hx' : ρ (F i (r,x)) ∈ Ioo 0 1 := hx
    rw [hρ] at hx'
    exact hφ i r x hx'.1 hx'.2
  have hh (z : M) : ∃ V : Set M, ∃ g : M → ℝ, IsOpen V ∧ z ∈ V ∧
      (z ∈ range a → ContinuousOn g (V \ {z}) ∧
        ∀ y ∈ V \ {z}, (g y : AddCircle (1 : ℝ)) = φ y) := by
    by_cases e : z ∈ range a
    · let S := ρ ⁻¹' Iio 1 \ (range a \ {z})
      have os : IsOpen S := (isOpen_Iio.preimage cρ).sdiff (finite_range a).sdiff.isClosed
      have hS : z ∈ S := by
        refine ⟨?_,fun hz => hz.2 rfl⟩
        obtain ⟨k,rfl⟩ := e
        obtain ⟨x⟩ := ‹Nonempty D›
        change ρ (a k) < 1
        rw [← ha k x, hρ]
        exact zero_lt_one
      have sub : S \ {z} ⊆ W := by
        rintro y ⟨⟨hy,hn⟩,hne⟩
        refine ⟨lt_of_le_of_ne (unitInterval.nonneg _) ?_,hy⟩
        intro he
        have hh : F (j y) (0,(u y).2) = y := by
          rw [show (0 : I) = (u y).1 from he]
          exact h _
        exact hn ⟨⟨j y, (ha _ _).symm.trans hh⟩, hne⟩
      obtain ⟨V,ho,hz,g,hg⟩ := localLift z (charts z) S os hS φ (cφ.mono sub)
      exact ⟨V,g,ho,hz,fun _ => hg⟩
    exact ⟨univ,fun _ => 0,isOpen_univ,trivial,fun h' => (e h').elim⟩
  choose V g hv hz hg using hh
  have ev : ∀ᶠ r in 𝓝[>] (0 : I), ∀ i x, F i (r,x) ∈ V (a i) := by
    rw [Filter.eventually_all]
    intro i
    obtain ⟨U,T,hu,_,hu0,ht,hs'⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : I)))
      (isCompact_univ (X := D)) ((hv (a i)).preimage (hc i))
      (by rintro ⟨r,x⟩ ⟨(e : r = 0),-⟩; subst r; exact (ha i x).symm ▸ hz (a i))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hu.mem_nhds (hu0 rfl))] with r hru x
    exact hs' (show (r,x) ∈ U ×ˢ T from ⟨hru,ht trivial⟩)
  have : (𝓝[>] (0 : I)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1,zero_lt_one⟩
  have ev0 : ∀ᶠ r in 𝓝[>] (0 : I), 0 < r := self_mem_nhdsWithin
  have ev1 : ∀ᶠ r in 𝓝[>] (0 : I), r < 1 :=
    (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, hV, h0, h1⟩ := (ev.and (ev0.and ev1)).exists
  refine ⟨r,g,h0,h1,fun i => ?_⟩
  have hm (x) : F i (r,x) ∈ V (a i) \ {a i} := by
    refine ⟨hV i x, ?_⟩
    intro he
    exact (ne_of_gt (show 0 < r from h0)) (hr i i (r,x) (0,x)
      ((show F i (r,x) = a i from he).trans (ha i x).symm))
  obtain ⟨cg,lg⟩ := hg (a i) ⟨i,rfl⟩
  exact ⟨cg.comp_continuous ((hc i).comp (continuous_const.prodMk continuous_id)) hm,
    fun x => (lg _ (hm x)).trans (hφ i r x h0 h1)⟩

lemma polar :
    ∃ T : I × ↥(stdSimplex ℝ (Fin 3)) → ↥(stdSimplex ℝ (Fin 4)),
    Continuous T ∧ Surjective T ∧
    (∀ x, (T x).val 0 = 1 - x.1.val ∧ ∀ k : Fin 3, (T x).val k.succ = x.1.val * x.2.val k) ∧
    ∀ x y, T x = T y ↔ x.1 = y.1 ∧ (x.1 = 0 ∨ x.2 = y.2) := by
  let T : I × ↥(stdSimplex ℝ (Fin 3)) → ↥(stdSimplex ℝ (Fin 4)) := fun p =>
    ⟨Fin.cons (1 - p.1.val) (fun k : Fin 3 => p.1.val * p.2.val k), by
      constructor
      · intro k
        refine Fin.cases ?_ (fun j => ?_) k
        · exact sub_nonneg.mpr p.1.property.2
        exact mul_nonneg p.1.property.1 (p.2.property.1 j)
      · rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ, ← Finset.mul_sum, p.2.property.2]
        ring⟩
  refine ⟨T, ?_, ?_, fun _ => ⟨rfl,fun _ => rfl⟩, ?_⟩
  · apply Continuous.subtype_mk
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]; fun_prop
    simp only [Fin.cons_succ]
    exact (continuous_subtype_val.comp continuous_fst).mul
      ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))
  · intro y
    have he := y.property.2
    rw [Fin.sum_univ_succ] at he
    let r : I := ⟨1 - y.val 0, by
      refine ⟨?_,sub_le_self _ (y.property.1 _)⟩
      linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => y.property.1 (Fin.succ i : Fin 4))]⟩
    by_cases hr : r.val = 0
    · refine ⟨(r,stdSimplex.vertex 0),Subtype.ext ?_⟩
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact sub_sub_cancel _ _
      have hj := Finset.single_le_sum (f := fun i : Fin 3 => y.val i.succ)
        (fun i _ => y.property.1 _) (Finset.mem_univ j)
      change r.val * _ = y.val j.succ
      rw [hr,zero_mul]
      change 1 - y.val 0 = 0 at hr
      exact le_antisymm (y.property.1 _) (by linarith)
    let x : ↥(stdSimplex ℝ (Fin 3)) := ⟨fun k => y.val k.succ / r.val, by
      refine ⟨fun k => div_nonneg (y.property.1 _) r.property.1,?_⟩
      rw [← Finset.sum_div,div_eq_iff hr,one_mul]
      change _ = 1 - y.val 0
      linarith⟩
    refine ⟨(r,x),Subtype.ext ?_⟩
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact sub_sub_cancel _ _
    exact mul_div_cancel₀ _ hr
  · rintro ⟨r,x⟩ ⟨s,y⟩
    constructor
    · intro h
      have e : 1 - r.val = 1 - s.val := congrArg (fun t => t.val 0) h
      have es : r = s := Subtype.ext (sub_right_inj.mp e)
      subst s
      refine ⟨rfl, or_iff_not_imp_left.mpr (fun hr => Subtype.ext ?_)⟩
      ext i
      exact mul_left_cancel₀ (show r.val ≠ 0 from fun hz => hr (Subtype.ext hz))
        (show r.val * x.val i = r.val * y.val i from congrArg (fun t => t.val i.succ) h)
    rintro ⟨(e : r = s),h⟩
    subst s
    rcases h with (h : r = 0)|(h : x = y)
    · subst r
      apply Subtype.ext
      ext i
      refine Fin.cases rfl (fun j => ?_) i
      change (0 : ℝ) * _ = 0 * _
      simp
    rw [h]

private lemma polarFaces {M : Type} {m : ℕ}
    (F : Fin m → ↥(stdSimplex ℝ (Fin 4)) → M)
    (s : Fin 4 → Equiv.Perm (Fin m))
    (h : ∀ i j t u, F i t = F j u ↔ t = u ∧
      EqvGen (fun k l => ∃ a, t.val a = 0 ∧ s a k = l) i j)
    (T : I × ↥(stdSimplex ℝ (Fin 3)) → ↥(stdSimplex ℝ (Fin 4)))
    (ht : ∀ x, (T x).val 0 = 1 - x.1.val ∧
      ∀ k : Fin 3, (T x).val k.succ = x.1.val * x.2.val k)
    (he : ∀ x y, T x = T y ↔ x.1 = y.1 ∧ (x.1 = 0 ∨ x.2 = y.2))
    (i j : Fin m) (x y : I × ↥(stdSimplex ℝ (Fin 3))) (hr : x.1 < 1) :
    F i (T x) = F j (T y) ↔ x.1 = y.1 ∧ (x.1 = 0 ∨ x.2 = y.2) ∧
      EqvGen (fun k l => ∃ a : Fin 3, (x.1 = 0 ∨ x.2.val a = 0) ∧ s a.succ k = l) i j := by
  have e : (fun k l => ∃ a, (T x).val a = 0 ∧ s a k = l) =
      (fun k l => ∃ a : Fin 3, (x.1 = 0 ∨ x.2.val a = 0) ∧ s a.succ k = l) := by
    ext k l
    constructor
    · rintro ⟨a,hg,hs⟩
      cases a using Fin.cases with
      | zero =>
        rw [(ht x).1] at hg
        exact (ne_of_gt (sub_pos.mpr (show x.1.val < 1 from hr)) hg).elim
      | succ a =>
        rw [(ht x).2, mul_eq_zero] at hg
        exact ⟨a,hg.imp_left (fun h' => Subtype.ext h'),hs⟩
    rintro ⟨a,hg,hs⟩
    refine ⟨a.succ,?_,hs⟩
    rw [(ht x).2,mul_eq_zero]
    exact hg.imp_left (fun h' => congrArg Subtype.val h')
  rw [h,e,he,and_assoc]

private lemma phaseAgree {m : ℕ} (s : Fin 3 → Equiv.Perm (Fin m))
    (P : Fin m → Fin 3 → ℝ)
    (h : ∀ i a, ∃ n : ℤ, ∀ k, k ≠ a → P (s a i) k - P i k = n)
    (x : ↥(stdSimplex ℝ (Fin 3))) {i j : Fin m}
    (hij : EqvGen (fun k l => ∃ a, x.val a = 0 ∧ s a k = l) i j) :
    ((∑ k, x.val k * P i k : ℝ) : AddCircle (1 : ℝ)) = (∑ k, x.val k * P j k : ℝ) := by
  induction hij with
  | refl => rfl
  | symm _ _ _ e => exact e.symm
  | trans _ _ _ _ _ e d => exact e.trans d
  | rel i j h' =>
    obtain ⟨a,ha,rfl⟩ := h'
    obtain ⟨n,hn⟩ := h i a
    apply QuotientAddGroup.eq.mpr
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨n,?_⟩
    rw [zsmul_eq_mul,mul_one,add_comm,← sub_eq_add_neg,← Finset.sum_sub_distrib]
    calc
      (n : ℝ) = ∑ k, x.val k * (n : ℝ) := by rw [← Finset.sum_mul,x.property.2,one_mul]
      _ = _ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k = a
        · simp [hk,ha]
        rw [← mul_sub,hn _ hk]

private lemma offset {D : Type} [TopologicalSpace D] [PreconnectedSpace D] [Nonempty D]
    (p g : D → ℝ) (hp : Continuous p) (hg : Continuous g)
    (h : ∀ x, (g x : AddCircle (1 : ℝ)) = p x) :
    ∃ d : ℝ, ∀ x, g x = p x - d := by
  obtain ⟨a⟩ := ‹Nonempty D›
  let d := p a - g a
  have hd : (d : AddCircle (1 : ℝ)) = 0 := by unfold d; rw [AddCircle.coe_sub,h,sub_self]
  have he : EqOn g (fun x => p x - d) univ :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).eqOn_of_comp_eqOn isPreconnected_univ hg.continuousOn
      (hp.sub continuous_const).continuousOn (by
        intro x _
        change (g x : AddCircle (1 : ℝ)) = ((p x - d : ℝ) : AddCircle (1 : ℝ))
        rw [h, AddCircle.coe_sub, hd, sub_zero]) (mem_univ a) (by simp [d])
  exact ⟨d, fun x => he (mem_univ x)⟩

/-- Every integral change of potential on the link is globally exact. -/
lemma linkExact {M : Type} [TopologicalSpace M] [T2Space M]
    (charts : ∀ z : M, ∃ (f : (Fin 3 → ℝ) → M) (U : Set (Fin 3 → ℝ)),
      Continuous f ∧ IsOpenMap f ∧ IsOpen U ∧ z ∈ f '' U ∧ InjOn f U)
    {m : ℕ} (F : Fin m → ↥(stdSimplex ℝ (Fin 4)) → M)
    (hc : ∀ i, Continuous (F i)) (hs : ∀ z, ∃ i t, F i t = z)
    (s : Fin 4 → Equiv.Perm (Fin m))
    (h : ∀ i j t u, F i t = F j u ↔ t = u ∧
      EqvGen (fun k l => ∃ a, t.val a = 0 ∧ s a k = l) i j)
    (P : Fin m → Fin 3 → ℝ)
    (hP : ∀ i (a : Fin 3), ∃ n : ℤ, ∀ k, k ≠ a → P (s a.succ i) k - P i k = n) :
    ∃ d : Fin m → ℝ, ∀ i (a k : Fin 3), k ≠ a →
      P (s a.succ i) k - P i k = d (s a.succ i) - d i := by
  obtain ⟨T,ct,st,ht,he⟩ := polar
  let D := ↥(stdSimplex ℝ (Fin 3))
  let G (i) := F i ∘ T
  let z (i) := G i (0,stdSimplex.vertex 0)
  have h0 (i) (x : D) : G i (0,x) = z i :=
    congrArg (F i) ((he _ _).mpr ⟨rfl, Or.inl rfl⟩)
  let p (i) (x : ↥(stdSimplex ℝ (Fin 3))) := ∑ k, x.val k * P i k
  have cp (i) : Continuous (p i) :=
    continuous_finsetSum _ (fun k _ => ((continuous_apply k).comp continuous_subtype_val).mul
      continuous_const)
  have aux := polarFaces F s h T ht he
  obtain ⟨r,g,hr,hr',hg⟩ := simultaneousLift charts G (fun i => (hc i).comp ct)
    (by
      intro y
      obtain ⟨i,t,hf⟩ := hs y
      obtain ⟨x,rfl⟩ := st t
      exact ⟨i,x,hf⟩)
    (fun i j t u e => ((he _ _).mp ((h i j _ _).mp e).1).1) z h0 p cp (by
      intro i j r x y hr hr' e
      obtain ⟨_,he',heq⟩ := (aux i j (r,x) (r,y) hr').mp e
      have hxy : x = y := he'.resolve_left hr.ne'
      subst y
      apply phaseAgree (fun k => s k.succ) P hP x
      refine EqvGen.mono (r := fun k l => ∃ a : Fin 3, (r = 0 ∨ x.val a = 0) ∧
        s a.succ k = l) ?_ i j heq
      rintro k l ⟨a,ha,hl⟩
      exact ⟨a,ha.resolve_left hr.ne',hl⟩)
  choose d hd using fun i => offset (p i) _ (cp i) (hg i).1 (hg i).2
  refine ⟨d,fun i a k hk => ?_⟩
  let x : ↥(stdSimplex ℝ (Fin 3)) := stdSimplex.vertex k
  have ha : x.val a = 0 := by simp [x,Ne.symm hk]
  have hz : z i = z (s a.succ i) :=
    (aux i _ (0,stdSimplex.vertex 0) (0,stdSimplex.vertex 0) zero_lt_one).mpr
      ⟨rfl,Or.inl rfl,.rel _ _ ⟨a,Or.inl rfl,rfl⟩⟩
  have ee : G i (r,x) = G (s a.succ i) (r,x) :=
    (aux i _ (r,x) (r,x) hr').mpr ⟨rfl,Or.inr rfl,.rel _ _ ⟨a,Or.inr ha,rfl⟩⟩
  have ev (j) : p j x = P j k := by simp [p,x,stdSimplex.vertex,Pi.single_apply]
  have hd1 := hd i x
  have hd2 := hd (s a.succ i) x
  rw [hz,ee,ev] at hd1
  rw [ev] at hd2
  linarith

/-- Clear denominators of the finite list of jumps. After lifting, a rational
linear retraction from the reals to the rationals recovers rational offsets. -/
private lemma rationalPotentials {m : ℕ} (s : Fin 3 → Equiv.Perm (Fin m))
    (h : ∀ P : Fin m → Fin 3 → ℝ,
      (∀ i a, ∃ n : ℤ, ∀ k, k ≠ a → P (s a i) k - P i k = n) →
      ∃ e : Fin m → ℝ, ∀ i a k, k ≠ a → P (s a i) k - P i k = e (s a i) - e i)
    (P : Fin m → Fin 3 → ℚ)
    (hp : ∀ i a, ∃ c : ℚ, ∀ k, k ≠ a → P (s a i) k - P i k = c) :
    ∃ e : Fin m → ℚ, ∀ i a k, k ≠ a → P (s a i) k - P i k = e (s a i) - e i := by
  choose c hc using hp
  let d (t : Fin m × Fin 3) := (c t.1 t.2).den
  let N := ∏ t, d t
  have hn : N ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun t _ => (c t.1 t.2).den_ne_zero)
  obtain ⟨e,he⟩ := h (fun i k => (N : ℝ) * P i k) (by
    intro i a
    obtain ⟨u,hu⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ (i,a))
    change N = (c i a).den * u at hu
    refine ⟨(c i a).num * (u : ℤ),fun k hk => ?_⟩
    rw [← mul_sub,← Rat.cast_sub,hc i a k hk,hu]
    have hd : ((c i a).den : ℝ) * (c i a : ℝ) = (c i a).num := by
      exact_mod_cast (c i a).den_mul_eq_num
    push_cast
    rw [mul_right_comm,hd])
  obtain ⟨g,hg⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (by intro x y he; exact Rat.cast_injective he))
  have gq (x : ℚ) : g (x : ℝ) = x := DFunLike.congr_fun hg x
  refine ⟨fun i => g (e i / N),fun i a k hk => ?_⟩
  rw [← map_sub,← sub_div,← he i a k hk,← mul_sub,← Rat.cast_sub,
    mul_div_cancel_left₀ _ (show (N : ℝ) ≠ 0 by exact_mod_cast hn), gq]

private lemma dimensionBound {U V E C : Type} [Finite U] [Finite V] [Finite E] [Finite C]
    (G : (V → ℚ) →ₗ[ℚ] (E → ℚ)) (D : (E → ℚ) →ₗ[ℚ] (U → ℚ))
    (B : (U → ℚ) →ₗ[ℚ] (C → ℚ)) (J : (C → ℚ) →ₗ[ℚ] (V → ℚ))
    (hj : Injective J) (hb : Surjective B)
    (hjg : LinearMap.range J ≤ LinearMap.ker G) (hdg : LinearMap.ker D ≤ LinearMap.range G)
    (hbd : LinearMap.range D ≤ LinearMap.ker B) :
    Nat.card E + 2 * Nat.card C ≤ Nat.card V + Nat.card U := by
  classical
  let := Fintype.ofFinite U
  let := Fintype.ofFinite V
  let := Fintype.ofFinite E
  let := Fintype.ofFinite C
  have a := Submodule.finrank_mono hjg
  have b := Submodule.finrank_mono hdg
  have c := Submodule.finrank_mono hbd
  have g := G.finrank_range_add_finrank_ker
  have d := D.finrank_range_add_finrank_ker
  have l := B.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_of_inj hj] at a
  rw [LinearMap.range_eq_top.mpr hb,finrank_top] at l
  simp only [Nat.card_eq_fintype_card,Module.finrank_pi] at a g d l ⊢
  omega

private lemma halfCard {m : ℕ} (p : Equiv.Perm (Fin m)) (sign : Fin m → Bool)
    (h : ∀ i, p (p i) = i ∧ sign (p i) ≠ sign i) :
    2 * Nat.card {i // sign i = true} = m := by
  let e : {i // sign i = true} ≃ {i // ¬sign i = true} := {
    toFun := fun i => ⟨p i.val, (h i.val).2 ∘ (fun e => e.trans i.property.symm)⟩
    invFun := fun i => ⟨p i.val, by
      have := (h i.val).2
      have := i.property
      grind⟩
    left_inv := fun i => Subtype.ext (h i.val).1
    right_inv := fun i => Subtype.ext (h i.val).1 }
  have eq := Nat.card_congr (Equiv.sumCompl (fun i => sign i = true))
  rw [Nat.card_sum, ← Nat.card_congr e, Nat.card_fin] at eq
  omega

private lemma balance {U C : Type} [Fintype U] [Finite C]
    (π : U → C) (hs : Surjective π) (sign : U → Bool) :
    ∃ B : (U → ℚ) →ₗ[ℚ] (C → ℚ), Surjective B ∧
      ∀ f : U → ℚ, (∃ p : Equiv.Perm U, ∀ i,
        sign (p i) ≠ sign i ∧ π (p i) = π i ∧ f (p i) = f i) → B f = 0 := by
  classical
  let := Fintype.ofFinite C
  let b (i : U) (c : C) : ℚ := if π i = c then (if sign i then 1 else -1) else 0
  let B : (U → ℚ) →ₗ[ℚ] (C → ℚ) := {
    toFun := fun f c => ∑ i, b i c * f i
    map_add' := by intros; ext; simp [mul_add,Finset.sum_add_distrib]
    map_smul' := by intros; ext; simp [Finset.mul_sum,mul_left_comm] }
  refine ⟨B,?_,?_⟩
  · intro y
    have hb (c : C) : ∃ f, B f = Pi.single c (y c) := by
      obtain ⟨i,rfl⟩ := hs c
      refine ⟨Pi.single i (b i (π i) * y (π i)),?_⟩
      ext d
      change ∑ k, b k d * (Pi.single i _ : U → ℚ) k = _
      by_cases he : d = π i
      · subst d
        cases h : sign i <;> simp [Pi.single_apply,b,h]
      simp [Pi.single_apply,b,he, Ne.symm he]
    choose f hf using hb
    refine ⟨∑ c, f c,?_⟩
    rw [map_sum]
    ext c
    simp [Finset.sum_apply,hf,Pi.single_apply]
  · rintro f ⟨p,hp⟩
    ext c
    change ∑ i, b i c * f i = 0
    have h := Fintype.sum_equiv p (fun i => b i c * f i) (fun i => -(b i c * f i)) (by
      intro i
      obtain ⟨ne,hπ,hf⟩ := hp i
      unfold b
      rw [hπ,hf]
      split_ifs <;> first | (exfalso; exact ne (by grind)) | ring)
    rw [Finset.sum_neg_distrib] at h
    linarith

private lemma assembleGradient {m : ℕ} (s : Fin 3 → Equiv.Perm (Fin m))
    (h : ∀ P : Fin m → Fin 3 → ℝ,
      (∀ i a, ∃ n : ℤ, ∀ k, k ≠ a → P (s a i) k - P i k = n) →
      ∃ e : Fin m → ℝ, ∀ i a k, k ≠ a → P (s a i) k - P i k = e (s a i) - e i)
    (q : Fin m → Fin 3 → ℚ) (hq : ∀ i a, q (s a i) a = q i a)
    (hz : ∀ i, ∑ a, q i a = 0) :
    ∃ u : Fin m → Fin 3 → ℚ, (∀ i a k, k ≠ a → u (s a i) k = u i k) ∧
      ∀ i a, u i (a+2) - u i (a+1) = q i a := by
  let P (i : Fin m) := ![(0 : ℚ),q i 2,-q i 1]
  have hp (i) (a : Fin 3) : P i (a+2) - P i (a+1) = q i a := by
    have he := hz i
    rw [Fin.sum_univ_three] at he
    fin_cases a
    · change -q i 1 - q i 2 = q i 0
      linarith
    · change 0 - -q i 1 = q i 1
      ring
    · exact sub_zero (q i 2)
  obtain ⟨d,hd⟩ := rationalPotentials s h P (by
    intro i a
    refine ⟨P (s a i) (a+1) - P i (a+1),fun k hk => ?_⟩
    have e : ∀ j k : Fin 3, k ≠ j → k = j+1 ∨ k = j+2 := by decide
    rcases e a k hk with rfl | rfl
    · rfl
    linarith [hp (s a i) a, hp i a,hq i a])
  refine ⟨fun i k => P i k - d i,fun i a k hk => ?_,fun i a => ?_⟩
  · linarith [hd i a k hk]
  linarith [hp i a]

/-- The spaces are functions on components, vertices, edges and triangles.
J pulls back from components, G takes vertex differences, D sums the three
edge values around a triangle, and B forms the signed component totals.
Exactness at the edge space gives the Euler bound by rank and nullity. -/
lemma vertexBound {m : ℕ} (s : Fin 3 → Equiv.Perm (Fin m)) (sign : Fin m → Bool)
    (v : Fin m → Fin m)
    (hs : ∀ a i, s a (s a i) = i ∧ sign (s a i) ≠ sign i)
    (hv : ∀ i j, v i = v j ↔ EqvGen (fun k l => ∃ a, s a k = l) i j)
    (h : ∀ P : Fin m → Fin 3 → ℝ,
      (∀ i a, ∃ n : ℤ, ∀ k, k ≠ a → P (s a i) k - P i k = n) →
      ∃ e : Fin m → ℝ, ∀ i a k, k ≠ a → P (s a i) k - P i k = e (s a i) - e i) :
    m + 4 * Nat.card (range v) ≤ 2 * Nat.card
      (Σ k : Fin 3, Quotient (EqvGen.setoid (fun i j => ∃ a, a ≠ k ∧ s a i = j))) := by
  classical
  let R (k : Fin 3) := EqvGen.setoid (fun i j => ∃ a, a ≠ k ∧ s a i = j)
  let V := Σ k : Fin 3, Quotient (R k)
  let E := Fin 3 × {i // sign i = true}
  let C := ↥(range v)
  let π : Fin m → C := rangeFactorization v
  have hπ (i a) : π i = π (s a i) := Subtype.ext ((hv _ _).mpr (.rel _ _ ⟨a,rfl⟩))
  have lift (u : Fin m → Fin 3 → ℚ) (hu : ∀ i a k, k ≠ a → u (s a i) k = u i k) :
      ∃ f : V → ℚ, ∀ i k, f ⟨k,Quotient.mk (R k) i⟩ = u i k := by
    refine ⟨fun t => Quotient.lift (s := R t.1) (fun i => u i t.1) ?_ t.2,fun i k => rfl⟩
    intro i j hij
    change EqvGen (fun i j => ∃ a, a ≠ t.1 ∧ s a i = j) i j at hij
    induction hij with
    | rel i j e => obtain ⟨a,ha,rfl⟩ := e; exact (hu i a _ (Ne.symm ha)).symm
    | refl => rfl
    | symm _ _ _ e => exact e.symm
    | trans _ _ _ _ _ e e' => exact e.trans e'
  let w (i : Fin m) (a : Fin 3) : V := ⟨a,Quotient.mk _ i⟩
  let τ (t : V) := π t.2.out
  have hτ (i a) : τ (w i a) = π i := by
    change π (Quotient.mk (R a) i).out = π i
    have e := Quotient.exact (Quotient.out_eq (Quotient.mk (R a) i))
    exact Subtype.ext ((hv _ _).mpr
      (EqvGen.mono (r := fun k l => ∃ b, b ≠ a ∧ s b k = l)
        (by rintro k l ⟨b,-,hb⟩; exact ⟨b,hb⟩) _ _ e))
  let pos (i a) : {j // sign j = true} := if e : sign i = true then ⟨i,e⟩ else
    ⟨s a i,by have := (hs a i).2; grind⟩
  have hpos (i a) : pos (s a i) a = pos i a := by
    apply Subtype.ext
    have := hs a i
    unfold pos
    split_ifs <;> simp only <;> grind
  let J : (C → ℚ) →ₗ[ℚ] (V → ℚ) := {
    toFun := fun y t => y (τ t)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  let G : (V → ℚ) →ₗ[ℚ] (E → ℚ) := {
    toFun := fun y t => y (w t.2.val (t.1+2)) - y (w t.2.val (t.1+1))
    map_add' := by intros; ext; simp; ring
    map_smul' := by intros; ext; simp [mul_sub] }
  let D : (E → ℚ) →ₗ[ℚ] (Fin m → ℚ) := {
    toFun := fun q i => ∑ a, q (a,pos i a)
    map_add' := by intros; ext; simp [Finset.sum_add_distrib]
    map_smul' := by intros; ext; simp [Finset.mul_sum] }
  obtain ⟨B,hb,hB⟩ := balance π rangeFactorization_surjective sign
  have hj : Injective J := by
    intro x y hxy
    ext c
    obtain ⟨i,rfl⟩ := (show Surjective π from rangeFactorization_surjective) c
    have e : x (τ (w i 0)) = y (τ (w i 0)) := congrFun hxy (w i 0)
    rwa [hτ] at e
  have hjg : LinearMap.range J ≤ LinearMap.ker G := by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker]
    ext t
    simp [G,J,hτ]
  have hdg : LinearMap.ker D ≤ LinearMap.range G := by
    intro q hq
    obtain ⟨u,hu,hu'⟩ := assembleGradient s h (fun i a => q (a,pos i a))
      (by intro i a; rw [hpos]) (fun i => congrFun (LinearMap.mem_ker.mp hq) i)
    obtain ⟨f,hf⟩ := lift u hu
    refine ⟨f,?_⟩
    ext ⟨a,i⟩
    change f ⟨_,Quotient.mk _ _⟩ - f ⟨_,Quotient.mk _ _⟩ = q (a,i)
    rw [hf,hf,hu']
    simp [pos,i.property]
  have hbd : LinearMap.range D ≤ LinearMap.ker B := by
    rintro _ ⟨q,rfl⟩
    rw [LinearMap.mem_ker]
    have eq : D q = ∑ a : Fin 3, fun i => q (a,pos i a) := by ext; simp [D,Finset.sum_apply]
    rw [eq,map_sum]
    exact Finset.sum_eq_zero (fun a _ => hB _ ⟨s a, fun i =>
      ⟨(hs a i).2, (hπ i a).symm,by rw [hpos]⟩⟩)
  have hdim := dimensionBound G D B J hj hb hjg hdg hbd
  have hc := halfCard (s 0) sign (hs 0)
  change m + 4 * Nat.card C ≤ 2 * Nat.card V
  simp only [E, Nat.card_prod,Nat.card_fin] at hdim
  omega

private lemma faces (x r z : ℝ) (hr : 0 ≤ r) (hz : z ≤ 1)
    (e : z = r * max (1+x) (2*(1-x))) :
    1 - r ≥ r * x ∧ 1 - r + r * x ≥ r * (1-x) ∧
    (1-r = r*x ↔ z = 1 ∧ 1 ≤ 3*x) ∧
    (1-r+r*x = r*(1-x) ↔ z = 1 ∧ 3*x ≤ 1) := by
  have ep : r * (1+x) ≤ z := e ▸ mul_le_mul_of_nonneg_left (le_max_left _ _) hr
  have en : r * (2*(1-x)) ≤ z := e ▸ mul_le_mul_of_nonneg_left (le_max_right _ _) hr
  refine ⟨by linarith, by linarith, ⟨fun h => ⟨by linarith, ?_⟩, ?_⟩,
    ⟨fun h => ⟨by linarith, ?_⟩, ?_⟩⟩
  · have hpos : 0 < r := hr.lt_of_ne (by intro eq; rw [← eq] at h; linarith)
    have hh := (mul_le_mul_iff_right₀ hpos).mp
      (show r * (2*(1-x)) ≤ r * (1+x) by linarith)
    linarith
  · rintro ⟨hz1,h⟩
    rw [max_eq_left (by linarith : 2*(1-x) ≤ 1+x)] at e
    linarith
  · have hpos : 0 < r := hr.lt_of_ne (by intro eq; rw [← eq] at h; linarith)
    have hh := (mul_le_mul_iff_right₀ hpos).mp
      (show r * (1+x) ≤ r * (2*(1-x)) by linarith)
    linarith
  rintro ⟨hz1,h⟩
  rw [max_eq_right (by linarith : 1+x ≤ 2*(1-x))] at e
  linarith

/-- Cut also at equality of the two retained coordinates. Reparametrize each
ray so that its first contact with either cutting plane is at radius one. -/
lemma cone :
    ∃ C : I × ↥(stdSimplex ℝ (Fin 3)) → ↥(stdSimplex ℝ (Fin 4)),
    Continuous C ∧
    (∀ t, t ∈ range C ↔ t.val 1 ≤ t.val 0 ∧ t.val 2 + t.val 3 ≤ t.val 0 + t.val 1) ∧
    (∀ x y, C x = C y ↔ x.1 = y.1 ∧ (x.1 = 0 ∨ x.2 = y.2)) ∧
    ∀ x, (C x).val 0 ≠ 0 ∧
      (∀ k : Fin 3, (C x).val k.succ = 0 ↔ x.1 = 0 ∨ x.2.val k = 0) ∧
      ((C x).val 0 = (C x).val 1 ↔ x.1 = 1 ∧ 1 ≤ 3 * x.2.val 0) ∧
      ((C x).val 2 + (C x).val 3 = (C x).val 0 + (C x).val 1 ↔
        x.1 = 1 ∧ 3 * x.2.val 0 ≤ 1) := by
  obtain ⟨T,ct,st,ht,he⟩ := polar
  let N (x : ↥(stdSimplex ℝ (Fin 3))) := max (1+x.val 0) (2*(1-x.val 0))
  have hn (x) : 1 < N x := by
    unfold N
    linarith [le_max_left (1+x.val 0) (2*(1-x.val 0)),le_max_right (1+x.val 0) (2*(1-x.val 0))]
  have hn' (x) : 0 < N x := zero_lt_one.trans (hn x)
  have cn : Continuous N := by
    have c : Continuous (fun x : ↥(stdSimplex ℝ (Fin 3)) => x.val 0) :=
      (continuous_apply 0).comp continuous_subtype_val
    exact (continuous_const.add c).max (continuous_const.mul (continuous_const.sub c))
  let X := I × ↥(stdSimplex ℝ (Fin 3))
  have lt (p : X) : p.1.val / N p.2 < 1 :=
    (div_lt_one (hn' _)).mpr (p.1.property.2.trans_lt (hn _))
  let R : X → X := fun p => (⟨p.1.val / N p.2,
    div_nonneg p.1.property.1 (hn' _).le,(lt p).le⟩,p.2)
  have hr (x) : (R x).1.val * N x.2 = x.1.val := div_mul_cancel₀ _ (hn' _).ne'
  have hr0 (x) : (R x).1 = 0 ↔ x.1 = 0 := by
    change (⟨_,_⟩ : I) = 0 ↔ _
    rw [← Subtype.val_inj,← Subtype.val_inj (a := x.1)]
    change x.1.val / N x.2 = 0 ↔ x.1.val = 0
    simp [div_eq_zero_iff, (hn' _).ne']
  have sum (p : X) : (T p).val 2 + (T p).val 3 = p.1.val * (1 - p.2.val 0) := by
    have hs := p.2.property.2
    rw [Fin.sum_univ_three] at hs
    rw [show (2:Fin 4) = (1:Fin 3).succ from rfl,show (3:Fin 4) = (2:Fin 3).succ from rfl,
      (ht p).2,(ht p).2,← mul_add]
    congr 1
    linarith
  have cut (x : X) := faces (x.2.val 0) (R x).1.val x.1.val (R x).1.property.1
    x.1.property.2 (hr x).symm
  refine ⟨T ∘ R,ct.comp ?_,?_,?_,?_⟩
  · exact Continuous.prodMk (((continuous_subtype_val.comp continuous_fst).div
      (cn.comp continuous_snd) (fun x => (hn' x.2).ne')).subtype_mk _) continuous_snd
  · intro t
    constructor
    · rintro ⟨x,rfl⟩
      simp only [comp_apply,sum,(ht _).1,show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
        (ht _).2]
      exact ⟨(cut x).1, (cut x).2.1⟩
    obtain ⟨p,rfl⟩ := st t
    rw [sum,(ht _).1,show (1 : Fin 4) = (0 : Fin 3).succ from rfl,(ht _).2]
    rintro ⟨h,h'⟩
    have le : p.1.val * N p.2 ≤ 1 := by
      unfold N
      rw [mul_max_of_nonneg _ _ p.1.property.1, max_le_iff]
      constructor <;> linarith
    let x : X := (⟨_,mul_nonneg p.1.property.1 (hn' p.2).le,le⟩,p.2)
    exact ⟨x,congrArg T (Prod.ext (Subtype.ext (mul_div_cancel_right₀ _ (hn' _).ne')) rfl)⟩
  · intro x y
    rw [comp_apply,comp_apply,he,hr0]
    change (R x).1 = (R y).1 ∧ (x.1 = 0 ∨ x.2 = y.2) ↔ _
    constructor
    · rintro ⟨eq,h⟩
      refine ⟨?_,h⟩
      rcases h with h|h
      · exact h.trans ((hr0 y).mp (eq.symm.trans ((hr0 x).mpr h))).symm
      exact Subtype.ext (by rw [← hr x,← hr y,eq,h])
    rintro ⟨e,h⟩
    refine ⟨?_,h⟩
    rcases h with h|h
    · exact ((hr0 x).mpr h).trans ((hr0 y).mpr (e.symm.trans h)).symm
    rw [Prod.ext e h]
  intro x
  simp only [comp_apply,sum,(ht _).1,show (1:Fin 4) = (0:Fin 3).succ from rfl,(ht _).2]
  refine ⟨(sub_pos.mpr (lt x)).ne',?_,?_,?_⟩
  · intro k
    rw [mul_eq_zero,← hr0]
    exact or_congr (show (R x).1.val = 0 ↔ (R x).1 = 0 from Subtype.val_inj (b := (0:I))) Iff.rfl
  · rw [← Subtype.val_inj (a := x.1)]
    exact (cut x).2.2.1
  rw [eq_comm,← Subtype.val_inj (a := x.1)]
  exact (cut x).2.2.2

private lemma labels {m : ℕ} (R : Fin m → Fin m → Prop) :
    ∃ v : Fin m → Fin m, ∀ i j, v i = v j ↔ EqvGen R i j := by
  let p := Quotient.mk (EqvGen.setoid R)
  refine ⟨fun i => (p i).out,fun i j => ⟨fun e => ?_,fun h => ?_⟩⟩
  · have eq : p i = p j := by
      exact (p i).out_eq.symm.trans ((congrArg p e).trans (p j).out_eq)
    exact Quotient.exact eq
  exact congrArg Quotient.out (show p i = p j from Quotient.sound h)

private lemma frames (A B : Finset (Fin 4)) (ha : A.card = 2) (hb : B.card = 2)
    (hd : Disjoint A B) :
    ∃ e : Bool → Equiv.Perm (Fin 4),
      (∀ b, A = {e b 0,e b 1} ∧ B = {e b 2,e b 3}) ∧
      e true 0 = e false 1 ∧ e true 1 = e false 0 ∧
      e true 2 = e false 2 ∧ e true 3 = e false 3 := by
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp ha
  obtain ⟨c,d,hcd,rfl⟩ := Finset.card_eq_two.mp hb
  simp only [Finset.disjoint_insert_left,Finset.disjoint_singleton_left,Finset.mem_insert,
    Finset.mem_singleton,not_or] at hd
  let f := ![a,b,c,d]
  have hf : Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,rfl⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f] <;> grind
  let e := Equiv.ofBijective f hf
  refine ⟨fun b => if b then (Equiv.swap 0 1).trans e else e, ?_, rfl, rfl, rfl, rfl⟩
  rintro (_|_)
  · exact ⟨rfl,rfl⟩
  exact ⟨Finset.pair_comm _ _,rfl⟩

private lemma permute (e : Equiv.Perm (Fin 4)) :
    ∃ T : ↥(stdSimplex ℝ (Fin 4)) → ↥(stdSimplex ℝ (Fin 4)),
      Continuous T ∧ Bijective T ∧ ∀ x i, (T x).val (e i) = x.val i := by
  have h (f : Equiv.Perm (Fin 4)) (x : ↥(stdSimplex ℝ (Fin 4))) :
      x.val ∘ f ∈ stdSimplex ℝ (Fin 4) :=
    ⟨fun _ => x.property.1 _,(Equiv.sum_comp f x.val).trans x.property.2⟩
  refine ⟨fun x => ⟨_,h e.symm x⟩,?_,⟨?_,?_⟩,?_⟩
  · apply Continuous.subtype_mk
    refine continuous_pi fun i => ?_
    exact (continuous_apply (e.symm i)).comp continuous_subtype_val
  · intro x y he
    apply Subtype.ext
    ext i
    simpa using congrArg (fun t : ↥(stdSimplex ℝ (Fin 4)) => t.val (e i)) he
  · intro x
    refine ⟨⟨_,h e x⟩, Subtype.ext ?_⟩
    ext i
    simp
  intro x i
  simp

private lemma reindex {M : Type} {m : ℕ} (F : Fin m → ↥(stdSimplex ℝ (Fin 4)) → M)
    (s : Fin 4 → Equiv.Perm (Fin m))
    (h : ∀ i j t u, F i t = F j u ↔ t = u ∧
      EqvGen (fun k l => ∃ a, t.val a = 0 ∧ s a k = l) i j)
    (e : Equiv.Perm (Fin 4)) (T : ↥(stdSimplex ℝ (Fin 4)) → ↥(stdSimplex ℝ (Fin 4)))
    (hi : Injective T) (he : ∀ x i, (T x).val (e i) = x.val i) :
    ∀ i j t u, F i (T t) = F j (T u) ↔ t = u ∧
      EqvGen (fun k l => ∃ a, t.val a = 0 ∧ s (e a) k = l) i j := by
  intro i j t u
  have hh : (fun k l => ∃ a, (T t).val a = 0 ∧ s a k = l) =
      (fun k l => ∃ a, t.val a = 0 ∧ s (e a) k = l) := by
    ext k l
    rw [e.surjective.exists]
    simp only [he]
  rw [h,hi.eq_iff,hh]

/-- Two continuous parametrizations with identical fibres give a homeomorphism
by compactness. Test the marked subsets on the common parameter space. -/
lemma sameFibres {X Y M : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace M] [CompactSpace X] [T2Space Y] [T2Space M]
    (P : X → Y) (Q : X → M) (D : Set Y) (S B : Set M)
    (cp : Continuous P) (cq : Continuous Q) (sp : Surjective P) (sq : range Q = S)
    (eq : ∀ x y, P x = P y ↔ Q x = Q y) (bd : ∀ x, P x ∈ D ↔ Q x ∈ B)
    (bs : B ⊆ S) :
    ∃ e : Y ≃ₜ ↥S, (fun x => (e x).val) '' D = B := by
  obtain ⟨j,hj⟩ := sp.hasRightInverse
  let f : Y → ↥S := fun y => ⟨Q (j y),sq ▸ mem_range_self _⟩
  have he (x) : (f (P x)).val = Q x := (eq _ _).mp (hj _)
  have inj : Injective f := by
    intro y z h
    exact (hj y).symm.trans (((eq _ _).mpr (congrArg Subtype.val h)).trans (hj z))
  have sur : Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := show y.val ∈ range Q from sq.symm ▸ y.property
    exact ⟨P x,Subtype.ext ((he x).trans hx)⟩
  have cf : Continuous f := by
    rw [(cp.isClosedMap.isQuotientMap cp sp).continuous_iff]
    have ht : Continuous (fun x => (f (P x)).val) := (funext he).symm ▸ cq
    exact ht.subtype_mk _
  have := sp.compactSpace cp
  let e : Y ≃ₜ ↥S := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨inj,sur⟩) cf
  refine ⟨e,?_⟩
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨x,rfl⟩ := sp y
    change (f (P x)).val ∈ B
    rw [he]
    exact (bd x).mp hy
  intro hz
  obtain ⟨x,rfl⟩ := show z ∈ range Q from sq.symm ▸ bs hz
  exact ⟨P x,(bd x).mpr hz, he x⟩

lemma chambers {M : Type} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    {D : Type} [TopologicalSpace D] [CompactSpace D] [Nonempty D]
    {m : ℕ} (f : Fin m → D → M) (hc : ∀ i, Continuous (f i)) (hs : ∀ z, ∃ i t, f i t = z)
    (r : Fin m → Fin m → Prop)
    (hf : ∀ i j t u, f i t = f j u → EqvGen r i j) (i j : Fin m) : EqvGen r i j := by
  classical
  let U (p : Fin m → Prop) := ⋃ k, ⋃ (_ : p k), range (f k)
  have hu (p) : IsClosed (U p) :=
    isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ =>
      (isCompact_range (hc k)).isClosed
  let L := U (EqvGen r i)
  let R := U (fun k => ¬EqvGen r i k)
  have hcov : univ ⊆ L ∪ R := by
    intro z _
    obtain ⟨k, t, rfl⟩ := hs z
    by_cases h : EqvGen r i k
    · exact Or.inl (mem_iUnion₂.mpr ⟨k,h,t,rfl⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨k,h,t,rfl⟩)
  obtain ⟨t⟩ := ‹Nonempty D›
  by_contra hn
  have hl : (univ ∩ L).Nonempty := ⟨f i t, trivial, mem_iUnion₂.mpr ⟨i,.refl _,t,rfl⟩⟩
  have hr : (univ ∩ R).Nonempty := ⟨f j t, trivial, mem_iUnion₂.mpr ⟨j,hn,t,rfl⟩⟩
  obtain ⟨z,_,hz,hz'⟩ := isPreconnected_closed_iff.mp isPreconnected_univ L R
    (hu _) (hu _) hcov hl hr
  obtain ⟨k, hk, u, he⟩ := mem_iUnion₂.mp hz
  obtain ⟨l, hl', v, he'⟩ := mem_iUnion₂.mp hz'
  exact hl' (.trans _ _ _ hk (hf k l u v (he.trans he'.symm)))

private lemma attachmentGraph {m : ℕ} (Sg : Fin 4 → Equiv.Perm (Fin m))
    (e : Bool → Equiv.Perm (Fin 4)) (e1 : e true 1 = e false 0)
    (e2 : e true 2 = e false 2) (e3 : e true 3 = e false 3)
    (hc : ∀ i j, EqvGen (fun k l => ∃ a, Sg a k = l) i j) :
    let s := fun b (a : Fin 3) => Sg (e b a.succ)
    ∃ (v : Bool → Fin m → Fin m) (d : Fin m → Fin m),
      (∀ b a, a ≠ 0 → s b a = s false a) ∧
      (∀ b i j, v b i = v b j ↔ EqvGen (fun k l => ∃ a, s b a k = l) i j) ∧
      (∀ b i j, d i = d j ↔ EqvGen (fun k l => ∃ a, a ≠ 0 ∧ s b a k = l) i j) ∧
      ∀ i j, EqvGen (fun k l => ∃ b, v b k = v b l) i j := by
  intro s
  choose v hv using fun b => labels (fun k l => ∃ a, s b a k = l)
  obtain ⟨d,hd⟩ := labels (fun k l => ∃ a, a ≠ 0 ∧ s false a k = l)
  have ht (b a) (ha : a ≠ 0) : s b a = s false a := by
    cases b
    · rfl
    have eq : a = 1 ∨ a = 2 := by omega
    rcases eq with rfl|rfl
    · exact congrArg Sg e2
    exact congrArg Sg e3
  refine ⟨v,d,ht,hv,?_,fun i j => ?_⟩
  · intro b i j
    have hh : (fun k l => ∃ a, a ≠ 0 ∧ s b a k = l) = (fun k l => ∃ a, a ≠ 0 ∧ s false a k = l) := by
      ext k l
      exact exists_congr fun a => and_congr_right fun ha => by rw [ht b a ha]
    rw [hh]
    exact hd i j
  refine EqvGen.mono ?_ i j (hc i j)
  rintro k l ⟨a,rfl⟩
  obtain ⟨t,rfl⟩ := (e false).surjective a
  cases t using Fin.cases with
  | zero => exact ⟨true,(hv _ _ _).mpr (.rel _ _ ⟨0,congrArg (fun a => Sg a k) e1⟩)⟩
  | succ a => exact ⟨false,(hv _ _ _).mpr (.rel _ _ ⟨a,rfl⟩)⟩

/-- A chart for each of the two closed families of vertex regions. -/
lemma originalModel {M : Type} [TopologicalSpace M] {m : ℕ}
    (f : Fin m → ↥(stdSimplex ℝ (Fin 4)) → M)
    (cf : ∀ i, Continuous (f i)) (Sg : Fin 4 → Equiv.Perm (Fin m))
    (hf : ∀ i j t u, f i t = f j u ↔ t = u ∧
      EqvGen (fun k l => ∃ a, t.val a = 0 ∧ Sg a k = l) i j)
    (A B : Finset (Fin 4)) (e : Bool → Equiv.Perm (Fin 4))
    (hA : ∀ b, A = {e b 0,e b 1} ∧ B = {e b 2,e b 3})
    (e0 : e true 0 = e false 1) (e1 : e true 1 = e false 0)
    (e2 : e true 2 = e false 2) (e3 : e true 3 = e false 3)
    (T : Bool → ↥(stdSimplex ℝ (Fin 4)) → ↥(stdSimplex ℝ (Fin 4)))
    (ct : ∀ b, Continuous (T b)) (bt : ∀ b, Bijective (T b))
    (ht : ∀ b t a, (T b t).val (e b a) = t.val a) :
    let s := fun b (a : Fin 3) => Sg (e b a.succ)
    let S := {z : M | ∃ i t, f i t = z ∧ (∑ a ∈ B, t.val a) ≤ ∑ a ∈ A, t.val a}
    let D := {z : M | ∃ i t, f i t = z ∧ (∑ a ∈ B, t.val a) = ∑ a ∈ A, t.val a}
    ∃ Q : Bool → Fin m → I × ↥(stdSimplex ℝ (Fin 3)) → M,
      (∀ b i, Continuous (Q b i)) ∧ (∀ z, z ∈ S ↔ ∃ b i x, Q b i x = z) ∧
      (∀ b i j x y, Q b i x = Q b j y ↔ x.1 = y.1 ∧ (x.1 = 0 ∨ x.2 = y.2) ∧
        EqvGen (fun k l => ∃ a, (x.1 = 0 ∨ x.2.val a = 0) ∧ s b a k = l) i j) ∧
      (∀ i j x y, Q false i x = Q true j y ↔
        (x.1 = 1 ∧ 1 ≤ 3 * x.2.val 0) ∧ Q true i x = Q true j y) ∧
      ∀ b i x, Q b i x ∈ D ↔ x.1 = 1 ∧ 3 * x.2.val 0 ≤ 1 := by
  dsimp only
  obtain ⟨C,cc,rc,ec,fc⟩ := cone
  let Q (b i) := f i ∘ T b ∘ C
  have sums (b t) :
      (∑ a ∈ A, (T b t).val a) = t.val 0 + t.val 1 ∧
      (∑ a ∈ B, (T b t).val a) = t.val 2 + t.val 3 := by
    rw [(hA b).1,(hA b).2]
    simp [ht]
  have le (x) := (rc (C x)).mp (mem_range_self x)
  have eqt (x y) (eq : T false (C x) = T true (C y)) :
      (C x).val 0 = (C x).val 1 := by
    have h0 := congrArg (fun t => t.val (e false 0)) eq
    have h1 := congrArg (fun t => t.val (e false 1)) eq
    rw [ht,← e1,ht] at h0
    rw [ht,← e0,ht] at h1
    exact le_antisymm (by rw [h0,h1]; exact (le y).1) (le x).1
  have swap (i : Fin m) (x : I × ↥(stdSimplex ℝ (Fin 3))) (h : x.1 = 1 ∧ 1 ≤ 3 * x.2.val 0) : Q false i x = Q true i x := by
    apply congrArg (f i)
    apply Subtype.ext
    ext a
    obtain ⟨k,rfl⟩ := (e true).surjective a
    change (T false (C x)).val _ = (T true (C x)).val _
    rw [ht]
    have he := (fc x).2.2.1.mpr h
    fin_cases k <;> simp [e0,e1,e2,e3,ht,he]
  refine ⟨Q,fun b i => (cf i).comp ((ct b).comp cc),?_,?_,?_,?_⟩
  · intro z
    constructor
    · rintro ⟨i,t,rfl,hle⟩
      have aux : ∃ b, t.val (e b 1) ≤ t.val (e b 0) := by
        rcases le_total (t.val (e false 1)) (t.val (e false 0)) with h|h
        · exact ⟨false,h⟩
        exact ⟨true,by rw [e1,e0]; exact h⟩
      obtain ⟨b,hb⟩ := aux
      obtain ⟨u,rfl⟩ := (bt b).2 t
      rw [ht,ht] at hb
      rw [(sums b u).1,(sums b u).2] at hle
      obtain ⟨x,rfl⟩ := (rc u).mpr ⟨hb,hle⟩
      exact ⟨b,i,x,rfl⟩
    rintro ⟨b,i,x,rfl⟩
    refine ⟨i,T b (C x),rfl,?_⟩
    rw [(sums b _).1,(sums b _).2]
    exact (le x).2
  · intro b i j x y
    have hg := reindex f Sg hf (e b) (T b) (bt b).1 (ht b)
    have er : (fun k l => ∃ a, (C x).val a = 0 ∧ Sg (e b a) k = l) =
        (fun k l => ∃ a : Fin 3, (x.1 = 0 ∨ x.2.val a = 0) ∧ Sg (e b a.succ) k = l) := by
      ext k l
      constructor
      · rintro ⟨a,ha,hl⟩
        cases a using Fin.cases with
        | zero => exact ((fc x).1 ha).elim
        | succ a => exact ⟨a,((fc x).2.1 a).mp ha,hl⟩
      rintro ⟨a,ha,hl⟩
      exact ⟨a.succ,((fc x).2.1 a).mpr ha,hl⟩
    change f i (T b (C x)) = f j (T b (C y)) ↔ _
    rw [hg,er,ec,and_assoc]
  · intro i j x y
    constructor
    · intro h
      have h' := (fc x).2.2.1.mp (eqt x y ((hf i j _ _).mp h).1)
      exact ⟨h',(swap i x h').symm.trans h⟩
    exact fun h => (swap i x h.1).trans h.2
  intro b i x
  rw [← (fc x).2.2.2,← (sums b (C x)).1,← (sums b (C x)).2]
  constructor
  · rintro ⟨j,u,he,h⟩
    have hu : u = T b (C x) := ((hf j i _ _).mp he).1
    rwa [← hu]
  exact fun h => ⟨i,_,rfl,h⟩

private lemma identify {M : Type} [TopologicalSpace M] [T2Space M] {m : ℕ}
    (s : Bool → Fin 3 → Equiv.Perm (Fin m)) (S D : Set M) (hd : D ⊆ S)
    (g : ℕ) (P : Bool → Fin m → I × ↥(stdSimplex ℝ (Fin 3)) → ↥(handlebody g))
    (Q : Bool → Fin m → I × ↥(stdSimplex ℝ (Fin 3)) → M)
    (cp : ∀ b i, Continuous (P b i)) (sp : ∀ z, ∃ b i x, P b i x = z)
    (ep : ∀ b i j x y, P b i x = P b j y ↔ x.1 = y.1 ∧ (x.1 = 0 ∨ x.2 = y.2) ∧
        EqvGen (fun k l => ∃ a, (x.1 = 0 ∨ x.2.val a = 0) ∧ s b a k = l) i j)
    (xp : ∀ i j x y, P false i x = P true j y ↔
        (x.1 = 1 ∧ 1 ≤ 3 * x.2.val 0) ∧ P true i x = P true j y)
    (bp : ∀ b i x, P b i x ∈ handlebodyBoundary g ↔ x.1 = 1 ∧ 3 * x.2.val 0 ≤ 1)
    (cq : ∀ b i, Continuous (Q b i)) (sq : ∀ z, z ∈ S ↔ ∃ b i x, Q b i x = z)
    (eq : ∀ b i j x y, Q b i x = Q b j y ↔ x.1 = y.1 ∧ (x.1 = 0 ∨ x.2 = y.2) ∧
        EqvGen (fun k l => ∃ a, (x.1 = 0 ∨ x.2.val a = 0) ∧ s b a k = l) i j)
    (xq : ∀ i j x y, Q false i x = Q true j y ↔
        (x.1 = 1 ∧ 1 ≤ 3 * x.2.val 0) ∧ Q true i x = Q true j y)
    (bq : ∀ b i x, Q b i x ∈ D ↔ x.1 = 1 ∧ 3 * x.2.val 0 ≤ 1) :
    ∃ e : ↥(handlebody g) ≃ₜ ↥S, (fun x => (e x).val) '' handlebodyBoundary g = D := by
  let X := Bool × Fin m × I × ↥(stdSimplex ℝ (Fin 3))
  let p := fun x : X => P x.1 x.2.1 x.2.2
  let q := fun x : X => Q x.1 x.2.1 x.2.2
  refine sameFibres p q (handlebodyBoundary g) S D
    (continuous_prod_of_discrete_left.mpr (fun b => continuous_prod_of_discrete_left.mpr (cp b)))
    (continuous_prod_of_discrete_left.mpr (fun b => continuous_prod_of_discrete_left.mpr (cq b)))
    ?_ ?_ ?_ (fun x => (bp _ _ _).trans (bq _ _ _).symm) hd
  · intro z
    obtain ⟨b,i,x,h⟩ := sp z
    exact ⟨(b,i,x),h⟩
  · ext z
    rw [sq]
    constructor
    · rintro ⟨⟨b,i,x⟩,h⟩
      exact ⟨b,i,x,h⟩
    rintro ⟨b,i,x,h⟩
    exact ⟨(b,i,x),h⟩
  rintro ⟨b,i,x⟩ ⟨c,j,y⟩
  change P b i x = P c j y ↔ Q b i x = Q c j y
  cases b <;> cases c
  · rw [ep,eq]
  · rw [xp,xq,ep,eq]
  · rw [eq_comm,eq_comm (a := Q _ _ _),xp,xq,ep,eq]
  rw [ep,eq]

/-- Extend the two marked surface parametrizations over their cones.
The disk gluing has exactly the original chamber fibres, including at radius zero. -/
lemma standardModel (links : H1) (boxes : H2) {m : ℕ}
    (s : Bool → Fin 3 → Equiv.Perm (Fin m)) (sign : Fin m → Bool)
    (v : Bool → Fin m → Fin m) (d : Fin m → Fin m)
    (hs : ∀ b a i, s b a (s b a i) = i ∧ sign (s b a i) ≠ sign i)
    (ht : ∀ b a, a ≠ 0 → s b a = s false a)
    (hv : ∀ b i j, v b i = v b j ↔ EqvGen (fun k l => ∃ a, s b a k = l) i j)
    (hd : ∀ b i j, d i = d j ↔ EqvGen (fun k l => ∃ a, a ≠ 0 ∧ s b a k = l) i j)
    (he : ∀ b, m + 4 * Nat.card (range (v b)) ≤ 2 * Nat.card
      (Σ k : Fin 3, Quotient (EqvGen.setoid (fun i j => ∃ a, a ≠ k ∧ s b a i = j))))
    (hm : Nonempty (Fin m))
    (hc : ∀ i j, EqvGen (fun k l => ∃ b, v b k = v b l) i j) :
    ∃ (g : ℕ) (P : Bool → Fin m → I × ↥(stdSimplex ℝ (Fin 3)) → ↥(handlebody g)),
      (∀ b i, Continuous (P b i)) ∧ (∀ z, ∃ b i x, P b i x = z) ∧
      (∀ b i j x y, P b i x = P b j y ↔ x.1 = y.1 ∧ (x.1 = 0 ∨ x.2 = y.2) ∧
        EqvGen (fun k l => ∃ a, (x.1 = 0 ∨ x.2.val a = 0) ∧ s b a k = l) i j) ∧
      (∀ i j x y, P false i x = P true j y ↔
        (x.1 = 1 ∧ 1 ≤ 3 * x.2.val 0) ∧ P true i x = P true j y) ∧
      ∀ b i x, P b i x ∈ handlebodyBoundary g ↔ x.1 = 1 ∧ 3 * x.2.val 0 ≤ 1 := by
  have inc (i j) (h : d i = d j) (b) : v b i = v b j := by
    rw [hv]
    refine EqvGen.mono ?_ _ _ ((hd b i j).mp h)
    rintro k l ⟨a,-,e⟩
    exact ⟨a,e⟩
  obtain ⟨L,cL,nL,sL,eL,mL,dL⟩ := links m s sign v d hs ht hv hd he
  obtain ⟨g,F,cF,sF,eF,xF,bF⟩ := boxes m v d hm inc hc
  let X := I × ↥(stdSimplex ℝ (Fin 3))
  let Z := ↥{z : Fin 3 → ℝ | ‖z‖ ≤ 1}
  have nr (b i) (x : X) : ‖x.1.val • L b i x.2‖ = x.1.val := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg x.1.property.1,nL,mul_one]
  let T (b i) (x : X) : Z := ⟨x.1.val • L b i x.2,(nr b i x).le.trans x.1.property.2⟩
  let P (b i) := F b i ∘ T b i
  have ep (b i) (x : X) (hx : x.1 = 1) : (T b i x).val = L b i x.2 := by
    change x.1.val • _ = _
    rw [hx]
    exact one_smul _ _
  have hcross (i) (x : X) (hx : x.1 = 1 ∧ 1 ≤ 3 * x.2.val 0) :
      P false i x = P true i x := by
    apply (xF i i _ _).mpr
    obtain ⟨h0,h1⟩ := (dL false i i x.2 rfl).1.mpr ⟨rfl,hx.2⟩
    refine ⟨Subtype.ext ?_,?_,i,rfl,rfl,?_⟩ <;> rw [ep _ _ _ hx.1]
    · rw [ep _ _ _ hx.1, mL _ _ hx.2]
    · exact h0
    exact h1
  refine ⟨g,P,fun b i => (cF b i).comp ?_,?_,?_,?_,?_⟩
  · exact Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).smul
      ((cL b i).comp continuous_snd)) _
  · intro z
    obtain ⟨b,i,w,rfl⟩ := sF z
    by_cases hn : w.val = 0
    · refine ⟨b,i,(0,stdSimplex.vertex 0), (eF b _ _ _ _).mpr ⟨rfl,Subtype.ext ?_⟩⟩
      change (0:ℝ) • _ = w.val
      rw [zero_smul,hn]
    have hn' := norm_ne_zero_iff.mpr hn
    have hu : ‖‖w.val‖⁻¹ • w.val‖ = 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ hn']
    obtain ⟨j,t,hv',hl⟩ := sL b i _ hu
    refine ⟨b,j,(⟨_,norm_nonneg w.val,w.property⟩,t),
      (eF b _ _ _ _).mpr ⟨hv'.symm, Subtype.ext ?_⟩⟩
    change ‖w.val‖ • L b j t = w.val
    rw [hl,smul_inv_smul₀ hn']
  · intro b i j x y
    change F b i (T b i x) = F b j (T b j y) ↔ _
    rw [eF,← Subtype.val_inj]
    change v b i = v b j ∧ x.1.val • L b i x.2 = y.1.val • L b j y.2 ↔ _
    have imp : x.1.val • L b i x.2 = y.1.val • L b j y.2 → x.1 = y.1 := fun h =>
      Subtype.ext ((nr _ _ _).symm.trans ((congrArg norm h).trans (nr _ _ _)))
    by_cases h : x.1 = y.1
    · rw [← h]
      by_cases h0 : x.1 = 0
      · simp [h0,hv]
      have nz : x.1.val ≠ 0 := fun h' => h0 (Subtype.ext h')
      simp only [h0,false_or,smul_right_inj nz,eL,true_and]
    exact iff_of_false (fun h' => h (imp h'.2)) (fun h' => h h'.1)
  · intro i j x y
    constructor
    · intro e
      obtain ⟨-,h0,k,hv',-,hk⟩ := (xF _ _ _ _).mp e
      have hle := norm_le_pi_norm (T false i x).val 0
      rw [h0,norm_one, show ‖(T false i x).val‖ = _ from nr false i x] at hle
      have hx : x.1 = 1 := Subtype.ext (le_antisymm x.1.property.2 hle)
      rw [ep _ _ _ hx] at h0 hk
      have hm' := ((dL false i k x.2 hv').1.mp ⟨h0,hk⟩).2
      exact ⟨⟨hx,hm'⟩,(hcross i x ⟨hx,hm'⟩).symm.trans e⟩
    exact fun h => (hcross _ _ h.1).trans h.2
  intro b i x
  change F b i (T b i x) ∈ _ ↔ _
  rw [bF,show ‖(T b i x).val‖ = _ from nr b i x]
  constructor
  · rintro ⟨h,hn⟩
    have hx : x.1 = 1 := Subtype.ext h
    refine ⟨hx,le_of_not_gt fun ht' => hn ?_⟩
    obtain ⟨h0,hk⟩ := (dL b i i x.2 rfl).2.mpr ⟨rfl,ht'⟩
    rw [ep _ _ _ hx]
    exact ⟨h0,i,rfl,hk⟩
  rintro ⟨hx,le⟩
  refine ⟨congrArg Subtype.val hx,?_⟩
  rw [ep _ _ _ hx]
  rintro ⟨h0,k,hk,h'⟩
  exact le.not_gt ((dL b i k x.2 hk).2.mp ⟨h0,h'⟩).2

theorem main : H1 → H2 → OMA.R_opg_rank_vs_genus_R1_H1_R1.H2 := by
  intro links boxes M top haus conn charts m f hf A B ha hb disj
  obtain ⟨cf,sf,Sg,sign,hsg,hf⟩ := hf
  obtain ⟨e,hA,e0,e1,e2,e3⟩ := frames A B ha hb disj
  choose T ct bt ht using fun b => permute (e b)
  have ec : ∀ z : M, ∃ (u : (Fin 3 → ℝ) → M) (U : Set (Fin 3 → ℝ)),
      Continuous u ∧ IsOpenMap u ∧ IsOpen U ∧ z ∈ u '' U ∧ InjOn u U := by
    intro z
    obtain ⟨u,U,cu,ou,oU,⟨x,hx,ex⟩,iu⟩ := charts z
    obtain ⟨w⟩ := OMA.R_opg_rank_vs_genus_R1.homeo_nonempty
    refine ⟨u ∘ w.symm,w.symm ⁻¹' U, cu.comp w.symm.continuous,
      ou.comp w.symm.isOpenMap, oU.preimage w.symm.continuous, ⟨w x,?_,?_⟩,?_⟩
    · simpa using hx
    · simpa using ex
    exact fun a ha b hb e => w.symm.injective (iu ha hb e)
  let F : Fin m → ↥(stdSimplex ℝ (Fin 4)) → M := f
  have hm : Nonempty (Fin m) := by
    obtain ⟨z⟩ := (inferInstance : Nonempty M)
    obtain ⟨i,-⟩ := sf z
    exact ⟨i⟩
  have hcompact : CompactSpace ↥(stdSimplex ℝ (Fin 4)) :=
    isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ (Fin 4))
  have allc := @chambers M top haus conn ↥(stdSimplex ℝ (Fin 4)) _
    hcompact ⟨stdSimplex.vertex 0⟩ m F cf sf (fun k l => ∃ a, Sg a k = l) (by
    intro i j t u hij
    refine EqvGen.mono ?_ i j ((hf i j t u).mp hij).2
    rintro k l ⟨a,-,e⟩
    exact ⟨a,e⟩)
  obtain ⟨v,d,htwin,hv,hd,hc⟩ := attachmentGraph Sg e e1 e2 e3 allc
  let s := fun b (a : Fin 3) => Sg (e b a.succ)
  have hs (b a i) : s b a (s b a i) = i ∧ sign (s b a i) ≠ sign i := hsg _ _
  have euler (b) : m + 4 * Nat.card (range (v b)) ≤ 2 * Nat.card
      (Σ k : Fin 3, Quotient (EqvGen.setoid (fun i j => ∃ a, a ≠ k ∧ s b a i = j))) := by
    apply vertexBound (s b) sign (v b) (hs b) (hv b)
    refine linkExact ec (fun i => F i ∘ T b) (fun i => (cf i).comp (ct b)) ?_
      (fun a => Sg (e b a)) (reindex F Sg hf (e b) (T b) (bt b).1 (ht b))
    intro z
    obtain ⟨i,t,h⟩ := sf z
    obtain ⟨x,hx⟩ := (bt b).2 t
    exact ⟨i,x,(congrArg (F i) hx).trans h⟩
  obtain ⟨g,P,cp,sp,ep,xp,bp⟩ := standardModel links boxes s sign v d hs htwin hv hd euler hm hc
  obtain ⟨Q,cq,sq,eq,xq,bq⟩ := originalModel F cf Sg hf A B e hA e0 e1 e2 e3 T ct bt ht
  refine ⟨g,identify s _ _ ?_ g P Q cp sp ep xp bp cq sq eq xq bq⟩
  rintro z ⟨i,t,h,he⟩
  exact ⟨i,t,h,he.le⟩

end OMA.R_opg_rank_vs_genus_R1_H1_R1_H2_R1
