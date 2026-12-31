import OMAStatements.S_meridional_rank_conjecture_knots

-- Reduction meridional-rank-conjecture-knots.R1 of Meridional rank equals bridge number for every knot
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_meridional_rank_conjecture_knots_R1

open OMA.S_meridional_rank_conjecture_knots

/- Reduction to positive plat words.

H1 is the geometric input. Present a minimum position as a plat on 2b strands and
read its group from the top caps by van Kampen. Index crossings from zero.
The top labels occur in inverse pairs. The Hurwitz action transports them down
the braid, and each bottom cap kills the product of its two incoming labels.
Use a shortest positive representative. The function d can take the value b
on valid presentations of this knot and zero elsewhere. Its laws express the
width bound, right stabilization, Artin relations and the Hilden generators
at either end. Full twists at an end allow a positive word.

H2 asks only for the geometric recognition results at one and two generators.
For the two-meridian theorem see Boileau and Zimmermann and the discussion
of orbifold geometrization in arXiv:2611.15673, section 1.

H3 is the remaining word problem. A putative compression supplies conjugators
c, recovery words u and lists L of signed conjugates of the bottom relations.
The test at the end is equality in a free group. It asks that at least one
recovery fail for each choice of finite certificates in the residual case.
A possible strategy is to use cancellations to expose a cap after pair slides.
The proof below already excludes exposed twists, uniform crossing blocks and
words detected by a sufficiently large family of representations.
-/

def H1 : Prop :=
  let stable := fun d : ℕ → List ℕ → ℕ =>
    (∀ n u, d n u ≤ n) ∧
    (∀ n u, 0 < n → (∀ i ∈ u, i+1 < 2*n) → d (n+1) (u ++ [2*n-1]) = d n u) ∧
    (∀ n u v i j, i+1 < j → d n (u ++ [i,j] ++ v) = d n (u ++ [j,i] ++ v)) ∧
    (∀ n u v i, d n (u ++ [i,i+1,i] ++ v) = d n (u ++ [i+1,i,i+1] ++ v)) ∧
    (∀ n u v, (v = [0] ∧ 0 < n ∨ v = [1,0,0,1] ∧ 2 ≤ n ∨
       ∃ i, i+2 ≤ n ∧ v = [2*i+1,2*i,2*i+2,2*i+1]) →
       d n (u ++ v) = d n u ∧ d n (v ++ u) = d n u)
  let rel := fun (b : ℕ) (w : List ℕ) =>
    let f := fun i : ℕ => if h : i/2 < b then
      let x := FreeGroup.of (⟨i/2,h⟩ : Fin b)
      if i%2 = 0 then x else x⁻¹
      else 1
    let a := w.foldl (fun t i j => if j = i then t i * t (i+1) * (t i)⁻¹
      else if j = i+1 then t i else t j) f
    fun i : Fin b => a (2*i.val) * a (2*i.val+1)
  ∀ (K P : Polygon), AmbientIsotopic K.carrier P.carrier →
    P.NoHorizontalEdge → P.maxima = K.bridgeNumber →
    let b := P.maxima
    ∃ (x : K.Complement) (d : ℕ → List ℕ → ℕ) (w : List ℕ)
      (g : Fin b → FundamentalGroup K.Complement x),
      stable d ∧ d b w = b ∧ (∀ v, d b v = b → w.length ≤ v.length) ∧
      (∀ i ∈ w, i+1 < 2*b) ∧ (∀ i, K.IsMeridian (g i)) ∧
      Function.Surjective (FreeGroup.lift g) ∧
      (FreeGroup.lift g).ker = Subgroup.normalClosure (Set.range (rel b w)) ∧
      ∀ y, K.IsMeridian y → ∀ i, IsConj (g i) y ∨ IsConj (g i) y⁻¹

def H2 : Prop :=
  ∀ (K : Polygon) (x : K.Complement) (m : ℕ), 0 < m → m ≤ 2 →
    ∀ g : Fin m → FundamentalGroup K.Complement x, (∀ i, K.IsMeridian (g i)) →
    Subgroup.closure (Set.range g) = ⊤ →
    ∃ P : Polygon, AmbientIsotopic K.carrier P.carrier ∧ P.NoHorizontalEdge ∧ P.maxima ≤ m

def H3 : Prop :=
  let stable := fun d : ℕ → List ℕ → ℕ =>
    (∀ n u, d n u ≤ n) ∧
    (∀ n u, 0 < n → (∀ i ∈ u, i+1 < 2*n) → d (n+1) (u ++ [2*n-1]) = d n u) ∧
    (∀ n u v i j, i+1 < j → d n (u ++ [i,j] ++ v) = d n (u ++ [j,i] ++ v)) ∧
    (∀ n u v i, d n (u ++ [i,i+1,i] ++ v) = d n (u ++ [i+1,i,i+1] ++ v)) ∧
    (∀ n u v, (v = [0] ∧ 0 < n ∨ v = [1,0,0,1] ∧ 2 ≤ n ∨
       ∃ i, i+2 ≤ n ∧ v = [2*i+1,2*i,2*i+2,2*i+1]) →
       d n (u ++ v) = d n u ∧ d n (v ++ u) = d n u)
  let rel := fun (b : ℕ) (w : List ℕ) =>
    let f := fun i : ℕ => if h : i/2 < b then
      let x := FreeGroup.of (⟨i/2,h⟩ : Fin b)
      if i%2 = 0 then x else x⁻¹
      else 1
    let a := w.foldl (fun t i j => if j = i then t i * t (i+1) * (t i)⁻¹
      else if j = i+1 then t i else t j) f
    fun i : Fin b => a (2*i.val) * a (2*i.val+1)
  ∀ (b : ℕ) (w : List ℕ) (d : ℕ → List ℕ → ℕ), 4 ≤ b → (∀ i ∈ w, i+1 < 2*b) →
    stable d → d b w = b → (∀ v, d b v = b → w.length ≤ v.length) →
    (∀ u i v, w = u ++ [2*i] ++ v → ∀ s ∈ [u,v], ∃ j ∈ s, j+1=2*i ∨ 2*i+1=j) →
    let r := rel b w
    ∀ z : Fin b,
    (∀ (A : Type) [Group A] (q n : ℕ) (f : Fin n → FreeGroup (Fin b) →* A),
      Function.Injective f → (∀ i j, f i (r j) = 1) →
      (∀ g, Nat.card (Set.range fun i => f i (g * FreeGroup.of z * g⁻¹)) ≤ q) →
      n ≤ q^(b-1)) →
    (∀ p : ℕ, 2 ≤ p → ∀ L : List ℕ, (∀ i ∈ L, i+1 < 2*b) → w ≠ L.flatMap (List.replicate p)) →
    ∀ c : Fin (b-1) → FreeGroup (Fin b), (∃ j, c j = 1) →
    let t := fun i => c i * FreeGroup.of z * (c i)⁻¹
    ∀ (u : Fin b → FreeGroup (Fin (b-1))) (L : Fin b → List (FreeGroup (Fin b) × Fin b × Bool)),
      ∃ i, FreeGroup.of i * (FreeGroup.lift t (u i))⁻¹ ≠
        ((L i).map fun p => p.1 * (if p.2.2 then r p.2.1 else (r p.2.1)⁻¹) * p.1⁻¹).prod

-- A shear avoids the finitely many slopes that conflate distinct coordinate pairs.
lemma separateHeight {α : Type} [Finite α] (z x : α → ℝ) :
    ∃ t : ℝ, ∀ i j, z i + t * x i = z j + t * x j → z i = z j ∧ x i = x j := by
  let f : α × α → ℝ := fun p => (z p.1 - z p.2) / (x p.2 - x p.1)
  obtain ⟨t, ht⟩ := (Set.finite_range f).exists_notMem
  refine ⟨t, fun i j e => ?_⟩
  by_cases h : x i = x j
  · rw [h] at e
    exact ⟨add_right_cancel e, h⟩
  exfalso
  apply ht
  refine ⟨(i,j), ?_⟩
  change (z i - z j) / (x j - x i) = t
  exact (div_eq_iff (sub_ne_zero.mpr (Ne.symm h))).2 (by linarith)

-- Two successive height corrections separate all adjacent vertices. The inverse shear works at every time.
lemma hasPosition (K : Polygon) :
    ∃ P : Polygon, AmbientIsotopic K.carrier P.carrier ∧ P.NoHorizontalEdge := by
  let tilt (a b : ℝ) (x : Space) : Space :=
    x + (a * x 0 + b * x 1) • EuclideanSpace.single 2 (1:ℝ)

  have tiltUndo (a b : ℝ) (x : Space) : tilt (-a) (-b) (tilt a b x) = x := by
    ext i
    fin_cases i <;> simp [tilt]
    ring

  have tiltLine (a b : ℝ) (x y : Space) (s : ℝ) :
      AffineMap.lineMap (tilt a b x) (tilt a b y) s = tilt a b (AffineMap.lineMap x y s) := by
    ext i
    by_cases h : i = 2 <;> simp [AffineMap.lineMap_apply_module, tilt, h]
    ring

  have tiltAmbient (a b : ℝ) (A : Set Space) :
      AmbientIsotopic A (tilt a b '' A) := by
    let H : (unitInterval × Space) ≃ₜ (unitInterval × Space) :=
      { toFun := fun p => (p.1, tilt (p.1.val * a) (p.1.val * b) p.2)
        invFun := fun p => (p.1, tilt (-(p.1.val * a)) (-(p.1.val * b)) p.2)
        left_inv := by rintro ⟨t,x⟩; exact Prod.ext rfl (tiltUndo _ _ _)
        right_inv := by
          rintro ⟨t,x⟩
          refine Prod.ext rfl ?_
          simpa using tiltUndo (-(t.val * a)) (-(t.val * b)) x
        continuous_toFun := by unfold tilt; fun_prop
        continuous_invFun := by unfold tilt; fun_prop }
    refine ⟨H, fun p => rfl, fun x => ?_, ?_⟩
    · change ((0:unitInterval), tilt ((0:unitInterval).val * a) ((0:unitInterval).val * b) x) = _
      simp [tilt]
    · change (fun x => tilt ((1:unitInterval).val * a) ((1:unitInterval).val * b) x) '' A = _
      simp

  obtain ⟨a, ha⟩ := separateHeight (fun i => K.vertex i 2) (fun i => K.vertex i 0)
  obtain ⟨b, hb⟩ := separateHeight (fun i => K.vertex i 2 + a * K.vertex i 0)
    (fun i => K.vertex i 1)
  let P : Polygon := {
    n := K.n
    pos := K.pos
    vertex := fun i => tilt a b (K.vertex i)
    embedded := by
      intro p q h
      apply K.embedded
      apply (show Function.LeftInverse (tilt (-a) (-b)) (tilt a b) from tiltUndo a b).injective
      simpa only [tiltLine] using h }
  refine ⟨P, ?_, ?_⟩
  · have e : P.carrier = tilt a b '' K.carrier := by
      ext x
      constructor
      · rintro ⟨i, s, hs, hs', rfl⟩
        exact ⟨K.point i s, ⟨i, s, hs, hs', rfl⟩, (tiltLine a b _ _ s).symm⟩
      · rintro ⟨y, ⟨i, s, hs, hs', rfl⟩, rfl⟩
        exact ⟨i, s, hs, hs', (tiltLine a b _ _ s).symm⟩
    rw [e]
    exact tiltAmbient a b _
  · intro i he
    let j := finRotate K.n i
    change tilt a b (K.vertex i) 2 = tilt a b (K.vertex j) 2 at he
    simp [tilt, ← add_assoc] at he
    obtain ⟨e, y⟩ := hb i j he
    obtain ⟨z, x⟩ := ha i j e
    have eq : K.vertex i = K.vertex j := by
      ext k
      fin_cases k
      · exact x
      · exact y
      · exact z
    let p : Set.Ico (0:ℝ) 1 := ⟨0, le_rfl, zero_lt_one⟩
    let q : Set.Ico (0:ℝ) 1 := ⟨1/2, by norm_num, by norm_num⟩
    have bad : (i, p) = (i, q) := K.embedded (by
      change AffineMap.lineMap (K.vertex i) (K.vertex j) _ =
        AffineMap.lineMap (K.vertex i) (K.vertex j) _
      simp [eq])
    have := congrArg (fun z => z.2.val) bad
    norm_num [p,q] at this

-- A line transverse to every indicated plane has at most one bad parameter per plane.
lemma avoidPlanes {ι : Type} [Finite ι] (a u v : ι → Space) :
    ∃ z : Space, ∀ i, z - a i ∉ Submodule.span ℝ ({u i, v i} : Set Space) := by
  classical
  let L := fun i => Submodule.span ℝ ({u i, v i} : Set Space)
  have hp : ∀ i, L i ≠ ⊤ := by
    intro i hi
    have h := finrank_span_le_card (R := ℝ) ({u i, v i} : Set Space)
    change Module.finrank ℝ (L i) ≤ _ at h
    rw [hi] at h
    have hc : ({u i, v i} : Finset Space).card ≤ 2 := (Finset.card_insert_le _ _).trans
      (by simp)
    simp [Space] at h
    omega
  obtain ⟨d, hd⟩ := Submodule.exists_forall_notMem_of_forall_ne_top L hp
  let bad := fun i => {t : ℝ | t • d - a i ∈ L i}
  have hfin (i : ι) : (bad i).Finite := by
    apply Set.Subsingleton.finite
    intro s hs t ht
    by_contra e
    apply hd i
    have h := (L i).sub_mem hs ht
    rw [sub_sub_sub_cancel_right, ← sub_smul] at h
    simpa [sub_ne_zero.mpr e] using (L i).smul_mem (s-t)⁻¹ h
  obtain ⟨t, ht⟩ := (Set.finite_iUnion hfin).exists_notMem
  exact ⟨t • d, fun i h => ht (Set.mem_iUnion.mpr ⟨i,h⟩)⟩

lemma clearSegment {K : Polygon} (x : K.Complement) (z : Space)
    (hz : ∀ i, z - x.val ∉ Submodule.span ℝ
      ({K.vertex i - x.val, K.vertex (finRotate K.n i) - x.val} : Set Space)) :
    JoinedIn K.carrierᶜ x.val z := by
  apply JoinedIn.of_segment_subset
  rw [segment_eq_image_lineMap]
  rintro y ⟨t, ht, rfl⟩ ⟨i,s,hs,hs',e⟩
  by_cases h : t = 0
  · exact x.property ⟨i,s,hs,hs', by simpa [h] using e⟩
  let L := Submodule.span ℝ ({K.vertex i - x.val, K.vertex (finRotate K.n i) - x.val} :
    Set Space)
  have h₁ : K.vertex i - x.val ∈ L := Submodule.subset_span (by simp)
  have h₂ : K.vertex (finRotate K.n i) - x.val ∈ L := Submodule.subset_span (by simp)
  have he : t • (z - x.val) = (1-s) • (K.vertex i - x.val) +
      s • (K.vertex (finRotate K.n i) - x.val) := by
    unfold Polygon.point at e
    simp only [AffineMap.lineMap_apply_module] at e
    calc
      _ = (1-t) • x.val + t • z - x.val := by module
      _ = _ := by rw [e]; module
  apply hz i
  have hh : t • (z - x.val) ∈ L := he.symm ▸
    (L.add_mem (L.smul_mem _ h₁) (L.smul_mem _ h₂))
  exact (L.smul_mem_iff h).mp hh

-- Choose one intermediate point avoiding the planes through each endpoint and each edge.
lemma complementJoined {K : Polygon} (x y : K.Complement) : Nonempty (Path x y) := by
  let a := fun i : Bool × Fin K.n => if i.1 then x.val else y.val
  obtain ⟨z,h⟩ := avoidPlanes a (fun i => K.vertex i.2 - a i)
    (fun i => K.vertex (finRotate K.n i.2) - a i)
  have hx := clearSegment x z (fun i => h (true,i))
  have hy := clearSegment y z (fun i => h (false,i))
  exact (hx.trans hy.symm).joined_subtype

lemma maxPos (P : Polygon) (h : P.NoHorizontalEdge) : 0 < P.maxima := by
  let : NeZero P.n := ⟨P.pos.ne'⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => P.vertex i 2)
    Finset.univ_nonempty
  have hp : P.vertex i 2 ≠ P.vertex ((finRotate P.n).symm i) 2 := by
    simpa using (h ((finRotate P.n).symm i)).symm
  unfold Polygon.maxima
  refine @Nat.card_pos _ ?_ inferInstance
  exact ⟨⟨i, (hi _ (Finset.mem_univ _)).lt_of_ne hp.symm,
    (hi _ (Finset.mem_univ _)).lt_of_ne (h i).symm⟩⟩

-- The minimum is attained, so the default value for the infimum of an empty set never intervenes.
lemma realizeBridge (K : Polygon) :
    ∃ P : Polygon, AmbientIsotopic K.carrier P.carrier ∧ P.NoHorizontalEdge ∧
      P.maxima = K.bridgeNumber ∧ 0 < P.maxima := by
  obtain ⟨P, hp, h⟩ := hasPosition K
  have ne : {b | ∃ Q : Polygon, AmbientIsotopic K.carrier Q.carrier ∧
      Q.NoHorizontalEdge ∧ Q.maxima = b}.Nonempty := ⟨P.maxima, P, hp, h, rfl⟩
  obtain ⟨Q, hq, hn, he⟩ := Nat.sInf_mem ne
  exact ⟨Q, hq, hn, he, maxPos Q hn⟩

lemma wordsOfGeneration {G : Type} [Group G] {α : Type} (g : α → G)
    (h : Subgroup.closure (Set.range g) = ⊤) : Function.Surjective (FreeGroup.lift g) :=
  MonoidHom.range_eq_top.mp (FreeGroup.range_lift_eq_closure.trans h)

lemma meridianMove {K : Polygon} {x y : K.Complement} (p : Path x y)
    {g : FundamentalGroup K.Complement x} (hg : K.IsMeridian g) :
    K.IsMeridian ((FundamentalGroup.fundamentalGroupMulEquivOfPath p) g) := by
  obtain ⟨a, q, c, hc, rfl⟩ := hg
  refine ⟨a, p.symm.trans q, c, hc, ?_⟩
  let Q {u v : K.Complement} (r : Path u v) := Path.Homotopic.Quotient.mk r
  change FundamentalGroup.fromPath ((Q p).symm.trans
    ((Q ((q.trans c).trans q.symm)).trans (Q p))) = _
  rw [Path.trans_symm (p.symm) q, Path.symm_symm]
  simp only [Q, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]

lemma moveGenerators {G G' : Type} [Group G] [Group G'] {α : Type}
    (g : α → G) (h : Subgroup.closure (Set.range g) = ⊤) (e : G ≃* G') :
    Subgroup.closure (Set.range (fun i => e (g i))) = ⊤ := by
  change Subgroup.closure (Set.range (e.toMonoidHom ∘ g)) = ⊤
  rw [Set.range_comp, ← MonoidHom.map_closure, h,
    Subgroup.map_top_of_surjective _ e.surjective]

-- Transport the entire set of admissible generator counts in both directions.
lemma rankMove {K : Polygon} {x y : K.Complement} (p : Path x y) :
    K.meridionalRank x = K.meridionalRank y := by
  let S : K.Complement → Set ℕ := fun z => {m | ∃ g : Fin m → FundamentalGroup K.Complement z,
    (∀ j, K.IsMeridian (g j)) ∧ Subgroup.closure (Set.range g) = ⊤}
  have incl {u v : K.Complement} (q : Path u v) : S u ⊆ S v := by
    rintro m ⟨g, hg, h⟩
    exact ⟨_, fun j => meridianMove q (hg j),
      moveGenerators g h (FundamentalGroup.fundamentalGroupMulEquivOfPath q)⟩
  exact congrArg sInf (Set.Subset.antisymm (incl p) (incl p.symm))
-- A family distinguished by m evaluations, each taking at most q values, has size at most q^m.
lemma countBound {A B : Type} [Group A] [Group B] {n m q : ℕ}
    (f : Fin n → A →* B) (hf : Function.Injective f)
    (t : Fin m → A) (h : ∀ j, Nat.card (Set.range fun i => f i (t j)) ≤ q)
    (hs : ∀ i k, (∀ j, f i (t j) = f k (t j)) → f i = f k) :
    n ≤ q^m := by
  classical
  let C (j : Fin m) := Set.range (fun i => f i (t j))
  let e : Fin n → ∀ j, C j := fun i j => ⟨f i (t j), i, rfl⟩
  have he : Function.Injective e := by
    intro i k H
    exact hf (hs i k (fun j => congrArg Subtype.val (congrFun H j)))
  have hcard := Fintype.card_le_of_injective e he
  rw [Fintype.card_fin, Fintype.card_pi] at hcard
  have hh (j : Fin m) : Fintype.card (C j) ≤ q := by
    rw [← Nat.card_eq_fintype_card]
    exact h j
  exact hcard.trans (by simpa using Finset.prod_le_prod' (s := Finset.univ) (fun j _ => hh j))

lemma evalTransfer {G : Type} [Group G] {m b : ℕ}
    (f : FreeGroup (Fin b) →* G) (t : Fin m → FreeGroup (Fin b)) (u : FreeGroup (Fin m)) :
    f (FreeGroup.lift t u) = FreeGroup.lift (fun i => f (t i)) u := by
  have e : f.comp (FreeGroup.lift t) = FreeGroup.lift (fun i => f (t i)) := by
    ext i
    simp
  exact DFunLike.congr_fun e u

-- Recovery modulo N makes the evaluations jointly injective on maps killing N.
lemma countWords {A : Type} [Group A] {b m n q : ℕ}
    (N : Subgroup (FreeGroup (Fin b))) (t : Fin m → FreeGroup (Fin b))
    (recov : ∀ i, ∃ u, FreeGroup.of i * (FreeGroup.lift t u)⁻¹ ∈ N)
    (f : Fin n → FreeGroup (Fin b) →* A) (hf : Function.Injective f)
    (hN : ∀ i, N ≤ (f i).ker) (hq : ∀ j, Nat.card (Set.range fun i => f i (t j)) ≤ q) :
    n ≤ q^m := by
  apply countBound f hf t hq
  intro i k e
  apply FreeGroup.ext_hom
  intro j
  obtain ⟨u, hu⟩ := recov j
  have hh (a : Fin n) :
      f a (FreeGroup.of j) = FreeGroup.lift (fun l => f a (t l)) u := by
    have h := MonoidHom.mem_ker.mp (hN a hu)
    rwa [map_mul, map_inv, mul_inv_eq_one, evalTransfer] at h
  rw [hh, hh, show (fun l => f i (t l)) = (fun l => f k (t l)) from funext e]

-- Lift the conjugators to words and orient each meridian without changing generation.
lemma conjugateWords {G : Type} [Group G] {b m : ℕ} (g : Fin b → G)
    (hg : Function.Surjective (FreeGroup.lift g))
    (z : Fin b) (a : Fin m → G) (ha : Subgroup.closure (Set.range a) = ⊤)
    (hc : ∀ i, IsConj (g z) (a i) ∨ IsConj (g z) (a i)⁻¹) :
    ∃ c : Fin m → FreeGroup (Fin b), Subgroup.closure
      (Set.range fun i => FreeGroup.lift g (c i * FreeGroup.of z * (c i)⁻¹)) = ⊤ := by
  have hh (i : Fin m) : ∃ w : FreeGroup (Fin b),
      let t := FreeGroup.lift g (w * FreeGroup.of z * w⁻¹)
      t = a i ∨ t = (a i)⁻¹ := by
    rcases hc i with h | h
    · obtain ⟨x, hx⟩ := isConj_iff.mp h
      obtain ⟨w, rfl⟩ := hg x
      exact ⟨w, Or.inl (by simpa using hx)⟩
    · obtain ⟨x, hx⟩ := isConj_iff.mp h
      obtain ⟨w, rfl⟩ := hg x
      exact ⟨w, Or.inr (by simpa using hx)⟩
  choose c h using hh
  refine ⟨c, top_unique ?_⟩
  rw [← ha, Subgroup.closure_le]
  rintro _ ⟨i,rfl⟩
  rcases h i with he | he
  · exact Subgroup.subset_closure ⟨i, he⟩
  · exact (Subgroup.inv_mem_iff _).mp (Subgroup.subset_closure ⟨i, he⟩)

-- Conjugate the whole family so that one conjugator is trivial. Pad by copies of the same generator.
lemma normalizeTuple {G : Type} [Group G] {b m n : ℕ}
    (g : Fin b → G) (z : Fin b) (c : Fin m → FreeGroup (Fin b))
    (h : Subgroup.closure (Set.range fun i =>
      FreeGroup.lift g (c i * FreeGroup.of z * (c i)⁻¹)) = ⊤)
    (j : Fin m) (hm : m ≤ n) :
    ∃ d : Fin n → FreeGroup (Fin b), (∃ i, d i = 1) ∧ Subgroup.closure (Set.range fun i =>
      FreeGroup.lift g (d i * FreeGroup.of z * (d i)⁻¹)) = ⊤ := by
  let d := fun i : Fin n => if k : i.val < m then (c j)⁻¹ * c ⟨i.val, k⟩ else 1
  have hd (i : Fin m) : d (Fin.castLE hm i) = (c j)⁻¹ * c i := by simp [d]
  refine ⟨d, ⟨Fin.castLE hm j, by rw [hd, inv_mul_cancel]⟩, top_unique ?_⟩
  have H := moveGenerators _ h (MulAut.conj ((FreeGroup.lift g (c j))⁻¹))
  rw [← H, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  apply Subgroup.subset_closure
  refine ⟨Fin.castLE hm i, ?_⟩
  simp only [hd]
  rw [MulAut.conj_apply]
  simp only [map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc]

lemma recoverWords {G : Type} [Group G] {b m : ℕ} (g : Fin b → G)
    (t : Fin m → FreeGroup (Fin b)) (h : Subgroup.closure
      (Set.range fun i => FreeGroup.lift g (t i)) = ⊤) :
    ∀ i, ∃ u, FreeGroup.of i * (FreeGroup.lift t u)⁻¹ ∈ (FreeGroup.lift g).ker := by
  intro i
  obtain ⟨u,hu⟩ := wordsOfGeneration _ h (g i)
  exact ⟨u, by rw [MonoidHom.mem_ker, map_mul, map_inv, evalTransfer,
    FreeGroup.lift_apply_of, hu, mul_inv_cancel]⟩

-- Expose a normal-closure witness as a finite product, reversing the list when taking inverses.
lemma expandRelations {G : Type} [Group G] {ι : Type} (r : ι → G)
    (x : G) (h : x ∈ Subgroup.normalClosure (Set.range r)) :
    ∃ L : List (G × ι × Bool), x = (L.map fun p =>
      p.1 * (if p.2.2 then r p.2.1 else (r p.2.1)⁻¹) * p.1⁻¹).prod := by
  let E : G × ι × Bool → G := fun p =>
    p.1 * (if p.2.2 then r p.2.1 else (r p.2.1)⁻¹) * p.1⁻¹
  let flip : G × ι × Bool → G × ι × Bool := fun p => (p.1,p.2.1,!p.2.2)
  have e : E ∘ flip = (fun x : G => x⁻¹) ∘ E := by
    funext ⟨g,i,s⟩
    cases s <;> simp [E, flip, mul_assoc]
  change ∃ L : List (G × ι × Bool), x = (L.map E).prod
  unfold Subgroup.normalClosure at h
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, ⟨i, rfl⟩, h⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨g, rfl⟩ := isConj_iff.mp h
    exact ⟨[(g,i,true)], by simp [E]⟩
  | one => exact ⟨[], by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨A,rfl⟩ := hx
    obtain ⟨B,rfl⟩ := hy
    exact ⟨A ++ B, by rw [List.map_append, List.prod_append]⟩
  | inv x _ hx =>
    obtain ⟨A,rfl⟩ := hx
    refine ⟨(A.map flip).reverse, ?_⟩
    rw [List.prod_inv_reverse, List.map_reverse, List.map_map, List.map_map, e]

open DihedralGroup

lemma conjReflection {p : ℕ} (g : DihedralGroup p) (x : ZMod p) :
    ∃ y, g * sr x * g⁻¹ = sr y := by
  cases g <;> simp

lemma reflectCross {p : ℕ} (x y : ZMod p) :
    sr x * sr y * (sr x)⁻¹ = sr (x + (x - y)) := by
  simp
  abel

-- If every assignment of b reflections kills the relators, the p^b maps exceed the compression bound.
lemma allReflectionMaps {p b : ℕ} [NeZero p]
    (R : Fin b → FreeGroup (Fin b)) (z : Fin b)
    (h : ∀ (A : Type) [Group A] (q n : ℕ) (f : Fin n → FreeGroup (Fin b) →* A),
      Function.Injective f → (∀ i j, f i (R j) = 1) →
      (∀ g, Nat.card (Set.range fun i => f i (g * FreeGroup.of z * g⁻¹)) ≤ q) →
      n ≤ q^(b-1))
    (hp : 2 ≤ p)
    (hR : ∀ v : Fin b → ZMod p, ∀ i, FreeGroup.lift (fun j => sr (v j)) (R i) = 1) :
    False := by
  classical
  let n := Fintype.card (Fin b → ZMod p)
  let e := (Fintype.equivFin (Fin b → ZMod p)).symm
  let f : Fin n → FreeGroup (Fin b) →* DihedralGroup p :=
    fun i => FreeGroup.lift (fun j => sr (e i j))
  have hf : Function.Injective f := by
    intro i j hij
    apply e.injective
    funext k
    have he := DFunLike.congr_fun hij (FreeGroup.of k)
    simpa [f] using he
  have hq (g : FreeGroup (Fin b)) :
      Nat.card (Set.range fun i => f i (g * FreeGroup.of z * g⁻¹)) ≤ p := by
    have hsub : (Set.range fun i => f i (g * FreeGroup.of z * g⁻¹)) ⊆
        Set.range (sr : ZMod p → DihedralGroup p) := by
      rintro _ ⟨i, rfl⟩
      obtain ⟨y, hy⟩ := conjReflection (f i g) (e i z)
      exact ⟨y, by simpa [f] using hy.symm⟩
    exact (Nat.card_le_card_of_injective (Set.inclusion hsub)
      (Set.inclusion_injective hsub)).trans (by
        simpa [Nat.card_eq_fintype_card, ZMod.card] using Fintype.card_range_le (sr : ZMod p → DihedralGroup p))
  have hh := h _ p n f hf (fun i => hR (e i)) hq
  have hn : n = p^b := by simp [n, ZMod.card]
  rw [hn] at hh
  have hb := z.isLt
  exact (Nat.pow_lt_pow_right (by omega : 1 < p) (show b-1 < b by omega)).not_ge hh

-- One Hurwitz crossing translates both reflection indices by their difference. Iterate this formula.
lemma twistPair {G : Type} [Group G] {p : ℕ} (f : G →* DihedralGroup p)
    (i : ℕ) (t : ℕ → G) (x y : ZMod p) (hx : f (t i) = sr x)
    (hy : f (t (i+1)) = sr y) (k : ℕ) :
    let a := (List.replicate k i).foldl (fun s l j =>
      if j = l then s l * s (l+1) * (s l)⁻¹ else if j = l+1 then s l else s j) t
    f (a i) = sr (x + (k : ZMod p) * (x-y)) ∧ f (a (i+1)) = sr (y + (k : ZMod p) * (x-y)) ∧
      ∀ j, j ≠ i → j ≠ i+1 → f (a j) = f (t j) := by
  induction k generalizing t x y with
  | zero => simp [hx,hy]
  | succ k ih =>
    let t' := fun j => if j = i then t i * t (i+1) * (t i)⁻¹
      else if j = i+1 then t i else t j
    have h₁ : f (t' i) = sr (x+(x-y)) := by
      simp only [t', if_true, map_mul, map_inv, hx, hy, reflectCross]
    have h₂ : f (t' (i+1)) = sr x := by simp [t', hx]
    obtain ⟨A,B,C⟩ := ih t' _ _ h₁ h₂
    rw [List.replicate_succ]
    refine ⟨A.trans ?_, B.trans ?_, ?_⟩
    · congr 1
      push_cast
      ring
    · congr 1
      push_cast
      ring
    · intro j h h'
      exact (C j h h').trans (by simp [t', h, h'])

lemma twistBlocks {G : Type} [Group G] {p : ℕ} (f : G →* DihedralGroup p)
    (L : List ℕ) (t : ℕ → G) (c : ℕ → ZMod p) (b : ℕ)
    (hL : ∀ i ∈ L, i+1 < 2*b) (ht : ∀ i, i < 2*b → f (t i) = sr (c i)) :
    let a := (L.flatMap (List.replicate p)).foldl (fun s l j =>
      if j = l then s l * s (l+1) * (s l)⁻¹ else if j = l+1 then s l else s j) t
    ∀ j, j < 2*b → f (a j) = sr (c j) := by
  induction L generalizing t with
  | nil => exact ht
  | cons i L ih =>
    have hi := hL i (by simp)
    obtain ⟨A,B,C⟩ := twistPair f i t _ _ (ht i (by omega)) (ht (i+1) hi) p
    rw [List.flatMap_cons, List.foldl_append]
    refine ih _ (fun j hj => hL j (by simp [hj])) ?_
    intro j hj
    by_cases h : j = i
    · subst j
      simpa only [ZMod.natCast_self, zero_mul, add_zero] using A
    by_cases h' : j = i+1
    · subst j
      simpa only [ZMod.natCast_self, zero_mul, add_zero] using B
    exact (C j h h').trans (ht j hj)

-- A block of p equal crossings acts trivially on reflection labels modulo p, including composite p.
lemma blockRelations {b p : ℕ} (L : List ℕ) (hL : ∀ i ∈ L, i+1 < 2*b)
    (v : Fin b → ZMod p) :
    let rel := fun (b : ℕ) (w : List ℕ) =>
      let f := fun i : ℕ => if h : i/2 < b then
        let x := FreeGroup.of (⟨i/2,h⟩ : Fin b)
        if i%2 = 0 then x else x⁻¹
        else 1
      let a := w.foldl (fun t i j => if j = i then t i * t (i+1) * (t i)⁻¹
        else if j = i+1 then t i else t j) f
      fun i : Fin b => a (2*i.val) * a (2*i.val+1)
    ∀ i, FreeGroup.lift (fun j => sr (v j)) (rel b (L.flatMap (List.replicate p)) i) = 1 := by
  let c := fun i : ℕ => if h : i/2 < b then v ⟨i/2,h⟩ else 0
  let t := fun i : ℕ => if h : i/2 < b then
    let x := FreeGroup.of (⟨i/2,h⟩ : Fin b)
    if i%2 = 0 then x else x⁻¹
    else 1
  let f := FreeGroup.lift (fun j => sr (v j))
  have ht (i : ℕ) (h : i < 2*b) : f (t i) = sr (c i) := by
    have hi : i/2 < b := by omega
    by_cases e : i%2 = 0 <;> simp [t,c,hi,f,e]
  have hh := twistBlocks f L t c b hL ht
  intro rel i
  dsimp only [rel]
  rw [map_mul, hh _ (by omega), hh _ (by omega)]
  have hc : c (2*i.val) = c (2*i.val+1) := by
    unfold c
    rw [show (2*i.val+1) / 2 = 2*i.val / 2 by omega]
  rw [hc]
  simp

-- Slide a twist across the adjacent pair exchange to propagate end invariance from the first cap.
lemma capTwists (d : ℕ → List ℕ → ℕ) (b : ℕ) :
    let stable := fun d : ℕ → List ℕ → ℕ =>
      (∀ n u, d n u ≤ n) ∧
      (∀ n u, 0 < n → (∀ i ∈ u, i+1 < 2*n) → d (n+1) (u ++ [2*n-1]) = d n u) ∧
      (∀ n u v i j, i+1 < j → d n (u ++ [i,j] ++ v) = d n (u ++ [j,i] ++ v)) ∧
      (∀ n u v i, d n (u ++ [i,i+1,i] ++ v) = d n (u ++ [i+1,i,i+1] ++ v)) ∧
      (∀ n u v, (v = [0] ∧ 0 < n ∨ v = [1,0,0,1] ∧ 2 ≤ n ∨
         ∃ i, i+2 ≤ n ∧ v = [2*i+1,2*i,2*i+2,2*i+1]) →
         d n (u ++ v) = d n u ∧ d n (v ++ u) = d n u)
    stable d → ∀ i, i < b → ∀ u, d b (u ++ [2*i]) = d b u ∧ d b ([2*i] ++ u) = d b u := by
  intro stable h i
  obtain ⟨_, _, far, braid, ends⟩ := h
  induction i with
  | zero => exact fun hb u => ends b u [0] (Or.inl ⟨rfl,hb⟩)
  | succ k ih =>
    intro hb u
    let a := 2*k
    let C := [a+1,a,a+2,a+1]
    have tag (v) : d b (v ++ C) = d b v ∧ d b (C ++ v) = d b v :=
      ends b v C (Or.inr (Or.inr ⟨k, hb, rfl⟩))
    have br (l r : List ℕ) (t : ℕ) :
        d b (l ++ t :: (t+1) :: t :: r) = d b (l ++ (t+1) :: t :: (t+1) :: r) := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using braid b l r t
    have fr (l r : List ℕ) :
        d b (l ++ a :: (a+2) :: r) = d b (l ++ (a+2) :: a :: r) := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        far b l r a (a+2) (by omega)
    have e₁ : d b ((u ++ [a+2]) ++ C) = d b ((u ++ C) ++ [a]) := by
      have h₁ := fr (u ++ [a+2,a+1]) [a+1]
      have h₂ := (br u [a,a+1] (a+1)).symm
      have h₃ := (br (u ++ [a+1,a+2]) [] a).symm
      have h₄ := (fr (u ++ [a+1]) [a+1,a]).symm
      simp only [C, List.append_assoc, List.cons_append, List.nil_append] at h₁ h₂ h₃ h₄ ⊢
      exact h₁.trans (h₂.trans (h₃.trans h₄))
    have e₂ : d b (C ++ ([a+2] ++ u)) = d b ([a] ++ (C ++ u)) := by
      have h₁ := (br [a+1,a] u (a+1)).symm
      have h₂ := (br [] ((a+2) :: (a+1) :: u) a).symm
      exact h₁.trans h₂
    rw [Nat.mul_succ]
    constructor
    · exact (tag (u ++ [a+2])).1.symm.trans
        (e₁.trans ((ih (by omega) (u ++ C)).1.trans (tag u).1))
    · exact (tag ([a+2] ++ u)).2.symm.trans
        (e₂.trans ((ih (by omega) (C ++ u)).2.trans (tag u).2))

lemma slidePast (F : List ℕ → ℕ)
    (far : ∀ u v i j, i+1 < j → F (u ++ [i,j] ++ v) = F (u ++ [j,i] ++ v))
    (i : ℕ) (w l r : List ℕ) (h : ¬∃ j ∈ w, j+1 = i ∨ i+1 = j) :
    F (l ++ w ++ i :: r) = F (l ++ i :: (w ++ r)) := by
  induction w generalizing l with
  | nil => simp
  | cons a w ih =>
    have ha : a+1 ≠ i ∧ i+1 ≠ a := ⟨fun e => h ⟨a,by simp,Or.inl e⟩,
      fun e => h ⟨a,by simp,Or.inr e⟩⟩
    have e := ih (l ++ [a]) (fun ⟨j,hj,hji⟩ => h ⟨j, by simp [hj],hji⟩)
    have e' : F (l ++ [a,i] ++ (w ++ r)) = F (l ++ [i,a] ++ (w ++ r)) := by
      rcases lt_trichotomy a i with ha'|ha'|ha'
      · exact far _ _ _ _ (by omega)
      · rw [ha']
      · exact (far _ _ i a (by omega)).symm
    simp only [List.append_assoc, List.cons_append, List.nil_append] at e e' ⊢
    exact e.trans e'

-- A twist that commutes to either end could be deleted, contradicting shortest length.
lemma shortestInternal (d : ℕ → List ℕ → ℕ) (b : ℕ) (w : List ℕ) :
    let stable := fun d : ℕ → List ℕ → ℕ =>
      (∀ n u, d n u ≤ n) ∧
      (∀ n u, 0 < n → (∀ i ∈ u, i+1 < 2*n) → d (n+1) (u ++ [2*n-1]) = d n u) ∧
      (∀ n u v i j, i+1 < j → d n (u ++ [i,j] ++ v) = d n (u ++ [j,i] ++ v)) ∧
      (∀ n u v i, d n (u ++ [i,i+1,i] ++ v) = d n (u ++ [i+1,i,i+1] ++ v)) ∧
      (∀ n u v, (v = [0] ∧ 0 < n ∨ v = [1,0,0,1] ∧ 2 ≤ n ∨
         ∃ i, i+2 ≤ n ∧ v = [2*i+1,2*i,2*i+2,2*i+1]) →
         d n (u ++ v) = d n u ∧ d n (v ++ u) = d n u)
    stable d → d b w = b → (∀ v, d b v = b → w.length ≤ v.length) →
    (∀ i ∈ w, i+1 < 2*b) →
    ∀ u i v, w = u ++ [2*i] ++ v → ∀ s ∈ [u,v], ∃ j ∈ s, j+1=2*i ∨ 2*i+1=j := by
  intro stable hd he hshort hbound u i v hw s hs
  have hi := hbound (2*i) (by simp [hw])
  have ends := capTwists d b hd i (by omega)
  by_contra hn
  have smaller : d b (u ++ v) = b := by
    refine Eq.trans ?_ he
    rw [hw]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with hs | hs
    · subst s
      have e := slidePast (d b) (hd.2.2.1 b) (2*i) u [] v hn
      rw [← (ends (u ++ v)).2]
      simpa using e.symm
    · subst s
      have e := slidePast (d b) (hd.2.2.1 b) (2*i) v u [] hn
      rw [← (ends (u ++ v)).1]
      simpa using e
  have he' := hshort _ smaller
  simp [hw] at he'

lemma countAfterRecovery {b : ℕ} (r : Fin b → FreeGroup (Fin b)) (z : Fin b)
    (c : Fin (b-1) → FreeGroup (Fin b))
    (h : ∀ i, ∃ u, FreeGroup.of i * (FreeGroup.lift
      (fun j => c j * FreeGroup.of z * (c j)⁻¹) u)⁻¹ ∈
        Subgroup.normalClosure (Set.range r)) :
    ∀ (A : Type) [Group A] (q n : ℕ) (f : Fin n → FreeGroup (Fin b) →* A),
      Function.Injective f → (∀ i j, f i (r j) = 1) →
      (∀ g, Nat.card (Set.range fun i => f i (g * FreeGroup.of z * g⁻¹)) ≤ q) →
      n ≤ q^(b-1) := by
  intro A inst q n f hf hrel hq
  exact countWords _ _ h f hf (fun i =>
    Subgroup.normalClosure_le_normal (by
      rintro _ ⟨j,rfl⟩
      exact MonoidHom.mem_ker.mpr (hrel i j))) (fun j => hq (c j))

lemma equalLabels {G : Type} [Group G] (f : G →* DihedralGroup 2)
    (w : List ℕ) (t : ℕ → G) (b : ℕ)
    (hw : ∀ i ∈ w, i+1 < 2*b) (ht : ∀ i, i < 2*b → f (t i) = sr 0) :
    let a := w.foldl (fun s l j =>
      if j = l then s l * s (l+1) * (s l)⁻¹ else if j = l+1 then s l else s j) t
    ∀ j, j < 2*b → f (a j) = sr 0 := by
  induction w generalizing t with
  | nil => exact ht
  | cons i w ih =>
    have hi := hw i (by simp)
    rw [List.foldl_cons]
    refine ih _ (fun j hj => hw j (by simp [hj])) ?_
    intro j hj
    split_ifs <;> simp [ht i (by omega), ht (i+1) hi, ht j hj]

-- Giving every top generator the same nonidentity involution rules out the empty generating family.
lemma topNontrivial {b : ℕ} (w : List ℕ) (hw : ∀ i ∈ w, i+1 < 2*b)
    {G : Type} [Group G] (g : Fin b → G) (z : Fin b) :
    let rel := fun (b : ℕ) (w : List ℕ) =>
      let f := fun i : ℕ => if h : i/2 < b then
        let x := FreeGroup.of (⟨i/2,h⟩ : Fin b)
        if i%2 = 0 then x else x⁻¹
        else 1
      let a := w.foldl (fun t i j => if j = i then t i * t (i+1) * (t i)⁻¹
        else if j = i+1 then t i else t j) f
      fun i : Fin b => a (2*i.val) * a (2*i.val+1)
    (FreeGroup.lift g).ker = Subgroup.normalClosure (Set.range (rel b w)) → g z ≠ 1 := by
  intro rel hker hz
  let φ := FreeGroup.lift (fun _ : Fin b => (sr 0 : DihedralGroup 2))
  let t := fun i : ℕ => if h : i/2 < b then
    let x := FreeGroup.of (⟨i/2,h⟩ : Fin b)
    if i%2 = 0 then x else x⁻¹
    else 1
  have ht (i : ℕ) (h : i < 2*b) : φ (t i) = sr 0 := by
    have hi : i/2 < b := by omega
    by_cases e : i%2 = 0 <;> simp [t, hi, e, φ]
  have hh := equalLabels φ w t b hw ht
  have kle : (FreeGroup.lift g).ker ≤ φ.ker := by
    rw [hker]
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    dsimp only [rel]
    rw [map_mul, hh _ (by omega), hh _ (by omega)]
    simp
  have hc := MonoidHom.mem_ker.mp
    (kle (show FreeGroup.of z ∈ (FreeGroup.lift g).ker by
      rw [MonoidHom.mem_ker, FreeGroup.lift_apply_of, hz]))
  change (sr (0:ZMod 2) : DihedralGroup 2) = DihedralGroup.r 0 at hc
  contradiction

theorem main : H1 → H2 → H3 → type_of% @OMA.S_meridional_rank_conjecture_knots.main := by
  intro hp low obstruction K x
  obtain ⟨P, iso, hn, he, hpos⟩ := realizeBridge K
  obtain ⟨y,d,w,g,hd,hv,hs,hw,hm,hg,hker,hclass⟩ := hp K P iso hn he
  obtain ⟨path⟩ := complementJoined x y
  rw [rankMove path, ← he]
  have hgen : Subgroup.closure (Set.range g) = ⊤ :=
    FreeGroup.range_lift_eq_closure.symm.trans (MonoidHom.range_eq_top.mpr hg)
  let S : Set ℕ := {m | ∃ a : Fin m → FundamentalGroup K.Complement y,
    (∀ i, K.IsMeridian (a i)) ∧ Subgroup.closure (Set.range a) = ⊤}
  have hmemb : P.maxima ∈ S := ⟨g, hm, hgen⟩
  change sInf S = P.maxima
  refine le_antisymm (Nat.sInf_le hmemb) ?_
  let m := sInf S
  obtain ⟨a, ha, htop⟩ := Nat.sInf_mem (show S.Nonempty from ⟨_, hmemb⟩)
  change P.maxima ≤ m
  by_contra! bad
  let z : Fin P.maxima := ⟨0,hpos⟩
  have mpos : 0 < m := by
    by_contra! hzero
    have le : Subgroup.closure (Set.range a) ≤ ⊥ := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i,rfl⟩
      have hi : i.val < m := i.isLt
      omega
    rw [htop] at le
    exact topNontrivial w hw g z hker (Subgroup.mem_bot.mp (le (Subgroup.mem_top (g z))))
  obtain ⟨c,hc⟩ := conjugateWords g hg z a htop (fun i => hclass _ (ha i) z)
  obtain ⟨C,hC,hgenC⟩ := normalizeTuple g z c hc (⟨0, by omega⟩ : Fin m)
    (show m ≤ P.maxima-1 by omega)
  have recov := recoverWords g (fun i => C i * FreeGroup.of z * (C i)⁻¹) hgenC
  rw [hker] at recov
  have count := countAfterRecovery _ z C recov
  by_cases small : m ≤ 2
  · obtain ⟨Q, hQ, hN, hM⟩ := low K y m mpos small a ha htop
    apply bad.not_ge
    rw [he]
    exact le_trans (Nat.sInf_le (show Q.maxima ∈ {b | ∃ R : Polygon,
      AmbientIsotopic K.carrier R.carrier ∧ R.NoHorizontalEdge ∧ R.maxima = b} from
      ⟨Q, hQ, hN, rfl⟩)) hM
  have interior := shortestInternal d _ w hd hv hs hw
  have critical := obstruction P.maxima w d (by omega) hw hd hv hs interior z count
  have H := critical (by
    intro p hp' L hL ew
    let : NeZero p := ⟨by omega⟩
    subst w
    exact allReflectionMaps (p := p) _ z count hp' (fun v => blockRelations L hL v)) C hC
  choose u hu using recov
  choose L hL using fun i => expandRelations _ _ (hu i)
  obtain ⟨i, hi⟩ := H u L
  exact hi (hL i)

end OMA.R_meridional_rank_conjecture_knots_R1
