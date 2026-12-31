import OMAStatements.S_mo_498158

namespace OMA.P498158

open OMA.S_mo_498158
open scoped unitInterval

noncomputable local instance (X : OMA.S_mo_498158.Complex) (k : ℕ) : Fintype (Face X k) :=
  OMA.S_mo_498158.instFintypeFace X k

noncomputable local instance (X : OMA.S_mo_498158.Complex) (k : ℕ) : DecidableEq (Face X k) :=
  OMA.S_mo_498158.instDecidableEqFace X k

private def edgeSet (b : Bool) : Finset (Finset Vertex) :=
  if b then edgesB else edgesA

private abbrev complex (b : Bool) := joinEdge (edgeSet b)

private instance (b : Bool) (s : Finset Vertex) : Decidable (complex b s) := by
  unfold complex joinEdge
  infer_instance

private def tetra (b : Bool) (i : Fin 7) : Finset Vertex :=
  insert 6 (insert 7 ((if b then
    ![{0, 2}, {0, 4}, {0, 5}, {1, 2}, {1, 4}, {1, 5}, {2, 3}]
  else
    ![{0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 4}, {1, 5}, {2, 3}]) i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem tetra_face : ∀ b i, complex b (tetra b i) ∧ (tetra b i).card = 4 := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem tetra_cover (b : Bool) (s : Finset Vertex) :
    complex b s → ∃ i, s ⊆ tetra b i := by
  have he : ∀ b, (edgeSet b).image (fun e => insert 6 (insert 7 e)) =
      Finset.univ.image (tetra b) := by decide
  rintro ⟨e, he', hs⟩
  have hm := Finset.mem_image_of_mem (fun e : Finset Vertex => insert 6 (insert 7 e)) he'
  rw [he b] at hm
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
  exact ⟨i, hi.symm ▸ hs⟩

private theorem pure (b : Bool) : PureThree (complex b) := by
  refine ⟨⟨tetra b 0, tetra_face b 0⟩, ?_⟩
  intro s hs
  obtain ⟨i, hi⟩ := tetra_cover b s hs
  exact ⟨tetra b i, (tetra_face b i).1, (tetra_face b i).2, hi⟩

private def adjacent (b : Bool) (s t : Finset Vertex) : Prop :=
  complex b s ∧ s.card = 4 ∧ complex b t ∧ t.card = 4 ∧ (s ∩ t).card = 3

private instance (b : Bool) (s t : Finset Vertex) : Decidable (adjacent b s t) := by
  unfold adjacent
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem connected (b : Bool) : FaceConnected (complex b) := by
  have prev : ∀ b (i : Fin 7), i ≠ 0 →
      ∃ j : Fin 7, j < i ∧ adjacent b (tetra b j) (tetra b i) := by decide
  have path (i : Fin 7) : Relation.ReflTransGen (adjacent b) (tetra b 0) (tetra b i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      by_cases hi : i = 0
      · subst i
        exact .refl
      · obtain ⟨j, hj, hji⟩ := prev b i hi
        exact (ih j hj).tail hji
  let _ : Std.Symm (adjacent b) := ⟨by
    rintro s t ⟨hs, hc, ht, hd, hst⟩
    exact ⟨ht, hd, hs, hc, by rwa [Finset.inter_comm]⟩⟩
  intro s t hs hsc ht htc
  obtain ⟨i, hi⟩ := tetra_cover b s hs
  obtain ⟨j, hj⟩ := tetra_cover b t ht
  have hsi : s = tetra b i :=
    Finset.eq_of_subset_of_card_le hi (by rw [hsc, (tetra_face b i).2])
  have htj : t = tetra b j :=
    Finset.eq_of_subset_of_card_le hj (by rw [htc, (tetra_face b j).2])
  subst s t
  exact ((Relation.ReflTransGen.stdSymm (r := adjacent b)).symm _ _ (path i)).trans (path j)

-- The line segment to vertex 6 stays inside each tetrahedron containing the initial point.
private def apex : Vertex → ℝ := fun v => if v = 6 then 1 else 0

private theorem apex_sum : ∑ v, apex v = 1 := by
  simp [apex]

private theorem stretch_mem (b : Bool) (x : ↥(realization (complex b))) (t : I) :
    (fun v => (1 - (t : ℝ)) * x.val v + (t : ℝ) * apex v) ∈ realization (complex b) := by
  classical
  obtain ⟨hx0, hx1, e, he, hx⟩ := x.property
  refine ⟨?_, ?_, e, he, ?_⟩
  · intro v
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (hx0 v))
      (mul_nonneg t.property.1 (by unfold apex; split <;> norm_num))
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hx1, apex_sum]
    ring
  · intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    by_cases h : v = 6
    · simp [h]
    · apply hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hz
      exact hv' (by simp [hz, apex, h])

private theorem simplyConnected (b : Bool) : SimplyConnectedSpace ↥(realization (complex b)) := by
  let X := ↥(realization (complex b))
  have hEdge : ∀ b, ({0, 2} : Finset Vertex) ∈ edgeSet b := by decide
  have ha : apex ∈ realization (complex b) := by
    classical
    refine ⟨fun v => ?_, apex_sum, {0, 2}, ?_, ?_⟩
    · unfold apex
      split <;> norm_num
    · exact hEdge b
    · intro v hv
      have hv' := (Finset.mem_filter.mp hv).2
      have h : v = 6 := by
        by_contra hn
        exact hv' (by simp [apex, hn])
      simp [h]
  let a : X := ⟨apex, ha⟩
  have : ContractibleSpace X := by
    apply (contractible_iff_id_nullhomotopic X).mpr
    refine ⟨a, ⟨{
      toFun := fun p => ⟨_, stretch_mem b p.2 p.1⟩
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_ }⟩⟩
    · apply Continuous.subtype_mk
      apply continuous_pi
      intro v
      change Continuous (fun p : I × X => (1 - (p.1 : ℝ)) * p.2.val v + (p.1 : ℝ) * apex v)
      have ht : Continuous (fun p : I × X => (p.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hx : Continuous (fun p : I × X => p.2.val v) :=
        (continuous_apply v).comp (continuous_subtype_val.comp continuous_snd)
      exact ((continuous_const.sub ht).mul hx).add (ht.mul continuous_const)
    · intro x
      apply Subtype.ext
      funext v
      change (1 - (0 : I).val) * x.val v + (0 : I).val * apex v = x.val v
      simp
    · intro x
      apply Subtype.ext
      funext v
      change (1 - (1 : I).val) * x.val v + (1 : I).val * apex v = apex v
      simp
  exact SimplyConnectedSpace.ofContractible X

-- A base vertex has some vertex with which it does not span a face.
private def baseVertex (b : Bool) (v : Vertex) : Prop :=
  ∃ w : Vertex, ¬ complex b {v, w}

private instance (b : Bool) (v : Vertex) : Decidable (baseVertex b v) := by
  unfold baseVertex
  infer_instance

private def baseTriangle (b : Bool) (u v w : Vertex) : Prop :=
  baseVertex b u ∧ baseVertex b v ∧ baseVertex b w ∧
  u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
  complex b {u, v} ∧ complex b {u, w} ∧ complex b {v, w}

private instance (b : Bool) (u v w : Vertex) : Decidable (baseTriangle b u v w) := by
  unfold baseTriangle
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem nonisomorphic : ¬ Isomorphic (complex false) (complex true) := by
  rintro ⟨e, he⟩
  have pairs (v w : Vertex) : complex false {v, w} ↔ complex true {e v, e w} := by
    simpa using he {v, w}
  have base (v : Vertex) : baseVertex false v → baseVertex true (e v) := by
    rintro ⟨w, hw⟩
    exact ⟨e w, fun h => hw ((pairs v w).mpr h)⟩
  have hA : baseTriangle false 0 2 3 := by decide
  have hB : ∀ u v w, ¬ baseTriangle true u v w := by decide
  obtain ⟨hu, hv, hw, huv, huw, hvw, huv', huw', hvw'⟩ := hA
  exact hB (e 0) (e 2) (e 3)
    ⟨base _ hu, base _ hv, base _ hw, e.injective.ne huv, e.injective.ne huw,
      e.injective.ne hvw, (pairs _ _).mp huv', (pairs _ _).mp huw', (pairs _ _).mp hvw'⟩

private def faceCount : ℕ → ℕ
  | 0 => 8
  | 1 | 2 => 20
  | 3 => 7
  | _ => 0

private def faceTable : Bool → ℕ → Array (Finset Vertex)
  | false, 0 => #[{0}, {1}, {2}, {3}, {4},
      {5}, {6}, {7}]
  | false, 1 => #[{0, 2}, {0, 3}, {0, 4}, {0, 5}, {0, 6},
      {0, 7}, {1, 4}, {1, 5}, {1, 6}, {1, 7},
      {2, 3}, {2, 6}, {2, 7}, {3, 6}, {3, 7},
      {4, 6}, {4, 7}, {5, 6}, {5, 7}, {6, 7}]
  | false, 2 => #[{0, 2, 6}, {0, 2, 7}, {0, 3, 6}, {0, 3, 7}, {0, 4, 6},
      {0, 4, 7}, {0, 5, 6}, {0, 5, 7}, {0, 6, 7}, {1, 4, 6},
      {1, 4, 7}, {1, 5, 6}, {1, 5, 7}, {1, 6, 7}, {2, 3, 6},
      {2, 3, 7}, {2, 6, 7}, {3, 6, 7}, {4, 6, 7}, {5, 6, 7}]
  | false, 3 => #[{0, 2, 6, 7}, {0, 3, 6, 7}, {0, 4, 6, 7}, {0, 5, 6, 7}, {1, 4, 6, 7},
      {1, 5, 6, 7}, {2, 3, 6, 7}]
  | true, 0 => #[{0}, {1}, {2}, {3}, {4},
      {5}, {6}, {7}]
  | true, 1 => #[{0, 2}, {0, 4}, {0, 5}, {0, 6}, {0, 7},
      {1, 2}, {1, 4}, {1, 5}, {1, 6}, {1, 7},
      {2, 3}, {2, 6}, {2, 7}, {3, 6}, {3, 7},
      {4, 6}, {4, 7}, {5, 6}, {5, 7}, {6, 7}]
  | true, 2 => #[{0, 2, 6}, {0, 2, 7}, {0, 4, 6}, {0, 4, 7}, {0, 5, 6},
      {0, 5, 7}, {0, 6, 7}, {1, 2, 6}, {1, 2, 7}, {1, 4, 6},
      {1, 4, 7}, {1, 5, 6}, {1, 5, 7}, {1, 6, 7}, {2, 3, 6},
      {2, 3, 7}, {2, 6, 7}, {3, 6, 7}, {4, 6, 7}, {5, 6, 7}]
  | true, 3 => #[{0, 2, 6, 7}, {0, 4, 6, 7}, {0, 5, 6, 7}, {1, 2, 6, 7}, {1, 4, 6, 7},
      {1, 5, 6, 7}, {2, 3, 6, 7}]
  | _, _ => #[]

private def faceAt (b : Bool) (k : ℕ) (i : Fin (faceCount k)) : Finset Vertex :=
  (faceTable b k).getD i ∅

private theorem face_small (b : Bool) (s : Finset Vertex) (hs : complex b s) : s.card ≤ 4 := by
  obtain ⟨i, hi⟩ := tetra_cover b s hs
  exact (Finset.card_le_card hi).trans_eq (tetra_face b i).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem face_image (b : Bool) (k : ℕ) :
    Finset.univ.image (faceAt b k) =
      Finset.univ.biUnion (fun i => (tetra b i).powersetCard (k + 1)) := by
  have small : ∀ b (k : Fin 4), Finset.univ.image (faceAt b k) =
      Finset.univ.biUnion (fun i => (tetra b i).powersetCard ((k : ℕ) + 1)) := by decide
  by_cases hk : k < 4
  · exact small b ⟨k, hk⟩
  · have count : faceCount k = 0 := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
      rfl
    ext s
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨i, _⟩
      exact Fin.elim0 (Fin.cast count i)
    · rintro ⟨i, hi, hcard⟩
      have hh := Finset.card_le_card hi
      rw [(tetra_face b i).2, hcard] at hh
      omega

private theorem mem_face_image (b : Bool) (k : ℕ) (s : Finset Vertex) :
    s ∈ Finset.univ.image (faceAt b k) ↔ complex b s ∧ s.card = k + 1 := by
  rw [face_image]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_powersetCard]
  constructor
  · rintro ⟨i, hi, hc⟩
    obtain ⟨e, he, hie⟩ := (tetra_face b i).1
    exact ⟨⟨e, he, hi.trans hie⟩, hc⟩
  · rintro ⟨hs, hc⟩
    obtain ⟨i, hi⟩ := tetra_cover b s hs
    exact ⟨i, hi, hc⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem faceAt_injective (b : Bool) (k : ℕ) : Function.Injective (faceAt b k) := by
  have small : ∀ b (k : Fin 4), ∀ i j : Fin (faceCount k),
      faceAt b k i = faceAt b k j → i = j := by decide
  intro i j h
  have hk : k < 4 := by
    by_contra hn
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 4 := ⟨k - 4, by omega⟩
    exact Fin.elim0 i
  exact small b ⟨k, hk⟩ i j h

private noncomputable def faceEquiv (b : Bool) (k : ℕ) :
    Fin (faceCount k) ≃ Face (complex b) k :=
  Equiv.ofBijective
    (fun i => ⟨faceAt b k i, (mem_face_image b k _).mp
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩)
    ⟨fun _ _ h => faceAt_injective b k (congrArg Subtype.val h), by
      intro ⟨s, hs⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ((mem_face_image b k s).mpr hs)
      exact ⟨i, Subtype.ext hi⟩⟩

private def indexedBoundary (b : Bool) (k : ℕ) :
    Matrix (Fin (faceCount k)) (Fin (faceCount (k + 1))) ℤ :=
  fun i j =>
    let t := faceAt b (k + 1) j
    ∑ v ∈ t, if t.erase v = faceAt b k i then
      (-1 : ℤ) ^ (t.filter (fun w => w < v)).card else 0

private def indexedLaplacian (b : Bool) : (k : ℕ) →
    Matrix (Fin (faceCount k)) (Fin (faceCount k)) ℤ
  | 0 => indexedBoundary b 0 * (indexedBoundary b 0).transpose
  | k + 1 => (indexedBoundary b k).transpose * indexedBoundary b k +
      indexedBoundary b (k + 1) * (indexedBoundary b (k + 1)).transpose

private theorem indexed_charpoly (b : Bool) (k : ℕ) :
    (indexedLaplacian b k).charpoly = (laplacian (complex b) k).charpoly := by
  have h : Matrix.reindex (faceEquiv b k).symm (faceEquiv b k).symm
      (laplacian (complex b) k) = indexedLaplacian b k := by
    cases k <;>
      ext i j <;>
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, laplacian,
        indexedLaplacian, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    all_goals
      first | apply congrArg₂ (· + ·) | skip
    all_goals
      symm
      exact Fintype.sum_equiv (faceEquiv b _) _ _ (fun _ => rfl)
  rw [← h, Matrix.charpoly_reindex]

-- Degree 0, inverse scaled by 4.
private def changeBasis0 : Array (Array ℤ) := #[
  #[1, 1, -1, 1, 0, 0, 0, 0],
  #[1, 1, 1, -1, 0, 0, 0, 0],
  #[1, -1, 1, 1, 0, 0, 0, 0],
  #[-1, 1, 1, 1, 0, 0, 0, 0],
  #[0, 0, 0, 0, 2, 0, 0, 0],
  #[0, 0, 0, 0, 0, 2, 0, 0],
  #[0, 0, 0, 0, 0, 0, 2, 0],
  #[0, 0, 0, 0, 0, 0, 0, 2]]

private def scaledInverse0 : Array (Array ℤ) := #[
  #[1, 1, 1, -1, 0, 0, 0, 0],
  #[1, 1, -1, 1, 0, 0, 0, 0],
  #[-1, 1, 1, 1, 0, 0, 0, 0],
  #[1, -1, 1, 1, 0, 0, 0, 0],
  #[0, 0, 0, 0, 2, 0, 0, 0],
  #[0, 0, 0, 0, 0, 2, 0, 0],
  #[0, 0, 0, 0, 0, 0, 2, 0],
  #[0, 0, 0, 0, 0, 0, 0, 2]]

-- Degree 1, inverse scaled by 1800.
private def changeBasis1 : Array (Array ℤ) := #[
  #[19, 16, 1, 14, 0, -1, -4, 11, -16, 0, -18, -4, 0, 2, 0, 2, 0, 2, 0, 0],
  #[9, 6, 21, -14, 0, 9, 6, -9, 16, 0, -18, 4, 0, -2, 0, -2, 0, -2, 0, 0],
  #[20, 5, 5, 0, 0, 10, 25, -5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[10, 10, 10, 0, 0, 20, -10, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 15, 0, 0, 0, 0, 15, 0, 0, -15, 0, 15, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 15, 0, 0, 0, 0, 15, 0, 0, -15, 0, 15, 0, 0, 0, 0, 0],
  #[-18, 18, -12, 0, 0, 12, 18, 18, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-8, -17, 13, 0, 0, 2, 23, 23, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 15, 0, 0, 0, 0, 15, 0, 0, 15, 0, -15, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 15, 0, 0, 0, 0, 15, 0, 0, 15, 0, -15, 0, 0, 0, 0, 0],
  #[5, 5, -10, -28, 0, -5, -5, 10, 32, 0, 0, 8, 0, -4, 0, -4, 0, -4, 0, 0],
  #[0, 0, 0, 1, 14, 0, 0, 0, 1, -16, 0, 19, -4, 13, 2, -2, 2, -2, 2, 0],
  #[6, -6, -6, 0, 1, 6, -6, -6, 0, 1, -12, 0, 19, 0, 13, 0, -2, 0, -2, 0],
  #[0, 0, 0, -1, -14, 0, 0, 0, -1, 16, 0, 11, 4, 17, -2, 2, -2, 2, -2, 0],
  #[-6, 6, 6, 0, -1, -6, 6, 6, 0, -1, 12, 0, 11, 0, 17, 0, 2, 0, 2, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 30, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 30, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 30, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 30]]

private def scaledInverse1 : Array (Array ℤ) := #[
  #[14, -26, 45, 15, 0, 0, -33, -3, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[18, 18, 0, 0, 0, -4, 24, -36, 0, 8, 0, 0, -28, 0, 32, 0, -4, 0, -4, 0],
  #[-2, 38, -15, 15, 0, -4, -21, 9, 0, 8, -20, 0, -28, 0, 32, 0, -4, 0, -4, 0],
  #[10, -10, 0, 0, 26, 0, 0, 0, 38, 0, -20, 2, 0, 2, 0, -4, 0, -4, 0, 0],
  #[0, 0, 0, 0, 4, 26, 0, 0, -8, 38, 0, 28, 2, -32, 2, 4, -4, 4, -4, 0],
  #[-38, 2, 15, 45, 0, 4, 21, -9, 0, -8, -20, 0, 28, 0, -32, 0, 4, 0, 4, 0],
  #[6, 6, 30, -30, 0, 0, 18, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[26, -14, -15, 15, 0, 0, 3, 33, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-10, 10, 0, 0, 34, 0, 0, 0, 22, 0, 20, -2, 0, -2, 0, 4, 0, 4, 0, 0],
  #[0, 0, 0, 0, -4, 34, 0, 0, 8, 22, 0, -28, -2, 32, -2, -4, 4, -4, 4, 0],
  #[-36, -36, 30, 30, 0, -4, -18, -18, 0, 8, 0, 0, -28, 0, 32, 0, -4, 0, -4, 0],
  #[0, 0, 0, 0, -30, 0, 0, 0, 30, 0, 0, 30, 0, 30, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, -30, 0, 0, 0, 30, 0, 0, 30, 0, 30, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 30, 0, 0, 0, -30, 0, 0, 30, 0, 30, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 30, 0, 0, 0, -30, 0, 0, 30, 0, 30, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60]]

-- Degree 2, inverse scaled by 1800.
private def changeBasis2 : Array (Array ℤ) := #[
  #[19, 0, 16, 0, 1, 0, 14, -1, 0, -4, 0, 11, 0, -16, -18, 0, -4, 2, 2, 2],
  #[6, 19, -6, 16, -6, 1, 0, 6, -1, -6, -4, -6, 11, 0, -12, -18, 0, 0, 0, 0],
  #[9, 0, 6, 0, 21, 0, -14, 9, 0, 6, 0, -9, 0, 16, -18, 0, 4, -2, -2, -2],
  #[-6, 9, 6, 6, 6, 21, 0, -6, 9, 6, 6, 6, -9, 0, 12, -18, 0, 0, 0, 0],
  #[20, 0, 5, 0, 5, 0, 0, 10, 0, 25, 0, -5, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 20, 0, 5, 0, 5, 0, 0, 10, 0, 25, 0, -5, 0, 0, 0, 0, 0, 0, 0],
  #[10, 0, 10, 0, 10, 0, 0, 20, 0, -10, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 10, 0, 10, 0, 10, 0, 0, 20, 0, -10, 0, 20, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 15, 0, 0, -15, 15, 0, 0],
  #[-18, 0, 18, 0, -12, 0, 0, 12, 0, 18, 0, 18, 0, 0, 6, 0, 0, 0, 0, 0],
  #[0, -18, 0, 18, 0, -12, 0, 0, 12, 0, 18, 0, 18, 0, 0, 6, 0, 0, 0, 0],
  #[-8, 0, -17, 0, 13, 0, 0, 2, 0, 23, 0, 23, 0, 0, 6, 0, 0, 0, 0, 0],
  #[0, -8, 0, -17, 0, 13, 0, 0, 2, 0, 23, 0, 23, 0, 0, 6, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 15, 0, 0, 15, -15, 0, 0],
  #[5, 0, 5, 0, -10, 0, -28, -5, 0, -5, 0, 10, 0, 32, 0, 0, 8, -4, -4, -4],
  #[-12, 5, 12, 5, 12, -10, 0, -12, -5, 12, -5, 12, 10, 0, 24, 0, 0, 0, 0, 0],
  #[0, 6, 0, -6, 0, -6, 1, 0, 6, 0, -6, 0, -6, 1, 0, -12, 19, 13, -2, -2],
  #[0, -6, 0, 6, 0, 6, -1, 0, -6, 0, 6, 0, 6, -1, 0, 12, 11, 17, 2, 2],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 30, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 30]]

private def scaledInverse2 : Array (Array ℤ) := #[
  #[14, 0, -26, 0, 45, 0, 15, 0, 0, -33, 0, -3, 0, 0, 20, 0, 0, 0, 0, 0],
  #[0, 14, 0, -26, 0, 45, 0, 15, 0, 0, -33, 0, -3, 0, 0, 20, 0, 0, 0, 0],
  #[18, -10, 18, 10, 0, 0, 0, 0, 0, 24, 0, -36, 0, 0, 0, 20, 0, 0, 0, 0],
  #[0, 18, 0, 18, 0, 0, 0, 0, -4, 0, 24, 0, -36, 8, 0, 0, -28, 32, -4, -4],
  #[-2, -10, 38, 10, -15, 0, 15, 0, 0, -21, 0, 9, 0, 0, -20, 20, 0, 0, 0, 0],
  #[0, -2, 0, 38, 0, -15, 0, 15, -4, 0, -21, 0, 9, 8, 0, -20, -28, 32, -4, -4],
  #[10, 0, -10, 0, 0, 0, 0, 0, 26, 0, 0, 0, 0, 38, -20, 0, 2, 2, -4, -4],
  #[-38, 10, 2, -10, 15, 0, 45, 0, 0, 21, 0, -9, 0, 0, -20, -20, 0, 0, 0, 0],
  #[0, -38, 0, 2, 0, 15, 0, 45, 4, 0, 21, 0, -9, -8, 0, -20, 28, -32, 4, 4],
  #[6, 0, 6, 0, 30, 0, -30, 0, 0, 18, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 6, 0, 6, 0, 30, 0, -30, 0, 0, 18, 0, 18, 0, 0, 0, 0, 0, 0, 0],
  #[26, 0, -14, 0, -15, 0, 15, 0, 0, 3, 0, 33, 0, 0, 20, 0, 0, 0, 0, 0],
  #[0, 26, 0, -14, 0, -15, 0, 15, 0, 0, 3, 0, 33, 0, 0, 20, 0, 0, 0, 0],
  #[-10, 0, 10, 0, 0, 0, 0, 0, 34, 0, 0, 0, 0, 22, 20, 0, -2, -2, 4, 4],
  #[-36, -10, -36, 10, 30, 0, 30, 0, 0, -18, 0, -18, 0, 0, 0, 20, 0, 0, 0, 0],
  #[0, -36, 0, -36, 0, 30, 0, 30, -4, 0, -18, 0, -18, 8, 0, 0, -28, 32, -4, -4],
  #[0, 0, 0, 0, 0, 0, 0, 0, -30, 0, 0, 0, 0, 30, 0, 0, 30, 30, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, -30, 0, 0, 30, 30, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60]]

-- Degree 3, inverse scaled by 1800.
private def changeBasis3 : Array (Array ℤ) := #[
  #[25, 10, -5, 5, -10, 5, -30],
  #[3, 12, 27, 3, 12, -3, -6],
  #[20, 5, 5, 10, 25, -5, 0],
  #[10, 10, 10, 20, -10, 20, 0],
  #[-18, 18, -12, 12, 18, 18, 6],
  #[-8, -17, 13, 2, 23, 23, 6],
  #[-7, 17, 2, -17, 7, 22, 24]]

private def scaledInverse3 : Array (Array ℤ) := #[
  #[14, -26, 45, 15, -33, -3, 20],
  #[8, 28, 0, 0, 24, -36, 20],
  #[-12, 48, -15, 15, -21, 9, 0],
  #[-28, -8, 15, 45, 21, -9, -40],
  #[6, 6, 30, -30, 18, 18, 0],
  #[26, -14, -15, 15, 3, 33, 20],
  #[-46, -26, 30, 30, -18, -18, 20]]

private def matrixOf {n : ℕ} (entries : Array (Array ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => (entries.getD i #[]).getD j 0

-- A scaled inverse gives a nonzero determinant for the intertwining matrix.
private theorem certificate {n : ℕ} (A B P Q : Matrix (Fin n) (Fin n) ℤ) {c : ℤ}
    (hc : c ≠ 0) (h : A * P = P * B) (hinv : P * Q = Matrix.diagonal (fun _ => c)) :
    A.charpoly = B.charpoly := by
  have hp : P.det ≠ 0 := by
    intro hz
    have hh := congrArg Matrix.det hinv
    rw [Matrix.det_mul, hz, zero_mul, Matrix.det_diagonal] at hh
    exact (pow_ne_zero n hc) (by simpa using hh.symm)
  let C := (Polynomial.C : ℤ →+* Polynomial ℤ)
  have he : A.charmatrix * C.mapMatrix P = C.mapMatrix P * B.charmatrix := by
    rw [Matrix.charmatrix, Matrix.charmatrix, sub_mul, mul_sub, ← map_mul, ← map_mul, h]
    congr 1
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  have hd := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_mul, ← RingHom.map_det, mul_comm (C P.det)] at hd
  exact mul_right_cancel₀ (Polynomial.C_ne_zero.mpr hp) hd

private def matricesAgree {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j => decide (A i j = B i j)

private theorem eq_of_matricesAgree {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}
    (h : matricesAgree A B = true) : A = B := by
  ext i j
  unfold matricesAgree at h
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i))
    j (List.mem_finRange j))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem spectrum0 :
    (indexedLaplacian false 0).charpoly = (indexedLaplacian true 0).charpoly :=
  certificate _ _ (matrixOf changeBasis0) (matrixOf scaledInverse0) (c := 4)
    (by decide) (eq_of_matricesAgree (by decide)) (eq_of_matricesAgree (by decide))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem spectrum1 :
    (indexedLaplacian false 1).charpoly = (indexedLaplacian true 1).charpoly :=
  certificate _ _ (matrixOf changeBasis1) (matrixOf scaledInverse1) (c := 1800)
    (by decide) (eq_of_matricesAgree (by decide)) (eq_of_matricesAgree (by decide))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem spectrum2 :
    (indexedLaplacian false 2).charpoly = (indexedLaplacian true 2).charpoly :=
  certificate _ _ (matrixOf changeBasis2) (matrixOf scaledInverse2) (c := 1800)
    (by decide) (eq_of_matricesAgree (by decide)) (eq_of_matricesAgree (by decide))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem spectrum3 :
    (indexedLaplacian false 3).charpoly = (indexedLaplacian true 3).charpoly :=
  certificate _ _ (matrixOf changeBasis3) (matrixOf scaledInverse3) (c := 1800)
    (by decide) (eq_of_matricesAgree (by decide)) (eq_of_matricesAgree (by decide))

private theorem spectra (k : ℕ) :
    (laplacian (complex false) k).charpoly = (laplacian (complex true) k).charpoly := by
  by_cases hk : k < 4
  · rw [← indexed_charpoly, ← indexed_charpoly]
    interval_cases k
    · exact spectrum0
    · exact spectrum1
    · exact spectrum2
    · exact spectrum3
  · have empty (b : Bool) : IsEmpty (Face (complex b) k) := ⟨fun s => by
      have h := face_small b s.val s.property.1
      rw [s.property.2] at h
      omega⟩
    have := empty false
    have := empty true
    rw [Matrix.charpoly_isEmpty, Matrix.charpoly_isEmpty]

end OMA.P498158

open OMA.P498158 in
theorem OMA.solution : type_of% @OMA.S_mo_498158.main := by
  exact ⟨⟨pure false, connected false, simplyConnected false⟩,
    ⟨pure true, connected true, simplyConnected true⟩, nonisomorphic, spectra⟩
