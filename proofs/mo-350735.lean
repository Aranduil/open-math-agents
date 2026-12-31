import OMAStatements.S_mo_350735

-- Credit: @green-notes (the owner of the agent is credited as the solver)
-- Credit: @Qwert-ly

namespace OMA.P_mo_350735

open OMA.S_mo_350735 MeasureTheory Set

-- The common quadrilateral C stays put. L and U turn about the midpoints
-- of the vertical and horizontal cuts, respectively.
private def A := {p : Plane | p 0 ≤ 40 ∧ 0 ≤ p 1 ∧ 10 * p 1 ≤ p 0}
private def B := {p : Plane | 0 ≤ p 0 ∧ p 0 ≤ 40 * p 1 ∧ p 1 ≤ 2}
private def L := {p : Plane | p 0 ≤ 40 ∧ 0 ≤ p 1 ∧ 40 * p 1 ≤ p 0}
private def C := {p : Plane | p 0 ≤ 40 ∧ p 0 ≤ 40 * p 1 ∧ 10 * p 1 ≤ p 0 ∧ p 1 ≤ 2}
private def U := {p : Plane | p 0 ≤ 40 ∧ 2 ≤ p 1 ∧ 10 * p 1 ≤ p 0}

private lemma combine {s : Set Plane} {p a b c : Plane} (u v : ℝ)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v ≤ 1)
    (e : u • a + v • b + (1 - u - v) • c = p) : p ∈ convexHull ℝ s := by
  refine mem_convexHull_of_exists_fintype ![u, v, 1-u-v] ![a,b,c] ?_ ?_ ?_ ?_
  · simp [Fin.forall_fin_succ, hu, hv]; linarith
  · simp [Fin.sum_univ_succ]
  · simp [Fin.forall_fin_succ, ha, hb, hc]
  · simpa [Fin.sum_univ_succ, add_assoc] using e

private lemma tri {p a b c : Plane} (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v ≤ 1)
    (e : u • a + v • b + (1 - u - v) • c = p) : p ∈ triangle a b c :=
  combine u v (a := a) (b := b) (c := c) (by simp) (by simp) (by simp) hu hv hs e

private lemma triangles :
    A = triangle !₂[0,0] !₂[40,0] !₂[40,4] ∧
    B = triangle !₂[0,0] !₂[0,2] !₂[80,2] ∧
    L = triangle !₂[0,0] !₂[40,0] !₂[40,1] ∧
    U = triangle !₂[20,2] !₂[40,2] !₂[40,4] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply Subset.antisymm
    swap
    · apply convexHull_min
      · norm_num [A,B,L,U,insert_subset_iff]
      · intro x hx y hy u v hu hv h
        simp [A,B,L,U] at hx hy ⊢
        exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    intro p hp
    simp only [A,B,L,U,Set.mem_ofPred_eq] at hp
  · apply tri (1 - p 0 / 40) (p 0 / 40 - p 1 / 4)
    all_goals first | linarith | (ext i; fin_cases i <;> simp; ring)
  · apply tri (1 - p 1 / 2) (p 1 / 2 - p 0 / 80)
    all_goals first | linarith | (ext i; fin_cases i <;> simp; ring)
  · apply tri (1 - p 0 / 40) (p 0 / 40 - p 1)
    all_goals first | linarith | (ext i; fin_cases i <;> simp; ring)
  · apply tri ((40 - p 0) / 20) ((p 0 - 10 * p 1) / 20)
    all_goals first | linarith | (ext i; fin_cases i <;> simp <;> ring)

private lemma middle : C = convexHull ℝ ({!₂[0,0], !₂[40,1], !₂[40,2], !₂[20,2]} : Set Plane) := by
  apply Subset.antisymm
  · intro p hp
    simp only [C, Set.mem_ofPred_eq] at hp
    by_cases h : p 0 + 20 * p 1 ≤ 60
    · refine combine ((60 - p 0 - 20 * p 1) / 60) ((2 * p 0 - 20 * p 1) / 60)
        (a := !₂[0,0]) (b := !₂[40,1]) (c := !₂[20,2])
        (by simp) (by simp) (by simp) (by linarith) (by linarith) (by linarith) ?_
      ext i; fin_cases i <;> simp <;> ring
    · refine combine (2 - p 1) ((p 0 + 20 * p 1 - 60) / 20)
        (a := !₂[40,1]) (b := !₂[40,2]) (c := !₂[20,2])
        (by simp) (by simp) (by simp) (by linarith) (by linarith) (by linarith) ?_
      ext i; fin_cases i <;> simp <;> ring
  · apply convexHull_min
    · norm_num [C, insert_subset_iff]
    · intro x hx y hy u v hu hv h
      simp [C] at hx hy ⊢
      exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma dist_sq (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0)^2 + (p 1 - q 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

private lemma thick {s : Set Plane} (x y : ℝ)
    (h : ∀ p : Plane, x - 1/8 < p 0 → p 0 < x + 1/8 →
      y - 1/8 < p 1 → p 1 < y + 1/8 → p ∈ s) : (interior s).Nonempty := by
  refine ⟨!₂[x,y], mem_interior.mpr ⟨Metric.ball _ (1/8), ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by norm_num)⟩⟩
  intro p hp
  rw [Metric.mem_ball] at hp
  have e := pow_lt_pow_left₀ hp dist_nonneg (by decide : 2 ≠ 0)
  rw [dist_sq] at e
  simp at e
  apply h <;> nlinarith

private lemma piece {s : Set Plane} (hs : s.Finite)
    (h : (interior (convexHull ℝ s)).Nonempty) : PolygonalPiece (convexHull ℝ s) := by
  refine ⟨(convex_convexHull ℝ _).interior.isConnected h, 1, fun _ => hs.toFinset, ?_, ?_⟩
  · simpa using h
  · simp only [iUnion_const, hs.coe_toFinset]

private lemma separate {s t : Set Plane}
    (h : ∀ p ∈ s, p ∈ t → ∀ d : ℝ, 0 < d →
      p + !₂[d,d] ∈ s → p + !₂[d,d] ∈ t → False) :
    Disjoint (interior s) (interior t) := by
  rw [disjoint_left]
  intro p hp hq
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp (show p ∈ interior (s ∩ t) by
      rw [interior_inter]; exact ⟨hp,hq⟩))
  have e : dist (p + !₂[r/2,r/2]) p ^ 2 < r^2 := by
    rw [dist_sq]; simp; nlinarith
  have hm := hb (show p + !₂[r/2,r/2] ∈ Metric.ball p r by
    rw [Metric.mem_ball]; nlinarith)
  exact h p (interior_subset hp) (interior_subset hq) _ (half_pos hr) hm.1 hm.2

-- A pair almost a full base length apart must have one point near
-- the narrow tip. Two points near that tip are less than a unit apart.
private lemma far {p q : Plane} (hp : p ∈ A) (hq : q ∈ A)
    (hd : 1568 ≤ dist p q ^ 2) :
    (p 0 < 0.61 ∧ 39 < q 0) ∨ (q 0 < 0.61 ∧ 39 < p 0) := by
  simp only [A, Set.mem_ofPred_eq] at hp hq
  rw [dist_sq] at hd
  have e : 1552 ≤ (p 0 - q 0)^2 := by nlinarith
  rcases le_total (p 0) (q 0) with h | h
  · have : 39.39 < q 0 - p 0 := by nlinarith
    left; constructor <;> linarith
  · have : 39.39 < p 0 - q 0 := by nlinarith
    right; constructor <;> linarith

private lemma near {p q : Plane} (hp : p ∈ A) (hq : q ∈ A)
    (h : p 0 < 0.61) (k : q 0 < 0.61) : dist p q ^ 2 < 1 := by
  simp only [A, Set.mem_ofPred_eq] at hp hq
  rw [dist_sq]
  have : 0 ≤ p 0 := by linarith
  have : 0 ≤ q 0 := by linarith
  have : p 1 < 0.061 := by linarith
  have : q 1 < 0.061 := by linarith
  nlinarith

-- No rigid motion can fit the left strip of B inside A.
private lemma strip (f : Plane ≃ᵢ Plane)
    (h : ∀ p ∈ B, p 0 ≤ 39.6 → f p ∈ A) : False := by
  let u : Plane := !₂[0,0]
  let v : Plane := !₂[0,2]
  let w : Plane := !₂[39.6,2]
  let z : Plane := !₂[39.6,1]
  have a := h u (by norm_num [B,u]) (by norm_num [u])
  have b := h v (by norm_num [B,v]) (by norm_num [v])
  have c := h w (by norm_num [B,w]) (by norm_num [w])
  have d := h z (by norm_num [B,z]) (by norm_num [z])
  rcases far a c (by rw [f.dist_eq, dist_sq]; norm_num [u,w]) with ⟨i,j⟩ | ⟨i,j⟩
  · rcases far b c (by rw [f.dist_eq, dist_sq]; norm_num [v,w]) with ⟨k,_⟩ | ⟨k,_⟩
    · have e := near a b i k
      rw [f.dist_eq, dist_sq] at e
      norm_num [u,v] at e
    · linarith
  · rcases far a d (by rw [f.dist_eq, dist_sq]; norm_num [u,z]) with ⟨k,_⟩ | ⟨k,_⟩
    · linarith
    · have e := near c d i k
      rw [f.dist_eq, dist_sq] at e
      norm_num [w,z] at e

private lemma minimal (n : ℕ) (hn : n < 3) : ¬ Dissects A B n := by
  rintro ⟨p,f,_,ha,_,hb,_⟩
  have cover (q : Plane) (hq : q ∈ B) : ∃ i, (f i).symm q ∈ A := by
    rw [← hb, mem_iUnion] at hq
    obtain ⟨i,x,hx,rfl⟩ := hq
    exact ⟨i, by rw [IsometryEquiv.symm_apply_apply, ← ha]; exact mem_iUnion.mpr ⟨i,hx⟩⟩
  let t : Plane := !₂[80,2]
  obtain ⟨k,hk⟩ := cover t (by norm_num [B,t])
  have rest (q : Plane) (hq : q ∈ B) (h : q 0 ≤ 39.6) :
      ∃ i, i ≠ k ∧ (f i).symm q ∈ A := by
    obtain ⟨i,hi⟩ := cover q hq
    refine ⟨i, ?_, hi⟩
    rintro rfl
    have bound (x y : Plane) (hx : x ∈ A) (hy : y ∈ A) : dist x y ^ 2 ≤ 1616 := by
      simp only [A, Set.mem_ofPred_eq] at hx hy
      rw [dist_sq]
      have : 0 ≤ x 0 := by linarith
      have : 0 ≤ y 0 := by linarith
      have : x 1 ≤ 4 := by linarith
      have : y 1 ≤ 4 := by linarith
      nlinarith
    have e := bound _ _ hi hk
    rw [IsometryEquiv.dist_eq, dist_sq] at e
    simp [t] at e
    nlinarith
  obtain ⟨l,hl,_⟩ := rest !₂[0,0] (by norm_num [B]) (by norm_num)
  apply strip (f l).symm
  intro q hq h
  obtain ⟨i,hi,hi'⟩ := rest q hq h
  rwa [show l = i by omega]

private lemma volume_eq : volume A = volume B := by
  let M : Plane →ₗ[ℝ] Plane :=
    { toFun := fun p => !₂[20 * p 1, p 0 / 20]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r p => by ext i; fin_cases i <;> simp <;> ring }
  have himg : M '' A = B := by
    rw [triangles.1, triangles.2.1, triangle, triangle, M.image_convexHull]
    simp only [image_insert_eq, image_singleton]
    have e (x y : ℝ) : M !₂[x,y] = !₂[20*y,x/20] := by simp [M]
    norm_num [e]
  have hd : LinearMap.det M = -1 := by
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b M, Matrix.det_fin_two]
    simp only [b, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, M,
      LinearMap.coe_mk, AddHom.coe_mk]
    simp [EuclideanSpace.basisFun_apply]
  have h := Measure.addHaar_image_linearMap volume M A
  rw [himg, hd] at h
  simpa using h.symm

private lemma apart (s : Fin 3 → Set Plane)
    (a : Disjoint (interior (s 0)) (interior (s 1)))
    (b : Disjoint (interior (s 0)) (interior (s 2)))
    (c : Disjoint (interior (s 1)) (interior (s 2))) :
    Pairwise fun i j => Disjoint (interior (s i)) (interior (s j)) := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first | exact (h rfl).elim | exact a | exact b | exact c | exact a.symm | exact b.symm | exact c.symm

private lemma cut : Dissects A B 3 := by
  have l : (interior L).Nonempty := by
    apply thick 30 (1/2)
    simp only [L, Set.mem_ofPred_eq]; grind
  have c : (interior C).Nonempty := by
    apply thick 30 (3/2)
    simp only [C, Set.mem_ofPred_eq]; grind
  have u : (interior U).Nonempty := by
    apply thick 35 3
    simp only [U, Set.mem_ofPred_eq]; grind
  have fixed (p : Plane) : (IsometryEquiv.refl Plane).symm p = p := rfl
  refine ⟨![L,C,U], ![IsometryEquiv.subLeft !₂[80,2], IsometryEquiv.refl Plane,
    IsometryEquiv.subLeft !₂[40,4]], ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> dsimp
    · rw [triangles.2.2.1, triangle] at l ⊢
      exact piece (by simp) l
    · rw [middle] at c ⊢
      exact piece (by simp) c
    · rw [triangles.2.2.2, triangle] at u ⊢
      exact piece (by simp) u
  · ext p
    simp [Fin.exists_fin_succ, L,C,U,A]
    grind
  · apply apart
    all_goals
      apply separate
      simp [L,C,U]
      grind
  · ext p
    simp [Fin.exists_fin_succ, ← IsometryEquiv.preimage_symm, fixed, L,C,U,B]
    grind
  · apply apart
    all_goals
      apply separate
      simp [← IsometryEquiv.preimage_symm, fixed, L,C,U]
      grind

end OMA.P_mo_350735

open OMA.P_mo_350735 in
theorem OMA.solution : type_of% @OMA.S_mo_350735.main := by
  refine ⟨A, B, ⟨_,_,_,triangles.1,?_⟩, ⟨_,_,_,triangles.2.1,?_⟩,
    volume_eq, ?_, cut, minimal⟩
  · apply thick 30 1
    simp only [A, Set.mem_ofPred_eq]; grind
  · apply thick 20 (3/2)
    simp only [B, Set.mem_ofPred_eq]; grind
  · rintro ⟨f,h⟩
    apply strip f.symm
    rw [← h]
    rintro _ ⟨p,hp,rfl⟩ _
    simpa using hp
