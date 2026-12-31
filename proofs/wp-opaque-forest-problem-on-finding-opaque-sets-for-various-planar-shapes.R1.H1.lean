import OMAReductions.R_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes_R1

-- Step wp-opaque-forest-problem-on-finding-opaque-sets-for-various-planar-shapes.R1.H1
-- Credit: @walterreade

open scoped ENNReal
open OMA.S_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes

namespace OpaqueForestR1H1

/-!
## Module 1: 8-Direction Exact Support Points from Opaque
-/

noncomputable def mkP (x y : ℝ) : Plane :=
  EuclideanSpace.single 0 x + EuclideanSpace.single 1 y

@[simp] lemma mkP_zero (x y : ℝ) : mkP x y 0 = x := by
  simp [mkP, PiLp.add_apply]

@[simp] lemma mkP_one (x y : ℝ) : mkP x y 1 = y := by
  simp [mkP, PiLp.add_apply]

lemma inner_mkP (p : Plane) (x y : ℝ) :
    inner ℝ p (mkP x y) = p 0 * x + p 1 * y := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.inner_apply,
    mkP_zero, mkP_one]
  simp only [conj_trivial]
  ring

lemma norm_sq_eq (p : Plane) : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two,
    RCLike.inner_apply, RCLike.inner_apply]
  simp only [conj_trivial]
  ring

lemma plane_sum_apply {ι : Type*} (S : Finset ι) (f : ι → Plane) (k : Fin 2) :
    (∑ i ∈ S, f i) k = ∑ i ∈ S, (f i) k := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]

noncomputable def c0 : Plane := mkP (1 / 2) (1 / 2)

noncomputable def dir (i : Fin 8) : Plane :=
  match i.val with
  | 0 => mkP (1 / 2) (Real.sqrt 3 / 2)
  | 1 => mkP (1 / 2) (-(Real.sqrt 3 / 2))
  | 2 => mkP (-(1 / 2)) (-(Real.sqrt 3 / 2))
  | 3 => mkP (-(1 / 2)) (Real.sqrt 3 / 2)
  | 4 => mkP (Real.sqrt 3 / 2) (1 / 2)
  | 5 => mkP (Real.sqrt 3 / 2) (-(1 / 2))
  | 6 => mkP (-(Real.sqrt 3 / 2)) (-(1 / 2))
  | _ => mkP (-(Real.sqrt 3 / 2)) (1 / 2)

noncomputable def corner (i : Fin 8) : Plane :=
  match i.val with
  | 0 => mkP 1 1
  | 1 => mkP 1 0
  | 2 => mkP 0 0
  | 3 => mkP 0 1
  | 4 => mkP 1 1
  | 5 => mkP 1 0
  | 6 => mkP 0 0
  | _ => mkP 0 1

lemma corner_mem_square (i : Fin 8) : corner i ∈ square := by
  fin_cases i <;> intro k <;> fin_cases k <;> simp [corner, Set.mem_Icc]

lemma inner_corner_sub_c0_dir (i : Fin 8) :
    inner ℝ (corner i - c0) (dir i) = (1 + Real.sqrt 3) / 4 := by
  fin_cases i <;>
    simp [corner, c0, dir, inner_mkP, PiLp.sub_apply] <;> ring

noncomputable def perp (v : Plane) : Plane := mkP (-(v 1)) (v 0)

lemma inner_perp_dir (i : Fin 8) : inner ℝ (perp (dir i)) (dir i) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.inner_apply]
  simp [perp]
  ring

lemma perp_dir_ne_zero (i : Fin 8) : perp (dir i) ≠ 0 := by
  intro h
  have h1 : perp (dir i) 1 = 0 := by rw [h]; simp
  have h0 : perp (dir i) 0 = 0 := by rw [h]; simp
  simp only [perp, mkP_zero, mkP_one] at h0 h1
  fin_cases i <;> simp [dir] at h0 h1

lemma exists_support_points {S : Set Plane} (hop : Opaque S) :
    ∃ p : Fin 8 → Plane, (∀ i, p i ∈ S) ∧
      ∀ i, inner ℝ (p i - c0) (dir i) = (1 + Real.sqrt 3) / 4 := by
  have hex : ∀ i : Fin 8, ∃ q ∈ S, inner ℝ (q - c0) (dir i) = (1 + Real.sqrt 3) / 4 := by
    intro i
    obtain ⟨t, ht⟩ := hop (corner i) (perp (dir i)) (perp_dir_ne_zero i)
      ⟨0, by simpa using corner_mem_square i⟩
    refine ⟨corner i + t • perp (dir i), ht, ?_⟩
    have hsub : corner i + t • perp (dir i) - c0 = (corner i - c0) + t • perp (dir i) := by abel
    rw [hsub, inner_add_left, inner_smul_left, inner_perp_dir]
    simp [inner_corner_sub_c0_dir]
  choose p hpS hpI using hex
  exact ⟨p, hpS, hpI⟩

/-!
## Module 2: LTree Flow Duality + 12 Explicit Calibrations
-/

inductive LTree where
  | node (pos : Plane) (labels : Finset (Fin 8)) (children : List LTree) : LTree

def LTree.pos : LTree → Plane
  | .node p _ _ => p

@[simp] lemma LTree.pos_node (p : Plane) (ls : Finset (Fin 8)) (cs : List LTree) :
    (LTree.node p ls cs).pos = p := rfl

def LTree.labels : LTree → Finset (Fin 8)
  | .node _ ls _ => ls

def LTree.children : LTree → List LTree
  | .node _ _ cs => cs

def LTree.subLabels : LTree → Finset (Fin 8)
  | .node _ ls cs => ls ∪ (cs.map LTree.subLabels).foldr (· ∪ ·) ∅

noncomputable def LTree.length : LTree → ℝ
  | .node p _ cs => (cs.map fun c => ‖c.pos - p‖ + c.length).sum

@[simp] lemma LTree.length_node (p : Plane) (ls : Finset (Fin 8)) (cs : List LTree) :
    (LTree.node p ls cs).length = (cs.map fun c => ‖c.pos - p‖ + c.length).sum := by
  rw [LTree.length]

def LTree.allSubSets : LTree → List (Finset (Fin 8))
  | t@(.node _ _ cs) => t.subLabels :: (cs.flatMap LTree.allSubSets)

def LTree.strictSubSets : LTree → List (Finset (Fin 8))
  | .node _ _ cs => cs.flatMap LTree.allSubSets

def LTree.Valid (p : Fin 8 → Plane) : LTree → Prop
  | .node q ls cs =>
    (∀ i ∈ ls, p i = q) ∧
    (∀ c ∈ cs, Disjoint ls c.subLabels) ∧
    (cs.Pairwise fun c1 c2 => Disjoint c1.subLabels c2.subLabels) ∧
    (∀ c ∈ cs, c.Valid p)

lemma foldr_union_eq_biUnion (l : List (Finset (Fin 8))) :
    ∀ x, x ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, x ∈ s := by
  induction l with
  | nil => intro x; simp
  | cons a tl ih =>
    intro x
    simp [ih]

lemma mem_subLabels_of_mem_allSubSets :
    ∀ (t : LTree) {S : Finset (Fin 8)}, S ∈ t.allSubSets → S ⊆ t.subLabels
  | .node q ls cs, S, hS => by
    simp only [LTree.allSubSets, List.mem_cons, List.mem_flatMap] at hS
    rcases hS with rfl | ⟨c, hc_mem, hSc⟩
    · exact Finset.Subset.refl _
    · have hsub := mem_subLabels_of_mem_allSubSets c hSc
      intro x hx
      simp only [LTree.subLabels, Finset.mem_union]
      right
      rw [foldr_union_eq_biUnion]
      exact ⟨c.subLabels, List.mem_map.mpr ⟨c, hc_mem, rfl⟩, hsub hx⟩

lemma allSubSets_laminar :
    ∀ (t : LTree) {p : Fin 8 → Plane}, t.Valid p →
      ∀ {A B : Finset (Fin 8)}, A ∈ t.allSubSets → B ∈ t.allSubSets →
        A ⊆ B ∨ B ⊆ A ∨ Disjoint A B
  | .node q ls cs, p, hval, A, B, hA, hB => by
    unfold LTree.Valid at hval
    rcases hval with ⟨_, hdisj_ls, hpair, hchild⟩
    have hA_orig := hA
    have hB_orig := hB
    simp only [LTree.allSubSets, List.mem_cons, List.mem_flatMap] at hA hB
    rcases hA with rfl | ⟨c1, hc1, hAc1⟩
    · right; left; exact mem_subLabels_of_mem_allSubSets _ hB_orig
    · rcases hB with rfl | ⟨c2, hc2, hBc2⟩
      · left; exact mem_subLabels_of_mem_allSubSets _ hA_orig
      · have hdisj_or : c1 = c2 ∨ Disjoint c1.subLabels c2.subLabels := by
          clear hAc1 hBc2 hchild hdisj_ls hA_orig hB_orig
          induction cs with
          | nil => cases hc1
          | cons hd tl ih =>
            rw [List.pairwise_cons] at hpair
            simp only [List.mem_cons] at hc1 hc2
            rcases hc1 with rfl | hc1 <;> rcases hc2 with rfl | hc2
            · exact Or.inl rfl
            · exact Or.inr (hpair.1 c2 hc2)
            · exact Or.inr (hpair.1 c1 hc1).symm
            · exact ih hpair.2 hc1 hc2
        rcases hdisj_or with rfl | hdisj
        · exact allSubSets_laminar c1 (hchild c1 hc1) hAc1 hBc2
        · right; right
          exact hdisj.mono (mem_subLabels_of_mem_allSubSets c1 hAc1)
            (mem_subLabels_of_mem_allSubSets c2 hBc2)

lemma strictSubSets_laminar {t : LTree} {p : Fin 8 → Plane} (hval : t.Valid p)
    {A B : Finset (Fin 8)} (hA : A ∈ t.strictSubSets) (hB : B ∈ t.strictSubSets) :
    A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
  cases t with
  | node q ls cs =>
    apply allSubSets_laminar (.node q ls cs) hval
    · simp only [LTree.allSubSets, List.mem_cons]; exact Or.inr hA
    · simp only [LTree.allSubSets, List.mem_cons]; exact Or.inr hB

noncomputable def flux (w : Fin 8 → ℝ) (S : Finset (Fin 8)) : Plane :=
  ∑ i ∈ S, w i • dir i

lemma sum_foldr_union_disjoint (f : Fin 8 → ℝ) :
    ∀ (l : List (Finset (Fin 8))),
      l.Pairwise Disjoint →
      ∑ i ∈ l.foldr (· ∪ ·) ∅, f i = (l.map fun s => ∑ i ∈ s, f i).sum
  | [], _ => by simp
  | a :: tl, hp => by
    rw [List.pairwise_cons] at hp
    have hdisj : Disjoint a (tl.foldr (· ∪ ·) ∅) := by
      rw [Finset.disjoint_left]
      intro x hxa hxtl
      rw [foldr_union_eq_biUnion] at hxtl
      rcases hxtl with ⟨s, hs, hxs⟩
      exact Finset.disjoint_left.mp (hp.1 s hs) hxa hxs
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    rw [Finset.sum_union hdisj, sum_foldr_union_disjoint f tl hp.2]

lemma list_sum_map_le {α : Type*} (l : List α) (f g : α → ℝ) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

lemma ltree_flow_bound (w : Fin 8 → ℝ) (p : Fin 8 → Plane) :
    ∀ (t : LTree), t.Valid p →
      (∀ S ∈ t.strictSubSets, ‖flux w S‖ ≤ 1) →
      ∑ i ∈ t.subLabels, w i * inner ℝ (p i - t.pos) (dir i) ≤ t.length
  | .node q ls cs, hval, hflux => by
    unfold LTree.Valid at hval
    rcases hval with ⟨hpos, hdisj_ls, hpair, hchild⟩
    have hdisj_all : Disjoint ls ((cs.map LTree.subLabels).foldr (· ∪ ·) ∅) := by
      rw [Finset.disjoint_left]
      intro x hxls hxcs
      rw [foldr_union_eq_biUnion] at hxcs
      rcases hxcs with ⟨S, hS, hxS⟩
      rcases List.mem_map.mp hS with ⟨c, hc, rfl⟩
      exact Finset.disjoint_left.mp (hdisj_ls c hc) hxls hxS
    have hpair_map : (cs.map LTree.subLabels).Pairwise Disjoint := by
      rw [List.pairwise_map]
      exact hpair
    simp only [LTree.subLabels, LTree.pos, LTree.length]
    rw [Finset.sum_union hdisj_all]
    have hls_zero : ∑ i ∈ ls, w i * inner ℝ (p i - q) (dir i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hpos i hi, sub_self, inner_zero_left, mul_zero]
    rw [hls_zero, zero_add, sum_foldr_union_disjoint _ _ hpair_map, List.map_map]
    apply list_sum_map_le
    intro c hc
    simp only [Function.comp_apply]
    have hstrict_c : ∀ S ∈ c.strictSubSets, ‖flux w S‖ ≤ 1 := by
      intro S hS
      apply hflux S
      simp only [LTree.strictSubSets, List.mem_flatMap]
      refine ⟨c, hc, ?_⟩
      cases c with
      | node cp cls ccs =>
        simp only [LTree.allSubSets, List.mem_cons]
        exact Or.inr hS
    have hih := ltree_flow_bound w p c (hchild c hc) hstrict_c
    have htop : ‖flux w c.subLabels‖ ≤ 1 := by
      apply hflux c.subLabels
      simp only [LTree.strictSubSets, List.mem_flatMap]
      refine ⟨c, hc, ?_⟩
      cases c with
      | node cp cls ccs => simp [LTree.allSubSets]
    have hsplit : ∑ i ∈ c.subLabels, w i * inner ℝ (p i - q) (dir i) =
        (∑ i ∈ c.subLabels, w i * inner ℝ (p i - c.pos) (dir i)) +
          inner ℝ (c.pos - q) (flux w c.subLabels) := by
      rw [flux, inner_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [inner_smul_right]
      have hdecomp : p i - q = (p i - c.pos) + (c.pos - q) := by abel
      rw [hdecomp, inner_add_left]
      ring
    rw [hsplit]
    have hcs : inner ℝ (c.pos - q) (flux w c.subLabels) ≤ ‖c.pos - q‖ := by
      calc inner ℝ (c.pos - q) (flux w c.subLabels)
          ≤ ‖c.pos - q‖ * ‖flux w c.subLabels‖ := real_inner_le_norm _ _
        _ ≤ ‖c.pos - q‖ * 1 := mul_le_mul_of_nonneg_left htop (norm_nonneg _)
        _ = ‖c.pos - q‖ := mul_one _
    change ∑ i ∈ c.subLabels, w i * inner ℝ (p i - c.pos) (dir i) +
      inner ℝ (c.pos - q) (flux w c.subLabels) ≤ ‖c.pos - q‖ + c.length
    linarith

lemma ltree_calibration_bound (w : Fin 8 → ℝ) (p : Fin 8 → Plane) (t : LTree)
    (hbal : flux w Finset.univ = 0)
    (hsupp : ∀ i, inner ℝ (p i - c0) (dir i) = (1 + Real.sqrt 3) / 4)
    (hval : t.Valid p) (hcov : t.subLabels = Finset.univ)
    (hflux : ∀ S ∈ t.strictSubSets, ‖flux w S‖ ≤ 1) :
    (∑ i : Fin 8, w i) * ((1 + Real.sqrt 3) / 4) ≤ t.length := by
  have h1 := ltree_flow_bound w p t hval hflux
  rw [hcov] at h1
  have h2 : ∑ i : Fin 8, w i * inner ℝ (p i - t.pos) (dir i) =
      (∑ i : Fin 8, w i) * ((1 + Real.sqrt 3) / 4) := by
    have hterm : ∀ i : Fin 8, w i * inner ℝ (p i - t.pos) (dir i) =
        w i * ((1 + Real.sqrt 3) / 4) - w i * inner ℝ (t.pos - c0) (dir i) := by
      intro i
      have hsub : p i - t.pos = (p i - c0) - (t.pos - c0) := by abel
      rw [hsub, inner_sub_left, hsupp, mul_sub]
    calc ∑ i : Fin 8, w i * inner ℝ (p i - t.pos) (dir i)
        = ∑ i : Fin 8, (w i * ((1 + Real.sqrt 3) / 4) - w i * inner ℝ (t.pos - c0) (dir i)) :=
          Finset.sum_congr rfl fun i _ => hterm i
      _ = (∑ i : Fin 8, w i) * ((1 + Real.sqrt 3) / 4) -
            ∑ i : Fin 8, w i * inner ℝ (t.pos - c0) (dir i) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = (∑ i : Fin 8, w i) * ((1 + Real.sqrt 3) / 4) := by
          have hz : ∑ i : Fin 8, w i * inner ℝ (t.pos - c0) (dir i) = 0 := by
            have : ∑ i : Fin 8, w i * inner ℝ (t.pos - c0) (dir i) =
                inner ℝ (t.pos - c0) (flux w Finset.univ) := by
              rw [flux, inner_sum]
              apply Finset.sum_congr rfl
              intro i _
              rw [inner_smul_right]
            rw [this, hbal, inner_zero_right]
          rw [hz, sub_zero]
  linarith

/-!
## Rotation Symmetry + Z[sqrt 3] Integer Norm Checker
-/

def rotIdx (i : Fin 8) : Fin 8 :=
  match i.val with
  | 0 => 7 | 1 => 4 | 2 => 5 | 3 => 6
  | 4 => 3 | 5 => 0 | 6 => 1 | _ => 2

def invRotIdx (i : Fin 8) : Fin 8 :=
  match i.val with
  | 0 => 5 | 1 => 6 | 2 => 7 | 3 => 4
  | 4 => 1 | 5 => 2 | 6 => 3 | _ => 0

lemma rotIdx_inv (i : Fin 8) : rotIdx (invRotIdx i) = i := by
  fin_cases i <;> rfl

lemma invRotIdx_rot (i : Fin 8) : invRotIdx (rotIdx i) = i := by
  fin_cases i <;> rfl

def rotEquiv : Fin 8 ≃ Fin 8 where
  toFun := rotIdx
  invFun := invRotIdx
  left_inv := invRotIdx_rot
  right_inv := rotIdx_inv

noncomputable def rotPlane (v : Plane) : Plane := mkP (-(v 1)) (v 0)

lemma rotPlane_add (u v : Plane) : rotPlane (u + v) = rotPlane u + rotPlane v := by
  ext k; fin_cases k <;> simp [rotPlane, PiLp.add_apply]; ring

lemma rotPlane_smul (a : ℝ) (v : Plane) : rotPlane (a • v) = a • rotPlane v := by
  ext k; fin_cases k <;> simp [rotPlane, PiLp.smul_apply]

lemma rotPlane_zero : rotPlane 0 = 0 := by
  ext k; fin_cases k <;> simp [rotPlane]

lemma rotPlane_sum {ι : Type*} (S : Finset ι) (f : ι → Plane) :
    rotPlane (∑ i ∈ S, f i) = ∑ i ∈ S, rotPlane (f i) := by
  classical
  induction S using Finset.induction with
  | empty => simp [rotPlane_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, rotPlane_add, ih, Finset.sum_insert ha]

lemma norm_rotPlane (v : Plane) : ‖rotPlane v‖ = ‖v‖ := by
  have h1 : ‖rotPlane v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    simp [rotPlane]
    ring
  nlinarith [norm_nonneg (rotPlane v), norm_nonneg v]

lemma rotPlane_dir (i : Fin 8) : rotPlane (dir i) = dir (rotIdx i) := by
  fin_cases i <;> (ext k; fin_cases k <;> simp [rotPlane, dir, rotIdx])

def rotW (w : Fin 8 → ℝ) : Fin 8 → ℝ := fun i => w (invRotIdx i)

lemma flux_rotW (w : Fin 8 → ℝ) (S : Finset (Fin 8)) :
    flux (rotW w) S = rotPlane (flux w (S.map rotEquiv.symm.toEmbedding)) := by
  rw [flux, flux, rotPlane_sum]
  symm
  refine Finset.sum_map S rotEquiv.symm.toEmbedding _ |>.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  simp only [rotW, rotEquiv, Equiv.coe_fn_symm_mk, Equiv.toEmbedding_apply]
  rw [rotPlane_smul, rotPlane_dir, rotIdx_inv]

lemma norm_flux_rotW (w : Fin 8 → ℝ) (S : Finset (Fin 8)) :
    ‖flux (rotW w) S‖ = ‖flux w (S.map rotEquiv.symm.toEmbedding)‖ := by
  rw [flux_rotW, norm_rotPlane]

lemma sum_rotW (w : Fin 8 → ℝ) : ∑ i : Fin 8, rotW w i = ∑ i : Fin 8, w i := by
  exact Fintype.sum_equiv rotEquiv.symm (rotW w) w (fun _ => rfl)

lemma flux_rotW_univ (w : Fin 8 → ℝ) (h : flux w Finset.univ = 0) :
    flux (rotW w) Finset.univ = 0 := by
  rw [flux_rotW]
  have huniv : Finset.univ.map rotEquiv.symm.toEmbedding = Finset.univ := by
    ext x; simp
  rw [huniv, h, rotPlane_zero]

/-!
### Pure Integer Z[sqrt 3] Soundness Lemma
-/

def z3Le (A B M : ℤ) : Bool :=
  let d := M - A
  (decide (B ≤ 0) && decide (0 ≤ d)) ||
  (decide (0 ≤ B) && decide (0 ≤ d) && decide (3 * B * B ≤ d * d)) ||
  (decide (B < 0) && decide (d < 0) && decide (d * d ≤ 3 * B * B))

lemma z3Le_sound {A B M : ℤ} (h : z3Le A B M = true) :
    (A : ℝ) + (B : ℝ) * Real.sqrt 3 ≤ (M : ℝ) := by
  have hs3_pos : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [z3Le, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (⟨hB, hd⟩ | ⟨⟨hB, hd⟩, hsq⟩) | ⟨⟨hB, hd⟩, hsq⟩
  · have hBr : (B : ℝ) ≤ 0 := by exact_mod_cast hB
    have hdr : (0 : ℝ) ≤ (M : ℝ) - (A : ℝ) := by exact_mod_cast hd
    nlinarith
  · have hBr : (0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have hdr : (0 : ℝ) ≤ (M : ℝ) - (A : ℝ) := by exact_mod_cast hd
    have hsqr : 3 * (B : ℝ) * (B : ℝ) ≤ ((M : ℝ) - (A : ℝ)) * ((M : ℝ) - (A : ℝ)) := by
      exact_mod_cast hsq
    nlinarith [mul_nonneg hBr hs3_pos]
  · have hBr : (B : ℝ) < 0 := by exact_mod_cast hB
    have hdr : (M : ℝ) - (A : ℝ) < 0 := by exact_mod_cast hd
    have hsqr : ((M : ℝ) - (A : ℝ)) * ((M : ℝ) - (A : ℝ)) ≤ 3 * (B : ℝ) * (B : ℝ) := by
      exact_mod_cast hsq
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_lt hBr) hs3_pos]

abbrev Z3Vec := ℤ × ℤ × ℤ × ℤ

def bvOfPred (f : Fin 8 → Bool) : BitVec 8 :=
  BitVec.cons (f 7) <| BitVec.cons (f 6) <| BitVec.cons (f 5) <| BitVec.cons (f 4) <|
  BitVec.cons (f 3) <| BitVec.cons (f 2) <| BitVec.cons (f 1) <| BitVec.cons (f 0) 0#0

lemma bvOfPred_getLsbD (f : Fin 8 → Bool) (i : Fin 8) :
    (bvOfPred f).getLsbD i.val = f i := by
  fin_cases i <;> simp [bvOfPred, BitVec.getElem_cons]

def toBV (S : Finset (Fin 8)) : BitVec 8 :=
  bvOfPred fun i => decide (i ∈ S)

lemma toBV_getLsbD (S : Finset (Fin 8)) (i : Fin 8) :
    (toBV S).getLsbD i.val = decide (i ∈ S) :=
  bvOfPred_getLsbD _ i

def sumZ3Vec (tbl : Fin 8 → Z3Vec) (mask : BitVec 8) : Z3Vec :=
  (List.finRange 8).foldl (fun acc i =>
    if mask.getLsbD i.val then
      let v := tbl i
      (acc.1 + v.1, acc.2.1 + v.2.1, acc.2.2.1 + v.2.2.1, acc.2.2.2 + v.2.2.2)
    else acc) (0, 0, 0, 0)

def z3Good (tbl : Fin 8 → Z3Vec) (M : ℤ) (mask : BitVec 8) : Bool :=
  let v := sumZ3Vec tbl mask
  let px := v.1; let qx := v.2.1; let py := v.2.2.1; let qy := v.2.2.2
  let A := px * px + 3 * qx * qx + py * py + 3 * qy * qy
  let B := 2 * (px * qx + py * qy)
  z3Le A B M

lemma sumZ3Vec_spec (tbl : Fin 8 → Z3Vec) (S : Finset (Fin 8)) :
    let v := sumZ3Vec tbl (toBV S)
    (v.1 : ℝ) = ∑ i ∈ S, ((tbl i).1 : ℝ) ∧
    (v.2.1 : ℝ) = ∑ i ∈ S, ((tbl i).2.1 : ℝ) ∧
    (v.2.2.1 : ℝ) = ∑ i ∈ S, ((tbl i).2.2.1 : ℝ) ∧
    (v.2.2.2 : ℝ) = ∑ i ∈ S, ((tbl i).2.2.2 : ℝ) := by
  let step : Z3Vec → Fin 8 → Z3Vec := fun a i =>
    if (toBV S).getLsbD i.val then
      let t := tbl i
      (a.1 + t.1, a.2.1 + t.2.1, a.2.2.1 + t.2.2.1, a.2.2.2 + t.2.2.2)
    else a
  have hgen : ∀ (l : List (Fin 8)) (acc : Z3Vec),
      (l.foldl step acc).1 = acc.1 + (l.map fun i => if i ∈ S then (tbl i).1 else 0).sum ∧
      (l.foldl step acc).2.1 = acc.2.1 + (l.map fun i => if i ∈ S then (tbl i).2.1 else 0).sum ∧
      (l.foldl step acc).2.2.1 = acc.2.2.1 + (l.map fun i => if i ∈ S then (tbl i).2.2.1 else 0).sum ∧
      (l.foldl step acc).2.2.2 = acc.2.2.2 + (l.map fun i => if i ∈ S then (tbl i).2.2.2 else 0).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a tl ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      by_cases ha : a ∈ S
      · have hstep : step acc a = (acc.1 + (tbl a).1, acc.2.1 + (tbl a).2.1,
            acc.2.2.1 + (tbl a).2.2.1, acc.2.2.2 + (tbl a).2.2.2) := by
          simp [step, toBV_getLsbD, ha]
        rw [hstep]
        rcases ih (acc.1 + (tbl a).1, acc.2.1 + (tbl a).2.1,
          acc.2.2.1 + (tbl a).2.2.1, acc.2.2.2 + (tbl a).2.2.2) with ⟨h1, h2, h3, h4⟩
        dsimp only at h1 h2 h3 h4
        simp only [ha, ↓reduceIte]
        exact ⟨by omega, by omega, by omega, by omega⟩
      · have hstep : step acc a = acc := by
          dsimp only [step]
          rw [toBV_getLsbD, decide_eq_false ha]
          rfl
        rw [hstep]
        rcases ih acc with ⟨h1, h2, h3, h4⟩
        simp only [ha, ↓reduceIte]
        exact ⟨by omega, by omega, by omega, by omega⟩
  have h0 := hgen (List.finRange 8) (0, 0, 0, 0)
  have hsum : ∀ (g : Fin 8 → ℤ),
      (((List.finRange 8).map fun i => if i ∈ S then g i else 0).sum : ℝ) =
        ∑ i ∈ S, (g i : ℝ) := by
    intro g
    have h1 : ((List.finRange 8).map (fun i => if i ∈ S then g i else 0)).sum =
        ∑ i : Fin 8, (if i ∈ S then g i else 0) := by
      rw [Fin.sum_univ_def]
    rw [h1, Int.cast_sum]
    simp only [Int.cast_ite, Int.cast_zero, Finset.sum_ite_mem, Finset.univ_inter]
  rcases h0 with ⟨h1, h2, h3, h4⟩
  change (((List.finRange 8).foldl step (0, 0, 0, 0)).1 : ℝ) = _ ∧
    (((List.finRange 8).foldl step (0, 0, 0, 0)).2.1 : ℝ) = _ ∧
    (((List.finRange 8).foldl step (0, 0, 0, 0)).2.2.1 : ℝ) = _ ∧
    (((List.finRange 8).foldl step (0, 0, 0, 0)).2.2.2 : ℝ) = _
  rw [h1, h2, h3, h4]
  simp only [zero_add]
  exact ⟨hsum _, hsum _, hsum _, hsum _⟩

lemma z3Good_implies_norm_le {w : Fin 8 → ℝ} {tbl : Fin 8 → Z3Vec} {c : ℝ} {M : ℤ}
    (hc : 0 < c) (hM : (M : ℝ) = c ^ 2)
    (htbl0 : ∀ i : Fin 8, c * (w i • dir i) 0 = ((tbl i).1 : ℝ) + ((tbl i).2.1 : ℝ) * Real.sqrt 3)
    (htbl1 : ∀ i : Fin 8, c * (w i • dir i) 1 = ((tbl i).2.2.1 : ℝ) + ((tbl i).2.2.2 : ℝ) * Real.sqrt 3)
    (S : Finset (Fin 8)) (hgood : z3Good tbl M (toBV S) = true) :
    ‖flux w S‖ ≤ 1 := by
  have hz := z3Le_sound hgood
  rcases sumZ3Vec_spec tbl S with ⟨hpx, hqx, hpy, hqy⟩
  set v := sumZ3Vec tbl (toBV S)
  have hx : c * (flux w S) 0 = (v.1 : ℝ) + (v.2.1 : ℝ) * Real.sqrt 3 := by
    rw [flux, plane_sum_apply, Finset.mul_sum]
    simp_rw [htbl0, Finset.sum_add_distrib, ← Finset.sum_mul, ← hpx, ← hqx]
  have hy : c * (flux w S) 1 = (v.2.2.1 : ℝ) + (v.2.2.2 : ℝ) * Real.sqrt 3 := by
    rw [flux, plane_sum_apply, Finset.mul_sum]
    simp_rw [htbl1, Finset.sum_add_distrib, ← Finset.sum_mul, ← hpy, ← hqy]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnorm2 : c ^ 2 * ‖flux w S‖ ^ 2 ≤ c ^ 2 := by
    rw [norm_sq_eq]
    have hcalc : c ^ 2 * ((flux w S 0) ^ 2 + (flux w S 1) ^ 2) =
        (c * flux w S 0) ^ 2 + (c * flux w S 1) ^ 2 := by ring
    rw [hcalc, hx, hy]
    have hexp : ((v.1 : ℝ) + (v.2.1 : ℝ) * Real.sqrt 3) ^ 2 +
        ((v.2.2.1 : ℝ) + (v.2.2.2 : ℝ) * Real.sqrt 3) ^ 2 =
        ((v.1 : ℝ) * v.1 + 3 * v.2.1 * v.2.1 + v.2.2.1 * v.2.2.1 + 3 * v.2.2.2 * v.2.2.2) +
        2 * ((v.1 : ℝ) * v.2.1 + v.2.2.1 * v.2.2.2) * Real.sqrt 3 := by
      calc ((v.1 : ℝ) + (v.2.1 : ℝ) * Real.sqrt 3) ^ 2 +
            ((v.2.2.1 : ℝ) + (v.2.2.2 : ℝ) * Real.sqrt 3) ^ 2
          = ((v.1 : ℝ) * v.1 + v.2.2.1 * v.2.2.1) +
            ((v.2.1 : ℝ) * v.2.1 + v.2.2.2 * v.2.2.2) * Real.sqrt 3 ^ 2 +
            2 * ((v.1 : ℝ) * v.2.1 + v.2.2.1 * v.2.2.2) * Real.sqrt 3 := by ring
        _ = _ := by rw [hs3]; ring
    rw [hexp]
    have hz' : ((v.1 * v.1 + 3 * v.2.1 * v.2.1 + v.2.2.1 * v.2.2.1 + 3 * v.2.2.2 * v.2.2.2 : ℤ) : ℝ) +
        ((2 * (v.1 * v.2.1 + v.2.2.1 * v.2.2.2) : ℤ) : ℝ) * Real.sqrt 3 ≤ c ^ 2 := by
      simpa [hM] using hz
    push_cast at hz'
    exact hz'
  have hle1 : ‖flux w S‖ ^ 2 ≤ 1 := by nlinarith [sq_pos_of_pos hc]
  nlinarith [norm_nonneg (flux w S)]

/-!
### The 4 Base Weight Vectors and Their Exact Z[sqrt 3] Tables
-/

noncomputable def w0 (i : Fin 8) : ℝ :=
  match i.val with
  | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | _ => 0

def tbl0 (i : Fin 8) : Z3Vec :=
  match i.val with
  | 0 => (1, 0, 0, 1) | 1 => (1, 0, 0, -1)
  | 2 => (-1, 0, 0, -1) | 3 => (-1, 0, 0, 1)
  | _ => (0, 0, 0, 0)

noncomputable def w2 (i : Fin 8) : ℝ :=
  match i.val with
  | 0 => 1 | 2 => 1 | 4 => 1 | 6 => 1 | _ => 0

def tbl2 (i : Fin 8) : Z3Vec :=
  match i.val with
  | 0 => (1, 0, 0, 1) | 2 => (-1, 0, 0, -1)
  | 4 => (0, 1, 1, 0) | 6 => (0, -1, -1, 0)
  | _ => (0, 0, 0, 0)

noncomputable def w4 (i : Fin 8) : ℝ :=
  match i.val with
  | 0 => 1 / Real.sqrt 2
  | 1 => 1 / Real.sqrt 2
  | 3 => (Real.sqrt 6 - Real.sqrt 2) / 2
  | 5 => 1 / Real.sqrt 2
  | 6 => 1 / Real.sqrt 2
  | 7 => (Real.sqrt 6 - Real.sqrt 2) / 2
  | _ => 0

def tbl4 (i : Fin 8) : Z3Vec :=
  match i.val with
  | 0 => (1, 0, 0, 1)
  | 1 => (1, 0, 0, -1)
  | 3 => (1, -1, 3, -1)
  | 5 => (0, 1, -1, 0)
  | 6 => (0, -1, -1, 0)
  | 7 => (-3, 1, -1, 1)
  | _ => (0, 0, 0, 0)

noncomputable def w8 (i : Fin 8) : ℝ :=
  match i.val with
  | 0 => 1 / 2
  | 1 => 1 / 2
  | 4 => 1 / Real.sqrt 3
  | 5 => 1 / Real.sqrt 3
  | 6 => Real.sqrt 3 / 2
  | 7 => Real.sqrt 3 / 2
  | _ => 0

def tbl8 (i : Fin 8) : Z3Vec :=
  match i.val with
  | 0 => (3, 0, 0, 3)
  | 1 => (3, 0, 0, -3)
  | 4 => (6, 0, 0, 2)
  | 5 => (6, 0, 0, -2)
  | 6 => (-9, 0, 0, -3)
  | 7 => (-9, 0, 0, 3)
  | _ => (0, 0, 0, 0)

lemma sqrt6_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma w0_bal : flux w0 Finset.univ = 0 := by
  ext k; fin_cases k <;>
    simp [flux, Fin.sum_univ_eight, w0, dir, PiLp.add_apply]

lemma w2_bal : flux w2 Finset.univ = 0 := by
  ext k; fin_cases k <;>
    simp [flux, Fin.sum_univ_eight, w2, dir, PiLp.add_apply]

lemma w4_bal : flux w4 Finset.univ = 0 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  ext k; fin_cases k <;>
    simp [flux, Fin.sum_univ_eight, w4, dir, PiLp.add_apply, PiLp.smul_apply, sqrt6_eq] <;>
    field_simp [hs2ne] <;> nlinarith [hs2, hs3]

lemma w8_bal : flux w8 Finset.univ = 0 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  ext k; fin_cases k
  · simp [flux, Fin.sum_univ_eight, w8, dir, PiLp.add_apply, PiLp.smul_apply]
    field_simp [hs3ne]
    nlinarith [hs3]
  · simp [flux, Fin.sum_univ_eight, w8, dir, PiLp.add_apply, PiLp.smul_apply]

lemma w0_norm_le (S : Finset (Fin 8)) (h : z3Good tbl0 4 (toBV S) = true) :
    ‖flux w0 S‖ ≤ 1 := by
  refine z3Good_implies_norm_le (c := 2) (by norm_num) (by norm_num) ?_ ?_ S h
  · intro i; fin_cases i <;> simp [w0, dir, tbl0]
  · intro i; fin_cases i <;> simp [w0, dir, tbl0] <;> ring

lemma w2_norm_le (S : Finset (Fin 8)) (h : z3Good tbl2 4 (toBV S) = true) :
    ‖flux w2 S‖ ≤ 1 := by
  refine z3Good_implies_norm_le (c := 2) (by norm_num) (by norm_num) ?_ ?_ S h
  · intro i; fin_cases i <;> simp [w2, dir, tbl2] <;> ring
  · intro i; fin_cases i <;> simp [w2, dir, tbl2] <;> ring

lemma w4_norm_le (S : Finset (Fin 8)) (h : z3Good tbl4 8 (toBV S) = true) :
    ‖flux w4 S‖ ≤ 1 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2ne : Real.sqrt 2 ≠ 0 := ne_of_gt hs2pos
  refine z3Good_implies_norm_le (c := 2 * Real.sqrt 2) (by positivity)
    (by push_cast; ring_nf; rw [hs2]; ring) ?_ ?_ S h
  · intro i; fin_cases i <;>
      (simp [w4, dir, tbl4, PiLp.smul_apply, sqrt6_eq];
       try field_simp [hs2ne];
       try (ring_nf; try rw [hs2]; try ring_nf; try rw [hs3]; ring))
  · intro i; fin_cases i <;>
      (simp [w4, dir, tbl4, PiLp.smul_apply, sqrt6_eq];
       try field_simp [hs2ne];
       try (ring_nf; try rw [hs2]; try ring_nf; try rw [hs3]; ring))

lemma w8_norm_le (S : Finset (Fin 8)) (h : z3Good tbl8 144 (toBV S) = true) :
    ‖flux w8 S‖ ≤ 1 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3ne : Real.sqrt 3 ≠ 0 := ne_of_gt hs3pos
  refine z3Good_implies_norm_le (c := 12) (by norm_num) (by norm_num) ?_ ?_ S h
  · intro i; fin_cases i <;>
      simp [w8, dir, tbl8, PiLp.smul_apply] <;>
      field_simp [hs3ne] <;> nlinarith [hs3]
  · intro i; fin_cases i <;>
      simp [w8, dir, tbl8, PiLp.smul_apply] <;>
      field_simp [hs3ne] <;> nlinarith [hs3]

/-!
### Lower Bounds on the 4 Base Sums
-/

lemma target_le_w0_sum :
    Real.sqrt 2 + Real.sqrt 6 / 2 ≤ (∑ i : Fin 8, w0 i) * ((1 + Real.sqrt 3) / 4) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs2_lt : Real.sqrt 2 < 1.415 := by nlinarith [Real.sqrt_nonneg 2]
  have hs6_lt : Real.sqrt 6 < 2.45 := by nlinarith [Real.sqrt_nonneg 6]
  have hs3_gt : 1.732 < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  simp [Fin.sum_univ_eight, w0]
  linarith

lemma target_le_w2_sum :
    Real.sqrt 2 + Real.sqrt 6 / 2 ≤ (∑ i : Fin 8, w2 i) * ((1 + Real.sqrt 3) / 4) := by
  have h : ∑ i : Fin 8, w2 i = ∑ i : Fin 8, w0 i := by
    simp [Fin.sum_univ_eight, w2, w0]
  rw [h]; exact target_le_w0_sum

lemma target_le_w4_sum :
    Real.sqrt 2 + Real.sqrt 6 / 2 ≤ (∑ i : Fin 8, w4 i) * ((1 + Real.sqrt 3) / 4) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have heq : (∑ i : Fin 8, w4 i) * ((1 + Real.sqrt 3) / 4) = Real.sqrt 2 + Real.sqrt 6 / 2 := by
    simp [Fin.sum_univ_eight, w4, sqrt6_eq]
    field_simp [hs2ne]
    ring_nf
    rw [hs2, hs3]
    ring
  linarith

lemma target_le_w8_sum :
    Real.sqrt 2 + Real.sqrt 6 / 2 ≤ (∑ i : Fin 8, w8 i) * ((1 + Real.sqrt 3) / 4) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs3ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs2_lt : Real.sqrt 2 < 1.415 := by nlinarith [Real.sqrt_nonneg 2]
  have hs6_lt : Real.sqrt 6 < 2.45 := by nlinarith [Real.sqrt_nonneg 6]
  have hs3_gt : 1.732 < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have heq : (∑ i : Fin 8, w8 i) * ((1 + Real.sqrt 3) / 4) = 3 / 2 + 2 * Real.sqrt 3 / 3 := by
    simp [Fin.sum_univ_eight, w8]
    field_simp [hs3ne]
    have hs3_3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hs3]
    nlinarith [hs3, hs3_3]
  rw [heq]
  linarith

/-!
### The 12 Calibrations and Decidable Laminar Incompatibility
-/

def invRotBV (m : BitVec 8) : BitVec 8 :=
  bvOfPred fun i => m.getLsbD (rotIdx i).val

lemma toBV_map_symm (S : Finset (Fin 8)) :
    toBV (S.map rotEquiv.symm.toEmbedding) = invRotBV (toBV S) := by
  ext i hi
  let fi : Fin 8 := ⟨i, hi⟩
  change (toBV (S.map rotEquiv.symm.toEmbedding)).getLsbD fi.val =
    (invRotBV (toBV S)).getLsbD fi.val
  rw [toBV_getLsbD, invRotBV, bvOfPred_getLsbD, toBV_getLsbD]
  simp only [Finset.mem_map, rotEquiv, Equiv.coe_fn_symm_mk, Equiv.toEmbedding_apply]
  refine decide_eq_decide.mpr ?_
  constructor
  · rintro ⟨a, ha, hfa⟩
    have : a = rotIdx fi := by
      have := congrArg rotIdx hfa
      simpa [rotIdx_inv] using this
    rwa [← this]
  · intro h
    exact ⟨rotIdx fi, h, invRotIdx_rot fi⟩

lemma invRotBV_not (m : BitVec 8) : invRotBV (~~~m) = ~~~invRotBV m := by
  ext i
  have hi : i < 8 := by omega
  let fi : Fin 8 := ⟨i, hi⟩
  change (invRotBV (~~~m)).getLsbD fi.val = (~~~invRotBV m).getLsbD fi.val
  simp only [invRotBV, bvOfPred_getLsbD, BitVec.getLsbD_not, fi.isLt, (rotIdx fi).isLt,
    decide_true, Bool.true_and]

noncomputable def calW (k : Fin 12) : Fin 8 → ℝ :=
  match k.val with
  | 0 => w0
  | 1 => rotW w0
  | 2 => w2
  | 3 => rotW w2
  | 4 => w4
  | 5 => rotW w4
  | 6 => rotW (rotW w4)
  | 7 => rotW (rotW (rotW w4))
  | 8 => w8
  | 9 => rotW w8
  | 10 => rotW (rotW w8)
  | _ => rotW (rotW (rotW w8))

def calGood (k : Fin 12) (m : BitVec 8) : Bool :=
  match k.val with
  | 0 => z3Good tbl0 4 m
  | 1 => z3Good tbl0 4 (invRotBV m)
  | 2 => z3Good tbl2 4 m
  | 3 => z3Good tbl2 4 (invRotBV m)
  | 4 => z3Good tbl4 8 m
  | 5 => z3Good tbl4 8 (invRotBV m)
  | 6 => z3Good tbl4 8 (invRotBV (invRotBV m))
  | 7 => z3Good tbl4 8 (invRotBV (invRotBV (invRotBV m)))
  | 8 => z3Good tbl8 144 m
  | 9 => z3Good tbl8 144 (invRotBV m)
  | 10 => z3Good tbl8 144 (invRotBV (invRotBV m))
  | _ => z3Good tbl8 144 (invRotBV (invRotBV (invRotBV m)))

lemma calW_bal (k : Fin 12) : flux (calW k) Finset.univ = 0 := by
  fin_cases k <;> simp only [calW]
  · exact w0_bal
  · exact flux_rotW_univ _ w0_bal
  · exact w2_bal
  · exact flux_rotW_univ _ w2_bal
  · exact w4_bal
  · exact flux_rotW_univ _ w4_bal
  · exact flux_rotW_univ _ (flux_rotW_univ _ w4_bal)
  · exact flux_rotW_univ _ (flux_rotW_univ _ (flux_rotW_univ _ w4_bal))
  · exact w8_bal
  · exact flux_rotW_univ _ w8_bal
  · exact flux_rotW_univ _ (flux_rotW_univ _ w8_bal)
  · exact flux_rotW_univ _ (flux_rotW_univ _ (flux_rotW_univ _ w8_bal))

lemma target_le_calW_sum (k : Fin 12) :
    Real.sqrt 2 + Real.sqrt 6 / 2 ≤ (∑ i : Fin 8, calW k i) * ((1 + Real.sqrt 3) / 4) := by
  fin_cases k <;> simp only [calW, sum_rotW]
  · exact target_le_w0_sum
  · exact target_le_w0_sum
  · exact target_le_w2_sum
  · exact target_le_w2_sum
  · exact target_le_w4_sum
  · exact target_le_w4_sum
  · exact target_le_w4_sum
  · exact target_le_w4_sum
  · exact target_le_w8_sum
  · exact target_le_w8_sum
  · exact target_le_w8_sum
  · exact target_le_w8_sum

lemma calGood_implies_norm_le (k : Fin 12) (S : Finset (Fin 8))
    (h : calGood k (toBV S) = true) : ‖flux (calW k) S‖ ≤ 1 := by
  fin_cases k <;> simp only [calW, calGood] at h ⊢
  · exact w0_norm_le S h
  · rw [norm_flux_rotW]; exact w0_norm_le _ (by simpa [toBV_map_symm] using h)
  · exact w2_norm_le S h
  · rw [norm_flux_rotW]; exact w2_norm_le _ (by simpa [toBV_map_symm] using h)
  · exact w4_norm_le S h
  · rw [norm_flux_rotW]; exact w4_norm_le _ (by simpa [toBV_map_symm] using h)
  · rw [norm_flux_rotW, norm_flux_rotW]
    exact w4_norm_le _ (by simpa [toBV_map_symm] using h)
  · rw [norm_flux_rotW, norm_flux_rotW, norm_flux_rotW]
    exact w4_norm_le _ (by simpa [toBV_map_symm] using h)
  · exact w8_norm_le S h
  · rw [norm_flux_rotW]; exact w8_norm_le _ (by simpa [toBV_map_symm] using h)
  · rw [norm_flux_rotW, norm_flux_rotW]
    exact w8_norm_le _ (by simpa [toBV_map_symm] using h)
  · rw [norm_flux_rotW, norm_flux_rotW, norm_flux_rotW]
    exact w8_norm_le _ (by simpa [toBV_map_symm] using h)

/-!
### Algebraic Complementation + Pure Boolean Laminar Incompatibility via `decide`
-/

lemma sumZ3Vec_add_not (tbl : Fin 8 → Z3Vec) (m : BitVec 8) :
    (sumZ3Vec tbl m).1 + (sumZ3Vec tbl (~~~m)).1 = (sumZ3Vec tbl 255#8).1 ∧
    (sumZ3Vec tbl m).2.1 + (sumZ3Vec tbl (~~~m)).2.1 = (sumZ3Vec tbl 255#8).2.1 ∧
    (sumZ3Vec tbl m).2.2.1 + (sumZ3Vec tbl (~~~m)).2.2.1 = (sumZ3Vec tbl 255#8).2.2.1 ∧
    (sumZ3Vec tbl m).2.2.2 + (sumZ3Vec tbl (~~~m)).2.2.2 = (sumZ3Vec tbl 255#8).2.2.2 := by
  let step : BitVec 8 → Z3Vec → Fin 8 → Z3Vec := fun mask a i =>
    if mask.getLsbD i.val then
      let t := tbl i
      (a.1 + t.1, a.2.1 + t.2.1, a.2.2.1 + t.2.2.1, a.2.2.2 + t.2.2.2)
    else a
  have hgen : ∀ (l : List (Fin 8)) (a1 a2 atot : Z3Vec),
      a1.1 + a2.1 = atot.1 → a1.2.1 + a2.2.1 = atot.2.1 →
      a1.2.2.1 + a2.2.2.1 = atot.2.2.1 → a1.2.2.2 + a2.2.2.2 = atot.2.2.2 →
      (l.foldl (step m) a1).1 + (l.foldl (step (~~~m)) a2).1 = (l.foldl (step 255#8) atot).1 ∧
      (l.foldl (step m) a1).2.1 + (l.foldl (step (~~~m)) a2).2.1 = (l.foldl (step 255#8) atot).2.1 ∧
      (l.foldl (step m) a1).2.2.1 + (l.foldl (step (~~~m)) a2).2.2.1 = (l.foldl (step 255#8) atot).2.2.1 ∧
      (l.foldl (step m) a1).2.2.2 + (l.foldl (step (~~~m)) a2).2.2.2 = (l.foldl (step 255#8) atot).2.2.2 := by
    intro l
    induction l with
    | nil => intro a1 a2 atot h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
    | cons i tl ih =>
      intro a1 a2 atot h1 h2 h3 h4
      have htot : (255#8 : BitVec 8).getLsbD i.val = true := by
        fin_cases i <;> decide
      have hnot : (~~~m).getLsbD i.val = !(m.getLsbD i.val) := by
        simp [i.isLt]
      simp only [List.foldl_cons]
      have hst : step 255#8 atot i = (atot.1 + (tbl i).1, atot.2.1 + (tbl i).2.1,
          atot.2.2.1 + (tbl i).2.2.1, atot.2.2.2 + (tbl i).2.2.2) := by
        dsimp only [step]; rw [htot]; rfl
      rw [hst]
      cases hm : m.getLsbD i.val
      · have hs1 : step m a1 i = a1 := by dsimp only [step]; rw [hm]; rfl
        have hs2 : step (~~~m) a2 i = (a2.1 + (tbl i).1, a2.2.1 + (tbl i).2.1,
            a2.2.2.1 + (tbl i).2.2.1, a2.2.2.2 + (tbl i).2.2.2) := by
          dsimp only [step]; rw [hnot, hm]; rfl
        rw [hs1, hs2]
        exact ih _ _ _ (by dsimp only; omega) (by dsimp only; omega)
          (by dsimp only; omega) (by dsimp only; omega)
      · have hs1 : step m a1 i = (a1.1 + (tbl i).1, a1.2.1 + (tbl i).2.1,
            a1.2.2.1 + (tbl i).2.2.1, a1.2.2.2 + (tbl i).2.2.2) := by
          dsimp only [step]; rw [hm]; rfl
        have hs2 : step (~~~m) a2 i = a2 := by dsimp only [step]; rw [hnot, hm]; rfl
        rw [hs1, hs2]
        exact ih _ _ _ (by dsimp only; omega) (by dsimp only; omega)
          (by dsimp only; omega) (by dsimp only; omega)
  exact hgen (List.finRange 8) (0, 0, 0, 0) (0, 0, 0, 0) (0, 0, 0, 0) rfl rfl rfl rfl

lemma z3Good_not {tbl : Fin 8 → Z3Vec} {M : ℤ}
    (htot : sumZ3Vec tbl 255#8 = (0, 0, 0, 0)) (m : BitVec 8) :
    z3Good tbl M (~~~m) = z3Good tbl M m := by
  have h := sumZ3Vec_add_not tbl m
  rw [htot] at h
  dsimp only at h
  rcases h with ⟨ha, hb, hc, hd⟩
  dsimp only [z3Good]
  have h1 : (sumZ3Vec tbl (~~~m)).1 = -(sumZ3Vec tbl m).1 := by omega
  have h2 : (sumZ3Vec tbl (~~~m)).2.1 = -(sumZ3Vec tbl m).2.1 := by omega
  have h3 : (sumZ3Vec tbl (~~~m)).2.2.1 = -(sumZ3Vec tbl m).2.2.1 := by omega
  have h4 : (sumZ3Vec tbl (~~~m)).2.2.2 = -(sumZ3Vec tbl m).2.2.2 := by omega
  rw [h1, h2, h3, h4]
  congr 1 <;> ring

lemma calGood_not (k : Fin 12) (m : BitVec 8) : calGood k (~~~m) = calGood k m := by
  have ht0 : sumZ3Vec tbl0 255#8 = (0, 0, 0, 0) := by decide
  have ht2 : sumZ3Vec tbl2 255#8 = (0, 0, 0, 0) := by decide
  have ht4 : sumZ3Vec tbl4 255#8 = (0, 0, 0, 0) := by decide
  have ht8 : sumZ3Vec tbl8 255#8 = (0, 0, 0, 0) := by decide
  fin_cases k <;> simp only [calGood, invRotBV_not]
  · exact z3Good_not ht0 _
  · exact z3Good_not ht0 _
  · exact z3Good_not ht2 _
  · exact z3Good_not ht2 _
  · exact z3Good_not ht4 _
  · exact z3Good_not ht4 _
  · exact z3Good_not ht4 _
  · exact z3Good_not ht4 _
  · exact z3Good_not ht8 _
  · exact z3Good_not ht8 _
  · exact z3Good_not ht8 _
  · exact z3Good_not ht8 _

def compatBV (a b : BitVec 8) : Bool :=
  ((a &&& b) == 0#8) || ((a &&& b) == a) || ((a &&& b) == b) || ((a ||| b) == 255#8)

lemma bv_not_and_eq_zero_iff (a b : BitVec 8) : (~~~a &&& b = 0#8) ↔ (a &&& b = b) := by
  constructor <;> intro h <;> ext i hi <;>
    have hbit := congrArg (fun v : BitVec 8 => v[i]) h <;>
    simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero] at hbit ⊢
  · cases ha : a[i] <;> cases hb : b[i] <;> simp_all
  · cases ha : a[i] <;> cases hb : b[i] <;> simp_all

lemma bv_not_and_eq_self_iff (a b : BitVec 8) : (~~~a &&& b = ~~~a) ↔ (a ||| b = 255#8) := by
  have h255_eq : (255#8 : BitVec 8) = ~~~(0#8 : BitVec 8) := by decide
  rw [h255_eq]
  constructor <;> intro h <;> ext i hi <;>
    have hbit := congrArg (fun v : BitVec 8 => v[i]) h <;>
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not,
      BitVec.getElem_zero] at hbit ⊢
  · cases ha : a[i] <;> cases hb : b[i] <;> simp_all
  · cases ha : a[i] <;> cases hb : b[i] <;> simp_all

lemma bv_not_and_eq_right_iff (a b : BitVec 8) : (~~~a &&& b = b) ↔ (a &&& b = 0#8) := by
  have := bv_not_and_eq_zero_iff (~~~a) b
  simpa using this.symm

lemma bv_not_or_eq_all_iff (a b : BitVec 8) : (~~~a ||| b = 255#8) ↔ (a &&& b = a) := by
  have := bv_not_and_eq_self_iff (~~~a) b
  simpa using this.symm

lemma compatBV_not_left (a b : BitVec 8) : compatBV (~~~a) b = compatBV a b := by
  apply Bool.eq_iff_iff.mpr
  simp only [compatBV, Bool.or_eq_true, beq_iff_eq,
    bv_not_and_eq_zero_iff, bv_not_and_eq_self_iff,
    bv_not_and_eq_right_iff, bv_not_or_eq_all_iff]
  tauto

lemma compatBV_symm (a b : BitVec 8) : compatBV a b = compatBV b a := by
  apply Bool.eq_iff_iff.mpr
  simp only [compatBV, Bool.or_eq_true, beq_iff_eq, BitVec.and_comm, BitVec.or_comm]
  tauto

lemma compatBV_not_right (a b : BitVec 8) : compatBV a (~~~b) = compatBV a b := by
  rw [compatBV_symm, compatBV_not_left, compatBV_symm]

def canonBV (a : BitVec 8) : BitVec 8 :=
  if a.getLsbD 0 then a else ~~~a

lemma compatBV_canon (a b : BitVec 8) : compatBV (canonBV a) (canonBV b) = compatBV a b := by
  unfold canonBV
  split_ifs <;> simp [compatBV_not_left, compatBV_not_right]

lemma calGood_canon (k : Fin 12) (m : BitVec 8) : calGood k (canonBV m) = calGood k m := by
  unfold canonBV
  split_ifs
  · rfl
  · exact calGood_not k m

lemma canonBV_lsb0 (m : BitVec 8) : (canonBV m).getLsbD 0 = true := by
  unfold canonBV
  cases hm : m.getLsbD 0
  · rw [if_neg (by simp), BitVec.getLsbD_not, hm]; decide
  · simp [hm]

def badCanonList (k : Fin 12) : List (BitVec 8) :=
  ((List.range 256).map (BitVec.ofNat 8)).filter fun m => m.getLsbD 0 && !(calGood k m)

def laminarCheck : Bool :=
  (badCanonList 0).all fun m0 =>
    ((badCanonList 1).filter (compatBV m0)).all fun m1 =>
      ((badCanonList 2).filter fun m2 => compatBV m0 m2 && compatBV m1 m2).all fun m2 =>
        ((badCanonList 3).filter fun m3 =>
          compatBV m0 m3 && compatBV m1 m3 && compatBV m2 m3).all fun m3 =>
          let rems := ([4, 5, 6, 7, 8, 9, 10, 11] : List (Fin 12)).map fun k =>
            (badCanonList k).filter fun m =>
              compatBV m0 m && compatBV m1 m && compatBV m2 m && compatBV m3 m
          rems.any List.isEmpty ||
          rems.any fun r1 => rems.any fun r2 =>
            r1.all fun x => r2.all fun y => !compatBV x y

lemma laminarCheck_eq_true : laminarCheck = true := by decide

lemma mem_badCanonList {k : Fin 12} {m : BitVec 8}
    (hbad : calGood k m = false) : canonBV m ∈ badCanonList k := by
  simp only [badCanonList, List.mem_filter, List.mem_map, List.mem_range,
    Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨⟨(canonBV m).toNat, (canonBV m).isLt, by simp⟩,
    canonBV_lsb0 m, ?_⟩
  rw [calGood_canon, hbad]

lemma compatBV_of_laminar {A B : Finset (Fin 8)}
    (h : A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) : compatBV (toBV A) (toBV B) = true := by
  simp only [compatBV, Bool.or_eq_true, beq_iff_eq]
  rcases h with hAB | hBA | hdisj
  · left; left; right
    ext i hi
    let fi : Fin 8 := ⟨i, hi⟩
    change ((toBV A) &&& (toBV B)).getLsbD fi.val = (toBV A).getLsbD fi.val
    rw [BitVec.getLsbD_and, toBV_getLsbD, toBV_getLsbD]
    by_cases hA : fi ∈ A
    · simp [hA, hAB hA]
    · simp [hA]
  · left; right
    ext i hi
    let fi : Fin 8 := ⟨i, hi⟩
    change ((toBV A) &&& (toBV B)).getLsbD fi.val = (toBV B).getLsbD fi.val
    rw [BitVec.getLsbD_and, toBV_getLsbD, toBV_getLsbD]
    by_cases hB : fi ∈ B
    · simp [hB, hBA hB]
    · simp [hB]
  · left; left; left
    ext i hi
    let fi : Fin 8 := ⟨i, hi⟩
    change ((toBV A) &&& (toBV B)).getLsbD fi.val = (0#8).getLsbD fi.val
    rw [BitVec.getLsbD_and, toBV_getLsbD, toBV_getLsbD]
    by_cases hA : fi ∈ A
    · have hB : fi ∉ B := Finset.disjoint_left.mp hdisj hA
      simp [hA, hB]
    · simp [hA]

lemma exists_good_calibration {t : LTree} {p : Fin 8 → Plane} (hval : t.Valid p) :
    ∃ k : Fin 12, ∀ S ∈ t.strictSubSets, ‖flux (calW k) S‖ ≤ 1 := by
  by_contra hnone
  push Not at hnone
  have hbad : ∀ k : Fin 12, ∃ S ∈ t.strictSubSets, calGood k (toBV S) = false := by
    intro k
    obtain ⟨S, hS, hgt⟩ := hnone k
    refine ⟨S, hS, ?_⟩
    cases hcg : calGood k (toBV S)
    · rfl
    · exfalso; linarith [calGood_implies_norm_le k S hcg]
  choose S hSmem hSbad using hbad
  let M : Fin 12 → BitVec 8 := fun k => canonBV (toBV (S k))
  have hMmem : ∀ k : Fin 12, M k ∈ badCanonList k := fun k => mem_badCanonList (hSbad k)
  have hMcomp : ∀ i j : Fin 12, compatBV (M i) (M j) = true := by
    intro i j
    dsimp only [M]
    rw [compatBV_canon]
    exact compatBV_of_laminar (strictSubSets_laminar hval (hSmem i) (hSmem j))
  have hchk := laminarCheck_eq_true
  simp only [laminarCheck, List.all_eq_true] at hchk
  have h0 := hchk (M 0) (hMmem 0)
  have h1 := h0 (M 1) (List.mem_filter.mpr ⟨hMmem 1, hMcomp 0 1⟩)
  have h2 := h1 (M 2) (List.mem_filter.mpr ⟨hMmem 2, by simp [hMcomp 0 2, hMcomp 1 2]⟩)
  have h3 := h2 (M 3) (List.mem_filter.mpr ⟨hMmem 3, by
    simp [hMcomp 0 3, hMcomp 1 3, hMcomp 2 3]⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_map] at h3
  have hM_in_rem : ∀ k : Fin 12,
      M k ∈ (badCanonList k).filter (fun m =>
        compatBV (M 0) m && compatBV (M 1) m && compatBV (M 2) m && compatBV (M 3) m) := by
    intro k
    exact List.mem_filter.mpr ⟨hMmem k, by
      simp [hMcomp 0 k, hMcomp 1 k, hMcomp 2 k, hMcomp 3 k]⟩
  rcases h3 with ⟨r, ⟨k, _, rfl⟩, hempty⟩ | ⟨r1, ⟨k1, _, rfl⟩, r2, ⟨k2, _, rfl⟩, hdisj⟩
  · have hmem := hM_in_rem k
    cases hlist : (badCanonList k).filter (fun m =>
        compatBV (M 0) m && compatBV (M 1) m && compatBV (M 2) m && compatBV (M 3) m) with
    | nil => rw [hlist] at hmem; cases hmem
    | cons _ _ => rw [hlist] at hempty; simp at hempty
  · simp only [List.all_eq_true, Bool.not_eq_true'] at hdisj
    have hcontra := hdisj (M k1) (hM_in_rem k1) (M k2) (hM_in_rem k2)
    rw [hMcomp k1 k2] at hcontra
    cases hcontra

theorem ltree_main_bound {p : Fin 8 → Plane} {t : LTree}
    (hsupp : ∀ i, inner ℝ (p i - c0) (dir i) = (1 + Real.sqrt 3) / 4)
    (hval : t.Valid p) (hcov : t.subLabels = Finset.univ) :
    Real.sqrt 2 + Real.sqrt 6 / 2 ≤ t.length := by
  obtain ⟨k, hk⟩ := exists_good_calibration hval
  exact le_trans (target_le_calW_sum k)
    (ltree_calibration_bound (calW k) p t (calW_bal k) hsupp hval hcov hk)

/-!
## Module 3: Connected Countable Curve Family -> LTree of Length <= totalLength + eps
-/

section CurveTree

variable (curves : ℕ → Arc)

noncomputable def rad (ε : ℝ) (i : ℕ) : ℝ := ε / (32 * (2 : ℝ) ^ i)

lemma rad_pos {ε : ℝ} (hε : 0 < ε) (i : ℕ) : 0 < rad ε i := by
  unfold rad; positivity

lemma sum_half_pow (N : ℕ) :
    ∑ i ∈ Finset.range N, ((1 / 2 : ℝ) ^ i) = 2 - 2 * ((1 / 2 : ℝ) ^ N) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

lemma sum_rad_le {ε : ℝ} (hε : 0 < ε) (s : Finset ℕ) :
    ∑ i ∈ s, rad ε i ≤ ε / 16 := by
  let N := s.sup id + 1
  have hsub : s ⊆ Finset.range N := by
    intro i hi
    rw [Finset.mem_range]
    have hle : i ≤ s.sup id := Finset.le_sup (f := id) hi
    omega
  have h1 : ∑ i ∈ s, rad ε i ≤ ∑ i ∈ Finset.range N, rad ε i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => le_of_lt (rad_pos hε i)
  have h2 : ∑ i ∈ Finset.range N, rad ε i =
      (ε / 32) * ∑ i ∈ Finset.range N, ((1 / 2 : ℝ) ^ i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold rad
    rw [one_div, inv_pow]
    ring
  have h3 : ∑ i ∈ Finset.range N, ((1 / 2 : ℝ) ^ i) ≤ 2 := by
    rw [sum_half_pow]
    have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
    linarith
  nlinarith

def Near (ε : ℝ) (i j : ℕ) : Prop :=
  ∃ t1 t2 : Set.Icc (0 : ℝ) 1, ‖curves i t1 - curves j t2‖ < rad ε i + rad ε j

lemma near_symm {ε : ℝ} {i j : ℕ} (h : Near curves ε i j) : Near curves ε j i := by
  rcases h with ⟨t1, t2, hd⟩
  refine ⟨t2, t1, ?_⟩
  rw [norm_sub_rev, add_comm]
  exact hd

lemma near_connected (hconn : IsConnected (⋃ i, Set.range (curves i)))
    {ε : ℝ} (hε : 0 < ε) (i0 j0 : ℕ) :
    Relation.ReflTransGen (Near curves ε) i0 j0 := by
  by_contra hnot
  let C : Set ℕ := {i | Relation.ReflTransGen (Near curves ε) i0 i}
  let U : Set Plane := ⋃ i ∈ C, ⋃ t, Metric.ball (curves i t) (rad ε i)
  let V : Set Plane := ⋃ i ∈ Cᶜ, ⋃ t, Metric.ball (curves i t) (rad ε i)
  let S : Set Plane := ⋃ i, Set.range (curves i)
  have hU : IsOpen U := isOpen_biUnion fun i _ => isOpen_iUnion fun t => Metric.isOpen_ball
  have hV : IsOpen V := isOpen_biUnion fun i _ => isOpen_iUnion fun t => Metric.isOpen_ball
  have hsub : S ⊆ U ∪ V := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨i, t, rfl⟩
    by_cases hi : i ∈ C
    · left
      exact Set.mem_biUnion hi (Set.mem_iUnion.mpr ⟨t, Metric.mem_ball_self (rad_pos hε i)⟩)
    · right
      exact Set.mem_biUnion hi (Set.mem_iUnion.mpr ⟨t, Metric.mem_ball_self (rad_pos hε i)⟩)
  let t0 : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  have hSU : (S ∩ U).Nonempty := by
    refine ⟨curves i0 t0, Set.mem_iUnion.mpr ⟨i0, t0, rfl⟩, ?_⟩
    exact Set.mem_biUnion Relation.ReflTransGen.refl
      (Set.mem_iUnion.mpr ⟨t0, Metric.mem_ball_self (rad_pos hε i0)⟩)
  have hSV : (S ∩ V).Nonempty := by
    refine ⟨curves j0 t0, Set.mem_iUnion.mpr ⟨j0, t0, rfl⟩, ?_⟩
    exact Set.mem_biUnion hnot
      (Set.mem_iUnion.mpr ⟨t0, Metric.mem_ball_self (rad_pos hε j0)⟩)
  obtain ⟨x, _, hxU, hxV⟩ := hconn.2 U V hU hV hsub hSU hSV
  rcases Set.mem_iUnion₂.mp hxU with ⟨i, hiC, hxU'⟩
  rcases Set.mem_iUnion.mp hxU' with ⟨t1, hball1⟩
  rcases Set.mem_iUnion₂.mp hxV with ⟨j, hjC, hxV'⟩
  rcases Set.mem_iUnion.mp hxV' with ⟨t2, hball2⟩
  have hdist : ‖curves i t1 - curves j t2‖ < rad ε i + rad ε j := by
    rw [← dist_eq_norm]
    calc dist (curves i t1) (curves j t2)
        ≤ dist (curves i t1) x + dist x (curves j t2) := dist_triangle _ _ _
      _ = dist x (curves i t1) + dist x (curves j t2) := by rw [dist_comm]
      _ < rad ε i + rad ε j := add_lt_add (Metric.mem_ball.mp hball1) (Metric.mem_ball.mp hball2)
  have hj_in : j ∈ C := Relation.ReflTransGen.tail hiC ⟨t1, t2, hdist⟩
  exact hjC hj_in

/-!
### Simple Paths in a Symmetric Graph
-/

inductive GPath (R : ℕ → ℕ → Prop) : ℕ → ℕ → List ℕ → Prop where
  | single (a : ℕ) : GPath R a a [a]
  | cons {a b c : ℕ} {l : List ℕ} : R a b → GPath R b c l → GPath R a c (a :: l)

lemma gpath_last_mem {R : ℕ → ℕ → Prop} {a c : ℕ} {l : List ℕ} (h : GPath R a c l) : c ∈ l := by
  induction h with
  | single a => simp
  | cons _ _ ih => simp [ih]

lemma gpath_of_reflTransGen {R : ℕ → ℕ → Prop} {a c : ℕ}
    (h : Relation.ReflTransGen R a c) : ∃ l, GPath R a c l := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[c], .single c⟩
  | head hab _ ih =>
    rcases ih with ⟨l, hl⟩
    exact ⟨_ :: l, .cons hab hl⟩

lemma gpath_drop_to {R : ℕ → ℕ → Prop} {a c x : ℕ} {l : List ℕ}
    (h : GPath R a c l) (hx : x ∈ l) :
    ∃ l', GPath R x c l' ∧ (∀ y ∈ l', y ∈ l) ∧ (l.Nodup → l'.Nodup) := by
  induction h with
  | single a =>
    have hxa : x = a := by simpa using hx
    subst hxa
    exact ⟨[x], .single x, fun _ hy => hy, fun hn => hn⟩
  | @cons a b c tl hab hbc ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hxtl
    · exact ⟨x :: tl, .cons hab hbc, fun _ hy => hy, fun hn => hn⟩
    · obtain ⟨l', hl', hsub, hnd⟩ := ih hxtl
      exact ⟨l', hl', fun y hy => List.mem_cons_of_mem a (hsub y hy),
        fun hn => hnd (List.nodup_cons.mp hn).2⟩

lemma gpath_nodup {R : ℕ → ℕ → Prop} {a c : ℕ} {l : List ℕ} (h : GPath R a c l) :
    ∃ l', GPath R a c l' ∧ l'.Nodup ∧ ∀ y ∈ l', y ∈ l := by
  induction h with
  | single a => exact ⟨[a], .single a, List.nodup_singleton a, fun _ hy => hy⟩
  | @cons a b c tl hab hbc ih =>
    obtain ⟨l', hl', hnd, hsub⟩ := ih
    by_cases ha : a ∈ l'
    · obtain ⟨l'', hl'', hsub'', hnd''⟩ := gpath_drop_to hl' ha
      exact ⟨l'', hl'', hnd'' hnd, fun y hy => List.mem_cons_of_mem a (hsub y (hsub'' y hy))⟩
    · exact ⟨a :: l', .cons hab hl', List.nodup_cons.mpr ⟨ha, hnd⟩, by
        intro y hy
        simp only [List.mem_cons] at hy ⊢
        rcases hy with rfl | hy'
        · exact Or.inl rfl
        · exact Or.inr (hsub y hy')⟩

lemma gpath_first_hit {R : ℕ → ℕ → Prop} {a c : ℕ} {l : List ℕ} (T : List ℕ)
    (h : GPath R a c l) (hnd : l.Nodup) (hc : c ∈ T) :
    ∃ anchor ∈ T, ∃ l', GPath R a anchor l' ∧ l'.Nodup ∧
      (∀ x ∈ l', x ∈ T → x = anchor) ∧ ∀ x ∈ l', x ∈ l := by
  induction h with
  | single a =>
    exact ⟨a, hc, [a], .single a, hnd, fun x hx _ => by simpa using hx, fun _ hx => hx⟩
  | @cons a b c tl hab hbc ih =>
    by_cases ha : a ∈ T
    · exact ⟨a, ha, [a], .single a, List.nodup_singleton a,
        fun x hx _ => by simpa using hx, fun x hx => by simp at hx; subst hx; simp⟩
    · rcases List.nodup_cons.mp hnd with ⟨hantl, hndtl⟩
      obtain ⟨anchor, hancT, l', hl', hndl', honly, hsub⟩ := ih hndtl hc
      refine ⟨anchor, hancT, a :: l', .cons hab hl',
        List.nodup_cons.mpr ⟨fun hmem => hantl (hsub a hmem), hndl'⟩, ?_, ?_⟩
      · intro x hx hxT
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hxl'
        · exact absurd hxT ha
        · exact honly x hxl' hxT
      · intro x hx
        simp only [List.mem_cons] at hx ⊢
        rcases hx with rfl | hxl'
        · exact Or.inl rfl
        · exact Or.inr (hsub x hxl')

lemma gpath_snoc {R : ℕ → ℕ → Prop} {a b c : ℕ} {l : List ℕ}
    (h : GPath R a b l) (hbc : R b c) : GPath R a c (l ++ [c]) := by
  induction h with
  | single a => exact .cons hbc (.single c)
  | cons hab _ ih => exact .cons hab (ih hbc)

lemma gpath_reverse {R : ℕ → ℕ → Prop} (hsym : ∀ x y, R x y → R y x)
    {a c : ℕ} {l : List ℕ} (h : GPath R a c l) : GPath R c a l.reverse := by
  induction h with
  | single a => exact .single a
  | cons hab _ ih =>
    rw [List.reverse_cons]
    exact gpath_snoc ih (hsym _ _ hab)

/-!
### Curve-Index Tree CTree and Grafting
-/

inductive CTree where
  | node (cid : ℕ) (t_parent t_self : Set.Icc (0 : ℝ) 1) (children : List CTree) : CTree

def CTree.cid : CTree → ℕ
  | .node i _ _ _ => i

def CTree.t_parent : CTree → Set.Icc (0 : ℝ) 1
  | .node _ tp _ _ => tp

def CTree.t_self : CTree → Set.Icc (0 : ℝ) 1
  | .node _ _ ts _ => ts

def CTree.cids : CTree → List ℕ
  | .node i _ _ cs => i :: cs.flatMap CTree.cids

noncomputable def CTree.bridgeCost : CTree → ℝ
  | .node i _ _ cs =>
    (cs.map fun ch => ‖curves ch.cid ch.t_self - curves i ch.t_parent‖ +
      CTree.bridgeCost ch).sum

@[simp] lemma CTree.cid_node (i tp ts cs) : (CTree.node i tp ts cs).cid = i := rfl
@[simp] lemma CTree.t_parent_node (i tp ts cs) : (CTree.node i tp ts cs).t_parent = tp := rfl
@[simp] lemma CTree.t_self_node (i tp ts cs) : (CTree.node i tp ts cs).t_self = ts := rfl
@[simp] lemma CTree.cids_node (i tp ts cs) :
    (CTree.node i tp ts cs).cids = i :: cs.flatMap CTree.cids := by
  rw [CTree.cids]
@[simp] lemma CTree.bridgeCost_node (i tp ts cs) :
    (CTree.node i tp ts cs).bridgeCost curves =
      (cs.map fun ch => ‖curves ch.cid ch.t_self - curves i ch.t_parent‖ +
        ch.bridgeCost curves).sum := by
  rw [CTree.bridgeCost]

lemma cid_mem_cids (T : CTree) : T.cid ∈ T.cids := by
  cases T; simp

lemma exists_branch {ε : ℝ} (hε : 0 < ε) :
    ∀ {a c : ℕ} {l : List ℕ}, GPath (Near curves ε) a c l →
      ∀ tp ts : Set.Icc (0 : ℝ) 1,
      ∃ T : CTree, T.cid = a ∧ T.t_parent = tp ∧ T.t_self = ts ∧ T.cids = l ∧
        T.bridgeCost curves ≤ 2 * (l.map (rad ε)).sum - rad ε a := by
  intro a c l h
  induction h with
  | single a =>
    intro tp ts
    refine ⟨.node a tp ts [], rfl, rfl, rfl, by simp, ?_⟩
    simp only [CTree.bridgeCost_node, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons,
      add_zero]
    linarith [rad_pos hε a]
  | @cons a b c tl hab hbc ih =>
    intro tp ts
    rcases hab with ⟨t1, t2, hlt⟩
    obtain ⟨sub, hsub_cid, hsub_tp, hsub_ts, hsub_cids, hsub_cost⟩ := ih t1 t2
    refine ⟨.node a tp ts [sub], rfl, rfl, rfl, by simp [hsub_cids], ?_⟩
    simp only [CTree.bridgeCost_node, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, hsub_cid, hsub_tp, hsub_ts]
    rw [norm_sub_rev]
    linarith

def graftAux (anchor : ℕ) (branch : CTree) : CTree → CTree
  | .node i tp ts cs =>
    if i = anchor then .node i tp ts (branch :: cs)
    else .node i tp ts (cs.map (graftAux anchor branch))

lemma graftAux_not_mem (anchor : ℕ) (branch : CTree) :
    ∀ (T : CTree), anchor ∉ T.cids → graftAux anchor branch T = T
  | .node i tp ts cs, hnot => by
    simp only [CTree.cids_node, List.mem_cons, List.mem_flatMap, not_or, not_exists, not_and] at hnot
    rcases hnot with ⟨hne, hcs⟩
    have hneq : i ≠ anchor := Ne.symm hne
    simp only [graftAux, if_neg hneq]
    congr 1
    exact (List.map_congr_left fun ch hch => graftAux_not_mem anchor branch ch (hcs ch hch)).trans
      (List.map_id cs)

lemma graftAux_cid (anchor : ℕ) (branch T : CTree) : (graftAux anchor branch T).cid = T.cid := by
  cases T with | node i tp ts cs => simp only [graftAux]; split_ifs <;> rfl

lemma graftAux_t_parent (anchor : ℕ) (branch T : CTree) :
    (graftAux anchor branch T).t_parent = T.t_parent := by
  cases T with | node i tp ts cs => simp only [graftAux]; split_ifs <;> rfl

lemma graftAux_t_self (anchor : ℕ) (branch T : CTree) :
    (graftAux anchor branch T).t_self = T.t_self := by
  cases T with | node i tp ts cs => simp only [graftAux]; split_ifs <;> rfl

lemma graftAux_spec (anchor : ℕ) (branch : CTree) :
    ∀ (T : CTree), anchor ∈ T.cids → T.cids.Nodup → branch.cids.Nodup →
      (∀ x ∈ branch.cids, x ∉ T.cids) →
      (∀ x, x ∈ (graftAux anchor branch T).cids ↔ x ∈ T.cids ∨ x ∈ branch.cids) ∧
      (graftAux anchor branch T).cids.Nodup ∧
      (graftAux anchor branch T).bridgeCost curves =
        T.bridgeCost curves +
          ‖curves branch.cid branch.t_self - curves anchor branch.t_parent‖ +
          branch.bridgeCost curves
  | .node i tp ts cs, hanc, hnd, hndE, hdisj => by
    by_cases hi : i = anchor
    · subst hi
      simp only [graftAux, ↓reduceIte, CTree.cids_node, List.flatMap_cons,
        CTree.bridgeCost_node, List.map_cons, List.sum_cons]
      refine ⟨?_, ?_, by ring⟩
      · intro x; simp only [List.mem_cons, List.mem_append]; tauto
      · rw [CTree.cids_node, List.nodup_cons] at hnd
        rw [List.nodup_cons]
        refine ⟨?_, ?_⟩
        · simp only [List.mem_append, not_or]
          exact ⟨fun hx => hdisj i hx (by simp), hnd.1⟩
        · rw [List.nodup_append]
          refine ⟨hndE, hnd.2, fun x hxE y hyC hxy => ?_⟩
          subst hxy
          exact hdisj x hxE (by simp [hyC])
    · simp only [graftAux, if_neg hi]
      have hanc_cs : ∃ ch ∈ cs, anchor ∈ ch.cids := by
        simp only [CTree.cids_node, List.mem_cons, List.mem_flatMap] at hanc
        rcases hanc with rfl | h
        · exact absurd rfl hi
        · exact h
      rw [CTree.cids_node, List.nodup_cons] at hnd
      rcases hnd with ⟨hi_not_cs, hnd_flat⟩
      have hflat_ind : ∀ (l : List CTree),
          (∃ ch ∈ l, anchor ∈ ch.cids) →
          (l.flatMap CTree.cids).Nodup →
          (∀ x ∈ branch.cids, x ∉ l.flatMap CTree.cids) →
          (∀ ch ∈ l, anchor ∈ ch.cids → ch.cids.Nodup →
            (∀ x ∈ branch.cids, x ∉ ch.cids) →
            (∀ x, x ∈ (graftAux anchor branch ch).cids ↔ x ∈ ch.cids ∨ x ∈ branch.cids) ∧
            (graftAux anchor branch ch).cids.Nodup ∧
            (graftAux anchor branch ch).bridgeCost curves =
              ch.bridgeCost curves +
                ‖curves branch.cid branch.t_self - curves anchor branch.t_parent‖ +
                branch.bridgeCost curves) →
          let l' := l.map (graftAux anchor branch)
          (∀ x, x ∈ l'.flatMap CTree.cids ↔
            x ∈ l.flatMap CTree.cids ∨ x ∈ branch.cids) ∧
          (l'.flatMap CTree.cids).Nodup ∧
          (l'.map fun ch => ‖curves ch.cid ch.t_self - curves i ch.t_parent‖ +
            ch.bridgeCost curves).sum =
          (l.map fun ch => ‖curves ch.cid ch.t_self - curves i ch.t_parent‖ +
            ch.bridgeCost curves).sum +
            ‖curves branch.cid branch.t_self - curves anchor branch.t_parent‖ +
            branch.bridgeCost curves := by
        intro l
        induction l with
        | nil => rintro ⟨_, h, _⟩; cases h
        | cons hd tl ih =>
          intro hex hndL hdisjL hrec
          simp only [List.flatMap_cons] at hndL hdisjL
          rcases List.nodup_append.mp hndL with ⟨hnd_hd, hnd_tl, hdisj_ht⟩
          by_cases hhd : anchor ∈ hd.cids
          · have hnot_tl : ∀ ch ∈ tl, anchor ∉ ch.cids := by
              intro ch hch hmem
              exact hdisj_ht anchor hhd anchor (List.mem_flatMap.mpr ⟨ch, hch, hmem⟩) rfl
            have htl_eq : tl.map (graftAux anchor branch) = tl :=
              (List.map_congr_left fun c hc => graftAux_not_mem anchor branch c (hnot_tl c hc)).trans
                (List.map_id tl)
            have hhd_spec := hrec hd (List.mem_cons_self ..) hhd hnd_hd
              (fun x hx hxmem => hdisjL x hx (List.mem_append_left _ hxmem))
            rcases hhd_spec with ⟨hmem_hd, hnd_hd', hcost_hd⟩
            dsimp only
            rw [List.map_cons, htl_eq, List.flatMap_cons, List.flatMap_cons,
              List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
              graftAux_cid, graftAux_t_parent, graftAux_t_self, hcost_hd]
            refine ⟨?_, ?_, by ring⟩
            · intro x; simp only [List.mem_append, hmem_hd]; tauto
            · rw [List.nodup_append]
              refine ⟨hnd_hd', hnd_tl, fun x hx y hy hxy => ?_⟩
              subst hxy
              rcases (hmem_hd x).mp hx with h1 | h2
              · exact hdisj_ht x h1 x hy rfl
              · exact hdisjL x h2 (List.mem_append_right _ hy)
          · have hhd_eq : graftAux anchor branch hd = hd :=
              graftAux_not_mem anchor branch hd hhd
            have hex_tl : ∃ ch ∈ tl, anchor ∈ ch.cids := by
              rcases hex with ⟨ch, hch, hmem⟩
              simp only [List.mem_cons] at hch
              rcases hch with rfl | htl
              · exact absurd hmem hhd
              · exact ⟨ch, htl, hmem⟩
            have htl_spec := ih hex_tl hnd_tl
              (fun x hx hxmem => hdisjL x hx (List.mem_append_right _ hxmem))
              (fun ch hch => hrec ch (List.mem_cons_of_mem hd hch))
            rcases htl_spec with ⟨hmem_tl, hnd_tl', hcost_tl⟩
            dsimp only at hmem_tl hnd_tl' hcost_tl ⊢
            rw [List.map_cons, hhd_eq, List.flatMap_cons, List.flatMap_cons,
              List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, hcost_tl]
            refine ⟨?_, ?_, by ring⟩
            · intro x; simp only [List.mem_append, hmem_tl]; tauto
            · rw [List.nodup_append]
              refine ⟨hnd_hd, hnd_tl', fun x hx y hy hxy => ?_⟩
              subst hxy
              rcases (hmem_tl x).mp hy with h1 | h2
              · exact hdisj_ht x hx x h1 rfl
              · exact hdisjL x h2 (List.mem_append_left _ hx)
      have hres := hflat_ind cs hanc_cs hnd_flat
        (fun x hx hxmem => hdisj x hx (by simp [hxmem]))
        (fun ch _ hanc_ch hnd_ch hdisj_ch =>
          graftAux_spec anchor branch ch hanc_ch hnd_ch hndE hdisj_ch)
      rcases hres with ⟨hmem_f, hnd_f, hcost_f⟩
      simp only [CTree.cids_node, CTree.bridgeCost_node]
      refine ⟨?_, ?_, hcost_f⟩
      · intro x; simp only [List.mem_cons, hmem_f]; tauto
      · rw [List.nodup_cons]
        refine ⟨?_, hnd_f⟩
        intro hi_in
        rcases (hmem_f i).mp hi_in with h1 | h2
        · exact hi_not_cs h1
        · exact hdisj i h2 (by simp)

lemma graft_target (hconn : IsConnected (⋃ i, Set.range (curves i)))
    {ε : ℝ} (hε : 0 < ε) (T : CTree) (hnd : T.cids.Nodup) (target : ℕ) :
    ∃ T' : CTree, T'.cids.Nodup ∧
      (∀ x ∈ T.cids, x ∈ T'.cids) ∧ target ∈ T'.cids ∧
      T'.bridgeCost curves ≤ T.bridgeCost curves + ε / 8 := by
  by_cases ht : target ∈ T.cids
  · exact ⟨T, hnd, fun _ hx => hx, ht, by linarith⟩
  · have hrt := near_connected curves hconn hε target T.cid
    obtain ⟨l0, hl0⟩ := gpath_of_reflTransGen hrt
    obtain ⟨l1, hl1, hnd1, _⟩ := gpath_nodup hl0
    obtain ⟨anchor, hancT, l2, hl2, hnd2, honly, _⟩ :=
      gpath_first_hit T.cids hl1 hnd1 (cid_mem_cids T)
    have hlrev : GPath (Near curves ε) anchor target l2.reverse :=
      gpath_reverse (fun _ _ h => near_symm curves h) hl2
    have hnd_rev : l2.reverse.Nodup := List.nodup_reverse.mpr hnd2
    generalize hlrev_eq : l2.reverse = lrev at hlrev hnd_rev
    cases hlrev with
    | single _ =>
      exact absurd hancT ht
    | @cons _ b _ tail hab hbt =>
      have hb_not_T : ∀ x ∈ tail, x ∉ T.cids := by
        intro x hx hxT
        have hx_in_l2 : x ∈ l2 :=
          List.mem_reverse.mp (hlrev_eq.symm ▸ List.mem_cons_of_mem anchor hx)
        have hxa : x = anchor := honly x hx_in_l2 hxT
        subst hxa
        exact (List.nodup_cons.mp hnd_rev).1 hx
      rcases hab with ⟨t1, t2, hlt⟩
      obtain ⟨br, hbr_cid, hbr_tp, hbr_ts, hbr_cids, hbr_cost⟩ :=
        exists_branch curves hε hbt t1 t2
      let T' := graftAux anchor br T
      have hbr_nd : br.cids.Nodup := by
        rw [hbr_cids]; exact (List.nodup_cons.mp hnd_rev).2
      have hbr_disj : ∀ x ∈ br.cids, x ∉ T.cids := by
        rw [hbr_cids]; exact hb_not_T
      rcases graftAux_spec curves anchor br T hancT hnd hbr_nd hbr_disj with
        ⟨hmem', hnd', hcost'⟩
      refine ⟨T', hnd', fun x hx => (hmem' x).mpr (Or.inl hx), ?_, ?_⟩
      · exact (hmem' target).mpr (Or.inr (by rw [hbr_cids]; exact gpath_last_mem hbt))
      · rw [hcost', hbr_cid, hbr_tp, hbr_ts, norm_sub_rev]
        have hsum_eq :
            ((anchor :: tail).map (rad ε)).sum = ∑ x ∈ (anchor :: tail).toFinset, rad ε x := by
          rw [← List.sum_toFinset _ hnd_rev]
        have hsum_le : ((anchor :: tail).map (rad ε)).sum ≤ ε / 16 := by
          rw [hsum_eq]; exact sum_rad_le hε _
        have hrev_map :
            ((anchor :: tail).map (rad ε)).sum = rad ε anchor + (tail.map (rad ε)).sum := by
          simp
        have hrad_pos := rad_pos hε anchor
        linarith

lemma exists_ctree_spanning (hconn : IsConnected (⋃ i, Set.range (curves i)))
    {ε : ℝ} (hε : 0 < ε) (idx : Fin 8 → ℕ) :
    ∃ T : CTree, T.cids.Nodup ∧ (∀ k : Fin 8, idx k ∈ T.cids) ∧
      T.bridgeCost curves ≤ ε := by
  let t0 : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  have hstep : ∀ n : ℕ, n ≤ 8 →
      ∃ T : CTree, T.cids.Nodup ∧ (∀ k : Fin 8, k.val < n → idx k ∈ T.cids) ∧
        T.bridgeCost curves ≤ (n : ℝ) * (ε / 8) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨.node (idx 0) t0 t0 [], by simp, fun k hk => by omega, ?_⟩
      simp
    | succ m ih =>
      intro hm
      obtain ⟨T, hnd, hcov, hcost⟩ := ih (by omega)
      let fm : Fin 8 := ⟨m, by omega⟩
      obtain ⟨T', hnd', hsub, hmem, hcost'⟩ := graft_target curves hconn hε T hnd (idx fm)
      refine ⟨T', hnd', ?_, ?_⟩
      · intro k hk
        by_cases hkm : k.val < m
        · exact hsub _ (hcov k hkm)
        · have hkeq : k = fm := Fin.ext (by dsimp [fm]; omega)
          rwa [hkeq]
      · push_cast; linarith
  obtain ⟨T, hnd, hcov, hcost⟩ := hstep 8 le_rfl
  refine ⟨T, hnd, fun k => hcov k k.isLt, ?_⟩
  linarith

/-!
### Variation Bound Along a Monotone List of Timestamps
-/

noncomputable def chainLen (γ : Arc) : List (Set.Icc (0 : ℝ) 1) → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: tl => ‖γ b - γ a‖ + chainLen γ (b :: tl)

lemma chainLen_nonneg (γ : Arc) : ∀ l, 0 ≤ chainLen γ l
  | [] => le_rfl
  | [_] => le_rfl
  | _ :: b :: tl => add_nonneg (norm_nonneg _) (chainLen_nonneg γ (b :: tl))

lemma chainLen_append_single (γ : Arc) (t : Set.Icc (0 : ℝ) 1) :
    ∀ (l : List (Set.Icc (0 : ℝ) 1)) (r : List (Set.Icc (0 : ℝ) 1)),
      chainLen γ (l ++ t :: r) = chainLen γ (l ++ [t]) + chainLen γ (t :: r)
  | [], r => by simp [chainLen]
  | [_], r => by simp [chainLen]
  | a :: b :: tl, r => by
    simp only [List.cons_append, chainLen]
    have ih := chainLen_append_single γ t (b :: tl) r
    simp only [List.cons_append] at ih
    rw [ih]
    ring

lemma chainLen_reverse (γ : Arc) :
    ∀ (l : List (Set.Icc (0 : ℝ) 1)), chainLen γ l.reverse = chainLen γ l
  | [] => rfl
  | [_] => rfl
  | a :: b :: tl => by
    have hrev : (a :: b :: tl).reverse = (b :: tl).reverse ++ [a] := by simp
    rw [hrev]
    have hsplit : ∀ (m : List (Set.Icc (0 : ℝ) 1)) (x y : Set.Icc (0 : ℝ) 1),
        chainLen γ ((m ++ [y]) ++ [x]) = chainLen γ (m ++ [y]) + ‖γ x - γ y‖ := by
      intro m x y
      induction m with
      | nil => simp [chainLen]
      | cons h r ih =>
        cases r with
        | nil => simp [chainLen]
        | cons h2 r2 =>
          simp only [List.cons_append, chainLen]
          simp only [List.cons_append] at ih
          rw [ih]; ring
    have hlast : (b :: tl).reverse = tl.reverse ++ [b] := by simp
    rw [hlast, hsplit, ← hlast, chainLen_reverse γ (b :: tl), chainLen, norm_sub_rev, add_comm]

lemma chainLen_le_eVariationOn (γ : Arc) (hfin : eVariationOn γ Set.univ ≠ ⊤)
    (l : List (Set.Icc (0 : ℝ) 1)) (hmono : l.Pairwise (· ≤ ·)) :
    chainLen γ l ≤ (eVariationOn γ Set.univ).toReal := by
  cases l with
  | nil => simp [chainLen, ENNReal.toReal_nonneg]
  | cons a tl =>
    let u : ℕ → Set.Icc (0 : ℝ) 1 := fun i =>
      if h : i < (a :: tl).length then (a :: tl)[i] else a
    have hu_mono : MonotoneOn u (Set.Iic tl.length) := by
      intro i hi j hj hij
      have hi' : i < (a :: tl).length := by simp only [List.length_cons]; exact Nat.lt_succ_of_le hi
      have hj' : j < (a :: tl).length := by simp only [List.length_cons]; exact Nat.lt_succ_of_le hj
      simp only [u, dif_pos hi', dif_pos hj']
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hmono i j hi' hj' hlt
    have hsum_eq :
        ∑ i ∈ Finset.range tl.length, edist (γ (u (i + 1))) (γ (u i)) =
          ENNReal.ofReal (chainLen γ (a :: tl)) := by
      clear hmono hu_mono hfin
      have hgen : ∀ (x : Set.Icc (0 : ℝ) 1) (m : List (Set.Icc (0 : ℝ) 1)),
          let v : ℕ → Set.Icc (0 : ℝ) 1 := fun i =>
            if h : i < (x :: m).length then (x :: m)[i] else x
          ∑ i ∈ Finset.range m.length, edist (γ (v (i + 1))) (γ (v i)) =
            ENNReal.ofReal (chainLen γ (x :: m)) := by
        intro x m
        induction m generalizing x with
        | nil => simp [chainLen]
        | cons y r ih =>
          dsimp only
          rw [List.length_cons, Finset.sum_range_succ']
          have h0 : edist (γ (if h : 0 + 1 < (x :: y :: r).length then (x :: y :: r)[0 + 1] else x))
              (γ (if h : 0 < (x :: y :: r).length then (x :: y :: r)[0] else x)) =
              ENNReal.ofReal ‖γ y - γ x‖ := by
            simp [edist_dist, dist_eq_norm]
          have hrest :
              ∑ k ∈ Finset.range r.length,
                edist (γ (if h : k + 1 + 1 < (x :: y :: r).length then (x :: y :: r)[k + 1 + 1] else x))
                  (γ (if h : k + 1 < (x :: y :: r).length then (x :: y :: r)[k + 1] else x)) =
              ∑ k ∈ Finset.range r.length,
                edist (γ (if h : k + 1 < (y :: r).length then (y :: r)[k + 1] else y))
                  (γ (if h : k < (y :: r).length then (y :: r)[k] else y)) := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [Finset.mem_range] at hk
            have h1 : k + 1 + 1 < (x :: y :: r).length := by simp; omega
            have h2 : k + 1 < (x :: y :: r).length := by simp; omega
            have h3 : k + 1 < (y :: r).length := by simp; omega
            have h4 : k < (y :: r).length := by simp; omega
            simp only [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos h4, List.getElem_cons_succ]
          rw [h0, hrest, ih y, chainLen, ENNReal.ofReal_add (norm_nonneg _) (chainLen_nonneg γ _),
            add_comm]
      exact hgen a tl
    have hle : ENNReal.ofReal (chainLen γ (a :: tl)) ≤ eVariationOn γ Set.univ := by
      rw [← hsum_eq]
      exact eVariationOn.sum_le_of_monotoneOn_Iic hu_mono fun _ _ => Set.mem_univ _
    have htoReal := ENNReal.toReal_mono hfin hle
    rwa [ENNReal.toReal_ofReal (chainLen_nonneg γ (a :: tl))] at htoReal

/-!
### Expanding CTree into LTree
-/

noncomputable def mkChainLTree (γ : Arc)
    (labsAt : Set.Icc (0 : ℝ) 1 → Finset (Fin 8))
    (bridgesAt : Set.Icc (0 : ℝ) 1 → List LTree) :
    List (Set.Icc (0 : ℝ) 1) → List LTree
  | [] => []
  | t :: rest =>
    [LTree.node (γ t) (labsAt t) (bridgesAt t ++ mkChainLTree γ labsAt bridgesAt rest)]

lemma mkChainLTree_subLabels (γ : Arc)
    (labsAt : Set.Icc (0 : ℝ) 1 → Finset (Fin 8))
    (bridgesAt : Set.Icc (0 : ℝ) 1 → List LTree) :
    ∀ (ts : List (Set.Icc (0 : ℝ) 1)) (k : Fin 8),
      k ∈ ((mkChainLTree γ labsAt bridgesAt ts).map LTree.subLabels).foldr (· ∪ ·) ∅ ↔
        ∃ t ∈ ts, k ∈ labsAt t ∨ ∃ b ∈ bridgesAt t, k ∈ b.subLabels
  | [], k => by simp [mkChainLTree]
  | t :: rest, k => by
    simp only [mkChainLTree, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
      Finset.union_empty, LTree.subLabels, Finset.mem_union, List.map_append,
      foldr_union_eq_biUnion, List.mem_append, List.mem_map]
    constructor
    · intro h
      rcases h with hlab | ⟨S, (⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩), hkS⟩
      · exact ⟨t, List.mem_cons_self .., Or.inl hlab⟩
      · exact ⟨t, List.mem_cons_self .., Or.inr ⟨b, hb, hkS⟩⟩
      · have hmem : k ∈ ((mkChainLTree γ labsAt bridgesAt rest).map LTree.subLabels).foldr
            (· ∪ ·) ∅ := by
          rw [foldr_union_eq_biUnion]
          exact ⟨c.subLabels, List.mem_map.mpr ⟨c, hc, rfl⟩, hkS⟩
        rcases (mkChainLTree_subLabels γ labsAt bridgesAt rest k).mp hmem with ⟨t', ht', hres⟩
        exact ⟨t', List.mem_cons_of_mem t ht', hres⟩
    · rintro ⟨t', ht', hres⟩
      simp only [List.mem_cons] at ht'
      rcases ht' with rfl | hrest
      · rcases hres with hlab | ⟨b, hb, hkb⟩
        · exact Or.inl hlab
        · exact Or.inr ⟨b.subLabels, Or.inl ⟨b, hb, rfl⟩, hkb⟩
      · right
        have hmem : k ∈ ((mkChainLTree γ labsAt bridgesAt rest).map LTree.subLabels).foldr
            (· ∪ ·) ∅ :=
          (mkChainLTree_subLabels γ labsAt bridgesAt rest k).mpr ⟨t', hrest, hres⟩
        rw [foldr_union_eq_biUnion] at hmem
        rcases hmem with ⟨S, hS, hkS⟩
        rcases List.mem_map.mp hS with ⟨c, hc, rfl⟩
        exact ⟨c.subLabels, Or.inr ⟨c, hc, rfl⟩, hkS⟩

lemma mkChainLTree_length (γ : Arc)
    (labsAt : Set.Icc (0 : ℝ) 1 → Finset (Fin 8))
    (bridgesAt : Set.Icc (0 : ℝ) 1 → List LTree)
    (t0 : Set.Icc (0 : ℝ) 1) :
    ∀ (ts : List (Set.Icc (0 : ℝ) 1)),
      ((mkChainLTree γ labsAt bridgesAt ts).map fun c => ‖c.pos - γ t0‖ + c.length).sum =
        chainLen γ (t0 :: ts) +
          (ts.map fun t => ((bridgesAt t).map fun b => ‖b.pos - γ t‖ + b.length).sum).sum
  | [] => by simp [mkChainLTree, chainLen]
  | t :: rest => by
    simp only [mkChainLTree, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      LTree.pos_node, LTree.length_node, List.map_append, List.sum_append, chainLen]
    have ih := mkChainLTree_length γ labsAt bridgesAt t rest
    rw [ih]
    ring

lemma mkChainLTree_valid (γ : Arc) (p : Fin 8 → Plane)
    (labsAt : Set.Icc (0 : ℝ) 1 → Finset (Fin 8))
    (bridgesAt : Set.Icc (0 : ℝ) 1 → List LTree)
    (hpos : ∀ t, ∀ i ∈ labsAt t, p i = γ t)
    (hvalid_b : ∀ t, ∀ b ∈ bridgesAt t, b.Valid p)
    (hdisj_lb : ∀ t1 t2, ∀ b ∈ bridgesAt t2, Disjoint (labsAt t1) b.subLabels)
    (hdisj_ll : ∀ t1 t2, t1 ≠ t2 → Disjoint (labsAt t1) (labsAt t2))
    (hdisj_bb_same : ∀ t, (bridgesAt t).Pairwise fun b1 b2 => Disjoint b1.subLabels b2.subLabels)
    (hdisj_bb_diff : ∀ t1 t2, t1 ≠ t2 →
      ∀ b1 ∈ bridgesAt t1, ∀ b2 ∈ bridgesAt t2, Disjoint b1.subLabels b2.subLabels) :
    ∀ (ts : List (Set.Icc (0 : ℝ) 1)), ts.Nodup →
      ∀ c ∈ mkChainLTree γ labsAt bridgesAt ts, c.Valid p
  | [], _, _, hc => by simp [mkChainLTree] at hc
  | t :: rest, hnd, c, hc => by
    simp only [mkChainLTree, List.mem_singleton] at hc
    subst hc
    rcases List.nodup_cons.mp hnd with ⟨ht_not, hnd_rest⟩
    have hih := mkChainLTree_valid γ p labsAt bridgesAt hpos hvalid_b hdisj_lb hdisj_ll
      hdisj_bb_same hdisj_bb_diff rest hnd_rest
    unfold LTree.Valid
    refine ⟨hpos t, ?_, ?_, ?_⟩
    · intro ch hch
      simp only [List.mem_append] at hch
      rcases hch with hb | hmc
      · exact hdisj_lb t t ch hb
      · rw [Finset.disjoint_left]
        intro k hk1 hk2
        have hmem : k ∈ ((mkChainLTree γ labsAt bridgesAt rest).map LTree.subLabels).foldr
            (· ∪ ·) ∅ := by
          rw [foldr_union_eq_biUnion]
          exact ⟨ch.subLabels, List.mem_map.mpr ⟨ch, hmc, rfl⟩, hk2⟩
        rcases (mkChainLTree_subLabels γ labsAt bridgesAt rest k).mp hmem with
          ⟨t', ht', hlab | ⟨b, hb, hkb⟩⟩
        · have hne : t ≠ t' := fun heq => ht_not (heq ▸ ht')
          exact Finset.disjoint_left.mp (hdisj_ll t t' hne) hk1 hlab
        · exact Finset.disjoint_left.mp (hdisj_lb t t' b hb) hk1 hkb
    · rw [List.pairwise_append]
      refine ⟨hdisj_bb_same t, ?_, ?_⟩
      · cases rest <;> simp [mkChainLTree]
      · intro b hb ch hch
        rw [Finset.disjoint_left]
        intro k hkb hkch
        have hmem : k ∈ ((mkChainLTree γ labsAt bridgesAt rest).map LTree.subLabels).foldr
            (· ∪ ·) ∅ := by
          rw [foldr_union_eq_biUnion]
          exact ⟨ch.subLabels, List.mem_map.mpr ⟨ch, hch, rfl⟩, hkch⟩
        rcases (mkChainLTree_subLabels γ labsAt bridgesAt rest k).mp hmem with
          ⟨t', ht', hlab | ⟨b2, hb2, hkb2⟩⟩
        · exact Finset.disjoint_left.mp (hdisj_lb t' t b hb) hlab hkb
        · have hne : t ≠ t' := fun heq => ht_not (heq ▸ ht')
          exact Finset.disjoint_left.mp (hdisj_bb_diff t t' hne b hb b2 hb2) hkb hkb2
    · intro ch hch
      simp only [List.mem_append] at hch
      rcases hch with hb | hmc
      · exact hvalid_b t ch hb
      · exact hih ch hmc

noncomputable def expandCTree (idx : Fin 8 → ℕ) (tau : Fin 8 → Set.Icc (0 : ℝ) 1) :
    CTree → LTree
  | .node cid _ t_in cs =>
    let S_t : Finset (Set.Icc (0 : ℝ) 1) :=
      {t_in} ∪ (cs.map CTree.t_parent).toFinset ∪
        (Finset.univ.filter fun k : Fin 8 => idx k = cid).image tau
    let ts_left : List (Set.Icc (0 : ℝ) 1) :=
      ((S_t.filter fun t => t < t_in).sort (· ≤ ·)).reverse
    let ts_right : List (Set.Icc (0 : ℝ) 1) :=
      (S_t.filter fun t => t_in < t).sort (· ≤ ·)
    let labsAt : Set.Icc (0 : ℝ) 1 → Finset (Fin 8) := fun t =>
      Finset.univ.filter fun k : Fin 8 => idx k = cid ∧ tau k = t
    let bridgesAt : Set.Icc (0 : ℝ) 1 → List LTree := fun t =>
      (cs.filter fun ch => decide (ch.t_parent = t)).map (expandCTree idx tau)
    LTree.node (curves cid t_in) (labsAt t_in)
      (bridgesAt t_in ++ mkChainLTree (curves cid) labsAt bridgesAt ts_left ++
        mkChainLTree (curves cid) labsAt bridgesAt ts_right)

lemma expandCTree_pos (idx : Fin 8 → ℕ) (tau : Fin 8 → Set.Icc (0 : ℝ) 1) (T : CTree) :
    (expandCTree curves idx tau T).pos = curves T.cid T.t_self := by
  cases T; rw [expandCTree]; rfl

lemma filter_map_sum_partition {α : Type*} [DecidableEq α] {β : Type*}
    (l : List β) (key : β → α) (val : β → ℝ) (keys : List α)
    (hnd : keys.Nodup) (hcov : ∀ b ∈ l, key b ∈ keys) :
    (keys.map fun a => ((l.filter fun b => decide (key b = a)).map val).sum).sum =
      (l.map val).sum := by
  induction l with
  | nil => simp
  | cons b tl ih =>
    have hcov_tl : ∀ x ∈ tl, key x ∈ keys := fun x hx => hcov x (List.mem_cons_of_mem b hx)
    have hkb : key b ∈ keys := hcov b (List.mem_cons_self ..)
    have hstep : ∀ (ks : List α), ks.Nodup → key b ∈ ks →
        (ks.map fun a => (((b :: tl).filter fun x => decide (key x = a)).map val).sum).sum =
          val b + (ks.map fun a => ((tl.filter fun x => decide (key x = a)).map val).sum).sum := by
      intro ks
      induction ks with
      | nil => intro _ hm; cases hm
      | cons k rest ihk =>
        intro hnd_k hmem_k
        rcases List.nodup_cons.mp hnd_k with ⟨hk_not, hnd_r⟩
        simp only [List.map_cons, List.sum_cons]
        by_cases hbk : key b = k
        · subst hbk
          have hhd : (((b :: tl).filter fun x => decide (key x = key b)).map val).sum =
              val b + ((tl.filter fun x => decide (key x = key b)).map val).sum := by
            simp
          have hrest_eq : (rest.map fun a =>
              (((b :: tl).filter fun x => decide (key x = a)).map val).sum) =
              (rest.map fun a => ((tl.filter fun x => decide (key x = a)).map val).sum) := by
            apply List.map_congr_left
            intro a ha
            have hne : key b ≠ a := fun h => hk_not (h ▸ ha)
            simp [hne]
          rw [hhd, hrest_eq]; ring
        · have hhd : (((b :: tl).filter fun x => decide (key x = k)).map val).sum =
              ((tl.filter fun x => decide (key x = k)).map val).sum := by
            simp [hbk]
          have hmem_r : key b ∈ rest := by
            simp only [List.mem_cons] at hmem_k
            exact hmem_k.resolve_left hbk
          rw [hhd, ihk hnd_r hmem_r]; ring
    rw [hstep keys hnd hkb, ih hcov_tl, List.map_cons, List.sum_cons]

lemma expandCTree_spec (idx : Fin 8 → ℕ) (tau : Fin 8 → Set.Icc (0 : ℝ) 1)
    (p : Fin 8 → Plane) (hp : ∀ k, curves (idx k) (tau k) = p k)
    (hfin_all : ∀ i, eVariationOn (curves i) Set.univ ≠ ⊤) :
    ∀ (T : CTree), T.cids.Nodup →
      (∀ k : Fin 8, k ∈ (expandCTree curves idx tau T).subLabels ↔ idx k ∈ T.cids) ∧
      (expandCTree curves idx tau T).Valid p ∧
      (expandCTree curves idx tau T).length ≤
        (T.cids.map fun i => (eVariationOn (curves i) Set.univ).toReal).sum +
          T.bridgeCost curves
  | .node cid tp t_in cs, hnd => by
    rw [CTree.cids_node, List.nodup_cons] at hnd
    rcases hnd with ⟨hcid_not, hnd_flat⟩
    let S_t : Finset (Set.Icc (0 : ℝ) 1) :=
      {t_in} ∪ (cs.map CTree.t_parent).toFinset ∪
        (Finset.univ.filter fun k : Fin 8 => idx k = cid).image tau
    let ts_left_asc : List (Set.Icc (0 : ℝ) 1) := (S_t.filter fun t => t < t_in).sort (· ≤ ·)
    let ts_left : List (Set.Icc (0 : ℝ) 1) := ts_left_asc.reverse
    let ts_right : List (Set.Icc (0 : ℝ) 1) := (S_t.filter fun t => t_in < t).sort (· ≤ ·)
    let labsAt : Set.Icc (0 : ℝ) 1 → Finset (Fin 8) := fun t =>
      Finset.univ.filter fun k : Fin 8 => idx k = cid ∧ tau k = t
    let bridgesAt : Set.Icc (0 : ℝ) 1 → List LTree := fun t =>
      (cs.filter fun ch => decide (ch.t_parent = t)).map (expandCTree curves idx tau)
    have hnd_cs_each : ∀ ch ∈ cs, ch.cids.Nodup := by
      intro ch hch
      have hsub : ∀ l : List CTree, (l.flatMap CTree.cids).Nodup → ∀ x ∈ l, x.cids.Nodup := by
        intro l; induction l with
        | nil => intro _ _ hx; cases hx
        | cons a r ih =>
          intro hnd_l x hx
          simp only [List.flatMap_cons, List.nodup_append] at hnd_l
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hr
          · exact hnd_l.1
          · exact ih hnd_l.2.1 x hr
      exact hsub cs hnd_flat ch hch
    have hdisj_cs : cs.Pairwise fun c1 c2 => ∀ i ∈ c1.cids, i ∉ c2.cids := by
      have hsub : ∀ l : List CTree, (l.flatMap CTree.cids).Nodup →
          l.Pairwise fun c1 c2 => ∀ i ∈ c1.cids, i ∉ c2.cids := by
        intro l; induction l with
        | nil => intro _; exact .nil
        | cons a r ih =>
          intro hnd_l
          simp only [List.flatMap_cons, List.nodup_append] at hnd_l
          rw [List.pairwise_cons]
          exact ⟨fun b hb i hiA hiB =>
            hnd_l.2.2 i hiA i (List.mem_flatMap.mpr ⟨b, hb, hiB⟩) rfl, ih hnd_l.2.1⟩
      exact hsub cs hnd_flat
    have hih : ∀ ch ∈ cs,
        (∀ k : Fin 8, k ∈ (expandCTree curves idx tau ch).subLabels ↔ idx k ∈ ch.cids) ∧
        (expandCTree curves idx tau ch).Valid p ∧
        (expandCTree curves idx tau ch).length ≤
          (ch.cids.map fun i => (eVariationOn (curves i) Set.univ).toReal).sum +
            ch.bridgeCost curves :=
      fun ch hch => expandCTree_spec idx tau p hp hfin_all ch (hnd_cs_each ch hch)
    have ht_all : ∀ t ∈ S_t, t = t_in ∨ t ∈ ts_left ∨ t ∈ ts_right := by
      intro t ht
      rcases lt_trichotomy t t_in with hlt | rfl | hgt
      · right; left
        rw [List.mem_reverse, Finset.mem_sort, Finset.mem_filter]
        exact ⟨ht, hlt⟩
      · exact Or.inl rfl
      · right; right
        rw [Finset.mem_sort, Finset.mem_filter]
        exact ⟨ht, hgt⟩
    have hleft_lt : ∀ t ∈ ts_left, t < t_in := by
      intro t ht
      rw [List.mem_reverse, Finset.mem_sort, Finset.mem_filter] at ht
      exact ht.2
    have hright_gt : ∀ t ∈ ts_right, t_in < t := by
      intro t ht
      rw [Finset.mem_sort, Finset.mem_filter] at ht
      exact ht.2
    have hnd_left : ts_left.Nodup := List.nodup_reverse.mpr (Finset.sort_nodup _ _)
    have hnd_right : ts_right.Nodup := Finset.sort_nodup _ _
    have hkeys_nd : (t_in :: (ts_left ++ ts_right)).Nodup := by
      rw [List.nodup_cons, List.nodup_append]
      refine ⟨?_, hnd_left, hnd_right, fun x hx y hy hxy => ?_⟩
      · simp only [List.mem_append, not_or]
        exact ⟨fun h => lt_irrefl _ (hleft_lt t_in h), fun h => lt_irrefl _ (hright_gt t_in h)⟩
      · subst hxy
        exact lt_asymm (hleft_lt x hx) (hright_gt x hy)
    -- 1. Membership in subLabels
    have hmem_sub : ∀ k : Fin 8, k ∈ (expandCTree curves idx tau (.node cid tp t_in cs)).subLabels ↔
        idx k ∈ (CTree.node cid tp t_in cs).cids := by
      intro k
      simp only [expandCTree, LTree.subLabels, Finset.mem_union, List.map_append,
        foldr_union_eq_biUnion, List.mem_append, List.mem_map, CTree.cids_node, List.mem_cons,
        List.mem_flatMap]
      constructor
      · intro h
        rcases h with hlab0 | ⟨S, (hbr | hchL) | hchR, hkS⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlab0
          exact Or.inl hlab0.1
        · rcases hbr with ⟨b, hb, rfl⟩
          simp only [List.mem_filter] at hb
          rcases hb with ⟨ch, ⟨hch, _⟩, rfl⟩
          exact Or.inr ⟨ch, hch, ((hih ch hch).1 k).mp hkS⟩
        · rcases hchL with ⟨c, hc, rfl⟩
          have hmem : k ∈ ((mkChainLTree (curves cid) labsAt bridgesAt ts_left).map
              LTree.subLabels).foldr (· ∪ ·) ∅ := by
            rw [foldr_union_eq_biUnion]
            exact ⟨c.subLabels, List.mem_map.mpr ⟨c, hc, rfl⟩, hkS⟩
          rcases (mkChainLTree_subLabels _ labsAt bridgesAt ts_left k).mp hmem with
            ⟨t', _, hlab | ⟨b, hb, hkb⟩⟩
          · simp only [labsAt, Finset.mem_filter, Finset.mem_univ, true_and] at hlab
            exact Or.inl hlab.1
          · simp only [bridgesAt, List.mem_map, List.mem_filter] at hb
            rcases hb with ⟨ch, ⟨hch, _⟩, rfl⟩
            exact Or.inr ⟨ch, hch, ((hih ch hch).1 k).mp hkb⟩
        · rcases hchR with ⟨c, hc, rfl⟩
          have hmem : k ∈ ((mkChainLTree (curves cid) labsAt bridgesAt ts_right).map
              LTree.subLabels).foldr (· ∪ ·) ∅ := by
            rw [foldr_union_eq_biUnion]
            exact ⟨c.subLabels, List.mem_map.mpr ⟨c, hc, rfl⟩, hkS⟩
          rcases (mkChainLTree_subLabels _ labsAt bridgesAt ts_right k).mp hmem with
            ⟨t', _, hlab | ⟨b, hb, hkb⟩⟩
          · simp only [labsAt, Finset.mem_filter, Finset.mem_univ, true_and] at hlab
            exact Or.inl hlab.1
          · simp only [bridgesAt, List.mem_map, List.mem_filter] at hb
            rcases hb with ⟨ch, ⟨hch, _⟩, rfl⟩
            exact Or.inr ⟨ch, hch, ((hih ch hch).1 k).mp hkb⟩
      · rintro (heq | ⟨ch, hch, hkin⟩)
        · have htauS : tau k ∈ S_t := by
            simp only [S_t, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact Or.inr ⟨k, heq, rfl⟩
          rcases ht_all (tau k) htauS with hteq | htl | htr
          · left
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨heq, hteq⟩
          · right
            have hmem : k ∈ ((mkChainLTree (curves cid) labsAt bridgesAt ts_left).map
                LTree.subLabels).foldr (· ∪ ·) ∅ :=
              (mkChainLTree_subLabels _ labsAt bridgesAt ts_left k).mpr
                ⟨tau k, htl, Or.inl (by simp [labsAt, heq])⟩
            rw [foldr_union_eq_biUnion] at hmem
            rcases hmem with ⟨S, hS, hkS⟩
            rcases List.mem_map.mp hS with ⟨c, hc, rfl⟩
            exact ⟨c.subLabels, Or.inl (Or.inr ⟨c, hc, rfl⟩), hkS⟩
          · right
            have hmem : k ∈ ((mkChainLTree (curves cid) labsAt bridgesAt ts_right).map
                LTree.subLabels).foldr (· ∪ ·) ∅ :=
              (mkChainLTree_subLabels _ labsAt bridgesAt ts_right k).mpr
                ⟨tau k, htr, Or.inl (by simp [labsAt, heq])⟩
            rw [foldr_union_eq_biUnion] at hmem
            rcases hmem with ⟨S, hS, hkS⟩
            rcases List.mem_map.mp hS with ⟨c, hc, rfl⟩
            exact ⟨c.subLabels, Or.inr ⟨c, hc, rfl⟩, hkS⟩
        · have hchS : ch.t_parent ∈ S_t := by
            simp only [S_t, Finset.mem_union, List.mem_toFinset, List.mem_map]
            exact Or.inl (Or.inr ⟨ch, hch, rfl⟩)
          have hkb : k ∈ (expandCTree curves idx tau ch).subLabels :=
            ((hih ch hch).1 k).mpr hkin
          have hmem_br : expandCTree curves idx tau ch ∈ bridgesAt ch.t_parent :=
            List.mem_map.mpr ⟨ch, List.mem_filter.mpr ⟨hch, by simp⟩, rfl⟩
          rcases ht_all ch.t_parent hchS with hteq | htl | htr
          · right
            refine ⟨(expandCTree curves idx tau ch).subLabels,
              Or.inl (Or.inl ⟨expandCTree curves idx tau ch,
                ⟨ch, List.mem_filter.mpr ⟨hch, decide_eq_true hteq⟩, rfl⟩, rfl⟩), hkb⟩
          · right
            have hmem : k ∈ ((mkChainLTree (curves cid) labsAt bridgesAt ts_left).map
                LTree.subLabels).foldr (· ∪ ·) ∅ :=
              (mkChainLTree_subLabels _ labsAt bridgesAt ts_left k).mpr
                ⟨ch.t_parent, htl, Or.inr ⟨_, hmem_br, hkb⟩⟩
            rw [foldr_union_eq_biUnion] at hmem
            rcases hmem with ⟨S, hS, hkS⟩
            rcases List.mem_map.mp hS with ⟨c, hc, rfl⟩
            exact ⟨c.subLabels, Or.inl (Or.inr ⟨c, hc, rfl⟩), hkS⟩
          · right
            have hmem : k ∈ ((mkChainLTree (curves cid) labsAt bridgesAt ts_right).map
                LTree.subLabels).foldr (· ∪ ·) ∅ :=
              (mkChainLTree_subLabels _ labsAt bridgesAt ts_right k).mpr
                ⟨ch.t_parent, htr, Or.inr ⟨_, hmem_br, hkb⟩⟩
            rw [foldr_union_eq_biUnion] at hmem
            rcases hmem with ⟨S, hS, hkS⟩
            rcases List.mem_map.mp hS with ⟨c, hc, rfl⟩
            exact ⟨c.subLabels, Or.inr ⟨c, hc, rfl⟩, hkS⟩
    -- 2. Disjointness helpers for LTree.Valid
    have hpos_t : ∀ t, ∀ i ∈ labsAt t, p i = curves cid t := by
      intro t i hi
      simp only [labsAt, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [← hp i, hi.1, hi.2]
    have hvalid_b : ∀ t, ∀ b ∈ bridgesAt t, b.Valid p := by
      intro t b hb
      simp only [bridgesAt, List.mem_map, List.mem_filter] at hb
      rcases hb with ⟨ch, ⟨hch, _⟩, rfl⟩
      exact (hih ch hch).2.1
    have hdisj_lb : ∀ t1 t2, ∀ b ∈ bridgesAt t2, Disjoint (labsAt t1) b.subLabels := by
      intro t1 t2 b hb
      simp only [bridgesAt, List.mem_map, List.mem_filter] at hb
      rcases hb with ⟨ch, ⟨hch, _⟩, rfl⟩
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [labsAt, Finset.mem_filter, Finset.mem_univ, true_and] at hk1
      have hk_in := ((hih ch hch).1 k).mp hk2
      rw [hk1.1] at hk_in
      exact hcid_not (List.mem_flatMap.mpr ⟨ch, hch, hk_in⟩)
    have hdisj_ll : ∀ t1 t2, t1 ≠ t2 → Disjoint (labsAt t1) (labsAt t2) := by
      intro t1 t2 hne
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [labsAt, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
      exact hne (hk1.2.symm.trans hk2.2)
    have hdisj_bb_same : ∀ t,
        (bridgesAt t).Pairwise fun b1 b2 => Disjoint b1.subLabels b2.subLabels := by
      intro t
      dsimp only [bridgesAt]
      rw [List.pairwise_map]
      apply List.Pairwise.filter
      refine hdisj_cs.imp_of_mem fun {c1 c2} hc1 hc2 hdisj => ?_
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      exact hdisj (idx k) (((hih c1 hc1).1 k).mp hk1) (((hih c2 hc2).1 k).mp hk2)
    have hdisj_bb_diff : ∀ t1 t2, t1 ≠ t2 →
        ∀ b1 ∈ bridgesAt t1, ∀ b2 ∈ bridgesAt t2, Disjoint b1.subLabels b2.subLabels := by
      intro t1 t2 hne b1 hb1 b2 hb2
      simp only [bridgesAt, List.mem_map, List.mem_filter, decide_eq_true_eq] at hb1 hb2
      rcases hb1 with ⟨c1, ⟨hc1, ht1⟩, rfl⟩
      rcases hb2 with ⟨c2, ⟨hc2, ht2⟩, rfl⟩
      have hcne : c1 ≠ c2 := fun heq => hne (ht1.symm.trans (by rw [heq, ht2]))
      have hdisj_c : ∀ i ∈ c1.cids, i ∉ c2.cids := by
        have hsub : ∀ l : List CTree,
            (l.Pairwise fun a b => ∀ i ∈ a.cids, i ∉ b.cids) →
            c1 ∈ l → c2 ∈ l → c1 ≠ c2 → ∀ i ∈ c1.cids, i ∉ c2.cids := by
          intro l; induction l with
          | nil => intro _ h; cases h
          | cons a r ihr =>
            intro hpw h1 h2 hne_c
            rw [List.pairwise_cons] at hpw
            simp only [List.mem_cons] at h1 h2
            rcases h1 with rfl | h1' <;> rcases h2 with rfl | h2'
            · exact absurd rfl hne_c
            · exact hpw.1 c2 h2'
            · intro i hi1 hi2; exact hpw.1 c1 h1' i hi2 hi1
            · exact ihr hpw.2 h1' h2' hne_c
        exact hsub cs hdisj_cs hc1 hc2 hcne
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      exact hdisj_c (idx k) (((hih c1 hc1).1 k).mp hk1) (((hih c2 hc2).1 k).mp hk2)
    have hvalid_left := mkChainLTree_valid (curves cid) p labsAt bridgesAt hpos_t hvalid_b
      hdisj_lb hdisj_ll hdisj_bb_same hdisj_bb_diff ts_left hnd_left
    have hvalid_right := mkChainLTree_valid (curves cid) p labsAt bridgesAt hpos_t hvalid_b
      hdisj_lb hdisj_ll hdisj_bb_same hdisj_bb_diff ts_right hnd_right
    have hdisj_chain : ∀ (ts1 ts2 : List (Set.Icc (0 : ℝ) 1)),
        (∀ x ∈ ts1, ∀ y ∈ ts2, x ≠ y) →
        ∀ c1 ∈ mkChainLTree (curves cid) labsAt bridgesAt ts1,
        ∀ c2 ∈ mkChainLTree (curves cid) labsAt bridgesAt ts2,
        Disjoint c1.subLabels c2.subLabels := by
      intro ts1 ts2 hne c1 hc1 c2 hc2
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      have hm1 : k ∈ ((mkChainLTree (curves cid) labsAt bridgesAt ts1).map LTree.subLabels).foldr
          (· ∪ ·) ∅ := by
        rw [foldr_union_eq_biUnion]; exact ⟨c1.subLabels, List.mem_map.mpr ⟨c1, hc1, rfl⟩, hk1⟩
      have hm2 : k ∈ ((mkChainLTree (curves cid) labsAt bridgesAt ts2).map LTree.subLabels).foldr
          (· ∪ ·) ∅ := by
        rw [foldr_union_eq_biUnion]; exact ⟨c2.subLabels, List.mem_map.mpr ⟨c2, hc2, rfl⟩, hk2⟩
      rcases (mkChainLTree_subLabels _ labsAt bridgesAt ts1 k).mp hm1 with ⟨t1, ht1, hr1⟩
      rcases (mkChainLTree_subLabels _ labsAt bridgesAt ts2 k).mp hm2 with ⟨t2, ht2, hr2⟩
      have htne := hne t1 ht1 t2 ht2
      rcases hr1 with hl1 | ⟨b1, hb1, hkb1⟩ <;> rcases hr2 with hl2 | ⟨b2, hb2, hkb2⟩
      · exact Finset.disjoint_left.mp (hdisj_ll t1 t2 htne) hl1 hl2
      · exact Finset.disjoint_left.mp (hdisj_lb t1 t2 b2 hb2) hl1 hkb2
      · exact Finset.disjoint_left.mp (hdisj_lb t2 t1 b1 hb1) hl2 hkb1
      · exact Finset.disjoint_left.mp (hdisj_bb_diff t1 t2 htne b1 hb1 b2 hb2) hkb1 hkb2
    have hdisj_br_chain : ∀ (ts1 : List (Set.Icc (0 : ℝ) 1)),
        t_in ∉ ts1 →
        ∀ b ∈ bridgesAt t_in, ∀ c ∈ mkChainLTree (curves cid) labsAt bridgesAt ts1,
        Disjoint b.subLabels c.subLabels := by
      intro ts1 hnot b hb c hc
      rw [Finset.disjoint_left]
      intro k hkb hkc
      have hm : k ∈ ((mkChainLTree (curves cid) labsAt bridgesAt ts1).map LTree.subLabels).foldr
          (· ∪ ·) ∅ := by
        rw [foldr_union_eq_biUnion]; exact ⟨c.subLabels, List.mem_map.mpr ⟨c, hc, rfl⟩, hkc⟩
      rcases (mkChainLTree_subLabels _ labsAt bridgesAt ts1 k).mp hm with
        ⟨t1, ht1, hl1 | ⟨b1, hb1, hkb1⟩⟩
      · exact Finset.disjoint_left.mp (hdisj_lb t1 t_in b hb) hl1 hkb
      · have hne : t_in ≠ t1 := fun h => hnot (h ▸ ht1)
        exact Finset.disjoint_left.mp (hdisj_bb_diff t_in t1 hne b hb b1 hb1) hkb hkb1
    have hdisj_lab0_chain : ∀ (ts1 : List (Set.Icc (0 : ℝ) 1)),
        t_in ∉ ts1 →
        ∀ c ∈ mkChainLTree (curves cid) labsAt bridgesAt ts1,
        Disjoint (labsAt t_in) c.subLabels := by
      intro ts1 hnot c hc
      rw [Finset.disjoint_left]
      intro k hkl hkc
      have hm : k ∈ ((mkChainLTree (curves cid) labsAt bridgesAt ts1).map LTree.subLabels).foldr
          (· ∪ ·) ∅ := by
        rw [foldr_union_eq_biUnion]; exact ⟨c.subLabels, List.mem_map.mpr ⟨c, hc, rfl⟩, hkc⟩
      rcases (mkChainLTree_subLabels _ labsAt bridgesAt ts1 k).mp hm with
        ⟨t1, ht1, hl1 | ⟨b1, hb1, hkb1⟩⟩
      · have hne : t_in ≠ t1 := fun h => hnot (h ▸ ht1)
        exact Finset.disjoint_left.mp (hdisj_ll t_in t1 hne) hkl hl1
      · exact Finset.disjoint_left.mp (hdisj_lb t_in t1 b1 hb1) hkl hkb1
    have ht_not_L : t_in ∉ ts_left := fun h => lt_irrefl _ (hleft_lt t_in h)
    have ht_not_R : t_in ∉ ts_right := fun h => lt_irrefl _ (hright_gt t_in h)
    have hvalid : (expandCTree curves idx tau (.node cid tp t_in cs)).Valid p := by
      rw [expandCTree]
      unfold LTree.Valid
      refine ⟨hpos_t t_in, ?_, ?_, ?_⟩
      · intro c hc
        simp only [List.mem_append] at hc
        rcases hc with (hb | hL) | hR
        · exact hdisj_lb t_in t_in c hb
        · exact hdisj_lab0_chain ts_left ht_not_L c hL
        · exact hdisj_lab0_chain ts_right ht_not_R c hR
      · have hpw_chain : ∀ ts : List (Set.Icc (0 : ℝ) 1),
            (mkChainLTree (curves cid) labsAt bridgesAt ts).Pairwise
              fun c1 c2 => Disjoint c1.subLabels c2.subLabels :=
          fun ts => by cases ts <;> simp [mkChainLTree]
        rw [List.pairwise_append, List.pairwise_append]
        refine ⟨⟨hdisj_bb_same t_in, hpw_chain ts_left, hdisj_br_chain ts_left ht_not_L⟩,
          hpw_chain ts_right, ?_⟩
        · intro c1 hc1 c2 hc2
          simp only [List.mem_append] at hc1
          rcases hc1 with hb | hL
          · exact hdisj_br_chain ts_right ht_not_R c1 hb c2 hc2
          · exact hdisj_chain ts_left ts_right
              (fun x hx y hy hxy => lt_asymm (hleft_lt x hx) (hxy ▸ hright_gt y hy)) c1 hL c2 hc2
      · intro c hc
        simp only [List.mem_append] at hc
        rcases hc with (hb | hL) | hR
        · exact hvalid_b t_in c hb
        · exact hvalid_left c hL
        · exact hvalid_right c hR
    -- 3. Length bound
    have hlen : (expandCTree curves idx tau (.node cid tp t_in cs)).length ≤
        ((CTree.node cid tp t_in cs).cids.map fun i => (eVariationOn (curves i) Set.univ).toReal).sum +
          (CTree.node cid tp t_in cs).bridgeCost curves := by
      rw [expandCTree]
      rw [LTree.length_node, List.map_append, List.sum_append, List.map_append, List.sum_append,
        mkChainLTree_length (curves cid) labsAt bridgesAt t_in ts_left,
        mkChainLTree_length (curves cid) labsAt bridgesAt t_in ts_right]
      have hleft_rev : chainLen (curves cid) (t_in :: ts_left) =
          chainLen (curves cid) (ts_left_asc ++ [t_in]) := by
        have hrev_eq : (ts_left_asc ++ [t_in]).reverse = t_in :: ts_left := by simp [ts_left]
        rw [← hrev_eq, chainLen_reverse]
      have hcomb : chainLen (curves cid) (t_in :: ts_left) +
          chainLen (curves cid) (t_in :: ts_right) =
          chainLen (curves cid) (ts_left_asc ++ t_in :: ts_right) := by
        rw [hleft_rev, chainLen_append_single (curves cid) t_in ts_left_asc ts_right]
      have hmono : (ts_left_asc ++ t_in :: ts_right).Pairwise (· ≤ ·) := by
        rw [List.pairwise_append]
        refine ⟨Finset.pairwise_sort _ _, ?_, ?_⟩
        · rw [List.pairwise_cons]
          exact ⟨fun y hy => le_of_lt (hright_gt y hy), Finset.pairwise_sort _ _⟩
        · intro x hx y hy
          have hxlt : x < t_in := hleft_lt x (List.mem_reverse.mpr hx)
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hyr
          · exact le_of_lt hxlt
          · exact le_of_lt (lt_trans hxlt (hright_gt y hyr))
      have hvar_le := chainLen_le_eVariationOn (curves cid) (hfin_all cid) _ hmono
      let brVal : CTree → ℝ := fun ch =>
        ‖curves ch.cid ch.t_self - curves cid ch.t_parent‖ +
          (expandCTree curves idx tau ch).length
      have hbr_eq : ∀ t,
          ((bridgesAt t).map fun b => ‖b.pos - curves cid t‖ + b.length).sum =
            ((cs.filter fun ch => decide (ch.t_parent = t)).map brVal).sum := by
        intro t
        dsimp only [bridgesAt]
        rw [List.map_map]
        apply congrArg List.sum
        apply List.map_congr_left
        intro ch hch
        rw [List.mem_filter, decide_eq_true_eq] at hch
        simp only [Function.comp_apply, brVal, expandCTree_pos, hch.2]
      have hkeys_sum :
          ((bridgesAt t_in).map fun b => ‖b.pos - curves cid t_in‖ + b.length).sum +
          (ts_left.map fun t => ((bridgesAt t).map fun b => ‖b.pos - curves cid t‖ + b.length).sum).sum +
          (ts_right.map fun t => ((bridgesAt t).map fun b => ‖b.pos - curves cid t‖ + b.length).sum).sum =
          (cs.map brVal).sum := by
        have h1 :
            ((t_in :: (ts_left ++ ts_right)).map fun t =>
              ((cs.filter fun ch => decide (ch.t_parent = t)).map brVal).sum).sum =
            (cs.map brVal).sum := by
          apply filter_map_sum_partition cs CTree.t_parent brVal (t_in :: (ts_left ++ ts_right)) hkeys_nd
          intro ch hch
          have hchS : ch.t_parent ∈ S_t := by
            simp only [S_t, Finset.mem_union, List.mem_toFinset, List.mem_map]
            exact Or.inl (Or.inr ⟨ch, hch, rfl⟩)
          simp only [List.mem_cons, List.mem_append]
          exact ht_all ch.t_parent hchS
        rw [← h1]
        simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append]
        simp_rw [hbr_eq]
        ring
      have hcs_le : (cs.map brVal).sum ≤
          ((cs.flatMap CTree.cids).map fun i =>
            (eVariationOn (curves i) Set.univ).toReal).sum +
          (CTree.node cid tp t_in cs).bridgeCost curves := by
        simp only [CTree.bridgeCost_node, List.map_flatMap]
        have hflat_sum : ∀ (l : List CTree) (f : CTree → List ℝ),
            (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
          intro l f; induction l with
          | nil => simp
          | cons a r ih => simp [ih]
        rw [hflat_sum]
        have hadd : ∀ (l : List CTree) (f g : CTree → ℝ),
            (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
          intro l f g; induction l with
          | nil => simp
          | cons a r ih => simp only [List.map_cons, List.sum_cons, ih]; ring
        rw [← hadd]
        apply list_sum_map_le
        intro ch hch
        have := (hih ch hch).2.2
        dsimp only [brVal]
        linarith
      simp only [CTree.cids_node, List.map_cons, List.sum_cons]
      linarith
    exact ⟨hmem_sub, hvalid, hlen⟩

lemma sum_eVariation_toReal_le (hfin : totalLength curves < ⊤) (s : Finset ℕ) :
    ∑ i ∈ s, (eVariationOn (curves i) Set.univ).toReal ≤ (totalLength curves).toReal := by
  have hfin_each : ∀ i ∈ s, eVariationOn (curves i) Set.univ ≠ ⊤ := fun i _ =>
    ne_of_lt (lt_of_le_of_lt (ENNReal.le_tsum i) hfin)
  rw [← ENNReal.toReal_sum hfin_each]
  apply ENNReal.toReal_mono (ne_of_lt hfin)
  exact ENNReal.sum_le_tsum s

theorem exists_ltree_of_connected (hfin : totalLength curves < ⊤)
    (hconn : IsConnected (⋃ i, Set.range (curves i)))
    (p : Fin 8 → Plane) (hp : ∀ k, p k ∈ ⋃ i, Set.range (curves i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : LTree, t.Valid p ∧ t.subLabels = Finset.univ ∧
      t.length ≤ (totalLength curves).toReal + ε := by
  have hex : ∀ k : Fin 8, ∃ i : ℕ, ∃ t : Set.Icc (0 : ℝ) 1, curves i t = p k := by
    intro k
    rcases Set.mem_iUnion.mp (hp k) with ⟨i, t, ht⟩
    exact ⟨i, t, ht⟩
  choose idx tau htau using hex
  obtain ⟨T, hnd, hcov, hbcost⟩ := exists_ctree_spanning curves hconn hε idx
  have hfin_all : ∀ i, eVariationOn (curves i) Set.univ ≠ ⊤ := fun i =>
    ne_of_lt (lt_of_le_of_lt (ENNReal.le_tsum i) hfin)
  rcases expandCTree_spec curves idx tau p htau hfin_all T hnd with
    ⟨hmem, hval, hlen⟩
  refine ⟨expandCTree curves idx tau T, hval, ?_, ?_⟩
  · ext k
    simp only [Finset.mem_univ, iff_true]
    exact (hmem k).mpr (hcov k)
  · have hsum_var :
        (T.cids.map fun i => (eVariationOn (curves i) Set.univ).toReal).sum =
          ∑ i ∈ T.cids.toFinset, (eVariationOn (curves i) Set.univ).toReal := by
      rw [← List.sum_toFinset _ hnd]
    have hvar_le := sum_eVariation_toReal_le curves hfin T.cids.toFinset
    linarith

end CurveTree

end OpaqueForestR1H1

theorem OMA.solution :
    OMA.R_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes_R1.H1 := by
  intro curves _hcont hfin _hbv hop _hsqrt2 hconn
  obtain ⟨p, hpS, hpI⟩ := OpaqueForestR1H1.exists_support_points hop
  have hreal : Real.sqrt 2 + Real.sqrt 6 / 2 ≤ (totalLength curves).toReal := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨t, hval, hcov, hlen⟩ :=
      OpaqueForestR1H1.exists_ltree_of_connected curves hfin hconn p hpS hε
    have hlb := OpaqueForestR1H1.ltree_main_bound hpI hval hcov
    linarith
  calc ENNReal.ofReal (Real.sqrt 2 + Real.sqrt 6 / 2)
      ≤ ENNReal.ofReal (totalLength curves).toReal := ENNReal.ofReal_le_ofReal hreal
    _ = totalLength curves := ENNReal.ofReal_toReal (ne_of_lt hfin)
